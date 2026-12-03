// Copyright 2021 The ChromiumOS Authors
// Use of this source code is governed by a BSD-style license that can be
// found in the LICENSE file.

use std::cmp::max;
use std::cmp::min;
use std::sync::Arc;

use base::warn;
use base::AsRawDescriptors;
use base::RawDescriptor;
use base::Tube;
use resources::AddressRange;
use resources::Alloc;
use resources::AllocOptions;
use resources::SystemAllocator;
use sync::Mutex;

use crate::pci::msi::MsiCap;
use crate::pci::msi::MsiConfig;
use crate::pci::pci_configuration::PciBridgeSubclass;
use crate::pci::pcie::pcie_device::PcieDevice;
use crate::pci::BarRange;
use crate::pci::PciAddress;
use crate::pci::PciBarConfiguration;
use crate::pci::PciBarIndex;
use crate::pci::PciBus;
use crate::pci::PciClassCode;
use crate::pci::PciConfiguration;
use crate::pci::PciDevice;
use crate::pci::PciDeviceError;
use crate::pci::PciHeaderType;
use crate::pci::PCI_VENDOR_ID_INTEL;
use crate::IrqLevelEvent;
use crate::PciInterruptPin;
use crate::Suspendable;

pub const BR_BUS_NUMBER_REG: usize = 0x6;
pub const BR_BUS_SUBORDINATE_OFFSET: usize = 0x2;
pub const BR_MEM_REG: usize = 0x8;
// bit[15:4] is memory base[31:20] and alignment to 1MB
pub const BR_MEM_BASE_MASK: u32 = 0xFFF0;
pub const BR_MEM_BASE_SHIFT: u32 = 16;
// bit[31:20] is memory limit[31:20] and alignment to 1MB
pub const BR_MEM_LIMIT_MASK: u32 = 0xFFF0_0000;
pub const BR_PREF_MEM_LOW_REG: usize = 0x9;
// bit[0] and bit[16] is 64bit memory flag
pub const BR_PREF_MEM_64BIT: u32 = 0x001_0001;
pub const BR_PREF_MEM_BASE_HIGH_REG: usize = 0xa;
pub const BR_PREF_MEM_LIMIT_HIGH_REG: usize = 0xb;
pub const BR_WINDOW_ALIGNMENT: u64 = 0x10_0000;
pub const BR_WINDOW_MASK: u64 = !(BR_WINDOW_ALIGNMENT - 1);
// Kernel allocate at least 2MB mmio for each bridge memory window
pub const BR_MEM_MINIMUM: u64 = 0x20_0000;

/// Holds the bus range for a pci bridge
///
/// * primary - primary bus number
/// * secondary - secondary bus number
/// * subordinate - subordinate bus number
#[derive(Debug, Copy, Clone)]
pub struct PciBridgeBusRange {
    pub primary: u8,
    pub secondary: u8,
    pub subordinate: u8,
}

pub struct PciBridge {
    device: Arc<Mutex<dyn PcieDevice>>,
    config: PciConfiguration,
    pci_address: Option<PciAddress>,
    pci_bus: Arc<Mutex<PciBus>>,
    bus_range: PciBridgeBusRange,
    msi_config: Arc<Mutex<MsiConfig>>,
    interrupt_evt: Option<IrqLevelEvent>,
    hotplug_window_sizes: Option<(u64, u64)>,
}

impl PciBridge {
    pub fn new(device: Arc<Mutex<dyn PcieDevice>>, msi_device_tube: Tube) -> Self {
        let device_id = device.lock().get_device_id();
        let msi_config = Arc::new(Mutex::new(MsiConfig::new(
            true,
            false,
            msi_device_tube,
            (PCI_VENDOR_ID_INTEL as u32) | (device_id as u32) << 16,
            device.lock().debug_label(),
        )));

        let mut config = PciConfiguration::new(
            PCI_VENDOR_ID_INTEL,
            device_id,
            PciClassCode::BridgeDevice,
            &PciBridgeSubclass::PciToPciBridge,
            None,
            PciHeaderType::Bridge,
            0,
            0,
            0,
        );
        let msi_cap = MsiCap::new(true, false);
        config
            .add_capability(&msi_cap, Some(Box::new(msi_config.clone())))
            .map_err(PciDeviceError::CapabilitiesSetup)
            .unwrap();
        let bus_range = device
            .lock()
            .get_bus_range()
            .expect("PciBridge's backend device must implement get_bus_range()");

        let data = [
            bus_range.primary,
            bus_range.secondary,
            bus_range.subordinate,
            0,
        ];
        config.write_reg(BR_BUS_NUMBER_REG, 0, &data[..]);
        let pci_bus = Arc::new(Mutex::new(PciBus::new(
            bus_range.secondary,
            bus_range.primary,
            device.lock().hotplug_implemented(),
        )));

        PciBridge {
            device,
            config,
            pci_address: None,
            pci_bus,
            bus_range,
            msi_config,
            interrupt_evt: None,
            hotplug_window_sizes: None,
        }
    }

    /// Reserve address space before boot for preconfigured hotplug BARs.
    pub fn set_hotplug_window_sizes(&mut self, memory: u64, prefetchable: u64) {
        self.hotplug_window_sizes = Some((memory, prefetchable));
    }

    fn write_bridge_window(
        &mut self,
        window_base: u64,
        window_size: u64,
        pref_window_base: u64,
        pref_window_size: u64,
    ) -> Result<(), PciDeviceError> {
        // Compute both encodings before changing any config registers. Use an
        // inclusive limit so a window ending at 4 GiB does not overflow u32.
        let memory = bridge_window_range(window_base, window_size, false)?;
        let prefetch = bridge_window_range(pref_window_base, pref_window_size, true)?;
        let memory_reg = memory.map_or(0x0000_fff0, |r| {
            (((r.start as u32) >> BR_MEM_BASE_SHIFT) & BR_MEM_BASE_MASK)
                | (r.end as u32 & BR_MEM_LIMIT_MASK)
        });
        let (pref_reg, pref_base_high, pref_limit_high) =
            prefetch.map_or((0x0001_fff1, 0, 0), |r| {
                (
                    (((r.start as u32) >> BR_MEM_BASE_SHIFT) & BR_MEM_BASE_MASK)
                        | (r.end as u32 & BR_MEM_LIMIT_MASK)
                        | BR_PREF_MEM_64BIT,
                    (r.start >> 32) as u32,
                    (r.end >> 32) as u32,
                )
            });
        self.write_config_register(BR_MEM_REG, 0, &memory_reg.to_le_bytes());
        self.write_config_register(BR_PREF_MEM_LOW_REG, 0, &pref_reg.to_le_bytes());
        self.write_config_register(BR_PREF_MEM_BASE_HIGH_REG, 0, &pref_base_high.to_le_bytes());
        self.write_config_register(
            BR_PREF_MEM_LIMIT_HIGH_REG,
            0,
            &pref_limit_high.to_le_bytes(),
        );
        Ok(())
    }

    pub fn get_secondary_num(&self) -> u8 {
        self.bus_range.secondary
    }

    pub fn get_subordinate_num(&self) -> u8 {
        self.bus_range.subordinate
    }
}

fn window_error(message: &str) -> PciDeviceError {
    PciDeviceError::PciBusWindowAllocationFailure(message.to_string())
}

fn bridge_window_range(
    base: u64,
    size: u64,
    prefetchable: bool,
) -> Result<Option<AddressRange>, PciDeviceError> {
    if size == 0 {
        return Ok(None);
    }
    if base & !BR_WINDOW_MASK != 0 || size & !BR_WINDOW_MASK != 0 {
        return Err(window_error("bridge window is not 1 MiB aligned"));
    }
    let range = AddressRange::from_start_and_size(base, size)
        .ok_or_else(|| window_error("bridge window address overflow"))?;
    if !prefetchable && range.end > u32::MAX as u64 {
        return Err(window_error(
            "non-prefetchable bridge window exceeds 32 bits",
        ));
    }
    Ok(Some(range))
}

fn finalize_window(
    resources: &mut SystemAllocator,
    prefetchable: bool,
    alloc: Alloc,
    mut base: u64,
    mut size: u64,
    alignment: u64,
    reserve_empty: bool,
) -> Result<(u64, u64), PciDeviceError> {
    // A cold bridge without resources of this type needs no aperture.
    if size == 0 && !reserve_empty {
        return Ok((0, 0));
    }
    if size == 0 {
        size = BR_MEM_MINIMUM;
    }
    if base == u64::MAX {
        size = size
            .checked_add(BR_WINDOW_ALIGNMENT - 1)
            .ok_or_else(|| window_error("bridge window size overflow"))?
            & BR_WINDOW_MASK;
        bridge_window_range(0, size, prefetchable)?;
        base = resources
            .allocate_mmio(
                size,
                alloc,
                "pci_bridge_window".to_string(),
                AllocOptions::new()
                    .prefetchable(prefetchable)
                    .align(alignment.max(BR_WINDOW_ALIGNMENT)),
            )
            .map_err(|e| window_error(&format!("failed to allocate bridge window: {e}")))?;
    } else {
        let end = base
            .checked_add(size - 1)
            .ok_or_else(|| window_error("bridge child range overflow"))?;
        base &= BR_WINDOW_MASK;
        size = (end | !BR_WINDOW_MASK)
            .checked_sub(base)
            .and_then(|span| span.checked_add(1))
            .ok_or_else(|| window_error("aligned bridge window size overflow"))?;
    }
    let range = bridge_window_range(base, size, prefetchable)?.unwrap();
    // A convex hull spanning low and high MMIO would also decode the RAM hole.
    if !resources
        .mmio_pools()
        .iter()
        .any(|pool| pool.contains_range(range))
    {
        return Err(window_error("bridge window crosses an MMIO pool boundary"));
    }
    Ok((base, size))
}

impl PciDevice for PciBridge {
    fn debug_label(&self) -> String {
        self.device.lock().debug_label()
    }

    fn preferred_address(&self) -> Option<PciAddress> {
        self.device.lock().preferred_address()
    }

    fn allocate_address(
        &mut self,
        resources: &mut SystemAllocator,
    ) -> std::result::Result<PciAddress, PciDeviceError> {
        let address = self.device.lock().allocate_address(resources)?;
        self.pci_address = Some(address);
        Ok(address)
    }

    fn keep_rds(&self) -> Vec<RawDescriptor> {
        let mut rds = Vec::new();
        if let Some(interrupt_evt) = &self.interrupt_evt {
            rds.extend(interrupt_evt.as_raw_descriptors());
        }
        let descriptor = self.msi_config.lock().get_msi_socket();
        rds.push(descriptor);
        rds
    }

    fn assign_irq(&mut self, irq_evt: IrqLevelEvent, pin: PciInterruptPin, irq_num: u32) {
        self.interrupt_evt = Some(irq_evt);
        let msi_config_clone = self.msi_config.clone();
        self.device.lock().clone_interrupt(msi_config_clone);
        self.config.set_irq(irq_num as u8, pin);
    }

    fn get_bar_configuration(&self, bar_num: usize) -> Option<PciBarConfiguration> {
        self.config.get_bar_configuration(bar_num)
    }

    fn register_device_capabilities(&mut self) -> std::result::Result<(), PciDeviceError> {
        let caps = self.device.lock().get_caps();
        for (cap, cfg) in caps {
            self.config
                .add_capability(&*cap, cfg)
                .map_err(PciDeviceError::CapabilitiesSetup)?;
        }

        Ok(())
    }

    fn read_config_register(&self, reg_idx: usize) -> u32 {
        let mut data: u32 = self.config.read_reg(reg_idx);
        self.device.lock().read_config(reg_idx, &mut data);
        data
    }

    fn write_config_register(&mut self, reg_idx: usize, offset: u64, data: &[u8]) {
        // Suppose kernel won't modify primary/secondary/subordinate bus number,
        // if it indeed modify, print a warning
        if reg_idx == BR_BUS_NUMBER_REG {
            let len = data.len();
            if offset == 0 && len == 1 && data[0] != self.bus_range.primary {
                warn!(
                    "kernel modify primary bus number: {} -> {}",
                    self.bus_range.primary, data[0]
                );
            } else if offset == 0 && len == 2 {
                if data[0] != self.bus_range.primary {
                    warn!(
                        "kernel modify primary bus number: {} -> {}",
                        self.bus_range.primary, data[0]
                    );
                }
                if data[1] != self.bus_range.secondary {
                    warn!(
                        "kernel modify secondary bus number: {} -> {}",
                        self.bus_range.secondary, data[1]
                    );
                }
            } else if offset == 1 && len == 1 && data[0] != self.bus_range.secondary {
                warn!(
                    "kernel modify secondary bus number: {} -> {}",
                    self.bus_range.secondary, data[0]
                );
            } else if offset == 2 && len == 1 && data[0] != self.bus_range.subordinate {
                warn!(
                    "kernel modify subordinate bus number: {} -> {}",
                    self.bus_range.subordinate, data[0]
                );
            }
        }

        self.device.lock().write_config(reg_idx, offset, data);

        if let Some(res) = self.config.write_reg(reg_idx, offset, data) {
            self.device.lock().handle_cap_write_result(res);
        }
    }

    fn read_bar(&mut self, _bar_index: PciBarIndex, _offset: u64, _data: &mut [u8]) {}

    fn write_bar(&mut self, _bar_index: PciBarIndex, _offset: u64, _data: &[u8]) {}

    fn get_removed_children_devices(&self) -> Vec<PciAddress> {
        if !self.device.lock().get_removed_devices().is_empty() {
            self.pci_bus.lock().get_downstream_devices()
        } else {
            Vec::new()
        }
    }

    fn get_new_pci_bus(&self) -> Option<Arc<Mutex<PciBus>>> {
        Some(self.pci_bus.clone())
    }

    fn configure_bridge_window(
        &mut self,
        resources: &mut SystemAllocator,
        bar_ranges: &[BarRange],
    ) -> std::result::Result<Vec<BarRange>, PciDeviceError> {
        let address = self
            .pci_address
            .expect("allocate_address must be called prior to configure_bridge_window");
        let mut ordered: Vec<_> = bar_ranges.iter().collect();
        ordered.sort_by_key(|bar| bar.addr);
        let mut previous_end = None;
        for bar in ordered {
            if bar.size == 0 {
                return Err(window_error("zero-sized child BAR"));
            }
            let range = AddressRange::from_start_and_size(bar.addr, bar.size)
                .ok_or_else(|| window_error("child BAR address overflow"))?;
            if previous_end.map_or(false, |end| range.start <= end) {
                return Err(window_error("overlapping child BARs"));
            }
            previous_end = Some(range.end);
        }
        let mut window_base: u64 = u64::MAX;
        let mut window_size: u64 = 0;
        let mut pref_window_base: u64 = u64::MAX;
        let mut pref_window_size: u64 = 0;
        let hotplug_implemented = self.device.lock().hotplug_implemented();
        let hotplugged = self.device.lock().hotplugged();

        if (hotplug_implemented || hotplugged) && bar_ranges.is_empty() {
            // If bridge is for children hotplug, get desired bridge window size and reserve
            // it for guest OS use.
            // If bridge is hotplugged into the system, get the desired bridge window size
            // from host.
            let (win_size, pref_win_size) = self
                .hotplug_window_sizes
                .unwrap_or_else(|| self.device.lock().get_bridge_window_size());
            window_size = win_size;
            pref_window_size = pref_win_size;
        } else {
            // Bridge has children connected, get bridge window size from children
            let mut window_end: u64 = 0;
            let mut pref_window_end: u64 = 0;

            for &BarRange {
                addr,
                size,
                prefetchable,
            } in bar_ranges.iter()
            {
                if prefetchable {
                    pref_window_base = min(pref_window_base, addr);
                    pref_window_end = max(
                        pref_window_end,
                        addr.checked_add(size)
                            .ok_or_else(|| window_error("child BAR end overflow"))?,
                    );
                } else {
                    window_base = min(window_base, addr);
                    window_end = max(
                        window_end,
                        addr.checked_add(size)
                            .ok_or_else(|| window_error("child BAR end overflow"))?,
                    );
                }
            }
            if window_end > 0 {
                window_size = window_end - window_base;
            }
            if pref_window_end > 0 {
                pref_window_size = pref_window_end - pref_window_base;
            }
        }

        if !hotplugged {
            // Only static bridge needs to locate their window's position. Hotplugged bridge's
            // window will be handled by guest kernel.
            let window = finalize_window(
                resources,
                false, // prefetchable
                Alloc::PciBridgeWindow {
                    bus: address.bus,
                    dev: address.dev,
                    func: address.func,
                },
                window_base,
                window_size,
                if self.hotplug_window_sizes.is_some() {
                    window_size
                        .checked_next_power_of_two()
                        .ok_or_else(|| window_error("window alignment overflow"))?
                } else {
                    BR_WINDOW_ALIGNMENT
                },
                hotplug_implemented || hotplugged || self.hotplug_window_sizes.is_some(),
            )?;
            window_base = window.0;
            window_size = window.1;

            match finalize_window(
                resources,
                true, // prefetchable
                Alloc::PciBridgePrefetchWindow {
                    bus: address.bus,
                    dev: address.dev,
                    func: address.func,
                },
                pref_window_base,
                pref_window_size,
                if self.hotplug_window_sizes.is_some() {
                    pref_window_size
                        .checked_next_power_of_two()
                        .ok_or_else(|| window_error("window alignment overflow"))?
                } else {
                    BR_WINDOW_ALIGNMENT
                },
                hotplug_implemented || hotplugged || self.hotplug_window_sizes.is_some(),
            ) {
                Ok(pref_window) => {
                    pref_window_base = pref_window.0;
                    pref_window_size = pref_window.1;
                }
                Err(e) => {
                    if self.hotplug_window_sizes.is_some()
                        || bar_ranges.iter().any(|bar| bar.prefetchable)
                    {
                        return Err(e);
                    }
                    warn!("no optional PCI bridge prefetchable window: {}", e);
                    pref_window_base = 0;
                    pref_window_size = 0;
                }
            }
        } else {
            // 0 is Ok here because guest will relocate the bridge window
            if window_size > 0 {
                window_base = 0;
            }
            if pref_window_size > 0 {
                pref_window_base = 0;
            }
        }

        let memory = bridge_window_range(window_base, window_size, false)?;
        let prefetch = bridge_window_range(pref_window_base, pref_window_size, true)?;
        if !hotplugged {
            if let (Some(memory), Some(prefetch)) = (memory, prefetch) {
                if memory.overlaps(prefetch) {
                    return Err(window_error(
                        "memory and prefetchable bridge windows overlap",
                    ));
                }
            }
            for (prefetchable, window) in [(false, memory), (true, prefetch)] {
                let children: Vec<_> = bar_ranges
                    .iter()
                    .filter(|bar| bar.prefetchable == prefetchable)
                    .map(|bar| AddressRange::from_start_and_size(bar.addr, bar.size).unwrap())
                    .collect();
                // Empty windows were already reserved by finalize_window().
                if let Some(window) = window.filter(|_| !children.is_empty()) {
                    resources
                        .reserve_mmio_window(window, &children)
                        .map_err(|e| {
                            window_error(&format!(
                                "bridge window conflicts with other resources: {e}"
                            ))
                        })?;
                }
            }
        }
        self.write_bridge_window(window_base, window_size, pref_window_base, pref_window_size)?;

        let mut windows = Vec::new();
        if window_size > 0 {
            windows.push(BarRange {
                addr: window_base,
                size: window_size,
                prefetchable: false,
            })
        }
        if pref_window_size > 0 {
            windows.push(BarRange {
                addr: pref_window_base,
                size: pref_window_size,
                prefetchable: true,
            })
        }
        Ok(windows)
    }

    fn set_subordinate_bus(&mut self, bus_no: u8) {
        let bus_reg = self.read_config_register(BR_BUS_NUMBER_REG);
        // Keep the maxmium bus number here because this bridge could have reserved
        // subordinate bus number earlier
        let subordinate_bus = u8::max((bus_reg >> (BR_BUS_SUBORDINATE_OFFSET * 8)) as u8, bus_no);
        self.write_config_register(
            BR_BUS_NUMBER_REG,
            BR_BUS_SUBORDINATE_OFFSET as u64,
            &[subordinate_bus],
        );
    }

    fn destroy_device(&mut self) {
        self.msi_config.lock().destroy()
    }
}

impl Suspendable for PciBridge {}

#[cfg(test)]
mod tests {
    use resources::AddressRange;
    use resources::SystemAllocatorConfig;

    use super::*;
    use crate::pci::pcie::pcie_rp::PcieRootPort;

    #[test]
    fn cold_bridge_window_covers_child_bars() {
        // VFIO reserves a separate 1 MiB-aligned region for each endpoint.
        // Two 16 KiB NVMe BARs therefore span 0x104000 bytes, not 0x8000.
        for (bars, expected_base, expected_size) in [
            (vec![(0xd000_0000, 0x4000)], 0xd000_0000, 0x10_0000),
            (
                vec![(0xd000_0000, 0x4000), (0xd010_0000, 0x4000)],
                0xd000_0000,
                0x20_0000,
            ),
            (vec![(0xd000_4000, 0x10_0000)], 0xd000_0000, 0x20_0000),
        ] {
            let mut resources = SystemAllocator::new(
                SystemAllocatorConfig {
                    io: None,
                    low_mmio: AddressRange::from_start_and_end(0xd000_0000, 0xdfff_ffff),
                    high_mmio: AddressRange::from_start_and_end(0x1_0000_0000, 0x1_ffff_ffff),
                    platform_mmio: None,
                    first_irq: 5,
                },
                None,
                &[],
            )
            .unwrap();
            let (tube, _peer) = Tube::pair().unwrap();
            let port = Arc::new(Mutex::new(PcieRootPort::new(1, false)));
            let mut bridge = PciBridge::new(port, tube);
            bridge.allocate_address(&mut resources).unwrap();
            let ranges: Vec<_> = bars
                .into_iter()
                .map(|(addr, size)| BarRange {
                    addr,
                    size,
                    prefetchable: false,
                })
                .collect();
            let windows = bridge
                .configure_bridge_window(&mut resources, &ranges)
                .unwrap();
            let window = windows.iter().find(|w| !w.prefetchable).unwrap();
            assert_eq!((window.addr, window.size), (expected_base, expected_size));

            // Verify the actual PCI config registers presented to the guest.
            let reg = bridge.read_config_register(BR_MEM_REG);
            let base = u64::from((reg & BR_MEM_BASE_MASK) << BR_MEM_BASE_SHIFT);
            let end = u64::from(reg & BR_MEM_LIMIT_MASK) + BR_WINDOW_ALIGNMENT;
            assert_eq!((base, end - base), (expected_base, expected_size));
            for bar in ranges {
                assert!(base <= bar.addr && bar.addr + bar.size <= end);
            }
        }
    }
    fn audit_resources() -> SystemAllocator {
        SystemAllocator::new(
            SystemAllocatorConfig {
                io: None,
                low_mmio: AddressRange::from_start_and_end(0xd000_0000, 0xffff_ffff),
                high_mmio: AddressRange::from_start_and_end(0x1_0000_0000, 0x3f_ffff_ffff),
                platform_mmio: None,
                first_irq: 5,
            },
            None,
            &[],
        )
        .unwrap()
    }

    fn audit_bridge(resources: &mut SystemAllocator, hotplug: bool) -> PciBridge {
        let (tube, _peer) = Tube::pair().unwrap();
        let port = Arc::new(Mutex::new(PcieRootPort::new(1, hotplug)));
        let mut bridge = PciBridge::new(port, tube);
        bridge.allocate_address(resources).unwrap();
        bridge
    }

    #[test]
    fn bar_audit_window_ends_at_4g() {
        let mut resources = audit_resources();
        let mut bridge = audit_bridge(&mut resources, false);
        let ranges = [BarRange {
            addr: 0xffff_c000,
            size: 0x4000,
            prefetchable: false,
        }];
        bridge
            .configure_bridge_window(&mut resources, &ranges)
            .unwrap();
        assert_eq!(bridge.read_config_register(BR_MEM_REG), 0xfff0_fff0);
    }

    #[test]
    fn bar_audit_rejects_nonprefetchable_above_4g() {
        let mut resources = audit_resources();
        let mut bridge = audit_bridge(&mut resources, false);
        let ranges = [BarRange {
            addr: 0x1_0000_0000,
            size: 0x4000,
            prefetchable: false,
        }];
        assert!(bridge
            .configure_bridge_window(&mut resources, &ranges)
            .is_err());
    }

    #[test]
    fn bar_audit_rejects_overlapping_children() {
        let mut resources = audit_resources();
        let mut bridge = audit_bridge(&mut resources, false);
        let ranges = [
            BarRange {
                addr: 0xd000_0000,
                size: 0x8000,
                prefetchable: false,
            },
            BarRange {
                addr: 0xd000_4000,
                size: 0x4000,
                prefetchable: false,
            },
        ];
        assert!(bridge
            .configure_bridge_window(&mut resources, &ranges)
            .is_err());
    }

    #[test]
    fn bar_audit_rejects_wrapping_child_range() {
        let mut resources = audit_resources();
        let mut bridge = audit_bridge(&mut resources, false);
        let ranges = [BarRange {
            addr: u64::MAX - 0x1fff,
            size: 0x4000,
            prefetchable: true,
        }];
        assert!(bridge
            .configure_bridge_window(&mut resources, &ranges)
            .is_err());
    }

    #[test]
    fn bar_audit_rejects_prefetch_window_crossing_ram_gap() {
        let mut resources = audit_resources();
        let mut bridge = audit_bridge(&mut resources, false);
        let ranges = [
            BarRange {
                addr: 0xd000_0000,
                size: 0x4000,
                prefetchable: true,
            },
            BarRange {
                addr: 0x20_0000_0000,
                size: 0x4000,
                prefetchable: true,
            },
        ];
        assert!(bridge
            .configure_bridge_window(&mut resources, &ranges)
            .is_err());
    }

    #[test]
    fn bar_audit_hotplug_reservation_failure_is_error() {
        let mut resources = audit_resources();
        let mut bridge = audit_bridge(&mut resources, true);
        bridge.set_hotplug_window_sizes(32 << 20, 1 << 40);
        assert!(bridge.configure_bridge_window(&mut resources, &[]).is_err());
    }

    #[test]
    fn bar_audit_hotplug_p40_windows() {
        let mut resources = audit_resources();
        let mut bridge = audit_bridge(&mut resources, true);
        bridge.set_hotplug_window_sizes(32 << 20, 64 << 30);
        let windows = bridge.configure_bridge_window(&mut resources, &[]).unwrap();
        let pref = windows.iter().find(|w| w.prefetchable).unwrap();
        assert_eq!(pref.addr % (64 << 30), 0);
        assert_eq!(pref.size, 64 << 30);
        let reg = bridge.read_config_register(BR_PREF_MEM_LOW_REG);
        let base = (u64::from(bridge.read_config_register(BR_PREF_MEM_BASE_HIGH_REG)) << 32)
            | u64::from((reg & BR_MEM_BASE_MASK) << BR_MEM_BASE_SHIFT);
        let end = (u64::from(bridge.read_config_register(BR_PREF_MEM_LIMIT_HIGH_REG)) << 32)
            | u64::from(reg & BR_MEM_LIMIT_MASK)
            | (BR_WINDOW_ALIGNMENT - 1);
        assert_eq!((base, end), (pref.addr, pref.addr + pref.size - 1));
    }

    #[test]
    fn bar_audit_nested_bridge_windows_cover_descendants() {
        let mut resources = audit_resources();
        let mut child = audit_bridge(&mut resources, false);
        let ranges = [
            BarRange {
                addr: 0xd000_0000,
                size: 0x4000,
                prefetchable: false,
            },
            BarRange {
                addr: 0xd010_0000,
                size: 0x4000,
                prefetchable: false,
            },
        ];
        let windows = child
            .configure_bridge_window(&mut resources, &ranges)
            .unwrap();
        let (tube, _peer) = Tube::pair().unwrap();
        let port = Arc::new(Mutex::new(PcieRootPort::new(2, false)));
        let mut parent = PciBridge::new(port, tube);
        parent.allocate_address(&mut resources).unwrap();
        let parent_windows = parent
            .configure_bridge_window(&mut resources, &windows)
            .unwrap();
        for child in windows {
            assert!(parent_windows
                .iter()
                .any(|parent| parent.prefetchable == child.prefetchable
                    && parent.addr <= child.addr
                    && child.addr + child.size <= parent.addr + parent.size));
        }
    }

    #[test]
    fn bar_audit_prefetch_registers_cover_upper_32_bits() {
        let mut resources = audit_resources();
        let mut bridge = audit_bridge(&mut resources, false);
        let ranges = [
            BarRange {
                addr: 0x10_0000_0000,
                size: 32 << 30,
                prefetchable: true,
            },
            BarRange {
                addr: 0x18_0000_0000,
                size: 32 << 20,
                prefetchable: true,
            },
        ];
        bridge
            .configure_bridge_window(&mut resources, &ranges)
            .unwrap();
        let low = bridge.read_config_register(BR_PREF_MEM_LOW_REG);
        let start = (u64::from(bridge.read_config_register(BR_PREF_MEM_BASE_HIGH_REG)) << 32)
            | u64::from((low & BR_MEM_BASE_MASK) << BR_MEM_BASE_SHIFT);
        let end = (u64::from(bridge.read_config_register(BR_PREF_MEM_LIMIT_HIGH_REG)) << 32)
            | u64::from(low & BR_MEM_LIMIT_MASK)
            | (BR_WINDOW_ALIGNMENT - 1);
        assert_eq!(start, ranges[0].addr);
        assert_eq!(end, ranges[1].addr + ranges[1].size - 1);
    }

    #[test]
    fn bar_audit_memory_and_prefetch_hulls_must_not_overlap() {
        let mut resources = audit_resources();
        let mut bridge = audit_bridge(&mut resources, false);
        let ranges = [
            BarRange {
                addr: 0xd000_0000,
                size: 4096,
                prefetchable: false,
            },
            BarRange {
                addr: 0xd010_0000,
                size: 4096,
                prefetchable: true,
            },
            BarRange {
                addr: 0xd020_0000,
                size: 4096,
                prefetchable: false,
            },
        ];
        assert!(bridge
            .configure_bridge_window(&mut resources, &ranges)
            .is_err());
    }

    #[test]
    fn bar_audit_unused_prefetch_window_is_disabled_when_pool_full() {
        let mut resources = SystemAllocator::new(
            SystemAllocatorConfig {
                io: None,
                low_mmio: AddressRange::from_start_and_end(0xd000_0000, 0xd00f_ffff),
                high_mmio: AddressRange::empty(),
                platform_mmio: None,
                first_irq: 5,
            },
            None,
            &[],
        )
        .unwrap();
        let mut bridge = audit_bridge(&mut resources, false);
        let ranges = [BarRange {
            addr: 0xd000_0000,
            size: 16384,
            prefetchable: false,
        }];
        let windows = bridge
            .configure_bridge_window(&mut resources, &ranges)
            .unwrap();
        assert_eq!(windows.len(), 1);
        let low = bridge.read_config_register(BR_PREF_MEM_LOW_REG);
        assert!((low & BR_MEM_BASE_MASK) << BR_MEM_BASE_SHIFT > low & BR_MEM_LIMIT_MASK);
    }
}

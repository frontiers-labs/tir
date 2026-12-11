//! Embedded Graphlog standard library (`std`).

/// Embedded `std` module source loaded automatically whenever a program imports `std`.
pub const STD_SOURCE: &str = include_str!("../../graphlog-stdlib/std/mod.glog");

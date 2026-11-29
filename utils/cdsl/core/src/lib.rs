//! Production CDSL proposition guard and TEGG helpers, plus a reference calculus.
//!
//! The Rocq suites check the selected functions extracted from this crate. The
//! reduced inference and erasure functions describe the reference calculus.

// Explicit matches and `Vec::new() + push` keep the Rust extraction tractable.
#![allow(
    clippy::collapsible_match,
    clippy::manual_map,
    clippy::vec_init_then_push
)]

pub mod kernel_core;
pub mod tegg_core;

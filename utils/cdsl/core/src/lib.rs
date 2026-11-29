//! Pure, formally verified CDSL v3 core algorithms (kernel type/erasure core + TEGG v15 core).
//!
//! Extracted to Rocq via Charon and Aeneas (`cargo xtask formal-test -p tir-cdsl-core`) and verified
//! against the standalone `CdslV3Spec` specifications.

// Explicit matches and `Vec::new() + push` keep the Rust extraction tractable.
#![allow(
    clippy::collapsible_match,
    clippy::manual_map,
    clippy::vec_init_then_push
)]

pub mod kernel_core;
pub mod tegg_core;

//! Embedded CDSL v3 standard library (`std::*`).
//!
//! Pure CDSL source files loaded automatically into `mod std` whenever a user
//! module references `std` without declaring its own local `mod std;`.

use std::collections::HashMap;

use crate::elaborate::ModuleNode;

fn leaf(source: &str, label: &str) -> ModuleNode {
    ModuleNode::File {
        source: source.to_owned(),
        label: label.to_owned(),
        children: HashMap::new(),
    }
}

// Builds the embedded `std` module tree from `utils/cdsl/stdlib/`.
pub(crate) fn embedded_std() -> ModuleNode {
    let mut std_children = HashMap::new();
    std_children.insert(
        "core".to_owned(),
        leaf(include_str!("../stdlib/std/core.cdsl"), "<std>/core.cdsl"),
    );
    std_children.insert(
        "bits".to_owned(),
        leaf(include_str!("../stdlib/std/bits.cdsl"), "<std>/bits.cdsl"),
    );
    std_children.insert(
        "fp".to_owned(),
        leaf(include_str!("../stdlib/std/fp.cdsl"), "<std>/fp.cdsl"),
    );
    std_children.insert(
        "vec".to_owned(),
        leaf(include_str!("../stdlib/std/vec.cdsl"), "<std>/vec.cdsl"),
    );
    std_children.insert(
        "mem".to_owned(),
        leaf(include_str!("../stdlib/std/mem.cdsl"), "<std>/mem.cdsl"),
    );
    std_children.insert(
        "ctrl".to_owned(),
        leaf(include_str!("../stdlib/std/ctrl.cdsl"), "<std>/ctrl.cdsl"),
    );
    std_children.insert(
        "bigint".to_owned(),
        leaf(
            include_str!("../stdlib/std/bigint.cdsl"),
            "<std>/bigint.cdsl",
        ),
    );
    std_children.insert(
        "int".to_owned(),
        leaf(include_str!("../stdlib/std/int.cdsl"), "<std>/int.cdsl"),
    );
    std_children.insert(
        "option".to_owned(),
        leaf(
            include_str!("../stdlib/std/option.cdsl"),
            "<std>/option.cdsl",
        ),
    );

    ModuleNode::File {
        source: include_str!("../stdlib/std/mod.cdsl").to_owned(),
        label: "<std>/mod.cdsl".to_owned(),
        children: std_children,
    }
}

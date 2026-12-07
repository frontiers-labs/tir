//! Printing an operation as a standalone IR file.
//!
//! Large metadata specs (`layout.spec`, `target.env`) hoist to `#name = ...`
//! alias definitions ahead of the module body.

use crate::expr::ExprId;
use crate::{Context, IRFormatter, LAYOUT_SPEC, OpId, Operation, TARGET_ENV};

/// Print `op` and the alias definitions of the metadata specs it carries.
pub fn print_ir(
    op: &dyn Operation,
    context: &Context,
    fmt: &mut IRFormatter,
) -> Result<(), std::fmt::Error> {
    let mut aliases = vec![];
    collect_aliases(context, op.id(), &mut aliases);

    for &(ref name, value) in &aliases {
        fmt.write(format!("#{name} = "))?;
        context.view().expr(value).print(context, fmt)?;
        fmt.write("\n")?;
    }
    if !aliases.is_empty() {
        fmt.write("\n")?;
    }

    fmt.set_expr_aliases(aliases);
    op.print(fmt)
}

fn collect_aliases(context: &Context, op: OpId, aliases: &mut Vec<(String, ExprId)>) {
    let instance = context.get_op(op);
    for entry in instance.meta() {
        let name = context.resolve(entry.name);
        if !matches!(name.as_str(), LAYOUT_SPEC | TARGET_ENV) {
            continue;
        }
        if aliases.iter().any(|(_, value)| *value == entry.value) {
            continue;
        }
        let alias = unique_name(&name.replace('.', "_"), aliases);
        aliases.push((alias, entry.value));
    }

    for region in instance.regions() {
        for child in context.get_region(region).op_ids() {
            collect_aliases(context, child, aliases);
        }
    }
}

fn unique_name(base: &str, aliases: &[(String, ExprId)]) -> String {
    let taken = |candidate: &str| aliases.iter().any(|(name, _)| name == candidate);
    if !taken(base) {
        return base.to_string();
    }
    (1..)
        .map(|suffix| format!("{base}_{suffix}"))
        .find(|candidate| !taken(candidate))
        .expect("a fresh suffix always exists")
}

//! The target environment in scope at an operation, carried in typed
//! `target.env` metadata (`ExprView::Term { name: "target.env", args }`).

use std::collections::BTreeMap;

use crate::expr::{ExprId, ExprView};
use crate::{Context, OpId};

/// The metadata key carrying a target environment spec.
pub const TARGET_ENV: &str = "target.env";

pub struct TargetEnv {
    context: Context,
    entries: BTreeMap<String, ExprId>,
}

impl TargetEnv {
    /// The environment in scope at `op`, or `None` when no enclosing scope declares one.
    pub fn for_op(context: &Context, op: OpId) -> Option<Self> {
        let mut chain = Vec::new();
        let mut cur = Some(op);
        while let Some(id) = cur {
            if let Some(expr) = context.view().op_meta_value(id, TARGET_ENV) {
                chain.push(expr);
            }
            cur = context.view().parent_op(id);
        }
        if chain.is_empty() {
            return None;
        }
        let mut entries = BTreeMap::new();
        for expr in chain.into_iter().rev() {
            merge_env_expr(context, expr, &mut entries);
        }
        Some(Self {
            context: context.clone(),
            entries,
        })
    }

    pub fn for_op_with_default(
        context: &Context,
        op: OpId,
        default: Option<ExprId>,
    ) -> Option<Self> {
        let Some(default) = default else {
            return Self::for_op(context, op);
        };
        let mut entries = BTreeMap::new();
        merge_env_expr(context, default, &mut entries);
        if let Some(scoped) = Self::for_op(context, op) {
            entries.extend(scoped.entries);
        }
        Some(Self {
            context: context.clone(),
            entries,
        })
    }

    pub fn from_expr(context: &Context, value: ExprId) -> Option<Self> {
        let mut entries = BTreeMap::new();
        merge_env_expr(context, value, &mut entries);
        (!entries.is_empty()).then(|| Self {
            context: context.clone(),
            entries,
        })
    }

    pub fn arch(&self) -> Option<String> {
        let id = *self.entries.get("arch")?;
        match self.context.view().expr(id) {
            ExprView::String(sym) => Some(self.context.resolve(sym)),
            _ => None,
        }
    }

    pub fn cpu(&self) -> Option<String> {
        let id = *self.entries.get("cpu")?;
        match self.context.view().expr(id) {
            ExprView::String(sym) => Some(self.context.resolve(sym)),
            _ => None,
        }
    }

    pub fn has_feature(&self, name: &str) -> bool {
        let Some(&id) = self.entries.get("features") else {
            return false;
        };
        let ExprView::List(items) = self.context.view().expr(id) else {
            return false;
        };
        items.iter().any(|&item| {
            matches!(
                self.context.view().expr(item),
                ExprView::String(sym) if self.context.resolve(sym) == name
            )
        })
    }

    pub fn get(&self, key: &str) -> Option<ExprId> {
        self.entries.get(key).copied()
    }
}

/// Builds a `target.env` expression term (`#target.env(#entry("arch", ...), #entry("features", [...]))`).
pub fn target_env_spec(context: &Context, arch: &str, features: &[String]) -> ExprId {
    let arch_k = context.expr(ExprView::String(context.intern("arch")));
    let arch_v = context.expr(ExprView::String(context.intern(arch)));
    let arch_entry = context.expr(ExprView::Term {
        name: context.intern("target.entry"),
        args: Box::new([arch_k, arch_v]),
    });

    let feat_items: Box<[ExprId]> = features
        .iter()
        .map(|f| context.expr(ExprView::String(context.intern(f))))
        .collect();
    let feat_k = context.expr(ExprView::String(context.intern("features")));
    let feat_v = context.expr(ExprView::List(feat_items));
    let feat_entry = context.expr(ExprView::Term {
        name: context.intern("target.entry"),
        args: Box::new([feat_k, feat_v]),
    });

    context.expr(ExprView::Term {
        name: context.intern(TARGET_ENV),
        args: Box::new([arch_entry, feat_entry]),
    })
}

fn merge_env_expr(context: &Context, expr: ExprId, out: &mut BTreeMap<String, ExprId>) {
    let ExprView::Term { args, .. } = context.view().expr(expr) else {
        return;
    };
    for &arg in &args {
        if let ExprView::Term { args: pair, .. } = context.view().expr(arg)
            && pair.len() == 2
            && let ExprView::String(key_sym) = context.view().expr(pair[0])
        {
            out.insert(context.resolve(key_sym), pair[1]);
        }
    }
}

//! The `layout` dialect: the layout spec a scope carries and the ops that query layouts.

use tir_symbolic::term::{ctor, no_carrier, valid};

use crate::expr::{ExprId, ExprView};
use crate::ty::{Ctor, Kind, Param, Terms, TypeArg, TypeCtor};
use crate::{Context, TypeId, dialect};

use crate as tir;

#[allow(dead_code, unused_imports)]
mod generated {
    include!(concat!(env!("OUT_DIR"), "/layout_ops.rs"));

    pub type SizeOfOp = SizeofOp;
    pub type SizeOfOpBuilder = SizeofOpBuilder;
    pub type AlignOfOp = AlignofOp;
    pub type AlignOfOpBuilder = AlignofOpBuilder;
    pub type OffsetOfOp = OffsetofOp;
    pub type OffsetOfOpBuilder = OffsetofOpBuilder;
}

pub use generated::{
    AlignOfOp, AlignOfOpBuilder, OffsetOfOp, OffsetOfOpBuilder, SizeOfOp, SizeOfOpBuilder, alignof,
    offsetof, sizeof,
};

pub mod ops {
    pub use super::{AlignOfOp, OffsetOfOp, SizeOfOp};
}

dialect! {
    LayoutDialect {
        name: "layout",
        operations: [SizeOfOp, AlignOfOp, OffsetOfOp],
        types: [Ctor(&ALIGN_TO), Ctor(&MIN), Ctor(&MAX), Ctor(&POW2_CEIL)],
    }
}

const fn nat(name: &'static str, params: &'static [(&'static str, Param)]) -> Ctor {
    Ctor::new(TypeCtor {
        dialect: "nat",
        name,
        params,
        kind: Kind::Nat,
        validate: valid,
        carrier: no_carrier,
    })
}

const BINARY: &[(&str, Param)] = &[("a", Param::One(Kind::Nat)), ("b", Param::One(Kind::Nat))];

static ALIGN_TO: Ctor = nat("align_to", BINARY);
static MIN: Ctor = nat("min", BINARY);
static MAX: Ctor = nat("max", BINARY);
static POW2_CEIL: Ctor = nat("pow2_ceil", &[("a", Param::One(Kind::Nat))]);

const SPEC_TERM: &str = "layout.spec";
const OPT_TERM: &str = "layout.opt";
const ENTRY_TERM: &str = "layout.entry";

/// The size and alignments a spec entry gives the types its key matches.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TypeEntry {
    pub key: TypeId,
    pub vars: Vec<String>,
    pub size: TypeArg,
    pub abi: TypeArg,
    pub preferred: Option<TypeArg>,
}

/// Decoded layout specification carried in `layout.spec` metadata terms.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LayoutSpec {
    pub(crate) options: Vec<(String, ExprId)>,
    pub(crate) entries: Vec<TypeEntry>,
}

impl LayoutSpec {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_option(mut self, key: &str, value: ExprId) -> Self {
        self.set_option(key, value);
        self
    }

    pub fn with_type(mut self, ty: TypeId, size: u64, abi: u64) -> Self {
        self.set_entry(TypeEntry {
            key: ty,
            vars: vec![],
            size: TypeArg::Nat(size),
            abi: TypeArg::Nat(abi),
            preferred: None,
        });
        self
    }

    pub fn with_entry(mut self, entry: TypeEntry) -> Self {
        self.set_entry(entry);
        self
    }

    pub fn option(&self, key: &str) -> Option<ExprId> {
        self.options
            .iter()
            .find(|(name, _)| name == key)
            .map(|(_, value)| *value)
    }

    fn set_option(&mut self, key: &str, value: ExprId) {
        match self.options.iter_mut().find(|(name, _)| name == key) {
            Some((_, slot)) => *slot = value,
            None => self.options.push((key.to_string(), value)),
        }
    }

    fn set_entry(&mut self, entry: TypeEntry) {
        match self.entries.iter_mut().find(|old| old.key == entry.key) {
            Some(slot) => *slot = entry,
            None => self.entries.push(entry),
        }
    }

    pub fn merge(&mut self, inner: &LayoutSpec) {
        for &(ref key, value) in &inner.options {
            self.set_option(key, value);
        }
        for entry in &inner.entries {
            self.set_entry(entry.clone());
        }
    }

    /// Encode this `LayoutSpec` as a hash-consed `layout.spec` `DynExpr` term.
    pub fn to_expr(&self, context: &Context) -> ExprId {
        let opt_ctor = context.intern(OPT_TERM);
        let entry_ctor = context.intern(ENTRY_TERM);
        let spec_ctor = context.intern(SPEC_TERM);

        let mut args = Vec::with_capacity(self.options.len() + self.entries.len());
        for (key, value) in &self.options {
            let k_sym = context.intern(key);
            let k_expr = context.expr(ExprView::String(k_sym));
            args.push(context.expr(ExprView::Term {
                name: opt_ctor,
                args: Box::new([k_expr, *value]),
            }));
        }
        for entry in &self.entries {
            let key_expr = context.expr(ExprView::Type(entry.key));
            let vars_expr = context.expr(ExprView::List(
                entry
                    .vars
                    .iter()
                    .map(|v| {
                        let s = context.intern(v);
                        context.expr(ExprView::String(s))
                    })
                    .collect(),
            ));
            let size_expr = encode_type_arg(context, &entry.size);
            let abi_expr = encode_type_arg(context, &entry.abi);
            let pref_expr = match &entry.preferred {
                Some(p) => {
                    let e = encode_type_arg(context, p);
                    context.expr(ExprView::Option(Some(e)))
                }
                None => context.expr(ExprView::Option(None)),
            };
            args.push(context.expr(ExprView::Term {
                name: entry_ctor,
                args: Box::new([key_expr, vars_expr, size_expr, abi_expr, pref_expr]),
            }));
        }
        context.expr(ExprView::Term {
            name: spec_ctor,
            args: args.into_boxed_slice(),
        })
    }

    /// Decode a `layout.spec` `DynExpr` term back into a [`LayoutSpec`].
    pub fn from_expr(context: &Context, expr: ExprId) -> Option<Self> {
        let ir = context.view();
        let ExprView::Term { name, args } = ir.expr(expr) else {
            return None;
        };
        if context.resolve(name) != SPEC_TERM {
            return None;
        }
        let mut spec = LayoutSpec::new();
        for &arg in args.iter() {
            let ExprView::Term {
                name: item_name,
                args: item_args,
            } = ir.expr(arg)
            else {
                continue;
            };
            match context.resolve(item_name).as_str() {
                OPT_TERM if item_args.len() == 2 => {
                    if let ExprView::String(k_sym) = ir.expr(item_args[0]) {
                        spec.set_option(&context.resolve(k_sym), item_args[1]);
                    }
                }
                ENTRY_TERM if item_args.len() >= 4 => {
                    let ExprView::Type(key) = ir.expr(item_args[0]) else {
                        continue;
                    };
                    let vars = match ir.expr(item_args[1]) {
                        ExprView::List(vs) => vs
                            .iter()
                            .filter_map(|&v| match ir.expr(v) {
                                ExprView::String(s) => Some(context.resolve(s)),
                                _ => None,
                            })
                            .collect(),
                        _ => Vec::new(),
                    };
                    let size = decode_type_arg(context, item_args[2])?;
                    let abi = decode_type_arg(context, item_args[3])?;
                    let preferred = match item_args.get(4).map(|&e| ir.expr(e)) {
                        Some(ExprView::Option(Some(inner))) => decode_type_arg(context, inner),
                        _ => None,
                    };
                    spec.set_entry(TypeEntry {
                        key,
                        vars,
                        size,
                        abi,
                        preferred,
                    });
                }
                _ => {}
            }
        }
        Some(spec)
    }

    pub fn entry_for(&self, terms: &Terms, ty: TypeId) -> Option<(&TypeEntry, Vec<u64>)> {
        self.entry_for_in(terms, ty)
    }

    pub(crate) fn entry_for_in<L: TermLookup>(
        &self,
        terms: &L,
        ty: TypeId,
    ) -> Option<(&TypeEntry, Vec<u64>)> {
        let mut best: Option<((bool, usize), &TypeEntry, Vec<u64>)> = None;
        for entry in &self.entries {
            let mut bound = vec![None; entry.vars.len()];
            if !matches_in(
                terms,
                &TypeArg::Type(entry.key),
                &TypeArg::Type(ty),
                &mut bound,
            ) {
                continue;
            }
            let Some(bound) = bound.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let rank = (
                entry.vars.is_empty(),
                terms.term_of(entry.key)?.args().len(),
            );
            if best.as_ref().is_none_or(|(best, ..)| rank >= *best) {
                best = Some((rank, entry, bound));
            }
        }
        best.map(|(_, entry, bound)| (entry, bound))
    }

    pub fn entry_layout(&self, terms: &Terms, ty: TypeId) -> Option<(u64, u64, u64)> {
        self.entry_layout_in(terms, ty)
    }

    pub(crate) fn entry_layout_in<L: TermLookup>(
        &self,
        terms: &L,
        ty: TypeId,
    ) -> Option<(u64, u64, u64)> {
        let (entry, widths) = self.entry_for_in(terms, ty)?;
        let size = eval_in(terms, &entry.size, &widths)?;
        let abi = eval_in(terms, &entry.abi, &widths)?;
        let preferred = match &entry.preferred {
            Some(preferred) => eval_in(terms, preferred, &widths)?,
            None => abi,
        };
        Some((size, abi, preferred))
    }
}

fn encode_type_arg(context: &Context, arg: &TypeArg) -> ExprId {
    match arg {
        TypeArg::Nat(n) => context.expr(ExprView::Int(*n as i64)),
        TypeArg::Type(t) => context.expr(ExprView::Type(*t)),
        TypeArg::Var(idx) => {
            let ctor = context.intern("layout.var");
            let idx_e = context.expr(ExprView::Int(i64::from(*idx)));
            context.expr(ExprView::Term {
                name: ctor,
                args: Box::new([idx_e]),
            })
        }
        _ => context.expr(ExprView::Int(0)),
    }
}

fn decode_type_arg(context: &Context, expr: ExprId) -> Option<TypeArg> {
    let ir = context.view();
    match ir.expr(expr) {
        ExprView::Int(n) => u64::try_from(n).ok().map(TypeArg::Nat),
        ExprView::Type(t) => Some(TypeArg::Type(t)),
        ExprView::Term { name, args }
            if context.resolve(name) == "layout.var" && args.len() == 1 =>
        {
            match ir.expr(args[0]) {
                ExprView::Int(idx) => u32::try_from(idx).ok().map(TypeArg::Var),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(crate) trait TermLookup {
    fn term_of(&self, id: TypeId) -> Option<crate::ty::TypeTerm>;
    fn ctor_of(&self, dialect: &str, name: &str) -> Option<crate::ty::CtorId>;
}

impl TermLookup for Terms {
    fn term_of(&self, id: TypeId) -> Option<crate::ty::TypeTerm> {
        Some(self.term(id))
    }

    fn ctor_of(&self, dialect: &str, name: &str) -> Option<crate::ty::CtorId> {
        self.ctor_named(dialect, name)
    }
}

fn matches_in<L: TermLookup>(
    terms: &L,
    key: &TypeArg,
    ty: &TypeArg,
    bound: &mut [Option<u64>],
) -> bool {
    match (key, ty) {
        (TypeArg::Var(index), TypeArg::Nat(width)) => {
            let slot = &mut bound[*index as usize];
            *slot.get_or_insert(*width) == *width
        }
        (TypeArg::Type(key), TypeArg::Type(ty)) if key == ty => true,
        (TypeArg::Type(key), TypeArg::Type(ty)) => {
            let (Some(key), Some(ty)) = (terms.term_of(*key), terms.term_of(*ty)) else {
                return false;
            };
            key.ctor() == ty.ctor()
                && key.args().len() <= ty.args().len()
                && key
                    .args()
                    .iter()
                    .zip(ty.args())
                    .all(|(key, ty)| matches_in(terms, key, ty, bound))
        }
        (TypeArg::List(keys), TypeArg::List(tys)) => {
            keys.len() == tys.len()
                && keys
                    .iter()
                    .zip(tys.iter())
                    .all(|(key, ty)| matches_in(terms, key, ty, bound))
        }
        (key, ty) => key == ty,
    }
}

pub fn eval(terms: &Terms, arg: &TypeArg, widths: &[u64]) -> Option<u64> {
    eval_in(terms, arg, widths)
}

fn eval_in<L: TermLookup>(terms: &L, arg: &TypeArg, widths: &[u64]) -> Option<u64> {
    match arg {
        TypeArg::Nat(n) => Some(*n),
        TypeArg::Var(index) => widths.get(*index as usize).copied(),
        TypeArg::Type(id) => {
            let term = terms.term_of(*id)?;
            let args = match term.args() {
                [TypeArg::List(items)] if term.ctor() == ctor::NAT_ADD => items,
                args => args,
            };
            let values = args
                .iter()
                .map(|arg| eval_in(terms, arg, widths))
                .collect::<Option<Vec<_>>>()?;
            match (term.ctor(), values.as_slice()) {
                (ctor, values) if ctor == ctor::NAT_ADD => Some(values.iter().sum()),
                (ctor, &[a, b]) if Some(ctor) == terms.ctor_of("nat", "align_to") => align_to(a, b),
                (ctor, &[a, b]) if Some(ctor) == terms.ctor_of("nat", "min") => Some(a.min(b)),
                (ctor, &[a, b]) if Some(ctor) == terms.ctor_of("nat", "max") => Some(a.max(b)),
                (ctor, &[a]) if Some(ctor) == terms.ctor_of("nat", "pow2_ceil") => {
                    a.checked_next_power_of_two()
                }
                _ => None,
            }
        }
        _ => None,
    }
}

pub(crate) fn align_to(value: u64, align: u64) -> Option<u64> {
    if align == 0 {
        return Some(value);
    }
    value.div_ceil(align).checked_mul(align)
}

impl crate::Speculatable for SizeOfOp {}
impl crate::Speculatable for AlignOfOp {}
impl crate::Speculatable for OffsetOfOp {}
crate::register_op_interface!(SizeOfOp, crate::Speculatable);
crate::register_op_interface!(AlignOfOp, crate::Speculatable);
crate::register_op_interface!(OffsetOfOp, crate::Speculatable);

/// `layout.sizeof(ty) : !i<width>`.
pub fn size_of(context: &Context, ty: TypeId, width: u32) -> SizeOfOpBuilder {
    SizeOfOpBuilder::new(context)
        .ty(ty)
        .result_type(crate::builtin::IntegerType::new(context, u64::from(width)))
}

/// `layout.offsetof(ty, field) : !i<width>`.
pub fn offset_of(context: &Context, ty: TypeId, field: &str, width: u32) -> OffsetOfOpBuilder {
    OffsetOfOpBuilder::new(context)
        .ty(ty)
        .str(field)
        .result_type(crate::builtin::IntegerType::new(context, u64::from(width)))
}

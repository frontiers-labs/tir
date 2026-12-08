//! Build-time SMT verification of complementary conditional branch pairs
//! (`takes_branch(A) == !takes_branch(B)`) directly from TMDL `behavior` trees.

use std::collections::{BTreeMap, BTreeSet};

use graphlog_core::ops::smt::{SatResult, SmtBudget, SmtEngine, SmtOpKind, SmtSchema};
use graphlog_core::ops::table as table_ops;
use graphlog_core::{CtorId, CtorSchema, Table, Type};

use super::{Domain, InstrEffect, Sem, TargetIsa, TmdlInstr};

struct SmtCtx {
    table: Table,
    schema: SmtSchema,
    sym: CtorId,
    bv_const: CtorId,
    not: CtorId,
    and: CtorId,
    or: CtorId,
    xor: CtorId,
    eq: CtorId,
    ne: CtorId,
    ite: CtorId,
    bv_add: CtorId,
    bv_sub: CtorId,
    bv_neg: CtorId,
    bv_ult: CtorId,
    bv_ule: CtorId,
    bv_ugt: CtorId,
    bv_uge: CtorId,
    bv_slt: CtorId,
    bv_sle: CtorId,
    bv_sgt: CtorId,
    bv_sge: CtorId,
    bv_extract: CtorId,
    bv_zext: CtorId,
    bv_sext: CtorId,
    sym_tags: BTreeMap<String, u32>,
}

impl SmtCtx {
    fn new() -> Self {
        let mut b = Table::builder("BranchInvSmt");
        let mut schema = SmtSchema::new();

        let mut add = |name: &str, keys: &[Type], kind: SmtOpKind| -> CtorId {
            let id = b.add_ctor(CtorSchema::function(name, keys.to_vec(), Type::Node));
            schema.bind(kind, id);
            id
        };

        let sym = add("sym", &[Type::Nat, Type::Nat], SmtOpKind::Sym);
        let bv_const = add("bv_const", &[Type::Nat, Type::Int], SmtOpKind::BvConst);
        let not = add("not", &[Type::Node], SmtOpKind::Not);
        let and = add("and", &[Type::Node, Type::Node], SmtOpKind::And);
        let or = add("or", &[Type::Node, Type::Node], SmtOpKind::Or);
        let xor = add("xor", &[Type::Node, Type::Node], SmtOpKind::Xor);
        let eq = add("eq", &[Type::Node, Type::Node], SmtOpKind::Eq);
        let ne = add("ne", &[Type::Node, Type::Node], SmtOpKind::Ne);
        let ite = add("ite", &[Type::Node, Type::Node, Type::Node], SmtOpKind::Ite);
        let bv_add = add("bv_add", &[Type::Node, Type::Node], SmtOpKind::BvAdd);
        let bv_sub = add("bv_sub", &[Type::Node, Type::Node], SmtOpKind::BvSub);
        let bv_neg = add("bv_neg", &[Type::Node], SmtOpKind::BvNeg);
        let bv_ult = add("bv_ult", &[Type::Node, Type::Node], SmtOpKind::BvULt);
        let bv_ule = add("bv_ule", &[Type::Node, Type::Node], SmtOpKind::BvULe);
        let bv_ugt = add("bv_ugt", &[Type::Node, Type::Node], SmtOpKind::BvUGt);
        let bv_uge = add("bv_uge", &[Type::Node, Type::Node], SmtOpKind::BvUGe);
        let bv_slt = add("bv_slt", &[Type::Node, Type::Node], SmtOpKind::BvSLt);
        let bv_sle = add("bv_sle", &[Type::Node, Type::Node], SmtOpKind::BvSLe);
        let bv_sgt = add("bv_sgt", &[Type::Node, Type::Node], SmtOpKind::BvSGt);
        let bv_sge = add("bv_sge", &[Type::Node, Type::Node], SmtOpKind::BvSGe);
        let bv_extract = add(
            "bv_extract",
            &[Type::Node, Type::Nat, Type::Nat],
            SmtOpKind::BvExtract,
        );
        let bv_zext = add("bv_zext", &[Type::Node, Type::Nat], SmtOpKind::BvZExt);
        let bv_sext = add("bv_sext", &[Type::Node, Type::Nat], SmtOpKind::BvSExt);

        Self {
            table: b.build(),
            schema,
            sym,
            bv_const,
            not,
            and,
            or,
            xor,
            eq,
            ne,
            ite,
            bv_add,
            bv_sub,
            bv_neg,
            bv_ult,
            bv_ule,
            bv_ugt,
            bv_uge,
            bv_slt,
            bv_sle,
            bv_sgt,
            bv_sge,
            bv_extract,
            bv_zext,
            bv_sext,
            sym_tags: BTreeMap::new(),
        }
    }

    fn mk(&mut self, ctor: CtorId, keys: &[u32]) -> Option<u32> {
        let (_, out) = table_ops::insert(&mut self.table, ctor, keys, None, &[]).ok()?;
        Some(out)
    }

    fn mk_sym(&mut self, name: &str, width: u32) -> Option<u32> {
        let next = self.sym_tags.len() as u32;
        let tag = *self.sym_tags.entry(name.to_owned()).or_insert(next);
        self.mk(self.sym, &[width.max(1), tag])
    }

    fn mk_const(&mut self, val: i64, width: u32) -> Option<u32> {
        let iv = self.table.intern_int(val);
        self.mk(self.bv_const, &[width.max(1), iv])
    }

    fn infer_width(&self, sem: &Sem, isa: &TargetIsa) -> Option<u32> {
        match sem {
            Sem::Param(_, dom) => dom.bit_width(),
            Sem::Const(_, w) => Some((*w).max(1)),
            Sem::Dynamic(name) => {
                if let Some((cls, _)) = name.split_once("::")
                    && let Some(rc) = isa.rcs.get(cls)
                {
                    // Individual flag fields in status flag classes are 1-bit unless sliced wider.
                    return Some(if rc.is_status_flag { 1 } else { rc.bits.max(1) });
                }
                Some(1)
            }
            Sem::Op(nm, args) => match nm.as_str() {
                "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt" | "ULe" | "UGt" | "UGe" => Some(1),
                "Not" | "Neg" => args.first().and_then(|a| self.infer_width(a, isa)),
                "And" | "Or" | "Xor" | "Add" | "Sub" => args
                    .first()
                    .and_then(|a| self.infer_width(a, isa))
                    .or_else(|| args.get(1).and_then(|b| self.infer_width(b, isa))),
                "If" => args
                    .get(1)
                    .and_then(|t| self.infer_width(t, isa))
                    .or_else(|| args.get(2).and_then(|e| self.infer_width(e, isa))),
                "Extract" => {
                    if let [_, Sem::Const(hi, _), Sem::Const(lo, _)] = args.as_slice()
                        && *hi >= *lo
                    {
                        Some((*hi - *lo + 1) as u32)
                    } else {
                        None
                    }
                }
                "ZExt" | "SExt" => {
                    if let [_, Sem::Const(tw, _)] = args.as_slice() {
                        Some((*tw).max(1) as u32)
                    } else {
                        None
                    }
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn lower_sem(&mut self, sem: &Sem, isa: &TargetIsa, hint_width: Option<u32>) -> Option<u32> {
        match sem {
            Sem::Param(i, dom) => {
                let w = dom.bit_width().or(hint_width)?;
                self.mk_sym(&format!("p{i}_{w}"), w)
            }
            Sem::Const(v, w) => {
                let width = if *w > 0 { *w } else { hint_width.unwrap_or(1) };
                self.mk_const(*v, width)
            }
            Sem::Dynamic(name) => {
                let w = hint_width
                    .or_else(|| self.infer_width(sem, isa))
                    .unwrap_or(1);
                self.mk_sym(&format!("d_{name}_{w}"), w)
            }
            Sem::Op(nm, args) => match nm.as_str() {
                "Not" if args.len() == 1 => {
                    let a = self.lower_sem(&args[0], isa, hint_width)?;
                    self.mk(self.not, &[a])
                }
                "Neg" if args.len() == 1 => {
                    let a = self.lower_sem(&args[0], isa, hint_width)?;
                    self.mk(self.bv_neg, &[a])
                }
                "And" | "Or" | "Xor" | "Add" | "Sub" if args.len() == 2 => {
                    let w = self
                        .infer_width(&args[0], isa)
                        .or_else(|| self.infer_width(&args[1], isa))
                        .or(hint_width);
                    let a = self.lower_sem(&args[0], isa, w)?;
                    let b = self.lower_sem(&args[1], isa, w)?;
                    let ctor = match nm.as_str() {
                        "And" => self.and,
                        "Or" => self.or,
                        "Xor" => self.xor,
                        "Add" => self.bv_add,
                        "Sub" => self.bv_sub,
                        _ => unreachable!(),
                    };
                    self.mk(ctor, &[a, b])
                }
                "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt" | "ULe" | "UGt" | "UGe"
                    if args.len() == 2 =>
                {
                    let w = self
                        .infer_width(&args[0], isa)
                        .or_else(|| self.infer_width(&args[1], isa))?;
                    let a = self.lower_sem(&args[0], isa, Some(w))?;
                    let b = self.lower_sem(&args[1], isa, Some(w))?;
                    let ctor = match nm.as_str() {
                        "Eq" => self.eq,
                        "Ne" => self.ne,
                        "Lt" => self.bv_slt,
                        "Le" => self.bv_sle,
                        "Gt" => self.bv_sgt,
                        "Ge" => self.bv_sge,
                        "ULt" => self.bv_ult,
                        "ULe" => self.bv_ule,
                        "UGt" => self.bv_ugt,
                        "UGe" => self.bv_uge,
                        _ => unreachable!(),
                    };
                    self.mk(ctor, &[a, b])
                }
                "If" if args.len() == 3 => {
                    let w = self
                        .infer_width(&args[1], isa)
                        .or_else(|| self.infer_width(&args[2], isa))
                        .or(hint_width)?;
                    let c = self.lower_sem(&args[0], isa, Some(1))?;
                    let t = self.lower_sem(&args[1], isa, Some(w))?;
                    let e = self.lower_sem(&args[2], isa, Some(w))?;
                    self.mk(self.ite, &[c, t, e])
                }
                "Extract" if args.len() == 3 => {
                    let Sem::Const(hi, _) = args[1] else {
                        return None;
                    };
                    let Sem::Const(lo, _) = args[2] else {
                        return None;
                    };
                    if hi < lo || lo < 0 {
                        return None;
                    }
                    let src_w = self
                        .infer_width(&args[0], isa)
                        .unwrap_or((hi + 1) as u32)
                        .max((hi + 1) as u32);
                    let src = self.lower_sem(&args[0], isa, Some(src_w))?;
                    self.mk(self.bv_extract, &[src, hi as u32, lo as u32])
                }
                "ZExt" | "SExt" if args.len() == 2 => {
                    let Sem::Const(tw, _) = args[1] else {
                        return None;
                    };
                    let src = self.lower_sem(&args[0], isa, None)?;
                    let ctor = if nm == "SExt" {
                        self.bv_sext
                    } else {
                        self.bv_zext
                    };
                    self.mk(ctor, &[src, tw as u32])
                }
                // Refuse any floating-point / unknown op so NaN-sensitive pairs are never falsely inverted.
                _ => None,
            },
            _ => None,
        }
    }

    fn coerce_bool(&mut self, sem: &Sem, node: u32, isa: &TargetIsa) -> Option<u32> {
        let w = self.infer_width(sem, isa).unwrap_or(1);
        if w == 1 {
            // If it's a 1-bit bitvector symbol/extract rather than boolean comparison, compare != 0.
            let is_bool_expr = matches!(
                sem,
                Sem::Op(nm, _)
                    if matches!(
                        nm.as_str(),
                        "Eq" | "Ne"
                            | "Lt"
                            | "Le"
                            | "Gt"
                            | "Ge"
                            | "ULt"
                            | "ULe"
                            | "UGt"
                            | "UGe"
                            | "Not"
                            | "And"
                            | "Or"
                            | "Xor"
                    )
            );
            if is_bool_expr {
                return Some(node);
            }
        }
        let zero = self.mk_const(0, w)?;
        self.mk(self.ne, &[node, zero])
    }
}

struct BranchCandidate<'a> {
    instr: &'a TmdlInstr,
    flag_reg: Option<&'a str>,
    cond: &'a Sem,
    target_attr: &'a str,
}

fn same_branch_signature(a: &BranchCandidate<'_>, b: &BranchCandidate<'_>) -> bool {
    if a.instr.rust_name == b.instr.rust_name
        || a.flag_reg != b.flag_reg
        || a.target_attr != b.target_attr
        || a.instr.uses.len() != b.instr.uses.len()
        || a.instr.pin_uses != b.instr.pin_uses
        || a.instr.features != b.instr.features
        || a.instr.base != b.instr.base
    {
        return false;
    }
    a.instr
        .uses
        .iter()
        .zip(b.instr.uses.iter())
        .all(|(ua, ub)| ua.0 == ub.0 && ua.1 == ub.1 && ua.2 == ub.2)
}

// Prove complementary conditional branch pairs `(op_a, op_b)` using `graphlog_core::ops::smt`.
pub(crate) fn synthesize_branch_inverses(isa: &TargetIsa) -> Vec<(String, String)> {
    let mut cands: Vec<BranchCandidate<'_>> = Vec::new();
    let mut seen_names: BTreeSet<(&str, Option<&str>)> = BTreeSet::new();

    for instr in &isa.instrs {
        // Only consider primary unpinned forms (pinned forms share the same Rust op).
        if !instr.pin_uses.is_empty() {
            continue;
        }
        match &instr.effect {
            InstrEffect::Branch(cond, ta) => {
                if seen_names.insert((&instr.rust_name, instr.base.as_deref())) {
                    cands.push(BranchCandidate {
                        instr,
                        flag_reg: None,
                        cond,
                        target_attr: ta,
                    });
                }
            }
            InstrEffect::FlagBranch(freg, cond, ta) => {
                if seen_names.insert((&instr.rust_name, instr.base.as_deref())) {
                    cands.push(BranchCandidate {
                        instr,
                        flag_reg: Some(freg),
                        cond,
                        target_attr: ta,
                    });
                }
            }
            _ => {}
        }
    }

    let mut pairs: BTreeSet<(String, String)> = BTreeSet::new();
    let mut smt_ctx = SmtCtx::new();
    let mut engine = SmtEngine::new();
    let budget = SmtBudget {
        max_conflicts: 8_192,
        max_aig_nodes: 32_768,
    };

    for i in 0..cands.len() {
        for j in (i + 1)..cands.len() {
            let a = &cands[i];
            let b = &cands[j];
            if !same_branch_signature(a, b) {
                continue;
            }
            // Skip any candidate whose uses include floating-point operands directly.
            if a.instr
                .uses
                .iter()
                .any(|u| matches!(u.2, Domain::Float(_) | Domain::Vec(_, _, true)))
            {
                continue;
            }
            let Some(na) = smt_ctx.lower_sem(a.cond, isa, Some(1)) else {
                continue;
            };
            let Some(nb) = smt_ctx.lower_sem(b.cond, isa, Some(1)) else {
                continue;
            };
            let Some(ba) = smt_ctx.coerce_bool(a.cond, na, isa) else {
                continue;
            };
            let Some(bb) = smt_ctx.coerce_bool(b.cond, nb, isa) else {
                continue;
            };
            let Some(not_bb) = smt_ctx.mk(smt_ctx.not, &[bb]) else {
                continue;
            };
            // Check validity of `ba == !bb` (i.e. `!(ba == !bb)` is Unsat).
            let Some(equiv) = smt_ctx.mk(smt_ctx.eq, &[ba, not_bb]) else {
                continue;
            };
            let Ok(outcome) =
                engine.check(&smt_ctx.table, &smt_ctx.schema, equiv, &[], true, budget)
            else {
                continue;
            };
            if outcome.verdict == SatResult::Unsat {
                pairs.insert((a.instr.rust_name.clone(), b.instr.rust_name.clone()));
                pairs.insert((b.instr.rust_name.clone(), a.instr.rust_name.clone()));
            }
        }
    }

    pairs.into_iter().collect()
}

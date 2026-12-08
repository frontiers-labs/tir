//! Reflect Graphlog `Operation` definitions from `core/defs/lib.glog` into `SourceCatalog`.

use std::collections::BTreeSet;
use std::path::Path;

use crate::error::TMDLError;

use super::{Domain, IrPat, Sem, SourceCatalog, SourceOp, TargetIsa, TypeCtors};

const INT_PREDS: &[(&str, &str)] = &[
    ("eq", "Eq"),
    ("ne", "Ne"),
    ("slt", "Lt"),
    ("sle", "Le"),
    ("sgt", "Gt"),
    ("sge", "Ge"),
    ("ult", "ULt"),
    ("ule", "ULe"),
    ("ugt", "UGt"),
    ("uge", "UGe"),
];

const FP_PREDS: &[(&str, &str)] = &[
    ("oeq", "FEq"),
    ("une", "FNe"),
    ("olt", "FLt"),
    ("ole", "FLe"),
    ("ogt", "FGt"),
    ("oge", "FGe"),
];

const FP_ROUND_MODES: &[(&str, i64)] = &[
    ("nearest_even", 0),
    ("toward_zero", 1),
    ("toward_negative", 2),
    ("toward_positive", 3),
    ("nearest_away", 4),
];

fn matches_glob(name: &str, globs: &[String]) -> bool {
    globs.iter().any(|raw| {
        let g = raw
            .strip_prefix("tir::")
            .or_else(|| raw.strip_prefix("core::"))
            .unwrap_or(raw);
        g.strip_suffix("::*").map_or(g == "*" || name == g, |p| {
            name.strip_prefix(p).is_some_and(|r| r.starts_with("::"))
        })
    })
}

fn push_op(ops: &mut Vec<SourceOp>, id: String, pat: IrPat, sem: Sem, pure: bool) {
    ops.push(SourceOp {
        id,
        pat,
        sem,
        has_state_in: !pure,
        has_state_out: !pure,
        num_successors: 0,
        is_pure: pure,
    });
}

pub(crate) fn reflect_source_ops(
    glog_root: &Path,
    op_globs: &[String],
    isa: &TargetIsa,
) -> Result<SourceCatalog, TMDLError> {
    let checked = graphlog_lang::compile_file(glog_root)
        .map_err(|e| TMDLError::Codegen(format!("compile {}: {e}", glog_root.display())))?;
    let all_ops = checked.defs_of_type("Operation", None);
    let mut ops = Vec::new();
    let ptr_widths: Vec<u32> = if isa.ptr_widths.is_empty() {
        vec![isa.ptr_bits]
    } else {
        isa.ptr_widths.clone()
    };
    let int_widths: &[u32] = if ptr_widths.contains(&64) {
        &[8, 16, 32, 64]
    } else {
        &[8, 16, 32]
    };

    for def_name in all_ops {
        if !matches_glob(&def_name, op_globs) {
            continue;
        }
        let expr = checked
            .emit_def_rust_expr(&def_name)
            .map_err(|e| TMDLError::Codegen(format!("reflect `{def_name}`: {e}")))?;
        let Some(full_name) = extract_quoted_name(&expr) else {
            continue;
        };
        if full_name.is_empty() {
            continue;
        }
        let (dialect, op_name) = full_name
            .split_once('.')
            .unwrap_or(("builtin", full_name.as_str()));
        add_ops_for_name(
            &full_name,
            dialect,
            op_name,
            int_widths,
            &ptr_widths,
            isa,
            &mut ops,
        );
    }

    Ok(SourceCatalog {
        ops,
        reg_consumers: BTreeSet::new(),
        passthroughs: BTreeSet::new(),
        const_ops: BTreeSet::new(),
        comm_ops: BTreeSet::new(),
        vec_comm_ops: BTreeSet::new(),
        comm_attr_ops: BTreeSet::new(),
        type_ctors: TypeCtors {
            ptr: Some(("ptr".to_owned(), "p".to_owned())),
            vector: Some(("vector".to_owned(), "v".to_owned())),
            fp_comp: Some(("fp".to_owned(), "computation".to_owned())),
        },
    })
}

fn add_ops_for_name(
    full_name: &str,
    dialect: &str,
    op_name: &str,
    int_widths: &[u32],
    ptr_widths: &[u32],
    isa: &TargetIsa,
    ops: &mut Vec<SourceOp>,
) {
    match dialect {
        "builtin" => add_builtin_ops(full_name, dialect, op_name, int_widths, ops),
        "cfg" => add_cfg_ops(full_name, dialect, op_name, int_widths, ops),
        "ptr" => add_ptr_ops(
            full_name, dialect, op_name, int_widths, ptr_widths, isa, ops,
        ),
        "fp" => add_fp_ops(full_name, dialect, op_name, int_widths, isa, ops),
        "vector" => add_vec_ops(full_name, dialect, op_name, isa, ops),
        _ => {}
    }
}

fn add_builtin_ops(
    full_name: &str,
    dialect: &str,
    op_name: &str,
    int_widths: &[u32],
    ops: &mut Vec<SourceOp>,
) {
    let bin_kind = match full_name {
        "builtin.addi" => Some("Add"),
        "builtin.subi" => Some("Sub"),
        "builtin.muli" => Some("Mul"),
        "builtin.andi" => Some("And"),
        "builtin.ori" => Some("Or"),
        "builtin.xori" => Some("Xor"),
        "builtin.shli" => Some("Shl"),
        "builtin.shrui" => Some("LShr"),
        "builtin.shrsi" => Some("AShr"),
        "builtin.divsi" => Some("SDiv"),
        "builtin.divui" => Some("UDiv"),
        "builtin.remsi" => Some("SRem"),
        "builtin.remui" => Some("URem"),
        _ => None,
    };
    if let Some(kind) = bin_kind {
        for &w in int_widths {
            let dom = Domain::Bits(w);
            push_op(
                ops,
                format!("{dialect}_{op_name}_i{w}"),
                IrPat::op(
                    dialect,
                    op_name,
                    dom,
                    vec![IrPat::Var(0, dom), IrPat::Var(1, dom)],
                ),
                Sem::op(kind, vec![Sem::Param(0, dom), Sem::Param(1, dom)]),
                true,
            );
        }
        return;
    }
    match full_name {
        "builtin.constant" => {
            for &w in [1u32].iter().chain(int_widths.iter()) {
                let dom = Domain::Bits(w);
                push_op(
                    ops,
                    format!("builtin_constant_i{w}"),
                    IrPat::op(dialect, op_name, dom, vec![IrPat::Const(dom)]),
                    Sem::ConstParam(w),
                    true,
                );
            }
        }
        "builtin.extsi" | "builtin.extui" => {
            let kind = if full_name == "builtin.extsi" {
                "SExt"
            } else {
                "ZExt"
            };
            let mut src_ws = vec![1u32];
            src_ws.extend_from_slice(int_widths);
            for &sw in &src_ws {
                for &dw in int_widths {
                    if dw > sw {
                        let (sdom, ddom) = (Domain::Bits(sw), Domain::Bits(dw));
                        push_op(
                            ops,
                            format!("{dialect}_{op_name}_i{sw}_i{dw}"),
                            IrPat::op(dialect, op_name, ddom, vec![IrPat::Var(0, sdom)]),
                            Sem::op(
                                kind,
                                vec![Sem::Param(0, sdom), Sem::Const(i64::from(dw), 32)],
                            ),
                            true,
                        );
                    }
                }
            }
        }
        "builtin.trunci" => {
            let mut dst_ws = vec![1u32];
            dst_ws.extend_from_slice(int_widths);
            for &sw in int_widths {
                for &dw in &dst_ws {
                    if sw > dw {
                        let (sdom, ddom) = (Domain::Bits(sw), Domain::Bits(dw));
                        push_op(
                            ops,
                            format!("builtin_trunci_i{sw}_i{dw}"),
                            IrPat::op(dialect, op_name, ddom, vec![IrPat::Var(0, sdom)]),
                            Sem::op(
                                "Trunc",
                                vec![Sem::Param(0, sdom), Sem::Const(i64::from(dw), 32)],
                            ),
                            true,
                        );
                    }
                }
            }
        }
        "builtin.bitcast" => {
            for &w in &[32u32, 64] {
                if !int_widths.contains(&w) {
                    continue;
                }
                let idom = Domain::Bits(w);
                let fdom = Domain::Float(w);
                push_op(
                    ops,
                    format!("builtin_bitcast_i{w}_f{w}"),
                    IrPat::op(dialect, op_name, fdom, vec![IrPat::Var(0, idom)]),
                    Sem::op("Bitcast", vec![Sem::Param(0, idom)]),
                    true,
                );
                push_op(
                    ops,
                    format!("builtin_bitcast_f{w}_i{w}"),
                    IrPat::op(dialect, op_name, idom, vec![IrPat::Var(0, fdom)]),
                    Sem::op("Bitcast", vec![Sem::Param(0, fdom)]),
                    true,
                );
            }
        }
        "builtin.cmpi" => {
            for &w in int_widths {
                let dom = Domain::Bits(w);
                for &(pred_name, sem_k) in INT_PREDS {
                    push_op(
                        ops,
                        format!("builtin_cmpi_{pred_name}_i{w}"),
                        IrPat::Op(
                            dialect.to_owned(),
                            op_name.to_owned(),
                            Some(("predicate".to_owned(), pred_name.to_owned())),
                            None,
                            Domain::Bits(1),
                            vec![IrPat::Var(0, dom), IrPat::Var(1, dom)],
                            false,
                        ),
                        Sem::op(sem_k, vec![Sem::Param(0, dom), Sem::Param(1, dom)]),
                        true,
                    );
                }
            }
        }
        _ => {}
    }
}

fn add_cfg_ops(
    full_name: &str,
    dialect: &str,
    op_name: &str,
    int_widths: &[u32],
    ops: &mut Vec<SourceOp>,
) {
    match full_name {
        "cfg.br" => ops.push(SourceOp {
            id: "cfg_br".to_owned(),
            pat: IrPat::op(dialect, op_name, Domain::Ctrl, Vec::new()),
            sem: Sem::Jump,
            has_state_in: false,
            has_state_out: false,
            num_successors: 1,
            is_pure: false,
        }),
        "cfg.cond_br" => {
            for &w in int_widths {
                let dom = Domain::Bits(w);
                for &(pred_name, sem_k) in INT_PREDS {
                    let cmp_pat = IrPat::Op(
                        "builtin".to_owned(),
                        "cmpi".to_owned(),
                        Some(("predicate".to_owned(), pred_name.to_owned())),
                        None,
                        Domain::Bits(1),
                        vec![IrPat::Var(0, dom), IrPat::Var(1, dom)],
                        false,
                    );
                    ops.push(SourceOp {
                        id: format!("cfg_cond_br_cmpi_{pred_name}_i{w}"),
                        pat: IrPat::op(dialect, op_name, Domain::Ctrl, vec![cmp_pat]),
                        sem: Sem::Branch(Box::new(Sem::op(
                            sem_k,
                            vec![Sem::Param(0, dom), Sem::Param(1, dom)],
                        ))),
                        has_state_in: false,
                        has_state_out: false,
                        num_successors: 2,
                        is_pure: false,
                    });
                }
            }
            let bdom = Domain::Bits(1);
            ops.push(SourceOp {
                id: "cfg_cond_br_i1".to_owned(),
                pat: IrPat::op(dialect, op_name, Domain::Ctrl, vec![IrPat::Var(0, bdom)]),
                sem: Sem::Branch(Box::new(Sem::Param(0, bdom))),
                has_state_in: false,
                has_state_out: false,
                num_successors: 2,
                is_pure: false,
            });
            for &(pred_name, sem_k) in &[
                ("eq", "Eq"),
                ("ne", "Ne"),
                ("ult", "ULt"),
                ("ule", "ULe"),
                ("ugt", "UGt"),
                ("uge", "UGe"),
            ] {
                let pdom = Domain::Ptr(64);
                let cmp_pat = IrPat::Op(
                    "ptr".to_owned(),
                    "cmp".to_owned(),
                    Some(("predicate".to_owned(), pred_name.to_owned())),
                    None,
                    Domain::Bits(1),
                    vec![IrPat::Var(0, pdom), IrPat::Var(1, pdom)],
                    false,
                );
                ops.push(SourceOp {
                    id: format!("cfg_cond_br_ptr_cmp_{pred_name}_p64"),
                    pat: IrPat::op(dialect, op_name, Domain::Ctrl, vec![cmp_pat]),
                    sem: Sem::Branch(Box::new(Sem::op(
                        sem_k,
                        vec![Sem::Param(0, pdom), Sem::Param(1, pdom)],
                    ))),
                    has_state_in: false,
                    has_state_out: false,
                    num_successors: 2,
                    is_pure: false,
                });
            }
        }
        _ => {}
    }
}

fn add_ptr_ops(
    full_name: &str,
    dialect: &str,
    op_name: &str,
    int_widths: &[u32],
    ptr_widths: &[u32],
    isa: &TargetIsa,
    ops: &mut Vec<SourceOp>,
) {
    for &pw in ptr_widths {
        let pdom = Domain::Ptr(pw);
        let idom = Domain::Bits(pw);
        match full_name {
            "ptr.load" => {
                let doms: Vec<(String, Domain, u32)> = int_widths
                    .iter()
                    .map(|&w| (format!("i{w}"), Domain::Bits(w), w / 8))
                    .chain(
                        isa.float_widths
                            .iter()
                            .map(|&w| (format!("f{w}"), Domain::Float(w), w / 8)),
                    )
                    .chain(std::iter::once(("ptr".to_owned(), pdom, pw / 8)))
                    .collect();
                for (tag, dom, bytes) in doms {
                    push_op(
                        ops,
                        format!("ptr_load_p{pw}_{tag}"),
                        IrPat::op(dialect, op_name, dom, vec![IrPat::Var(0, pdom)]),
                        Sem::Load(Box::new(Sem::Param(0, pdom)), bytes, dom),
                        false,
                    );
                }
            }
            "ptr.store" => {
                let doms: Vec<(String, Domain, u32)> = int_widths
                    .iter()
                    .map(|&w| (format!("i{w}"), Domain::Bits(w), w / 8))
                    .chain(
                        isa.float_widths
                            .iter()
                            .map(|&w| (format!("f{w}"), Domain::Float(w), w / 8)),
                    )
                    .chain(std::iter::once(("ptr".to_owned(), pdom, pw / 8)))
                    .collect();
                for (tag, dom, bytes) in doms {
                    push_op(
                        ops,
                        format!("ptr_store_p{pw}_{tag}"),
                        IrPat::op(
                            dialect,
                            op_name,
                            dom,
                            vec![IrPat::Var(0, dom), IrPat::Var(1, pdom)],
                        ),
                        Sem::Store(
                            Box::new(Sem::Param(1, pdom)),
                            bytes,
                            Box::new(Sem::Param(0, dom)),
                        ),
                        false,
                    );
                }
            }
            "ptr.null" => push_op(
                ops,
                format!("ptr_null_p{pw}"),
                IrPat::op(dialect, op_name, pdom, Vec::new()),
                Sem::Const(0, pw),
                true,
            ),
            "ptr.cmp" => {
                for &(pred_name, sem_k) in &[
                    ("eq", "Eq"),
                    ("ne", "Ne"),
                    ("ult", "ULt"),
                    ("ule", "ULe"),
                    ("ugt", "UGt"),
                    ("uge", "UGe"),
                ] {
                    push_op(
                        ops,
                        format!("ptr_cmp_{pred_name}_p{pw}"),
                        IrPat::Op(
                            dialect.to_owned(),
                            op_name.to_owned(),
                            Some(("predicate".to_owned(), pred_name.to_owned())),
                            None,
                            Domain::Bits(1),
                            vec![IrPat::Var(0, pdom), IrPat::Var(1, pdom)],
                            false,
                        ),
                        Sem::op(sem_k, vec![Sem::Param(0, pdom), Sem::Param(1, pdom)]),
                        true,
                    );
                }
            }
            "ptr.ptradd" => push_op(
                ops,
                format!("ptr_ptradd_p{pw}"),
                IrPat::op(
                    dialect,
                    op_name,
                    pdom,
                    vec![IrPat::Var(0, pdom), IrPat::Var(1, idom)],
                ),
                Sem::op("Add", vec![Sem::Param(0, pdom), Sem::Param(1, idom)]),
                true,
            ),
            "ptr.ptrdiff" => push_op(
                ops,
                format!("ptr_ptrdiff_p{pw}"),
                IrPat::op(
                    dialect,
                    op_name,
                    idom,
                    vec![IrPat::Var(0, pdom), IrPat::Var(1, pdom)],
                ),
                Sem::op("Sub", vec![Sem::Param(0, pdom), Sem::Param(1, pdom)]),
                true,
            ),
            _ => {}
        }
    }
}

fn add_fp_ops(
    full_name: &str,
    dialect: &str,
    op_name: &str,
    int_widths: &[u32],
    isa: &TargetIsa,
    ops: &mut Vec<SourceOp>,
) {
    match full_name {
        "fp.add" | "fp.sub" | "fp.mul" | "fp.div" => {
            let kind = match full_name {
                "fp.add" => "FAddRound",
                "fp.sub" => "FSubRound",
                "fp.mul" => "FMulRound",
                _ => "FDivRound",
            };
            for &w in &isa.float_widths {
                let dom = Domain::Float(w);
                for &(rm_name, rm_code) in FP_ROUND_MODES {
                    push_op(
                        ops,
                        format!("{dialect}_{op_name}_f{w}_{rm_name}"),
                        IrPat::Op(
                            dialect.to_owned(),
                            op_name.to_owned(),
                            None,
                            Some(rm_name.to_owned()),
                            dom,
                            vec![IrPat::Var(0, dom), IrPat::Var(1, dom)],
                            false,
                        ),
                        Sem::op(
                            kind,
                            vec![
                                Sem::Param(0, dom),
                                Sem::Param(1, dom),
                                Sem::Const(rm_code, 3),
                            ],
                        ),
                        true,
                    );
                }
            }
        }
        "fp.from_si" | "fp.from_ui" => {
            let kind = if full_name == "fp.from_si" {
                "SIToFPRound"
            } else {
                "UIToFPRound"
            };
            for &iw in &[32u32, 64] {
                if !int_widths.contains(&iw) {
                    continue;
                }
                let idom = Domain::Bits(iw);
                for &fw in &isa.float_widths {
                    let fdom = Domain::Float(fw);
                    push_op(
                        ops,
                        format!("{dialect}_{op_name}_i{iw}_f{fw}"),
                        IrPat::op(dialect, op_name, fdom, vec![IrPat::Var(0, idom)]),
                        Sem::op(kind, vec![Sem::Param(0, idom), Sem::Const(0, 3)]),
                        true,
                    );
                }
            }
        }
        "fp.to_si" | "fp.to_ui" => {
            let kind = if full_name == "fp.to_si" {
                "FPToSIRound"
            } else {
                "FPToUIRound"
            };
            for &fw in &isa.float_widths {
                let fdom = Domain::Float(fw);
                for &iw in &[32u32, 64] {
                    if !int_widths.contains(&iw) {
                        continue;
                    }
                    let idom = Domain::Bits(iw);
                    push_op(
                        ops,
                        format!("{dialect}_{op_name}_f{fw}_i{iw}"),
                        IrPat::op(dialect, op_name, idom, vec![IrPat::Var(0, fdom)]),
                        Sem::op(
                            kind,
                            vec![
                                Sem::Param(0, fdom),
                                Sem::Const(i64::from(iw), 32),
                                Sem::Const(1, 3),
                            ],
                        ),
                        true,
                    );
                }
            }
        }
        "fp.convert" => {
            for &sw in &isa.float_widths {
                for &dw in &isa.float_widths {
                    if sw != dw {
                        let (sdom, ddom) = (Domain::Float(sw), Domain::Float(dw));
                        push_op(
                            ops,
                            format!("fp_convert_f{sw}_f{dw}"),
                            IrPat::op(dialect, op_name, ddom, vec![IrPat::Var(0, sdom)]),
                            Sem::op("FCvtRound", vec![Sem::Param(0, sdom), Sem::Const(0, 3)]),
                            true,
                        );
                    }
                }
            }
        }
        "fp.cmp" => {
            for &w in &isa.float_widths {
                let dom = Domain::Float(w);
                for &(pred_name, sem_k) in FP_PREDS {
                    push_op(
                        ops,
                        format!("fp_cmp_{pred_name}_f{w}"),
                        IrPat::Op(
                            dialect.to_owned(),
                            op_name.to_owned(),
                            Some(("predicate".to_owned(), pred_name.to_owned())),
                            None,
                            Domain::Bits(1),
                            vec![IrPat::Var(0, dom), IrPat::Var(1, dom)],
                            false,
                        ),
                        Sem::op(sem_k, vec![Sem::Param(0, dom), Sem::Param(1, dom)]),
                        true,
                    );
                }
            }
        }
        _ => {}
    }
}

fn add_vec_ops(
    full_name: &str,
    dialect: &str,
    op_name: &str,
    isa: &TargetIsa,
    ops: &mut Vec<SourceOp>,
) {
    let (ik, fk) = match full_name {
        "vector.add" => ("Add", "FAdd"),
        "vector.sub" => ("Sub", "FSub"),
        "vector.mul" => ("Mul", "FMul"),
        _ => return,
    };
    for &(lanes, elem_bits, is_float) in &isa.vec_shapes {
        let dom = Domain::Vec(lanes, elem_bits, is_float);
        let lk = if is_float { fk } else { ik };
        push_op(
            ops,
            format!("{dialect}_{op_name}_{}", dom.tag()),
            IrPat::op(
                dialect,
                op_name,
                dom,
                vec![IrPat::Var(0, dom), IrPat::Var(1, dom)],
            ),
            Sem::op(
                "Map",
                vec![
                    Sem::op("Zip", vec![Sem::Param(0, dom), Sem::Param(1, dom)]),
                    Sem::op(lk, vec![Sem::Arg(0), Sem::Arg(1)]),
                ],
            ),
            true,
        );
    }
}

fn extract_quoted_name(expr: &str) -> Option<String> {
    let start = expr.find("OpDesc::new(\"")? + "OpDesc::new(\"".len();
    let rest = &expr[start..];
    let end = rest.find('"')?;
    Some(rest[..end].to_owned())
}

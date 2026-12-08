//! Build-time synthesis of target helper operations (`reg_copy`, `spill_store`,
//! `spill_load`, `stack_address`, `uncond_jump`, `native_return`, `direct_call`,
//! `indirect_call`, `symbol_address`, `sp_adjust`, `imm32_load`, `return_extension`)
//! strictly from TMDL `instruction.behavior`, `operands`, and `register_class`.

use std::collections::{BTreeMap, HashMap};

use crate::Type;
use crate::ast::{self, BuiltinFunction, Expr, Item};
use crate::utils::{behavior_uses_todo, parse_literal_value, resolve_operands_for_instruction};

use super::{Domain, InstrEffect, Sem, TargetIsa};

pub(crate) type IndirectCallSpec = (String, String, Option<(String, u16)>);
type CopyCand = (u64, bool, String, String, String);
type SpillCand = (u64, u32, String, String, String, String);
type StackAddrCand = (
    bool,
    std::cmp::Reverse<u32>,
    u64,
    String,
    String,
    String,
    String,
);
type ExtCand = (u64, String, String, String, String);

#[derive(Clone, Debug, Default)]
pub(crate) struct SynthesizedHelpers {
    pub native_return: Option<String>,
    pub uncond_jump: Option<(String, String)>,
    pub direct_call: Option<(String, String)>,
    pub indirect_call: Option<IndirectCallSpec>,
    pub symbol_address: Option<(String, String)>,
    pub sp_sub_imm: Option<(String, String, String)>,
    pub sp_add_imm: Option<(String, String, String)>,
    pub imm32_load: Option<(String, String, String, String)>,
    pub stack_address: Option<(String, String, String, String)>,
    pub condition_class: Option<String>,
    /// `(class, rust_name, src_op, dst_op)`
    pub reg_copies: Vec<(String, String, String, String)>,
    /// `(class, store_rust, load_rust, src_op, dst_op, base_op, disp_op)`
    pub spill_accesses: Vec<(String, String, String, String, String, String, String)>,
    /// `(src_class, signed, rust_name, src_op, dst_op, dst_class)`
    pub return_extensions: Vec<(String, bool, String, String, String, String)>,
    /// `(is_float, bits, class_name)` synthesized from TMDL register_class traits.
    pub scalar_classes: Vec<(bool, u32, String)>,
}

// Synthesize all target helper instructions from TMDL AST and reflected `TargetIsa`.
pub(crate) fn synthesize_helpers(files: &[ast::File], isa: &TargetIsa) -> SynthesizedHelpers {
    let mut helpers = SynthesizedHelpers::default();
    let ptr_bytes = isa.ptr_bits / 8;

    let mut items: HashMap<&str, &Item> = HashMap::new();
    let mut rc_parent: BTreeMap<String, String> = BTreeMap::new();
    let mut pc_classes: BTreeMap<String, bool> = BTreeMap::new();
    for item in files.iter().flat_map(|f| &f.items) {
        match item {
            Item::Instruction(i) => {
                items.insert(i.name.as_str(), item);
            }
            Item::Template(t) => {
                items.insert(t.name.as_str(), item);
            }
            Item::RegisterClass(rc) => {
                items.insert(rc.name.as_str(), item);
                if let Some(ref b) = rc.base {
                    rc_parent.insert(rc.name.clone(), b.clone());
                } else if let Some(ref f) = rc.file {
                    rc_parent.insert(rc.name.clone(), f.clone());
                }
                if isa.rcs.get(&rc.name).is_some_and(|r| r.is_pc) {
                    pc_classes.insert(rc.name.clone(), true);
                }
            }
            _ => {}
        }
    }

    let copy_by_class = collect_reg_copies(isa, &items, &rc_parent, &mut helpers);
    collect_spill_accesses(isa, &items, &mut helpers);
    collect_addr_and_imm_helpers(isa, &items, &mut helpers);
    collect_return_ext_and_scalars(isa, &items, &rc_parent, &copy_by_class, &mut helpers);
    collect_control_helpers(files, isa, &items, &pc_classes, ptr_bytes, &mut helpers);
    helpers
}

fn collect_reg_copies(
    isa: &TargetIsa,
    items: &HashMap<&str, &Item>,
    rc_parent: &BTreeMap<String, String>,
    helpers: &mut SynthesizedHelpers,
) -> BTreeMap<String, CopyCand> {
    let mut copy_by_class: BTreeMap<String, CopyCand> = BTreeMap::new();
    for instr in &isa.instrs {
        if !instr.pin_uses.is_empty()
            || !instr.imms.is_empty()
            || instr.uses.len() != 1
            || !instr.has_def
        {
            continue;
        }
        let InstrEffect::Value(dst_cls, _, Sem::Param(0, _)) = &instr.effect else {
            continue;
        };
        let src_op = &instr.uses[0];
        if &src_op.1 != dst_cls {
            continue;
        }
        let Some(Item::Instruction(ast_inst)) = items.get(instr.rust_name.as_str()) else {
            continue;
        };
        let ops = resolve_operands_for_instruction(ast_inst, items);
        let Some((dst_name, _)) = ops
            .iter()
            .find(|(n, ty)| *n != src_op.0 && matches!(ty, Type::Struct(c) if c == dst_cls))
        else {
            continue;
        };
        let cand = (
            instr.cost,
            !instr.clobbers.is_empty(),
            instr.rust_name.clone(),
            src_op.0.clone(),
            dst_name.clone(),
        );
        copy_by_class
            .entry(dst_cls.clone())
            .and_modify(|cur| {
                if (cand.1, cand.0, &cand.2) < (cur.1, cur.0, &cur.2) {
                    *cur = cand.clone();
                }
            })
            .or_insert(cand);
    }

    // Inherit register copy from parent register class for sub-views without direct move.
    let all_rc_names: Vec<String> = isa.rcs.keys().cloned().collect();
    for cls in &all_rc_names {
        if copy_by_class.contains_key(cls) {
            continue;
        }
        let mut cur = cls.as_str();
        while let Some(parent) = rc_parent.get(cur) {
            if let Some(p_copy) = copy_by_class.get(parent).cloned() {
                copy_by_class.insert(cls.clone(), p_copy);
                break;
            }
            cur = parent.as_str();
        }
    }
    for (cls, (_, _, rust_name, src_op, dst_op)) in &copy_by_class {
        helpers.reg_copies.push((
            cls.clone(),
            rust_name.clone(),
            src_op.clone(),
            dst_op.clone(),
        ));
    }
    copy_by_class
}

fn collect_spill_accesses(
    isa: &TargetIsa,
    items: &HashMap<&str, &Item>,
    helpers: &mut SynthesizedHelpers,
) {
    let mut stores_by_class: BTreeMap<String, SpillCand> = BTreeMap::new();
    let mut loads_by_class: BTreeMap<String, SpillCand> = BTreeMap::new();

    for instr in &isa.instrs {
        if !instr.pin_uses.is_empty() || instr.imms.len() != 1 || !instr.clobbers.is_empty() {
            continue;
        }
        let imm_op = &instr.imms[0];
        if !imm_op.2 {
            continue;
        }
        match &instr.effect {
            InstrEffect::Store(_, Sem::Store(addr, bytes, val)) => {
                let Some(base_idx) = match_base_plus_imm(addr) else {
                    continue;
                };
                let Sem::Param(val_idx, _) = val.as_ref() else {
                    continue;
                };
                if instr.uses.len() != 2 || base_idx == *val_idx {
                    continue;
                }
                let (base_op, val_op) = (&instr.uses[base_idx], &instr.uses[*val_idx]);
                if !isa
                    .rcs
                    .get(&base_op.1)
                    .is_some_and(|r| r.is_gpr && r.bits == isa.ptr_bits)
                    || isa.rcs.get(&val_op.1).map_or(0, |r| r.bits) != bytes * 8
                {
                    continue;
                }
                let cand = (
                    instr.cost,
                    imm_op.1,
                    instr.rust_name.clone(),
                    val_op.0.clone(),
                    base_op.0.clone(),
                    imm_op.0.clone(),
                );
                stores_by_class
                    .entry(val_op.1.clone())
                    .and_modify(|cur| {
                        if (std::cmp::Reverse(cand.1), cand.0, &cand.2)
                            < (std::cmp::Reverse(cur.1), cur.0, &cur.2)
                        {
                            *cur = cand.clone();
                        }
                    })
                    .or_insert(cand);
            }
            InstrEffect::Value(dst_cls, _, Sem::Load(addr, bytes, _)) => {
                if instr.uses.len() != 1 || match_base_plus_imm(addr) != Some(0) {
                    continue;
                }
                let base_op = &instr.uses[0];
                if !isa
                    .rcs
                    .get(&base_op.1)
                    .is_some_and(|r| r.is_gpr && r.bits == isa.ptr_bits)
                    || isa.rcs.get(dst_cls).map_or(0, |r| r.bits) != bytes * 8
                {
                    continue;
                }
                let Some(Item::Instruction(ast_inst)) = items.get(instr.rust_name.as_str()) else {
                    continue;
                };
                let ops = resolve_operands_for_instruction(ast_inst, items);
                let Some((dst_name, _)) = ops.iter().find(|(n, ty)| {
                    *n != base_op.0
                        && *n != imm_op.0
                        && matches!(ty, Type::Struct(c) if c == dst_cls)
                }) else {
                    continue;
                };
                let cand = (
                    instr.cost,
                    imm_op.1,
                    instr.rust_name.clone(),
                    dst_name.clone(),
                    base_op.0.clone(),
                    imm_op.0.clone(),
                );
                loads_by_class
                    .entry(dst_cls.clone())
                    .and_modify(|cur| {
                        if (std::cmp::Reverse(cand.1), cand.0, &cand.2)
                            < (std::cmp::Reverse(cur.1), cur.0, &cur.2)
                        {
                            *cur = cand.clone();
                        }
                    })
                    .or_insert(cand);
            }
            _ => {}
        }
    }

    for (cls, (_, _, store_rust, src_op, base_op, disp_op)) in &stores_by_class {
        if let Some((_, _, load_rust, dst_op, load_base, load_disp)) = loads_by_class.get(cls)
            && base_op == load_base
            && disp_op == load_disp
        {
            helpers.spill_accesses.push((
                cls.clone(),
                store_rust.clone(),
                load_rust.clone(),
                src_op.clone(),
                dst_op.clone(),
                base_op.clone(),
                disp_op.clone(),
            ));
        }
    }
}

fn collect_addr_and_imm_helpers(
    isa: &TargetIsa,
    items: &HashMap<&str, &Item>,
    helpers: &mut SynthesizedHelpers,
) {
    let mut best_stack_addr: Option<StackAddrCand> = None;
    let mut best_sub_imm: Option<(u64, String, String, String)> = None;
    let mut best_add_imm: Option<(u64, String, String, String)> = None;
    let mut best_imm32: Option<(bool, u64, String, String, String, String)> = None;
    let mut best_jmp: Option<(std::cmp::Reverse<u32>, bool, u64, String, String)> = None;

    for instr in &isa.instrs {
        if let InstrEffect::Jump(sym_op) = &instr.effect {
            let imm_bits = instr
                .imms
                .iter()
                .find(|im| im.0 == *sym_op)
                .map_or(0, |im| im.1);
            let is_pinned = !instr.pin_defs.is_empty() || !instr.pin_uses.is_empty();
            let cand = (
                std::cmp::Reverse(imm_bits),
                is_pinned,
                instr.cost,
                instr.rust_name.clone(),
                sym_op.clone(),
            );
            if best_jmp
                .as_ref()
                .is_none_or(|cur| (cand.0, cand.1, cand.2, &cand.3) < (cur.0, cur.1, cur.2, &cur.3))
            {
                best_jmp = Some(cand);
            }
            continue;
        }
        if !instr.pin_uses.is_empty() || instr.imms.len() != 1 {
            continue;
        }
        let Some(Item::Instruction(ast_inst)) = items.get(instr.rust_name.as_str()) else {
            continue;
        };
        let ops = resolve_operands_for_instruction(ast_inst, items);

        if instr.uses.is_empty()
            && let InstrEffect::Value(dst_cls, Domain::Bits(32), Sem::ConstParam(_)) = &instr.effect
            && isa
                .rcs
                .get(dst_cls)
                .is_some_and(|r| r.is_gpr && r.bits == 32)
            && let Some((dst_name, _)) = ops
                .iter()
                .find(|(_, ty)| matches!(ty, Type::Struct(c) if c == dst_cls))
        {
            let cand = (
                !instr.clobbers.is_empty(),
                instr.cost,
                instr.rust_name.clone(),
                dst_name.clone(),
                instr.imms[0].0.clone(),
                dst_cls.clone(),
            );
            if best_imm32
                .as_ref()
                .is_none_or(|cur| (cand.0, cand.1, &cand.2) < (cur.0, cur.1, &cur.2))
            {
                best_imm32 = Some(cand);
            }
            continue;
        }

        if instr.uses.len() != 1 {
            continue;
        }
        let InstrEffect::Value(dst_cls, _, sem) = &instr.effect else {
            continue;
        };
        if !isa
            .rcs
            .get(dst_cls)
            .is_some_and(|r| r.is_gpr && r.bits == isa.ptr_bits)
            || instr.uses[0].1 != *dst_cls
        {
            continue;
        }

        // Stack address `dst = base + sext(imm)` (3-address).
        if match_base_plus_imm(sem) == Some(0)
            && let Some((dst_name, _)) = ops.iter().find(|(n, ty)| {
                *n != instr.uses[0].0
                    && *n != instr.imms[0].0
                    && matches!(ty, Type::Struct(c) if c == dst_cls)
            })
        {
            let cand = (
                !instr.clobbers.is_empty(),
                std::cmp::Reverse(instr.imms[0].1),
                instr.cost,
                instr.rust_name.clone(),
                dst_name.clone(),
                instr.uses[0].0.clone(),
                instr.imms[0].0.clone(),
            );
            if best_stack_addr
                .as_ref()
                .is_none_or(|cur| (cand.0, cand.1, cand.2, &cand.3) < (cur.0, cur.1, cur.2, &cur.3))
            {
                best_stack_addr = Some(cand);
            }
        }

        // 2-address SP adjust `dst = dst +/- imm`.
        let reg_ops: Vec<_> = ops
            .iter()
            .filter(|(_, ty)| matches!(ty, Type::Struct(c) if c == dst_cls))
            .collect();
        if reg_ops.len() == 1 {
            let dst_name = reg_ops[0].0.clone();
            let imm_name = instr.imms[0].0.clone();
            if match_base_sub_imm(sem) == Some(0) {
                let cand = (instr.cost, instr.rust_name.clone(), dst_name, imm_name);
                if best_sub_imm
                    .as_ref()
                    .is_none_or(|cur| (cand.0, &cand.1) < (cur.0, &cur.1))
                {
                    best_sub_imm = Some(cand);
                }
            } else if match_base_plus_imm(sem) == Some(0) {
                let cand = (instr.cost, instr.rust_name.clone(), dst_name, imm_name);
                if best_add_imm
                    .as_ref()
                    .is_none_or(|cur| (cand.0, &cand.1) < (cur.0, &cur.1))
                {
                    best_add_imm = Some(cand);
                }
            }
        }
    }

    if let Some((_, _, _, r, dst, base, imm)) = best_stack_addr {
        helpers.stack_address = Some((r, dst, base, imm));
    }
    if let Some((_, r, d, i)) = best_sub_imm {
        helpers.sp_sub_imm = Some((r, d, i));
    }
    if let Some((_, r, d, i)) = best_add_imm {
        helpers.sp_add_imm = Some((r, d, i));
    }
    if let Some((_, _, r, d, i, cls)) = best_imm32 {
        helpers.imm32_load = Some((r, d, i, cls));
    }
    if let Some((_, _, _, r, sym)) = best_jmp {
        helpers.uncond_jump = Some((r, sym));
    }
}

fn collect_return_ext_and_scalars(
    isa: &TargetIsa,
    items: &HashMap<&str, &Item>,
    rc_parent: &BTreeMap<String, String>,
    copy_by_class: &BTreeMap<String, CopyCand>,
    helpers: &mut SynthesizedHelpers,
) {
    let mut ext_best: BTreeMap<(String, bool), ExtCand> = BTreeMap::new();
    for instr in &isa.instrs {
        if !instr.pin_uses.is_empty() || instr.uses.len() != 1 || !instr.imms.is_empty() {
            continue;
        }
        let InstrEffect::Value(dst_cls, Domain::Bits(32), Sem::Op(op_nm, args)) = &instr.effect
        else {
            continue;
        };
        let signed = match op_nm.as_str() {
            "ZExt" => false,
            "SExt" => true,
            _ => continue,
        };
        if !matches!(args.first(), Some(Sem::Param(0, _))) {
            continue;
        }
        let src_op = &instr.uses[0];
        let src_bits = isa.rcs.get(&src_op.1).map_or(0, |r| r.bits);
        if !isa.rcs.get(&src_op.1).is_some_and(|r| r.is_gpr)
            || !matches!(src_bits, 8 | 16)
            || !isa
                .rcs
                .get(dst_cls)
                .is_some_and(|r| r.is_gpr && r.bits == 32)
        {
            continue;
        }
        let Some(Item::Instruction(ast_inst)) = items.get(instr.rust_name.as_str()) else {
            continue;
        };
        let ops = resolve_operands_for_instruction(ast_inst, items);
        let Some((dst_name, _)) = ops
            .iter()
            .find(|(n, ty)| *n != src_op.0 && matches!(ty, Type::Struct(c) if c == dst_cls))
        else {
            continue;
        };
        let cand = (
            instr.cost,
            instr.rust_name.clone(),
            src_op.0.clone(),
            dst_name.clone(),
            dst_cls.clone(),
        );
        ext_best
            .entry((src_op.1.clone(), signed))
            .and_modify(|cur| {
                if (cand.0, &cand.1) < (cur.0, &cur.1) {
                    *cur = cand.clone();
                }
            })
            .or_insert(cand);
    }
    for ((src_cls, signed), (_, r, s, d, dcls)) in ext_best {
        helpers
            .return_extensions
            .push((src_cls, signed, r, s, d, dcls));
    }

    helpers.condition_class = isa
        .rcs
        .iter()
        .filter(|(_, rc)| rc.is_gpr && !rc.is_status_flag)
        .min_by_key(|(name, rc)| (rc.bits, *name))
        .map(|(name, _)| name.clone());

    let mut scalar_best: BTreeMap<(bool, u32), (bool, usize, String)> = BTreeMap::new();
    for (name, rc) in &isa.rcs {
        if rc.is_pc || rc.is_status_flag || rc.is_fp_effect || rc.lanes.is_some() || rc.is_poly {
            continue;
        }
        if !rc.is_gpr && !rc.is_float {
            continue;
        }
        let is_float = rc.is_float && !rc.is_gpr;
        let has_copy = copy_by_class.contains_key(name);
        let is_alias = rc_parent.contains_key(name) && !is_float && rc.bits == isa.ptr_bits;
        let cand = (!has_copy || is_alias, name.len(), name.clone());
        scalar_best
            .entry((is_float, rc.bits))
            .and_modify(|cur| {
                if cand < *cur {
                    *cur = cand.clone();
                }
            })
            .or_insert(cand);
    }
    for ((is_float, bits), (_, _, cls)) in scalar_best {
        helpers.scalar_classes.push((is_float, bits, cls));
    }
}

fn collect_control_helpers(
    files: &[ast::File],
    isa: &TargetIsa,
    items: &HashMap<&str, &Item>,
    pc_classes: &BTreeMap<String, bool>,
    ptr_bytes: u32,
    helpers: &mut SynthesizedHelpers,
) {
    for item in files.iter().flat_map(|f| &f.items) {
        let Item::Instruction(inst) = item else {
            continue;
        };
        if behavior_uses_todo(&inst.behavior) {
            continue;
        }
        let ops = resolve_operands_for_instruction(inst, items);
        let stmts = collect_behavior_stmts(&inst.behavior);
        if stmts.is_empty() {
            continue;
        }

        if ops.is_empty()
            && helpers.native_return.is_none()
            && is_return_behavior(&stmts, pc_classes, ptr_bytes)
        {
            helpers.native_return = Some(inst.name.clone());
        }

        if ops.len() == 1
            && matches!(ops[0].1, Type::Bits(_) | Type::Integer)
            && helpers.direct_call.is_none()
            && is_call_behavior(&stmts, pc_classes, &ops[0].0, ptr_bytes, true)
        {
            helpers.direct_call = Some((inst.name.clone(), ops[0].0.clone()));
        }

        if ops.len() == 1
            && let Type::Struct(ref cls) = ops[0].1
            && isa
                .rcs
                .get(cls)
                .is_some_and(|r| r.is_gpr && r.bits == isa.ptr_bits)
            && helpers.indirect_call.is_none()
            && is_call_behavior(&stmts, pc_classes, &ops[0].0, ptr_bytes, false)
        {
            helpers.indirect_call = Some((inst.name.clone(), ops[0].0.clone(), None));
        }

        if ops.len() == 2 && helpers.symbol_address.is_none() {
            let mut dst_gpr = None;
            let mut imm_op = None;
            for (n, ty) in &ops {
                match ty {
                    Type::Struct(c)
                        if isa
                            .rcs
                            .get(c)
                            .is_some_and(|r| r.is_gpr && r.bits == isa.ptr_bits) =>
                    {
                        dst_gpr = Some(n.as_str());
                    }
                    Type::Bits(_) | Type::Integer => imm_op = Some(n.as_str()),
                    _ => {}
                }
            }
            if let (Some(dst_n), Some(imm_n)) = (dst_gpr, imm_op)
                && is_pc_rel_addr_behavior(&stmts, pc_classes, dst_n, imm_n)
            {
                helpers.symbol_address = Some((inst.name.clone(), imm_n.to_owned()));
            }
        }
    }
}

fn match_base_plus_imm(sem: &Sem) -> Option<usize> {
    let Sem::Op(nm, args) = sem else {
        return None;
    };
    if nm != "Add" || args.len() != 2 {
        return None;
    }
    match (&args[0], &args[1]) {
        (Sem::Param(i, _), Sem::ConstParam(_)) | (Sem::ConstParam(_), Sem::Param(i, _)) => Some(*i),
        _ => None,
    }
}

fn match_base_sub_imm(sem: &Sem) -> Option<usize> {
    let Sem::Op(nm, args) = sem else {
        return None;
    };
    if nm != "Sub" || args.len() != 2 {
        return None;
    }
    match (&args[0], &args[1]) {
        (Sem::Param(i, _), Sem::ConstParam(_)) => Some(*i),
        _ => None,
    }
}

fn collect_behavior_stmts(expr: &Expr) -> Vec<&Expr> {
    match expr {
        Expr::Block(b) => b.stmts.iter().collect(),
        other => vec![other],
    }
}

fn is_pc_ref(expr: &Expr, pc_classes: &BTreeMap<String, bool>) -> bool {
    match expr {
        Expr::Path(p) => pc_classes.contains_key(&p.base),
        _ => false,
    }
}

fn expr_mentions_pc(expr: &Expr, pc_classes: &BTreeMap<String, bool>) -> bool {
    if is_pc_ref(expr, pc_classes) {
        return true;
    }
    match expr {
        Expr::Binary(b) => {
            expr_mentions_pc(&b.lhs, pc_classes) || expr_mentions_pc(&b.rhs, pc_classes)
        }
        Expr::Unary(u) => expr_mentions_pc(&u.x, pc_classes),
        Expr::Call(c) => c.arguments.iter().any(|a| expr_mentions_pc(a, pc_classes)),
        Expr::Cast(c) => expr_mentions_pc(&c.x, pc_classes),
        Expr::Slice(s) => expr_mentions_pc(&s.base, pc_classes),
        _ => false,
    }
}

fn expr_mentions_ident(expr: &Expr, name: &str) -> bool {
    match expr {
        Expr::Ident(id) => id.name == name,
        Expr::Binary(b) => expr_mentions_ident(&b.lhs, name) || expr_mentions_ident(&b.rhs, name),
        Expr::Unary(u) => expr_mentions_ident(&u.x, name),
        Expr::Call(c) => c.arguments.iter().any(|a| expr_mentions_ident(a, name)),
        Expr::Cast(c) => expr_mentions_ident(&c.x, name),
        Expr::Slice(s) => expr_mentions_ident(&s.base, name),
        _ => false,
    }
}

fn call_mem_bytes(expr: &Expr, builtin: BuiltinFunction) -> Option<u32> {
    let Expr::Call(c) = expr else {
        return None;
    };
    let matches_fn = match c.callee.as_ref() {
        Expr::BuiltinFunction(bf) => *bf == builtin,
        Expr::Ident(id) => matches!(
            (id.name.as_str(), &builtin),
            ("load", BuiltinFunction::Load) | ("store", BuiltinFunction::Store)
        ),
        _ => false,
    };
    if !matches_fn || c.arguments.len() < 2 {
        return None;
    }
    let Expr::Lit(ast::Lit::Int(li)) = &c.arguments[1] else {
        return None;
    };
    Some(parse_literal_value(li) as u32)
}

fn is_return_behavior(
    stmts: &[&Expr],
    pc_classes: &BTreeMap<String, bool>,
    ptr_bytes: u32,
) -> bool {
    for stmt in stmts {
        if let Expr::Assign(a) = stmt
            && is_pc_ref(&a.dest, pc_classes)
        {
            if let Some(bytes) = call_mem_bytes(&a.value, BuiltinFunction::Load) {
                return bytes == ptr_bytes;
            }
            // Link-register return (e.g. ARM64 `PC::pc = GPR::x30`).
            if matches!(a.value.as_ref(), Expr::Path(_)) && !is_pc_ref(&a.value, pc_classes) {
                return true;
            }
        }
    }
    false
}

fn is_call_behavior(
    stmts: &[&Expr],
    pc_classes: &BTreeMap<String, bool>,
    target_name: &str,
    ptr_bytes: u32,
    pc_relative: bool,
) -> bool {
    let mut saves_pc = false;
    let mut jumps_target = false;
    for stmt in stmts {
        if let Some(bytes) = call_mem_bytes(stmt, BuiltinFunction::Store)
            && bytes == ptr_bytes
            && let Expr::Call(c) = stmt
            && c.arguments
                .get(2)
                .is_some_and(|v| expr_mentions_pc(v, pc_classes))
        {
            saves_pc = true;
        }
        if let Expr::Assign(a) = stmt {
            if is_pc_ref(&a.dest, pc_classes)
                && (!pc_relative || expr_mentions_pc(&a.value, pc_classes))
                && expr_mentions_ident(&a.value, target_name)
            {
                jumps_target = true;
            } else if matches!(a.dest.as_ref(), Expr::Path(_))
                && !is_pc_ref(&a.dest, pc_classes)
                && expr_mentions_pc(&a.value, pc_classes)
            {
                saves_pc = true;
            }
        }
    }
    saves_pc && jumps_target
}

fn is_pc_rel_addr_behavior(
    stmts: &[&Expr],
    pc_classes: &BTreeMap<String, bool>,
    dst_name: &str,
    imm_name: &str,
) -> bool {
    let mut assigns_dst_pc_rel = false;
    let mut touches_mem_or_pc = false;
    for stmt in stmts {
        if call_mem_bytes(stmt, BuiltinFunction::Store).is_some()
            || call_mem_bytes(stmt, BuiltinFunction::Load).is_some()
        {
            touches_mem_or_pc = true;
        }
        if let Expr::Assign(a) = stmt {
            if is_pc_ref(&a.dest, pc_classes) {
                touches_mem_or_pc = true;
            } else if matches!(a.dest.as_ref(), Expr::Ident(id) if id.name == dst_name)
                && expr_mentions_pc(&a.value, pc_classes)
                && expr_mentions_ident(&a.value, imm_name)
            {
                assigns_dst_pc_rel = true;
            }
        }
    }
    assigns_dst_pc_rel && !touches_mem_or_pc
}

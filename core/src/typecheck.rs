//! Uniform polymorphic type checking over TIR's attribute-free IR.
//!
//! Validates every live operation's typed `operands` and `results` against its
//! [`OpDesc`] (unifying polymorphic `Nat`, `String`, `Type`, and `List<Type>`
//! binders), validates typed term expressions against their term type schemas,
//! validates operation interfaces (`Apply`, `Callable`,
//! `CountedLoop`, `Theta`, `Gamma`), and validates typed key-value `MetaEntry`
//! entries against declared [`MetaKeyDesc`] schemas.

use std::collections::HashMap;
use std::fmt;

use crate::expr::{ExprId, ExprView};
use crate::ir_schema::{ExprTyDesc, InterfaceDesc, OpDesc, TypeArgDesc, TypeDesc};
use crate::ty::TypeArg;
use crate::{Context, OpId, TypeId};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OperandIndex(pub usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ResultIndex(pub usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ObligationSite {
    Operation,
    Operand(OperandIndex),
    Result(ResultIndex),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeFailure {
    Signature,
    Metadata(String),
    RegionEntry,
    Port(String),
    Contextual(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeDiagnostic {
    pub operation: OpId,
    pub site: ObligationSite,
    pub failure: TypeFailure,
    pub expected: Option<TypeId>,
    pub actual: Option<TypeId>,
    explanation: String,
}

impl TypeDiagnostic {
    pub fn detail(&self) -> &str {
        match &self.failure {
            TypeFailure::Signature => "signature",
            TypeFailure::Metadata(_) => "metadata",
            TypeFailure::RegionEntry => "region entry",
            TypeFailure::Port(_) => "signature",
            TypeFailure::Contextual(reason) => reason,
        }
    }
}

#[derive(Debug)]
pub enum TypeCheckError {
    IllTyped {
        first: TypeDiagnostic,
        rest: Vec<TypeDiagnostic>,
    },
    Incomplete(String),
}

impl fmt::Display for TypeCheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::IllTyped { first, .. } => {
                if let TypeFailure::Metadata(reason) = &first.failure {
                    return f.write_str(reason);
                }
                f.write_str(first.detail())?;
                f.write_str(" mismatch for operation ")?;
                write!(f, "{:?}", first.operation)?;
                match first.site {
                    ObligationSite::Operand(OperandIndex(index)) => write!(f, " operand {index}")?,
                    ObligationSite::Result(ResultIndex(index)) => write!(f, " result {index}")?,
                    ObligationSite::Operation => (),
                }
                if let TypeFailure::Port(reason) = &first.failure {
                    write!(f, " ({reason})")?;
                }
                f.write_str(&first.explanation)
            }
            Self::Incomplete(reason) => f.write_str(reason),
        }
    }
}

impl std::error::Error for TypeCheckError {}

#[derive(Default)]
struct Env {
    nats: HashMap<u32, u64, tir_adt::FxBuildHasher>,
    strings: HashMap<u32, String, tir_adt::FxBuildHasher>,
    types: HashMap<u32, TypeId, tir_adt::FxBuildHasher>,
    type_lists: HashMap<u32, Vec<TypeId>, tir_adt::FxBuildHasher>,
}

impl Env {
    fn clear(&mut self) {
        self.nats.clear();
        self.strings.clear();
        self.types.clear();
        self.type_lists.clear();
    }
}

struct ExprCheckError {
    failure: TypeFailure,
    expected: Option<TypeId>,
    actual: Option<TypeId>,
    explanation: String,
}

impl ExprCheckError {
    fn port(msg: impl Into<String>) -> Self {
        Self {
            failure: TypeFailure::Port(msg.into()),
            expected: None,
            actual: None,
            explanation: String::new(),
        }
    }

    fn contextual(
        reason: impl Into<String>,
        expected: Option<TypeId>,
        actual: Option<TypeId>,
        explanation: impl Into<String>,
    ) -> Self {
        Self {
            failure: TypeFailure::Contextual(reason.into()),
            expected,
            actual,
            explanation: explanation.into(),
        }
    }
}

type MiCache = HashMap<
    crate::NativeIdentity,
    Option<fn(crate::OpHandle) -> Box<dyn crate::backend::MachineInstruction>>,
    tir_adt::FxBuildHasher,
>;

/// Check every live operation in `context` against its declared [`OpDesc`],
/// operation interfaces, typed term schemas, and [`crate::ir_schema::MetaKeyDesc`]s.
pub fn check_types(context: &Context) -> Result<(), TypeCheckError> {
    let mut diagnostics = Vec::new();
    let op_ids = context.view().all_live_ops();
    let mut env = Env::default();
    let mut mi_cache: MiCache = HashMap::default();

    for op_id in op_ids {
        env.clear();
        check_operation(context, op_id, &mut env, &mut mi_cache, &mut diagnostics);
    }

    if let Some((first, rest)) = diagnostics.split_first() {
        return Err(TypeCheckError::IllTyped {
            first: first.clone(),
            rest: rest.to_vec(),
        });
    }
    Ok(())
}

fn check_interfaces(
    context: &Context,
    op_id: OpId,
    kind: crate::NativeIdentity,
    desc: &'static crate::ir_schema::OpDesc,
    diagnostics: &mut Vec<TypeDiagnostic>,
) {
    let ifaces = desc.interfaces;
    let is_bitcast = kind == <crate::builtin::BitcastOp as crate::Operation>::native_identity();
    if ifaces.is_empty() && !is_bitcast {
        return;
    }
    let has = |d: InterfaceDesc| ifaces.contains(&d);
    let need_apply = has(InterfaceDesc::Apply);
    let need_callable = has(InterfaceDesc::Callable);
    let need_counted = has(InterfaceDesc::CountedLoop);
    let need_theta = !need_counted && has(InterfaceDesc::Theta);
    let need_gamma = has(InterfaceDesc::Gamma);
    if !is_bitcast && !need_apply && !need_callable && !need_counted && !need_theta && !need_gamma {
        return;
    }
    let op = context.get_op_live(op_id);
    if need_apply && let Some(apply) = op.clone().as_interface::<dyn crate::Apply>() {
        check_apply(context, op_id, &op, apply.as_ref(), diagnostics);
    }
    if is_bitcast {
        check_equal_width(context, op_id, &op, diagnostics);
    }
    if need_callable && let Some(callable) = op.clone().as_interface::<dyn crate::Callable>() {
        check_callable(context, op_id, callable.as_ref(), diagnostics);
    }
    if need_counted && let Some(counted) = op.clone().as_interface::<dyn crate::CountedLoop>() {
        check_counted_loop(context, op_id, &op, counted.as_ref(), diagnostics);
    } else if need_theta && let Some(theta) = op.clone().as_interface::<dyn crate::Theta>() {
        check_theta(context, op_id, &op, theta.as_ref(), diagnostics);
    }
    if need_gamma && let Some(gamma) = op.clone().as_interface::<dyn crate::Gamma>() {
        check_gamma(context, op_id, &op, gamma.as_ref(), diagnostics);
    }
}

fn check_apply(
    context: &Context,
    op_id: OpId,
    op: &crate::OpHandle,
    apply: &dyn crate::Apply,
    diagnostics: &mut Vec<TypeDiagnostic>,
) {
    let view = context.view();
    let expr_ops = op.expr_operands();
    if expr_ops.is_empty() {
        diagnostics.push(TypeDiagnostic {
            operation: op_id,
            site: ObligationSite::Operand(OperandIndex(0)),
            failure: TypeFailure::Signature,
            expected: None,
            actual: None,
            explanation: " (missing callee)".into(),
        });
        return;
    }
    let callee_ty = view.value_type(apply.callee());
    let Some(fn_ty) = crate::builtin::FnType::view(context, callee_ty) else {
        diagnostics.push(TypeDiagnostic {
            operation: op_id,
            site: ObligationSite::Operand(OperandIndex(0)),
            failure: TypeFailure::Signature,
            expected: None,
            actual: Some(callee_ty),
            explanation: " (callee is not a function type)".into(),
        });
        return;
    };
    let call_args: Vec<_> = expr_ops[1..]
        .iter()
        .filter_map(|&e| match view.expr(e) {
            ExprView::Val(v)
                if crate::builtin::StateType::view(view.value_type(v)).is_none() =>
            {
                Some(v)
            }
            _ => None,
        })
        .collect();
    let all_params = fn_ty.params();
    let is_variadic = all_params
        .last()
        .is_some_and(|&ty| context.terms().is_variadic_tail(ty));
    let fixed_params = if is_variadic {
        &all_params[..all_params.len() - 1]
    } else {
        &all_params[..]
    };
    let arity_ok = if is_variadic {
        call_args.len() >= fixed_params.len()
    } else {
        call_args.len() == fixed_params.len()
    };
    if !arity_ok {
        diagnostics.push(TypeDiagnostic {
            operation: op_id,
            site: ObligationSite::Operation,
            failure: TypeFailure::Signature,
            expected: None,
            actual: None,
            explanation: format!(
                " (call argument mismatch: expected {} arguments, got {})",
                fixed_params.len(),
                call_args.len()
            ),
        });
    }
    for (idx, (&arg, &expected)) in call_args.iter().zip(fixed_params.iter()).enumerate() {
        let actual = view.value_type(arg);
        if actual != expected {
            diagnostics.push(TypeDiagnostic {
                operation: op_id,
                site: ObligationSite::Operand(OperandIndex(idx + 1)),
                failure: TypeFailure::Signature,
                expected: Some(expected),
                actual: Some(actual),
                explanation: " (call argument mismatch)".into(),
            });
        }
    }
    let val_res = op.value_results();
    if let Some(&res) = val_res.first() {
        let actual = view.value_type(res);
        let expected = fn_ty.ret();
        if actual != expected {
            diagnostics.push(TypeDiagnostic {
                operation: op_id,
                site: ObligationSite::Result(ResultIndex(0)),
                failure: TypeFailure::Signature,
                expected: Some(expected),
                actual: Some(actual),
                explanation: " (call result mismatch)".into(),
            });
        }
    }
}

fn check_equal_width(
    context: &Context,
    op_id: OpId,
    op: &crate::OpHandle,
    diagnostics: &mut Vec<TypeDiagnostic>,
) {
    if let (Some(&src), Some(&dst)) = (op.value_operands().first(), op.value_results().first()) {
        let view = context.view();
        let src_ty = view.value_type(src);
        let dst_ty = view.value_type(dst);
        if let (Some(sw), Some(dw)) = (
            scalar_bit_width(context, src_ty),
            scalar_bit_width(context, dst_ty),
        ) && sw != dw
        {
            diagnostics.push(TypeDiagnostic {
                operation: op_id,
                site: ObligationSite::Operation,
                failure: TypeFailure::Contextual("bitcast width".into()),
                expected: Some(src_ty),
                actual: Some(dst_ty),
                explanation: String::new(),
            });
        }
    }
}

fn check_callable(
    context: &Context,
    op_id: OpId,
    callable: &dyn crate::Callable,
    diagnostics: &mut Vec<TypeDiagnostic>,
) {
    let Some(body_id) = callable.body() else {
        return;
    };
    let ret_ty = callable.result();
    let unit_ty = crate::builtin::UnitType::new(context);
    let body = context.get_region(body_id);
    let view = context.view();
    if body.is_nodes() {
        let value_yields: Vec<_> = body
            .results()
            .into_iter()
            .filter(|&v| crate::builtin::StateType::view(view.value_type(v)).is_none())
            .collect();
        let ok = if ret_ty == unit_ty {
            value_yields.is_empty()
                || (value_yields.len() == 1 && view.value_type(value_yields[0]) == unit_ty)
        } else {
            value_yields.len() == 1 && view.value_type(value_yields[0]) == ret_ty
        };
        if !ok {
            diagnostics.push(TypeDiagnostic {
                operation: op_id,
                site: ObligationSite::Operation,
                failure: TypeFailure::Contextual("function yields".into()),
                expected: Some(ret_ty),
                actual: None,
                explanation: String::new(),
            });
        }
    } else {
        for block in body.iter() {
            for inner in block.iter() {
                let inner_id = inner.id;
                if let Some(ret_op) = inner.as_op::<crate::func::ReturnOp>() {
                    let returned = ret_op.returned_value().map(|v| view.value_type(v));
                    let ok = match returned {
                        None => ret_ty == unit_ty,
                        Some(ty) => ty == ret_ty,
                    };
                    if !ok {
                        diagnostics.push(TypeDiagnostic {
                            operation: inner_id,
                            site: ObligationSite::Operation,
                            failure: TypeFailure::Contextual("function return".into()),
                            expected: Some(ret_ty),
                            actual: returned,
                            explanation: String::new(),
                        });
                    }
                }
            }
        }
    }
}

fn check_theta(
    context: &Context,
    op_id: OpId,
    op: &crate::OpHandle,
    theta: &dyn crate::Theta,
    diagnostics: &mut Vec<TypeDiagnostic>,
) {
    if op.regions().is_empty() {
        return;
    }
    let view = context.view();
    let inits = op.operands();
    let body = context.get_region(theta.body());
    let ports = body.ports();
    if inits.len() != ports.len() {
        diagnostics.push(TypeDiagnostic {
            operation: op_id,
            site: ObligationSite::Operation,
            failure: TypeFailure::RegionEntry,
            expected: None,
            actual: None,
            explanation: String::new(),
        });
    } else {
        for (idx, (&init, port)) in inits.iter().zip(ports.iter()).enumerate() {
            let init_ty = view.value_type(init);
            if init_ty != port.ty() {
                diagnostics.push(TypeDiagnostic {
                    operation: op_id,
                    site: ObligationSite::Operand(OperandIndex(idx)),
                    failure: TypeFailure::RegionEntry,
                    expected: Some(port.ty()),
                    actual: Some(init_ty),
                    explanation: String::new(),
                });
            }
        }
    }
    if !body.is_nodes() {
        return;
    }
    let yields = body.results();
    let op_res = op.results();
    let expected_yields = 1 + ports.len() + op_res.len();
    if yields.len() != expected_yields {
        diagnostics.push(TypeDiagnostic {
            operation: op_id,
            site: ObligationSite::Operation,
            failure: TypeFailure::Contextual("theta shape".into()),
            expected: None,
            actual: None,
            explanation: format!(" (expected {expected_yields} yields, got {})", yields.len()),
        });
        return;
    }
    let i1_ty = crate::builtin::IntegerType::new(context, 1);
    let pred_ty = view.value_type(yields[theta.predicate_slot()]);
    if pred_ty != i1_ty {
        diagnostics.push(TypeDiagnostic {
            operation: op_id,
            site: ObligationSite::Operation,
            failure: TypeFailure::Contextual("theta shape".into()),
            expected: Some(i1_ty),
            actual: Some(pred_ty),
            explanation: String::new(),
        });
    }
    let check_group = |expected_tys: &[TypeId],
                       actual_vals: &[crate::ValueId],
                       label: &str,
                       diags: &mut Vec<TypeDiagnostic>| {
        for (&exp, &val) in expected_tys.iter().zip(actual_vals.iter()) {
            let act = view.value_type(val);
            if act != exp {
                diags.push(TypeDiagnostic {
                    operation: op_id,
                    site: ObligationSite::Operation,
                    failure: TypeFailure::Contextual(label.into()),
                    expected: Some(exp),
                    actual: Some(act),
                    explanation: String::new(),
                });
            }
        }
    };
    let (val_ports, state_ports): (Vec<TypeId>, Vec<TypeId>) = ports
        .iter()
        .map(crate::Value::ty)
        .partition(|&ty| crate::builtin::StateType::view(ty).is_none());
    let (val_res, state_res): (Vec<TypeId>, Vec<TypeId>) = op_res
        .iter()
        .map(|&r| view.value_type(r))
        .partition(|&ty| crate::builtin::StateType::view(ty).is_none());
    let mut cursor = 1usize;
    check_group(
        &val_ports,
        &yields[cursor..cursor + val_ports.len()],
        "region feedback",
        diagnostics,
    );
    cursor += val_ports.len();
    check_group(
        &val_res,
        &yields[cursor..cursor + val_res.len()],
        "region exit",
        diagnostics,
    );
    cursor += val_res.len();
    check_group(
        &state_ports,
        &yields[cursor..cursor + state_ports.len()],
        "region feedback",
        diagnostics,
    );
    cursor += state_ports.len();
    check_group(
        &state_res,
        &yields[cursor..cursor + state_res.len()],
        "region exit",
        diagnostics,
    );
}

fn check_counted_loop(
    context: &Context,
    op_id: OpId,
    op: &crate::OpHandle,
    counted: &dyn crate::CountedLoop,
    diagnostics: &mut Vec<TypeDiagnostic>,
) {
    let view = context.view();
    let val_ops = op.operands();
    if val_ops.len() < 3 {
        return;
    }
    let lb_ty = view.value_type(counted.lower_bound());
    let ub_ty = view.value_type(counted.upper_bound());
    let step_ty = view.value_type(counted.step());
    if lb_ty != ub_ty || lb_ty != step_ty {
        diagnostics.push(TypeDiagnostic {
            operation: op_id,
            site: ObligationSite::Operation,
            failure: TypeFailure::Contextual(
                "counted loop bounds and step must share one counter type".into(),
            ),
            expected: Some(lb_ty),
            actual: Some(ub_ty),
            explanation: String::new(),
        });
    }
    let inits = &val_ops[3..];
    let Some(&body_id) = op.regions().first() else {
        return;
    };
    let body = context.get_region(body_id);
    let ports = body.ports();
    let carried_ports = ports.len().saturating_sub(1);
    if ports.len() != 1 + inits.len() {
        diagnostics.push(TypeDiagnostic {
            operation: op_id,
            site: ObligationSite::Operation,
            failure: TypeFailure::RegionEntry,
            expected: None,
            actual: None,
            explanation: String::new(),
        });
    }
    let (yields, arity_label, ty_label): (Vec<crate::ValueId>, String, String) = if body.is_nodes()
    {
        (
            body.results(),
            format!(
                "{} carries {carried_ports} values but its body names",
                op.schema().map_or("<op>", |s| s.desc.name)
            ),
            "counted loop carried value type mismatch".into(),
        )
    } else if let Some(entry) = body.iter().next()
        && let Some(term) = entry
            .iter()
            .find(|inner| inner.has_interface::<dyn crate::Terminator>())
    {
        (
            term.operands().into_vec(),
            "ordered loop yield".into(),
            "ordered loop yield".into(),
        )
    } else {
        return;
    };
    let theta_yield_len = 1 + ports.len() + op.results().len();
    if body.is_nodes() && yields.len() == theta_yield_len {
        return;
    }
    if yields.len() != carried_ports {
        let failure = if body.is_nodes() {
            format!("{arity_label} {}", yields.len())
        } else {
            arity_label
        };
        diagnostics.push(TypeDiagnostic {
            operation: op_id,
            site: ObligationSite::Operation,
            failure: TypeFailure::Contextual(failure),
            expected: None,
            actual: None,
            explanation: String::new(),
        });
    } else {
        for (port, &y) in ports[1..].iter().zip(yields.iter()) {
            let y_ty = view.value_type(y);
            if y_ty != port.ty() {
                diagnostics.push(TypeDiagnostic {
                    operation: op_id,
                    site: ObligationSite::Operation,
                    failure: TypeFailure::Contextual(ty_label.clone()),
                    expected: Some(port.ty()),
                    actual: Some(y_ty),
                    explanation: String::new(),
                });
            }
        }
    }
}

fn check_gamma(
    context: &Context,
    op_id: OpId,
    op: &crate::OpHandle,
    gamma: &dyn crate::Gamma,
    diagnostics: &mut Vec<TypeDiagnostic>,
) {
    let view = context.view();
    let op_res = op.results();
    for arm_id in gamma.arms() {
        let arm = context.get_region(arm_id);
        if !arm.is_nodes() {
            diagnostics.push(TypeDiagnostic {
                operation: op_id,
                site: ObligationSite::Operation,
                failure: TypeFailure::Contextual("region shape".into()),
                expected: None,
                actual: None,
                explanation: String::new(),
            });
            continue;
        }
        let yields = arm.results();
        if yields.len() != op_res.len() {
            diagnostics.push(TypeDiagnostic {
                operation: op_id,
                site: ObligationSite::Operation,
                failure: TypeFailure::Contextual("gamma arm arity".into()),
                expected: None,
                actual: None,
                explanation: format!(" (expected {}, got {})", op_res.len(), yields.len()),
            });
        } else {
            for (&res, &y) in op_res.iter().zip(yields.iter()) {
                let res_ty = view.value_type(res);
                let y_ty = view.value_type(y);
                if res_ty != y_ty {
                    diagnostics.push(TypeDiagnostic {
                        operation: op_id,
                        site: ObligationSite::Operation,
                        failure: TypeFailure::Contextual("region exit".into()),
                        expected: Some(res_ty),
                        actual: Some(y_ty),
                        explanation: String::new(),
                    });
                }
            }
        }
    }
}

fn scalar_bit_width(context: &Context, ty: TypeId) -> Option<u64> {
    if let Some(int) = crate::builtin::IntegerType::view(context, ty) {
        return Some(int.width());
    }
    if let Some(fp) = crate::builtin::FloatType::view(context, ty) {
        return Some(u64::from(1 + fp.exp_width() + fp.mant_width()));
    }
    None
}

fn inside_symbol_op(context: &Context, op_id: OpId) -> bool {
    let view = context.view();
    let Some(parent_reg) = view
        .parent_block(op_id)
        .and_then(|blk| view.parent_region(blk))
        .or_else(|| view.parent_nodes_region(op_id))
    else {
        return false;
    };
    context
        .get_region(parent_reg)
        .parent_op()
        .is_some_and(|owner| context.get_op(owner).is::<crate::backend::SymbolOp>())
}

fn check_machine_instruction(
    context: &Context,
    op_id: OpId,
    full_name: &str,
    mi: &dyn crate::backend::MachineInstruction,
    desc: Option<&OpDesc>,
    diagnostics: &mut Vec<TypeDiagnostic>,
) {
    let view = context.view();
    let operands = view.op_expr_operands(op_id);
    let results = view.op_results(op_id);
    let info = mi.info();
    let def_only_count = info
        .register_operands
        .iter()
        .filter(|(_, role)| matches!(role, crate::backend::RegRole::Def))
        .count();
    let def_ports = info
        .register_operands
        .iter()
        .filter(|(_, role)| {
            matches!(
                role,
                crate::backend::RegRole::Def | crate::backend::RegRole::ReadWrite
            )
        })
        .count();

    let non_state_results: Vec<(usize, crate::ValueId)> = results
        .iter()
        .enumerate()
        .filter(|&(_, &r)| crate::builtin::StateType::view(view.value_type(r)).is_none())
        .map(|(i, &r)| (i, r))
        .collect();
    let has_variadic_res =
        desc.is_some_and(|d| d.results.iter().any(|r| matches!(r, TypeDesc::Variadic(_))));
    if !has_variadic_res && non_state_results.len() > def_ports {
        diagnostics.push(TypeDiagnostic {
            operation: op_id,
            site: ObligationSite::Result(ResultIndex(def_ports)),
            failure: TypeFailure::Port(format!(
                "{full_name} declares {def_ports} def register ports, got {} results",
                non_state_results.len()
            )),
            expected: None,
            actual: None,
            explanation: String::new(),
        });
    }
    for (idx, res) in non_state_results {
        let ty = view.value_type(res);
        if crate::backend::RegClassType::view(context, ty).is_none() {
            diagnostics.push(TypeDiagnostic {
                operation: op_id,
                site: ObligationSite::Result(ResultIndex(idx)),
                failure: TypeFailure::Signature,
                expected: None,
                actual: Some(ty),
                explanation: " (machine instruction result must have a register class type)".into(),
            });
        }
    }

    if inside_symbol_op(context, op_id) {
        for (idx, &e) in operands.iter().enumerate() {
            if let ExprView::Val(v) = view.expr(e) {
                let ty = view.value_type(v);
                if crate::builtin::StateType::view(ty).is_none()
                    && crate::backend::RegClassType::view(context, ty).is_none()
                {
                    diagnostics.push(TypeDiagnostic {
                        operation: op_id,
                        site: ObligationSite::Operand(OperandIndex(idx)),
                        failure: TypeFailure::Signature,
                        expected: None,
                        actual: Some(ty),
                        explanation:
                            " (machine instruction operand must have a register class type)".into(),
                    });
                }
            }
        }
    }

    if let Some(desc) = desc {
        let non_state_ops = operands
            .iter()
            .filter(|&&e| {
                !matches!(view.expr(e), ExprView::Val(v) if crate::builtin::StateType::view(view.value_type(v)).is_some())
            })
            .count();
        let expected_full = desc.operands.len();
        let expected_ssa = expected_full.saturating_sub(def_only_count);
        let is_term = context
            .get_op(op_id)
            .as_interface::<dyn crate::Terminator>()
            .is_some();
        let ok = non_state_ops == expected_full
            || non_state_ops == expected_ssa
            || (is_term
                && (non_state_ops == expected_full + 1 || non_state_ops == expected_ssa + 1));
        if !ok {
            diagnostics.push(TypeDiagnostic {
                operation: op_id,
                site: ObligationSite::Operation,
                failure: TypeFailure::Port(format!(
                    "{full_name} expects {expected_full} (or {expected_ssa} SSA) operands, got {non_state_ops}",
                )),
                expected: None,
                actual: None,
                explanation: String::new(),
            });
        }
    }
    check_op_metadata(context, op_id, full_name, diagnostics);
}

fn check_operation(
    context: &Context,
    op_id: OpId,
    env: &mut Env,
    mi_cache: &mut MiCache,
    diagnostics: &mut Vec<TypeDiagnostic>,
) {
    let view = context.view();
    let Some(kind) = view.operation_kind(op_id) else {
        return;
    };
    let schema = crate::registry::schema_for_kind(kind);
    let label = schema.map_or("<op>", |s| s.desc.name);

    // Machine instructions accept both SSA form (pure-Def register slots carried as SSA
    // results, remaining slots + optional memory states as operands) and finalized physical
    // form (all declared `OpDesc` operands with 0 SSA results).
    let mi_fn = *mi_cache.entry(kind).or_insert_with(|| {
        schema.and_then(|s| s.machine_instruction).or_else(|| {
            context
                .registry()
                .find_op_interface::<dyn crate::backend::MachineInstruction>(kind)
        })
    });
    if let Some(mi) = mi_fn.map(|f| f(context.get_op_live(op_id))) {
        check_machine_instruction(
            context,
            op_id,
            label,
            mi.as_ref(),
            schema.map(|s| s.desc),
            diagnostics,
        );
        return;
    }

    let Some(schema) = schema else {
        return;
    };
    let desc = schema.desc;
    let full_name = desc.name;
    let operands = view.op_expr_operands(op_id);
    let results = view.op_results(op_id);

    let has_variadic_port = desc
        .operands
        .iter()
        .any(|p| matches!(p.ty, ExprTyDesc::Ir(TypeDesc::Variadic(_))));
    let trailing_state_port = desc.operands.last().is_some_and(|p| {
        matches!(
            p.ty,
            ExprTyDesc::Ir(TypeDesc::Named("builtin.state", _))
                | ExprTyDesc::List(ExprTyDesc::Ir(TypeDesc::Named("builtin.state", _)))
        )
    });
    if !has_variadic_port {
        let fixed_ports = if trailing_state_port {
            &desc.operands[..desc.operands.len() - 1]
        } else {
            desc.operands
        };
        let arity_ok = if trailing_state_port {
            operands.len() >= fixed_ports.len()
        } else {
            operands.len() == desc.operands.len()
        };
        if !arity_ok {
            diagnostics.push(TypeDiagnostic {
                operation: op_id,
                site: ObligationSite::Operation,
                failure: TypeFailure::Port(format!(
                    "{full_name} expects {} operands, got {}",
                    desc.operands.len(),
                    operands.len()
                )),
                expected: None,
                actual: None,
                explanation: String::new(),
            });
        } else {
            for (idx, (port, &expr)) in fixed_ports.iter().zip(operands.iter()).enumerate() {
                if let Err(err) = check_expr_ty(context, expr, &port.ty, env) {
                    diagnostics.push(TypeDiagnostic {
                        operation: op_id,
                        site: ObligationSite::Operand(OperandIndex(idx)),
                        failure: err.failure,
                        expected: err.expected,
                        actual: err.actual,
                        explanation: err.explanation,
                    });
                }
            }
            if trailing_state_port {
                let state_ty = &desc.operands[desc.operands.len() - 1].ty;
                for (offset, &expr) in operands[fixed_ports.len()..].iter().enumerate() {
                    let idx = fixed_ports.len() + offset;
                    let ok = match state_ty {
                        ExprTyDesc::List(inner) => {
                            check_expr_ty(context, expr, state_ty, env).is_ok()
                                || check_expr_ty(context, expr, inner, env).is_ok()
                        }
                        other => check_expr_ty(context, expr, other, env).is_ok(),
                    };
                    if !ok {
                        diagnostics.push(TypeDiagnostic {
                            operation: op_id,
                            site: ObligationSite::Operand(OperandIndex(idx)),
                            failure: TypeFailure::Port(format!(
                                "expected state operand {state_ty:?}"
                            )),
                            expected: None,
                            actual: None,
                            explanation: String::new(),
                        });
                    }
                }
            }
        }
    }

    let has_variadic_res = desc
        .results
        .iter()
        .any(|r| matches!(r, TypeDesc::Variadic(_)))
        || desc.interfaces.contains(&InterfaceDesc::Apply);
    let trailing_state_res = desc
        .results
        .last()
        .is_some_and(|r| matches!(r, TypeDesc::Named("builtin.state", _)));
    if !has_variadic_res {
        let fixed_res = if trailing_state_res {
            &desc.results[..desc.results.len() - 1]
        } else {
            desc.results
        };
        let arity_ok = if trailing_state_res {
            results.len() >= fixed_res.len()
        } else {
            results.len() == desc.results.len()
        };
        if !arity_ok {
            diagnostics.push(TypeDiagnostic {
                operation: op_id,
                site: ObligationSite::Operation,
                failure: TypeFailure::Port(format!(
                    "{full_name} expects {} results, got {}",
                    desc.results.len(),
                    results.len()
                )),
                expected: None,
                actual: None,
                explanation: String::new(),
            });
        } else {
            for (idx, (expected_ty, &res_id)) in fixed_res.iter().zip(results.iter()).enumerate() {
                let actual_ty = view.value_type(res_id);
                if let Err(msg) = unify_type(context, actual_ty, expected_ty, env) {
                    diagnostics.push(TypeDiagnostic {
                        operation: op_id,
                        site: ObligationSite::Result(ResultIndex(idx)),
                        failure: TypeFailure::Port(msg),
                        expected: None,
                        actual: Some(actual_ty),
                        explanation: String::new(),
                    });
                }
            }
            if trailing_state_res {
                let state_ty = &desc.results[desc.results.len() - 1];
                for (offset, &res_id) in results[fixed_res.len()..].iter().enumerate() {
                    let idx = fixed_res.len() + offset;
                    let actual_ty = view.value_type(res_id);
                    if let Err(msg) = unify_type(context, actual_ty, state_ty, env) {
                        diagnostics.push(TypeDiagnostic {
                            operation: op_id,
                            site: ObligationSite::Result(ResultIndex(idx)),
                            failure: TypeFailure::Port(msg),
                            expected: None,
                            actual: Some(actual_ty),
                            explanation: String::new(),
                        });
                    }
                }
            }
        }
    }

    // Interface-driven checks across operand/result/region relationships.
    check_interfaces(context, op_id, kind, desc, diagnostics);

    // Validate typed metadata entries against registered MetaKey schemas.
    check_op_metadata(context, op_id, full_name, diagnostics);
}

fn check_op_metadata(
    context: &Context,
    op_id: OpId,
    full_name: &str,
    diagnostics: &mut Vec<TypeDiagnostic>,
) {
    let view = context.view();
    if !view.op_has_meta(op_id) {
        return;
    }
    for entry in view.op_meta(op_id) {
        let key_desc = context.with_symbol(entry.name, crate::registry::meta_key_for_name);
        if let Some(key_desc) = key_desc {
            let mut meta_env = Env::default();
            if let Err(err) = check_expr_ty(context, entry.value, &key_desc.ty, &mut meta_env) {
                let key_name = context.resolve(entry.name);
                let msg = match err.failure {
                    TypeFailure::Port(m) | TypeFailure::Contextual(m) => m,
                    _ => "type mismatch".into(),
                };
                diagnostics.push(TypeDiagnostic {
                    operation: op_id,
                    site: ObligationSite::Operation,
                    failure: TypeFailure::Metadata(format!(
                        "{full_name} metadata '{key_name}': {msg}"
                    )),
                    expected: None,
                    actual: None,
                    explanation: String::new(),
                });
            }
        }
    }
}

fn check_expr_ty(
    context: &Context,
    expr: ExprId,
    expected: &ExprTyDesc,
    env: &mut Env,
) -> Result<(), ExprCheckError> {
    let view = context.view().expr(expr);
    match (expected, view) {
        (ExprTyDesc::Ir(ty_desc), ExprView::Val(vid)) => {
            let actual = context.view().value_type(vid);
            unify_type(context, actual, ty_desc, env).map_err(ExprCheckError::port)
        }
        (ExprTyDesc::Int, ExprView::Int(_) | ExprView::Bits(_)) => Ok(()),
        (ExprTyDesc::Bits, ExprView::Bits(_) | ExprView::Int(_)) => Ok(()),
        (ExprTyDesc::Bool, ExprView::Bool(_)) => Ok(()),
        (ExprTyDesc::String, ExprView::String(_)) => Ok(()),
        (ExprTyDesc::Type, ExprView::Type(_)) => Ok(()),
        (ExprTyDesc::Block, ExprView::Block(_)) => Ok(()),
        (ExprTyDesc::Region, ExprView::Region(_)) => Ok(()),
        (ExprTyDesc::Option(_), ExprView::Option(None)) => Ok(()),
        (ExprTyDesc::Option(inner), ExprView::Option(Some(e))) => {
            check_expr_ty(context, e, inner, env)
        }
        (ExprTyDesc::List(inner), ExprView::List(items)) => {
            for item in items {
                check_expr_ty(context, item, inner, env)?;
            }
            Ok(())
        }
        (ExprTyDesc::Term(expected_name), ExprView::Term { name, args }) => {
            if !context.resolve_eq(name, expected_name) {
                let actual_name = context.resolve(name);
                return Err(ExprCheckError::port(format!(
                    "expected term #{expected_name}, got #{actual_name}"
                )));
            }
            check_term_value(context, expected_name, &args)
        }
        (exp, act) => Err(ExprCheckError::port(format!(
            "expected {exp:?}, got {act:?}"
        ))),
    }
}

// Validates a typed dialect term expression against its term type schema.
fn check_term_value(
    context: &Context,
    term_ty: &str,
    args: &[ExprId],
) -> Result<(), ExprCheckError> {
    let view = context.view();
    match term_ty {
        "builtin.int_pred" | "ptr.pred" | "fp.pred" => {
            let allowed = if term_ty == "fp.pred" {
                crate::builtin::Predicate::FLOAT
            } else {
                crate::builtin::Predicate::INTEGER
            };
            let valid = args.len() == 1
                && match view.expr(args[0]) {
                    ExprView::String(sym) => context.with_symbol(sym, |s| {
                        crate::builtin::Predicate::parse(s).is_some_and(|p| allowed.contains(&p))
                    }),
                    _ => false,
                };
            if valid {
                Ok(())
            } else {
                Err(ExprCheckError::contextual(
                    format!("invalid predicate for #{term_ty}"),
                    None,
                    None,
                    "",
                ))
            }
        }
        "cfg.target" => {
            if args.len() != 2 {
                return Err(ExprCheckError::contextual(
                    "branch argument",
                    None,
                    None,
                    " (malformed #cfg.target)",
                ));
            }
            let (ExprView::Block(target_blk), ExprView::List(passed)) =
                (view.expr(args[0]), view.expr(args[1]))
            else {
                return Err(ExprCheckError::contextual(
                    "branch argument",
                    None,
                    None,
                    " (malformed #cfg.target)",
                ));
            };
            let block_args = context.get_block(target_blk).arguments();
            if passed.len() != block_args.len() {
                return Err(ExprCheckError::contextual(
                    "branch argument",
                    None,
                    None,
                    format!(" (expected {}, got {})", block_args.len(), passed.len()),
                ));
            }
            for (arg_e, blk_arg) in passed.iter().zip(block_args.iter()) {
                if let ExprView::Val(v) = view.expr(*arg_e) {
                    let actual = view.value_type(v);
                    if actual != blk_arg.ty() {
                        return Err(ExprCheckError::contextual(
                            "branch argument",
                            Some(blk_arg.ty()),
                            Some(actual),
                            "",
                        ));
                    }
                }
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn unify_type(
    context: &Context,
    actual: TypeId,
    expected: &TypeDesc,
    env: &mut Env,
) -> Result<(), String> {
    match expected {
        TypeDesc::Var(lvl) => {
            if let Some(&bound) = env.types.get(lvl) {
                if bound == actual {
                    Ok(())
                } else {
                    Err(format!(
                        "type mismatch: expected {}, got {}",
                        context.terms().display(bound),
                        context.terms().display(actual)
                    ))
                }
            } else {
                env.types.insert(*lvl, actual);
                Ok(())
            }
        }
        TypeDesc::Variadic(lvl) => {
            env.type_lists.entry(*lvl).or_default().push(actual);
            Ok(())
        }
        TypeDesc::Named(expected_name, expected_args) => {
            let terms = context.terms();
            let info = terms.ctor_info(terms.ctor(actual));
            if expected_name.split_once('.') != Some((info.dialect, info.name)) {
                return Err(format!(
                    "expected type {expected_name}, got {}.{}",
                    info.dialect, info.name
                ));
            }
            if expected_args.is_empty() {
                return Ok(());
            }
            let term = terms.term(actual);
            if term.args().len() != expected_args.len() {
                return Err(format!(
                    "type {expected_name} expects {} args, got {}",
                    expected_args.len(),
                    term.args().len()
                ));
            }
            for (act_arg, exp_arg) in term.args().iter().zip(expected_args.iter()) {
                unify_type_arg(context, act_arg, exp_arg, env)?;
            }
            Ok(())
        }
    }
}

fn unify_type_arg(
    context: &Context,
    actual: &TypeArg,
    expected: &TypeArgDesc,
    env: &mut Env,
) -> Result<(), String> {
    match (expected, actual) {
        (TypeArgDesc::Nat(raw), TypeArg::Nat(n)) => match TypeArgDesc::decode_nat(*raw) {
            Ok(lit) if lit == *n => Ok(()),
            Ok(lit) => Err(format!("expected width {lit}, got {n}")),
            Err(lvl) => {
                if let Some(&bound) = env.nats.get(&lvl) {
                    if bound == *n {
                        Ok(())
                    } else {
                        Err(format!("width mismatch: expected {bound}, got {n}"))
                    }
                } else {
                    env.nats.insert(lvl, *n);
                    Ok(())
                }
            }
        },
        (TypeArgDesc::Symbol(s), TypeArg::Sym(name)) => {
            let actual_str = context.terms().name_text(*name);
            if let Some(rest) = s.strip_prefix('$')
                && let Ok(lvl) = rest.parse::<u32>()
            {
                if let Some(bound) = env.strings.get(&lvl) {
                    if *bound == actual_str {
                        Ok(())
                    } else {
                        Err(format!(
                            "symbol mismatch: expected {bound}, got {actual_str}"
                        ))
                    }
                } else {
                    env.strings.insert(lvl, actual_str);
                    Ok(())
                }
            } else if actual_str == *s {
                Ok(())
            } else {
                Err(format!("expected symbol {s}, got {actual_str}"))
            }
        }
        (TypeArgDesc::Child(TypeDesc::Variadic(_)), TypeArg::List(_)) => Ok(()),
        (TypeArgDesc::Child(t), TypeArg::Type(child)) => unify_type(context, *child, t, env),
        (TypeArgDesc::List(exp_items), TypeArg::List(act_items)) => {
            if exp_items.len() == 1
                && matches!(exp_items[0], TypeArgDesc::Child(TypeDesc::Variadic(_)))
            {
                return Ok(());
            }
            if exp_items.len() != act_items.len() {
                return Err("type argument list length mismatch".into());
            }
            for (a, e) in act_items.iter().zip(exp_items.iter()) {
                unify_type_arg(context, a, e, env)?;
            }
            Ok(())
        }
        _ => Err("type argument kind mismatch".into()),
    }
}

//! Link-time schema of every registered operation and metadata key.

use std::fmt::Write;

use linkme::distributed_slice;

use crate::ir_schema::{ExprTyDesc, InterfaceDesc, MetaKeyDesc, OpDesc, TypeArgDesc, TypeDesc};
use crate::ty::{Kind, Param, TypeArg};
use crate::{Context, OpHandle, Operation, TypeId};

/// Link-time entry for one registered operation, driven directly by core's
/// `Emit<Rust>` [`OpDesc`].
#[derive(Clone, Copy)]
pub struct OpSchema {
    pub declaration: fn() -> crate::NativeIdentity,
    pub desc: &'static OpDesc,
    pub construct: fn(OpHandle) -> Box<dyn Operation>,
    pub machine_instruction: Option<fn(OpHandle) -> Box<dyn crate::backend::MachineInstruction>>,
    pub resource_effects: Option<fn(OpHandle) -> Box<dyn crate::ResourceEffects>>,
    pub terminator: Option<fn(OpHandle) -> Box<dyn crate::Terminator>>,
}

impl OpSchema {
    /// Splits `desc.name` (`"dialect.op"`) into `("dialect", "op")`.
    pub fn split_name(&self) -> (&'static str, &'static str) {
        self.desc
            .name
            .split_once('.')
            .unwrap_or(("builtin", self.desc.name))
    }

    pub fn dialect(&self) -> &'static str {
        self.split_name().0
    }

    pub fn name(&self) -> &'static str {
        self.split_name().1
    }
}

/// Link-time registry of every operation schema reachable in the binary.
#[distributed_slice]
pub static OP_SCHEMAS: [OpSchema];

/// Link-time registry of every declared typed metadata key.
#[distributed_slice]
pub static META_KEYS: [&'static MetaKeyDesc];

fn escape(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn format_type_arg(arg: &TypeArgDesc, out: &mut String) {
    match arg {
        TypeArgDesc::Nat(raw) => match TypeArgDesc::decode_nat(*raw) {
            Ok(n) => {
                let _ = write!(out, "{n}");
            }
            Err(v) => {
                let _ = write!(out, "${v}");
            }
        },
        TypeArgDesc::Symbol(s) => out.push_str(s),
        TypeArgDesc::Child(t) => format_type_desc(t, out),
        TypeArgDesc::List(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                format_type_arg(item, out);
            }
            out.push(']');
        }
    }
}

fn format_type_desc(ty: &TypeDesc, out: &mut String) {
    match ty {
        TypeDesc::Named(name, args) => {
            out.push_str(name);
            if !args.is_empty() {
                out.push('<');
                for (i, arg) in args.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    format_type_arg(arg, out);
                }
                out.push('>');
            }
        }
        TypeDesc::Var(v) => {
            let _ = write!(out, "${v}");
        }
        TypeDesc::Variadic(v) => {
            let _ = write!(out, "..${v}");
        }
    }
}

fn format_expr_ty(ty: &ExprTyDesc, out: &mut String) {
    match ty {
        ExprTyDesc::Ir(t) => format_type_desc(t, out),
        ExprTyDesc::Int => out.push_str("Int"),
        ExprTyDesc::Bits => out.push_str("Bits"),
        ExprTyDesc::Bool => out.push_str("Bool"),
        ExprTyDesc::String => out.push_str("String"),
        ExprTyDesc::Type => out.push_str("Type"),
        ExprTyDesc::Block => out.push_str("Block"),
        ExprTyDesc::Region => out.push_str("Region"),
        ExprTyDesc::Option(inner) => {
            out.push_str("Option<");
            format_expr_ty(inner, out);
            out.push('>');
        }
        ExprTyDesc::List(inner) => {
            out.push_str("List<");
            format_expr_ty(inner, out);
            out.push('>');
        }
        ExprTyDesc::Term(name) => {
            let _ = write!(out, "#{name}");
        }
    }
}

/// Serialize all registered op schemas as a JSON array.
pub fn schema_json() -> String {
    let mut out = String::from("[");
    for (i, op) in OP_SCHEMAS.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let (dialect, name) = op.split_name();
        out.push_str("{\"dialect\":");
        escape(dialect, &mut out);
        out.push_str(",\"name\":");
        escape(name, &mut out);
        out.push_str(",\"operands\":[");
        for (j, port) in op.desc.operands.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            let mut ty_str = String::new();
            format_expr_ty(&port.ty, &mut ty_str);
            out.push_str("{\"name\":");
            escape(port.name, &mut out);
            out.push_str(",\"type\":");
            escape(&ty_str, &mut out);
            out.push('}');
        }
        out.push_str("],\"results\":[");
        for (j, res) in op.desc.results.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            let mut ty_str = String::new();
            format_type_desc(res, &mut ty_str);
            escape(&ty_str, &mut out);
        }
        out.push_str("],\"interfaces\":[");
        for (j, iface) in op.desc.interfaces.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            let label = match iface {
                InterfaceDesc::OpCost(_) => "OpCost".to_string(),
                other => format!("{other:?}"),
            };
            escape(&label, &mut out);
        }
        out.push_str("]}");
    }
    out.push(']');
    out
}

/// Build the type `dialect.name` from structured arguments.
pub fn build_type(
    context: &Context,
    dialect: &str,
    name: &str,
    args: &[TypeArg],
) -> Result<TypeId, String> {
    let ctor = context
        .terms()
        .ctor_named(dialect, name)
        .ok_or_else(|| format!("unknown type '{dialect}.{name}'"))?;
    context.terms().try_intern(ctor, args.into())
}

fn param_kind_str(param: Param) -> Option<&'static str> {
    match param {
        Param::One(Kind::Nat) | Param::Opt(Kind::Nat) => Some("u64"),
        Param::One(Kind::Data | Kind::Ghost) | Param::Opt(Kind::Data | Kind::Ghost) => Some("type"),
        _ => None,
    }
}

/// Serialize the constructors of the default dialects as a JSON array.
pub fn type_schema_json() -> String {
    let context = Context::with_default_dialects();
    let mut out = String::from("[");
    let mut first = true;
    for ctor in context.terms().ctors() {
        let info = context.terms().ctor_info(ctor);
        let Some(kinds) = info
            .params
            .iter()
            .map(|(_, param)| param_kind_str(*param))
            .collect::<Option<Vec<_>>>()
        else {
            continue;
        };
        if !first {
            out.push(',');
        }
        first = false;
        out.push_str("{\"dialect\":");
        escape(info.dialect, &mut out);
        out.push_str(",\"name\":");
        escape(info.name, &mut out);
        out.push_str(",\"params\":[");
        for (j, ((name, _), kind)) in info.params.iter().zip(kinds).enumerate() {
            if j > 0 {
                out.push(',');
            }
            out.push_str("{\"name\":");
            escape(name, &mut out);
            out.push_str(",\"kind\":");
            escape(kind, &mut out);
            out.push('}');
        }
        out.push_str("]}");
    }
    out.push(']');
    out
}

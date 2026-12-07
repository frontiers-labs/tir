//! Nominal types. `type.def !Name = !body` names a type in a module, and
//! `!Name` is then the term `type.named<Name, []>`: its identity is the name,
//! never the body.
//!
//! The constructors a body is built from, `!struct`, `!union` and `!variant`,
//! hold `(name, type)` fields.

use std::collections::BTreeMap;

use tir_symbolic::term::{ctor, no_carrier, valid};

use crate::expr::{ExprId, ExprView};
use crate::parse::common::Cursor;
use crate::ty::{Ctor, Kind, Param, Terms, TypeArg, TypeCtor, TypeSpelling};
use crate::{Context, Error, Symbol, TypeId, Visibility, dialect};

use crate as tir;

dialect! {
    TypeDialect {
        name: "type",
        operations: [TypeDefOp],
        types: [],
    }
}

static STRUCT: Ctor = Ctor::new(TypeCtor {
    dialect: "type",
    name: "struct",
    params: &[
        ("fields", Param::Fields),
        ("packed", Param::Opt(Kind::Bool)),
    ],
    kind: Kind::Data,
    validate: valid,
    carrier: no_carrier,
});

static UNION: Ctor = Ctor::new(TypeCtor {
    dialect: "type",
    name: "union",
    params: &[("fields", Param::Fields)],
    kind: Kind::Data,
    validate: valid,
    carrier: no_carrier,
});

static VARIANT: Ctor = Ctor::new(TypeCtor {
    dialect: "type",
    name: "variant",
    params: &[("fields", Param::Fields), ("tag", Param::Opt(Kind::Data))],
    kind: Kind::Data,
    validate: valid,
    carrier: no_carrier,
});

/// `!Name` or `!Name<args>`: the type a `type.def` of the enclosing module
/// declares.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NamedType {
    name: String,
    args: Vec<TypeArg>,
}

impl NamedType {
    /// The ground type `!name`.
    #[allow(clippy::new_ret_no_self)]
    pub fn new(context: &Context, name: &str) -> TypeId {
        Self::get(context, name, vec![]).expect("a named type")
    }

    /// `!name<args>`.
    pub fn get(
        terms: &impl AsRef<Terms>,
        name: &str,
        args: Vec<TypeArg>,
    ) -> Result<TypeId, String> {
        let terms = terms.as_ref();
        let name = TypeArg::Sym(terms.name(name));
        terms.intern(ctor::NAMED, vec![name, TypeArg::List(args.into())])
    }

    pub fn view(terms: &impl AsRef<Terms>, ty: TypeId) -> Option<Self> {
        let terms = terms.as_ref();
        if terms.ctor(ty) != ctor::NAMED {
            return None;
        }
        let term = terms.term(ty);
        let [TypeArg::Sym(name), TypeArg::List(args)] = term.args() else {
            return None;
        };
        Some(Self {
            name: terms.name_text(*name),
            args: args.to_vec(),
        })
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn args(&self) -> &[TypeArg] {
        &self.args
    }

    pub fn spelling(_terms: &Terms) -> TypeSpelling {
        TypeSpelling {
            ctor: ctor::NAMED,
            // The parser reads a name no spelling claims as a named type.
            keys: &[],
            parse: |_, parser, _| Err((parser.span(), Error::ExpectedType)),
            print: |spellings, ty, fmt| {
                let named = Self::view(spellings, ty).expect("a named type");
                fmt.write(&named.name)?;
                if named.args.is_empty() {
                    return Ok(());
                }
                fmt.write("<")?;
                for (index, arg) in named.args.iter().enumerate() {
                    if index > 0 {
                        fmt.write(", ")?;
                    }
                    spellings.print_arg(arg, fmt)?;
                }
                fmt.write(">")
            },
            variadic_tail: false,
        }
    }
}

/// Which aggregate constructor a term is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AggregateKind {
    Struct,
    Union,
    Variant,
}

impl AggregateKind {
    fn ctor(self) -> &'static Ctor {
        match self {
            Self::Struct => &STRUCT,
            Self::Union => &UNION,
            Self::Variant => &VARIANT,
        }
    }

    fn keys(self) -> &'static [&'static str] {
        match self {
            Self::Struct => &["struct"],
            Self::Union => &["union"],
            Self::Variant => &["variant"],
        }
    }
}

/// `!struct<{a: !i32, b: !f64}>`, `!union<{..}>` or `!variant<{..}>`, the
/// variant optionally with its tag type: `!variant<{..}, !i8>`, a struct
/// with every field at byte alignment `!struct<{..}, true>`. A field's type
/// is a bound variable inside a generic definition. A default argument is
/// left out of the term.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AggregateType {
    kind: AggregateKind,
    fields: Vec<(String, TypeArg)>,
}

impl AggregateType {
    pub fn get(
        terms: &impl AsRef<Terms>,
        kind: AggregateKind,
        fields: &[(&str, TypeArg)],
    ) -> Result<TypeId, String> {
        let terms = terms.as_ref();
        let fields = fields
            .iter()
            .map(|(name, ty)| TypeArg::List(Box::new([TypeArg::Sym(terms.name(name)), ty.clone()])))
            .collect();
        terms.intern(kind.ctor().id(terms), vec![TypeArg::List(fields)])
    }

    pub fn view(terms: &impl AsRef<Terms>, ty: TypeId) -> Option<Self> {
        let terms = terms.as_ref();
        let kind = [
            AggregateKind::Struct,
            AggregateKind::Union,
            AggregateKind::Variant,
        ]
        .into_iter()
        .find(|kind| kind.ctor().is(terms, ty))?;
        let term = terms.term(ty);
        let TypeArg::List(fields) = term.args().first()? else {
            return None;
        };
        let fields = fields
            .iter()
            .map(|field| match field {
                TypeArg::List(pair) => match &**pair {
                    [TypeArg::Sym(name), ty] => Some((terms.name_text(*name), ty.clone())),
                    _ => None,
                },
                _ => None,
            })
            .collect::<Option<_>>()?;
        Some(Self { kind, fields })
    }

    /// The struct `ty` with every field at byte alignment.
    pub fn packed(terms: &impl AsRef<Terms>, ty: TypeId) -> Option<TypeId> {
        let terms = terms.as_ref();
        if !STRUCT.is(terms, ty) {
            return None;
        }
        let fields = terms.term(ty).args().first()?.clone();
        terms
            .intern(STRUCT.id(terms), vec![fields, TypeArg::Nat(1)])
            .ok()
    }

    pub fn kind(&self) -> AggregateKind {
        self.kind
    }

    pub fn fields(&self) -> &[(String, TypeArg)] {
        &self.fields
    }

    /// The position of the field called `name`.
    pub fn field_index(&self, name: &str) -> Option<usize> {
        self.fields.iter().position(|(field, _)| field == name)
    }

    pub fn spelling(terms: &Terms, kind: AggregateKind) -> TypeSpelling {
        TypeSpelling {
            ctor: kind.ctor().id(terms),
            keys: kind.keys(),
            parse: |mnemonic, parser, context| {
                let kind = match mnemonic {
                    "struct" => AggregateKind::Struct,
                    "union" => AggregateKind::Union,
                    _ => AggregateKind::Variant,
                };
                if !parser.parse_token("<") {
                    return Err((parser.span(), Error::ExpectedToken("<")));
                }
                // A generic definition's parameter may stand for the whole list.
                let fields = match parser.parse_type_arg(context)? {
                    Some(fields @ TypeArg::Var(_)) => fields,
                    _ => TypeArg::List(
                        parser
                            .parse_delimited("{", "}", |parser| {
                                let name = parser
                                    .parse_ident()
                                    .or_else(|| parser.parse_string())
                                    .ok_or_else(|| {
                                    (parser.span(), Error::ExpectedToken("field name"))
                                })?;
                                let name = TypeArg::Sym(context.terms().name(name));
                                if !parser.parse_token(":") {
                                    return Err((parser.span(), Error::ExpectedToken(":")));
                                }
                                let ty = parser
                                    .parse_type_arg(context)?
                                    .ok_or_else(|| (parser.span(), Error::ExpectedType))?;
                                Ok(TypeArg::List(Box::new([name, ty])))
                            })?
                            .ok_or_else(|| (parser.span(), Error::ExpectedToken("{")))?
                            .into(),
                    ),
                };
                let mut args = vec![fields];
                if kind != AggregateKind::Union && parser.parse_token(",") {
                    let flag = [("false", 0), ("true", 1)]
                        .into_iter()
                        .find(|(word, _)| parser.parse_token(word));
                    let arg = match flag {
                        Some((_, bit)) => TypeArg::Nat(bit),
                        None => parser
                            .parse_type_arg(context)?
                            .ok_or_else(|| (parser.span(), Error::ExpectedType))?,
                    };
                    args.push(arg);
                }
                if !parser.parse_token(">") {
                    return Err((parser.span(), Error::ExpectedToken(">")));
                }
                context
                    .terms()
                    .intern(kind.ctor().id(context), args)
                    .map_err(|message| (parser.span(), Error::VerificationError(message)))
            },
            print: |spellings, ty, fmt| {
                let Some(aggregate) = Self::view(spellings, ty) else {
                    return spellings.print_generic(ty, fmt);
                };
                fmt.write(format!("{}<{{", aggregate.kind.keys()[0]))?;
                for (index, (name, field)) in aggregate.fields.iter().enumerate() {
                    if index > 0 {
                        fmt.write(", ")?;
                    }
                    // A name that is no identifier, as C's `_x`, is quoted.
                    match is_identifier(name) {
                        true => fmt.write(format!("{name}: "))?,
                        false => fmt.write(format!("\"{name}\": "))?,
                    }
                    spellings.print_arg(field, fmt)?;
                }
                fmt.write("}")?;
                for arg in &spellings.terms().term(ty).args()[1..] {
                    fmt.write(", ")?;
                    match (aggregate.kind, arg) {
                        (AggregateKind::Struct, TypeArg::Nat(bit)) => fmt.write(match bit {
                            0 => "false",
                            _ => "true",
                        })?,
                        _ => spellings.print_arg(arg, fmt)?,
                    }
                }
                fmt.write(">")
            },
            variadic_tail: false,
        }
    }
}

fn is_identifier(name: &str) -> bool {
    name.chars().next().is_some_and(char::is_alphabetic)
        && name.chars().all(|c| c.is_alphanumeric() || c == '_')
}

// Every type `ty` holds by value, `ty` first, until `visit` says stop: an
// aggregate's fields, a tuple's or a vector's elements, and the body `expand`
// gives a named type. A pointer holds its pointee by reference, so the walk
// does not enter it.
pub(crate) fn contained_by_value(
    terms: &Terms,
    ty: TypeId,
    expand: impl Fn(TypeId) -> Option<TypeId>,
    mut visit: impl FnMut(TypeId) -> bool,
) {
    let mut stack = vec![ty];
    let mut seen = std::collections::HashSet::new();
    while let Some(ty) = stack.pop() {
        if !seen.insert(ty) || !visit(ty) || crate::ptr::PtrType::view(terms, ty).is_some() {
            continue;
        }
        if terms.ctor(ty) == ctor::NAMED {
            stack.extend(expand(ty));
            continue;
        }
        let term = terms.term(ty);
        let mut args: Vec<&TypeArg> = term.args().iter().collect();
        while let Some(arg) = args.pop() {
            match arg {
                TypeArg::Type(child) => stack.push(*child),
                TypeArg::List(items) => args.extend(items.iter()),
                TypeArg::Lam(_, body) => args.push(body),
                _ => {}
            }
        }
    }
}

/// Replace each bound variable `i` of `arg` by `values[i]`.
pub fn substitute(
    terms: &impl AsRef<Terms>,
    arg: &TypeArg,
    values: &[TypeArg],
) -> Result<TypeArg, String> {
    let terms = terms.as_ref();
    Ok(match arg {
        TypeArg::Var(index) => values
            .get(*index as usize)
            .cloned()
            .ok_or_else(|| format!("type argument {index} is missing"))?,
        TypeArg::Type(id) => {
            let term = terms.term(*id);
            let args = term
                .args()
                .iter()
                .map(|arg| substitute(terms, arg, values))
                .collect::<Result<Vec<_>, _>>()?;
            if args == term.args() {
                return Ok(arg.clone());
            }
            TypeArg::Type(terms.intern(term.ctor(), args)?)
        }
        TypeArg::List(items) => TypeArg::List(
            items
                .iter()
                .map(|item| substitute(terms, item, values))
                .collect::<Result<_, _>>()?,
        ),
        other => other.clone(),
    })
}

const PARAM_KINDS: [&str; 4] = ["fields", "data", "nat", "bool"];

#[allow(dead_code, unused_imports)]
mod generated {
    include!(concat!(env!("OUT_DIR"), "/type_def_ops.rs"));
}

pub type TypeDefOp = generated::DefOp;
pub type TypeDefOpBuilder = generated::DefOpBuilder;

/// A `type.def` of `name` with `body`, or an incomplete one.
pub fn type_def(context: &Context, name: &str, body: Option<TypeId>) -> TypeDefOpBuilder {
    let none = context.expr(ExprView::Option(None));
    let body_expr = match body {
        Some(body) => {
            define(context, name, body);
            let ty = context.expr(ExprView::Type(body));
            context.expr(ExprView::Option(Some(ty)))
        }
        None => none,
    };
    TypeDefOpBuilder::new(context)
        .str(name)
        .operand(none)
        .operand(none)
        .operand(body_expr)
}

pub(crate) fn define(context: &Context, name: &str, body: TypeId) {
    let terms = context.terms();
    terms.define(terms.name(name), terms.kind(body));
}

impl Symbol for TypeDefOp {
    fn symbol_name(&self) -> String {
        format!("!{}", self.sym_name())
    }

    fn symbol_signature(&self) -> Option<Vec<TypeId>> {
        None
    }

    fn symbol_result_type(&self) -> Option<TypeId> {
        None
    }

    fn symbol_visibility(&self) -> Visibility {
        Visibility::Public
    }

    fn is_definition(&self) -> bool {
        self.body().is_some()
    }
}

crate::register_op_interface!(TypeDefOp, Symbol);

impl TypeDefOp {
    pub fn sym_name(&self) -> String {
        match self.0.operand_view(0) {
            Some(ExprView::String(sym)) => self.0.context.resolve(sym),
            _ => String::new(),
        }
    }

    pub fn body(&self) -> Option<TypeId> {
        match self.0.operand_view(3)? {
            ExprView::Option(Some(inner)) => match self.0.context.view().expr(inner) {
                ExprView::Type(ty) => Some(ty),
                _ => None,
            },
            ExprView::Type(ty) => Some(ty),
            _ => None,
        }
    }

    /// The generic parameters as `(name, kind)`.
    pub fn params(&self) -> Vec<(String, String)> {
        let ctx = &self.0.context;
        let ir = ctx.view();
        let list_expr = match self.0.operand_view(1) {
            Some(ExprView::Option(Some(inner))) => ir.expr(inner),
            Some(v @ ExprView::List(_)) => v,
            _ => return vec![],
        };
        let ExprView::List(params) = list_expr else {
            return vec![];
        };
        params
            .iter()
            .filter_map(|&param| match ir.expr(param) {
                ExprView::String(sym) => {
                    let text = ctx.resolve(sym);
                    let (name, kind) = text
                        .split_once(':')
                        .map_or((text.as_str(), "data"), |(n, k)| (n.trim(), k.trim()));
                    Some((name.to_string(), kind.to_string()))
                }
                ExprView::List(items) if items.len() >= 2 => {
                    let ExprView::String(name) = ir.expr(items[0]) else {
                        return None;
                    };
                    let ExprView::String(kind) = ir.expr(items[1]) else {
                        return None;
                    };
                    Some((ctx.resolve(name), ctx.resolve(kind)))
                }
                ExprView::Term { args, .. } if args.len() >= 2 => {
                    let ExprView::String(name) = ir.expr(args[0]) else {
                        return None;
                    };
                    let ExprView::String(kind) = ir.expr(args[1]) else {
                        return None;
                    };
                    Some((ctx.resolve(name), ctx.resolve(kind)))
                }
                _ => None,
            })
            .collect()
    }

    /// The default of parameter `index`, for a constructor's optional one.
    pub fn param_default(&self, index: usize) -> Option<ExprId> {
        let ir = self.0.context.view();
        let list_expr = match self.0.operand_view(1)? {
            ExprView::Option(Some(inner)) => ir.expr(inner),
            v @ ExprView::List(_) => v,
            _ => return None,
        };
        let ExprView::List(params) = list_expr else {
            return None;
        };
        match ir.expr(*params.get(index)?) {
            ExprView::List(items) => items.get(2).copied(),
            ExprView::Term { args, .. } => args.get(2).copied(),
            _ => None,
        }
    }

    /// The `layout` options encoded in operand 2 (`type.layout` term or option thereof).
    pub fn layout_options(&self) -> BTreeMap<String, ExprId> {
        let mut out = BTreeMap::new();
        let ctx = &self.0.context;
        let ir = ctx.view();
        let layout_expr = match self.0.operand_view(2) {
            Some(ExprView::Option(Some(inner))) => ir.expr(inner),
            Some(v) => v,
            None => return out,
        };
        if let ExprView::Term { args, .. } = layout_expr {
            for &arg in args.iter() {
                if let ExprView::Term { name, args: kv } = ir.expr(arg)
                    && kv.len() == 1
                {
                    out.insert(ctx.resolve(name), kv[0]);
                } else if let ExprView::List(kv) = ir.expr(arg)
                    && kv.len() == 2
                    && let ExprView::String(k) = ir.expr(kv[0])
                {
                    out.insert(ctx.resolve(k), kv[1]);
                }
            }
        }
        out
    }

    pub fn packed(&self) -> bool {
        self.layout_options()
            .get("packed")
            .is_some_and(|&e| matches!(self.0.context.view().expr(e), ExprView::Bool(true)))
    }

    /// The alignment the options raise the definition to, in bits.
    pub fn align(&self) -> Option<u64> {
        let &expr = self.layout_options().get("align")?;
        match self.0.context.view().expr(expr) {
            ExprView::Int(n) => u64::try_from(n).ok(),
            _ => None,
        }
    }

    /// The body with `args` for the parameters: what `!Name<args>` stands for.
    pub fn expand(&self, args: &[TypeArg]) -> Option<TypeId> {
        let body = self.body()?;
        if args.is_empty() {
            return Some(body);
        }
        substitute(&self.0.context, &TypeArg::Type(body), args)
            .ok()?
            .as_type()
    }
}

impl TypeDefOp {
    /// Whether `name` spells a type the core defines, which no other
    /// `type.def` may take.
    pub fn is_core_type_name(context: &Context, name: &str) -> bool {
        let terms = context.terms();
        let registry = context.registry();
        registry.type_parser("builtin", name).is_some()
            || terms.ctor_named("builtin", name).is_some()
            || terms.ctor_named("type", name).is_some()
            || registry
                .core_type_names()
                .is_some_and(|names| names.contains(&name))
    }
}

impl TypeDefOp {
    pub(crate) fn verify_declaration(&self, context: &Context) -> Result<(), Error> {
        let name = self.sym_name();
        let holder = context.view().parent_op(self.0.id);
        if let Some(holder) = holder
            && !context.get_op(holder).is::<crate::builtin::ModuleOp>()
        {
            let inside = enclosing_symbol(context, holder).map_or_else(
                || "a nested region".to_string(),
                |name| format!("function `@{name}`"),
            );
            return Err(Error::VerificationError(format!(
                "type definition `!{name}` inside {inside}; move it to module scope"
            )));
        }
        if Self::is_core_type_name(context, &name) {
            return Err(Error::VerificationError(format!(
                "type name `!{name}` is spelled like a builtin type"
            )));
        }
        if let Some((param, kind)) = self
            .params()
            .into_iter()
            .find(|(_, kind)| !PARAM_KINDS.contains(&kind.as_str()))
        {
            return Err(Error::VerificationError(format!(
                "parameter `{param}` of `!{name}` has unknown kind `{kind}` (expected one of {})",
                PARAM_KINDS.join(", ")
            )));
        }
        Ok(())
    }
}

fn enclosing_symbol(context: &Context, op: tir::OpId) -> Option<String> {
    let mut current = Some(op);
    while let Some(id) = current {
        if let Some(symbol) = context.get_op(id).as_interface::<dyn Symbol>() {
            return Some(symbol.symbol_name());
        }
        current = context.view().parent_op(id);
    }
    None
}

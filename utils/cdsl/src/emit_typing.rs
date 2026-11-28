//! Lower checked operation ports to the relational signature program.
//!
//! The only host-specific translation is the encoding of CDSL type
//! constructors in TIR's type algebra. Unknown terms fail extraction.

use std::fmt::Write;

use crate::{
    Error,
    check::Signature,
    core::{ExtractSpec, ExtractTarget, Lit, Term, pp_term},
    erase::{MlOpDef, MlParamKind, MlTyping, PortArity},
};

enum Pattern {
    Any,
    Bind(usize, &'static str),
    Apply(String, String, Vec<Pattern>),
    Nat(i64),
    Carrier,
}

struct Lowering<'a> {
    signature: &'a Signature,
    operation: &'a MlOpDef,
}

impl Lowering<'_> {
    fn unsupported(&self, term: &Term) -> Error {
        Error(format!(
            "{}.{}: unsupported IR type pattern {}",
            self.operation.op_dialect,
            self.operation.op_name,
            pp_term(&self.signature.interner, term),
        ))
    }

    fn pattern(&self, term: &Term, list: bool) -> Result<Pattern, Error> {
        match term {
            Term::Var(name) => {
                let name = self.signature.interner.resolve(*name);
                let Some((index, (_, kind))) = self
                    .operation
                    .tparams
                    .iter()
                    .enumerate()
                    .find(|(_, (parameter, _))| parameter == name)
                else {
                    return Err(self.unsupported(term));
                };
                let kind = match (kind, list) {
                    (MlParamKind::Data, true) => "List",
                    (MlParamKind::Data, false) => "Data",
                    (MlParamKind::Nat, false) => "Natural",
                    (MlParamKind::Sym, false) => "Symbol",
                    (MlParamKind::FloatFormat, false) => "FloatFormat",
                    (MlParamKind::IndexOrInt, false) => "IndexOrInt",
                    _ => return Err(self.unsupported(term)),
                };
                Ok(Pattern::Bind(index, kind))
            }
            Term::Lit(Lit::Int(n)) if *n >= 0 && !list => Ok(Pattern::Nat(*n)),
            Term::Ind(symbol, args) => {
                let Some(ExtractSpec::Const(mapping)) = self
                    .signature
                    .extracts
                    .get(&(ExtractTarget::Egglog, *symbol))
                else {
                    return Err(self.unsupported(term));
                };
                match (mapping.as_str(), args.as_slice()) {
                    ("@any", []) => return Ok(Pattern::Any),
                    ("@identity", [inner]) => return self.pattern(inner, list),
                    _ if list => return Err(self.unsupported(term)),
                    _ => {}
                }
                let Some((dialect, constructor)) = mapping.split_once('.') else {
                    return Err(self.unsupported(term));
                };
                let children = match (dialect, constructor, args.as_slice()) {
                    ("builtin", "state", []) => vec![Pattern::Any],
                    ("backend", "reg", []) => vec![Pattern::Any, Pattern::Any],
                    _ => args
                        .iter()
                        .enumerate()
                        .map(|(index, child)| {
                            let list = index == 0
                                && matches!((dialect, constructor), ("builtin", "tuple" | "fn"));
                            self.pattern(child, list)
                        })
                        .collect::<Result<Vec<_>, _>>()?,
                };
                Ok(Pattern::Apply(
                    dialect.to_owned(),
                    constructor.to_owned(),
                    children,
                ))
            }
            _ => Err(self.unsupported(term)),
        }
    }

    fn carrier(&self, term: &Term) -> Result<Option<usize>, Error> {
        if let Term::Ind(symbol, args) = term
            && matches!(
                self.signature.extracts.get(&(ExtractTarget::Egglog, *symbol)),
                Some(ExtractSpec::Const(mapping)) if mapping == "@carrier"
            )
        {
            if let [width] = args.as_slice()
                && let Pattern::Bind(index, "Natural") = self.pattern(width, false)?
            {
                return Ok(Some(index));
            }
            return Err(self.unsupported(term));
        }
        Ok(None)
    }
}

struct Node {
    parent: usize,
    argument: usize,
    test: String,
}

fn emit_node(pattern: Pattern, nodes: &mut Vec<Node>, parent: usize, argument: usize) -> usize {
    let index = nodes.len();
    let test = match &pattern {
        Pattern::Any => "tir::schema::TypeTest::Any".into(),
        Pattern::Bind(binder, kind) => {
            format!("tir::schema::TypeTest::Bind({binder}, tir::schema::SignatureKind::{kind})")
        }
        Pattern::Apply(dialect, constructor, children) => {
            let count = children.len();
            let optional = matches!(children.last(), Some(Pattern::Any | Pattern::Bind(..)));
            let min = count - usize::from(optional);
            format!("tir::schema::TypeTest::Apply({dialect:?}, {constructor:?}, {min}, {count})")
        }
        Pattern::Nat(n) => format!("tir::schema::TypeTest::Natural({n})"),
        Pattern::Carrier => "tir::schema::TypeTest::Carrier".into(),
    };
    nodes.push(Node {
        parent,
        argument,
        test,
    });
    if let Pattern::Apply(_, _, children) = pattern {
        for (argument, child) in children.into_iter().enumerate() {
            emit_node(child, nodes, index, argument);
        }
    }
    index
}

fn contains_binder(pattern: &Pattern, binder: usize) -> bool {
    match pattern {
        Pattern::Bind(index, _) => *index == binder,
        Pattern::Apply(_, _, children) => {
            children.iter().any(|child| contains_binder(child, binder))
        }
        _ => false,
    }
}

pub fn emit(signature: &Signature, operation: &MlOpDef, out: &mut String) -> Result<(), Error> {
    let lowering = Lowering {
        signature,
        operation,
    };
    if let Some((binder, _)) = operation
        .tparams
        .iter()
        .find(|(_, kind)| matches!(kind, MlParamKind::Unsupported))
    {
        return Err(Error(format!(
            "{}.{}: unsupported IR type binder {binder}",
            operation.op_dialect, operation.op_name
        )));
    }
    let selection = match operation.typing {
        Some(MlTyping::EqualWidth { input, result }) => {
            let lhs = lowering.carrier(&operation.operands[input].ty)?;
            let rhs = lowering.carrier(&operation.results[result].ty)?;
            if lhs != rhs {
                return Err(lowering.unsupported(&operation.results[result].ty));
            }
            lhs.map(|binder| (input, result, binder))
        }
        _ => None,
    };
    let mut nodes = Vec::new();
    out.push_str("&tir::schema::TypingContract {");
    for (direction, ports) in [
        ("operands", &operation.operands),
        ("results", &operation.results),
    ] {
        let _ = write!(out, " {direction}: &[");
        for (index, port) in ports.iter().enumerate() {
            let pattern = match selection {
                Some((input, result, _))
                    if (direction, index) == ("operands", input)
                        || (direction, index) == ("results", result) =>
                {
                    Pattern::Carrier
                }
                _ => lowering.pattern(&port.ty, false)?,
            };
            if let Some((_, _, binder)) = selection
                && contains_binder(&pattern, binder)
            {
                return Err(lowering.unsupported(&port.ty));
            }
            let root = emit_node(pattern, &mut nodes, usize::MAX, 0);
            let arity = match (port.is_state, port.arity) {
                (true, _) => "State",
                (false, PortArity::Fixed) => "Fixed",
                (false, PortArity::Optional) => "Optional",
                (false, PortArity::Variadic) => "Variadic",
            };
            let _ = write!(
                out,
                "tir::schema::TypePort {{ arity: tir::schema::SignatureArity::{arity}, root: {root} }}, "
            );
        }
        out.push_str("],");
    }
    out.push_str(" nodes: &[");
    for Node {
        parent,
        argument,
        test,
    } in nodes
    {
        let parent = if parent == usize::MAX {
            "None".to_owned()
        } else {
            format!("Some(({parent}, {argument}))")
        };
        let _ = write!(
            out,
            "tir::schema::TypeNode {{ parent: {parent}, test: {test} }}, "
        );
    }
    out.push_str("], contextual: ");
    let contextual = match operation.typing {
        Some(MlTyping::Apply {
            callee,
            arguments,
            result,
        }) => format!(
            "Some(tir::schema::ContextualTyping::Apply {{ callee: {callee}, arguments: {arguments}, result: {result} }})"
        ),
        Some(MlTyping::EqualWidth { input, result }) => format!(
            "Some(tir::schema::ContextualTyping::EqualWidth {{ input: {input}, result: {result} }})"
        ),
        None => "None".to_owned(),
    };
    out.push_str(&contextual);
    out.push_str(" }");
    Ok(())
}

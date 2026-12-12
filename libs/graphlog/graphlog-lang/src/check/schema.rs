use super::{Ctx, Environment};
use crate::core::{Decl, FxHashMap, Lit, Neutral, Sym, Term, Value, env_extend, peel_app};
use crate::error::Error;
use crate::nbe;
use graphlog_core::Type;
use std::rc::Rc;

#[derive(Clone, Debug)]
pub(crate) struct Node {
    pub(crate) name: String,
    pub(crate) inputs: Vec<Type>,
    pub(crate) cost: u32,
    pub(crate) symmetric: bool,
    pub(crate) executable: bool,
}

pub(super) fn collect(sig: &Environment) -> Result<FxHashMap<Sym, Node>, Error> {
    let mut nodes = FxHashMap::default();
    for d in &sig.decl_order {
        let Decl::Def(_, _, body) = d else { continue };
        let mut head = body;
        let mut env = None;
        let mut lvl = 0;
        while let Term::Lam(p, _, inner) = head {
            env = env_extend(&env, *p, Rc::new(Value::Neutral(Neutral::Var(*p, lvl))));
            lvl += 1;
            head = inner;
        }
        let (head, args) = peel_app(head);
        if !matches!(head, Term::Global(s) if sig.interner.resolve(*s) == "std::graph::constructor")
        {
            continue;
        }
        let [signature, instance, properties] = args.as_slice() else {
            return Err(Error("incomplete graph declaration".into()));
        };
        let properties = nbe::eval(&sig.values, &sig.interner, &env, properties)?;
        let Value::Tuple(items) = properties.as_ref() else {
            return Err(Error("expected concrete graph properties".into()));
        };
        let [
            Value::Lit(Lit::Str(name)),
            Value::Lit(Lit::Int(cost)),
            Value::Lit(Lit::Bool(symmetric)),
            Value::Lit(Lit::Bool(executable)),
        ] = items
            .iter()
            .map(|v| v.as_ref())
            .collect::<Vec<_>>()
            .as_slice()
        else {
            return Err(Error(
                "graph properties must be independent of indices".into(),
            ));
        };
        let signature = nbe::eval(&sig.values, &sig.interner, &env, signature)?;

        let (root, indices) = peel_app(instance);
        let Term::Global(f) = root else {
            return Err(Error("expected a global function".into()));
        };
        let Some(arity) = sig.decl_order.iter().find_map(|d| match d {
            Decl::Axiom(s, n, _) if s == f => Some(*n),
            _ => None,
        }) else {
            return Err(Error("graph constructor must be an axiom".into()));
        };
        if arity != indices.len() {
            return Err(Error("expected a fully indexed constructor".into()));
        }
        let function = sig.function(signature, lvl)?;
        let inputs = &function.inputs;
        if inputs.is_empty() || sig.column(&function.result)? != Type::Node || name.is_empty() {
            return Err(Error("expected a named, node-valued constructor".into()));
        }
        if *symmetric
            && (inputs.len() < 2
                || !nbe::conv(
                    &sig.values,
                    &sig.interner,
                    lvl + inputs.len() as u32,
                    &inputs[0],
                    &inputs[1],
                    false,
                )?)
        {
            return Err(Error("symmetric inputs must have the same type".into()));
        }
        let node = Node {
            inputs: inputs
                .iter()
                .map(|t| sig.column(t))
                .collect::<Result<_, _>>()?,
            name: name.to_string(),
            cost: u32::try_from(*cost).map_err(|_| Error("invalid graph cost".into()))?,
            symmetric: *symmetric,
            executable: *executable,
        };
        if nodes.insert(*f, node).is_some() {
            return Err(Error("duplicate graph constructor".into()));
        }
    }
    Ok(nodes)
}

pub(crate) struct Function {
    pub(crate) inputs: Vec<Rc<Value>>,
    pub(crate) result: Rc<Value>,
}

impl Environment {
    pub(crate) fn function(&self, mut ty: Rc<Value>, mut lvl: u32) -> Result<Function, Error> {
        let mut inputs = Vec::new();
        while let Value::Pi(p, dom, cod) = ty.as_ref() {
            inputs.push(dom.clone());
            let arg = Rc::new(Value::Neutral(Neutral::Var(*p, lvl)));
            ty = nbe::apply_closure(&self.values, &self.interner, cod, arg)?;
            lvl += 1;
        }
        Ok(Function { inputs, result: ty })
    }

    pub(crate) fn term_column(&self, ty: &Term) -> Result<Type, Error> {
        let value = nbe::eval(&self.values, &self.interner, &None, ty)?;
        self.column(&value)
    }

    pub(crate) fn is_unit_enum(&self, sym: Sym) -> bool {
        self.inds.get(&sym).is_some_and(|ind| {
            ind.iparams.is_empty()
                && !ind.ictors.is_empty()
                && ind
                    .ictors
                    .iter()
                    .all(|c| c.ty_params.is_empty() && c.cparams.is_empty())
        })
    }

    pub(crate) fn column(&self, t: &Value) -> Result<Type, Error> {
        Ok(match t {
            Value::Ind(s, args) => match self.interner.resolve(*s) {
                "std::Nat" | "std::smt::SatResult" => Type::Nat,
                "std::Int" => Type::Int,
                "std::Bool" => Type::Bool,
                "std::String" => Type::String,
                "std::Bits" => Type::Bits,
                "std::EClass" | "std::sem::Expr" => Type::Node,
                "std::smt::Model" => Type::Model,
                "std::List" => Type::NodeList,
                "std::Option" if self.column(&args[0])? == Type::Node => Type::NodeOption,
                "std::Option" => Type::ScalarOption,
                _ if self.opaque_types.contains_key(s) || self.is_unit_enum(*s) => Type::Nat,
                _ => Type::Node,
            },
            Value::TupleTy(items) if !items.is_empty() => Type::Node,
            _ => return Err(Error("unresolved or non-data graph column".into())),
        })
    }
}

// Folding replaces every node input and the result with instances of the
// same literal constructor. Their indices must agree before erasure.
pub(super) fn check_fold(sig: &Environment, ctx: &Ctx, args: &[Term]) -> Result<(), Error> {
    let [f, node, scalar, eval, repr, _, _, _, _, _] = args else {
        return Err(Error("invalid fold signature".into()));
    };
    let value = |t| nbe::eval(&sig.values, &sig.interner, &ctx.env, t);
    let node = value(node)?;
    let repr = value(repr)?;
    let graph = sig.function(value(f)?, ctx.lvl)?;
    let evaluator = sig.function(value(eval)?, ctx.lvl)?;
    let lvl = ctx.lvl + graph.inputs.len() as u32;
    let same = |a, b| nbe::conv(&sig.values, &sig.interner, lvl, a, b, false);
    if graph.inputs.is_empty()
        || graph.inputs.len() != evaluator.inputs.len()
        || sig.column(&node)? != Type::Node
        || sig.column(value(scalar)?.as_ref())? == Type::Node
        || !same(&graph.result, &node)?
        || !same(&evaluator.result, &repr)?
    {
        return Err(Error("incompatible fold signatures".into()));
    }
    for (dom, arg) in graph.inputs.iter().zip(&evaluator.inputs) {
        let expected = if same(dom, &node)? {
            &repr
        } else if sig.column(dom)? == Type::Node {
            return Err(Error("fold input differs from literal type".into()));
        } else {
            dom
        };
        if !same(arg, expected)? {
            return Err(Error("fold evaluator input mismatch".into()));
        }
    }
    Ok(())
}

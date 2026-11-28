use crate::{Kind, Param, Terms, TypeArg, TypeId};

/// The values a quantified signature variable can bind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinderKind {
    Nat,
    Data,
    Sym,
    /// A type matching one of these closed patterns.
    Shapes(&'static [Pattern]),
}

/// A pattern over a type term or one of its arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pattern {
    Wildcard,
    Bound(usize),
    Constructor(&'static str, &'static str, &'static [Pattern]),
    Nat(u64),
    /// A concrete natural matched by a sum of constants and nat binders.
    NatSum(&'static [Pattern]),
}

/// The pattern and cardinality of one input or output segment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Port {
    Fixed(Pattern),
    Optional(Pattern),
    Many(Pattern),
}

/// The types supplied for one input or output segment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Argument<'a> {
    Fixed(TypeId),
    Optional(Option<TypeId>),
    Many(&'a [TypeId]),
}

/// Quantified type patterns for an operation's inputs and outputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Signature {
    pub binders: &'static [BinderKind],
    pub inputs: &'static [Port],
    pub outputs: &'static [Port],
}

impl Signature {
    /// Match the port segments and return one entry per binder. An absent
    /// segment may leave its binder unset. An unresolved sum fails the match.
    pub fn substitution(
        &self,
        terms: &Terms,
        inputs: &[Argument<'_>],
        outputs: &[Argument<'_>],
    ) -> Option<Vec<Option<TypeArg>>> {
        let mut matching = Matching::new(terms, self.binders.len());
        matching.ports(self.inputs, inputs)?;
        matching.ports(self.outputs, outputs)?;
        matching.solve_sums()?;
        for (kind, value) in self.binders.iter().zip(&matching.bindings) {
            if let Some(value) = value
                && !kind.accepts(terms, value)
            {
                return None;
            }
        }
        Some(matching.bindings)
    }
}

impl BinderKind {
    fn accepts(self, terms: &Terms, value: &TypeArg) -> bool {
        let kind = match self {
            Self::Nat => Kind::Nat,
            Self::Data => Kind::Data,
            Self::Sym => Kind::Sym,
            Self::Shapes(shapes) => {
                return value.as_type().is_some()
                    && shapes.iter().any(|shape| {
                        let mut matching = Matching::new(terms, 0);
                        matching.pattern(shape, value).is_some() && matching.solve_sums().is_some()
                    });
            }
        };
        !matches!(value, TypeArg::Var(_)) && terms.fits_param(&Param::One(kind), value)
    }
}

struct Matching<'a> {
    terms: &'a Terms,
    bindings: Vec<Option<TypeArg>>,
    sums: Vec<Sum>,
}

impl<'a> Matching<'a> {
    fn new(terms: &'a Terms, binder_count: usize) -> Self {
        Self {
            terms,
            bindings: vec![None; binder_count],
            sums: Vec::new(),
        }
    }

    fn ports(&mut self, ports: &[Port], arguments: &[Argument<'_>]) -> Option<()> {
        if ports.len() != arguments.len() {
            return None;
        }
        for (port, argument) in ports.iter().zip(arguments) {
            let (pattern, types) = match (port, argument) {
                (Port::Fixed(pattern), Argument::Fixed(ty)) => (pattern, std::slice::from_ref(ty)),
                (Port::Optional(pattern), Argument::Optional(ty)) => (pattern, ty.as_slice()),
                (Port::Many(pattern), Argument::Many(types)) => (pattern, *types),
                _ => return None,
            };
            for &ty in types {
                self.pattern(pattern, &TypeArg::Type(ty))?;
            }
        }
        Some(())
    }

    fn pattern(&mut self, pattern: &Pattern, value: &TypeArg) -> Option<()> {
        match pattern {
            Pattern::Wildcard => Some(()),
            Pattern::Bound(index) => {
                let binding = self.bindings.get_mut(*index)?;
                match binding {
                    Some(previous) => (previous == value).then_some(()),
                    None => {
                        *binding = Some(value.clone());
                        Some(())
                    }
                }
            }
            Pattern::Constructor(dialect, name, patterns) => {
                let term = self.terms.term(value.as_type()?);
                let ctor = self.terms.ctor_info(term.ctor());
                let args = term.args();
                if (ctor.dialect, ctor.name) != (*dialect, *name) || args.len() > patterns.len() {
                    return None;
                }
                for (pattern, value) in patterns.iter().zip(args) {
                    self.pattern(pattern, value)?;
                }
                for (index, pattern) in patterns.iter().enumerate().skip(args.len()) {
                    match (pattern, ctor.params.get(index)) {
                        (Pattern::Wildcard, Some((_, Param::Opt(_) | Param::Optional(_)))) => (),
                        _ => return None,
                    }
                }
                Some(())
            }
            Pattern::Nat(expected) => (value == &TypeArg::Nat(*expected)).then_some(()),
            Pattern::NatSum(patterns) => {
                let TypeArg::Nat(remainder) = value else {
                    return None;
                };
                let mut sum = Sum {
                    remainder: *remainder,
                    binders: Vec::new(),
                };
                sum.add_patterns(patterns)?;
                self.sums.push(sum);
                Some(())
            }
        }
    }

    fn solve_sums(&mut self) -> Option<()> {
        while !self.sums.is_empty() {
            let remaining = self.sums.len();
            for index in (0..remaining).rev() {
                if self.sums[index].solve(&mut self.bindings)? {
                    self.sums.swap_remove(index);
                }
            }
            if self.sums.len() == remaining {
                return None;
            }
        }
        Some(())
    }
}

struct Sum {
    remainder: u64,
    binders: Vec<usize>,
}

impl Sum {
    fn add_patterns(&mut self, patterns: &[Pattern]) -> Option<()> {
        for pattern in patterns {
            match pattern {
                Pattern::Nat(n) => self.remainder = self.remainder.checked_sub(*n)?,
                Pattern::Bound(index) => self.binders.push(*index),
                Pattern::NatSum(children) => self.add_patterns(children)?,
                Pattern::Constructor(..) | Pattern::Wildcard => return None,
            }
        }
        Some(())
    }

    // Returns false if two distinct unbound variables still occur in the sum.
    fn solve(&self, bindings: &mut [Option<TypeArg>]) -> Option<bool> {
        let mut remainder = self.remainder;
        let mut unknown = None;
        let mut multiplicity = 0;
        for &index in &self.binders {
            match bindings.get(index)? {
                Some(TypeArg::Nat(value)) => remainder = remainder.checked_sub(*value)?,
                Some(_) => return None,
                None => {
                    if unknown.is_some_and(|previous| previous != index) {
                        return Some(false);
                    }
                    unknown = Some(index);
                    multiplicity += 1;
                }
            }
        }
        if let Some(index) = unknown {
            if !remainder.is_multiple_of(multiplicity) {
                return None;
            }
            bindings[index] = Some(TypeArg::Nat(remainder / multiplicity));
        } else if remainder != 0 {
            return None;
        }
        Some(true)
    }
}

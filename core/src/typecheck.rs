use std::fmt;

use crate::{Context, OpId};

pub(crate) mod contract;

type QueryResult<T> = Result<T, Box<dyn std::error::Error>>;

#[allow(dead_code)]
mod generated {
    include!(concat!(
        env!(stringify!(OUT_DIR)),
        stringify!(/),
        stringify!(signature_sites),
        stringify!(.rs)
    ));
}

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
    Attributes(String),
    RegionEntry,
    Port(String),
    Contextual(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeDiagnostic {
    pub operation: OpId,
    pub site: ObligationSite,
    pub failure: TypeFailure,
    pub expected: Option<crate::TypeId>,
    pub actual: Option<crate::TypeId>,
    explanation: String,
}

impl TypeDiagnostic {
    pub fn detail(&self) -> &str {
        match &self.failure {
            TypeFailure::Signature => stringify!(signature),
            TypeFailure::Attributes(_) => stringify!(attributes),
            TypeFailure::RegionEntry => stringify!(region entry),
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
                if let TypeFailure::Attributes(reason) = &first.failure {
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

pub(crate) fn bind(db: &mut tir_egglog::Database) -> Result<(), tir_egglog::Error> {
    use crate::db::attribute_store::{
        signature_attribute_matches, signature_segment_size, signature_segments_length,
    };
    generated::bind_signature_attribute_matches(db, signature_attribute_matches)?;
    generated::bind_signature_required_attribute(db, |_, kind| Some(!kind.starts_with('?')))?;
    generated::bind_signature_segments_length(db, signature_segments_length)?;
    generated::bind_signature_segment_size(db, signature_segment_size)?;
    Ok(())
}

/// Check the signatures and contextual typing obligations in the current database.
pub fn check_types(context: &Context) -> Result<(), TypeCheckError> {
    let (signatures, contextual) = {
        let mut engine = context.egraph();
        let db = engine.database_mut();
        let diagnostics = (|| -> QueryResult<_> {
            let contracts = contract::Contracts::bind(db)?;
            let result = generated::check(db, &contracts.inputs())?;
            Ok((
                result.signatures(db)?.collect::<QueryResult<Vec<_>>>()?,
                result.contextual(db)?.collect::<QueryResult<Vec<_>>>()?,
            ))
        })();
        db.collect_local_tables();
        diagnostics.map_err(|error| TypeCheckError::Incomplete(error.to_string()))?
    };
    let mut invalid = Vec::with_capacity(signatures.len() + contextual.len());
    for (id, side, slot, reason, expected, actual) in signatures {
        let operation = OpId::from_number(id.raw());
        let site = port_site(side, slot);
        let failure = if side == -2 {
            TypeFailure::Attributes(format!("invalid or missing attribute '{reason}'"))
        } else {
            TypeFailure::Port(reason)
        };
        invalid.push(diagnostic(
            context, operation, site, failure, expected, actual,
        ));
    }
    for (id, reason, slot, expected, actual) in contextual {
        let operation = OpId::from_number(id.raw());
        let site = match reason.as_str() {
            "call argument" | "call callee" | "branch argument" => port_site(0, slot),
            "call result" | "bitcast width" | "function result" => port_site(1, slot),
            _ => ObligationSite::Operation,
        };
        let failure = if reason == "entry" {
            TypeFailure::RegionEntry
        } else {
            TypeFailure::Contextual(reason)
        };
        invalid.push(diagnostic(
            context, operation, site, failure, expected, actual,
        ));
    }
    invalid.sort_by_key(|item| {
        let span = context
            .view()
            .op_location(item.operation)
            .map_or(u32::MAX, |span| span.0);
        let site = match item.site {
            ObligationSite::Operation => (0, 0),
            ObligationSite::Operand(OperandIndex(index)) => (1, index),
            ObligationSite::Result(ResultIndex(index)) => (2, index),
        };
        (span, item.operation.raw(), site, item.detail().to_owned())
    });
    let mut diagnostics = invalid.into_iter();
    match diagnostics.next() {
        Some(first) => Err(TypeCheckError::IllTyped {
            first,
            rest: diagnostics.collect(),
        }),
        None => Ok(()),
    }
}

fn diagnostic(
    context: &Context,
    operation: OpId,
    site: ObligationSite,
    failure: TypeFailure,
    expected: i64,
    actual: i64,
) -> TypeDiagnostic {
    use std::fmt::Write;
    let type_id = |raw| u32::try_from(raw).ok().map(crate::TypeId::from_number);
    let expected = type_id(expected);
    let actual = type_id(actual);
    let spelling = |ty: crate::TypeId| {
        if context.terms().has_type(ty) {
            context.registry().type_to_string(ty)
        } else {
            format!("unresolved type {}", ty.number())
        }
    };
    let mut explanation = String::new();
    if let Some(expected) = expected {
        let description = match &failure {
            TypeFailure::Port(reason) if reason == "substitution" => "conflicts with",
            TypeFailure::Contextual(reason) if reason == "bitcast width" => "expected the width of",
            _ => "expected",
        };
        let _ = write!(explanation, ", {description} {}", spelling(expected));
    } else if matches!(failure, TypeFailure::Port(_))
        && let Some(identity) = context.view().operation_kind(operation)
        && let Some(schema) = crate::OP_SCHEMAS
            .iter()
            .find(|schema| (schema.declaration)() == identity)
    {
        let _ = write!(explanation, ", scheme {}", schema.scheme);
    }
    if let Some(actual) = actual {
        let _ = write!(explanation, ", got {}", spelling(actual));
    }
    if let Some(span) = context.view().op_location(operation) {
        let _ = write!(explanation, " at byte {}", span.0);
    }
    TypeDiagnostic {
        operation,
        site,
        failure,
        expected,
        actual,
        explanation,
    }
}

fn port_site(direction: i64, slot: i64) -> ObligationSite {
    match (direction, usize::try_from(slot)) {
        (0, Ok(index)) => ObligationSite::Operand(OperandIndex(index)),
        (1, Ok(index)) => ObligationSite::Result(ResultIndex(index)),
        _ => ObligationSite::Operation,
    }
}

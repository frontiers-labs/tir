use std::fmt;

use crate::{
    Context, OpId, TypeId,
    operation::{check_opdef_attributes, operand_fields, result_fields},
    schema::OP_SCHEMAS,
};

pub(crate) mod signature;
use signature::{Argument, Port};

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
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeDiagnostic {
    pub operation: OpId,
    pub site: ObligationSite,
    pub failure: TypeFailure,
}

impl TypeDiagnostic {
    pub fn detail(&self) -> &'static str {
        match self.failure {
            TypeFailure::Signature => stringify!(signature),
            TypeFailure::Attributes(_) => stringify!(attributes),
            TypeFailure::RegionEntry => stringify!(region entry),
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
                f.write_str(stringify!( mismatch for operation ))?;
                write!(f, stringify!({:?}), first.operation)
            }
            Self::Incomplete(reason) => f.write_str(reason),
        }
    }
}

impl std::error::Error for TypeCheckError {}

fn arguments<'a>(
    ports: &[Port],
    fields: &[usize],
    types: &'a [TypeId],
) -> Option<Vec<Argument<'a>>> {
    let mut cursor = 0;
    let grouped: Option<Vec<_>> = ports
        .iter()
        .enumerate()
        .map(|(index, port)| {
            let start = cursor;
            cursor += fields[start..]
                .iter()
                .take_while(|&&field| field == index)
                .count();
            match (port, types.get(start..cursor)?) {
                (Port::Fixed(_), [ty]) => Some(Argument::Fixed(*ty)),
                (Port::Optional(_), []) => Some(Argument::Optional(None)),
                (Port::Optional(_), [ty]) => Some(Argument::Optional(Some(*ty))),
                (Port::Many(_), values) => Some(Argument::Many(values)),
                _ => None,
            }
        })
        .collect();
    (cursor == fields.len() && cursor == types.len())
        .then_some(grouped)
        .flatten()
}

fn type_ids(raw: Vec<i64>) -> Option<Vec<TypeId>> {
    raw.into_iter()
        .map(|id| u32::try_from(id).ok().map(TypeId::from_number))
        .collect()
}

/// Check the operation signatures collected by the database-wide IR query.
pub fn check_types(context: &Context) -> Result<(), TypeCheckError> {
    let (sites, invalid_entry, operation_count) = {
        let mut engine = context.egraph();
        let db = engine.database_mut();
        let incomplete =
            |error: Box<dyn std::error::Error>| TypeCheckError::Incomplete(error.to_string());
        let table = db
            .table(stringify!(Operation))
            .map_err(|error| incomplete(Box::new(error)))?;
        let snapshot = generated::sites(db).map_err(incomplete)?;
        let sites = snapshot
            .operations(db)
            .map_err(|error| incomplete(Box::new(error)))?
            .collect::<Result<Vec<_>, _>>()
            .map_err(incomplete)?;
        let invalid_entry = snapshot
            .invalid_entry(db)
            .map_err(|error| incomplete(Box::new(error)))?
            .collect::<Result<Vec<_>, _>>()
            .map_err(incomplete)?;
        (sites, invalid_entry, db.row_count(table))
    };
    if sites.len() != operation_count {
        return Err(TypeCheckError::Incomplete(
            stringify!(Some operations have unresolved ports).into(),
        ));
    }
    let invalid = sites.into_iter().filter_map(|(id, kind, inputs, results)| {
        let id = OpId::from_number(id.raw());
        let op = context.get_op(id);
        let schema = OP_SCHEMAS
            .iter()
            .find(|schema| (schema.declaration)() == kind.declaration());
        if let Some(schema) = schema {
            let has_successors = !context.op_successors(id).is_empty();
            let specs: Vec<_> = if has_successors {
                schema
                    .attributes
                    .iter()
                    .copied()
                    .filter(|spec| spec.ty != "Block")
                    .collect()
            } else {
                schema.attributes.to_vec()
            };
            if let Err(error) =
                check_opdef_attributes(context, &op.attributes(), schema.name, &specs)
            {
                return Some(TypeDiagnostic {
                    operation: id,
                    site: ObligationSite::Operation,
                    failure: TypeFailure::Attributes(error.to_string()),
                });
            }
        }
        let substitution = (|| {
            let schema = schema?;
            let inputs = type_ids(inputs)?;
            let results = type_ids(results)?;
            let operand_slots = operand_fields(&op, schema.name, schema.operands).ok()?;
            let result_slots = result_fields(&op, schema.name, schema.results).ok()?;
            let operands = arguments(schema.signature.inputs, &operand_slots, &inputs)?;
            let results = arguments(schema.signature.outputs, &result_slots, &results)?;
            schema
                .signature
                .substitution(context.terms(), &operands, &results)
        })();
        substitution.is_none().then_some(TypeDiagnostic {
            operation: id,
            site: ObligationSite::Operation,
            failure: TypeFailure::Signature,
        })
    });
    let mut invalid = invalid.chain(invalid_entry.into_iter().map(|(id,)| TypeDiagnostic {
        operation: OpId::from_number(id.raw()),
        site: ObligationSite::Operation,
        failure: TypeFailure::RegionEntry,
    }));
    match invalid.next() {
        Some(first) => Err(TypeCheckError::IllTyped {
            first,
            rest: invalid.collect(),
        }),
        None => Ok(()),
    }
}

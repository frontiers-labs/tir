use crate::builtin::UnitType;
use crate::symbol_table::{symbol_name_of, visibility_of};

use crate as tir;
use crate::{Callable, Context, Operation, Symbol, Terminator, Visibility};

__cdsl_func_FuncOp!();

/// A λ definition named `name`, its `!fn` type read off the entry block of
/// `body` so the signature can never disagree with the parameters.
pub fn lambda(
    context: &Context,
    name: &str,
    ret_type: tir::TypeId,
    body: &tir::RegionHandle,
) -> FuncOpBuilder {
    let parameters: Vec<_> = body.ports().iter().map(tir::Value::ty).collect();
    FuncOpBuilder::new(context)
        .sym_name(name)
        .ret_type(ret_type)
        .result_type(tir::builtin::FnType::new(context, &parameters, ret_type))
        .body(body.id())
}

impl FuncOpBuilder {
    pub fn result_address(self) -> Self {
        self.attr(
            "result_address",
            tir::attributes::AttributeValue::Bool(true),
        )
    }

    pub fn noalias(self, arguments: &[usize]) -> Self {
        self.indexed_arguments("noalias", arguments)
    }

    /// The caller guarantees these argument values contain no undef or poison.
    pub fn defined_arguments(self, arguments: &[usize]) -> Self {
        if arguments.is_empty() {
            return self;
        }
        self.indexed_arguments("defined_args", arguments)
    }

    fn indexed_arguments(self, name: &str, arguments: &[usize]) -> Self {
        self.attr(
            name,
            tir::attributes::AttributeValue::Array(
                arguments
                    .iter()
                    .map(|&argument| tir::attributes::AttributeValue::UInt(argument as u64))
                    .collect::<Vec<_>>()
                    .into(),
            ),
        )
    }

    pub fn argument_alignments(self, alignments: &[u64]) -> Self {
        self.attr(
            "argument_alignments",
            tir::attributes::AttributeValue::Array(
                alignments
                    .iter()
                    .copied()
                    .map(tir::attributes::AttributeValue::UInt)
                    .collect::<Vec<_>>()
                    .into(),
            ),
        )
    }
}

impl Callable for FuncOp {
    fn body(&self) -> Option<tir::RegionId> {
        Some(self.body_region().id())
    }

    fn value(&self) -> tir::ValueId {
        self.fn_value()
    }

    fn params(&self) -> Vec<tir::TypeId> {
        self.parameters().iter().map(tir::Value::ty).collect()
    }

    fn result(&self) -> tir::TypeId {
        self.ret_type()
    }
}

impl FuncOp {
    /// The region holding the body, whichever kind it is. [`FuncOp::body`]
    /// answers with the entry block, which only an ordered body has.
    pub fn body_region(&self) -> tir::RegionHandle {
        self.0.context.get_region(self.0.regions()[0])
    }

    /// The function's parameters: the body region's arguments.
    pub fn parameters(&self) -> Vec<tir::Value> {
        self.body_region().value_arguments()
    }

    /// The λ value this definition produces: what a call to it takes as callee.
    pub fn fn_value(&self) -> tir::ValueId {
        self.result()
    }

    pub fn has_result_address(&self) -> bool {
        self.attr("result_address") == Some(tir::attributes::AttributeValue::Bool(true))
    }

    pub fn argument_alignments(&self) -> Vec<u64> {
        super::argument_alignments(self)
    }

    /// The parameters the caller guarantees name memory nothing else the
    /// function reaches names: a `restrict`-qualified pointer, by index.
    pub fn noalias_arguments(&self) -> Vec<usize> {
        super::indexed_arguments(self, "noalias")
    }
}

impl Symbol for FuncOp {
    fn symbol_name(&self) -> String {
        symbol_name_of(self)
    }

    fn symbol_signature(&self) -> Option<Vec<tir::TypeId>> {
        Some(self.parameters().iter().map(tir::Value::ty).collect())
    }

    fn symbol_result_type(&self) -> Option<tir::TypeId> {
        Some(self.ret_type())
    }

    fn symbol_visibility(&self) -> Visibility {
        visibility_of(self)
    }

    fn is_definition(&self) -> bool {
        true
    }
}

impl FuncOp {
    fn custom_print(&self, fmt: &mut tir::IRFormatter) -> Result<(), std::fmt::Error> {
        use tir::Operation;

        fmt.write(format!("%{} = func.func", self.fn_value().number()))?;
        if self.symbol_visibility() == Visibility::Private {
            fmt.write(" private")?;
        }

        let sym_name = match self.attr("sym_name") {
            Some(tir::attributes::AttributeValue::Str(s)) => s.to_string(),
            Some(_) => panic!("sym_name must be a string"),
            None => "unknown".to_string(),
        };

        fmt.write(format!(" @{}", sym_name))?;

        let context = self.0.context.clone();
        let args = self.parameters();

        fmt.write("(")?;
        for (i, arg) in args.iter().enumerate() {
            if i > 0 {
                fmt.write(", ")?;
            }
            fmt.write(format!("%{}: ", arg.id().number()))?;
            context.registry().print_type(arg.ty(), fmt)?;
        }
        fmt.write(")")?;

        let ret_type = self.ret_type();

        if ret_type != UnitType::new(&context) {
            fmt.write(" -> ")?;
            context.registry().print_type(ret_type, fmt)?;
        }
        if let Some(tir::attributes::AttributeValue::Bool(signed)) =
            self.attr("return_extend_signed")
        {
            fmt.write(if signed {
                " signext_return"
            } else {
                " zeroext_return"
            })?;
        }
        if self.has_result_address() {
            fmt.write(" result_address")?;
        }
        super::print_keyed_list(fmt, "argument_alignments", &self.argument_alignments())?;
        super::print_keyed_list(fmt, "noalias", &self.noalias_arguments())?;
        super::print_keyed_list(
            fmt,
            "defined_args",
            &super::indexed_arguments(self, "defined_args"),
        )?;
        if let Some(assignment) = self.attr(tir::backend::ASSIGNMENT_ATTR) {
            fmt.write(" assignment ")?;
            assignment.print(fmt, &context)?;
        }
        if let Some(spill_slots) = self.attr(tir::backend::SPILL_SLOTS_ATTR) {
            fmt.write(" spill_slots ")?;
            spill_slots.print(fmt, &context)?;
        }

        tir::region_format::print_op_region(fmt, &context, self, 0)?;

        Ok(())
    }

    fn custom_parse(
        parser: &mut tir::parse::text::Parser,
        context: &tir::Context,
    ) -> Result<Box<dyn tir::Operation>, (tir::parse::Span, tir::Error)> {
        // The function's rows share chunks with no other function's.

        use tir::parse::common::Cursor;

        let is_private = parser.parse_token("private");

        let sym_name = parser
            .parse_symbol_name()
            .ok_or_else(|| (parser.span(), tir::Error::ExpectedSymbolName))?
            .to_string();

        let block_args = parser
            .parse_delimited("(", ")", |parser| {
                let val_name = parser
                    .parse_value_ref()
                    .ok_or_else(|| (parser.span(), tir::Error::ExpectedValueRef))?
                    .to_string();

                if !parser.parse_token(":") {
                    return Err((parser.span(), tir::Error::ExpectedToken(":")));
                }

                let ty = parser
                    .parse_type(context)?
                    .ok_or_else(|| (parser.span(), tir::Error::ExpectedType))?;

                let value = context.builder().create_value(ty, None);
                parser.define_value(&val_name, value.id());
                Ok(value)
            })?
            .ok_or_else(|| (parser.span(), tir::Error::ExpectedToken("(")))?;

        let ret_type = if parser.parse_token("->") {
            parser
                .parse_type(context)?
                .ok_or_else(|| (parser.span(), tir::Error::ExpectedType))?
        } else {
            UnitType::new(context)
        };
        let return_extension = if parser.parse_token("signext_return") {
            Some(true)
        } else if parser.parse_token("zeroext_return") {
            Some(false)
        } else {
            None
        };
        let result_address = parser.parse_token("result_address");
        let argument_alignments =
            super::parse_keyed_array(parser, context, "argument_alignments", "alignment list")?;
        let noalias = super::parse_keyed_array(parser, context, "noalias", "argument list")?;
        let defined_args =
            super::parse_keyed_array(parser, context, "defined_args", "argument list")?;
        let assignment =
            super::parse_keyed_array(parser, context, tir::backend::ASSIGNMENT_ATTR, "assignment")?;
        let spill_slots = super::parse_keyed_array(
            parser,
            context,
            tir::backend::SPILL_SLOTS_ATTR,
            "spill slots",
        )?;

        let parameters: Vec<tir::TypeId> = block_args.iter().map(tir::Value::ty).collect();
        let body_region = parser.parse_region_with_entry_args(context, block_args)?;

        let mut builder = FuncOpBuilder::new(context)
            .sym_name(sym_name.as_str())
            .ret_type(ret_type)
            .result_type(tir::builtin::FnType::new(context, &parameters, ret_type))
            .body(body_region.id());
        if let Some(signed) = return_extension {
            builder = builder.attr(
                "return_extend_signed",
                tir::attributes::AttributeValue::Bool(signed),
            );
        }
        if result_address {
            builder = builder.result_address();
        }
        if let Some(argument_alignments) = argument_alignments {
            builder = builder.attr("argument_alignments", argument_alignments);
        }
        if let Some(noalias) = noalias {
            builder = builder.attr("noalias", noalias);
        }
        if let Some(defined_args) = defined_args {
            builder = builder.attr("defined_args", defined_args);
        }
        if let Some(assignment) = assignment {
            builder = builder.attr(
                tir::backend::ASSIGNMENT_ATTR,
                parser.resolve_attribute_values(assignment),
            );
        }
        if let Some(spill_slots) = spill_slots {
            builder = builder.attr(
                tir::backend::SPILL_SLOTS_ATTR,
                parser.resolve_attribute_values(spill_slots),
            );
        }
        if is_private {
            builder = builder.attr(
                "sym_visibility",
                tir::attributes::AttributeValue::Str("private".to_string().into()),
            );
        }

        Ok(Box::new(builder.build()))
    }
}

__cdsl_func_ReturnOp!();

impl ReturnOp {
    /// The value the function returns, or `None` for a void return. The
    /// state operand names the memory handed back to the caller, not a
    /// value.
    pub fn returned_value(&self) -> Option<crate::ValueId> {
        self.value_operands().first().copied()
    }
}

impl Terminator for ReturnOp {}

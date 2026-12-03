use crate::BlockHandle;
use crate::RegionHandle;
use std::any::Any;
use std::collections::HashSet;
use tir_adt::IndexMap;

use crate::attributes::{AttributeValue, NamedAttribute};
use crate::block::BlockId;
use crate::value::{Value, ValueId};
use crate::{Context, Error, OpId, Operation};

use super::common::{Cursor, Span};
use super::text::Parser as TextParser;

type ParseResult<T> = Result<T, (Span, Error)>;
/// An unordered body: its operations and its results.
type NodesBody = (Vec<OpId>, Vec<ValueId>);
type BlockLabel = (String, BlockArguments, Vec<NamedAttribute>);
/// The `(%a: !ty, %s: !state<memory>)` argument list of a block label.
type BlockArguments = Vec<(String, crate::TypeId)>;

pub fn parse_ir<T: Operation>(context: &Context, src: &str) -> Result<T, (Span, Error)> {
    let mut parser = TextParser::new(src);

    parse_attribute_aliases(&mut parser, context)?;
    let op = parse_single_op(&mut parser, context)?;
    finish_parse(&mut parser, context)?;
    let any: Box<dyn Any> = op.into_any();
    let op = any
        .downcast::<T>()
        .map(|t| *t)
        .map_err(|_| (Span(0), Error::ExpectedOperation(T::dialect(), T::name())))?;

    Ok(op)
}

/// Parse a `builtin.module`, merging the fallback layout spec returned by
/// `resolve_default` with any `layout.spec` declared on the module before the
/// module op is created.
pub fn parse_module_with_layout<F>(
    context: &Context,
    src: &str,
    resolve_default: F,
) -> Result<crate::builtin::ModuleOp, (Span, Error)>
where
    F: FnOnce(Option<&crate::TargetEnv>) -> Result<Option<AttributeValue>, String>,
{
    let mut parser = TextParser::new(src);
    parse_attribute_aliases(&mut parser, context)?;
    parser.skip_trivia();
    let origin = context.builder().set_origin(Some(parser.span()));
    let module = parse_module_op(&mut parser, context, resolve_default);
    context.builder().set_origin(origin);
    let module = module?;
    finish_parse(&mut parser, context)?;
    Ok(module)
}

fn finish_parse(parser: &mut TextParser<'_>, context: &Context) -> ParseResult<()> {
    bind_forward_references(parser, context)?;
    // Core types such as `!array` are declared for every module.
    if let Some(core) = context.registry().core_type_names() {
        parser
            .type_defs
            .extend(core.iter().map(|name| name.to_string()));
    }
    if let Some((span, name)) = parser.undeclared_type() {
        return Err((
            span,
            Error::VerificationError(format!("type `!{name}` has no type.def in this module")),
        ));
    }
    Ok(())
}

fn parse_module_op<F>(
    parser: &mut TextParser<'_>,
    context: &Context,
    resolve_default: F,
) -> ParseResult<crate::builtin::ModuleOp>
where
    F: FnOnce(Option<&crate::TargetEnv>) -> Result<Option<AttributeValue>, String>,
{
    let Some(first) = parser.parse_ident() else {
        return Err((parser.span(), Error::ExpectedOpName));
    };
    let (dialect, name) = if parser.parse_token(".") {
        let Some(op_name) = parser.parse_ident() else {
            return Err((parser.span(), Error::ExpectedOpName));
        };
        (first, op_name)
    } else {
        ("builtin", first)
    };
    if dialect != "builtin" || name != "module" {
        return Err((parser.span(), Error::ExpectedOperation("builtin", "module")));
    }
    parser.skip_trivia();

    let mark = parser.pos();
    let mut parsed_attributes = Vec::new();
    if parser.parse_token("{") && !parser.parse_token("}") {
        let complete = loop {
            let Some(attr_name) = parser.parse_attribute_name() else {
                break false;
            };
            if !parser.parse_token("=") {
                break false;
            }
            let Some(value) = parser.parse_attribute_value(context)? else {
                break false;
            };
            parsed_attributes.push(context.named_attribute(&attr_name, value));
            if parser.parse_token("}") {
                break true;
            }
            if !parser.parse_token(",") {
                break false;
            }
        };
        if !complete {
            parser.set_pos(mark);
            parsed_attributes.clear();
        }
    }

    let env_sym = context.sym(crate::TARGET_ENV);
    let target_env = env_sym.and_then(|sym| {
        parsed_attributes
            .iter()
            .find(|attr| attr.name == sym)
            .and_then(|attr| crate::TargetEnv::from_value(&attr.value))
    });
    let default_layout = resolve_default(target_env.as_ref())
        .map_err(|error| (parser.span(), Error::VerificationError(error)))?;
    if let Some(AttributeValue::LayoutSpec(default_spec)) = default_layout {
        let layout_sym = context.intern(crate::LAYOUT_SPEC);
        let mut merged = (*default_spec).clone();
        if let Some(existing) = parsed_attributes
            .iter_mut()
            .find(|attr| attr.name == layout_sym)
        {
            if let AttributeValue::LayoutSpec(declared) = &existing.value {
                merged.merge(declared);
            }
            existing.value = AttributeValue::LayoutSpec(std::sync::Arc::new(merged));
        } else {
            parsed_attributes.push(NamedAttribute::new(
                layout_sym,
                AttributeValue::LayoutSpec(std::sync::Arc::new(merged)),
            ));
        }
    }

    let mut builder =
        crate::builtin::ModuleOpBuilder::new(context).body(parser.parse_region(context)?.id());
    for attribute in parsed_attributes {
        builder = builder.attr_sym(attribute.name, attribute.value);
    }
    Ok(builder.build())
}

/// Parse a single operation from `src`, returning it detached from any block.
/// Operand value references resolve by numeric id (e.g. `%5` is `ValueId(5)`),
/// so callers can wire operands to existing values. The op is registered in the
/// context; its results receive fresh value ids.
pub fn parse_op(context: &Context, src: &str) -> Result<Box<dyn Operation>, (Span, Error)> {
    let mut parser = TextParser::new(src);
    parser.forbid_forward_references();
    parse_attribute_aliases(&mut parser, context)?;
    let op = parse_single_op(&mut parser, context)?;
    bind_forward_references(&mut parser, context)?;
    Ok(op)
}

fn bind_forward_references(parser: &mut TextParser<'_>, context: &Context) -> ParseResult<()> {
    let bindings = parser
        .forward_bindings()
        .map_err(|error| (parser.span(), error))?;
    if bindings.is_empty() {
        return Ok(());
    }
    context.builder().bind_forward_values(&bindings);
    Ok(())
}

fn parse_attribute_aliases<'src>(
    parser: &mut TextParser<'src>,
    context: &Context,
) -> ParseResult<()> {
    parser.skip_trivia();
    while parser.peek_char() == Some('#') {
        parser.parse_token("#");
        let name = parser
            .parse_ident()
            .ok_or_else(|| (parser.span(), Error::ExpectedToken("alias name")))?
            .to_string();
        if !parser.parse_token("=") {
            return Err((parser.span(), Error::ExpectedToken("=")));
        }
        let value = parser
            .parse_attribute_value(context)?
            .ok_or_else(|| (parser.span(), Error::ExpectedToken("attribute value")))?;
        parser.define_alias(&name, value);
    }
    Ok(())
}

pub(crate) fn parse_single_op<'src>(
    parser: &mut TextParser<'src>,
    context: &Context,
) -> Result<Box<dyn Operation>, (Span, Error)> {
    parser.skip_trivia();
    // Every op the op's parser adds, nested ones aside, is located at its text.
    let origin = context.builder().set_origin(Some(parser.span()));
    let op = parse_located_op(parser, context);
    context.builder().set_origin(origin);
    op
}

fn parse_located_op<'src>(
    parser: &mut TextParser<'src>,
    context: &Context,
) -> Result<Box<dyn Operation>, (Span, Error)> {
    // Optional result binding prefix: `%2 =` or `%2, %3 =`. The builder
    // allocates the concrete ValueIds; the names are bound once the op exists
    // so later operands resolve by name rather than by a literal id.
    let result_names = parse_result_prefix(parser)?;

    if let Some(first) = parser.parse_ident() {
        let (dialect, name) = if parser.parse_token(".") {
            if let Some(op_name) = parser.parse_attribute_name() {
                (first, op_name)
            } else {
                return Err((parser.span(), Error::ExpectedOpName));
            }
        } else {
            ("builtin", first.to_string())
        };

        parser.skip_trivia();
        let op_parser = context
            .registry()
            .get_parser(dialect, &name)
            .map_err(|e| (parser.span(), e))?;

        let op = op_parser(parser, context)?;
        if context.get_op(op.id()).is::<crate::backend::SymbolOp>() {
            let handle = context.get_op(op.id());
            for attr_name in [
                crate::backend::ASSIGNMENT_ATTR,
                crate::backend::SPILL_SLOTS_ATTR,
            ] {
                if let Some(attr) = handle.attr(attr_name) {
                    let resolved = parser.resolve_attribute_values(attr);
                    context.builder().set_op_attr(op.id(), attr_name, resolved);
                }
            }
        }
        // A name past what the op's own parser produced binds a state the text
        // says it leaves, at whatever count the text names.
        let unit = crate::builtin::UnitType::new(context);
        let hides_unit_result = context.get_op(op.id()).has_interface::<dyn crate::Apply>();
        let results: Vec<ValueId> = context
            .get_op(op.id())
            .results()
            .into_iter()
            .filter(|&result| !hides_unit_result || context.view().get_value(result).ty() != unit)
            .collect();
        if !result_names.is_empty() && result_names.len() < results.len() {
            return Err((
                parser.span(),
                Error::VerificationError(format!(
                    "{dialect}.{name} produces {} results but {} are named",
                    results.len(),
                    result_names.len()
                )),
            ));
        }
        for (index, result_name) in result_names.iter().enumerate() {
            let result = if let Some(result) = results.get(index).copied() {
                result
            } else {
                let state_index = index - results.len();
                let handle = context.get_op(op.id());
                let mut resources: Vec<_> = handle
                    .state_operands()
                    .into_iter()
                    .filter_map(|state| {
                        crate::builtin::StateType::view(context.view().get_value(state).ty())
                            .map(|s| s.resource())
                    })
                    .collect();
                if let Some(effects) = handle.clone().as_interface::<dyn crate::ResourceEffects>() {
                    for effect in effects.resource_effects() {
                        if !resources.contains(&effect.resource) {
                            resources.push(effect.resource);
                        }
                    }
                }
                if handle.has_interface::<dyn crate::PromotableAllocation>()
                    && !resources.contains(&crate::builtin::StateResource::Memory)
                {
                    resources.push(crate::builtin::StateResource::Memory);
                }
                let repeated = resources
                    .first()
                    .copied()
                    .filter(|resource| resources.iter().all(|candidate| candidate == resource));
                let resource = resources
                    .get(state_index)
                    .copied()
                    .or(repeated)
                    .ok_or_else(|| {
                        (
                            parser.span(),
                            Error::VerificationError(format!(
                                "{dialect}.{name} cannot infer the type of state result {}",
                                state_index + 1
                            )),
                        )
                    })?;
                context
                    .builder()
                    .append_result(op.id(), crate::builtin::StateType::new(context, resource))
            };
            parser.define_value(result_name, result);
        }
        Ok(op)
    } else {
        Err((parser.span(), Error::ExpectedOpName))
    }
}

fn parse_result_prefix(parser: &mut TextParser<'_>) -> ParseResult<Vec<String>> {
    let mark = parser.pos();
    let mut result_names = Vec::new();
    while let Some(name) = parser.parse_value_ref() {
        result_names.push(name.to_string());
        if !parser.parse_token(",") {
            break;
        }
    }
    if result_names.is_empty() || !parser.parse_token("=") {
        parser.set_pos(mark);
        return Ok(Vec::new());
    }
    Ok(result_names)
}

impl<'src> TextParser<'src> {
    pub fn parse_region(&mut self, context: &Context) -> Result<RegionHandle, (Span, Error)> {
        self.parse_region_with_entry_args(context, vec![])
    }

    /// Parse a region body, ordered or unordered.
    ///
    /// Which one it is, the text says: a `^label:` makes it a control-flow
    /// graph, a trailing `-> %v, ...` line makes it a dependence graph, and a
    /// body with neither is an ordered region of one implicit block. So the
    /// entry block is created only once something needs it, and `entry_args`
    /// become that block's arguments or, in an unordered body, the region's own
    /// ports.
    pub fn parse_region_with_entry_args(
        &mut self,
        context: &Context,
        entry_args: Vec<Value>,
    ) -> Result<RegionHandle, (Span, Error)> {
        self.parse_region_with_transform(context, entry_args, |_, _, results| Ok(results))
    }

    pub(crate) fn parse_region_with_transform(
        &mut self,
        context: &Context,
        entry_args: Vec<Value>,
        transform: impl FnOnce(&[Value], &mut Vec<OpId>, Vec<ValueId>) -> Result<Vec<ValueId>, Error>,
    ) -> Result<RegionHandle, (Span, Error)> {
        if !self.parse_token("{") {
            return Err((self.span(), Error::ExpectedToken("{")));
        }

        let region = crate::RegionHandle::create(context);
        let enclosing = self.region_parse.take();
        self.region_parse = Some(super::text::RegionParseState {
            region: region.id(),
            labels: IndexMap::new(),
            defined: HashSet::new(),
            entry: None,
            arguments: entry_args,
        });

        let result = self.parse_region_body(context, &region);
        let state = self.region_parse.take();
        self.region_parse = enclosing;
        let results = result?;

        let state = state.expect("the region parse scope survives its region");
        if let Some(name) = state
            .labels
            .keys()
            .find(|name| !state.defined.contains(*name))
        {
            return Err((
                self.span(),
                Error::VerificationError(format!("block ^{name} is referenced but never defined")),
            ));
        }
        match results {
            Some((mut ops, results)) => {
                let results = transform(&state.arguments, &mut ops, results)
                    .map_err(|error| (self.span(), error))?;
                context
                    .builder()
                    .set_region_nodes(region.id(), state.arguments, ops, results);
            }
            None => {
                // A body with no statements at all still owns the block its
                // arguments belong to.
                if state.entry.is_none() {
                    let block = crate::BlockHandle::create(context, state.arguments);
                    region.add_block(block.id());
                }
            }
        }
        Ok(region)
    }

    fn parse_region_body(
        &mut self,
        context: &Context,
        region: &RegionHandle,
    ) -> ParseResult<Option<NodesBody>> {
        let mut current: Option<BlockHandle> = None;
        let mut loose: Vec<OpId> = vec![];
        loop {
            self.skip_trivia();
            if self.parse_token("}") {
                self.flush_loose(context, region, &mut current, &loose);
                return Ok(None);
            }

            if let Some(results) = self.try_parse_region_results(context)? {
                if current.is_some() || !region.block_ids().is_empty() {
                    return Err((
                        self.span(),
                        Error::VerificationError(
                            "an unordered region names its results, so it has no blocks"
                                .to_string(),
                        ),
                    ));
                }
                if !self.parse_token("}") {
                    return Err((self.span(), Error::ExpectedToken("}")));
                }
                return Ok(Some((loose, results)));
            }

            if let Some((label, block_args, attrs)) = self.try_parse_block_label(context)? {
                self.flush_loose(context, region, &mut current, &loose);
                loose.clear();
                let entry = self.entry_block(context, region);
                let state = self
                    .region_parse
                    .as_mut()
                    .expect("block labels require an active region parse scope");
                if current.is_none() && !state.labels.contains_key(&label) {
                    state.labels.insert(label.clone(), entry);
                    state.defined.insert(label.clone());
                }
                let block = self.block_at_label(context, region, &label, block_args)?;
                for attr in attrs {
                    context.builder().set_block_attr(
                        block.id(),
                        &context.resolve(attr.name),
                        attr.value,
                    );
                }
                current = Some(block);
                continue;
            }

            let op = parse_single_op(self, context)?;
            match &current {
                Some(block) => context.builder().insert(block.end(), op.id()),
                None => loose.push(op.id()),
            }
        }
    }

    fn flush_loose(
        &mut self,
        context: &Context,
        region: &RegionHandle,
        current: &mut Option<BlockHandle>,
        loose: &[OpId],
    ) {
        if current.is_some() || loose.is_empty() {
            return;
        }
        let entry = self.entry_block(context, region);
        let block = context.get_block(entry);
        for op in loose {
            context.builder().insert(block.end(), *op);
        }
        *current = Some(block);
    }

    fn entry_block(&mut self, context: &Context, region: &RegionHandle) -> BlockId {
        let state = self
            .region_parse
            .as_mut()
            .expect("a region body parses inside its own scope");
        if let Some(entry) = state.entry {
            return entry;
        }
        let block = crate::BlockHandle::create(context, std::mem::take(&mut state.arguments));
        region.add_block(block.id());
        let state = self.region_parse.as_mut().expect("scope checked above");
        state.entry = Some(block.id());
        state.labels.insert("bb0".to_string(), block.id());
        state.defined.insert("bb0".to_string());
        block.id()
    }

    fn try_parse_region_results(&mut self, context: &Context) -> ParseResult<Option<Vec<ValueId>>> {
        if !self.parse_token("->") {
            return Ok(None);
        }
        let mut results = vec![];
        while let Some(name) = self.parse_value_ref().map(str::to_string) {
            results.push(self.resolve_value(context, &name));
            if !self.parse_token(",") {
                break;
            }
        }
        Ok(Some(results))
    }

    pub(crate) fn resolve_region_block_label(
        &mut self,
        context: &Context,
        name: &str,
        block_arg_types: &[crate::TypeId],
    ) -> Result<BlockId, (Span, Error)> {
        // The entry block is implicit and printed as `^bb0`, so a branch back to
        // it is what brings it into being when nothing else has.
        if name == "bb0"
            && let Some(region) = self.region_parse.as_ref().map(|state| state.region)
        {
            let region = context.get_region(region);
            self.entry_block(context, &region);
        }
        let Some(state) = &mut self.region_parse else {
            // Detached parses (no region scope) address blocks by raw id.
            return name
                .strip_prefix("bb")
                .and_then(|n| n.parse::<u32>().ok())
                .map(BlockId::from_number)
                .ok_or_else(|| {
                    (
                        self.span(),
                        Error::VerificationError(format!(
                            "block ^{name} is not defined in this region"
                        )),
                    )
                });
        };

        if let Some(id) = state.labels.get(name) {
            let block = context.get_block(*id);
            if !block_arg_types.is_empty() && block.arguments().is_empty() {
                return Err((
                    self.span(),
                    Error::VerificationError(format!(
                        "block ^{name} was already referenced without arguments"
                    )),
                ));
            }
            return Ok(*id);
        }

        let builder = context.builder();
        let block_args = block_arg_types
            .iter()
            .map(|ty| builder.create_value(*ty, None))
            .collect();
        let block = crate::BlockHandle::create(context, block_args);
        state.labels.insert(name.to_string(), block.id());
        Ok(block.id())
    }

    fn try_parse_block_label(&mut self, context: &Context) -> ParseResult<Option<BlockLabel>> {
        let mark = self.pos();
        let Some(label) = self.parse_block_label().map(str::to_string) else {
            return Ok(None);
        };

        let block_args = if self.parse_token("(") {
            self.parse_block_argument_list(context)?
        } else {
            vec![]
        };

        let attrs = if self.parse_token("{") {
            self.parse_block_attribute_list(context)?
        } else {
            vec![]
        };

        if !self.parse_token(":") {
            self.set_pos(mark);
            return Ok(None);
        }

        Ok(Some((label, block_args, attrs)))
    }

    fn parse_block_attribute_list(
        &mut self,
        context: &Context,
    ) -> ParseResult<Vec<NamedAttribute>> {
        let mut attrs = vec![];
        loop {
            if self.parse_token("}") {
                return Ok(attrs);
            }

            let name = self
                .parse_ident()
                .ok_or_else(|| (self.span(), Error::ExpectedToken("attribute name")))?
                .to_string();
            if !self.parse_token("=") {
                return Err((self.span(), Error::ExpectedToken("=")));
            }

            let value = if let Some(s) = self.parse_string() {
                AttributeValue::Str(s.to_string().into())
            } else if let Some(f) = self.parse_float() {
                AttributeValue::F64(f)
            } else if let Some(n) = self.parse_number() {
                AttributeValue::Int(n)
            } else {
                match self.parse_ident() {
                    Some("true") => AttributeValue::Bool(true),
                    Some("false") => AttributeValue::Bool(false),
                    _ => return Err((self.span(), Error::ExpectedToken("attribute value"))),
                }
            };
            attrs.push(NamedAttribute::new(context.intern(&name), value));

            if self.parse_token("}") {
                return Ok(attrs);
            }
            if !self.parse_token(",") {
                return Err((self.span(), Error::ExpectedToken(",")));
            }
        }
    }

    fn parse_block_argument_list(
        &mut self,
        context: &Context,
    ) -> Result<BlockArguments, (Span, Error)> {
        let mut args = vec![];

        loop {
            if self.parse_token(")") {
                return Ok(args);
            }

            let name = self
                .parse_value_ref()
                .ok_or_else(|| (self.span(), Error::ExpectedValueRef))?
                .to_string();

            if !self.parse_token(":") {
                return Err((self.span(), Error::ExpectedToken(":")));
            }

            let ty = self
                .parse_type(context)?
                .ok_or_else(|| (self.span(), Error::ExpectedType))?;
            args.push((name, ty));

            if self.parse_token(")") {
                return Ok(args);
            }
            if !self.parse_token(",") {
                return Err((self.span(), Error::ExpectedToken(",")));
            }
        }
    }

    fn block_at_label(
        &mut self,
        context: &Context,
        region: &RegionHandle,
        label: &str,
        named_args: BlockArguments,
    ) -> Result<BlockHandle, (Span, Error)> {
        let state = self
            .region_parse
            .as_ref()
            .expect("block labels require an active region parse scope");

        // A forward branch may have allocated placeholders. The definition
        // supplies their declared types.
        if let Some(id) = state.labels.get(label).copied() {
            let already_defined = state.defined.contains(label);
            let block = context.get_block(id);
            let arguments = block.arguments();
            if !named_args.is_empty() && arguments.is_empty() && !already_defined {
                let builder = context.builder();
                for (index, (name, ty)) in named_args.iter().enumerate() {
                    let arg = builder.append_block_argument(id, index, *ty);
                    self.define_value(name, arg.id());
                }
            } else {
                if !named_args.is_empty() && named_args.len() != arguments.len() {
                    return Err((
                        self.span(),
                        Error::VerificationError(format!(
                            "block ^{label} declares {} arguments after a reference with {}",
                            named_args.len(),
                            arguments.len(),
                        )),
                    ));
                }
                for (index, ((name, ty), arg)) in named_args.iter().zip(arguments).enumerate() {
                    if arg.ty() != *ty {
                        context.builder().retype_block_argument(id, index, *ty);
                    }
                    self.define_value(name, arg.id());
                }
            }
            let state = self.region_parse.as_mut().expect("scope checked above");
            if state.defined.insert(label.to_string()) {
                region.add_block(id);
            }
            return Ok(block);
        }

        let builder = context.builder();
        let block_args: Vec<Value> = named_args
            .iter()
            .map(|(_, ty)| builder.create_value(*ty, None))
            .collect();
        for ((name, _), arg) in named_args.iter().zip(&block_args) {
            self.define_value(name, arg.id());
        }
        let block = crate::BlockHandle::create(context, block_args);
        region.add_block(block.id());
        let state = self.region_parse.as_mut().expect("scope checked above");
        state.labels.insert(label.to_string(), block.id());
        state.defined.insert(label.to_string());
        Ok(block)
    }
}

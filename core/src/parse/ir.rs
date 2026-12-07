use std::any::Any;
use std::collections::HashSet;
use tir_adt::IndexMap;

use crate::block::BlockId;
use crate::expr::{ExprId, ExprView, MetaEntry};
use crate::value::{Value, ValueId};
use crate::{BlockHandle, Context, Error, InsertionPoint, NewOp, OpId, Operation, RegionHandle};

use super::common::{Cursor, Span};
use super::text::Parser as TextParser;

type ParseResult<T> = Result<T, (Span, Error)>;
type NodesBody = (Vec<OpId>, Vec<ValueId>);
type BlockLabel = (String, BlockArguments, Vec<MetaEntry>);
type BlockArguments = Vec<(String, crate::TypeId)>;

pub fn parse_ir<T: Operation>(context: &Context, src: &str) -> Result<T, (Span, Error)> {
    let mut parser = TextParser::new(src);

    parse_expr_aliases(&mut parser, context)?;
    let op = parse_single_op(&mut parser, context)?;
    finish_parse(&mut parser, context)?;
    let any: Box<dyn Any> = op.into_any();
    let op = any
        .downcast::<T>()
        .map(|t| *t)
        .map_err(|_| (Span(0), Error::ExpectedOperation(T::dialect(), T::name())))?;

    Ok(op)
}

/// Generic attribute-free operation parser invoked by `define_op!`:
/// `dialect.op(expr0, expr1, ...) : !ty0 @{key = val, ...}`.
#[inline]
pub fn parse_generic_op<T: Operation>(
    parser: &mut TextParser<'_>,
    context: &Context,
) -> Result<Box<dyn Operation>, (Span, Error)> {
    parse_generic_op_erased(
        parser,
        context,
        T::native_identity(),
        T::from_op_instance_dyn,
    )
}

#[doc(hidden)]
#[inline(never)]
pub fn parse_generic_op_erased(
    parser: &mut TextParser<'_>,
    context: &Context,
    identity: crate::NativeIdentity,
    construct: fn(crate::OpHandle) -> Box<dyn Operation>,
) -> Result<Box<dyn Operation>, (Span, Error)> {
    let is_type_def = identity == crate::builtin::TypeDefOp::native_identity();
    let saved_type_params = if is_type_def {
        Some(parser.type_params.clone())
    } else {
        None
    };
    let mut operand_index = 0usize;
    let mut operands = parser
        .parse_delimited("(", ")", |parser| {
            let expr = parser
                .parse_expr(context)?
                .ok_or_else(|| (parser.span(), Error::ExpectedToken("operand expression")))?;
            if is_type_def {
                if operand_index == 0
                    && let ExprView::String(sym) = context.view().expr(expr)
                {
                    parser.type_defs.insert(context.resolve(sym));
                } else if operand_index == 1
                    && let ExprView::Option(Some(list_id)) = context.view().expr(expr)
                    && let ExprView::List(items) = context.view().expr(list_id)
                {
                    let view = context.view();
                    for item in items {
                        match view.expr(item) {
                            ExprView::String(sym) => {
                                let text = context.resolve(sym);
                                let name = text.split(':').next().unwrap_or(&text).trim();
                                parser.type_params.push(name.to_string());
                            }
                            ExprView::Term { args, .. } => {
                                if let Some(&name_id) = args.first()
                                    && let ExprView::String(sym) = view.expr(name_id)
                                {
                                    parser.type_params.push(context.resolve(sym));
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            operand_index += 1;
            Ok(expr)
        })?
        .unwrap_or_default();
    if let Some(prev) = saved_type_params {
        parser.type_params = prev;
    }

    if operands.is_empty()
        && identity == crate::builtin::ModuleOp::native_identity()
        && parser.peek_char() == Some('{')
    {
        let region = parser.parse_region(context)?;
        operands.push(context.expr(ExprView::Region(region.id())));
    }

    let mut results = Vec::new();
    if parser.parse_token(":") {
        if let Some(tys) = parser.parse_delimited("(", ")", |parser| {
            parser
                .parse_type(context)?
                .ok_or_else(|| (parser.span(), Error::ExpectedType))
        })? {
            for ty in tys {
                results.push(context.builder().create_value(ty, None).id());
            }
        } else {
            let ty = parser
                .parse_type(context)?
                .ok_or_else(|| (parser.span(), Error::ExpectedType))?;
            results.push(context.builder().create_value(ty, None).id());
        }
    }

    let meta = parser.parse_meta_block(context)?;
    let handle = NewOp::from_declaration(identity, operands, results, meta)
        .insert(context, InsertionPoint::Root);
    Ok(construct(handle))
}

/// Parse a `builtin.module`, merging the fallback layout spec returned by
/// `resolve_default` with any `layout.spec` metadata declared on the module.
pub fn parse_module_with_layout<F>(
    context: &Context,
    src: &str,
    resolve_default: F,
) -> Result<crate::builtin::ModuleOp, (Span, Error)>
where
    F: FnOnce(Option<&crate::TargetEnv>) -> Result<Option<ExprId>, String>,
{
    let mut parser = TextParser::new(src);
    parse_expr_aliases(&mut parser, context)?;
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
    F: FnOnce(Option<&crate::TargetEnv>) -> Result<Option<ExprId>, String>,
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

    let operands = if parser.peek_char() == Some('(') {
        parser
            .parse_delimited("(", ")", |parser| {
                parser
                    .parse_expr(context)?
                    .ok_or_else(|| (parser.span(), Error::ExpectedToken("expression")))
            })?
            .unwrap_or_default()
    } else {
        let region = parser.parse_region(context)?;
        vec![context.expr(ExprView::Region(region.id()))]
    };

    let mut meta = parser.parse_meta_block(context)?;
    let env_sym = context.intern(crate::TARGET_ENV);
    let target_env = meta
        .iter()
        .find(|m| m.name == env_sym)
        .and_then(|m| crate::TargetEnv::from_expr(context, m.value));
    let default_layout = resolve_default(target_env.as_ref())
        .map_err(|error| (parser.span(), Error::VerificationError(error)))?;

    if let Some(default_expr) = default_layout
        && let Some(mut merged) = crate::layout::LayoutSpec::from_expr(context, default_expr)
    {
        let layout_sym = context.intern(crate::LAYOUT_SPEC);
        if let Some(existing) = meta.iter_mut().find(|m| m.name == layout_sym) {
            if let Some(declared) = crate::layout::LayoutSpec::from_expr(context, existing.value) {
                merged.merge(&declared);
            }
            existing.value = merged.to_expr(context);
        } else {
            meta.push(MetaEntry::new(layout_sym, merged.to_expr(context)));
        }
    }

    let handle = NewOp::new::<crate::builtin::ModuleOp>(operands, Vec::new(), meta)
        .insert(context, InsertionPoint::Root);
    Ok(crate::builtin::ModuleOp::from_op_instance(handle))
}

pub fn parse_op(context: &Context, src: &str) -> Result<Box<dyn Operation>, (Span, Error)> {
    let mut parser = TextParser::new(src);
    parser.forbid_forward_references();
    parse_expr_aliases(&mut parser, context)?;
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

fn parse_expr_aliases<'src>(parser: &mut TextParser<'src>, context: &Context) -> ParseResult<()> {
    parser.skip_trivia();
    while parser.peek_char() == Some('#') {
        let mark = parser.pos();
        parser.parse_token("#");
        let Some(name) = parser.parse_ident().map(str::to_string) else {
            parser.set_pos(mark);
            break;
        };
        if !parser.parse_token("=") {
            parser.set_pos(mark);
            break;
        }
        let value = parser
            .parse_expr(context)?
            .ok_or_else(|| (parser.span(), Error::ExpectedToken("expression")))?;
        parser.define_alias(&name, value);
    }
    Ok(())
}

pub(crate) fn parse_single_op<'src>(
    parser: &mut TextParser<'src>,
    context: &Context,
) -> Result<Box<dyn Operation>, (Span, Error)> {
    parser.skip_trivia();
    let origin = context.builder().set_origin(Some(parser.span()));
    let op = parse_located_op(parser, context);
    context.builder().set_origin(origin);
    op
}

fn parse_located_op<'src>(
    parser: &mut TextParser<'src>,
    context: &Context,
) -> Result<Box<dyn Operation>, (Span, Error)> {
    let result_names = parse_result_prefix(parser)?;

    if let Some(first) = parser.parse_ident() {
        let (dialect, name) = if parser.parse_token(".") {
            if let Some(op_name) = parser.parse_dotted_name() {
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
        let results: Vec<ValueId> = context.get_op(op.id()).results().into_vec();
        if !result_names.is_empty() && result_names.len() != results.len() {
            return Err((
                parser.span(),
                Error::VerificationError(format!(
                    "{dialect}.{name} produces {} results but {} are named",
                    results.len(),
                    result_names.len()
                )),
            ));
        }
        for (result_name, result) in result_names.iter().zip(results) {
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
                let yield_exprs = results
                    .into_iter()
                    .map(|v| context.expr(ExprView::Val(v)))
                    .collect();
                context
                    .builder()
                    .set_region_nodes(region.id(), state.arguments, ops, yield_exprs);
            }
            None => {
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

            if current.is_none()
                && loose.is_empty()
                && self
                    .region_parse
                    .as_ref()
                    .is_some_and(|s| s.arguments.is_empty())
                && self.peek_char() == Some('(')
            {
                let mark = self.pos();
                if let Ok(Some(params)) = self.parse_delimited("(", ")", |parser| {
                    let name = parser
                        .parse_value_ref()
                        .ok_or_else(|| (parser.span(), Error::ExpectedValueRef))?
                        .to_string();
                    if !parser.parse_token(":") {
                        return Err((parser.span(), Error::ExpectedToken(":")));
                    }
                    let ty = parser
                        .parse_type(context)?
                        .ok_or_else(|| (parser.span(), Error::ExpectedType))?;
                    Ok((name, ty))
                }) && self.parse_token(":")
                {
                    let mut ports = Vec::with_capacity(params.len());
                    for (name, ty) in params {
                        let val = context.builder().create_value(ty, None);
                        self.define_value(&name, val.id());
                        ports.push(val);
                    }
                    self.region_parse
                        .as_mut()
                        .expect("region parse scope")
                        .arguments = ports;
                    continue;
                }
                self.set_pos(mark);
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

            if let Some((label, block_args, meta)) = self.try_parse_block_label(context)? {
                self.flush_loose(context, region, &mut current, &loose);
                loose.clear();
                let is_first_entry = {
                    let state = self
                        .region_parse
                        .as_ref()
                        .expect("block labels require an active region parse scope");
                    current.is_none()
                        && state.entry.is_none()
                        && state.arguments.is_empty()
                        && !state.labels.contains_key(&label)
                };
                if !is_first_entry {
                    let entry = self.entry_block(context, region);
                    let state = self
                        .region_parse
                        .as_mut()
                        .expect("block labels require an active region parse scope");
                    if current.is_none() && !state.labels.contains_key(&label) {
                        state.labels.insert(label.clone(), entry);
                        state.defined.insert(label.clone());
                    }
                }
                let block = self.block_at_label(context, region, &label, block_args)?;
                if is_first_entry {
                    let state = self
                        .region_parse
                        .as_mut()
                        .expect("block labels require an active region parse scope");
                    state.entry = Some(block.id());
                }
                for entry in meta {
                    let key = context.resolve(entry.name);
                    context
                        .builder()
                        .set_block_meta(block.id(), &key, entry.value);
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
        if name == "bb0"
            && let Some(region) = self.region_parse.as_ref().map(|state| state.region)
        {
            let region = context.get_region(region);
            self.entry_block(context, &region);
        }
        let Some(state) = &mut self.region_parse else {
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

        let meta = self.parse_meta_block(context)?;

        if !self.parse_token(":") {
            self.set_pos(mark);
            return Ok(None);
        }

        Ok(Some((label, block_args, meta)))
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

        if let Some(id) = state.labels.get(label).copied() {
            let already_defined = state.defined.contains(label);
            let block = context.get_block(id);
            let arguments = block.arguments();
            if !named_args.is_empty() && arguments.is_empty() && !already_defined {
                let builder = context.builder();
                for (name, ty) in &named_args {
                    let arg = builder.append_block_argument(id, *ty);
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

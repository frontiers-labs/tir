use std::collections::{HashMap, HashSet};
use tir_adt::IndexMap;

use crate::block::BlockId;
use crate::expr::{ExprId, ExprView, MetaEntry};
use crate::parse::common::{Cursor, Span};
use crate::value::ValueId;

pub(crate) struct RegionParseState {
    pub region: crate::RegionId,
    pub labels: IndexMap<String, BlockId>,
    pub defined: HashSet<String>,
    pub entry: Option<BlockId>,
    pub arguments: Vec<crate::Value>,
}

pub struct Parser<'src> {
    src: &'src str,
    position: u32,
    pub(crate) region_parse: Option<RegionParseState>,
    value_names: HashMap<String, ValueId>,
    forward: IndexMap<String, ValueId>,
    forward_references: bool,
    aliases: HashMap<String, ExprId>,
    pub(crate) type_params: Vec<String>,
    pub(crate) open_type_params: bool,
    pub(crate) type_defs: HashSet<String>,
    pub(crate) type_refs: IndexMap<String, Span>,
}

impl<'src> Parser<'src> {
    pub fn new(src: &'src str) -> Self {
        Self {
            src,
            position: 0,
            region_parse: None,
            value_names: HashMap::new(),
            forward: IndexMap::new(),
            forward_references: true,
            aliases: HashMap::new(),
            type_params: Vec::new(),
            open_type_params: false,
            type_defs: HashSet::new(),
            type_refs: IndexMap::new(),
        }
    }

    pub(crate) fn define_alias(&mut self, name: &str, value: ExprId) {
        self.aliases.insert(name.to_string(), value);
    }

    pub fn define_value(&mut self, name: &str, id: ValueId) {
        self.value_names.insert(name.to_string(), id);
    }

    pub fn resolve_value(&mut self, context: &crate::Context, name: &str) -> ValueId {
        if let Some(id) = self.value_names.get(name) {
            return *id;
        }
        if let Some(id) = self.forward.get(name) {
            return *id;
        }
        if !self.forward_references {
            return name
                .parse::<u32>()
                .map_or_else(|_| self.placeholder(context, name), ValueId::from_number);
        }
        self.placeholder(context, name)
    }

    pub(crate) fn forbid_forward_references(&mut self) {
        self.forward_references = false;
    }

    fn placeholder(&mut self, context: &crate::Context, name: &str) -> ValueId {
        let placeholder = context
            .builder()
            .create_value(crate::builtin::UnitType::new(context), None)
            .id();
        self.forward.insert(name.to_string(), placeholder);
        placeholder
    }

    pub(crate) fn forward_bindings(&mut self) -> Result<Vec<(ValueId, ValueId)>, crate::Error> {
        std::mem::take(&mut self.forward)
            .into_iter()
            .map(|(name, placeholder)| {
                let defined = self
                    .value_names
                    .get(&name)
                    .copied()
                    .or_else(|| name.parse::<u32>().ok().map(ValueId::from_number))
                    .ok_or_else(|| crate::Error::UnknownValueRef(name.clone()))?;
                Ok((placeholder, defined))
            })
            .collect()
    }

    pub fn peek_char(&self) -> Option<char> {
        self.src.get(self.position as usize..)?.chars().next()
    }

    pub fn parse_ident(&mut self) -> Option<&'src str> {
        let start = self.position as usize;
        let rest = self.src.get(start..)?;
        if !rest.chars().next()?.is_alphabetic() {
            return None;
        }
        let len = rest
            .find(|c: char| !c.is_alphanumeric() && c != '_')
            .unwrap_or(rest.len());
        self.position = (start + len) as u32;
        self.skip_trivia();
        Some(&self.src[start..start + len])
    }

    /// A dotted identifier such as `layout.spec` or `asm.phys_reg`.
    pub fn parse_dotted_name(&mut self) -> Option<String> {
        let mut name = self.parse_ident()?.to_string();
        while self
            .src
            .get(self.position as usize..)
            .and_then(|rest| rest.strip_prefix('.'))
            .is_some_and(|rest| rest.starts_with(char::is_alphabetic))
        {
            self.position += 1;
            name.push('.');
            name.push_str(self.parse_ident()?);
        }
        Some(name)
    }

    pub fn parse_token(&mut self, token: &str) -> bool {
        if self
            .src
            .get(self.position as usize..)
            .map(|s| s.starts_with(token))
            .unwrap_or(false)
        {
            self.position += token.len() as u32;
            self.skip_trivia();
            true
        } else {
            false
        }
    }

    pub fn expect_token(&mut self, token: &'static str) -> Result<(), (Span, crate::Error)> {
        if self.parse_token(token) {
            Ok(())
        } else {
            Err((self.span(), crate::Error::ExpectedToken(token)))
        }
    }

    pub fn parse_string(&mut self) -> Option<&'src str> {
        if !self.src.get(self.position as usize..)?.starts_with('"') {
            return None;
        }
        let start = self.position as usize + 1;
        let len = self.src[start..].find('"')?;
        self.position = (start + len + 1) as u32;
        self.skip_trivia();
        Some(&self.src[start..start + len])
    }

    pub fn parse_delimited<T>(
        &mut self,
        open: &str,
        close: &str,
        mut item: impl FnMut(&mut Self) -> Result<T, (Span, crate::Error)>,
    ) -> Result<Option<Vec<T>>, (Span, crate::Error)> {
        if !self.parse_token(open) {
            return Ok(None);
        }
        let mut items = Vec::new();
        if !self.parse_token(close) {
            loop {
                items.push(item(self)?);
                if self.parse_token(close) {
                    break;
                }
                if !self.parse_token(",") {
                    return Err((self.span(), crate::Error::ExpectedToken(",")));
                }
            }
        }
        Ok(Some(items))
    }

    /// Parse one typed expression (`DynExpr`) directly into `context`.
    pub fn parse_expr(
        &mut self,
        context: &crate::Context,
    ) -> Result<Option<ExprId>, (Span, crate::Error)> {
        if self.parse_token("#") {
            let name = self.parse_dotted_name().ok_or_else(|| {
                (
                    self.span(),
                    crate::Error::ExpectedToken("term or alias name"),
                )
            })?;
            if let Some(&aliased) = self.aliases.get(&name) {
                return Ok(Some(aliased));
            }
            if let Some(custom) = context.registry().expr_parser(&name) {
                return custom(&name, self, context).map(Some);
            }
            let args = self
                .parse_delimited("(", ")", |parser| {
                    parser
                        .parse_expr(context)?
                        .ok_or_else(|| (parser.span(), crate::Error::ExpectedToken("expression")))
                })?
                .unwrap_or_default();
            let sym = context.intern(&name);
            return Ok(Some(context.expr(ExprView::Term {
                name: sym,
                args: args.into_boxed_slice(),
            })));
        }
        if let Some(val_name) = self.parse_value_ref() {
            let val_name = val_name.to_string();
            let vid = self.resolve_value(context, &val_name);
            return Ok(Some(context.expr(ExprView::Val(vid))));
        }
        if let Some(value) = self.parse_string() {
            let sym = context.intern(value);
            return Ok(Some(context.expr(ExprView::String(sym))));
        }
        if let Some(items) = self.parse_delimited("[", "]", |parser| {
            parser
                .parse_expr(context)?
                .ok_or_else(|| (parser.span(), crate::Error::ExpectedToken("expression")))
        })? {
            return Ok(Some(context.expr(ExprView::List(items.into_boxed_slice()))));
        }
        if self.peek_char() == Some('{') {
            let region = self.parse_region(context)?;
            return Ok(Some(context.expr(ExprView::Region(region.id()))));
        }
        if let Some(label) = self.parse_block_label() {
            let label = label.to_string();
            let block = self.resolve_region_block_label(context, &label, &[])?;
            return Ok(Some(context.expr(ExprView::Block(block))));
        }
        if let Some(ty) = self.parse_type(context)? {
            return Ok(Some(context.expr(ExprView::Type(ty))));
        }
        let mark = self.position;
        if let Some(kw) = self.parse_ident() {
            match kw {
                "true" => return Ok(Some(context.expr(ExprView::Bool(true)))),
                "false" => return Ok(Some(context.expr(ExprView::Bool(false)))),
                "none" => return Ok(Some(context.expr(ExprView::Option(None)))),
                "some" => {
                    self.expect_token("(")?;
                    let inner = self
                        .parse_expr(context)?
                        .ok_or_else(|| (self.span(), crate::Error::ExpectedToken("expression")))?;
                    self.expect_token(")")?;
                    return Ok(Some(context.expr(ExprView::Option(Some(inner)))));
                }
                _ => {
                    self.position = mark;
                }
            }
        }
        if let Some(n) = self.parse_number() {
            return Ok(Some(context.expr(ExprView::Int(n))));
        }
        if let Some(bits) = self.parse_wide_bits() {
            return Ok(Some(context.expr(ExprView::Bits(bits))));
        }
        Ok(None)
    }

    /// Parse an optional trailing `@{key = expr, ...}` metadata block.
    pub fn parse_meta_block(
        &mut self,
        context: &crate::Context,
    ) -> Result<Vec<MetaEntry>, (Span, crate::Error)> {
        if !self.parse_token("@{") {
            return Ok(Vec::new());
        }
        let mut entries = Vec::new();
        if !self.parse_token("}") {
            loop {
                let key = self
                    .parse_dotted_name()
                    .ok_or_else(|| (self.span(), crate::Error::ExpectedToken("metadata key")))?;
                self.expect_token("=")?;
                let value = self
                    .parse_expr(context)?
                    .ok_or_else(|| (self.span(), crate::Error::ExpectedToken("expression")))?;
                entries.push(context.meta(&key, value));
                if self.parse_token("}") {
                    break;
                }
                self.expect_token(",")?;
            }
        }
        Ok(entries)
    }

    fn parse_wide_bits(&mut self) -> Option<tir_adt::APInt> {
        let start = self.position as usize;
        let digits = self.src[start..]
            .bytes()
            .take_while(u8::is_ascii_digit)
            .count();
        if digits == 0 {
            return None;
        }
        let value: tir_adt::APInt = self.src[start..start + digits].parse().ok()?;
        self.position = (start + digits) as u32;
        self.skip_trivia();
        Some(value)
    }

    pub fn parse_number(&mut self) -> Option<i64> {
        let mut i = self.position as usize;
        let bytes = self.src.as_bytes();
        if i >= bytes.len() {
            return None;
        }
        let mut neg = false;
        if bytes[i] == b'-' {
            neg = true;
            i += 1;
        }
        let start = i;
        while i < bytes.len() && bytes[i].is_ascii_digit() {
            i += 1;
        }
        if i == start {
            return None;
        }
        let s = &self.src[(if neg { start - 1 } else { start })..i];
        let val: i64 = s.parse().ok()?;
        self.position = i as u32;
        self.skip_trivia();
        Some(val)
    }

    pub fn parse_float(&mut self) -> Option<f64> {
        for (text, value) in [
            ("-inf", f64::NEG_INFINITY),
            ("inf", f64::INFINITY),
            ("NaN", f64::NAN),
        ] {
            if self.parse_token(text) {
                return Some(value);
            }
        }

        let start = self.position as usize;
        let bytes = self.src.as_bytes();
        let mut i = start;
        if i < bytes.len() && bytes[i] == b'-' {
            i += 1;
        }
        let int_start = i;
        while i < bytes.len() && bytes[i].is_ascii_digit() {
            i += 1;
        }
        if i == int_start || i >= bytes.len() || bytes[i] != b'.' {
            return None;
        }
        i += 1;
        while i < bytes.len() && bytes[i].is_ascii_digit() {
            i += 1;
        }
        if i < bytes.len() && (bytes[i] == b'e' || bytes[i] == b'E') {
            let mut j = i + 1;
            if j < bytes.len() && (bytes[j] == b'+' || bytes[j] == b'-') {
                j += 1;
            }
            let exp_start = j;
            while j < bytes.len() && bytes[j].is_ascii_digit() {
                j += 1;
            }
            if j > exp_start {
                i = j;
            }
        }
        let val: f64 = self.src[start..i].parse().ok()?;
        self.position = i as u32;
        self.skip_trivia();
        Some(val)
    }

    pub fn parse_value_ref(&mut self) -> Option<&'src str> {
        if !self.src.get(self.position as usize..)?.starts_with('%') {
            return None;
        }
        let start = self.position as usize + 1;
        let rest = &self.src[start..];
        let len = rest
            .find(|c: char| !c.is_alphanumeric() && c != '_')
            .unwrap_or(rest.len());
        if len == 0 {
            return None;
        }
        self.position = (start + len) as u32;
        let result = &self.src[start..start + len];
        self.skip_trivia();
        Some(result)
    }

    pub fn parse_type(
        &mut self,
        context: &crate::Context,
    ) -> Result<Option<crate::TypeId>, (Span, crate::Error)> {
        let mark = self.position;
        if !self.parse_token("!") {
            return Ok(None);
        }

        let dialect_or_name = self
            .parse_ident()
            .ok_or_else(|| (self.span(), crate::Error::ExpectedType))?;

        if let Some(renamed) = self.parse_renamed(dialect_or_name) {
            return self.parse_named_type(&renamed, mark, context).map(Some);
        }
        let (dialect, name) = if self.parse_token(".") {
            let Some(name) = self.parse_ident() else {
                return Err((self.span(), crate::Error::ExpectedType));
            };
            (dialect_or_name, name)
        } else {
            ("builtin", dialect_or_name)
        };

        let type_parser = context.registry().type_parser(dialect, name);
        let parsed = match type_parser {
            Some(type_parser) => {
                let after_name = self.position;
                let parsed = type_parser(name, self, context);
                let generic = context.terms().ctor_named(dialect, name);
                match generic {
                    Some(ctor)
                        if parsed.is_err() && self.src[after_name as usize..].starts_with('<') =>
                    {
                        self.position = after_name;
                        crate::ty::parse_generic(ctor, self, context)
                    }
                    _ => parsed,
                }
            }
            None => match context.terms().ctor_named(dialect, name) {
                Some(ctor) => crate::ty::parse_generic(ctor, self, context),
                None if dialect == "builtin" => self.parse_named_type(name, mark, context),
                None => {
                    return Err((
                        self.span(),
                        crate::Error::UnknownType(dialect.to_string(), name.to_string()),
                    ));
                }
            },
        };
        match parsed {
            Ok(ty) => Ok(Some(ty)),
            Err(err) => {
                self.position = mark;
                Err(err)
            }
        }
    }

    pub(crate) fn parse_renamed(&mut self, name: &str) -> Option<String> {
        let rest = self.src.get(self.position as usize..)?.strip_prefix('.')?;
        let digits = rest
            .find(|c: char| !c.is_ascii_digit())
            .unwrap_or(rest.len());
        if digits == 0 {
            return None;
        }
        let renamed = format!("{name}.{}", &rest[..digits]);
        self.position += 1 + digits as u32;
        self.skip_trivia();
        Some(renamed)
    }

    fn parse_named_type(
        &mut self,
        name: &str,
        mark: u32,
        context: &crate::Context,
    ) -> Result<crate::TypeId, (Span, crate::Error)> {
        let args = self
            .parse_delimited("<", ">", |parser| {
                parser
                    .parse_type_arg(context)?
                    .ok_or_else(|| (parser.span(), crate::Error::ExpectedType))
            })?
            .unwrap_or_default();
        if !self.type_refs.contains_key(name) {
            self.type_refs.insert(name.to_string(), Span(mark));
        }
        crate::builtin::NamedType::get(context, name, args)
            .map_err(|message| (Span(mark), crate::Error::VerificationError(message)))
    }

    pub fn parse_type_arg(
        &mut self,
        context: &crate::Context,
    ) -> Result<Option<crate::TypeArg>, (Span, crate::Error)> {
        if let Some(ty) = self.parse_type(context)? {
            return Ok(Some(crate::TypeArg::Type(ty)));
        }
        if let Some(n) = self.parse_number() {
            return u64::try_from(n)
                .map(|n| Some(crate::TypeArg::Nat(n)))
                .map_err(|_| (self.span(), crate::Error::ExpectedType));
        }
        let mark = self.position;
        let Some(name) = self.parse_ident() else {
            return Ok(None);
        };
        match self.type_params.iter().position(|param| param == name) {
            Some(index) => Ok(Some(crate::TypeArg::Var(index as u32))),
            None if self.open_type_params => {
                self.type_params.push(name.to_string());
                Ok(Some(crate::TypeArg::Var(self.type_params.len() as u32 - 1)))
            }
            None => {
                self.position = mark;
                Ok(None)
            }
        }
    }

    pub(crate) fn undeclared_type(&self) -> Option<(Span, String)> {
        self.type_refs
            .iter()
            .find(|(name, _)| !self.type_defs.contains(*name))
            .map(|(name, span)| (*span, name.clone()))
    }

    pub fn parse_block_label(&mut self) -> Option<&'src str> {
        let mark = self.position;
        if !self.parse_token("^") {
            return None;
        }
        match self.parse_ident() {
            Some(name) => Some(name),
            None => {
                self.position = mark;
                None
            }
        }
    }

    pub fn parse_symbol_name(&mut self) -> Option<&'src str> {
        let start = self.position as usize;
        let rest = self.src.get(start..)?.strip_prefix('@')?;
        let len = rest
            .find(|c: char| !c.is_alphanumeric() && c != '_' && c != '.' && c != '$')
            .unwrap_or(rest.len());
        if len == 0 {
            return None;
        }
        self.position = (start + 1 + len) as u32;
        self.skip_trivia();
        Some(&self.src[start + 1..start + 1 + len])
    }

    pub fn on_same_line(&self) -> bool {
        !self.src[..self.position as usize]
            .chars()
            .rev()
            .take_while(|c| c.is_whitespace())
            .any(|c| c == '\n')
    }

    pub fn pos(&self) -> u32 {
        self.position
    }

    pub fn set_pos(&mut self, pos: u32) {
        self.position = pos;
        self.skip_trivia();
    }
}

impl Cursor for Parser<'_> {
    fn span(&self) -> Span {
        Span(self.position)
    }

    fn skip_trivia(&mut self) {
        let mut last = self.position as usize;
        loop {
            last += self.src[last..]
                .char_indices()
                .find(|(_, c)| !c.is_whitespace())
                .map_or(self.src.len() - last, |(i, _)| i);
            if self.src[last..].starts_with("//") {
                match self.src[last..].find('\n') {
                    Some(i) => last += i + 1,
                    None => last = self.src.len(),
                }
                continue;
            }
            break;
        }

        self.position = last as u32;
    }
}

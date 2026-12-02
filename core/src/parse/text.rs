use std::collections::{HashMap, HashSet};
use tir_adt::IndexMap;

use crate::attributes::{AttributeValue, RegisterAttr};
use crate::block::BlockId;
use crate::parse::common::{Cursor, Span};
use crate::value::ValueId;

pub(crate) struct RegionParseState {
    /// The region being parsed, so a block the text names can join it.
    pub region: crate::RegionId,
    /// Every label seen so far, whether defined by `^name:` or only referenced
    /// as a successor. A referenced-only label owns a block that joins the
    /// region once its definition appears.
    pub labels: IndexMap<String, BlockId>,
    /// The labels whose defining `^name:` has been parsed. The entry block is
    /// defined under the name `bb0` as soon as it exists.
    pub defined: HashSet<String>,
    /// The region's entry block, created the first time the text needs one. An
    /// unordered body never does: it holds operations, not blocks.
    pub entry: Option<BlockId>,
    /// The arguments the region was opened with, until they become the entry
    /// block's arguments or the region's own ports.
    pub arguments: Vec<crate::Value>,
}

pub struct Parser<'src> {
    src: &'src str,
    position: u32,
    pub(crate) region_parse: Option<RegionParseState>,
    /// Maps textual SSA names (the text after `%`) to the value ids actually
    /// allocated for them, so names need not match internal ids and need not be
    /// contiguous. Stays flat across nested regions: the printer emits globally
    /// unique value numbers, so a single namespace is enough.
    value_names: HashMap<String, ValueId>,
    /// Placeholder values standing in for names not yet defined when they were
    /// first used. Module-level λ and δ values are usable before their
    /// definition appears, so a reference creates a placeholder and the parse
    /// rewrites it once the whole operation is in. Keep first-reference order
    /// so unresolved-name diagnostics are stable.
    forward: IndexMap<String, ValueId>,
    /// Whether a name this parse has not bound yet may still be defined later.
    /// A detached single-op parse says no: there, an unbound numeric name is a
    /// value the caller already owns.
    forward_references: bool,
    /// Attribute values bound to `#name` in the file preamble, so a long spec
    /// (a data layout, say) is written once and referenced where it applies.
    aliases: HashMap<String, AttributeValue>,
    // The parameters of the generic `type.def` whose body is being parsed: a
    // bare name among them is a bound variable.
    pub(crate) type_params: Vec<String>,
    // Set while a layout spec key is read: a bare name not yet among
    // `type_params` joins them, so `!i<W>` is a pattern over `W`.
    pub(crate) open_type_params: bool,
    pub(crate) type_defs: HashSet<String>,
    // Each `!Name` this parse read, at its first use, so a name no
    // `type.def` declares is reported once the module is in.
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

    pub(crate) fn define_alias(&mut self, name: &str, value: AttributeValue) {
        self.aliases.insert(name.to_string(), value);
    }

    /// Bind a textual SSA name to the value id allocated for it.
    pub fn define_value(&mut self, name: &str, id: ValueId) {
        self.value_names.insert(name.to_string(), id);
    }

    /// Remap `%N` value references embedded inside an attribute (such as
    /// `assignment` or `spill_slots`) to the concrete `ValueId`s bound while
    /// parsing the enclosing operation's region.
    pub fn resolve_attribute_values(&self, value: AttributeValue) -> AttributeValue {
        match value {
            AttributeValue::Value(v) => AttributeValue::Value(
                self.value_names
                    .get(&v.number().to_string())
                    .copied()
                    .unwrap_or(v),
            ),
            AttributeValue::Register(RegisterAttr::Assigned {
                value: v,
                class,
                index,
            }) => AttributeValue::Register(RegisterAttr::Assigned {
                value: self
                    .value_names
                    .get(&v.number().to_string())
                    .copied()
                    .unwrap_or(v),
                class,
                index,
            }),
            AttributeValue::Array(items) => AttributeValue::Array(
                items
                    .iter()
                    .cloned()
                    .map(|item| self.resolve_attribute_values(item))
                    .collect::<Vec<_>>()
                    .into(),
            ),
            AttributeValue::Dict(entries) => AttributeValue::Dict(Box::new(
                entries
                    .into_iter()
                    .map(|(k, v)| (k, self.resolve_attribute_values(v)))
                    .collect(),
            )),
            other => other,
        }
    }

    /// Resolve a textual SSA name to its value id, creating a placeholder for a
    /// name this parse has not bound yet. `Parser::forward_bindings` pairs
    /// each placeholder with the value its name ends up naming.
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

    // `position` is a byte offset; every scan below works on the byte-indexed
    // remainder of the source (`&src[position..]`), never on `chars().nth`,
    // which counts characters and drifts after any multi-byte character.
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

    /// An attribute name: identifiers joined by `.`, as in `layout.spec`.
    pub fn parse_attribute_name(&mut self) -> Option<String> {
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

    /// Consume `token` and trailing trivia, or report the expected token.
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

    /// The comma-separated list `open item, item, ... close`, each item parsed
    /// by `item`. `None` when the text does not open one, so a caller that
    /// requires the list says which token it missed.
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

    pub fn parse_attribute_value(
        &mut self,
        context: &crate::Context,
    ) -> Result<Option<AttributeValue>, (Span, crate::Error)> {
        if self.parse_token("#") {
            let name = self
                .parse_ident()
                .ok_or_else(|| (self.span(), crate::Error::ExpectedToken("alias name")))?;
            if name == "layout" && self.parse_token(".spec") {
                let spec = crate::layout::LayoutSpec::parse(self, context)?;
                return Ok(Some(spec.into()));
            }
            return self.aliases.get(name).cloned().map(Some).ok_or_else(|| {
                (
                    self.span(),
                    crate::Error::UnknownAttributeAlias(name.to_string()),
                )
            });
        }
        if let Some(value) = self.parse_string() {
            return Ok(Some(AttributeValue::Str(value.to_string().into())));
        }
        if let Some(values) = self.parse_delimited("[", "]", |parser| {
            parser
                .parse_attribute_value(context)?
                .ok_or_else(|| (parser.span(), crate::Error::ExpectedToken("attribute")))
        })? {
            return Ok(Some(AttributeValue::Array(values.into())));
        }
        if let Some(entries) = self.parse_delimited("{", "}", |parser| {
            let name = parser
                .parse_ident()
                .ok_or_else(|| (parser.span(), crate::Error::ExpectedToken("attribute name")))?
                .to_string();
            if !parser.parse_token("=") {
                return Err((parser.span(), crate::Error::ExpectedToken("=")));
            }
            let value = parser
                .parse_attribute_value(context)?
                .ok_or_else(|| (parser.span(), crate::Error::ExpectedToken("attribute")))?;
            Ok((name, value))
        })? {
            return Ok(Some(AttributeValue::Dict(Box::new(
                entries.into_iter().collect(),
            ))));
        }
        if let Some(label) = self.parse_block_label() {
            let label = label.to_string();
            let block = self.resolve_region_block_label(context, &label, &[])?;
            return Ok(Some(AttributeValue::Block(block)));
        }
        if let Some(value) = self.parse_register_attribute(context)? {
            return Ok(Some(value));
        }
        if let Some(ty) = self.parse_type(context)? {
            return Ok(Some(AttributeValue::Type(ty)));
        }
        if self.parse_token("true") {
            return Ok(Some(AttributeValue::Bool(true)));
        }
        if self.parse_token("false") {
            return Ok(Some(AttributeValue::Bool(false)));
        }
        if let Some(value) = self.parse_float() {
            return Ok(Some(AttributeValue::F64(value)));
        }
        if let Some(value) = self.parse_number() {
            return Ok(Some(AttributeValue::Int(value)));
        }
        Ok(self.parse_wide_number())
    }

    // A decimal too large for an `i64`: the limbs of a constant wider than 64
    // bits, which print as their unsigned value.
    fn parse_wide_number(&mut self) -> Option<AttributeValue> {
        let start = self.position as usize;
        let digits = self.src[start..]
            .bytes()
            .take_while(u8::is_ascii_digit)
            .count();
        let value: tir_adt::APInt = self.src[start..start + digits].parse().ok()?;
        self.position = (start + digits) as u32;
        self.skip_trivia();
        Some(AttributeValue::Wide(value.limbs().into()))
    }

    fn parse_register_attribute(
        &mut self,
        context: &crate::Context,
    ) -> Result<Option<AttributeValue>, (Span, crate::Error)> {
        let mark = self.position;
        if self.parse_token("%") {
            let Some(number) = self.parse_number() else {
                self.position = mark;
                return Ok(None);
            };
            let value = crate::ValueId::from_number(number as u32);
            if !self.parse_token(":") {
                return Ok(Some(AttributeValue::Value(value)));
            }
            // `%3:GPR` is the value with its class printed for readability — the
            // class is its type; `%3:GPR[5]` additionally names the register it
            // was allocated.
            match self.parse_physical_register(context) {
                Some((class, index)) => {
                    return Ok(Some(AttributeValue::Register(RegisterAttr::Assigned {
                        value,
                        class,
                        index,
                    })));
                }
                None if self.parse_ident().is_some() => {
                    return Ok(Some(AttributeValue::Value(value)));
                }
                None => return Err((self.span(), crate::Error::ExpectedToken("register class"))),
            }
        }
        match self.parse_physical_register(context) {
            Some((class, index)) => Ok(Some(AttributeValue::Register(RegisterAttr::Physical {
                class,
                index,
            }))),
            None => Ok(None),
        }
    }

    fn parse_physical_register(
        &mut self,
        context: &crate::Context,
    ) -> Option<(crate::backend::regalloc::RegClassId, u16)> {
        let mark = self.position;
        let class = self
            .parse_ident()
            .and_then(|name| context.registry().resolve_reg_class(name));
        let Some(class) = class else {
            self.position = mark;
            return None;
        };
        if !self.parse_token("[") {
            self.position = mark;
            return None;
        }
        let Some(index) = self.parse_number() else {
            self.position = mark;
            return None;
        };
        if !self.parse_token("]") {
            self.position = mark;
            return None;
        }
        Some((class, index as u16))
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

    /// Parse a float literal in Rust `{:?}` notation: a decimal point is
    /// required (`3.0`, `-2.5e-3`), so plain integers are left for
    /// [`Self::parse_number`]; `inf`/`-inf`/`NaN` cover the specials.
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

    /// Parse an optional `state(%c, %d)` group, answering the names. A group
    /// with no name is an error: an empty group is spelled by leaving it out.
    pub fn parse_state_names(&mut self) -> Result<Vec<String>, (Span, crate::Error)> {
        let mark = self.pos();
        if !self.parse_token("state") || !self.parse_token("(") {
            self.set_pos(mark);
            return Ok(Vec::new());
        }
        let mut names = vec![];
        loop {
            let name = self
                .parse_value_ref()
                .ok_or_else(|| (self.span(), crate::Error::ExpectedValueRef))?;
            names.push(name.to_string());
            if !self.parse_token(",") {
                break;
            }
        }
        if !self.parse_token(")") {
            return Err((self.span(), crate::Error::ExpectedToken(")")));
        }
        Ok(names)
    }

    /// Parse an optional `state(%c, %d)` group of state operands, which an op
    /// spells on its own line: a group opening the next line binds that
    /// line's results, and an op observing nothing must not swallow it.
    pub fn parse_state_operands(
        &mut self,
        context: &crate::Context,
    ) -> Result<Vec<ValueId>, (Span, crate::Error)> {
        if !self.on_same_line() {
            return Ok(Vec::new());
        }
        Ok(self
            .parse_state_names()?
            .iter()
            .map(|name| self.resolve_value(context, name))
            .collect())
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

        let type_parser = context.registry().get_type_parser(dialect, name);
        let parsed = match type_parser {
            // A spelling's own form failing on `<`, as `!i<W>`, is the
            // constructor's generic form.
            Ok(type_parser) => {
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
            Err(err) => match context.terms().ctor_named(dialect, name) {
                Some(ctor) => crate::ty::parse_generic(ctor, self, context),
                None if dialect == "builtin" => self.parse_named_type(name, mark, context),
                None => return Err((self.span(), err)),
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

    // `name.N`, the name a module merge gives a second definition of `name`,
    // when the text continues `name` with `.` and digits.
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

    /// A type, a bound parameter of the enclosing generic `type.def`, or a
    /// number: what a type argument can be.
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

    /// Parse the label name in a `^name` block reference.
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

    /// Parse `@name`. A symbol name is an identifier widened by the `.` and `$`
    /// object formats allow, so compiler-generated names like `.L.str0` are
    /// spelled the same in the IR as in the object.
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

    /// Whether the cursor still sits on the line the last token ended on.
    /// Trivia is already behind it, so a construct that belongs to an op's own
    /// line asks this before reading on.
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
        // `position` is a byte offset (see `parse_token`/`peek_char`), so work in
        // byte offsets throughout to stay correct on non-ASCII input.
        let mut last = self.position as usize;
        loop {
            // Whitespace (including newlines).
            last += self.src[last..]
                .char_indices()
                .find(|(_, c)| !c.is_whitespace())
                .map_or(self.src.len() - last, |(i, _)| i);
            // `//` line comments, so a `.tir` test file can carry lit
            // `RUN:`/`CHECK:` directives without breaking the parser.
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

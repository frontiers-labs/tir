//! Zero-copy Logos lexer for Graphlog with significant and lossless modes.
//!
//! Follows Rust edition 2024 lexical rules (`docs/graphlog/language.md`) and mirrors
//! CDSL's dual-mode scanner shape (`TokenStream` for the compiler hot path and
//! `lex_source` for the lossless CST layer).

use std::borrow::Cow;
use std::ops::Range;

use logos::Logos;

/// Byte range in source text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Span {
    /// UTF-8 byte offset range in a source buffer.
    Source(Range<usize>),
}

/// Lexical error produced during scanning.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LexError {
    /// Source span of the invalid token or unterminated comment.
    pub span: Span,
    /// Human-readable error description.
    pub message: String,
}

/// Controls whether the shared scanner returns trivia to its caller.
#[derive(Clone, Copy, Debug, Default)]
pub enum LexMode {
    /// Compiler input skips whitespace and comments inside the scanner.
    #[default]
    Significant,
    /// Lossless CST/formatter input retains every source token.
    Lossless,
}

/// Zero-copy token borrowing slices directly from the Graphlog input source.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Logos)]
#[logos(extras = LexMode)]
pub enum Token<'src> {
    /// Whitespace trivia (emitted in [`LexMode::Lossless`]).
    #[regex(r"[\x09-\x0D\x20\x85\u200E\u200F\u2028\u2029]+", trivia)]
    Whitespace,
    /// `// ...` line comment trivia.
    #[token("//", line_comment)]
    LineComment,
    /// Nested `/* ... */` block comment trivia.
    #[token("/*", block_comment)]
    BlockComment,
    /// Standard identifier.
    #[regex(r"(\p{XID_Start}|_)(\p{XID_Continue})*", |lex| identifier(lex.slice()))]
    Ident(&'src str),
    /// Raw identifier (`r#loop`, etc.).
    #[regex(r"r#(\p{XID_Start}|_)(\p{XID_Continue})*", |lex| raw_identifier(lex.slice()))]
    RawIdent(&'src str),
    /// Hexadecimal integer literal (`0x...`).
    #[regex(r"0x[0-9a-fA-F][0-9a-fA-F_]*", |lex| lex.slice())]
    HexInt(&'src str),
    /// Binary integer literal (`0b...`).
    #[regex(r"0b[01][01_]*", |lex| lex.slice())]
    BinInt(&'src str),
    /// Decimal integer literal (`0..9` with optional `_`).
    #[regex(r"[0-9][0-9_]*", |lex| lex.slice())]
    Int(&'src str),
    /// Double-quoted Rust string literal (slice excludes surrounding quotes).
    #[regex(r#""([^"\\]|\\(?s:.))*""#, |lex| validate_string(lex.slice()))]
    Str(&'src str),
    /// Wildcard `_`.
    #[token("_", priority = 3)]
    Wildcard,
    /// `use`
    #[token("use")]
    Use,
    /// `pub`
    #[token("pub")]
    Pub,
    /// `mod`
    #[token("mod")]
    Mod,
    /// `as`
    #[token("as")]
    As,
    /// `type`
    #[token("type")]
    Type,
    /// `enum`
    #[token("enum")]
    Enum,
    /// `trait`
    #[token("trait")]
    Trait,
    /// `impl`
    #[token("impl")]
    Impl,
    /// `for`
    #[token("for")]
    For,
    /// `let`
    #[token("let")]
    Let,
    /// `fn`
    #[token("fn")]
    Fn,
    /// `match`
    #[token("match")]
    Match,
    /// `self`
    #[token("self")]
    SelfLower,
    /// `Self`
    #[token("Self")]
    SelfUpper,
    /// `true`
    #[token("true")]
    True,
    /// `false`
    #[token("false")]
    False,
    /// `::`
    #[token("::")]
    PathSep,
    /// `->`
    #[token("->")]
    Arrow,
    /// `=>`
    #[token("=>")]
    FatArrow,
    /// `..`
    #[token("..")]
    DotDot,
    /// `==`
    #[token("==")]
    EqEq,
    /// `!=`
    #[token("!=")]
    NotEq,
    /// `<=`
    #[token("<=")]
    LessEq,
    /// `>=`
    #[token(">=")]
    GreaterEq,
    /// `&&`
    #[token("&&")]
    AndAnd,
    /// `||`
    #[token("||")]
    OrOr,
    /// `|`
    #[token("|")]
    Pipe,
    /// `&`
    #[token("&")]
    Amp,
    /// `^`
    #[token("^")]
    Caret,
    /// `+`
    #[token("+")]
    Plus,
    /// `-`
    #[token("-")]
    Minus,
    /// `*`
    #[token("*")]
    Star,
    /// `/`
    #[token("/")]
    Slash,
    /// `%`
    #[token("%")]
    Percent,
    /// `!`
    #[token("!")]
    Bang,
    /// `=`
    #[token("=")]
    Assign,
    /// `:`
    #[token(":")]
    Colon,
    /// `;`
    #[token(";")]
    Semi,
    /// `,`
    #[token(",")]
    Comma,
    /// `.`
    #[token(".")]
    Dot,
    /// `<`
    #[token("<")]
    Less,
    /// `>`
    #[token(">")]
    Greater,
    /// `(`
    #[token("(")]
    LParen,
    /// `)`
    #[token(")")]
    RParen,
    /// `[`
    #[token("[")]
    LBracket,
    /// `]`
    #[token("]")]
    RBracket,
    /// `{`
    #[token("{")]
    LBrace,
    /// `}`
    #[token("}")]
    RBrace,
}

#[inline]
fn trivia<'src>(lex: &mut logos::Lexer<'src, Token<'src>>) -> logos::Filter<()> {
    match lex.extras {
        LexMode::Significant => logos::Filter::Skip,
        LexMode::Lossless => logos::Filter::Emit(()),
    }
}

#[inline]
fn line_comment<'src>(lex: &mut logos::Lexer<'src, Token<'src>>) -> logos::Filter<()> {
    let bytes = lex.remainder().as_bytes();
    let mut i = 0;
    while i < bytes.len() && bytes[i] != b'\n' && bytes[i] != b'\r' {
        i += 1;
    }
    lex.bump(i);
    trivia(lex)
}

fn block_comment<'src>(lex: &mut logos::Lexer<'src, Token<'src>>) -> logos::FilterResult<(), ()> {
    let bytes = lex.remainder().as_bytes();
    let mut depth = 1usize;
    let mut index = 0;
    while index + 1 < bytes.len() {
        match &bytes[index..index + 2] {
            b"/*" => {
                depth += 1;
                index += 2;
            }
            b"*/" => {
                depth -= 1;
                index += 2;
                if depth == 0 {
                    lex.bump(index);
                    return match lex.extras {
                        LexMode::Significant => logos::FilterResult::Skip,
                        LexMode::Lossless => logos::FilterResult::Emit(()),
                    };
                }
            }
            _ => index += 1,
        }
    }
    lex.bump(bytes.len());
    logos::FilterResult::Error(())
}

#[inline]
fn identifier(text: &str) -> Option<&str> {
    if text.is_ascii() || !text.contains(['\u{200c}', '\u{200d}']) {
        Some(text)
    } else {
        None
    }
}

#[inline]
fn raw_identifier(text: &str) -> Option<&str> {
    let name = &text[2..];
    if matches!(name, "_" | "crate" | "self" | "super" | "Self") {
        None
    } else {
        identifier(name)
    }
}

#[inline]
fn validate_string(text: &str) -> Option<&str> {
    let inner = text.strip_prefix('"')?.strip_suffix('"')?;
    let bytes = inner.as_bytes();
    if !bytes.contains(&b'\\') && !bytes.contains(&b'\r') {
        return Some(inner);
    }
    validate_string_slow(inner).then_some(inner)
}

fn validate_string_slow(inner: &str) -> bool {
    let mut chars = inner.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch != '\\' {
            if ch == '\r' && chars.next() != Some('\n') {
                return false;
            }
            continue;
        }
        let Some(esc) = chars.next() else {
            return false;
        };
        match esc {
            'n' | 'r' | 't' | '0' | '\\' | '\'' | '"' => {}
            'x' => {
                let (Some(hi), Some(lo)) = (chars.next(), chars.next()) else {
                    return false;
                };
                let (Some(h), Some(l)) = (hi.to_digit(16), lo.to_digit(16)) else {
                    return false;
                };
                if h * 16 + l > 0x7f {
                    return false;
                }
            }
            'u' => {
                if chars.next() != Some('{') {
                    return false;
                }
                let mut digits = 0;
                let mut value = 0u32;
                loop {
                    let Some(c) = chars.next() else {
                        return false;
                    };
                    match c {
                        '}' if digits > 0 => break,
                        '_' if digits > 0 => {}
                        digit if digits < 6 => {
                            let Some(d) = digit.to_digit(16) else {
                                return false;
                            };
                            value = value * 16 + d;
                            digits += 1;
                        }
                        _ => return false,
                    }
                }
                if char::from_u32(value).is_none() {
                    return false;
                }
            }
            '\r' => {
                if chars.next() != Some('\n') {
                    return false;
                }
                while chars
                    .peek()
                    .is_some_and(|ch| matches!(ch, ' ' | '\t' | '\n' | '\r'))
                {
                    chars.next();
                }
            }
            '\n' => {
                while chars
                    .peek()
                    .is_some_and(|ch| matches!(ch, ' ' | '\t' | '\n' | '\r'))
                {
                    chars.next();
                }
            }
            _ => return false,
        }
    }
    true
}

/// Decodes a validated string literal's inner slice (without surrounding quotes).
pub fn decode_string_inner(inner: &str) -> Cow<'_, str> {
    if !inner.as_bytes().contains(&b'\\') && !inner.as_bytes().contains(&b'\r') {
        return Cow::Borrowed(inner);
    }
    let mut chars = inner.chars().peekable();
    let mut result = String::with_capacity(inner.len());
    while let Some(ch) = chars.next() {
        if ch != '\\' {
            if ch == '\r' {
                let _ = chars.next();
                result.push('\n');
            } else {
                result.push(ch);
            }
            continue;
        }
        match chars.next().unwrap_or('\\') {
            'n' => result.push('\n'),
            'r' => result.push('\r'),
            't' => result.push('\t'),
            '0' => result.push('\0'),
            '\\' => result.push('\\'),
            '\'' => result.push('\''),
            '"' => result.push('"'),
            'x' => {
                let h = chars.next().and_then(|c| c.to_digit(16)).unwrap_or(0);
                let l = chars.next().and_then(|c| c.to_digit(16)).unwrap_or(0);
                if let Some(c) = char::from_u32(h * 16 + l) {
                    result.push(c);
                }
            }
            'u' => {
                let _ = chars.next();
                let mut value = 0u32;
                for c in chars.by_ref() {
                    if c == '}' {
                        break;
                    }
                    if c != '_'
                        && let Some(d) = c.to_digit(16)
                    {
                        value = value * 16 + d;
                    }
                }
                if let Some(c) = char::from_u32(value) {
                    result.push(c);
                }
            }
            '\r' => {
                let _ = chars.next();
                while chars
                    .peek()
                    .is_some_and(|ch| matches!(ch, ' ' | '\t' | '\n' | '\r'))
                {
                    chars.next();
                }
            }
            '\n' => {
                while chars
                    .peek()
                    .is_some_and(|ch| matches!(ch, ' ' | '\t' | '\n' | '\r'))
                {
                    chars.next();
                }
            }
            other => result.push(other),
        }
    }
    Cow::Owned(result)
}

/// Decodes a decimal, `0x` hex, or `0b` binary integer literal slice into `i64`.
pub fn parse_int_literal(raw: &str) -> Result<i64, String> {
    let (radix, digits) = if let Some(rest) = raw.strip_prefix("0x") {
        (16u32, rest)
    } else if let Some(rest) = raw.strip_prefix("0b") {
        (2u32, rest)
    } else {
        (10u32, raw)
    };
    let mut acc: i64 = 0;
    for ch in digits.chars() {
        if ch == '_' {
            continue;
        }
        let d = ch
            .to_digit(radix)
            .ok_or_else(|| format!("invalid integer literal: {raw}"))?;
        acc = acc
            .checked_mul(i64::from(radix))
            .and_then(|v| v.checked_add(i64::from(d)))
            .ok_or_else(|| format!("integer literal out of range: {raw}"))?;
    }
    Ok(acc)
}

impl Token<'_> {
    /// Returns `true` when this token carries whitespace or comment trivia.
    #[inline]
    pub fn is_trivia(&self) -> bool {
        matches!(
            self,
            Self::Whitespace | Self::LineComment | Self::BlockComment
        )
    }
}

/// One lossless source token with exact UTF-8 byte coordinates.
#[derive(Clone, Copy, Debug)]
pub struct SourceToken<'src> {
    /// Token classification.
    pub token: Token<'src>,
    /// Start byte offset.
    pub start: usize,
    /// End byte offset.
    pub end: usize,
}

impl SourceToken<'_> {
    /// Byte offset range of this token.
    #[inline]
    pub fn range(&self) -> Range<usize> {
        self.start..self.end
    }
}

/// Lexes all source tokens, retaining trivia for lossless CST construction.
pub fn lex_source(source: &str) -> Result<Vec<SourceToken<'_>>, Vec<LexError>> {
    let mut tokens = Vec::with_capacity(source.len() / 4 + 8);
    let mut errors = Vec::new();
    let mut lexer = Token::lexer_with_extras(source, LexMode::Lossless);
    while let Some(res) = lexer.next() {
        let range = lexer.span();
        match res {
            Ok(token) => tokens.push(SourceToken {
                token,
                start: range.start,
                end: range.end,
            }),
            Err(()) => errors.push(LexError {
                message: if source[range.clone()].starts_with("/*") {
                    "unterminated block comment".into()
                } else {
                    "invalid Graphlog token or literal".into()
                },
                span: Span::Source(range),
            }),
        }
    }
    if errors.is_empty() {
        Ok(tokens)
    } else {
        Err(errors)
    }
}

/// Compact token stream referencing the input source directly without copying.
#[derive(Clone, Debug)]
pub struct TokenStream<'src> {
    /// Significant tokens with trivia omitted.
    pub tokens: Vec<Token<'src>>,
    /// Parallel `(start, end)` UTF-8 byte spans.
    pub spans: Vec<(u32, u32)>,
    /// Source byte length (EOF offset).
    pub end: u32,
}

impl<'src> TokenStream<'src> {
    /// Fast zero-copy scan skipping trivia.
    pub fn from_source(source: &'src str) -> Result<Self, Vec<LexError>> {
        let cap = source.len() / 5 + 8;
        let mut tokens = Vec::with_capacity(cap);
        let mut spans = Vec::with_capacity(cap);
        let mut errors = Vec::new();
        let mut lexer = Token::lexer_with_extras(source, LexMode::Significant);
        while let Some(res) = lexer.next() {
            let range = lexer.span();
            match res {
                Ok(token) => {
                    tokens.push(token);
                    spans.push((range.start as u32, range.end as u32));
                }
                Err(()) => errors.push(LexError {
                    message: if source[range.clone()].starts_with("/*") {
                        "unterminated block comment".into()
                    } else {
                        "invalid Graphlog token or literal".into()
                    },
                    span: Span::Source(range),
                }),
            }
        }
        if errors.is_empty() {
            Ok(Self {
                tokens,
                spans,
                end: source.len() as u32,
            })
        } else {
            Err(errors)
        }
    }

    /// Byte span of token `index` (or EOF span when out of bounds).
    #[inline]
    pub fn span_at(&self, index: usize) -> Range<usize> {
        self.spans
            .get(index)
            .map_or(self.end as usize..self.end as usize, |&(s, e)| {
                s as usize..e as usize
            })
    }
}

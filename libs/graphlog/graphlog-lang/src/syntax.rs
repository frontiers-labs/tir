//! Lossless Graphlog syntax tree (CST) backed by `tir-cst`.
//!
//! Mirrors CDSL's `syntax.rs` API (`SyntaxKind`, `SyntaxTree`, `SyntaxNode`,
//! `SyntaxCache`, `parse_source`, and typed `AstNode` wrappers) without duplicating
//! the grammar: declaration spans from the fast parser slice the lossless token stream
//! directly into interned green nodes.

use std::ops::Range;

use tir_cst::{BuildError, GreenElement, GreenNode, NodeCache, NodeOrToken};

use crate::lexer::{LexError, SourceToken, Token, TokenStream};
use crate::parser::ParseError;

/// Graphlog CST node and trivia classifications.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SyntaxKind {
    /// Complete source file including leading and trailing trivia.
    Module,
    /// A top-level item declaration (`use`, `type`, `enum`, `trait`, `impl`, `let`, `fn`, `mod`).
    Declaration,
    /// A significant grammar token.
    Token,
    /// Whitespace trivia.
    Whitespace,
    /// Line comment (`// ...`).
    LineComment,
    /// Nested block comment (`/* ... */`).
    BlockComment,
}

/// Owned positioned Graphlog syntax tree.
pub type SyntaxTree = tir_cst::SyntaxTree<SyntaxKind>;
/// Owned positioned Graphlog syntax node.
pub type SyntaxNode = tir_cst::SyntaxNode<SyntaxKind>;
/// Reusable weak interning cache for Graphlog green nodes.
pub type SyntaxCache = NodeCache<SyntaxKind>;

/// Failure returned by [`parse_source`].
#[derive(Debug)]
pub enum SyntaxError {
    /// Invalid source tokens.
    Lex(Vec<LexError>),
    /// Source failed to parse under the Graphlog grammar.
    Parse(Vec<ParseError>),
    /// Source exceeded CST storage coordinate limits.
    Storage(BuildError),
}

impl std::fmt::Display for SyntaxError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Lex(errors) => write!(f, "Graphlog lexical errors: {errors:?}"),
            Self::Parse(errors) => write!(f, "Graphlog syntax errors: {errors:?}"),
            Self::Storage(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for SyntaxError {}

/// Parses `source` into a lossless [`SyntaxTree`] preserving exact tokens and trivia.
pub fn parse_source(source: &str, cache: &mut SyntaxCache) -> Result<SyntaxTree, SyntaxError> {
    let tokens = crate::lexer::lex_source(source).map_err(SyntaxError::Lex)?;
    let mut significant = Vec::new();
    let mut sig_tokens = Vec::new();
    let mut sig_spans = Vec::new();
    for (idx, st) in tokens.iter().enumerate() {
        if !st.token.is_trivia() {
            significant.push(idx);
            sig_tokens.push(st.token);
            sig_spans.push((st.start as u32, st.end as u32));
        }
    }
    significant.push(tokens.len());

    let stream = TokenStream {
        tokens: sig_tokens,
        spans: sig_spans,
        end: source.len() as u32,
    };
    let ast = crate::parser::parse(&stream).map_err(SyntaxError::Parse)?;

    let mut children = Vec::with_capacity(ast.root_decls().len());
    for &decl_id in ast.root_decls() {
        let (s_tok, e_tok) = ast.decl_spans[decl_id.0 as usize];
        let range = s_tok as usize..e_tok as usize;
        let raw_start = significant[range.start];
        let raw_end = if range.is_empty() {
            raw_start
        } else {
            significant[range.end - 1] + 1
        };
        let mut elems = Vec::new();
        push_raw_tokens(source, &tokens, cache, raw_start..raw_end, &mut elems)
            .map_err(SyntaxError::Storage)?;
        let green = cache
            .node(SyntaxKind::Declaration, elems)
            .map_err(SyntaxError::Storage)?;
        children.push((raw_start..raw_end, green));
    }

    let mut root_elems = Vec::new();
    let mut cursor = 0usize;
    for (raw, green) in children {
        push_raw_tokens(source, &tokens, cache, cursor..raw.start, &mut root_elems)
            .map_err(SyntaxError::Storage)?;
        root_elems.push(NodeOrToken::Node(green));
        cursor = raw.end;
    }
    push_raw_tokens(
        source,
        &tokens,
        cache,
        cursor..tokens.len(),
        &mut root_elems,
    )
    .map_err(SyntaxError::Storage)?;
    let root: GreenNode<SyntaxKind> = cache
        .node(SyntaxKind::Module, root_elems)
        .map_err(SyntaxError::Storage)?;
    Ok(SyntaxTree::new(root))
}

fn push_raw_tokens(
    source: &str,
    tokens: &[SourceToken<'_>],
    cache: &mut SyntaxCache,
    range: Range<usize>,
    out: &mut Vec<GreenElement<SyntaxKind>>,
) -> Result<(), BuildError> {
    for tok in &tokens[range] {
        let kind = match tok.token {
            Token::Whitespace => SyntaxKind::Whitespace,
            Token::LineComment => SyntaxKind::LineComment,
            Token::BlockComment => SyntaxKind::BlockComment,
            _ => SyntaxKind::Token,
        };
        out.push(NodeOrToken::Token(cache.token(kind, &source[tok.range()])?));
    }
    Ok(())
}

/// Typed view over a Graphlog module root.
#[derive(Clone, Debug)]
pub struct ModuleNode(SyntaxNode);

impl tir_cst::AstNode for ModuleNode {
    type Kind = SyntaxKind;

    fn can_cast(kind: SyntaxKind) -> bool {
        kind == SyntaxKind::Module
    }

    fn cast(syntax: SyntaxNode) -> Option<Self> {
        Self::can_cast(syntax.kind()).then_some(Self(syntax))
    }

    fn syntax(&self) -> &SyntaxNode {
        &self.0
    }
}

/// Typed view over a Graphlog top-level declaration.
#[derive(Clone, Debug)]
pub struct DeclarationNode(SyntaxNode);

impl tir_cst::AstNode for DeclarationNode {
    type Kind = SyntaxKind;

    fn can_cast(kind: SyntaxKind) -> bool {
        kind == SyntaxKind::Declaration
    }

    fn cast(syntax: SyntaxNode) -> Option<Self> {
        Self::can_cast(syntax.kind()).then_some(Self(syntax))
    }

    fn syntax(&self) -> &SyntaxNode {
        &self.0
    }
}

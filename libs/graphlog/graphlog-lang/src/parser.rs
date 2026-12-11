//! Fast zero-copy Chumsky parser for Graphlog.
//!
//! Mirrors CDSL's two-pass Chumsky `custom` fast parser: runs first with zero-sized
//! `EmptyErr` so valid Graphlog parses with zero error-tracking allocations, and
//! re-runs with `Rich` only when a syntax error occurs.

use chumsky::{
    error::{EmptyErr, Rich},
    extra,
    input::InputRef,
    prelude::*,
};

use crate::{
    ast::{
        Ast, BinOp, Binder, Decl, DeclId, Expr, ExprId, FieldDecl, FieldInit, FieldPat, ImplMem,
        Lit, ParamOrTy, Pat, PatId, PathSeg, Slice, Stmt, TraitMem, UseTree, UseTreeId, Variant,
        VariantKind,
    },
    lexer::{Span, Token, TokenStream},
};

/// Syntax error reported by [`parse`].
#[derive(Clone, Debug)]
pub struct ParseError {
    /// Token found at the error position (or `None` at EOF).
    pub found: Option<String>,
    /// Source byte spans associated with the error.
    pub spans: Vec<Span>,
    /// Expected token descriptions.
    pub expected: Vec<String>,
}

/// Fast-path zero-copy parse into flat-arena [`Ast`].
pub fn parse<'src>(stream: &TokenStream<'src>) -> Result<Ast<'src>, Vec<ParseError>> {
    let mut state = extra::SimpleState(Ast::with_token_capacity(stream.tokens.len()));
    let parser = fast_module::<EmptyErr>();
    if let Some(root) = parser
        .parse_with_state(&stream.tokens, &mut state)
        .into_output()
    {
        state.0.root = root;
        return Ok(state.0);
    }
    let mut diag_state = extra::SimpleState(Ast::with_token_capacity(stream.tokens.len()));
    let errors = fast_module::<Rich<'_, Token<'src>>>()
        .parse_with_state(&stream.tokens, &mut diag_state)
        .into_errors();
    Err(diagnostics(stream, errors))
}

fn diagnostics<'src>(
    stream: &TokenStream<'src>,
    errors: Vec<Rich<'_, Token<'src>>>,
) -> Vec<ParseError> {
    errors
        .into_iter()
        .map(|error| {
            let range = error.span().into_range();
            let mut spans: Vec<Span> = stream
                .spans
                .get(range)
                .unwrap_or(&[])
                .iter()
                .map(|&(s, e)| Span::Source(s as usize..e as usize))
                .collect();
            if spans.is_empty() {
                let end = stream.end as usize;
                spans.push(Span::Source(end..end));
            }
            ParseError {
                spans,
                found: error.found().map(|tok| format!("{tok:?}")),
                expected: error
                    .expected()
                    .map(|expected| format!("{expected:?}"))
                    .collect(),
            }
        })
        .collect()
}

type FastExtra<'src, E> = extra::Full<E, extra::SimpleState<Ast<'src>>, ()>;

#[inline(always)]
fn as_ident<'src>(tok: Token<'src>) -> Option<&'src str> {
    match tok {
        Token::Ident(s) | Token::RawIdent(s) => Some(s),
        _ => None,
    }
}

#[inline(always)]
fn as_path_ident<'src>(tok: Token<'src>) -> Option<&'src str> {
    match tok {
        Token::Ident(s) | Token::RawIdent(s) => Some(s),
        Token::SelfUpper => Some("Self"),
        Token::SelfLower => Some("self"),
        _ => None,
    }
}

#[inline(always)]
fn as_binder_ident<'src>(tok: Token<'src>) -> Option<&'src str> {
    match tok {
        Token::Ident(s) | Token::RawIdent(s) => Some(s),
        Token::Wildcard => Some("_"),
        _ => None,
    }
}

#[inline(always)]
fn as_lit<'src>(tok: Token<'src>) -> Option<Lit<'src>> {
    match tok {
        Token::Int(s) | Token::HexInt(s) | Token::BinInt(s) => Some(Lit::Int(s)),
        Token::Str(s) => Some(Lit::Str(s)),
        Token::True => Some(Lit::Bool(true)),
        Token::False => Some(Lit::Bool(false)),
        _ => None,
    }
}

#[inline(always)]
fn as_binop(tok: Token<'_>) -> Option<BinOp> {
    match tok {
        Token::OrOr => Some(BinOp::Or),
        Token::AndAnd => Some(BinOp::And),
        Token::EqEq => Some(BinOp::Eq),
        Token::NotEq => Some(BinOp::Neq),
        Token::Less => Some(BinOp::Lt),
        Token::LessEq => Some(BinOp::Le),
        Token::Greater => Some(BinOp::Gt),
        Token::GreaterEq => Some(BinOp::Ge),
        Token::Plus => Some(BinOp::Add),
        Token::Minus => Some(BinOp::Sub),
        Token::Star => Some(BinOp::Mul),
        Token::Slash => Some(BinOp::Div),
        Token::Percent => Some(BinOp::Rem),
        Token::Amp => Some(BinOp::BitAnd),
        Token::Pipe => Some(BinOp::BitOr),
        Token::Caret => Some(BinOp::BitXor),
        _ => None,
    }
}

// Tokens that may legally follow generic type arguments `Foo<A, B>` in expression/type position.
#[inline(always)]
fn can_follow_ty_args(tok: Option<Token<'_>>) -> bool {
    matches!(
        tok,
        None | Some(
            Token::LParen
                | Token::RParen
                | Token::LBracket
                | Token::RBracket
                | Token::LBrace
                | Token::RBrace
                | Token::Comma
                | Token::Semi
                | Token::Colon
                | Token::PathSep
                | Token::Assign
                | Token::Arrow
                | Token::FatArrow
                | Token::EqEq
                | Token::NotEq
                | Token::Dot
                | Token::Greater
                | Token::For
                | Token::Pipe
        )
    )
}

fn fast_module<'a, 'src: 'a, E>()
-> impl Parser<'a, &'a [Token<'src>], Slice, FastExtra<'src, E>> + Clone
where
    E: chumsky::error::Error<'a, &'a [Token<'src>]> + 'a,
{
    custom(|inp| FastParser::new(inp).parse_root())
}

struct FastParser<'a, 'b, 'c, 'src, E>
where
    'src: 'a,
    'a: 'b,
    E: chumsky::error::Error<'a, &'a [Token<'src>]> + 'a,
{
    inp: &'c mut InputRef<'a, 'b, &'a [Token<'src>], FastExtra<'src, E>>,
    in_angles: bool,
    in_closure_params: bool,
    s_decls: Vec<DeclId>,
    s_exprs: Vec<ExprId>,
    s_pats: Vec<PatId>,
    s_use_trees: Vec<UseTreeId>,
    s_idents: Vec<&'src str>,
    s_path_segs: Vec<PathSeg<'src>>,
    s_binders: Vec<Binder<'src>>,
    s_param_or_tys: Vec<ParamOrTy<'src>>,
    s_field_decls: Vec<FieldDecl<'src>>,
    s_field_inits: Vec<FieldInit<'src>>,
    s_field_pats: Vec<FieldPat<'src>>,
    s_stmts: Vec<Stmt>,
    s_arms: Vec<(PatId, ExprId)>,
    s_variants: Vec<Variant<'src>>,
    s_trait_mems: Vec<TraitMem<'src>>,
    s_impl_mems: Vec<ImplMem<'src>>,
}

impl<'a, 'b, 'c, 'src, E> FastParser<'a, 'b, 'c, 'src, E>
where
    'src: 'a,
    'a: 'b,
    E: chumsky::error::Error<'a, &'a [Token<'src>]> + 'a,
{
    fn new(inp: &'c mut InputRef<'a, 'b, &'a [Token<'src>], FastExtra<'src, E>>) -> Self {
        Self {
            inp,
            in_angles: false,
            in_closure_params: false,
            s_decls: Vec::new(),
            s_exprs: Vec::new(),
            s_pats: Vec::new(),
            s_use_trees: Vec::new(),
            s_idents: Vec::new(),
            s_path_segs: Vec::new(),
            s_binders: Vec::new(),
            s_param_or_tys: Vec::new(),
            s_field_decls: Vec::new(),
            s_field_inits: Vec::new(),
            s_field_pats: Vec::new(),
            s_stmts: Vec::new(),
            s_arms: Vec::new(),
            s_variants: Vec::new(),
            s_trait_mems: Vec::new(),
            s_impl_mems: Vec::new(),
        }
    }

    #[inline(always)]
    fn ast(&mut self) -> &mut Ast<'src> {
        &mut self.inp.state().0
    }

    #[inline(always)]
    fn peek(&mut self) -> Option<Token<'src>> {
        self.inp.peek()
    }

    #[inline(always)]
    fn peek2(&mut self) -> Option<Token<'src>> {
        let m = self.inp.save();
        self.inp.skip();
        let next = self.inp.peek();
        self.inp.rewind(m);
        next
    }

    #[inline(always)]
    fn pos(&self) -> u32 {
        *self.inp.cursor().inner() as u32
    }

    #[inline(always)]
    fn eat(&mut self, expected: Token<'src>) -> bool {
        if self.peek() == Some(expected) {
            self.inp.skip();
            true
        } else {
            false
        }
    }

    fn err_expected(&mut self, expected: Option<Token<'src>>) -> E {
        let before = self.inp.cursor();
        let found = self.inp.next().map(chumsky::util::MaybeRef::Val);
        let span = self.inp.span_since(&before);
        let exp =
            expected.map(|t| chumsky::DefaultExpected::Token(chumsky::util::MaybeRef::Val(t)));
        E::expected_found(exp, found, span)
    }

    #[inline(always)]
    fn expect(&mut self, expected: Token<'src>) -> Result<(), E> {
        if self.eat(expected) {
            Ok(())
        } else {
            Err(self.err_expected(Some(expected)))
        }
    }

    #[inline(always)]
    fn expect_ident(&mut self) -> Result<&'src str, E> {
        if let Some(tok) = self.peek()
            && let Some(s) = as_ident(tok)
        {
            self.inp.skip();
            return Ok(s);
        }
        Err(self.err_expected(None))
    }

    #[inline(always)]
    fn expect_binder_ident(&mut self) -> Result<&'src str, E> {
        if let Some(tok) = self.peek()
            && let Some(s) = as_binder_ident(tok)
        {
            self.inp.skip();
            return Ok(s);
        }
        Err(self.err_expected(None))
    }

    fn parse_root(&mut self) -> Result<Slice, E> {
        let mark = self.s_decls.len();
        while self.peek().is_some() {
            let d = self.parse_decl()?;
            self.s_decls.push(d);
        }
        let slice = self.inp.state().0.push_decls(&self.s_decls[mark..]);
        self.s_decls.truncate(mark);
        Ok(slice)
    }

    // ── Declarations ────────────────────────────────────────────────────────

    fn parse_decl(&mut self) -> Result<DeclId, E> {
        let start = self.pos();
        let public = self.eat(Token::Pub);
        let decl = match self.peek() {
            Some(Token::Use) => self.parse_use_decl(public)?,
            Some(Token::Mod) => self.parse_mod_decl(public)?,
            Some(Token::Type) => self.parse_type_decl(public)?,
            Some(Token::Enum) => self.parse_enum_decl(public)?,
            Some(Token::Trait) => self.parse_trait_decl(public)?,
            Some(Token::Impl) if !public => self.parse_impl_decl()?,
            Some(Token::Let) => self.parse_let_decl(public)?,
            Some(Token::Fn) => self.parse_fn_decl(public)?,
            _ => return Err(self.err_expected(None)),
        };
        let end = self.pos();
        Ok(self.inp.state().0.push_decl(decl, (start, end)))
    }

    fn parse_use_decl(&mut self, public: bool) -> Result<Decl<'src>, E> {
        self.expect(Token::Use)?;
        let tree = self.parse_use_tree()?;
        self.expect(Token::Semi)?;
        Ok(Decl::Use { public, tree })
    }

    fn parse_use_tree(&mut self) -> Result<UseTreeId, E> {
        let mark = self.s_idents.len();
        let first = self.expect_ident()?;
        self.s_idents.push(first);
        while self.eat(Token::PathSep) {
            if self.eat(Token::Star) {
                let path = self.inp.state().0.push_idents(&self.s_idents[mark..]);
                self.s_idents.truncate(mark);
                return Ok(self.inp.state().0.push_use_tree(UseTree::Glob { path }));
            }
            if self.eat(Token::LBrace) {
                let path = self.inp.state().0.push_idents(&self.s_idents[mark..]);
                self.s_idents.truncate(mark);
                let tmark = self.s_use_trees.len();
                while self.peek() != Some(Token::RBrace) {
                    let sub = self.parse_use_tree()?;
                    self.s_use_trees.push(sub);
                    if !self.eat(Token::Comma) {
                        break;
                    }
                }
                self.expect(Token::RBrace)?;
                let trees = self
                    .inp
                    .state()
                    .0
                    .push_use_trees(&self.s_use_trees[tmark..]);
                self.s_use_trees.truncate(tmark);
                return Ok(self
                    .inp
                    .state()
                    .0
                    .push_use_tree(UseTree::Group { path, trees }));
            }
            let seg = self.expect_ident()?;
            self.s_idents.push(seg);
        }
        let alias = if self.eat(Token::As) {
            Some(self.expect_ident()?)
        } else {
            None
        };
        let path = self.inp.state().0.push_idents(&self.s_idents[mark..]);
        self.s_idents.truncate(mark);
        Ok(self
            .inp
            .state()
            .0
            .push_use_tree(UseTree::Path { path, alias }))
    }

    fn parse_mod_decl(&mut self, public: bool) -> Result<Decl<'src>, E> {
        self.expect(Token::Mod)?;
        let name = self.expect_ident()?;
        if self.eat(Token::Semi) {
            return Ok(Decl::Mod {
                public,
                name,
                body: None,
            });
        }
        self.expect(Token::LBrace)?;
        let mark = self.s_decls.len();
        while self.peek() != Some(Token::RBrace) && self.peek().is_some() {
            let d = self.parse_decl()?;
            self.s_decls.push(d);
        }
        self.expect(Token::RBrace)?;
        let body = self.inp.state().0.push_decls(&self.s_decls[mark..]);
        self.s_decls.truncate(mark);
        Ok(Decl::Mod {
            public,
            name,
            body: Some(body),
        })
    }

    fn parse_ty_params_opt(&mut self) -> Result<Slice, E> {
        if !self.eat(Token::Less) {
            return Ok(Slice::EMPTY);
        }
        let prev_angles = self.in_angles;
        self.in_angles = true;
        let mark = self.s_binders.len();
        let res = (|| {
            while self.peek() != Some(Token::Greater) {
                let b = self.parse_binder()?;
                self.s_binders.push(b);
                if !self.eat(Token::Comma) {
                    break;
                }
            }
            self.expect(Token::Greater)?;
            let slice = self.inp.state().0.push_binders(&self.s_binders[mark..]);
            Ok(slice)
        })();
        self.s_binders.truncate(mark);
        self.in_angles = prev_angles;
        res
    }

    fn parse_binder(&mut self) -> Result<Binder<'src>, E> {
        let name = self.expect_binder_ident()?;
        let ty = if self.eat(Token::Colon) {
            Some(self.parse_expr(true)?)
        } else {
            None
        };
        Ok(Binder { name, ty })
    }

    fn parse_params(&mut self) -> Result<Slice, E> {
        self.expect(Token::LParen)?;
        let mark = self.s_binders.len();
        while self.peek() != Some(Token::RParen) {
            let b = self.parse_binder()?;
            self.s_binders.push(b);
            if !self.eat(Token::Comma) {
                break;
            }
        }
        self.expect(Token::RParen)?;
        let slice = self.inp.state().0.push_binders(&self.s_binders[mark..]);
        self.s_binders.truncate(mark);
        Ok(slice)
    }

    fn parse_self_params(&mut self) -> Result<(bool, Slice), E> {
        self.expect(Token::LParen)?;
        let mut has_self = false;
        let mark = self.s_binders.len();
        if self.peek() != Some(Token::RParen) {
            if self.eat(Token::SelfLower) {
                has_self = true;
                if self.eat(Token::Comma) {
                    while self.peek() != Some(Token::RParen) {
                        let b = self.parse_binder()?;
                        self.s_binders.push(b);
                        if !self.eat(Token::Comma) {
                            break;
                        }
                    }
                }
            } else {
                while self.peek() != Some(Token::RParen) {
                    let b = self.parse_binder()?;
                    self.s_binders.push(b);
                    if !self.eat(Token::Comma) {
                        break;
                    }
                }
            }
        }
        self.expect(Token::RParen)?;
        let slice = self.inp.state().0.push_binders(&self.s_binders[mark..]);
        self.s_binders.truncate(mark);
        Ok((has_self, slice))
    }

    fn parse_field_decls(&mut self) -> Result<Slice, E> {
        self.expect(Token::LBrace)?;
        let mark = self.s_field_decls.len();
        while self.peek() != Some(Token::RBrace) {
            let name = self.expect_ident()?;
            self.expect(Token::Colon)?;
            let ty = self.parse_expr(true)?;
            self.s_field_decls.push(FieldDecl { name, ty });
            if !self.eat(Token::Comma) {
                break;
            }
        }
        self.expect(Token::RBrace)?;
        let slice = self
            .inp
            .state()
            .0
            .push_field_decls(&self.s_field_decls[mark..]);
        self.s_field_decls.truncate(mark);
        Ok(slice)
    }

    fn parse_type_decl(&mut self, public: bool) -> Result<Decl<'src>, E> {
        self.expect(Token::Type)?;
        let name = self.expect_ident()?;
        let ty_params = self.parse_ty_params_opt()?;
        let fields = if self.eat(Token::Semi) {
            None
        } else {
            Some(self.parse_field_decls()?)
        };
        Ok(Decl::Type {
            public,
            name,
            ty_params,
            fields,
        })
    }

    fn parse_enum_decl(&mut self, public: bool) -> Result<Decl<'src>, E> {
        self.expect(Token::Enum)?;
        let name = self.expect_ident()?;
        let ty_params = self.parse_ty_params_opt()?;
        self.expect(Token::LBrace)?;
        let mark = self.s_variants.len();
        while self.peek() != Some(Token::RBrace) {
            let vname = self.expect_ident()?;
            let vty_params = self.parse_ty_params_opt()?;
            let kind = if self.eat(Token::LParen) {
                let pmark = self.s_param_or_tys.len();
                while self.peek() != Some(Token::RParen) {
                    let item = self.parse_param_or_ty()?;
                    self.s_param_or_tys.push(item);
                    if !self.eat(Token::Comma) {
                        break;
                    }
                }
                self.expect(Token::RParen)?;
                let ps = self
                    .inp
                    .state()
                    .0
                    .push_param_or_tys(&self.s_param_or_tys[pmark..]);
                self.s_param_or_tys.truncate(pmark);
                VariantKind::Tuple(ps)
            } else if self.peek() == Some(Token::LBrace) {
                VariantKind::Struct(self.parse_field_decls()?)
            } else {
                VariantKind::Unit
            };
            self.s_variants.push(Variant {
                name: vname,
                ty_params: vty_params,
                kind,
            });
            if !self.eat(Token::Comma) {
                break;
            }
        }
        self.expect(Token::RBrace)?;
        let variants = self.inp.state().0.push_variants(&self.s_variants[mark..]);
        self.s_variants.truncate(mark);
        Ok(Decl::Enum {
            public,
            name,
            ty_params,
            variants,
        })
    }

    fn parse_param_or_ty(&mut self) -> Result<ParamOrTy<'src>, E> {
        let saved = self.inp.save();
        if let Some(tok) = self.peek()
            && let Some(name) = as_ident(tok)
        {
            self.inp.skip();
            if self.eat(Token::Colon) {
                let ty = self.parse_expr(true)?;
                return Ok(ParamOrTy {
                    name: Some(name),
                    ty,
                });
            }
        }
        self.inp.rewind(saved);
        let ty = self.parse_expr(true)?;
        Ok(ParamOrTy { name: None, ty })
    }

    fn parse_trait_decl(&mut self, public: bool) -> Result<Decl<'src>, E> {
        self.expect(Token::Trait)?;
        let name = self.expect_ident()?;
        let ty_params = self.parse_ty_params_opt()?;
        self.expect(Token::LBrace)?;
        let mark = self.s_trait_mems.len();
        while self.peek() != Some(Token::RBrace) {
            if self.eat(Token::Type) {
                let mname = self.expect_ident()?;
                let ty = if self.eat(Token::Colon) {
                    Some(self.parse_expr(true)?)
                } else {
                    None
                };
                self.expect(Token::Semi)?;
                self.s_trait_mems
                    .push(TraitMem::AssocType { name: mname, ty });
            } else if self.eat(Token::Fn) {
                let mname = self.expect_ident()?;
                let mty_params = self.parse_ty_params_opt()?;
                let (has_self, params) = self.parse_self_params()?;
                let ret = if self.eat(Token::Arrow) {
                    Some(self.parse_expr(false)?)
                } else {
                    None
                };
                let body = if self.eat(Token::Semi) {
                    None
                } else {
                    Some(self.parse_block()?)
                };
                self.s_trait_mems.push(TraitMem::Method {
                    name: mname,
                    ty_params: mty_params,
                    has_self,
                    params,
                    ret,
                    body,
                });
            } else {
                return Err(self.err_expected(None));
            }
        }
        self.expect(Token::RBrace)?;
        let members = self
            .inp
            .state()
            .0
            .push_trait_mems(&self.s_trait_mems[mark..]);
        self.s_trait_mems.truncate(mark);
        Ok(Decl::Trait {
            public,
            name,
            ty_params,
            members,
        })
    }

    fn parse_impl_decl(&mut self) -> Result<Decl<'src>, E> {
        self.expect(Token::Impl)?;
        let ty_params = self.parse_ty_params_opt()?;
        let trait_path = self.parse_path()?;
        self.expect(Token::For)?;
        let target = self.parse_expr(false)?;
        self.expect(Token::LBrace)?;
        let mark = self.s_impl_mems.len();
        while self.peek() != Some(Token::RBrace) {
            if self.eat(Token::Type) {
                let mname = self.expect_ident()?;
                self.expect(Token::Assign)?;
                let ty = self.parse_expr(true)?;
                self.expect(Token::Semi)?;
                self.s_impl_mems
                    .push(ImplMem::AssocType { name: mname, ty });
            } else if self.eat(Token::Fn) {
                let mname = self.expect_ident()?;
                let mty_params = self.parse_ty_params_opt()?;
                let (has_self, params) = self.parse_self_params()?;
                let ret = if self.eat(Token::Arrow) {
                    Some(self.parse_expr(false)?)
                } else {
                    None
                };
                let body = self.parse_block()?;
                self.s_impl_mems.push(ImplMem::Method {
                    name: mname,
                    ty_params: mty_params,
                    has_self,
                    params,
                    ret,
                    body,
                });
            } else {
                return Err(self.err_expected(None));
            }
        }
        self.expect(Token::RBrace)?;
        let members = self.inp.state().0.push_impl_mems(&self.s_impl_mems[mark..]);
        self.s_impl_mems.truncate(mark);
        Ok(Decl::Impl {
            ty_params,
            trait_path,
            target,
            members,
        })
    }

    fn parse_let_decl(&mut self, public: bool) -> Result<Decl<'src>, E> {
        self.expect(Token::Let)?;
        let name = self.expect_ident()?;
        let ty_params = self.parse_ty_params_opt()?;
        let params = if self.peek() == Some(Token::LParen) {
            Some(self.parse_params()?)
        } else {
            None
        };
        let ty = if self.eat(Token::Colon) {
            Some(self.parse_expr(true)?)
        } else {
            None
        };
        let body = if self.eat(Token::Assign) {
            let e = self.parse_expr(true)?;
            self.expect(Token::Semi)?;
            Some(e)
        } else {
            self.expect(Token::Semi)?;
            None
        };
        Ok(Decl::Let {
            public,
            name,
            ty_params,
            params,
            ty,
            body,
        })
    }

    fn parse_fn_decl(&mut self, public: bool) -> Result<Decl<'src>, E> {
        self.expect(Token::Fn)?;
        let name = self.expect_ident()?;
        let ty_params = self.parse_ty_params_opt()?;
        let params = self.parse_params()?;
        self.expect(Token::Arrow)?;
        let ret = self.parse_expr(false)?;
        let body = self.parse_block()?;
        Ok(Decl::Fn {
            public,
            name,
            ty_params,
            params,
            ret,
            body,
        })
    }

    // ── Expressions ─────────────────────────────────────────────────────────

    fn parse_expr(&mut self, allow_struct: bool) -> Result<ExprId, E> {
        match self.peek() {
            Some(Token::Pipe | Token::OrOr) => self.parse_closure(allow_struct),
            Some(Token::Match) => self.parse_match(),
            Some(Token::LBrace) => self.parse_block(),
            _ => self.parse_arrow(allow_struct),
        }
    }

    fn parse_closure(&mut self, allow_struct: bool) -> Result<ExprId, E> {
        let params = if self.eat(Token::OrOr) {
            Slice::EMPTY
        } else {
            self.expect(Token::Pipe)?;
            let prev_closure = self.in_closure_params;
            self.in_closure_params = true;
            let mark = self.s_binders.len();
            let res = (|| {
                while self.peek() != Some(Token::Pipe) {
                    let b = self.parse_binder()?;
                    self.s_binders.push(b);
                    if !self.eat(Token::Comma) {
                        break;
                    }
                }
                self.expect(Token::Pipe)?;
                let slice = self.inp.state().0.push_binders(&self.s_binders[mark..]);
                Ok(slice)
            })();
            self.s_binders.truncate(mark);
            self.in_closure_params = prev_closure;
            res?
        };
        let body = self.parse_expr(allow_struct)?;
        Ok(self.inp.state().0.push_expr(Expr::Closure { params, body }))
    }

    fn parse_match(&mut self) -> Result<ExprId, E> {
        self.expect(Token::Match)?;
        let scrut = self.parse_expr(false)?;
        self.expect(Token::LBrace)?;
        let mark = self.s_arms.len();
        while self.peek() != Some(Token::RBrace) {
            let pat = self.parse_pat()?;
            self.expect(Token::FatArrow)?;
            let rhs = self.parse_expr(true)?;
            self.s_arms.push((pat, rhs));
            if !self.eat(Token::Comma) {
                break;
            }
        }
        self.expect(Token::RBrace)?;
        let arms = self.inp.state().0.push_arms(&self.s_arms[mark..]);
        self.s_arms.truncate(mark);
        Ok(self.inp.state().0.push_expr(Expr::Match { scrut, arms }))
    }

    fn parse_block(&mut self) -> Result<ExprId, E> {
        self.expect(Token::LBrace)?;
        let mark = self.s_stmts.len();
        let mut final_expr = None;
        while self.peek() != Some(Token::RBrace) {
            if self.eat(Token::Let) {
                let pat = self.parse_pat()?;
                let ty = if self.eat(Token::Colon) {
                    Some(self.parse_expr(true)?)
                } else {
                    None
                };
                self.expect(Token::Assign)?;
                let rhs = self.parse_expr(true)?;
                self.expect(Token::Semi)?;
                self.s_stmts.push(Stmt::Let { pat, ty, rhs });
            } else {
                let expr = self.parse_expr(true)?;
                if self.eat(Token::Semi) {
                    self.s_stmts.push(Stmt::Expr(expr));
                } else {
                    final_expr = Some(expr);
                    break;
                }
            }
        }
        self.expect(Token::RBrace)?;
        let stmts = self.inp.state().0.push_stmts(&self.s_stmts[mark..]);
        self.s_stmts.truncate(mark);
        Ok(self
            .inp
            .state()
            .0
            .push_expr(Expr::Block { stmts, final_expr }))
    }

    fn parse_arrow(&mut self, allow_struct: bool) -> Result<ExprId, E> {
        let lhs = self.parse_bin(1, allow_struct)?;
        if self.eat(Token::Arrow) {
            let rhs = self.parse_arrow(allow_struct)?;
            return Ok(self
                .inp
                .state()
                .0
                .push_expr(Expr::Arrow { dom: lhs, cod: rhs }));
        }
        Ok(lhs)
    }

    fn parse_bin(&mut self, min_prec: u8, allow_struct: bool) -> Result<ExprId, E> {
        let mut lhs = self.parse_unary(allow_struct)?;
        while let Some(tok) = self.peek() {
            if self.in_angles && tok == Token::Greater {
                break;
            }
            if self.in_closure_params && tok == Token::Pipe {
                break;
            }
            let (op, tok_count) = if tok == Token::Less && self.peek2() == Some(Token::Less) {
                (BinOp::Shl, 2)
            } else if tok == Token::Greater && self.peek2() == Some(Token::Greater) {
                (BinOp::Shr, 2)
            } else if let Some(bop) = as_binop(tok) {
                (bop, 1)
            } else {
                break;
            };
            if op.prec() < min_prec {
                break;
            }
            for _ in 0..tok_count {
                self.inp.skip();
            }
            let rhs = self.parse_bin(op.prec() + 1, allow_struct)?;
            lhs = self.inp.state().0.push_expr(Expr::Bin { op, lhs, rhs });
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self, allow_struct: bool) -> Result<ExprId, E> {
        if self.eat(Token::Bang) {
            let inner = self.parse_unary(allow_struct)?;
            return Ok(self.inp.state().0.push_expr(Expr::Not(inner)));
        }
        if self.eat(Token::Minus) {
            let inner = self.parse_unary(allow_struct)?;
            return Ok(self.inp.state().0.push_expr(Expr::Neg(inner)));
        }
        self.parse_postfix(allow_struct)
    }

    fn parse_postfix(&mut self, allow_struct: bool) -> Result<ExprId, E> {
        let mut expr = self.parse_atom(allow_struct)?;
        loop {
            if self.eat(Token::LParen) {
                let mark = self.s_exprs.len();
                while self.peek() != Some(Token::RParen) {
                    let arg = self.parse_expr(true)?;
                    self.s_exprs.push(arg);
                    if !self.eat(Token::Comma) {
                        break;
                    }
                }
                self.expect(Token::RParen)?;
                let args = self.inp.state().0.push_exprs(&self.s_exprs[mark..]);
                self.s_exprs.truncate(mark);
                expr = self
                    .inp
                    .state()
                    .0
                    .push_expr(Expr::Call { func: expr, args });
            } else if self.eat(Token::Dot) {
                if let Some(Token::Int(raw)) = self.peek() {
                    self.inp.skip();
                    let index: u32 = raw.parse().map_err(|_| self.err_expected(None))?;
                    expr = self
                        .inp
                        .state()
                        .0
                        .push_expr(Expr::TupleProj { obj: expr, index });
                } else {
                    let field = self.expect_ident()?;
                    expr = self
                        .inp
                        .state()
                        .0
                        .push_expr(Expr::FieldProj { obj: expr, field });
                }
            } else {
                break;
            }
        }
        Ok(expr)
    }

    fn parse_atom(&mut self, allow_struct: bool) -> Result<ExprId, E> {
        if let Some(tok) = self.peek()
            && let Some(lit) = as_lit(tok)
        {
            self.inp.skip();
            return Ok(self.inp.state().0.push_expr(Expr::Lit(lit)));
        }
        if self.eat(Token::LParen) {
            if self.eat(Token::RParen) {
                return Ok(self.inp.state().0.push_expr(Expr::Tuple(Slice::EMPTY)));
            }
            let first = self.parse_expr(true)?;
            if !self.eat(Token::Comma) {
                self.expect(Token::RParen)?;
                return Ok(first);
            }
            let mark = self.s_exprs.len();
            self.s_exprs.push(first);
            while self.peek() != Some(Token::RParen) {
                let e = self.parse_expr(true)?;
                self.s_exprs.push(e);
                if !self.eat(Token::Comma) {
                    break;
                }
            }
            self.expect(Token::RParen)?;
            let elems = self.inp.state().0.push_exprs(&self.s_exprs[mark..]);
            self.s_exprs.truncate(mark);
            return Ok(self.inp.state().0.push_expr(Expr::Tuple(elems)));
        }
        if self.eat(Token::LBracket) {
            let mark = self.s_exprs.len();
            while self.peek() != Some(Token::RBracket) {
                let e = self.parse_expr(true)?;
                self.s_exprs.push(e);
                if !self.eat(Token::Comma) {
                    break;
                }
            }
            self.expect(Token::RBracket)?;
            let elems = self.inp.state().0.push_exprs(&self.s_exprs[mark..]);
            self.s_exprs.truncate(mark);
            return Ok(self.inp.state().0.push_expr(Expr::List(elems)));
        }
        let path = self.parse_path()?;
        if allow_struct && self.peek() == Some(Token::LBrace) {
            return self.parse_struct_lit(path);
        }
        Ok(self.inp.state().0.push_expr(Expr::Path(path)))
    }

    fn parse_path(&mut self) -> Result<Slice, E> {
        let mark = self.s_path_segs.len();
        let first_name = self.expect_path_ident()?;
        let first_args = self.try_parse_seg_ty_args()?;
        self.s_path_segs.push(PathSeg {
            name: first_name,
            ty_args: first_args,
        });
        while self.eat(Token::PathSep) {
            let name = self.expect_path_ident()?;
            let ty_args = self.try_parse_seg_ty_args()?;
            self.s_path_segs.push(PathSeg { name, ty_args });
        }
        let slice = self.inp.state().0.push_path_segs(&self.s_path_segs[mark..]);
        self.s_path_segs.truncate(mark);
        Ok(slice)
    }

    fn expect_path_ident(&mut self) -> Result<&'src str, E> {
        if let Some(tok) = self.peek()
            && let Some(s) = as_path_ident(tok)
        {
            self.inp.skip();
            return Ok(s);
        }
        Err(self.err_expected(None))
    }

    fn try_parse_seg_ty_args(&mut self) -> Result<Slice, E> {
        // Explicit turbofish `::<...>`
        let saved_tf = self.inp.save();
        if self.eat(Token::PathSep) && self.peek() == Some(Token::Less) {
            return self.parse_ty_args_strict();
        }
        self.inp.rewind(saved_tf);

        // Unqualified angle-bracket args `<...>` disambiguated from `<` comparison by follow token.
        if self.peek() != Some(Token::Less) {
            return Ok(Slice::EMPTY);
        }
        let saved = self.inp.save();
        let expr_len = self.ast().exprs.len();
        let list_len = self.ast().expr_lists.len();
        let seg_len = self.ast().path_segs.len();
        let s_expr_mark = self.s_exprs.len();
        let s_seg_mark = self.s_path_segs.len();
        if let Ok(args) = self.parse_ty_args_strict()
            && can_follow_ty_args(self.peek())
        {
            return Ok(args);
        }
        self.s_exprs.truncate(s_expr_mark);
        self.s_path_segs.truncate(s_seg_mark);
        let ast = self.ast();
        ast.exprs.truncate(expr_len);
        ast.expr_lists.truncate(list_len);
        ast.path_segs.truncate(seg_len);
        self.inp.rewind(saved);
        Ok(Slice::EMPTY)
    }

    fn parse_ty_args_strict(&mut self) -> Result<Slice, E> {
        self.expect(Token::Less)?;
        let prev_angles = self.in_angles;
        self.in_angles = true;
        let mark = self.s_exprs.len();
        let res = (|| {
            let first = self.parse_expr(true)?;
            self.s_exprs.push(first);
            while self.eat(Token::Comma) {
                if self.peek() == Some(Token::Greater) {
                    break;
                }
                let arg = self.parse_expr(true)?;
                self.s_exprs.push(arg);
            }
            self.expect(Token::Greater)?;
            let slice = self.inp.state().0.push_exprs(&self.s_exprs[mark..]);
            Ok(slice)
        })();
        self.s_exprs.truncate(mark);
        self.in_angles = prev_angles;
        res
    }

    fn parse_struct_lit(&mut self, path: Slice) -> Result<ExprId, E> {
        self.expect(Token::LBrace)?;
        let mark = self.s_field_inits.len();
        let mut base = None;
        while self.peek() != Some(Token::RBrace) {
            if self.eat(Token::DotDot) {
                base = Some(self.parse_expr(true)?);
                let _ = self.eat(Token::Comma);
                break;
            }
            let name = self.expect_ident()?;
            let value = if self.eat(Token::Colon) {
                Some(self.parse_expr(true)?)
            } else {
                None
            };
            self.s_field_inits.push(FieldInit { name, value });
            if !self.eat(Token::Comma) {
                break;
            }
        }
        self.expect(Token::RBrace)?;
        let fields = self
            .inp
            .state()
            .0
            .push_field_inits(&self.s_field_inits[mark..]);
        self.s_field_inits.truncate(mark);
        Ok(self
            .inp
            .state()
            .0
            .push_expr(Expr::StructLit { path, fields, base }))
    }

    // ── Patterns ────────────────────────────────────────────────────────────

    fn parse_pat(&mut self) -> Result<PatId, E> {
        if self.eat(Token::Wildcard) {
            return Ok(self.inp.state().0.push_pat(Pat::Wild));
        }
        if let Some(tok) = self.peek()
            && let Some(lit) = as_lit(tok)
        {
            self.inp.skip();
            return Ok(self.inp.state().0.push_pat(Pat::Lit(lit)));
        }
        if self.eat(Token::LParen) {
            let mark = self.s_pats.len();
            while self.peek() != Some(Token::RParen) {
                let p = self.parse_pat()?;
                self.s_pats.push(p);
                if !self.eat(Token::Comma) {
                    break;
                }
            }
            self.expect(Token::RParen)?;
            let slice = self.inp.state().0.push_pats(&self.s_pats[mark..]);
            self.s_pats.truncate(mark);
            return Ok(self.inp.state().0.push_pat(Pat::Tuple(slice)));
        }
        if self.eat(Token::LBracket) {
            let mark = self.s_pats.len();
            while self.peek() != Some(Token::RBracket) {
                let p = self.parse_pat()?;
                self.s_pats.push(p);
                if !self.eat(Token::Comma) {
                    break;
                }
            }
            self.expect(Token::RBracket)?;
            let slice = self.inp.state().0.push_pats(&self.s_pats[mark..]);
            self.s_pats.truncate(mark);
            return Ok(self.inp.state().0.push_pat(Pat::List(slice)));
        }

        let imark = self.s_idents.len();
        let first = self.expect_ident()?;
        self.s_idents.push(first);
        while self.eat(Token::PathSep) {
            let seg = self.expect_ident()?;
            self.s_idents.push(seg);
        }
        let path = self.inp.state().0.push_idents(&self.s_idents[imark..]);
        self.s_idents.truncate(imark);

        if self.eat(Token::LParen) {
            let pmark = self.s_pats.len();
            while self.peek() != Some(Token::RParen) {
                let p = self.parse_pat()?;
                self.s_pats.push(p);
                if !self.eat(Token::Comma) {
                    break;
                }
            }
            self.expect(Token::RParen)?;
            let args = self.inp.state().0.push_pats(&self.s_pats[pmark..]);
            self.s_pats.truncate(pmark);
            return Ok(self.inp.state().0.push_pat(Pat::CtorTuple { path, args }));
        }
        if self.eat(Token::LBrace) {
            let fmark = self.s_field_pats.len();
            while self.peek() != Some(Token::RBrace) {
                let name = self.expect_ident()?;
                let pat = if self.eat(Token::Colon) {
                    Some(self.parse_pat()?)
                } else {
                    None
                };
                self.s_field_pats.push(FieldPat { name, pat });
                if !self.eat(Token::Comma) {
                    break;
                }
            }
            self.expect(Token::RBrace)?;
            let fields = self
                .inp
                .state()
                .0
                .push_field_pats(&self.s_field_pats[fmark..]);
            self.s_field_pats.truncate(fmark);
            return Ok(self
                .inp
                .state()
                .0
                .push_pat(Pat::CtorStruct { path, fields }));
        }
        Ok(self.inp.state().0.push_pat(Pat::Path(path)))
    }
}

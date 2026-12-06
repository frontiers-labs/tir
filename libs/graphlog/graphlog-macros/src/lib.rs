//! Procedural macros compiling inline Graphlog source through `graphlog-lang`.

extern crate proc_macro;

use proc_macro::{Delimiter, Group, Ident, Literal, Punct, Spacing, Span, TokenStream, TokenTree};

/// Type-checks inline Graphlog syntax and yields a rendered summary string literal.
#[proc_macro]
pub fn graphlog(input: TokenStream) -> TokenStream {
    let source = source_from_tokens(input);
    match graphlog_lang::compile_source(&source).map(|prog| prog.render_typed()) {
        Ok(rendered) => TokenStream::from(TokenTree::Literal(Literal::string(&rendered))),
        Err(err) => compile_err(&err.to_string()),
    }
}

/// Compiles inline Graphlog pass `run` at Rust compile time into `&'static [u8]` `GLOG` v1 bitcode.
#[proc_macro]
pub fn graphlog_bitcode(input: TokenStream) -> TokenStream {
    let source = source_from_tokens(input);
    let bytes =
        match graphlog_lang::compile_source(&source).and_then(|prog| prog.compile_bitcode("run")) {
            Ok(b) => b,
            Err(err) => return compile_err(&err.to_string()),
        };
    TokenStream::from(TokenTree::Literal(Literal::byte_string(&bytes)))
}

fn compile_err(msg: &str) -> TokenStream {
    TokenStream::from_iter([
        TokenTree::Ident(Ident::new("compile_error", Span::call_site())),
        TokenTree::Punct(Punct::new('!', Spacing::Alone)),
        TokenTree::Group(Group::new(
            Delimiter::Parenthesis,
            TokenStream::from(TokenTree::Literal(Literal::string(msg))),
        )),
    ])
}

fn source_from_tokens(input: TokenStream) -> String {
    let mut out = String::new();
    append_tokens(input, &mut out);
    out
}

fn append_tokens(input: TokenStream, out: &mut String) {
    for tree in input {
        match tree {
            TokenTree::Group(group) => {
                let (open, close) = match group.delimiter() {
                    Delimiter::Parenthesis => ("(", ")"),
                    Delimiter::Bracket => ("[", "]"),
                    Delimiter::Brace => ("{", "}"),
                    Delimiter::None => ("", ""),
                };
                out.push_str(open);
                append_tokens(group.stream(), out);
                out.push_str(close);
                out.push(' ');
            }
            TokenTree::Punct(punct) => {
                out.push(punct.as_char());
                if punct.spacing() == Spacing::Alone {
                    out.push(' ');
                }
            }
            TokenTree::Ident(ident) => {
                out.push_str(&ident.to_string());
                out.push(' ');
            }
            TokenTree::Literal(literal) => {
                out.push_str(&literal.to_string());
                out.push(' ');
            }
        }
    }
}

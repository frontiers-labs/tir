mod dialect;
mod utils;

use proc_macro::TokenStream;
use quote::{format_ident, quote};
use syn::parse::{Parse, ParseStream};
use syn::{Ident, LitStr, Token};

use dialect::construct_dialect;

#[proc_macro]
pub fn dialect(item: TokenStream) -> TokenStream {
    construct_dialect(item)
}

struct DefineOpDescInput {
    const_ident: Ident,
    full_name: String,
}

impl Parse for DefineOpDescInput {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let const_ident: Ident = input.parse()?;
        let _comma: Token![,] = input.parse()?;
        // Locate the first string literal inside the descriptor expression (`OpDesc::new("dialect.op", ...)`).
        let rest: proc_macro2::TokenStream = input.parse()?;
        let full_name = find_first_str_lit(rest).unwrap_or_default();
        Ok(Self {
            const_ident,
            full_name,
        })
    }
}

fn find_first_str_lit(ts: proc_macro2::TokenStream) -> Option<String> {
    for tt in ts {
        match tt {
            proc_macro2::TokenTree::Literal(lit) => {
                if let Ok(s) = syn::parse2::<LitStr>(proc_macro2::TokenTree::Literal(lit).into()) {
                    return Some(s.value());
                }
            }
            proc_macro2::TokenTree::Group(g) => {
                if let Some(found) = find_first_str_lit(g.stream()) {
                    return Some(found);
                }
            }
            _ => {}
        }
    }
    None
}

fn pascal_ident(s: &str) -> String {
    let mut out = String::new();
    for part in s.split(['_', '.']) {
        let mut chars = part.chars();
        if let Some(first) = chars.next() {
            out.push(first.to_ascii_uppercase());
            out.extend(chars);
        }
    }
    out
}

fn escape_rust_ident(s: &str) -> Ident {
    let clean = s.replace(['.', '-'], "_");
    syn::parse_str::<Ident>(&clean).unwrap_or_else(|_| format_ident!("r#{clean}"))
}

/// Generates typed wrapper struct, builder, constructor function, and `OP_DESCS` registration
/// from a `const` `tir::ir_schema::OpDesc` emitted by `Emit<Rust>`.
#[proc_macro]
pub fn define_op_desc(item: TokenStream) -> TokenStream {
    let parsed = syn::parse_macro_input!(item as DefineOpDescInput);
    if parsed.full_name.is_empty() {
        return TokenStream::new();
    }
    let (dialect, op_short) = parsed
        .full_name
        .split_once('.')
        .unwrap_or(("builtin", parsed.full_name.as_str()));
    let struct_name = format_ident!("{}Op", pascal_ident(op_short));
    let builder_name = format_ident!("{struct_name}Builder");
    let fn_name = escape_rust_ident(op_short);
    let const_ident = &parsed.const_ident;
    let full_name = &parsed.full_name;
    quote! {
        ::tir::define_op!(
            #struct_name,
            #builder_name,
            #fn_name,
            #const_ident,
            #dialect,
            #op_short,
            #full_name
        );
    }
    .into()
}

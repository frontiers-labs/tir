//! Descriptor-driven assembly parsing and printing for the flat assembler.

use tir::backend::{RegAssignment, phys_expr, register_operand};
use tir::expr::{ExprId, ExprView};
use tir::parse::tokens::Parser;
use tir::{Context, OpHandle};

use crate::backend::Token;
use crate::backend::operand::{ImmediateConstraint, check_immediate};
use crate::backend::parser::parse_hex;
use crate::backend::regalloc::RegClassId;

/// Punctuation an instruction's syntax matches literally.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AsmSymbol {
    Comma,
    LParen,
    RParen,
    LBracket,
    RBracket,
    Star,
    Plus,
}

/// Parses one register of a fixed class, returning its encoding index.
pub type RegisterTokenParser = for<'src> fn(&mut Parser<'src, Token<'src>>) -> Option<u16>;

/// Renders a register of a fixed class by encoding index (`prefer_abi`).
pub type RegisterNamePrinter = fn(u16, bool) -> Option<String>;

/// One step of an instruction's assembly parse, in syntax order.
#[derive(Debug, Clone, Copy)]
pub enum ParseStep {
    Symbol(AsmSymbol),
    Sign,
    Number(&'static str),
    Keyword(&'static str),
    Register(&'static str, RegClassId, RegisterTokenParser),
    Immediate(&'static str, bool, ImmediateConstraint),
}

/// One element of an instruction's printed assembly, in syntax order.
#[derive(Debug, Clone, Copy)]
pub enum PrintPart {
    Text(&'static str),
    Register(&'static str, RegisterNamePrinter),
    Immediate(&'static str),
    Str(&'static str),
}

/// The assembly syntax of one instruction, as the flat assembler's parser and
/// printer consume it.
#[derive(Debug)]
pub struct InstrDesc {
    pub parse: &'static [ParseStep],
    pub print: &'static [PrintPart],
    /// Sorted target register names, excluded from immediate symbol references.
    pub register_names: &'static [&'static str],
}

/// Parse an instruction body (the tokens after its mnemonic) per `desc`, build
/// the op from the parsed named operand expressions, and insert it.
#[allow(clippy::result_unit_err)]
pub fn parse_and_insert<'src>(
    context: &Context,
    desc: &InstrDesc,
    encode: Option<&'static super::binary::EncodeSpec>,
    declaration: tir::NativeIdentity,
    op_desc: &'static tir::ir_schema::OpDesc,
    parser: &mut Parser<'src, Token<'src>>,
    insertion: tir::InsertionPoint,
) -> Result<(), ()> {
    let operands = parse_operands(context, desc, parser)?;
    if matches!(parser.peek(), Some(Token::Comma)) {
        return Err(());
    }
    if let Some(encoding) = encode
        && !super::binary::can_encode_operands(context, &operands, encoding)
    {
        return Err(());
    }
    tir::operation::new_op_from_named_desc(context, declaration, op_desc, &operands)
        .insert(context, insertion);
    Ok(())
}

fn parse_operands<'src>(
    context: &Context,
    desc: &InstrDesc,
    parser: &mut Parser<'src, Token<'src>>,
) -> Result<Vec<(&'static str, ExprId)>, ()> {
    let mut operands = Vec::new();
    let mut sign = 1i64;
    for step in desc.parse {
        match step {
            ParseStep::Symbol(symbol) => {
                if !matches_symbol(parser.bump(), *symbol) {
                    return Err(());
                }
            }
            ParseStep::Sign => {
                sign = match parser.peek() {
                    Some(Token::Plus) => {
                        let _ = parser.bump();
                        1
                    }
                    Some(Token::Minus) => {
                        let _ = parser.bump();
                        -1
                    }
                    Some(Token::DecNumber(value) | Token::HexNumber(value))
                        if value.starts_with('-') =>
                    {
                        1
                    }
                    _ => return Err(()),
                };
            }
            ParseStep::Number(text) => match parser.bump() {
                Some(Token::DecNumber(value)) if value == text => {}
                _ => return Err(()),
            },
            ParseStep::Keyword(keyword) => match parser.bump() {
                Some(Token::Ident(name)) if name == keyword => {}
                _ => return Err(()),
            },
            ParseStep::Register(name, class, parse) => {
                let index = parse(parser).ok_or(())?;
                let expr = phys_expr(context, (*class, index));
                operands.push((*name, expr));
            }
            ParseStep::Immediate(name, signed, constraint) => {
                if let Some(Token::Ident(symbol)) = parser.peek()
                    && desc.register_names.binary_search(symbol).is_ok()
                {
                    return Err(());
                }
                let expr = parse_immediate(context, parser, *signed, sign, *constraint)?;
                operands.push((*name, expr));
            }
        }
    }
    Ok(operands)
}

fn matches_symbol(token: Option<&Token<'_>>, symbol: AsmSymbol) -> bool {
    matches!(
        (token, symbol),
        (Some(Token::Comma), AsmSymbol::Comma)
            | (Some(Token::LParen), AsmSymbol::LParen)
            | (Some(Token::RParen), AsmSymbol::RParen)
            | (Some(Token::LBracket), AsmSymbol::LBracket)
            | (Some(Token::RBracket), AsmSymbol::RBracket)
            | (Some(Token::Star), AsmSymbol::Star)
            | (Some(Token::Plus), AsmSymbol::Plus)
    )
}

fn parse_immediate<'src>(
    context: &Context,
    parser: &mut Parser<'src, Token<'src>>,
    signed: bool,
    sign: i64,
    constraint: ImmediateConstraint,
) -> Result<ExprId, ()> {
    let value = match parser.peek() {
        Some(Token::DecNumber(number)) => number.parse::<i64>().map_err(|_| ())?,
        Some(Token::HexNumber(number)) => parse_hex(number)?,
        Some(Token::Ident(name)) => {
            if signed && sign < 0 {
                return Err(());
            }
            let sym = context.intern(name);
            let _ = parser.bump();
            return Ok(context.expr(ExprView::String(sym)));
        }
        _ => return Err(()),
    };
    let value = if signed {
        value.checked_mul(sign).ok_or(())?
    } else {
        value
    };
    let view = ExprView::Int(value);
    check_immediate(constraint, &view).map_err(|_| ())?;
    let _ = parser.bump();
    Ok(context.expr(view))
}

/// Render an instruction's assembly per `desc`, or `None` if an operand is
/// missing or holds a value the syntax cannot print.
pub fn print(
    desc: &InstrDesc,
    context: &Context,
    op: &OpHandle,
    _assignment: &RegAssignment,
) -> Option<String> {
    let mut out = String::new();
    for part in desc.print {
        match part {
            PrintPart::Text(text) => out.push_str(text),
            PrintPart::Register(name, print) => {
                let (_, index) = register_operand(op, name)?;
                out.push_str(&print(index, false)?)
            }
            PrintPart::Immediate(name) => match op.field_view(name)? {
                ExprView::Int(value) => out.push_str(&value.to_string()),
                ExprView::Bits(bits) => out.push_str(&bits.to_u64().to_string()),
                ExprView::String(symbol) => out.push_str(&context.resolve(symbol)),
                ExprView::Block(block) => match context.get_block(block).meta_view("name") {
                    Some(ExprView::String(label)) => out.push_str(&context.resolve(label)),
                    _ => {
                        out.push_str(".L");
                        out.push_str(&block.number().to_string());
                    }
                },
                _ => return None,
            },
            PrintPart::Str(name) => match op.field_view(name)? {
                ExprView::String(value) => out.push_str(&context.resolve(value)),
                _ => return None,
            },
        }
    }
    Some(out)
}

use std::error::Error;
use std::fmt::{self, Display};

use tir::builtin::ModuleOp;
use tir::expr::ExprView;
use tir::{Context, OpHandle, Operation};

use crate::backend::{
    AsmItem, DataRelocOp, LiteralOp, MachineInstruction, as_int_expr, as_string_expr,
    symbol_body_blocks,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AsmPrintError {
    MissingSymbolName,
    NoAssemblySyntax { op: &'static str },
    InvalidInstruction { op: &'static str },
    UnsupportedOp { op: &'static str },
}

impl Display for AsmPrintError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AsmPrintError::MissingSymbolName => write!(f, "asm symbol is missing name"),
            AsmPrintError::NoAssemblySyntax { op } => {
                write!(f, "'{op}' has no assembly syntax")
            }
            AsmPrintError::InvalidInstruction { op } => {
                write!(f, "assembly printer rejected '{op}'")
            }
            AsmPrintError::UnsupportedOp { op } => {
                write!(f, "cannot print '{op}' as assembly")
            }
        }
    }
}

impl Error for AsmPrintError {}

/// Renders lowered machine IR as this target's textual assembly. Stateless: an
/// instruction's syntax is a field of its [`crate::backend::InstrInfo`].
#[derive(Default)]
pub struct AsmPrinter;

impl AsmPrinter {
    pub fn new() -> Self {
        AsmPrinter
    }

    /// Render one instruction, or `None` if `op` is not a machine instruction.
    pub fn print_instruction(
        &self,
        context: &Context,
        op: &OpHandle,
    ) -> Result<Option<String>, AsmPrintError> {
        let Some(mi) = op.clone().as_interface::<dyn MachineInstruction>() else {
            return Ok(None);
        };
        if !op.operands().is_empty() || !op.results().is_empty() {
            return Err(AsmPrintError::InvalidInstruction {
                op: op.name().as_str(),
            });
        }
        let Some(desc) = mi.info().asm else {
            return Err(AsmPrintError::NoAssemblySyntax {
                op: op.name().as_str(),
            });
        };
        crate::backend::asm_desc::print(
            desc,
            context,
            op,
            &crate::backend::registers::RegAssignment::default(),
        )
        .map(Some)
        .ok_or(AsmPrintError::InvalidInstruction {
            op: op.name().as_str(),
        })
    }

    pub fn print_module(
        &self,
        context: &Context,
        module: &ModuleOp,
    ) -> Result<String, AsmPrintError> {
        let mut out = String::new();
        self.print_block(context, module.body(), &mut out)?;
        Ok(out)
    }

    fn print_block(
        &self,
        context: &Context,
        block: tir::BlockHandle,
        out: &mut String,
    ) -> Result<(), AsmPrintError> {
        for op_id in block.op_ids() {
            self.print_op_in(context, &context.get_op(op_id), out)?;
        }
        Ok(())
    }

    /// Print one operation of a module body. A driver emitting the module symbol
    /// by symbol calls this directly; [`AsmPrinter::print_module`] loops over it.
    pub fn print_op(
        &self,
        context: &Context,
        op: &OpHandle,
        out: &mut String,
    ) -> Result<(), AsmPrintError> {
        self.print_op_in(context, op, out)
    }

    fn print_op_in(
        &self,
        context: &Context,
        op: &OpHandle,
        out: &mut String,
    ) -> Result<(), AsmPrintError> {
        if let Some(global) = op.clone().as_op::<crate::builtin::GlobalOp>() {
            if global.is_external() {
                return Ok(());
            }
            return print_global(&global, out);
        }

        let item = crate::backend::asm_item(op);
        if matches!(item, AsmItem::Skip) {
            return Ok(());
        }

        if let AsmItem::Section(section) = item {
            let name = as_string_expr(context, op.field_view("name"))
                .unwrap_or_else(|| ".text".to_string());
            if name == ".text" {
                out.push_str(".text\n");
            } else {
                out.push_str(".section ");
                out.push_str(&name);
                out.push('\n');
            }
            self.print_block(context, section.body(), out)?;
            return Ok(());
        }

        if matches!(item, AsmItem::Symbol) {
            let is_func = op.clone().as_op::<crate::func::FuncOp>();
            if is_func.is_some() {
                out.push_str(".text\n");
            }
            let name = as_string_expr(
                context,
                op.field_view("sym_name").or_else(|| op.field_view("name")),
            )
            .ok_or(AsmPrintError::MissingSymbolName)?;
            let is_local = as_string_expr(context, op.field_view("binding")).as_deref()
                == Some("local")
                || is_func.as_ref().is_some_and(|f| {
                    crate::symbol_table::visibility_of(f) == crate::Visibility::Private
                });
            if !is_local {
                out.push_str(".global ");
                out.push_str(&name);
                out.push('\n');
            }
            if let Some(align) = as_int_expr(op.field_view("align"))
                && align > 1
            {
                out.push_str("\t.balign ");
                out.push_str(&align.to_string());
                out.push('\n');
            }
            out.push_str(&name);
            out.push_str(":\n");
            let blocks = symbol_body_blocks(context, op);
            for (index, &block_id) in blocks.iter().enumerate() {
                let block = context.get_block(block_id);
                if index > 0 {
                    match block.meta_view("name") {
                        Some(ExprView::String(label)) => out.push_str(&context.resolve(label)),
                        _ => {
                            out.push_str(".L");
                            out.push_str(&block_id.number().to_string());
                        }
                    }
                    out.push_str(":\n");
                }
                let omitted = blocks
                    .get(index + 1)
                    .and_then(|&next| crate::backend::fallthrough_branch(context, block_id, next));
                for op_id in block.op_ids() {
                    if Some(op_id) != omitted {
                        self.print_op_in(context, &context.get_op(op_id), out)?;
                    }
                }
            }
            return Ok(());
        }

        if matches!(item, AsmItem::Literal) {
            let kind = as_string_expr(context, op.field_view("kind")).ok_or(
                AsmPrintError::UnsupportedOp {
                    op: LiteralOp::name(),
                },
            )?;
            out.push_str("\t.");
            out.push_str(&kind);
            match kind.as_str() {
                "byte" | "half" | "word" | "dword" | "space" => {
                    let value = as_int_expr(op.field_view("value")).ok_or(
                        AsmPrintError::UnsupportedOp {
                            op: LiteralOp::name(),
                        },
                    )?;
                    out.push(' ');
                    out.push_str(&value.to_string());
                    out.push('\n');
                }
                _ => {
                    let value = as_string_expr(context, op.field_view("value")).ok_or(
                        AsmPrintError::UnsupportedOp {
                            op: LiteralOp::name(),
                        },
                    )?;
                    out.push_str(" \"");
                    out.push_str(&escape_asm_string(&value));
                    out.push_str("\"\n");
                }
            }
            return Ok(());
        }

        if matches!(item, AsmItem::DataReloc) {
            let unsupported = || AsmPrintError::UnsupportedOp {
                op: DataRelocOp::name(),
            };
            let symbol =
                as_string_expr(context, op.field_view("symbol")).ok_or_else(unsupported)?;
            let directive = match as_int_expr(op.field_view("width")) {
                Some(4) => "word",
                Some(8) => "quad",
                _ => return Err(unsupported()),
            };
            let addend = as_int_expr(op.field_view("addend")).ok_or_else(unsupported)?;
            out.push_str("\t.");
            out.push_str(directive);
            out.push(' ');
            out.push_str(&symbol);
            if addend > 0 {
                out.push('+');
                out.push_str(&addend.to_string());
            } else if addend < 0 {
                out.push_str(&addend.to_string());
            }
            out.push('\n');
            return Ok(());
        }

        if let Some(text) = self.print_instruction(context, op)? {
            out.push('\t');
            out.push_str(&text);
            out.push('\n');
            return Ok(());
        }

        Err(AsmPrintError::UnsupportedOp {
            op: op.name().as_str(),
        })
    }
}

fn print_global(global: &crate::builtin::GlobalOp, out: &mut String) -> Result<(), AsmPrintError> {
    let sym_name = global.sym_name();
    let align = global.align().unwrap_or(1);
    let is_local = crate::symbol_table::visibility_of(global) == crate::Visibility::Private;
    let is_bss = global.bytes().is_none() && global.size().is_some();
    let sec_name = global.section().unwrap_or_else(|| {
        if is_bss {
            ".bss".to_string()
        } else {
            ".data".to_string()
        }
    });
    if sec_name == ".text" {
        out.push_str(".text\n");
    } else {
        out.push_str(".section ");
        out.push_str(&sec_name);
        out.push('\n');
    }
    if !is_local {
        out.push_str(".global ");
        out.push_str(&sym_name);
        out.push('\n');
    }
    if align > 1 {
        out.push_str("\t.balign ");
        out.push_str(&align.to_string());
        out.push('\n');
    }
    out.push_str(&sym_name);
    out.push_str(":\n");
    if let Some(bytes) = global.bytes() {
        let mut relocs = global.relocations();
        relocs.sort_by_key(|&(off, _, _, _)| off);
        let mut cursor = 0usize;
        for (off, target_sym, addend, width) in relocs {
            let off_u = off as usize;
            while cursor < off_u && cursor < bytes.len() {
                out.push_str("\t.byte ");
                out.push_str(&bytes[cursor].to_string());
                out.push('\n');
                cursor += 1;
            }
            let directive = match width {
                4 => "word",
                8 => "quad",
                _ => {
                    return Err(AsmPrintError::UnsupportedOp {
                        op: DataRelocOp::name(),
                    });
                }
            };
            out.push_str("\t.");
            out.push_str(directive);
            out.push(' ');
            out.push_str(&target_sym);
            if addend > 0 {
                out.push('+');
                out.push_str(&addend.to_string());
            } else if addend < 0 {
                out.push_str(&addend.to_string());
            }
            out.push('\n');
            cursor = (off_u + width as usize).min(bytes.len());
        }
        while cursor < bytes.len() {
            out.push_str("\t.byte ");
            out.push_str(&bytes[cursor].to_string());
            out.push('\n');
            cursor += 1;
        }
    } else if let Some(sz) = global.size() {
        out.push_str("\t.space ");
        out.push_str(&sz.to_string());
        out.push('\n');
    }
    Ok(())
}

fn escape_asm_string(value: &str) -> String {
    let mut out = String::with_capacity(value.len());
    for c in value.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            c => out.push(c),
        }
    }
    out
}

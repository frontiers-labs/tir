//! PTX assembly front-end: parse real `.ptx` text into a TIR module and print a
//! module back as PTX. The shared flat assembler cannot represent PTX structure
//! (typed `.reg` declarations, `.visible .entry` kernels with `.param` lists,
//! predication `@%p`, labels), so this module handles that structure directly.
//!
//! Per-instruction operand syntax is driven entirely by the generated
//! [`asm_syntax`](crate::asm_syntax) table, so adding an instruction to the TMDL
//! definitions is enough to parse and print it — no code here changes.
//!
//! Kernel scaffolding (module directives, the `.entry` header/parameter list,
//! `.reg` declarations) is preserved verbatim as string attributes; the
//! instruction bodies are modeled as PTX dialect ops. Labels become `ptx.label`
//! ops; predication is carried as `pred`/`pred_not` attributes.

use std::collections::HashMap;

use tir::backend::asm_syntax::{AsmSyntaxPart, InstrSyntax};
use tir::backend::{SectionOp, SymbolEndOp, SymbolOp, decode_phys_view, phys_expr};
use tir::builtin::{ModuleEndOpBuilder, ModuleOp, ModuleOpBuilder};
use tir::{
    BlockHandle, Context, ExprId, ExprView, InsertionPoint, MetaEntry, NewOp, OpHandle, OpId,
    RegionHandle,
};

use super::{LabelOp, LabelOpBuilder};

// ---------------------------------------------------------------------------
// Tokenizer
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
    /// Identifier, directive (`.reg`), dotted mnemonic (`ld.param.u64`) or
    /// register (`rd0`); anything starting with a letter, `_`, `$` or `.`.
    Ident(String),
    /// A numeric literal, kept as raw text to round-trip its formatting.
    Num(String),
    Percent,
    Comma,
    LBrack,
    RBrack,
    LParen,
    RParen,
    LBrace,
    RBrace,
    Lt,
    Gt,
    Plus,
    Minus,
    Semi,
    Colon,
    At,
    Bang,
}

fn strip_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            i += 2;
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    out
}

fn is_ident_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' || c == '$' || c == '.'
}
fn is_ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '$' || c == '.'
}

fn lex(src: &str) -> Vec<Tok> {
    let chars: Vec<char> = src.chars().collect();
    let mut toks = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        // A numeric literal starts with a digit. A leading `+`/`-` is a separate
        // token (an offset separator or an immediate sign captured by the matcher),
        // so `[%rd+16]` tokenizes as `rd`, `+`, `16` rather than `rd`, `+16`.
        if c.is_ascii_digit() {
            let mut s = String::new();
            while i < chars.len()
                && (chars[i].is_ascii_alphanumeric() || chars[i] == '.' || chars[i] == 'x')
            {
                s.push(chars[i]);
                i += 1;
            }
            toks.push(Tok::Num(s));
            continue;
        }
        if is_ident_start(c) {
            let mut s = String::new();
            while i < chars.len() && is_ident_char(chars[i]) {
                s.push(chars[i]);
                i += 1;
            }
            toks.push(Tok::Ident(s));
            continue;
        }
        let tok = match c {
            '%' => Tok::Percent,
            ',' => Tok::Comma,
            '[' => Tok::LBrack,
            ']' => Tok::RBrack,
            '(' => Tok::LParen,
            ')' => Tok::RParen,
            '{' => Tok::LBrace,
            '}' => Tok::RBrace,
            '<' => Tok::Lt,
            '>' => Tok::Gt,
            '+' => Tok::Plus,
            '-' => Tok::Minus,
            ';' => Tok::Semi,
            ':' => Tok::Colon,
            '@' => Tok::At,
            '!' => Tok::Bang,
            _ => {
                i += 1;
                continue;
            }
        };
        toks.push(tok);
        i += 1;
    }
    toks
}

// ---------------------------------------------------------------------------
// Parsing
// ---------------------------------------------------------------------------

struct Kernel {
    name: String,
    header: String,
    regs: String,
    body: String,
}

fn split_kernels(src: &str) -> (String, Vec<Kernel>) {
    let chars: Vec<char> = src.chars().collect();
    let n = chars.len();
    let mut kernels = Vec::new();
    let mut preamble_end = n;
    let mut search = 0;

    // Locate each top-level `{ ... }` (a kernel body) and take the text before it
    // (back to the previous body or the preamble split) as the header.
    let mut prev_close = 0usize;
    while let Some(open) = find_top_level_brace(&chars, search) {
        let close = match match_brace(&chars, open) {
            Some(c) => c,
            None => break,
        };
        let header_region: String = chars[prev_close..open].iter().collect();
        // The header proper starts at its first linkage/entry directive.
        let hstart = header_start(&header_region);
        let header = header_region[hstart..].trim().to_string();
        if prev_close == 0 {
            preamble_end = hstart;
        }
        let name = kernel_name(&header);
        let body: String = chars[open + 1..close].iter().collect();
        let (regs, body) = split_regs(&body);
        kernels.push(Kernel {
            name,
            header,
            regs,
            body,
        });
        prev_close = close + 1;
        search = close + 1;
    }

    let preamble: String = chars[..preamble_end.min(n)].iter().collect();
    (preamble.trim_end().to_string(), kernels)
}

fn find_top_level_brace(chars: &[char], from: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (i, &c) in chars.iter().enumerate().skip(from) {
        match c {
            '{' if depth == 0 => return Some(i),
            '{' => depth += 1,
            '}' => depth -= 1,
            _ => {}
        }
    }
    None
}

fn match_brace(chars: &[char], open: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (i, &c) in chars.iter().enumerate().skip(open) {
        match c {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

fn header_start(region: &str) -> usize {
    for kw in [".visible", ".weak", ".extern", ".entry", ".func"] {
        if let Some(pos) = region.find(kw) {
            // Back up over an immediately-preceding linkage directive.
            return pos;
        }
    }
    0
}

fn kernel_name(header: &str) -> String {
    let toks = lex(header);
    let mut i = 0;
    while i < toks.len() {
        if matches!(&toks[i], Tok::Ident(s) if s == ".entry" || s == ".func") {
            i += 1;
            // Skip a `.func` return-parameter group `( ... )`.
            if matches!(toks.get(i), Some(Tok::LParen)) {
                let mut depth = 0;
                while i < toks.len() {
                    match toks[i] {
                        Tok::LParen => depth += 1,
                        Tok::RParen => {
                            depth -= 1;
                            i += 1;
                            if depth == 0 {
                                break;
                            }
                            continue;
                        }
                        _ => {}
                    }
                    i += 1;
                }
            }
            if let Some(Tok::Ident(name)) = toks.get(i) {
                return name.clone();
            }
        }
        i += 1;
    }
    "unknown".to_string()
}

fn split_regs(body: &str) -> (String, String) {
    let mut regs = String::new();
    let mut rest = String::new();
    for stmt in split_statements(body) {
        match stmt {
            Statement::Directive(text) => {
                regs.push('\t');
                regs.push_str(&text);
                regs.push('\n');
            }
            Statement::Label(name) => {
                rest.push_str(&format!("\0L{name}\n"));
            }
            Statement::Instruction(text) => {
                rest.push_str(&text);
                rest.push('\n');
            }
        }
    }
    (regs.trim_end().to_string(), rest)
}

enum Statement {
    Directive(String),
    Label(String),
    Instruction(String),
}

fn split_statements(body: &str) -> Vec<Statement> {
    let mut out = Vec::new();
    let mut cur = String::new();
    for c in body.chars() {
        match c {
            ';' => {
                let s = cur.trim().to_string();
                if !s.is_empty() {
                    if s.starts_with('.') {
                        out.push(Statement::Directive(format!("{s};")));
                    } else {
                        out.push(Statement::Instruction(format!("{s};")));
                    }
                }
                cur.clear();
            }
            ':' => {
                let s = cur.trim().to_string();
                if !s.is_empty()
                    && s.chars()
                        .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$')
                {
                    out.push(Statement::Label(s));
                    cur.clear();
                } else {
                    cur.push(c);
                }
            }
            _ => cur.push(c),
        }
    }
    out
}

/// A statement queued for op construction, produced by `split_regs`.
enum BodyItem {
    Label(String),
    Instruction(String),
}

fn body_items(rest: &str) -> Vec<BodyItem> {
    rest.lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| {
            if let Some(name) = l.strip_prefix("\0L") {
                BodyItem::Label(name.to_string())
            } else {
                BodyItem::Instruction(l.to_string())
            }
        })
        .collect()
}

fn split_reg(reg: &str) -> Option<(String, u16)> {
    let split = reg.find(|c: char| c.is_ascii_digit())?;
    let (bank, num) = reg.split_at(split);
    if bank.is_empty() || !bank.chars().all(|c| c.is_ascii_alphabetic()) {
        return None;
    }
    if !num.chars().all(|c| c.is_ascii_digit()) {
        return None;
    }
    Some((bank.to_string(), num.parse().ok()?))
}

fn tok_text(t: &Tok) -> &'static str {
    match t {
        Tok::Percent => "%",
        Tok::Comma => ", ",
        Tok::LBrack => "[",
        Tok::RBrack => "]",
        Tok::LBrace => "{",
        Tok::RBrace => "}",
        Tok::LParen => "(",
        Tok::RParen => ")",
        Tok::Plus => "+",
        Tok::Minus => "-",
        Tok::Lt => "<",
        Tok::Gt => ">",
        _ => "",
    }
}

fn capture_group(toks: &[Tok], start: usize) -> Option<(String, usize)> {
    let (open, close) = match toks.get(start)? {
        Tok::LBrace => (Tok::LBrace, Tok::RBrace),
        Tok::LBrack => (Tok::LBrack, Tok::RBrack),
        _ => return None,
    };
    let mut depth = 0i32;
    let mut out = String::new();
    for (i, t) in toks.iter().enumerate().skip(start) {
        if *t == open {
            depth += 1;
        } else if *t == close {
            depth -= 1;
        }
        match t {
            Tok::Ident(s) | Tok::Num(s) => out.push_str(s),
            other => out.push_str(tok_text(other)),
        }
        if depth == 0 {
            return Some((out, i + 1));
        }
    }
    None
}

fn match_syntax(
    context: &Context,
    syntax: &InstrSyntax,
    toks: &[Tok],
) -> Option<Vec<(&'static str, ExprId)>> {
    let mut pos = 0;
    let mut fields = Vec::new();
    for part in syntax.parts {
        match part {
            AsmSyntaxPart::Text(text) => {
                for expected in lex(text) {
                    if toks.get(pos) != Some(&expected) {
                        return None;
                    }
                    pos += 1;
                }
            }
            AsmSyntaxPart::Operand { name, class } => match class {
                // A register operand: the actual class is derived from the input
                // register's bank, so one operand-shape template serves all types.
                Some(_) => {
                    let Some(Tok::Ident(reg)) = toks.get(pos) else {
                        return None;
                    };
                    let (bank, index) = split_reg(reg)?;
                    let class = super::register_info().class(&bank.to_uppercase())?;
                    fields.push((*name, phys_expr(context, (class, index))));
                    pos += 1;
                }
                None => {
                    // An immediate/symbol/special-register/vector slot. A `{...}`
                    // register vector (tensor/texture) or `[...]` address group is
                    // captured verbatim; otherwise an optional `%` sigil or sign then
                    // a name or number.
                    let text = if matches!(toks.get(pos), Some(Tok::LBrace | Tok::LBrack)) {
                        let (rendered, next) = capture_group(toks, pos)?;
                        pos = next;
                        rendered
                    } else {
                        let mut text = String::new();
                        match toks.get(pos) {
                            Some(Tok::Percent) => {
                                text.push('%');
                                pos += 1;
                            }
                            Some(Tok::Minus) => {
                                text.push('-');
                                pos += 1;
                            }
                            _ => {}
                        }
                        match toks.get(pos) {
                            Some(Tok::Ident(s)) => text.push_str(s),
                            Some(Tok::Num(s)) => text.push_str(s),
                            _ => return None,
                        }
                        pos += 1;
                        text
                    };
                    let sym = context.intern(&text);
                    fields.push((*name, context.expr(ExprView::String(sym))));
                }
            },
        }
    }
    (pos == toks.len()).then_some(fields)
}

fn syntax_index() -> HashMap<String, Vec<&'static InstrSyntax>> {
    let mut map: HashMap<String, Vec<&'static InstrSyntax>> = HashMap::new();
    for entry in crate::ptx::asm_syntax() {
        if let Some(Tok::Ident(first)) = lex_first(entry) {
            map.entry(first).or_default().push(entry);
        }
    }
    map
}

fn lex_first(entry: &InstrSyntax) -> Option<Tok> {
    match entry.parts.first() {
        Some(AsmSyntaxPart::Text(t)) => lex(t).into_iter().next(),
        _ => None,
    }
}

type ParsedInstruction = (
    tir::NativeIdentity,
    Vec<(&'static str, ExprId)>,
    Vec<MetaEntry>,
);

fn parse_instruction(
    context: &Context,
    index: &HashMap<String, Vec<&'static InstrSyntax>>,
    line: &str,
) -> Result<ParsedInstruction, String> {
    let toks = lex(line);
    let mut cursor = 0;
    let mut pred: Option<(String, bool)> = None;

    // Optional predicate guard: `@%p1` or `@!%p1`.
    if toks.first() == Some(&Tok::At) {
        cursor = 1;
        let neg = toks.get(cursor) == Some(&Tok::Bang);
        if neg {
            cursor += 1;
        }
        if toks.get(cursor) != Some(&Tok::Percent) {
            return Err(format!("malformed predicate in `{line}`"));
        }
        cursor += 1;
        let Some(Tok::Ident(p)) = toks.get(cursor) else {
            return Err(format!("malformed predicate in `{line}`"));
        };
        pred = Some((format!("%{p}"), neg));
        cursor += 1;
    }

    let rest = &toks[cursor..];
    let Some(Tok::Ident(mnemonic)) = rest.first() else {
        return Err(format!("no mnemonic in `{line}`"));
    };
    let candidates = index
        .get(mnemonic)
        .ok_or_else(|| format!("unsupported PTX instruction `{line}`"))?;
    for syntax in candidates {
        if let Some(fields) = match_syntax(context, syntax, rest) {
            let mut meta = Vec::new();
            if let Some((p, neg)) = &pred {
                let psym = context.intern(p);
                meta.push(context.meta("pred", context.expr(ExprView::String(psym))));
                meta.push(context.meta("pred_not", context.expr(ExprView::Bool(*neg))));
            }
            return Ok(((syntax.kind)(), fields, meta));
        }
    }
    Err(format!("no matching form for `{line}`"))
}

fn str_expr(context: &Context, s: &str) -> ExprId {
    let sym = context.intern(s);
    context.expr(ExprView::String(sym))
}

/// Parse PTX assembly text into a module.
pub fn parse(context: &Context, text: &str) -> Result<ModuleOp, String> {
    let cleaned = strip_comments(text);
    let (preamble, kernels) = split_kernels(&cleaned);
    let index = syntax_index();

    let mod_region = RegionHandle::create(context);
    let mod_entry = BlockHandle::create(context, vec![]);
    mod_region.add_block(mod_entry.id());
    let module = ModuleOpBuilder::new(context)
        .region(mod_region.id())
        .build(InsertionPoint::Root);
    let module_body = module.body();

    let sec_region = RegionHandle::create(context);
    let sec_entry = BlockHandle::create(context, vec![]);
    sec_region.add_block(sec_entry.id());
    let section = tir::backend::SectionOpBuilder::new(context)
        .str(".text")
        .region(sec_region.id())
        .meta("ptx_preamble", str_expr(context, &preamble))
        .build(module_body.end());
    ModuleEndOpBuilder::new(context).build(module_body.end());

    let section_body = section.body();
    for kernel in kernels {
        let sym_region = RegionHandle::create(context);
        let sym_entry = BlockHandle::create(context, vec![]);
        sym_region.add_block(sym_entry.id());
        let symbol = tir::backend::SymbolOpBuilder::new(context)
            .str(&kernel.name)
            .region(sym_region.id())
            .meta("ptx_header", str_expr(context, &kernel.header))
            .meta("ptx_regs", str_expr(context, &kernel.regs))
            .build(section_body.end());
        let body = symbol.body();
        for item in body_items(&kernel.body) {
            match item {
                BodyItem::Label(name) => {
                    LabelOpBuilder::new(context).str(&name).build(body.end());
                }
                BodyItem::Instruction(line) => {
                    let (kind, fields, mut meta) = parse_instruction(context, &index, line.trim())?;
                    let mut operands = Vec::new();
                    if let Some(schema) = tir::registry::schema_for_kind(kind) {
                        let none = context.expr(ExprView::Option(None));
                        for port in schema.desc.operands {
                            if let Some((_, expr)) = fields.iter().find(|(k, _)| *k == port.name) {
                                operands.push(*expr);
                            } else {
                                operands.push(none);
                            }
                        }
                        for (k, expr) in &fields {
                            if !schema.desc.operands.iter().any(|p| p.name == *k) {
                                meta.push(context.meta(k, *expr));
                            }
                        }
                    } else {
                        for (k, expr) in &fields {
                            meta.push(context.meta(k, *expr));
                        }
                    }
                    let instance = NewOp::from_declaration(kind, operands, vec![], meta);
                    instance.insert(context, body.end());
                }
            }
        }
        tir::backend::SymbolEndOpBuilder::new(context).build(body.end());
    }

    Ok(module)
}

// ---------------------------------------------------------------------------
// Printing
// ---------------------------------------------------------------------------

fn field_str(op: &OpHandle, name: &str) -> Option<String> {
    match op.field_view(name)? {
        ExprView::String(s) => Some(op.context.resolve(s).to_owned()),
        _ => None,
    }
}

fn field_bool(op: &OpHandle, name: &str) -> bool {
    matches!(op.field_view(name), Some(ExprView::Bool(true)))
}

fn render_operand(op: &OpHandle, name: &str) -> Result<String, String> {
    let value = op
        .field_view(name)
        .ok_or_else(|| format!("op `{}` missing operand `{name}`", op.name()))?;
    if let Some((class, index)) = decode_phys_view(&op.context, &value) {
        return Ok(format!("{}{index}", class.name().to_ascii_lowercase()));
    }
    Ok(match value {
        ExprView::String(s) => op.context.resolve(s).to_owned(),
        ExprView::Int(i) => i.to_string(),
        ExprView::Bits(b) => b.to_u64().to_string(),
        other => format!("{other:?}"),
    })
}

fn print_instruction(op: &OpHandle, syntax: &InstrSyntax, out: &mut String) -> Result<(), String> {
    if !op.operands().is_empty() || !op.results().is_empty() {
        return Err(format!("op `{}` requires assembly form", op.name()));
    }
    out.push('\t');
    if let Some(pred) = field_str(op, "pred") {
        out.push('@');
        if field_bool(op, "pred_not") {
            out.push('!');
        }
        out.push_str(&pred);
        out.push(' ');
    }
    for part in syntax.parts {
        match part {
            AsmSyntaxPart::Text(text) => out.push_str(text),
            AsmSyntaxPart::Operand { name, .. } => out.push_str(&render_operand(op, name)?),
        }
    }
    out.push('\n');
    Ok(())
}

/// Print a module as PTX assembly text.
pub fn print(context: &Context, module: &ModuleOp) -> Result<String, String> {
    let by_op: HashMap<tir::NativeIdentity, &'static InstrSyntax> = crate::ptx::asm_syntax()
        .iter()
        .map(|s| ((s.kind)(), s))
        .collect();

    let mut out = String::new();
    for op_id in module.body().op_ids() {
        let op = context.get_op(op_id);
        if !op.is::<SectionOp>() {
            continue;
        }
        if let Some(preamble) = field_str(&op, "ptx_preamble")
            && !preamble.is_empty()
        {
            out.push_str(&preamble);
            out.push('\n');
        }
        for sym_id in region_ops(context, &op) {
            let sym = context.get_op(sym_id);
            if !sym.is::<SymbolOp>() {
                continue;
            }
            out.push('\n');
            if let Some(header) = field_str(&sym, "ptx_header") {
                out.push_str(&header);
                out.push('\n');
            }
            out.push_str("{\n");
            if let Some(regs) = field_str(&sym, "ptx_regs")
                && !regs.is_empty()
            {
                out.push_str(&regs);
                out.push_str("\n\n");
            }
            for body_id in region_ops(context, &sym) {
                let body_op = context.get_op(body_id);
                if body_op.is::<SymbolEndOp>() {
                    continue;
                }
                if body_op.is::<LabelOp>() {
                    let name = field_str(&body_op, "name").unwrap_or_default();
                    out.push('\n');
                    out.push_str(&name);
                    out.push_str(":\n");
                } else {
                    let kind = body_op.kind();
                    let syntax = by_op
                        .get(&kind)
                        .ok_or_else(|| format!("no syntax for op `{}`", body_op.name()))?;
                    print_instruction(&body_op, syntax, &mut out)?;
                }
            }
            out.push_str("}\n");
        }
    }
    Ok(out)
}

fn region_ops(context: &Context, op: &OpHandle) -> Vec<OpId> {
    let Some(region) = op.regions().first().copied() else {
        return Vec::new();
    };
    context
        .get_region(region)
        .iter()
        .next()
        .map(|block| block.op_ids())
        .unwrap_or_default()
}

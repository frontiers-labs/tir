//! Single-pass recursive-descent parser from an LLVM textual-IR token stream
//! into [`ast`]. Unrecognised top-level lines are skipped; each recognised
//! instruction is parsed into a typed node, and anything else on an instruction
//! line becomes [`ast::Inst::Unsupported`] so conversion can report precisely
//! what it cannot lower.

use crate::ast::*;
use crate::error::Error;
use crate::lexer::{Token, lex};

fn is_skip_keyword(s: &str) -> bool {
    matches!(
        s,
        "nsw"
            | "nuw"
            | "exact"
            | "disjoint"
            | "fast"
            | "volatile"
            | "inbounds"
            | "dso_local"
            | "dso_preemptable"
            | "local_unnamed_addr"
            | "unnamed_addr"
            | "internal"
            | "external"
            | "private"
            | "weak"
            | "weak_odr"
            | "linkonce"
            | "linkonce_odr"
            | "hidden"
            | "protected"
            | "noundef"
            | "signext"
            | "zeroext"
            | "inreg"
            | "nonnull"
            | "noalias"
            | "nocapture"
            | "readonly"
            | "readnone"
            | "returned"
            | "writeonly"
            | "fastcc"
            | "coldcc"
            | "tailcc"
    )
}

fn signed_abi_extension(s: &str) -> Option<bool> {
    match s {
        "signext" => Some(true),
        "zeroext" => Some(false),
        _ => None,
    }
}

fn binop_for(s: &str) -> Option<BinOp> {
    Some(match s {
        "add" => BinOp::Add,
        "sub" => BinOp::Sub,
        "mul" => BinOp::Mul,
        "and" => BinOp::And,
        "or" => BinOp::Or,
        "xor" => BinOp::Xor,
        "shl" => BinOp::Shl,
        "lshr" => BinOp::LShr,
        "ashr" => BinOp::AShr,
        "sdiv" => BinOp::SDiv,
        "udiv" => BinOp::UDiv,
        "srem" => BinOp::SRem,
        "urem" => BinOp::URem,
        "fadd" => BinOp::FAdd,
        "fsub" => BinOp::FSub,
        "fmul" => BinOp::FMul,
        "fdiv" => BinOp::FDiv,
        _ => return None,
    })
}

fn castop_for(s: &str) -> Option<CastOp> {
    Some(match s {
        "sext" => CastOp::SExt,
        "zext" => CastOp::ZExt,
        "trunc" => CastOp::Trunc,
        "ptrtoint" => CastOp::PtrToInt,
        "inttoptr" => CastOp::IntToPtr,
        "sitofp" => CastOp::SIToFP,
        "uitofp" => CastOp::UIToFP,
        "fptosi" => CastOp::FPToSI,
        "fptoui" => CastOp::FPToUI,
        "fpext" => CastOp::FPExt,
        "fptrunc" => CastOp::FPTrunc,
        _ => return None,
    })
}

pub fn parse_module(src: &str) -> Result<Module, Error> {
    let tokens = lex(src);
    let mut parser = Cursor::new(&tokens);
    parser.parse_module()
}

struct Cursor<'a, 'src> {
    tokens: &'a [Token<'src>],
    pos: usize,
    next_gep: usize,
}

impl<'a, 'src> Cursor<'a, 'src> {
    fn new(tokens: &'a [Token<'src>]) -> Self {
        Self {
            tokens,
            pos: 0,
            next_gep: 0,
        }
    }

    #[inline]
    fn peek(&self) -> Option<Token<'src>> {
        self.tokens.get(self.pos).copied()
    }

    #[inline]
    fn peek_at(&self, offset: usize) -> Option<Token<'src>> {
        self.tokens.get(self.pos + offset).copied()
    }

    #[inline]
    fn bump(&mut self) -> Option<Token<'src>> {
        let tok = self.tokens.get(self.pos).copied()?;
        self.pos += 1;
        Some(tok)
    }

    #[inline]
    fn eat(&mut self, expected: Token<'_>) -> bool {
        if self.peek() == Some(expected) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect(&mut self, expected: Token<'_>) -> Result<(), Error> {
        match self.bump() {
            Some(tok) if tok == expected => Ok(()),
            other => Err(Error::Parse(format!(
                "expected {expected:?}, found {other:?}"
            ))),
        }
    }

    fn skip_attrs(&mut self) {
        while let Some(Token::Ident(s)) = self.peek() {
            if is_skip_keyword(s) {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn skip_to_newline(&mut self) {
        while let Some(tok) = self.peek() {
            if tok == Token::Newline {
                self.pos += 1;
                break;
            }
            self.pos += 1;
        }
    }

    fn take_rest_of_line(&mut self) -> &'a [Token<'src>] {
        let start = self.pos;
        while let Some(tok) = self.peek() {
            if tok == Token::Newline {
                let end = self.pos;
                self.pos += 1;
                return &self.tokens[start..end];
            }
            self.pos += 1;
        }
        &self.tokens[start..self.pos]
    }

    fn skip_rest_of_inst_line(&mut self) {
        while let Some(tok) = self.peek() {
            if tok == Token::Newline || tok == Token::RBrace {
                break;
            }
            self.pos += 1;
        }
    }

    fn parse_module(&mut self) -> Result<Module, Error> {
        let mut module = Module {
            named_types: Vec::new(),
            globals: Vec::new(),
            declarations: Vec::new(),
            functions: Vec::new(),
        };
        while let Some(tok) = self.peek() {
            match tok {
                Token::Newline => {
                    self.pos += 1;
                }
                Token::Ident("define") => {
                    module.functions.push(self.parse_function()?);
                }
                Token::Local(name)
                    if self.peek_at(1) == Some(Token::Eq)
                        && self.peek_at(2) == Some(Token::Ident("type")) =>
                {
                    self.pos += 3;
                    let ty = self.parse_type()?;
                    module.named_types.push((name.to_string(), ty));
                    self.skip_to_newline();
                }
                Token::Global(name) if self.peek_at(1) == Some(Token::Eq) => {
                    self.pos += 2;
                    let line = self.take_rest_of_line();
                    module
                        .globals
                        .push(parse_global_tokens(name.to_string(), line)?);
                }
                Token::Ident("declare") => {
                    self.pos += 1;
                    let line = self.take_rest_of_line();
                    module.declarations.push(parse_declaration_tokens(line)?);
                }
                _ => {
                    self.skip_to_newline();
                }
            }
        }
        Ok(module)
    }

    fn parse_type(&mut self) -> Result<Type, Error> {
        let base = match self.bump() {
            Some(Token::IntTy(w)) => Type::Int(w),
            Some(Token::Local(n)) => Type::Named(n.to_string()),
            Some(Token::Ident("void")) => Type::Void,
            Some(Token::Ident("ptr")) => Type::Ptr(None),
            Some(Token::Ident("half")) => Type::Float(16),
            Some(Token::Ident("float")) => Type::Float(32),
            Some(Token::Ident("double")) => Type::Float(64),
            Some(Token::LBracket) => {
                let count = match self.bump() {
                    Some(Token::Int(n)) if n >= 0 => n as u64,
                    other => {
                        return Err(Error::Parse(format!(
                            "expected non-negative array length, found {other:?}"
                        )));
                    }
                };
                self.expect(Token::Ident("x"))?;
                let elem = self.parse_type()?;
                self.expect(Token::RBracket)?;
                Type::Array(count, Box::new(elem))
            }
            Some(Token::LBrace) => {
                let mut fields = Vec::new();
                if self.peek() != Some(Token::RBrace) {
                    loop {
                        fields.push(self.parse_type()?);
                        if !self.eat(Token::Comma) {
                            break;
                        }
                    }
                }
                self.expect(Token::RBrace)?;
                Type::Struct(fields)
            }
            other => {
                return Err(Error::Parse(format!("expected LLVM type, found {other:?}")));
            }
        };
        let mut ty = base;
        while self.eat(Token::Star) {
            ty = Type::Ptr(Some(Box::new(ty)));
        }
        Ok(ty)
    }

    fn parse_operand(&mut self, pending: &mut Vec<Inst>) -> Result<Operand, Error> {
        if self.peek() == Some(Token::Ident("getelementptr")) {
            return self.parse_inline_gep(pending);
        }
        self.parse_atom_operand()
    }

    fn parse_atom_operand(&mut self) -> Result<Operand, Error> {
        match self.bump() {
            Some(Token::Local(n)) => Ok(Operand::Ref(n.to_string())),
            Some(Token::Int(v)) => Ok(Operand::ConstInt(v)),
            Some(Token::Float(v)) => Ok(Operand::ConstFloat(v)),
            Some(Token::HexFloat(bits)) => Ok(Operand::ConstFloat(f64::from_bits(bits))),
            Some(Token::Ident("true")) => Ok(Operand::ConstInt(1)),
            Some(Token::Ident("false")) => Ok(Operand::ConstInt(0)),
            Some(Token::Global(n)) => Ok(Operand::Global(n.to_string())),
            Some(Token::Ident("null")) => Ok(Operand::Null),
            Some(Token::Ident("undef")) => Ok(Operand::Undef),
            other => Err(Error::Parse(format!("expected operand, found {other:?}"))),
        }
    }

    fn parse_inline_gep(&mut self, pending: &mut Vec<Inst>) -> Result<Operand, Error> {
        self.expect(Token::Ident("getelementptr"))?;
        self.skip_attrs();
        let delimited = self.eat(Token::LParen);
        let source = self.parse_type()?;
        self.expect(Token::Comma)?;
        let _base_ty = self.parse_type()?;
        let base = self.parse_operand(pending)?;
        let mut indices = Vec::new();
        while self.eat(Token::Comma) {
            let idx_ty = self.parse_type()?;
            let idx_val = self.parse_operand(pending)?;
            indices.push((idx_ty, idx_val));
        }
        if delimited {
            self.expect(Token::RParen)?;
            let name = format!("llvm.gep.{}", self.next_gep);
            self.next_gep += 1;
            pending.push(Inst::GetElementPtr {
                result: name.clone(),
                source,
                base,
                indices,
            });
            Ok(Operand::Ref(name))
        } else {
            Ok(Operand::GetElementPtr {
                source,
                base: Box::new(base),
                indices,
            })
        }
    }

    fn parse_target(&mut self) -> Result<String, Error> {
        match self.bump() {
            Some(Token::Local(n)) => Ok(n.to_string()),
            other => Err(Error::Parse(format!(
                "expected branch target, found {other:?}"
            ))),
        }
    }

    fn parse_label_dest(&mut self) -> Result<String, Error> {
        self.expect(Token::Ident("label"))?;
        self.parse_target()
    }

    fn parse_function(&mut self) -> Result<Function, Error> {
        self.expect(Token::Ident("define"))?;
        let mut signed_return_extension = None;
        while let Some(Token::Ident(s)) = self.peek() {
            if is_skip_keyword(s) {
                if signed_return_extension.is_none() {
                    signed_return_extension = signed_abi_extension(s);
                }
                self.pos += 1;
            } else {
                break;
            }
        }
        let ret = self.parse_type()?;
        let name = match self.bump() {
            Some(Token::Global(n)) => n.to_string(),
            other => {
                return Err(Error::Parse(format!(
                    "expected function name, found {other:?}"
                )));
            }
        };
        self.expect(Token::LParen)?;
        let mut params = Vec::new();
        if self.peek() != Some(Token::RParen) {
            loop {
                let ty = self.parse_type()?;
                let mut noundef = false;
                while let Some(Token::Ident(s)) = self.peek() {
                    if is_skip_keyword(s) {
                        if s == "noundef" {
                            noundef = true;
                        }
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
                let param_name = match self.bump() {
                    Some(Token::Local(n)) => n.to_string(),
                    other => {
                        return Err(Error::Parse(format!(
                            "expected parameter name, found {other:?}"
                        )));
                    }
                };
                params.push(Param {
                    name: param_name,
                    ty,
                    noundef,
                });
                if !self.eat(Token::Comma) {
                    break;
                }
            }
        }
        self.expect(Token::RParen)?;
        // Skip anything between signature and `{`: attribute groups, personality, etc.
        while let Some(tok) = self.peek() {
            if tok == Token::LBrace {
                break;
            }
            self.pos += 1;
        }
        self.expect(Token::LBrace)?;

        let mut blocks = vec![Block {
            label: None,
            insts: Vec::new(),
        }];
        let mut pending = Vec::new();
        while let Some(tok) = self.peek() {
            match tok {
                Token::Newline => {
                    self.pos += 1;
                }
                Token::RBrace => {
                    self.pos += 1;
                    return Ok(Function {
                        name,
                        ret,
                        signed_return_extension,
                        params,
                        blocks,
                    });
                }
                Token::Ident(s) if self.peek_at(1) == Some(Token::Colon) => {
                    self.pos += 2;
                    push_label(&mut blocks, s.to_string());
                    self.skip_rest_of_inst_line();
                }
                Token::Int(n) if self.peek_at(1) == Some(Token::Colon) => {
                    self.pos += 2;
                    push_label(&mut blocks, n.to_string());
                    self.skip_rest_of_inst_line();
                }
                _ => {
                    pending.clear();
                    let inst = self.parse_inst(&mut pending)?;
                    let cur = blocks.last_mut().expect("entry block");
                    cur.insts.append(&mut pending);
                    cur.insts.push(inst);
                    self.skip_rest_of_inst_line();
                }
            }
        }
        Err(Error::Parse(format!("unterminated function @{name}")))
    }

    fn parse_inst(&mut self, pending: &mut Vec<Inst>) -> Result<Inst, Error> {
        let result = if let Some(Token::Local(res)) = self.peek()
            && self.peek_at(1) == Some(Token::Eq)
        {
            self.pos += 2;
            Some(res.to_string())
        } else {
            None
        };

        let tail_marker = if self.eat(Token::Ident("tail")) {
            true
        } else {
            self.eat(Token::Ident("musttail"))
        };

        let Some(Token::Ident(opcode)) = self.bump() else {
            return Err(Error::Parse(format!(
                "expected instruction opcode near {:?}",
                self.peek()
            )));
        };

        if let Some(op) = binop_for(opcode) {
            if let Some(result) = result
                && !tail_marker
            {
                return self.parse_binary(result, op, pending);
            }
            return Ok(Inst::Unsupported(opcode.to_string()));
        }
        if let Some(op) = castop_for(opcode) {
            if let Some(result) = result
                && !tail_marker
            {
                return self.parse_cast(result, op, pending);
            }
            return Ok(Inst::Unsupported(opcode.to_string()));
        }

        match opcode {
            "fneg" => {
                let Some(result) = result else {
                    return Ok(Inst::Unsupported(opcode.to_string()));
                };
                let ty = self.parse_type()?;
                let value = self.parse_operand(pending)?;
                Ok(Inst::FNeg { result, ty, value })
            }
            "icmp" => {
                let Some(result) = result else {
                    return Ok(Inst::Unsupported(opcode.to_string()));
                };
                self.eat(Token::Ident("samesign"));
                let pred = match self.bump() {
                    Some(Token::Ident(p)) => p.to_string(),
                    other => {
                        return Err(Error::Parse(format!(
                            "expected icmp predicate, found {other:?}"
                        )));
                    }
                };
                let ty = self.parse_type()?;
                let lhs = self.parse_operand(pending)?;
                self.expect(Token::Comma)?;
                let rhs = self.parse_operand(pending)?;
                Ok(Inst::ICmp {
                    result,
                    pred,
                    ty,
                    lhs,
                    rhs,
                })
            }
            "fcmp" => {
                let Some(result) = result else {
                    return Ok(Inst::Unsupported(opcode.to_string()));
                };
                let pred = match self.bump() {
                    Some(Token::Ident(p)) => p.to_string(),
                    other => {
                        return Err(Error::Parse(format!(
                            "expected fcmp predicate, found {other:?}"
                        )));
                    }
                };
                let ty = self.parse_type()?;
                let lhs = self.parse_operand(pending)?;
                self.expect(Token::Comma)?;
                let rhs = self.parse_operand(pending)?;
                Ok(Inst::FCmp {
                    result,
                    pred,
                    ty,
                    lhs,
                    rhs,
                })
            }
            "alloca" => {
                let Some(result) = result else {
                    return Ok(Inst::Unsupported(opcode.to_string()));
                };
                self.skip_attrs();
                let ty = self.parse_type()?;
                let align = if self.peek() == Some(Token::Comma)
                    && self.peek_at(1) == Some(Token::Ident("align"))
                {
                    self.pos += 2;
                    match self.bump() {
                        Some(Token::Int(v)) if v >= 0 => Some(v as u64),
                        other => {
                            return Err(Error::Parse(format!(
                                "expected non-negative alignment, found {other:?}"
                            )));
                        }
                    }
                } else {
                    None
                };
                Ok(Inst::Alloca { result, ty, align })
            }
            "load" => {
                let Some(result) = result else {
                    return Ok(Inst::Unsupported(opcode.to_string()));
                };
                self.skip_attrs();
                let ty = self.parse_type()?;
                self.expect(Token::Comma)?;
                let _ptr_ty = self.parse_type()?;
                let ptr = self.parse_operand(pending)?;
                Ok(Inst::Load { result, ty, ptr })
            }
            "store" if result.is_none() && !tail_marker => {
                self.skip_attrs();
                let ty = self.parse_type()?;
                let value = self.parse_operand(pending)?;
                self.expect(Token::Comma)?;
                let _ptr_ty = self.parse_type()?;
                let ptr = self.parse_operand(pending)?;
                Ok(Inst::Store { ty, value, ptr })
            }
            "getelementptr" => {
                let Some(result) = result else {
                    return Ok(Inst::Unsupported(opcode.to_string()));
                };
                self.skip_attrs();
                let source = self.parse_type()?;
                self.expect(Token::Comma)?;
                let _base_ty = self.parse_type()?;
                let base = self.parse_operand(pending)?;
                let mut indices = Vec::new();
                while self.peek() == Some(Token::Comma) {
                    // Stop before trailing metadata / keywords that are not types.
                    let saved = self.pos;
                    self.pos += 1;
                    if let Ok(idx_ty) = self.parse_type()
                        && let Ok(idx_val) = self.parse_operand(pending)
                    {
                        indices.push((idx_ty, idx_val));
                    } else {
                        self.pos = saved;
                        break;
                    }
                }
                Ok(Inst::GetElementPtr {
                    result,
                    source,
                    base,
                    indices,
                })
            }
            "phi" => {
                let Some(result) = result else {
                    return Ok(Inst::Unsupported(opcode.to_string()));
                };
                let ty = self.parse_type()?;
                let mut incoming = Vec::new();
                loop {
                    self.expect(Token::LBracket)?;
                    let val = self.parse_operand(pending)?;
                    self.expect(Token::Comma)?;
                    let label = self.parse_target()?;
                    self.expect(Token::RBracket)?;
                    incoming.push((val, label));
                    if !self.eat(Token::Comma) {
                        break;
                    }
                }
                Ok(Inst::Phi {
                    result,
                    ty,
                    incoming,
                })
            }
            "select" => {
                let Some(result) = result else {
                    return Ok(Inst::Unsupported(opcode.to_string()));
                };
                self.skip_attrs();
                let _cond_ty = self.parse_type()?;
                let cond = self.parse_operand(pending)?;
                self.expect(Token::Comma)?;
                let ty = self.parse_type()?;
                let if_true = self.parse_operand(pending)?;
                self.expect(Token::Comma)?;
                let _false_ty = self.parse_type()?;
                let if_false = self.parse_operand(pending)?;
                Ok(Inst::Select {
                    result,
                    cond,
                    ty,
                    if_true,
                    if_false,
                })
            }
            "br" if result.is_none() && !tail_marker => {
                if self.eat(Token::Ident("label")) {
                    let dest = self.parse_target()?;
                    Ok(Inst::Br { dest })
                } else {
                    let _cond_ty = self.parse_type()?;
                    let cond = self.parse_operand(pending)?;
                    self.expect(Token::Comma)?;
                    let if_true = self.parse_label_dest()?;
                    self.expect(Token::Comma)?;
                    let if_false = self.parse_label_dest()?;
                    Ok(Inst::CondBr {
                        cond,
                        if_true,
                        if_false,
                    })
                }
            }
            "switch" if result.is_none() && !tail_marker => {
                let ty = self.parse_type()?;
                let value = self.parse_operand(pending)?;
                self.expect(Token::Comma)?;
                let default = self.parse_label_dest()?;
                self.expect(Token::LBracket)?;
                let mut cases = Vec::new();
                loop {
                    while self.eat(Token::Newline) {}
                    if self.eat(Token::RBracket) {
                        break;
                    }
                    let _case_ty = self.parse_type()?;
                    let case_val = match self.bump() {
                        Some(Token::Int(v)) => v,
                        Some(Token::Ident("true")) => 1,
                        Some(Token::Ident("false")) => 0,
                        other => {
                            return Err(Error::Parse(format!(
                                "expected switch case value, found {other:?}"
                            )));
                        }
                    };
                    self.expect(Token::Comma)?;
                    let dest = self.parse_label_dest()?;
                    cases.push((case_val, dest));
                }
                Ok(Inst::Switch {
                    ty,
                    value,
                    default,
                    cases,
                })
            }
            "ret" if result.is_none() && !tail_marker => {
                if self.eat(Token::Ident("void")) {
                    Ok(Inst::Ret { value: None })
                } else {
                    let ty = self.parse_type()?;
                    let op = self.parse_operand(pending)?;
                    Ok(Inst::Ret {
                        value: Some((ty, op)),
                    })
                }
            }
            "call" => {
                self.skip_attrs();
                let ret = self.parse_type()?;
                // Skip optional function pointer signature / attributes before callee.
                while let Some(tok) = self.peek() {
                    if matches!(tok, Token::Global(_) | Token::Local(_)) {
                        break;
                    }
                    if tok == Token::Newline || tok == Token::RBrace {
                        return Err(Error::Parse("missing call callee".into()));
                    }
                    self.pos += 1;
                }
                let callee = match self.bump() {
                    Some(Token::Global(n)) => Operand::Global(n.to_string()),
                    Some(Token::Local(n)) => Operand::Ref(n.to_string()),
                    other => {
                        return Err(Error::Parse(format!(
                            "expected call callee, found {other:?}"
                        )));
                    }
                };
                self.expect(Token::LParen)?;
                let mut args = Vec::new();
                if self.peek() != Some(Token::RParen) {
                    loop {
                        let arg_ty = self.parse_type()?;
                        let mut signed_extension = None;
                        while let Some(Token::Ident(s)) = self.peek() {
                            if is_skip_keyword(s) {
                                if signed_extension.is_none() {
                                    signed_extension = signed_abi_extension(s);
                                }
                                self.pos += 1;
                            } else if s == "align" {
                                self.pos += 1;
                                let _ = self.bump();
                            } else {
                                break;
                            }
                        }
                        let value = self.parse_operand(pending)?;
                        args.push(CallArgument {
                            ty: arg_ty,
                            value,
                            signed_extension,
                        });
                        if !self.eat(Token::Comma) {
                            break;
                        }
                    }
                }
                self.expect(Token::RParen)?;
                Ok(Inst::Call {
                    result,
                    ret,
                    callee,
                    args,
                })
            }
            _ => Ok(Inst::Unsupported(opcode.to_string())),
        }
    }

    fn parse_binary(
        &mut self,
        result: String,
        mut op: BinOp,
        pending: &mut Vec<Inst>,
    ) -> Result<Inst, Error> {
        let mut no_signed_wrap = false;
        let mut no_unsigned_wrap = false;
        while let Some(Token::Ident(s)) = self.peek() {
            if is_skip_keyword(s) {
                match s {
                    "nsw" => no_signed_wrap = true,
                    "nuw" => no_unsigned_wrap = true,
                    // Disjoint inputs have no carries; overlapping bits produce LLVM poison.
                    "disjoint" if matches!(op, BinOp::Or) => op = BinOp::Add,
                    _ => {}
                }
                self.pos += 1;
            } else {
                break;
            }
        }
        let ty = self.parse_type()?;
        let lhs = self.parse_operand(pending)?;
        self.expect(Token::Comma)?;
        let rhs = self.parse_operand(pending)?;
        Ok(Inst::Binary {
            result,
            op,
            no_signed_wrap,
            no_unsigned_wrap,
            ty,
            lhs,
            rhs,
        })
    }

    fn parse_cast(
        &mut self,
        result: String,
        op: CastOp,
        pending: &mut Vec<Inst>,
    ) -> Result<Inst, Error> {
        let non_negative = self.eat(Token::Ident("nneg"));
        self.skip_attrs();
        let from = self.parse_type()?;
        let value = self.parse_operand(pending)?;
        self.expect(Token::Ident("to"))?;
        let to = self.parse_type()?;
        Ok(Inst::Cast {
            result,
            op,
            non_negative,
            from,
            value,
            to,
        })
    }
}

fn push_label(blocks: &mut Vec<Block>, label: String) {
    let entry_empty = blocks.len() == 1 && blocks[0].label.is_none() && blocks[0].insts.is_empty();
    if entry_empty {
        blocks[0].label = Some(label);
    } else {
        blocks.push(Block {
            label: Some(label),
            insts: Vec::new(),
        });
    }
}

fn parse_type_tokens(tokens: &[Token<'_>]) -> Result<Type, Error> {
    let (ty, consumed) = type_prefix(tokens)?;
    if consumed == tokens.len() {
        Ok(ty)
    } else {
        Err(Error::Parse("invalid type".into()))
    }
}

fn type_prefix(tokens: &[Token<'_>]) -> Result<(Type, usize), Error> {
    let mut cursor = Cursor::new(tokens);
    let ty = cursor.parse_type()?;
    Ok((ty, cursor.pos))
}

fn parse_declaration_tokens(tokens: &[Token<'_>]) -> Result<Declaration, Error> {
    let symbol = tokens
        .iter()
        .position(|token| matches!(token, Token::Global(_)))
        .ok_or_else(|| Error::Parse("invalid declaration".into()))?;
    let (name, after_symbol) = match &tokens[symbol..] {
        [Token::Global(name), Token::LParen, rest @ ..] => ((*name).to_string(), rest),
        _ => return Err(Error::Parse("invalid declaration".into())),
    };
    let ret = (0..symbol)
        .rev()
        .find_map(|start| parse_type_tokens(&tokens[start..symbol]).ok())
        .ok_or_else(|| Error::Parse("invalid declaration return type".into()))?;
    let mut depth = 0;
    let close = after_symbol
        .iter()
        .position(|token| match token {
            Token::LParen | Token::LBracket | Token::LBrace => {
                depth += 1;
                false
            }
            Token::RParen if depth == 0 => true,
            Token::RParen | Token::RBracket | Token::RBrace => {
                depth -= 1;
                false
            }
            _ => false,
        })
        .ok_or_else(|| Error::Parse("unterminated declaration".into()))?;
    let mut variadic = false;
    let mut params = Vec::new();
    for parameter in split_token_commas(&after_symbol[..close]) {
        if matches!(parameter, [Token::Ident("...")]) {
            variadic = true;
        } else if !parameter.is_empty() {
            let (ty, _) = type_prefix(parameter)?;
            params.push(ty);
        }
    }
    Ok(Declaration {
        name,
        ret,
        params,
        variadic,
    })
}

fn parse_global_tokens(name: String, tokens: &[Token<'_>]) -> Result<Global, Error> {
    let marker = tokens
        .iter()
        .position(|token| matches!(token, Token::Ident("global" | "constant")))
        .ok_or_else(|| Error::Parse(format!("unsupported global: @{name}")))?;
    let private = tokens[..marker]
        .iter()
        .any(|token| matches!(token, Token::Ident("private" | "internal")));
    let constant = matches!(tokens[marker], Token::Ident("constant"));
    let external = tokens[..marker]
        .iter()
        .any(|token| matches!(token, Token::Ident("external")));
    let definition = &tokens[marker + 1..];
    let (ty, type_len) = type_prefix(definition)
        .map_err(|_| Error::Parse(format!("invalid global type: @{name}")))?;
    if has_wide_integer(&ty) {
        return Err(Error::Parse(format!(
            "unsupported integer global type: {ty:?}"
        )));
    }
    let align = tokens
        .windows(2)
        .rev()
        .find_map(|pair| match pair {
            [Token::Ident("align"), Token::Int(value)] if *value >= 0 => Some(*value as u64),
            _ => None,
        })
        .unwrap_or(1);
    let initializer_tokens = &definition[type_len..];
    let initializer_tokens = &initializer_tokens
        [..first_top_level_comma(initializer_tokens).unwrap_or(initializer_tokens.len())];
    let initializer = parse_global_initializer(initializer_tokens, &ty, external)?;
    Ok(Global {
        name,
        ty,
        initializer,
        align,
        private,
        constant,
    })
}

fn parse_global_initializer(
    tokens: &[Token<'_>],
    ty: &Type,
    external: bool,
) -> Result<GlobalInitializer, Error> {
    if external {
        return Ok(GlobalInitializer::External);
    }
    match tokens {
        [Token::Ident("zeroinitializer")] => Ok(GlobalInitializer::Zero),
        [Token::Ident("null")] => Ok(GlobalInitializer::Null),
        [Token::CString(text)] => Ok(GlobalInitializer::CString(decode_c_string(text)?)),
        [Token::Int(value)] => Ok(GlobalInitializer::Integer(*value)),
        [Token::Float(value)] if *value == 0.0 && !value.is_sign_negative() => {
            Ok(GlobalInitializer::Zero)
        }
        _ if tokens.iter().any(|token| matches!(token, Token::Global(_))) => {
            parse_symbol_initializer(tokens, ty)
        }
        [Token::LBracket, inner @ .., Token::RBracket] => Ok(GlobalInitializer::Bytes(
            parse_integer_array_tokens(inner, ty)?,
        )),
        _ => Err(Error::Parse("unsupported global initializer".into())),
    }
}

fn has_wide_integer(ty: &Type) -> bool {
    match ty {
        Type::Int(width) => *width > 64,
        Type::Array(_, element) => has_wide_integer(element),
        Type::Struct(fields) => fields.iter().any(has_wide_integer),
        _ => false,
    }
}

fn parse_symbol_initializer(tokens: &[Token<'_>], ty: &Type) -> Result<GlobalInitializer, Error> {
    let entries = match tokens {
        [Token::LBracket, inner @ .., Token::RBracket] => split_token_commas(inner),
        _ => vec![tokens],
    };
    let relative = entries.iter().any(|entry| {
        entry
            .iter()
            .any(|token| matches!(token, Token::Ident("trunc")))
    });
    if relative {
        if !matches!(ty, Type::Array(_, element) if **element == Type::Int(32)) {
            return Err(Error::Parse(
                "symbol differences require an i32 array".into(),
            ));
        }
        let differences = entries
            .into_iter()
            .map(|entry| {
                if let [
                    Token::IntTy(32),
                    Token::Ident("trunc"),
                    Token::LParen,
                    Token::IntTy(64),
                    Token::Ident("sub"),
                    Token::LParen,
                    Token::IntTy(64),
                    Token::Ident("ptrtoint"),
                    Token::LParen,
                    Token::Ident("ptr"),
                    Token::Global(symbol),
                    Token::Ident("to"),
                    Token::IntTy(64),
                    Token::RParen,
                    Token::Comma,
                    Token::IntTy(64),
                    Token::Ident("ptrtoint"),
                    Token::LParen,
                    Token::Ident("ptr"),
                    Token::Global(base),
                    Token::Ident("to"),
                    Token::IntTy(64),
                    Token::RParen,
                    Token::RParen,
                    Token::Ident("to"),
                    Token::IntTy(32),
                    Token::RParen,
                ] = entry
                {
                    Ok(SymbolDifference {
                        symbol: (*symbol).to_string(),
                        base: (*base).to_string(),
                    })
                } else {
                    Err(Error::Parse(
                        "unsupported symbolic global initializer".into(),
                    ))
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        return Ok(GlobalInitializer::SymbolDifferences(differences));
    }
    entries
        .into_iter()
        .map(|entry| match entry {
            [Token::Ident("ptr"), Token::Global(symbol)] => Ok((*symbol).to_string()),
            _ => Err(Error::Parse(
                "unsupported symbolic global initializer".into(),
            )),
        })
        .collect::<Result<Vec<_>, _>>()
        .map(GlobalInitializer::Symbols)
}

fn parse_integer_array_tokens(tokens: &[Token<'_>], ty: &Type) -> Result<Vec<u8>, Error> {
    let Type::Array(_, element) = ty else {
        return Err(Error::Parse("array initializer has non-array type".into()));
    };
    let Type::Int(width) = element.as_ref() else {
        return Err(Error::Parse(
            "unsupported aggregate global initializer".into(),
        ));
    };
    let bytes_per_element = width.div_ceil(8) as usize;
    let mut bytes = Vec::new();
    for item in split_token_commas(tokens) {
        let value = item
            .iter()
            .find_map(|token| match token {
                Token::Int(value) => Some(*value),
                _ => None,
            })
            .ok_or_else(|| Error::Parse("invalid integer initializer".into()))?;
        bytes.extend_from_slice(&value.to_le_bytes()[..bytes_per_element]);
    }
    Ok(bytes)
}

fn split_token_commas<'a, 'src>(tokens: &'a [Token<'src>]) -> Vec<&'a [Token<'src>]> {
    let mut depth = 0i32;
    let mut start = 0;
    let mut parts = Vec::new();
    for (index, token) in tokens.iter().enumerate() {
        match token {
            Token::LBracket | Token::LBrace | Token::LParen => depth += 1,
            Token::RBracket | Token::RBrace | Token::RParen => depth -= 1,
            Token::Comma if depth == 0 => {
                parts.push(&tokens[start..index]);
                start = index + 1;
            }
            _ => {}
        }
    }
    parts.push(&tokens[start..]);
    parts
}

fn first_top_level_comma(tokens: &[Token<'_>]) -> Option<usize> {
    let mut depth = 0i32;
    tokens.iter().position(|token| match token {
        Token::LBracket | Token::LBrace | Token::LParen => {
            depth += 1;
            false
        }
        Token::RBracket | Token::RBrace | Token::RParen => {
            depth -= 1;
            false
        }
        Token::Comma => depth == 0,
        _ => false,
    })
}

fn decode_c_string(text: &str) -> Result<Vec<u8>, Error> {
    let mut bytes = Vec::new();
    let mut chars = text.as_bytes().iter().copied();
    while let Some(byte) = chars.next() {
        if byte != b'\\' {
            bytes.push(byte);
            continue;
        }
        let hi = chars
            .next()
            .ok_or_else(|| Error::Parse("truncated string escape".into()))?;
        let lo = chars
            .next()
            .ok_or_else(|| Error::Parse("truncated string escape".into()))?;
        let digits = [hi, lo];
        let value = std::str::from_utf8(&digits)
            .ok()
            .and_then(|digits| u8::from_str_radix(digits, 16).ok())
            .ok_or_else(|| Error::Parse("invalid string escape".into()))?;
        bytes.push(value);
    }
    Ok(bytes)
}

//! Graphlog language frontend, CIC typechecker/NbE, and Oatlog-style optimizer.
//!
//! Parses `.glog` syntax into a zero-copy flat-arena AST (matching CDSL's frontend
//! shape), type-checks and normalizes CIC definitions via NbE, optimizes relational
//! rewrite rulesets (FD chasing, invariant permutations, index selection, prefix-shared
//! query trie planning), and emits portable [`graphlog_core::Program`] VM bitcode.

pub mod ast;
pub mod check;
pub mod core;
pub mod elaborate;
pub mod error;
pub mod lexer;
pub mod lower;
pub mod nbe;
pub mod optimize;
pub mod parser;
pub mod stdlib;
pub mod syntax;

use std::path::Path;

pub use check::Signature;
pub use error::Error;
pub use optimize::OptStats;

/// A type-checked and NbE-normalized Graphlog program.
#[derive(Clone, Debug)]
pub struct CheckedProgram {
    /// Checked CIC signature, normalized values, traits, and impls.
    pub signature: Signature,
}

impl CheckedProgram {
    /// Elaborates and type-checks a `.glog` file (loading submodules).
    pub fn from_file(path: &Path) -> Result<Self, Error> {
        let (interner, decls, _) = elaborate::elaborate_file(path)?;
        let signature = check::check_program(interner, decls)?;
        Ok(Self { signature })
    }

    /// Elaborates and type-checks standalone `.glog` source text.
    pub fn from_source(source: &str) -> Result<Self, Error> {
        let (interner, decls) = elaborate::elaborate_source(source, "stdin.glog")?;
        let signature = check::check_program(interner, decls)?;
        Ok(Self { signature })
    }

    /// Elaborates and type-checks a pre-parsed zero-copy [`ast::Ast`].
    pub fn from_ast(ast: &ast::Ast<'_>) -> Result<Self, Error> {
        let (interner, decls) = elaborate::elaborate_ast(ast)?;
        let signature = check::check_program(interner, decls)?;
        Ok(Self { signature })
    }

    /// Lowers and optimizes pass entry function `entry_fn` into a portable [`graphlog_core::Program`].
    pub fn compile_program(
        &self,
        entry_fn: &str,
    ) -> Result<(graphlog_core::Program, OptStats), Error> {
        let lowered = lower::lower_pass(&self.signature, entry_fn)?;
        optimize::optimize_program(&lowered)
    }

    /// Compiles `entry_fn` directly to serialized `GLOG` v1 binary bitcode bytes.
    pub fn compile_bitcode(&self, entry_fn: &str) -> Result<Vec<u8>, Error> {
        let (prog, _) = self.compile_program(entry_fn)?;
        Ok(prog.to_bytes())
    }

    /// Renders a concise summary of checked declarations.
    pub fn render_typed(&self) -> String {
        let mut out = String::new();
        for d in &self.signature.decl_order {
            match d {
                core::Decl::Ind(i) => {
                    out.push_str(&format!(
                        "enum {}\n",
                        self.signature.interner.resolve(i.iname)
                    ));
                }
                core::Decl::Record(r) => {
                    out.push_str(&format!(
                        "type {}\n",
                        self.signature.interner.resolve(r.name)
                    ));
                }
                core::Decl::OpaqueType(n, _, _) => {
                    out.push_str(&format!("type {};\n", self.signature.interner.resolve(*n)));
                }
                core::Decl::Trait(t) => {
                    out.push_str(&format!(
                        "trait {}\n",
                        self.signature.interner.resolve(t.name)
                    ));
                }
                core::Decl::Impl(imp) => {
                    out.push_str(&format!(
                        "impl {}\n",
                        self.signature.interner.resolve(imp.trait_name)
                    ));
                }
                core::Decl::Def(n, _, _) => {
                    out.push_str(&format!("def {}\n", self.signature.interner.resolve(*n)));
                }
                core::Decl::Axiom(n, _) => {
                    out.push_str(&format!("axiom {}\n", self.signature.interner.resolve(*n)));
                }
            }
        }
        out
    }
}

/// Compiles a `.glog` file through the lexer, parser, elaborator, and CIC typechecker.
pub fn compile_file(file: &Path) -> Result<CheckedProgram, Error> {
    CheckedProgram::from_file(file)
}

/// Compiles standalone `.glog` source through the lexer, parser, elaborator, and CIC typechecker.
pub fn compile_source(source: &str) -> Result<CheckedProgram, Error> {
    CheckedProgram::from_source(source)
}

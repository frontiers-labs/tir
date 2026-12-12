//! Graphlog language frontend, CIC typechecker/NbE, and Oatlog-style optimizer.
//!
//! Parses `.glog` syntax into a zero-copy flat-arena AST (matching CDSL's frontend
//! shape), type-checks and normalizes CIC definitions via NbE, optimizes relational
//! rewrite rulesets (FD chasing, invariant permutations, index selection, prefix-shared
//! query trie planning), and emits portable [`graphlog_core::Program`] VM bitcode.

pub mod ast;
pub mod build_script;
pub mod check;
mod compiler_sources;
pub mod core;
pub mod elaborate;
pub mod emit_rust;
pub mod error;
pub mod lexer;
pub mod lower;
pub mod nbe;
pub mod optimize;
pub mod parser;
pub mod stdlib;
pub mod syntax;

use std::path::Path;

pub use build_script::{OutputKind, compile, compile_with_packages, resolve_workspace_package};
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

    /// Elaborates and type-checks a `.glog` file with explicit external package roots.
    pub fn from_file_with_packages(
        path: &Path,
        packages: &[(String, std::path::PathBuf)],
    ) -> Result<Self, Error> {
        let (interner, decls, _) = elaborate::elaborate_file_with_packages(path, packages)?;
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

    /// Evaluates `Emit<Rust>::emit_inst` on a global definition by qualified name.
    pub fn emit_def_rust_expr(&self, def_name: &str) -> Result<String, Error> {
        emit_rust::emit_def_rust_expr(self, def_name)
    }

    /// Lists global definitions whose return type resolves to `target_type`.
    pub fn defs_of_type(&self, target_type: &str, module_prefix: Option<&str>) -> Vec<String> {
        emit_rust::defs_of_type(self, target_type, module_prefix)
    }

    /// Compiles `entry_fn` to `GLOG` v1 bitcode written to `out_dir/<stem>.glog.bc`
    /// and writes the Rust wrapper module `out_dir/<stem>.rs`.
    pub fn emit_pass_bitcode(
        &self,
        entry_fn: &str,
        out_dir: &Path,
        stem: &str,
    ) -> Result<(), Error> {
        let rs = emit_rust::emit_pass_bitcode(self, entry_fn, out_dir, stem)?;
        let rs_path = out_dir.join(format!("{stem}.rs"));
        std::fs::write(&rs_path, rs)
            .map_err(|e| Error(format!("failed to write `{}`: {e}", rs_path.display())))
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
                core::Decl::Axiom(n, _, _) => {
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

/// Compiles a `.glog` file with explicit external package roots.
pub fn compile_file_with_packages(
    file: &Path,
    packages: &[(String, std::path::PathBuf)],
) -> Result<CheckedProgram, Error> {
    CheckedProgram::from_file_with_packages(file, packages)
}

/// Compiles standalone `.glog` source through the lexer, parser, elaborator, and CIC typechecker.
pub fn compile_source(source: &str) -> Result<CheckedProgram, Error> {
    CheckedProgram::from_source(source)
}

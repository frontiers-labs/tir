use std::error::Error;
use std::io::{self, BufRead, IsTerminal, Write};
use std::path::PathBuf;
use std::time::Instant;

use clap::Args;
use graphlog_core::{ExternRegistry, vm};
use tir::Context;

#[derive(Args)]
#[command(
    after_help = "Write a Graphlog (`.glog`) file defining relations, rules, and a `pub fn run() -> Pass<()>` entry function. REPL declarations accumulate and run the selected entry function when present."
)]
pub struct ToolArgs {
    /// Input TIR file
    input: PathBuf,
    /// Graphlog file to execute; omit to read Graphlog declarations interactively
    rules: Option<PathBuf>,
    /// Named Graphlog pass entry function to run
    #[arg(long, default_value = "run")]
    entry: String,
}

pub fn run(args: ToolArgs) -> Result<(), Box<dyn Error>> {
    let input = std::fs::read_to_string(&args.input)
        .map_err(|err| format!("{}: {err}", args.input.display()))?;
    let context = Context::with_default_dialects();
    context
        .registry_mut()
        .register_dialect::<tir_gpu::spirv::SpirvDialect>();
    crate::common::parse_tir(&context, &input)
        .map_err(|err| format!("{}: {err}", args.input.display()))?;
    if let Some(path) = args.rules {
        let checked = graphlog_lang::compile_file(&path)
            .map_err(|err| format!("{}: {err}", path.display()))?;
        execute(&checked, &args.entry, false)
            .map_err(|err| format!("{}: {err}", path.display()))?;
    } else {
        repl(&args.entry)?;
    }
    Ok(())
}

fn execute(
    checked: &graphlog_lang::CheckedProgram,
    entry: &str,
    allow_missing: bool,
) -> Result<(), Box<dyn Error>> {
    let start = Instant::now();
    let (program, _) = match checked.compile_program(entry) {
        Ok(compiled) => compiled,
        Err(_) if allow_missing => return Ok(()),
        Err(err) => return Err(format!("Graphlog entry `{entry}`: {err}").into()),
    };
    let compilation = start.elapsed();
    let start = Instant::now();
    let externs = ExternRegistry::new();
    let mut db = vm::instantiate(&program, &externs)?;
    vm::execute(&mut db, &program, &[])?;
    eprintln!(
        "graphlog: compile={:.6}s exec={:.6}s",
        compilation.as_secs_f64(),
        start.elapsed().as_secs_f64()
    );
    Ok(())
}

fn repl(entry: &str) -> Result<(), Box<dyn Error>> {
    let stdin = io::stdin();
    let interactive = stdin.is_terminal();
    let mut input = stdin.lock();
    let mut accepted = String::new();
    let mut pending = String::new();
    let mut depth: i32 = 0;
    let mut line = String::new();
    loop {
        if interactive && pending.is_empty() {
            print!("graphlog> ");
            io::stdout().flush()?;
        }
        line.clear();
        if input.read_line(&mut line)? == 0 {
            return Ok(());
        }
        if pending.is_empty() && line.trim().is_empty() {
            continue;
        }
        for ch in line.chars() {
            match ch {
                '{' | '(' | '[' => depth += 1,
                '}' | ')' | ']' => depth -= 1,
                _ => {}
            }
        }
        pending.push_str(&line);
        if depth > 0 {
            continue;
        }
        depth = 0;
        let revision = format!("{accepted}{pending}");
        pending.clear();
        match graphlog_lang::compile_source(&revision) {
            Ok(checked) => {
                execute(&checked, entry, true)?;
                accepted = revision;
            }
            Err(err) => eprintln!("{err}"),
        }
    }
}

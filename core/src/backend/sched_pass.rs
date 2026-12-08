//! Pure Graphlog instruction scheduling pass (`core/defs/passes/insn_sched.glog`).
//!
//! [`InstructionSchedulePass`] implements only [`Pass::schedule`], returning
//! compiled `insn_sched.glog` bitcode plus static TMDL `MachineModel` seed rows.
//! It never accepts or inspects a [`crate::Context`].

use crate::backend::TargetMachine;
use crate::backend::sched::InstrSchedClass;
use crate::{CompiledPass, OpId, Pass, PassError, SeedRow, SeedVal};

#[allow(dead_code)]
mod generated {
    include!(concat!(env!("OUT_DIR"), "/insn_sched.rs"));
}

/// Phase in which [`InstructionSchedulePass`] runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SchedMode {
    /// Before register allocation over SSA machine IR: hides latency while
    /// penalizing live-range span weighted against TMDL register-file size.
    PreRa,
    /// After physical register materialization: hides latency, models TMDL
    /// bypass forwards, and preserves TMDL macro-fusion adjacency.
    PostRa,
}

/// Declarative Graphlog + MILP instruction scheduler driven by static TMDL seeds.
#[derive(Clone)]
pub struct InstructionSchedulePass {
    seeds: Vec<SeedRow>,
}

impl Default for InstructionSchedulePass {
    fn default() -> Self {
        Self {
            seeds: vec![
                seed("insn_sched::sched_mode", [SeedVal::Nat(1)]),
                seed(
                    "insn_sched::sched_params",
                    [SeedVal::Int(1), SeedVal::Int(16)],
                ),
            ],
        }
    }
}

impl InstructionSchedulePass {
    /// Build a scheduler configured from `target`'s authoritative TMDL `MachineModel`.
    pub fn for_target(target: &dyn TargetMachine, mode: SchedMode) -> Self {
        let machine = target
            .default_machine()
            .and_then(|name| target.machine_model(name))
            .or_else(|| {
                target
                    .machines()
                    .first()
                    .and_then(|name| target.machine_model(name))
            });
        let sp = target.abis().first().map(|abi| abi.sp);
        let min_reg_file = machine
            .and_then(|m| {
                m.reg_files
                    .iter()
                    .map(|rf| rf.count)
                    .filter(|&c| c > 0)
                    .min()
            })
            .or_else(|| {
                target
                    .register_info()
                    .classes
                    .iter()
                    .map(|c| c.registers.len() as u16)
                    .filter(|&c| c > 0)
                    .max()
            })
            .unwrap_or(16);
        let pressure_weight = (32 / i64::from(min_reg_file.max(1))).clamp(1, 4);

        let mut seeds = Vec::new();
        seeds.push(seed(
            "insn_sched::sched_mode",
            [SeedVal::Nat(u32::from(mode == SchedMode::PostRa))],
        ));
        seeds.push(seed(
            "insn_sched::sched_params",
            [SeedVal::Int(pressure_weight), SeedVal::Int(16)],
        ));

        if mode == SchedMode::PostRa
            && let Some((cls, idx)) = sp
        {
            let (file, start, width) = cls.span(idx);
            for off in 0..width {
                seeds.push(seed(
                    "insn_sched::sched_sp",
                    [SeedVal::Str(file), SeedVal::Nat(u32::from(start + off))],
                ));
            }
        }

        if let Some(ref model) = machine {
            let mut pu_names: Vec<&'static str> = Vec::new();
            for info in target.instruction_infos() {
                let sc = info.sched_on(model);
                if !sc.eliminated && sc.latency > 1 {
                    seeds.push(seed(
                        "insn_sched::mi_lat",
                        [SeedVal::Str(info.name), SeedVal::Int(i64::from(sc.latency))],
                    ));
                }
                if sc.zero_idiom {
                    seeds.push(seed("insn_sched::mi_zero_idiom", [SeedVal::Str(info.name)]));
                }
                if !sc.eliminated && !model.forwards.is_empty() {
                    for rname in primary_resources(&sc) {
                        let pid = intern_str(&mut pu_names, rname);
                        seeds.push(seed(
                            "insn_sched::mi_unit",
                            [SeedVal::Str(info.name), SeedVal::Nat(pid)],
                        ));
                    }
                }
            }
            for fwd in model.forwards {
                if let (Some(p1), Some(p2)) = (
                    pu_names.iter().position(|&s| s == fwd.from),
                    pu_names.iter().position(|&s| s == fwd.to),
                ) {
                    seeds.push(seed(
                        "insn_sched::fwd_lat",
                        [
                            SeedVal::Nat(p1 as u32),
                            SeedVal::Nat(p2 as u32),
                            SeedVal::Int(i64::from(fwd.latency.max(1))),
                        ],
                    ));
                }
            }
            if mode == SchedMode::PostRa {
                for (pat_idx, pat) in model.fusions.iter().enumerate() {
                    if pat.steps.len() != 2 {
                        continue;
                    }
                    for &op_name in pat.steps[0].ops {
                        seeds.push(seed(
                            "insn_sched::fusion_step0",
                            [SeedVal::Nat(pat_idx as u32), SeedVal::Str(op_name)],
                        ));
                    }
                    for &op_name in pat.steps[1].ops {
                        seeds.push(seed(
                            "insn_sched::fusion_step1",
                            [SeedVal::Nat(pat_idx as u32), SeedVal::Str(op_name)],
                        ));
                    }
                }
            }
        }

        Self { seeds }
    }

    fn parse(arguments: &str) -> Result<Self, String> {
        let mut parts = arguments
            .split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty());
        let Some(arch) = parts.next() else {
            return Err(
                "instruction-schedule requires a target, for example instruction-schedule<x86_64>"
                    .into(),
            );
        };
        let mode = match parts.next() {
            None | Some("post-ra") | Some("post_ra") => SchedMode::PostRa,
            Some("pre-ra") | Some("pre_ra") => SchedMode::PreRa,
            Some(other) => {
                return Err(format!(
                    "unknown instruction-schedule mode '{other}' (expected 'pre-ra' or 'post-ra')"
                ));
            }
        };
        let target = crate::backend::select_target(arch, None, None)?;
        Ok(Self::for_target(target.as_ref(), mode))
    }
}

crate::register_pass!(
    InstructionSchedulePass,
    "instruction-schedule",
    InstructionSchedulePass::parse
);

impl Pass for InstructionSchedulePass {
    fn name(&self) -> &'static str {
        "instruction-schedule"
    }

    fn schedule(&self, _root: OpId) -> Result<CompiledPass, PassError> {
        Ok(CompiledPass::from_bitcode(generated::BITCODE, Vec::new())?
            .with_seeds(self.seeds.clone()))
    }
}

fn seed(ctor_suffix: &'static str, keys: impl Into<Vec<SeedVal>>) -> SeedRow {
    SeedRow {
        ctor_suffix,
        keys: keys.into(),
        out: None,
    }
}

fn intern_str(keys: &mut Vec<&'static str>, item: &'static str) -> u32 {
    if let Some(pos) = keys.iter().position(|&x| x == item) {
        pos as u32
    } else {
        let id = keys.len() as u32;
        keys.push(item);
        id
    }
}

fn primary_resources(sc: &InstrSchedClass) -> Vec<&'static str> {
    if !sc.resources.is_empty() {
        return sc.resources.to_vec();
    }
    let mut out = Vec::new();
    for uop in sc.uops {
        if let Some(route) = uop.routes.first() {
            for r in route.resources {
                if !out.contains(&r.resource) {
                    out.push(r.resource);
                }
            }
        }
    }
    out
}

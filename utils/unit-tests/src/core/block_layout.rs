use tir::backend::binary::{encode_with, BinaryWriter, EncodedInst, ObjectFile, ObjectFormatInfo};
use tir::backend::{
    verify_block_order, InstructionSchedulePass, MachineBlockLayoutPass, MachineInstruction,
    RegAssignment, SchedMode, SectionOp, SymbolOp,
};
use tir::builtin::ModuleOp;
use tir::{BlockId, Context, Operation};

struct Assembly {
    context: Context,
    module: ModuleOp,
    symbol: SymbolOp,
    format: ObjectFormatInfo,
}

impl Assembly {
    fn new(source: &str) -> Self {
        let context = Context::with_default_dialects();
        let target = tir::backend::select_target("x86_64", None, None).unwrap();
        target.register_dialects(&context);
        let module = target
            .asm_parser(&context)
            .parse_asm(&context, source)
            .unwrap();
        let section = context
            .get_op(module.body().op_ids()[0])
            .as_op::<SectionOp>()
            .unwrap();
        let symbol = context
            .get_op(section.body().op_ids()[0])
            .as_op::<SymbolOp>()
            .unwrap();
        Self {
            context,
            module,
            symbol,
            format: target.object_format().unwrap(),
        }
    }

    fn layout(&self) {
        let mut pm = tir::PassManager::new();
        pm.add_pass(MachineBlockLayoutPass::new(self.format));
        pm.run(&self.context, self.symbol.id()).unwrap();
    }

    fn order(&self) -> Vec<BlockId> {
        tir::backend::symbol_body_blocks(&self.context, &self.context.get_op(self.symbol.id()))
    }

    fn object(&self) -> ObjectFile {
        BinaryWriter::new()
            .write_module(&self.context, &self.module, &self.format)
            .unwrap()
    }
}

fn chain(prefix: &str, order: &[usize]) -> String {
    let mut source = format!(".global chain\nchain:\n{prefix}");
    for index in order {
        source.push_str(&format!("block{index}:\n jmp block{}\n", index + 1));
    }
    source.push_str(&format!("block{}:\n ret\n", order.len()));
    source
}

fn bounded_source(padding_count: usize) -> String {
    let mut source = String::from(
        ".global bounded\nbounded:\n jrcxz near\n jmp padding\nnear:\n jmp done\npadding:\n",
    );
    for _ in 0..padding_count {
        source.push_str(" mov rbx, 0\n");
    }
    source.push_str(" jmp near\ndone:\n ret\n");
    source
}

fn encode(assembly: &Assembly, op_id: tir::OpId) -> EncodedInst {
    let op = assembly.context.get_op(op_id);
    let instruction = op
        .clone()
        .as_interface::<dyn MachineInstruction>()
        .expect("machine instruction");
    let spec = instruction.info().encode.expect("encoded instruction");
    encode_with(&op, spec, &RegAssignment::default()).expect("instruction encodes")
}

proptest::proptest! {
    #![proptest_config(proptest::test_runner::Config {
        cases: 32,
        failure_persistence: None,
        ..proptest::test_runner::Config::default()
    })]

    #[test]
    fn a_permuted_straight_line_path_emits_no_jumps(keys in proptest::collection::vec(proptest::num::u32::ANY, 2..16)) {
        let mut order: Vec<_> = (0..keys.len()).collect();
        order.sort_by_key(|&index| keys[index]);
        let assembly = Assembly::new(&chain(" jmp block0\n", &order));
        let original = assembly.symbol.body().op_ids();
        assembly.layout();
        proptest::prop_assert_eq!(assembly.symbol.body().op_ids(), original);
        let object = assembly.object();
        proptest::prop_assert_eq!(object.sections[0].data.as_slice(), &[0xc3]);
    }

    #[test]
    fn an_indirect_exit_keeps_the_original_layout(block_count in 2usize..16) {
        let order: Vec<_> = (0..block_count).rev().collect();
        let assembly = Assembly::new(&chain(
            " test rdi, rdi\n jne indirect\n jmp block0\nindirect:\n jmp *rax\n", &order,
        ));
        let original = assembly.order();
        assembly.layout();
        proptest::prop_assert_eq!(assembly.order(), original);
    }

    #[test]
    fn a_raw_relative_transfer_keeps_the_original_layout(block_count in 2usize..16) {
        let order: Vec<_> = (0..block_count).rev().collect();
        let assembly = Assembly::new(&chain(" jrcxz 5\n jmp block0\n", &order));
        let original = assembly.order();
        assembly.layout();
        proptest::prop_assert_eq!(assembly.order(), original);
    }

    #[test]
    fn a_symbolic_call_does_not_prevent_layout(block_count in 2usize..16) {
        let order: Vec<_> = (0..block_count).rev().collect();
        let assembly = Assembly::new(&chain(" call external\n jmp block0\n", &order));
        assembly.layout();
        let object = assembly.object();
        let text = &object.sections[0];
        proptest::prop_assert_eq!(text.data.as_slice(), &[0xe8, 0, 0, 0, 0, 0xc3]);
        proptest::prop_assert_eq!(text.relocs.len(), 1);
        proptest::prop_assert_eq!(&text.relocs[0].symbol, "external");
    }

    #[test]
    fn a_short_branch_limits_block_motion(offset in 0usize..2) {
        let sizing = Assembly::new(&bounded_source(1));
        let blocks = sizing.order();
        let bounded_ops = sizing.context.get_block(blocks[0]).op_ids();
        let padding_ops = sizing.context.get_block(blocks[2]).op_ids();
        let branch = encode(&sizing, bounded_ops[0]);
        let (_, max_displacement) = branch.fixups[0].patch.range.expect("signed fixup");
        let padding_width = encode(&sizing, padding_ops[0]).bytes.len();
        let fitting_count = (max_displacement as usize - 1) / padding_width;
        let padding_count = fitting_count + offset;
        let assembly = Assembly::new(&bounded_source(padding_count));
        let original = assembly.order();
        let before = assembly.object();
        assembly.layout();
        let after = assembly.object();
        if offset == 0 {
            proptest::prop_assert_eq!(
                assembly.order(),
                vec![original[0], original[2], original[1], original[3]],
            );
        } else {
            let final_order = assembly.order();
            let near_pos = final_order.iter().position(|&b| b == original[1]).unwrap();
            let padding_pos = final_order.iter().position(|&b| b == original[2]).unwrap();
            proptest::prop_assert!(near_pos < padding_pos);
            proptest::prop_assert!(after.sections[0].data.len() <= before.sections[0].data.len());
        }
    }
}

#[test]
fn smt_branch_inversion_elides_jumps_across_isas() {
    // On every target, a conditional branch whose taken edge enters a loop
    // body (higher frequency) while its fallthrough edge exits (return block)
    // is inverted using the build-time SMT-verified inverse so the hot body
    // becomes the fallthrough, eliminating the unconditional jump and shrinking
    // the emitted ELF .text section with valid fixups.
    let cases = [
        (
            "x86_64",
            ".global f\nf:\n cmp rdi, rsi\n je body\n jmp exit\nexit:\n ret\nbody:\n add rdi, 1\n jmp f\n",
        ),
        (
            "riscv64",
            ".global f\nf:\n beq x10, x11, body\n jal x0, exit\nexit:\n jalr x0, 0(x1)\nbody:\n addi x10, x10, 1\n jal x0, f\n",
        ),
        (
            "arm64",
            ".global f\nf:\n b.eq body\n b exit\nexit:\n ret x30\nbody:\n add x0, x0, 1\n b f\n",
        ),
        (
            "arm64",
            ".global f\nf:\n cbz x0, body\n b exit\nexit:\n ret x30\nbody:\n add x0, x0, 1\n b f\n",
        ),
    ];

    for (march, src) in cases {
        let context = Context::with_default_dialects();
        let target = tir::backend::select_target(march, None, None).unwrap();
        let format = target.object_format().unwrap();
        target.register_dialects(&context);
        let module = target
            .asm_parser(&context)
            .parse_asm(&context, src)
            .unwrap();
        let section = context
            .get_op(module.body().op_ids()[0])
            .as_op::<SectionOp>()
            .unwrap();
        let symbol = context
            .get_op(section.body().op_ids()[0])
            .as_op::<SymbolOp>()
            .unwrap();
        let before_blocks =
            tir::backend::symbol_body_blocks(&context, &context.get_op(symbol.id()));
        let before_cond_kind = context
            .get_block(before_blocks[0])
            .op_ids()
            .into_iter()
            .find_map(|id| {
                let op = context.get_op(id);
                let mi = op.clone().as_interface::<dyn MachineInstruction>()?;
                (mi.info().control_flow == tir::backend::ControlFlow::Conditional)
                    .then(|| op.kind())
            })
            .unwrap();
        let before = BinaryWriter::new()
            .write_module(&context, &module, &format)
            .unwrap();

        let mut pm = tir::PassManager::new();
        pm.add_pass(MachineBlockLayoutPass::for_target(target.as_ref()));
        pm.run(&context, module.id()).unwrap();

        let after_blocks = tir::backend::symbol_body_blocks(&context, &context.get_op(symbol.id()));
        let after_cond_kind = context
            .get_block(after_blocks[0])
            .op_ids()
            .into_iter()
            .find_map(|id| {
                let op = context.get_op(id);
                let mi = op.clone().as_interface::<dyn MachineInstruction>()?;
                (mi.info().control_flow == tir::backend::ControlFlow::Conditional)
                    .then(|| op.kind())
            })
            .unwrap();
        let after = BinaryWriter::new()
            .write_module(&context, &module, &format)
            .unwrap();

        assert_eq!(
            after_blocks,
            vec![before_blocks[0], before_blocks[2], before_blocks[1]],
            "{march}: expected hot loop body placed immediately after header"
        );
        assert!(
            target
                .branch_inverses()
                .iter()
                .any(|&(a, b)| a() == before_cond_kind && b() == after_cond_kind),
            "{march}: expected conditional branch to be replaced with its SMT-verified inverse"
        );
        assert!(
            after.sections[0].data.len() <= before.sections[0].data.len(),
            "{march}: expected no jump overhead after branch inversion"
        );
    }
}

#[test]
fn milp_scheduler_hides_latency_on_riscv_and_arm64() {
    let cases = [
        (
            "rv64im",
            ".global f\nf:\n addi x12, x12, 3\n addi x13, x13, 5\n mul x10, x10, x11\n addi x10, x10, 7\n add x10, x10, x12\n add x10, x10, x13\n jalr x0, 0(x1)\n",
        ),
        (
            "arm64",
            ".global f\nf:\n add x2, x2, 3\n add x3, x3, 5\n mul x0, x0, x1\n add x0, x0, 7\n add x0, x0, x2\n add x0, x0, x3\n ret x30\n",
        ),
    ];
    for (march, src) in cases {
        let context = Context::with_default_dialects();
        let target = tir::backend::select_target(march, None, None).unwrap();
        target.register_dialects(&context);
        let module = target
            .asm_parser(&context)
            .parse_asm(&context, src)
            .unwrap();
        let section = context
            .get_op(module.body().op_ids()[0])
            .as_op::<SectionOp>()
            .unwrap();
        let symbol = context
            .get_op(section.body().op_ids()[0])
            .as_op::<SymbolOp>()
            .unwrap();
        let block = tir::backend::symbol_body_blocks(&context, &context.get_op(symbol.id()))[0];
        let before_ops = context.get_block(block).op_ids();
        let mul_op = before_ops[2];

        let mut pm = tir::PassManager::new();
        pm.add_pass(InstructionSchedulePass::for_target(
            target.as_ref(),
            SchedMode::PostRa,
        ));
        pm.run(&context, module.id()).unwrap();
        verify_block_order(&context, &context.get_block(block)).unwrap();
        let after_ops = context.get_block(block).op_ids();
        assert_eq!(
            after_ops[0], mul_op,
            "{march}: expected multi-cycle multiply to be hoisted to position 0"
        );
    }
}

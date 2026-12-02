#![no_main]

use libfuzzer_sys::fuzz_target;

const MAX_INPUT_LEN: usize = 16 * 1024;

fuzz_target!(|data: &[u8]| {
    if data.len() > MAX_INPUT_LEN {
        return;
    }

    if let Ok(input) = std::str::from_utf8(data) {
        let context = tir::Context::with_default_dialects();
        context
            .registry_mut()
            .register_dialect::<tir::backend::AsmDialect>();
        context
            .registry_mut()
            .register_dialect::<tir_arm64::Arm64Dialect>();

        let arm64 = context
            .registry()
            .find_dialect::<tir_arm64::Arm64Dialect>()
            .unwrap();
        let parser = arm64.get_asm_parser();

        let Ok(module) = parser.parse_asm(&context, input) else {
            return;
        };
        let _ = tir::backend::verify_machine_ir(&context, tir::Operation::id(&module));
    }
});

fn main() -> Result<(), Box<dyn std::error::Error>> {
    tmdl::build_backend_package_with_isel(
        "../../core/defs/lib.cdsl",
        &[
            "core::dialects::builtin::*",
            "core::dialects::fp::*",
            "core::dialects::ptr::*",
            "core::dialects::vector::*",
            "core::dialects::cfg::*",
        ],
    )
}

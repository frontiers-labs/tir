fn main() {
    #[cfg(target_os = "linux")]
    println!("cargo:rustc-link-arg-bin=tir=-no-pie");
}

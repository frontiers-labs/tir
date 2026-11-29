Require Tegg Kernel.

(* Allow only the architecture bounds from the generated Aeneas library. *)
Print Assumptions Tegg.rust_pad4_spec.
Print Assumptions Tegg.rust_string_entry_bytes_aligned.
Print Assumptions Tegg.rust_sum_string_entry_bytes_spec.
Print Assumptions Tegg.rust_tegg_file_bytes_aligned.
Print Assumptions Tegg.rust_alloc_binds_valid.
Print Assumptions Tegg.rust_build_chain_valid.
Print Assumptions Kernel.rust_prop_elim_allowed.
Print Assumptions Kernel.rust_prop_elim_guard_sound.
Print Assumptions Kernel.rust_infer_type_refines.
Print Assumptions Kernel.rust_infer_type_sound.
Print Assumptions Kernel.rust_infer_type_complete.
Print Assumptions Kernel.rust_erase_term_refines.
Print Assumptions Kernel.rust_erase_prop.
Print Assumptions Kernel.rust_erase_simulation.
Print Assumptions Kernel.rust_erase_preserves_int.
Print Assumptions Kernel.rust_erase_preserves_bool.

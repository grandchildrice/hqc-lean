# oracle/wa_working_copy — the fidelity-validated working copy the Reed-Solomon extraction was made from

`hqc-kem/` is a byte-frozen copy of the working tree the Charon -> Aeneas extraction
of the Reed-Solomon compute core (HqcKem/HqcKem.lean in this repository) was
actually run against. It is a copy of RustCrypto/KEMs `hqc-kem` at commit
`9bcd024f0d18641e967ce1e05e86acad31b4ddaf` (v0.1.0-rc.2) with exactly these
differences (characterized by `diff -rq` against a pristine checkout at the pin):

- `src/lib.rs` — replaced by a pruned, extraction-only version (the module list is
  reduced to the RS closure: fft, gf256, params, reed_solomon, reed_solomon_wa;
  provenance header comment in the file). No source-file logic changed.
- `src/fft.rs` — `compute_fft_betas` rewritten from an iter_mut loop to an
  index-loop (m19 shape) so Aeneas can digest it; fidelity re-validated live.
- `src/reed_solomon.rs` — `compute_z_poly` visibility widened; a test-only
  `mod wa_fidelity` appended (structured+random and injected-error differential
  tests of the working copy vs the pristine originals).
- `src/reed_solomon_wa.rs` — ADDED: the Aeneas-digestible refactor of the 5
  Reed-Solomon functions (`reed_solomon_encode_wa`, `compute_syndromes_wa`,
  `compute_elp_wa` (+`elp_iter_wa`), `compute_error_values_wa`,
  `reed_solomon_decode_wa`). This is "the working copy, not pristine" that the
  README/ROADMAP honesty labeling refers to — it is shipped here precisely so
  that claim is inspectable.

Every other file in `hqc-kem/` is byte-identical to the pinned commit.

Run the fidelity tests (from this directory):

    cargo test --lib

Expected output:

    running 3 tests
    test fft::fft_fidelity::fft_betas_fidelity ... ok            (prints: "fft_betas_fidelity: 9 lengths compared, 0 mismatches")
    test reed_solomon::wa_fidelity::wa_fidelity_error_patterns ... ok   (900 cases)
    test reed_solomon::wa_fidelity::wa_fidelity_structured_and_random ... ok  (1881 cases)
    test result: ok. 3 passed; 0 failed; ...

The tests print the executed-live case counts and assert zero mismatches internally.

The `Cargo.lock` was carried over from the engagement working tree; cargo may
prune it to this single-member workspace on first (offline) build. The root
`Cargo.toml` (members = ["hqc-kem"]) is release scaffolding, the only
newly-written file in this directory.

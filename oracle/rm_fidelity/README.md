# oracle/rm_fidelity — Reed-Muller driver-loop workaround tree (768/768 fidelity)

`hqc-kem/` is a byte-frozen copy of the working tree that carries the two
Reed-Muller driver-loop workarounds whose hand-written Lean fallback (the
`hpassLoop`/`hadamard7` glue in HqcLean/Contract1.lean and Contract2.lean of this
repository) was fidelity-validated against the pristine originals. Base:
RustCrypto/KEMs `hqc-kem` at commit `9bcd024f0d18641e967ce1e05e86acad31b4ddaf`
(v0.1.0-rc.2) with exactly these differences (characterized by `diff -rq`
against a pristine checkout at the pin):

- `src/lib.rs` — a test-only hook appended (`#[cfg(test)] mod diff_harness;`).
- `src/reed_muller.rs` — the driver-loop workaround implementations plus the
  test-only `extract_workaround_differential` module.
- `src/diff_harness.rs` — ADDED: test-only differential scaffolding (module of an
  earlier single-symbol C-comparison experiment; not used by the 768/768 test).

Every other file in `hqc-kem/` is byte-identical to the pinned commit, and the
fidelity test above compiles and passes in this tree as shipped (`test result: ok. 1 passed`).

Two release-curation deviations from the frozen working-tree copy, both
disclosed here:
- `src/diff_harness.rs` line 96: the CSV output directory literal originally
  pointed at the producing engagement's absolute sandbox path; it was changed
  to the release-tree-relative `"target"` (the module is `#[cfg(test)]`-only
  scaffolding, not part of the 768/768 test).
- the crate-internal `whc/` directory (an unreferenced, stale nested copy of
  the crate left over in the working tree; referenced by neither `Cargo.toml`
  nor `src/lib.rs`) was omitted from the release tree.

Run the fidelity test (from this directory):

    cargo test --lib --offline workaround_matches

Expected output:

    running 1 test
    test reed_muller::extract_workaround_differential::workaround_matches_original_256x3 ... ok
    test result: ok. 1 passed; 0 failed; ...

The test encodes and decodes all 256 message bytes under all three parameter
sets (mult = 3/5/5) and asserts internally: checked == 768 AND mismatches == 0
(codeword and decoded result both byte-identical to the pristine originals).

The `Cargo.lock` was carried over from the engagement working tree; cargo may
prune it to this single-member workspace on first (offline) build. The root
`Cargo.toml` (members = ["hqc-kem"]) is release scaffolding, the only
newly-written file in this directory.

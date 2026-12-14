# oracle/rs_rust — Rust-side zero-error Reed-Solomon roundtrip differential sampler

`hqc-kem/` is a byte-frozen copy of the pristine RustCrypto/KEMs `hqc-kem` crate at
commit `9bcd024f0d18641e967ce1e05e86acad31b4ddaf` (v0.1.0-rc.2) with exactly two
changes (both test-only scaffolding, made before the differential evidence was
produced and frozen since):

- `src/lib.rs` — the module list was slimmed to the code-layer modules and an
  additive `#[path = "rs_roundtrip_test.rs"] mod rs_roundtrip_test;` hook added.
- `src/rs_roundtrip_test.rs` — the additive `#[cfg(test)]` harness (structured
  messages + a seeded LCG, 2000 random messages per parameter set).

Every other file in `hqc-kem/` is byte-identical to the pinned commit
(verify: diff against your own checkout at that commit).

Run (from this directory):

    cargo test --lib rs_zero_error -- --nocapture --test-threads=1

Expected output: one `CASE,<param-set>,<idx>: <cdw-hash>,<msg-hash>` line per
case (FNV-1a-64 hashes; the C-side driver in ../c_harness/ prints the same
msg-identity hashes for the same cases) and, at the end:

    SUM,HQC-128,ok=2020,fail=0
    SUM,HQC-192,ok=2028,fail=0
    SUM,HQC-256,ok=2036,fail=0
    test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out ...

(2020 + 2028 + 2036 = 6084 zero-error roundtrip cases, 0 failures.)

The `Cargo.lock` was carried over from the engagement working tree; cargo may
prune it to this single-member workspace on first (offline) build.

The root `Cargo.toml` (members = ["hqc-kem"]) is release scaffolding, the only
newly-written file in this directory.

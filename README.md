# hqc-lean

**Scope (read this first):** a scoped Lean 4 formalization of selected *deterministic,
decoder-local* correctness properties of the error-correcting-code layer (Reed-Muller +
Reed-Solomon) of HQC, the code-based KEM selected by NIST in March 2025 (draft FIPS 207).
The logic is extracted from the actual compiled Rust code of RustCrypto/KEMs' `hqc-kem`
crate via Charon -> Aeneas and cross-checked against the official C reference.
Prospective home: github.com/grandchildrice/hqc-lean.

This is **not** "formally verified HQC". It does not establish any of HQC's security
claims. The status catalog in [ROADMAP.md](ROADMAP.md) distinguishes, property by
property, what IS verified from what is NOT. Summary (state as of the Contract-3
closure round, 2026-12-13):

| Property | Status |
|---|---|
| Reed-Muller zero-error roundtrip (all 256 bytes) | VERIFIED (native_decide over extracted core) |
| Reed-Muller bounded-weight correction, X = 31 | VERIFIED on bounded labeled subsets only |
| Reed-Solomon zero-error roundtrip (the contract) | **VERIFIED — all three parameter sets** — asm.rs_roundtrip_128/192/256, compiled zero-sorry proof terms over the extracted definitions (full message generality, no enumeration), written only after every per-set native_decide Bool-check was compile-confirmed true; the 6084/6084 differential sampling vs the C v5.1.0 oracle is retained as independent corroboration |
| RS sub-goal: GF(256) edge lemmas | VERIFIED — compiled zero-sorry native_decide theorems over the full 65536-value enumeration; honest caveat: gf_mul(1,x)=x holds only on the canonical <256 subdomain (gf_mul(1,65535)=ok 255) |
| RS sub-goal: zero-syndrome decode pipeline (all 3 parameter sets) | VERIFIED — compiled zero-sorry native_decide theorems; intermediate result, NOT contract closure |
| RS sub-goal: GF(256) commutative-ring characterization (table identity + both distributivity directions, 256^3 complete enumeration) | VERIFIED — compiled zero-sorry over the extracted GF_EXP/GF_LOG tables |
| RS sub-goal: encoder-side zero-syndrome lemma (LFSR induction, every message) | VERIFIED at the list/model level (lfsr_zero_syndrome, zero_syndrome_128/192/256) — full generality over the model that mirrors the extracted loops; the extracted-loop bridges and the composed roundtrip theorems carry it to the extracted functions |
| RS sub-goal: three copy-loop specs (encode tail-copy, decode xor, decode read-back) | VERIFIED — Pattern-B loop.spec_decr_nat specs over the EXTRACTED loop functions, zero-sorry |
| RS sub-goal: extracted-loop <-> model bridges | VERIFIED — SynBridge (compute_syndromes_wa: every syndrome = the xsum/betaE model) and EncodeBridge (E0/E1/E2 + gate loop = lfsrRun register) compile green, zero-sorry |
| RS model fidelity (extracted vs list model, 3 parameter sets x 2 message families + negative controls) | SAMPLING EVIDENCE only (deliberately labeled sampling, not proof) |
| RS final assembly (extracted-level conditional + full roundtrip) | CLOSED — items (a)-(e) closed green (encoder composition, getD bridges, extracted-level zero-syndrome conditional, and the full composed roundtrip theorems; see ROADMAP row 3h) |
| RM driver loops | HAND-WRITTEN FALLBACK (fidelity-validated 768/768), not extracted |
| GF(256) + FFT modules | extracted cleanly (real Lean bodies) |
| RS compute core (LFSR/syndromes/ELP/error-values/decode) | extracted with real Lean bodies AND the generated file compiles — via a fidelity-validated working-copy refactor (reed_solomon_wa; 1881+900+9 differential cases, 0 mismatches; the working copy itself is in `oracle/wa_working_copy/`); the 5 pristine originals are kept as sorry stubs (read-only oracle) |
| Mathlib/ArkLib lemma reuse | searched; nothing needed beyond the self-contained ring layer (every applicable Mathlib/ArkLib lemma requires the CommSemiring instance that the Layer1 ring already provides numerically; no external dependency taken) |
| Contracts 1/2 regression (rebuilt after the RS work) | PASS (exit 0 both, zero errors, zero sorries) |
| Probabilistic DFR (spec 6.1, ~2^-128) | OUT OF SCOPE entirely |
| KEM layer (HHK, keygen, encap/decap) | untouched |

## Repository layout
```
hqc-lean/
├── HqcKem/            Aeneas-generated Lean extraction of the pinned hqc-kem commit:
│   ├── HqcKem.lean      the RS-rooted extraction (module `HqcKem`) the Contract-3
│   │                    chain is written against (reed_solomon_wa, gf256, fft, params;
│   │                    the 5 pristine reed_solomon originals are sorry stubs)
│   ├── Types.lean       the reed-muller-rooted extraction (modules `HqcKem.*`)
│   ├── TypesExternal.lean  used by Contracts 1/2 (reed_muller compute core; selects
│   ├── FunsExternal.lean   the external ctutils Choice dependency is hand-modeled
│   └── Funs.lean          here with an explanatory header)
├── HqcLean/           hand-written, explicitly-labeled layers + theorems:
│   ├── Layer1.lean        GF(256) commutative-ring layer over the extracted tables
│   ├── Lfsr.lean          list-level zero-syndrome lemma (all messages, no enumeration)
│   ├── SynBridge.lean     extracted compute_syndromes_wa <-> list-model bridge
│   ├── CopyLoops.lean     three copy-loop Pattern-B specs (+ untouched-positions ext.)
│   ├── EncodeBridge.lean  extracted encoder loops <-> lfsrRun model bridge
│   ├── Asm.lean           the composed roundtrip theorems (Contract-3 closure)
│   ├── Contract3.lean     GF(256) edge lemmas + zero-syndrome decode pipeline
│   ├── BoolChecks.lean, BoolChecks192_256.lean   per-set native_decide Bool gates
│   ├── FinalVerify.lean   #check re-verification of the roundtrip theorems
│   ├── ModelCheck10826.lean, NegControl.lean     model-fidelity spot-check + controls
│   ├── ProbeLoop.lean, ProbeLoops.lean            native_decide evaluability probes
│   ├── Contract1.lean     Reed-Muller zero-error roundtrip (all 256 bytes)
│   └── Contract2.lean     Reed-Muller bounded-weight correction (X=31, bounded subsets)
├── oracle/            differential test harnesses vs the C reference (read-only usage):
│   ├── rs_rust/         pristine hqc-kem + additive Rust RS-roundtrip harness (6084 cases)
│   ├── wa_working_copy/ the reed_solomon_wa working copy the extraction was made from
│   │                    (fidelity tests: 1881+900 cases, 9 FFT slice lengths)
│   ├── rm_fidelity/     the reed_muller driver-loop workaround tree (768/768 fidelity)
│   └── c_harness/       rs_driver.c — the C-side differential driver (2020/2028/2036)
├── contracts.md       the three contracts, verbatim as stated BEFORE any proof
├── ROADMAP.md         the honest status catalog and non-goals
├── build.sh           plain `lean -o` compile recipe (see Reproduce)
├── Makefile          drivers for the oracle harnesses
├── NOTICE            source-material credits and pinned commits
└── LICENSE, LICENSE-MIT, LICENSE-APACHE
```

## Pins
- RustCrypto/KEMs `hqc-kem` @ `9bcd024f0d18641e967ce1e05e86acad31b4ddaf` (v0.1.0-rc.2;
  for Contract 3 additionally the fidelity-validated working copies (`reed_solomon_wa`
  refactor) described in the status catalog — the working copy itself ships in
  `oracle/wa_working_copy/`).
- pqc-hqc/hqc (official C reference, v5.1.0) @ `06567ccbad10580d78dd7863b15d23f41076d57f`
- Charon 0.1.313 (commit `8cae8fd1905946de61147a65ecdd7122cc6b491b`) / Aeneas
  nightly-2026.11.07-c5eb4a2 (commit `c5eb4a28cef65e0aa27743105308243e535a2a2b`) /
  Lean 4.35.0 / Mathlib v4.35.0
- Spec: `hqc_specifications_2025_08_22.pdf` (sha256 `174186cb5fdc0108aad914391360c222f52ea533bfb406146fac124b3a25406d`)

## Prerequisites
- `lean` (leanprover/lean4 v4.35.0) on PATH (or set `LEAN=/path/to/lean`).
- `HQC_LEAN_PKGS` pointing at a directory with the prebuilt lake packages the Aeneas
  extraction imports — it must contain `aeneas/backends/lean/.lake/build/lib/lean`,
  `mathlib/.lake/build/lib/lean`, `batteries/...`, `plausible/...`, `Qq/...`,
  `proofwidgets/...`, `aesop/...`, `importGraph/...`, `Cli/...` and
  `LeanSearchClient/...` (e.g. the `.lake/packages` directory of a pinned
  checkout of Aeneas at c5eb4a2 with its vendored Mathlib v4.35.0, after `lake build`).
- `cargo`/`rustc` (1.89+) for the oracle harnesses (they build offline from the
  checked-in `Cargo.lock` if the corresponding crate versions are in the local cargo
  registry cache).
- `gcc` and a read-only clone of the C reference for the C side:
  `git clone https://gitlab.com/pqc-hqc/hqc.git && git -C hqc checkout 06567ccbad10580d78dd7863b15d23f41076d57f`

## Reproduce
1. Rust oracle (6084 zero-error RS roundtrip cases across HQC-128/192/256:
   2020/2028/2036, 0 failures):
   `cd oracle/rs_rust && cargo test --lib rs_zero_error -- --nocapture --test-threads=1`
2. C oracle (same cases against the pinned read-only C reference, 0 failures;
   FNV-1a-64 case hashes match the Rust run): `make c-oracle HQC_REF=<path-to-hqc-clone>`
3. RM driver-loop fallback fidelity (768/768 byte-identical, 0 mismatches):
   `make rm-fidelity`
4. wa working-copy fidelity (1881 structured+random + 900 injected-error cases
   + 9 FFT slice lengths, 0 mismatches): `make wa-fidelity`
5. Lean contracts and proofs: `./build.sh all` (after exporting `HQC_LEAN_PKGS`).
   Every line must read `BUILD_EXIT=0`. The only `declaration uses 'sorry'`
   warnings come from the two extraction files' kept-stub read-only oracles:
   five in `HqcKem/HqcKem.lean` (the pristine reed_solomon.* originals, out of
   the reed_solomon_decode_wa chain) and two in `HqcKem/Funs.lean` (the two
   Reed-Muller driver loops reed_muller_encode/reed_muller_decode, whose
   fidelity-validated hand-written fallback is what Contracts 1/2 actually use).
   These are exactly the disclosed non-extractions of ROADMAP.md. Every
   HqcLean/*.lean file is zero-sorry. This compiles, in dependency
   order: Contract 1/2 and the Contract-3 layers — the GF(256) edge lemmas +
   zero-syndrome decode pipeline (`HqcLean/Contract3.lean`), the GF(256) ring layer
   (`HqcLean/Layer1.lean`), the list-level zero-syndrome lemma (`HqcLean/Lfsr.lean`),
   the three copy-loop specs (`HqcLean/CopyLoops.lean`), the syndrome/encoder
   extracted-loop bridges (`HqcLean/SynBridge.lean` / `HqcLean/EncodeBridge.lean`),
   the model-fidelity spot-check (`HqcLean/ModelCheck10826.lean` /
   `HqcLean/NegControl.lean`), and the composed per-parameter-set roundtrip closures
   `asm.rs_roundtrip_128/192/256` (`HqcLean/Asm.lean` — the contract's closure
   theorems, BUILD_EXIT=0, zero sorry). `./build.sh HqcLean/FinalVerify.lean` then
   `#check`-prints all three roundtrip statements for re-verification.

Note: the two extraction generations (module `HqcKem` in `HqcKem/HqcKem.lean` for the
RS/Contract-3 chain; modules `HqcKem.*` in `HqcKem/{Types,TypesExternal,FunsExternal,Funs}.lean`
for Contracts 1/2) deliberately live in one directory but are compiled with different
search-path prefixes (see `build.sh`): no file may import across the two generations
(they re-declare the same `hqc_kem.*` namespaces).

## Non-goals
- The full probabilistic Decoding Failure Rate analysis (spec Section 6.1) is out of scope;
  nothing here argues HQC's ~2^-128 DFR or any security level.
- The outer KEM construction (IND-CCA2 HHK transform, key generation, encapsulation /
  decapsulation beyond the ECC layer) is entirely untouched.

## License / attribution
Distributed under MIT OR Apache-2.0 (see LICENSE, LICENSE-MIT, LICENSE-APACHE).
The extracted/source material is credited, with its exact pinned commits, in
[NOTICE](NOTICE). RustCrypto/KEMs is MIT OR Apache-2.0; the official C reference's
top-level LICENSE states it is released into the public domain (see NOTICE for details).

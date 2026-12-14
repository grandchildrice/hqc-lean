# hqc-lean — ROADMAP

Prospective standalone repository name: **hqc-lean**.
Tagline (honest scope): *A scoped Lean 4 formalization of selected deterministic,
decoder-local correctness properties of the HQC error-correcting-code layer —
not a verified HQC and not a security-level argument.*

This roadmap follows the honest-scope-disclosure convention of Verified-zkEVM/ArkLib's
ROADMAP.md and Verified-zkEVM/clean's REVIEWERS.md: a status catalog distinguishing what
IS formalized from what is NOT, stated up front — not buried in a limitations section.

State as of the Contract-3 closure fold-in (2026-12-13). The proof-continuation rounds
CONCLUDED WITH CLOSURE: all three parameter-set roundtrip theorems
rs_roundtrip_128/192/256 are compiled zero-sorry over the extracted definitions
(HqcLean/Asm.lean, BUILD_EXIT=0, 0-error log, zero sorry tactics; final disposition
facts #10851/#10852); this catalog is the definitive per-component record.

Provenance note: `fact #NNNN` references are the producing engagement's internal
record IDs, kept for audit lineage; the artifact columns cite the files as they live
in this repository. The full engagement report (Japanese) mentioning every internal
path is not part of this public tree.

## Status catalog (property / status / evidence location)

| # | Property | Status | Evidence |
|---|----------|--------|----------|
| 1 | Reed-Muller zero-error roundtrip: forall m : u8, reed_muller_decode(reed_muller_encode(m)) = m | **VERIFIED** — full 256-value domain, closed by `native_decide` over the Charon->Aeneas-extracted compute core. Regression rebuild after all RS-layer work: clean (exit 0). Not re-run in the final doc round (no Lean artifact was touched by documentation work; standing record) | HqcLean/Contract1.lean; facts #10788/#10789, #10817 |
| 2 | Reed-Muller bounded-weight error correction (X = 31 = floor((dmin 64 - 1)/2), RM(1,7)=[128,8,64]) | **VERIFIED ONLY ON BOUNDED LABELED SUBSETS** — 1080 live decodes (small weights exhaustive, seeded sampling to w=30, adversarial structured families). NOT the full combinatorial space. X=32 only sampled corroboration. Regression rebuild after all RS-layer work: clean (exit 0); not re-run in the doc round | HqcLean/Contract2.lean; fact #10791 |
| 3 | Reed-Solomon zero-error roundtrip: forall msg (len p.k), reed_solomon_decode(reed_solomon_encode(msg)) = msg, zero-error case | **VERIFIED — ALL THREE PARAMETER SETS** — compiled zero-sorry full-generality proof terms over the EXTRACTED definitions: asm.rs_roundtrip_128 (n1=46,k=16,delta=15,fft=4,RS_POLY_128), asm.rs_roundtrip_192 (56,24,16,5,RS_POLY_192), asm.rs_roundtrip_256 (90,32,29,5,RS_POLY_256) in HqcLean/Asm.lean — full build evidence: BUILD_EXIT=0, 0-byte error log, zero sorry tactics. Written only AFTER the predicted per-set Bool-checks (rootOk/elpOk/zOk/evOk/retOk/mulOk at each delta) were compile-confirmed true by native_decide in separate gate files (all true, zero false). The earlier 6084/6084 differential sampling vs the Rust crate AND the C v5.1.0 oracle is retained as independent corroboration | HqcLean/Asm.lean + HqcLean/BoolChecks.lean + HqcLean/BoolChecks192_256.lean + HqcLean/FinalVerify.lean; facts #10846/#10847 (design), #10851/#10852 (gates+closure) |
| 3a | RS sub-goal 1: GF(256) edge lemmas over the Aeneas-extracted defs — gf_mul(0,x)=0 and gf_mul(x,0)=0 over ALL 65536 u16 values (complete enumeration), gf_inverse(0)=0, gf_inverse(1)=1, gf_mul(1,x)=x on the canonical 256-value subdomain | **VERIFIED** — compiled zero-sorry `native_decide` theorems. Honest domain caveat: gf_mul(1,x)=x is FALSE on the full u16 domain (gf_mul(1,65535)=ok 255) — the extracted carry-less multiplier is a field multiplication only on canonical values < 256. All downstream proofs (Layer1/Lfsr/SynBridge/EncodeBridge) carry this canonicity invariant explicitly | HqcLean/Contract3.lean; fact #10811 |
| 3b | RS sub-goal 2: zero-syndrome decode pipeline — under exactly-zero syndromes, the post-syndrome pipeline (compute_elp_wa -> fft -> fft_retrieve_error_poly -> compute_z_poly -> compute_error_values_wa) computes deg=0, sigma=[1,0,..,0], error polynomial all-zero, z=[1,0,..,0], error_values all-zero, for ALL THREE HQC parameter sets (128/192/256) | **VERIFIED** — compiled zero-sorry `native_decide` theorems (zero_syn_pipeline_128/192/256): under zero syndromes the pipeline is msg-independent and applies no correction, exactly as the structural reduction predicted | HqcLean/Contract3.lean; fact #10811 |
| 3c | RS sub-goal 3 bridge layer: GF(256) commutative-ring characterization on the canonical domain (<256) — table identity gf_mul_eq_tMul (65536 checks), log/exp roundtrips, xor laws (full 65536), tMul comm/assoc (derived from the table identity, no 256^3 enumeration), one/zero laws, canonicity, and BOTH distributivity directions (tMul_xor_distrib: complete 256^3 = 16,777,216-check enumeration via core-Array drivers, 38s build) | **VERIFIED** — compiled zero-error zero-sorry over the RS-rooted extracted GF_EXP/GF_LOG tables; this is the ring layer everything else consumes | HqcLean/Layer1.lean; fact #10818 |
| 3d | RS sub-goal 3 core: encoder-side zero-syndrome lemma — systematic LFSR encoding => all computed syndromes = 0 — proven by LFSR-step induction for EVERY message list (length k, canonical entries) and every canonical generator table under the per-table root condition (rootCond, validated by complete 2-delta-index `native_decide` enumeration on the crate's own RS_POLY_* tables, git-extracted from params.rs lines 67-85, no hand transcription) | **VERIFIED at the list/model level** — full generality (all 256^k messages, no enumeration): lfsr_zero_syndrome + zero_syndrome_128/192/256, zero errors, zero sorries. Honest scope: stated over the list/function-level model (cwordOf/lfsrRun) that mirrors the extracted loop bodies (documented in the file header); the extracted-loop<->model bridges of row 3f make it apply to the extracted functions, and the single composed extracted-level theorems are row 3h (now CLOSED) | HqcLean/Lfsr.lean; fact #10824 |
| 3e | RS copy loops: Pattern-B (`loop.spec_decr_nat`) specs over the EXTRACTED loop functions — decode_readback_loop_spec (read-back: out[j] = cdw[parity_len+j]), encode_tailcopy_loop_spec (out[n1-k+j] = msg[j], WITH the untouched-positions extension that closed green), decode_xor_loop_spec (out[j] = cdw[j] ^^^ cast(err[j])) | **VERIFIED** — all three compiled zero-error zero-sorry over hqc_kem.reed_solomon_wa.*_loop* (the extracted monadic loops) | HqcLean/CopyLoops.lean; facts #10827/#10828 |
| 3f | RS extracted-loop <-> list-model bridges — syndrome side: SynBridge.lean (inner fold syn_inner_loop_spec + OUTER compute_syndromes_wa_spec: every syndrome position q < 2*delta of the EXTRACTED compute_syndromes_wa equals the list-level xsum/betaE model); encoder side: EncodeBridge.lean (encode_zero_loop_spec E0, encode_tmpcopy_loop_spec E1, encode_shift_loop_spec E2 — the one-lfsrStep relation — and encode_gate_loop_spec D: the extracted gate loop's parity region IS the byte-view of lfsrRun, i.e. exactly the register part of cwordOf) | **VERIFIED** — both files compile BUILD_EXIT=0, zero errors, zero sorries, over the extracted reed_solomon_wa loop functions | HqcLean/SynBridge.lean, HqcLean/EncodeBridge.lean; facts #10830/#10836, #10837/#10838 |
| 3g | RS model fidelity (empirical side): native_decide evaluability of the extracted loop combinators (partial_fixpoint/Part.fix) + spot-check that extracted reed_solomon_encode_wa == cwordOf model byte-for-byte, extracted compute_syndromes_wa == xsum/betaE model, all extracted syndromes vanish on the encoder output, generator tables agree with the crate's params constants, on all 3 parameter sets x 2 deterministic message families (3 negative controls, all false) | **SAMPLING EVIDENCE** (6 concrete (set,message) combos + 3 table checks) — deliberately labeled sampling, not proof; sensitivity confirmed by negative controls | HqcLean/ModelCheck10826.lean, HqcLean/NegControl.lean, HqcLean/ProbeLoop.lean; fact #10829 |
| 3h | RS final assembly — items (a)-(e) of fact #10839: (a) encode_tailcopy untouched-positions extension; (b) encode_wa_full_spec three-loop composition; (c) getD_map_cast bridge lemma; (d) extracted-level conditional extracted_encode_zero_syndromes; (e) the full roundtrip reed_solomon_decode_wa(reed_solomon_encode_wa(msg)) = msg | **CLOSED** — (a)-(d) closed green in the assembly round (fact #10846, incl. the untouched-positions extension green on attempt 1 of the allowed 2); (e) closed in the final round (goal #10844) by executing fact #10847's designed decoder bind-ladder (spec_bind compute_syndromes_wa_spec -> s1=synIn via list_eq_of_getD -> elp_eq/z_eq/ev_eq/ret_eq (fft triple via bind3_assoc + w0/error0 rfl-fold)/mulEq pulses -> bind_slice_back write-back collapses -> decode_xor_loop_spec/decode_readback_loop_spec -> cast_u16_inj final transfer), gated on compile-confirmed Bool-checks first. Outcome: rs_roundtrip_128/192/256, zero-sorry, all parameter sets | HqcLean/Asm.lean; facts #10851/#10852; design lineage fact #10847 |
| - | Two Reed-Muller driver loops | **HAND-WRITTEN FALLBACK CODE (NOT extracted by Charon/Aeneas)**, fidelity-validated against the original by differential testing (768/768 per fact #10788; the workaround tree ships in oracle/rm_fidelity/). Limitation of what the proof covers: a fidelity-validated model of the compute core, not the extracted compiled logic | HqcLean/Contract1.lean driver glue; facts #10787/#10788; oracle/rm_fidelity/ |
| - | GF(256) arithmetic (gf_mul/gf_square/gf_inverse + GF_EXP/GF_LOG tables) and the full FFT module | **EXTRACTED CLEANLY** (real Lean bodies) from gf256.rs / fft.rs at the pinned commit; no hand-written model for these. (The FFT's compute_fft_betas was re-extracted via an index-loop rewrite of a working copy, fidelity re-validated live: 9 slice lengths, 0 mismatches) | facts #10798/#10810 |
| - | Reed-Solomon compute core (encode LFSR, compute_syndromes, compute_elp, compute_error_values, decode driver) | **EXTRACTED WITH REAL LEAN BODIES, AND THE GENERATED FILE COMPILES** — via a local working-copy refactor (reed_solomon_wa.rs) of the 5 functions, fidelity-validated against the pristine originals by executed-live differential testing (1881 structured+random + 900 injected-error cases + 9 FFT-slice lengths, 0 mismatches); the RS-rooted re-extraction (lib.rs pruned to the RS closure) compiles to HqcKem.olean with only the 5 pristine originals kept as sorry stubs (read-only oracle), 0 IterMut boilerplate. HONEST LABELING: the compiled extraction is of the fidelity-validated working copy, not of the pristine tree itself — same discipline as the RM driver loops. The successful Aeneas workarounds (root-caused by 27 micro-probes): drop &HqcParameters -> explicit by-value args; rev-loop -> snapshot+forward write-only loop; .min() range end -> precomputed limit; break -> clamped unconditional tail; bare mut -> one-iteration loop; loop-carried local -> pre-loop clone; driver+iter function split | HqcKem/HqcKem.lean; oracle/wa_working_copy/ (the working copy itself, inspectable); facts #10805-#10807, #10810 |
| - | Mathlib/ArkLib lemma search (sub-goal 3 pre-implementation) | **COMPLETED, NOTHING REUSED BEYOND THE CLOSED LAYER-1 RING** — local prebuilt Mathlib v4.35.0 has the right-direction lemmas (Polynomial.eval_mul, Polynomial.dvd_iff_isRoot, roots.le_of_dvd) but every one requires a CommSemiring/CommRing instance on the gf256 carrier — exactly the ring axioms Layer1 (row 3c) closed numerically; eq_zero_of_natDegree_lt_card_of_eval_eq_zero is the wrong (uniqueness) direction; GaloisField identification needs the ring iso first; ZMod 256 is not a field. A source-only ArkLib checkout (d7664fd40, same toolchain, unbuilt) provided the DivisorReconstruction.lean:68 eval_mul_add_of_eval_eq_zero — the exact divisibility->vanishing-evaluations shape — same qualification. Conclusion: no existing library lemma avoids the gf256 ring-axiom work; the actual proof went through the self-contained Layer1/list-level machinery with no external dependency taken. A CommSemiring-instance Mathlib transfer is a possible future refactor | fact #10819 |
| - | Contracts 1/2 regression rebuild after the RS-layer work | **PASS** — `lean` Contract1.lean exit 0 (32s), `lean` Contract2.lean exit 0 (136s), zero errors, zero sorry warnings (the RS work did not disturb them). The final doc round touched no Lean artifact, so the guard was intentionally not re-run; this PASS is the standing record | HqcLean/Contract1.lean, HqcLean/Contract2.lean; fact #10817 |

## Explicit non-goals (stated as prominently as the verified contracts)
- **The full probabilistic Decoding Failure Rate analysis (HQC spec Section 6.1, the ~2^-128
  BSC-model target over the whole scheme's error vector) is COMPLETELY OUT OF SCOPE.**
  Nothing in this repository establishes HQC's claimed security level; only specific
  deterministic, decoder-local correctness properties are addressed.
- **The outer KEM construction is entirely untouched**: IND-CCA2 HHK transform, key
  generation, encapsulation/decapsulation beyond the error-correcting-code layer.
- Contract 3's verified scope is the ZERO-ERROR roundtrip only: it does NOT verify error
  correction (decoding under nonzero error patterns), does not touch the probabilistic DFR,
  and its proofs are over the extraction of the fidelity-validated working copy
  (reed_solomon_wa) — every bit as disclosed in the "RS compute core" row above. Any reading
  of "verified" beyond the table above overstates the work.

## Toolchain pinning
- Charon 0.1.313 (commit 8cae8fd1905946de61147a65ecdd7122cc6b491b) → Aeneas
  nightly-2026.11.07-c5eb4a2 (commit c5eb4a28cef65e0aa27743105308243e535a2a2b) →
  Lean 4.35.0 (elan toolchain leanprover/lean4 v4.35.0), Mathlib v4.35.0 (prebuilt lake
  packages, local).
- RustCrypto/KEMs hqc-kem @ 9bcd024f0d18641e967ce1e05e86acad31b4ddaf (v0.1.0-rc.2);
  for Contract 3, additionally the fidelity-validated working copy (reed_solomon_wa
  refactor — see the RS compute core row; it ships in oracle/wa_working_copy/).
- Official C reference: pqc-hqc/hqc @ 06567ccbad10580d78dd7863b15d23f41076d57f (v5.1.0), read-only.
- Spec: hqc_specifications_2025_08_22.pdf (sha256 174186cb...25406d).

## Next steps record (dependency order)
1. ~~Rewrite-and-verify the encode_tailcopy untouched-positions extension (row 3h (a))~~ —
   DONE, green on the first fresh attempt (a new invariant design was used; an earlier
   5-bullet script that came back RED was not re-run).
2. ~~encode_wa_full_spec and getD_map_cast ((b), (c))~~ — DONE (fact #10846).
3. ~~extracted_encode_zero_syndromes conditional ((d))~~ — DONE (fact #10846).
4. ~~the decode-side composition for the full roundtrip ((e))~~ — DONE: the
   per-set Bool-check gates first (all true), then the ladder; rs_roundtrip_128/192/256
   compiled zero-sorry. Row 3 upgraded SAMPLING, NOT PROOF -> VERIFIED on exactly this basis.
5. Extend the differential oracle to structural weight-<=delta error patterns (Contract 3's
   error-correction analogue of Contract 2), still labeled sampling — OPEN (out of the
   verified contract's scope, a future extension).

The Contract-3 proof effort is CONCLUDED WITH CLOSURE: the bridge rounds, the assembly
round (items (a)-(d) + all (e) prerequisites + the ladder design), and the final round
(Bool-check gates confirmed, ladder executed, all three parameter-set roundtrips compiled
zero-sorry) — no modified-unverified file remains in the cited artifact set.

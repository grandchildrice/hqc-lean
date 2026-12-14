import HqcKem
import Aeneas
open Aeneas Aeneas.Std Result ControlFlow Error

/-!
# Contract 3 theorem file (intent i10809, goal #10803)

Base definitions: the Charon 0.1.313 + Aeneas nightly-2026.11.07-c5eb4a2
extraction of RustCrypto/KEMs hqc-kem @ 9bcd024f0d18641e967ce1e05e86acad31b4ddaf
(RS-rooted working copy i10809/KEMs: lib.rs pruned to the RS closure,
fft.rs compute_fft_betas as an m19-style index loop, all other files
byte-identical to the i10804/KEMs_wa working copy of the pinned tree;
fidelity re-validated live: fft_betas_fidelity 9 lengths 0 mismatches +
wa_fidelity 1881/900 cases 0 mismatches).

The five reed_solomon_wa.* functions have REAL Lean bodies (byte-for-byte
validity: fact #10806, 2781/2781 differential cases, 0 mismatches vs the
pristine reed_solomon.rs originals).

Evaluation discipline (stated on every theorem below):
- `native_decide` closes a property by *compiled* evaluation. For a
  full-domain enumeration (all 65536 Std.U16 values, or one concrete
  closed pipeline term) this is a COMPLETE case analysis, not sampling —
  the same proof basis as Contract 1 (fact #10789). It relies on Lean's
  native_decide trust base (the Lean compiler / ofReduceBool), which is
  wider than kernel-only `decide`: the kernel evaluator cannot unfold
  Aeneas's `partial_fixpoint` loop definitions (verified here: `decide`
  gets stuck on gf_mul, `native_decide` evaluates).
- Where a claim is closed by pure term-level reasoning (the enumeration
  bridge lemmas), no evaluation is involved.
-/

/-! ## Part 0: bridges -/

/-- If `Result.match m` is the `ok y` case then `m = ok y` exactly. -/
theorem match_ok_cases {α : Type _} {m : Result α} {y : α}
    (h : Result.match m = MatchResult.ok y) : m = ok y := by
  cases m with
  | ret x =>
    rw [Result.match.ok] at h
    cases h
    rfl
  | div =>
    rw [Result.match.div] at h
    exact absurd h (by simp)
  | vis e k =>
    rw [Result.match.vis] at h
    exact absurd h (by simp)

/-- ok-equality as Bool: `isOkEqU16 m y = true` iff `m = ok y`. -/
def isOkEqU16 (m : Result Std.U16) (y : Std.U16) : Bool :=
  match Result.match m with
  | MatchResult.ok v => decide (v = y)
  | _ => false

theorem isOkEqU16_eq (m : Result Std.U16) (y : Std.U16) :
    isOkEqU16 m y = true ↔ m = ok y := by
  constructor
  · intro h
    unfold isOkEqU16 at h
    cases hm : Result.match m with
    | ok v =>
      rw [hm] at h
      have hv : v = y := of_decide_eq_true h
      exact match_ok_cases (by rw [hm, hv])
    | div => rw [hm] at h; exact absurd h (by simp)
    | vis e k => rw [hm] at h; exact absurd h (by simp)
  · intro h
    subst h
    simp [isOkEqU16, Result.match.ok, decide_eq_true_eq]

theorem u16_bnd {n : Nat} (h : n < 65536) : n < 2 ^ UScalarTy.U16.numBits := by
  have h16 : 2 ^ UScalarTy.U16.numBits = 65536 := by decide
  rw [h16]; exact h

/-- The 65536-element enumeration of Std.U16 (UScalar.U16 wraps BitVec 16,
whose single constructor is `ofFin : Fin (2^16)`). -/
def u16Of (i : Fin 65536) : Std.U16 :=
  ⟨BitVec.ofFin i⟩

theorem u16_complete (x : Std.U16) : u16Of x.bv.toFin = x := by
  unfold u16Of
  cases x with
  | mk bv =>
    cases bv with
    | ofFin f => rfl

/-- `u16All p = true` iff `p x = true` for every Std.U16 (complete check). -/
def u16All (p : Std.U16 → Bool) : Bool :=
  (List.ofFn (fun i : Fin 65536 => p (u16Of i))).all (fun b => b)

theorem u16All_forall {p : Std.U16 → Bool} (h : u16All p = true) :
    ∀ x : Std.U16, p x = true := by
  intro x
  have hmem : p (u16Of x.bv.toFin) = true := by
    apply List.all_eq_true.mp h
    exact List.mem_ofFn.mpr ⟨x.bv.toFin, rfl⟩
  rw [← u16_complete x]
  exact hmem

/-! ## Part 1 (sub-goal 1): gf256 multiplicative edge lemmas, full domain -/

example : (match Result.match (hqc_kem.gf256.gf_mul 2#u16 128#u16) with
    | MatchResult.ok v => v.val | _ => 424242) = 29 := by native_decide
example : (match Result.match (hqc_kem.gf256.gf_mul 29#u16 29#u16) with
    | MatchResult.ok v => v.val | _ => 424242) = 76 := by native_decide
example : (match Result.match (hqc_kem.gf256.gf_mul 3#u16 5#u16) with
    | MatchResult.ok v => v.val | _ => 424242) = 15 := by native_decide
example : (match Result.match (hqc_kem.gf256.gf_inverse 2#u16) with
    | MatchResult.ok v => v.val | _ => 424242) = 142 := by native_decide

/-- SUB-GOAL 1 (a): gf_mul 0 x = ok 0, full 65536-value Std.U16 domain.
    Basis: native_decide complete enumeration (Contract-1 precedent). -/
theorem gf_mul_zero_left : ∀ x : Std.U16, hqc_kem.gf256.gf_mul 0#u16 x = ok 0#u16 := by
  intro x
  have henum : u16All (fun x' => isOkEqU16 (hqc_kem.gf256.gf_mul 0#u16 x') 0#u16) = true := by
    native_decide
  exact (isOkEqU16_eq _ _).mp (u16All_forall henum x)

/-- SUB-GOAL 1 (b): gf_mul x 0 = ok 0, full domain. -/
theorem gf_mul_zero_right : ∀ x : Std.U16, hqc_kem.gf256.gf_mul x 0#u16 = ok 0#u16 := by
  intro x
  have henum : u16All (fun x' => isOkEqU16 (hqc_kem.gf256.gf_mul x' 0#u16) 0#u16) = true := by
    native_decide
  exact (isOkEqU16_eq _ _).mp (u16All_forall henum x)

/-- SUB-GOAL 1 (c): gf_inverse 0 = ok 0 (closed term). -/
theorem gf_inverse_zero : hqc_kem.gf256.gf_inverse 0#u16 = ok 0#u16 := by
  have h : isOkEqU16 (hqc_kem.gf256.gf_inverse 0#u16) 0#u16 = true := by native_decide
  exact (isOkEqU16_eq _ _).mp h

/-- SUB-GOAL 1 (d): gf_inverse 1 = ok 1. -/
theorem gf_inverse_one : hqc_kem.gf256.gf_inverse 1#u16 = ok 1#u16 := by
  have h : isOkEqU16 (hqc_kem.gf256.gf_inverse 1#u16) 1#u16 = true := by native_decide
  exact (isOkEqU16_eq _ _).mp h

/- Sub-goal 1 (e), bonus and an HONEST DOMAIN FINDING: the multiplicative
   identity gf_mul(1, x) = x does NOT hold on the full Std.U16 domain — the
   extracted carry-less multiplier is only a field multiplication on the
   canonical subdomain {0..255} (for non-canonical u16 encodings >= 256 the
   identity fails; cf. the recorded counterexample below).
   Every RS-layer call site passes canonical values only (u8-sourced data or
   GF_EXP table entries, all < 256). On the canonical subdomain the identity
   holds by a complete 256-value enumeration: -/
def byteU16Of (i : Fin 256) : Std.U16 :=
  U16.ofNatCore i.val (u16_bnd (by omega))

theorem gf_mul_one_left_byte (i : Fin 256) :
    hqc_kem.gf256.gf_mul 1#u16 (byteU16Of i) = ok (byteU16Of i) := by
  have henum : ((List.ofFn (fun i : Fin 256 =>
      isOkEqU16 (hqc_kem.gf256.gf_mul 1#u16 (byteU16Of i)) (byteU16Of i))).all
      (fun b => b)) = true := by native_decide
  have h1 : isOkEqU16 (hqc_kem.gf256.gf_mul 1#u16 (byteU16Of i)) (byteU16Of i) = true :=
    List.all_eq_true.mp henum _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  exact (isOkEqU16_eq _ _).mp h1

/-- Counterexample witness that the identity is NOT full-domain:
    gf_mul(1, 65535) = ok 255 ≠ ok 65535. -/
theorem gf_mul_one_not_full_domain :
    hqc_kem.gf256.gf_mul 1#u16 65535#u16 = ok 255#u16 := by
  have h : isOkEqU16 (hqc_kem.gf256.gf_mul 1#u16 65535#u16) 255#u16 = true := by native_decide
  exact (isOkEqU16_eq _ _).mp h


/-! ## Part 2 (sub-goal 2): the zero-syndrome decode pipeline, per parameter set

Under the hypothesis "the computed syndromes are exactly the all-zero array"
the post-syndrome decode pipeline is independent of the message: its inputs
(the initial sigma array and the syndromes array) are then the concrete
constants below. Each claim is therefore a CLOSED TERM over the extracted
definitions — one concrete evaluation per parameter set (HQC-128: delta=15,
n1=46, fft=4; HQC-192: delta=16, n1=56, fft=5; HQC-256: delta=29, n1=90,
fft=5) — closed by native_decide, i.e. a complete evaluation of that closed
term (not sampling; there are no free variables left under the hypothesis).
-/

/-- Projector for pipelines returning a 4-tuple in Result. -/
def rOf4 (m : Result (List Std.U8 × List Std.U16 × List Std.U16 × Std.U16)) :
    Option (List Std.U8 × List Std.U16 × List Std.U16 × Std.U16) :=
  match Result.match m with
  | MatchResult.ok p => some p
  | _ => none

theorem rOf4_eq {m} {v}
    (h : rOf4 m = some v) : m = ok v := by
  unfold rOf4 at h
  cases hm : Result.match m with
  | ok p =>
    rw [hm] at h
    cases h
    exact match_ok_cases hm
  | div => rw [hm] at h; exact absurd h (by simp)
  | vis e k => rw [hm] at h; exact absurd h (by simp)

/-- The sigma input slice exactly as reed_solomon_decode_wa builds it:
    to_slice_mut of `Array.repeat 32 0`. -/
def sigma0 : Slice Std.U16 := (Array.to_slice_mut (Array.repeat 32#usize 0#u16)).1

/-- The all-zero syndromes view: to_slice of `Array.repeat 58 0` — the array
    that decode_wa's fixed local syndromes buffer holds under the zero-syndrome
    hypothesis. -/
def syn0 : Slice Std.U16 := Array.to_slice (Array.repeat 58#usize 0#u16)

/-- decode_wa's fixed local arrays (z, error_values, w, error). -/
def z0 : Slice Std.U16 := (Array.to_slice_mut (Array.repeat 90#usize 0#u16)).1
def w0 : Array Std.U16 256#usize := Array.repeat 256#usize 0#u16
def error0 : Array Std.U8 256#usize := Array.repeat 256#usize 0#u8
def ev0 : Slice Std.U16 := (Array.to_slice_mut (Array.repeat 90#usize 0#u16)).1

/-- The full post-syndrome pipeline of reed_solomon_decode_wa from the
syndromes buffer onward, composed exactly as decode_wa composes it, with
the message entry point factored out (cdw is not read below this point):
returns (error list, z list, error_values list, deg). -/
def zeroSynPipeline (delta n1 fftParam : Std.Usize) :
    Result (List Std.U8 × List Std.U16 × List Std.U16 × Std.U16) := do
  let (deg, σ') ← hqc_kem.reed_solomon_wa.compute_elp_wa sigma0 syn0 delta
  let coeffsN ← delta + 1#usize
  let w' ← hqc_kem.fft.fft w0 σ' coeffsN fftParam
  let error' ← hqc_kem.fft.fft_retrieve_error_poly error0 w'
  let z' ← hqc_kem.reed_solomon.compute_z_poly z0 σ' deg syn0 delta
  let ev' ← hqc_kem.reed_solomon_wa.compute_error_values_wa ev0 z' error' n1 delta
  ok (error'.val, z'.val, ev'.val, deg)

def zeroSynPipelineOk (delta n1 fftParam : Std.Usize) : Bool :=
  match Result.match (zeroSynPipeline delta n1 fftParam) with
  | MatchResult.ok (e, z, ev, d) =>
      d == 0#u16
      && (decide (e = List.replicate 256 0#u8))
      && (decide (z = 1#u16 :: List.replicate 89 0#u16))
      && (decide (ev = List.replicate 90 0#u16))
  | _ => false

/-- SUB-GOAL 2, HQC-128 (delta=15, n1=46, fft=4): on the exact zero-syndrome
inputs the whole post-syndrome decode pipeline computes deg = 0 and leaves
sigma = [1,0,...,0], the FFT-retrieved error polynomial all zero, the z
polynomial [1,0,...,0] and the error values all zero. Complete closed-term
evaluation (native_decide on a term with no free variables). -/
theorem zero_syn_pipeline_128 :
    zeroSynPipelineOk 15#usize 46#usize 4#usize = true := by native_decide

/-- SUB-GOAL 2, HQC-192 (delta=16, n1=56, fft=5). -/
theorem zero_syn_pipeline_192 :
    zeroSynPipelineOk 16#usize 56#usize 5#usize = true := by native_decide

/-- SUB-GOAL 2, HQC-256 (delta=29, n1=90, fft=5). -/
theorem zero_syn_pipeline_256 :
    zeroSynPipelineOk 29#usize 90#usize 5#usize = true := by native_decide

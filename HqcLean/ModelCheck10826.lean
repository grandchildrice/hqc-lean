import Lfsr

open Aeneas Aeneas.Std Result ControlFlow Error

/-!
# Contract 3, extracted-vs-model fidelity spot-checks (intent i10826, item 3)

The list-level zero-syndrome theorem of `Lfsr.lean` (`lfsr_zero_syndrome` and
`zero_syndrome_128/192/256`, facts #10824) is stated over the functional
model `cwordOf` (LFSR register run + systematic tail copy). This file
empirically validates the MODEL FIDELITY of that abstraction against the
REAL extracted `Result`-monadic functions of the pinned RS-rooted extraction
(i10809/c3/HqcKem.lean, RustCrypto/KEMs hqc-kem
@9bcd024f0d18641e967ce1e05e86acad31b4ddaf):

  `reed_solomon_wa.reed_solomon_encode_wa`   (zeroing loop + LFSR + tail copy)
  `reed_solomon_wa.compute_syndromes_wa`     (syndrome fold)

For each of the three HQC parameter sets (via the crate's own hardcoded
generator tables `hqc_kem.params.RS_POLY_{128,192,256}`), and two
deterministic message families, we check with `native_decide`:

  (1) encoder fidelity: every codeword byte the extracted encoder produces
      equals the model `cwordOf` value at that position;
  (2) syndrome fidelity: every syndrome the extracted syndrome computation
      produces equals the model `xsum (tMul . betaE)` fold over the
      extracted codeword;
  (3) the ultimate property, sampled: all extracted syndromes are zero on
      the codeword the extracted encoder produced (the zero-error case of
      Contract 3's encoder side, spot-checked on concrete messages);
  (4) table agreement: Lfsr.lean's git-derived `RS_POLY_{128,192,256}`
      tables agree byte-for-byte with the crate's own extracted constants.

These checks are SAMPLING evidence for the model fidelity (the bridge
specs proper live in CopyLoops.lean / future work) — they are compiled
native_decide theorems over closed terms, not full-domain proofs.
-/

set_option maxHeartbeats 4000000

def us (n : Nat) : Std.Usize := ⟨BitVec.ofNat UScalarTy.Usize.numBits n⟩

def u8of (n : Nat) : Std.U8 := ⟨BitVec.ofNat 8 n⟩

/-- Deterministic pseudo-random message family (LCG-style). -/
def lcgMsg : Nat → Nat := fun i => (i * 73 + 29) % 256

/-- All-0xFF message family (maximal-garbage corner). -/
def ffMsg : Nat → Nat := fun _ => 255

def msgU16 (k : Nat) (f : Nat → Nat) : List Std.U16 :=
  (List.range k).map (fun i => cv (f i))

def msgU8 (k : Nat) (f : Nat → Nat) : List Std.U8 :=
  (List.range k).map (fun i => u8of (f i))

/-- Discharge the `Slice.from` length bound (proof passed in; closed
    call sites discharge it by native_decide). -/
def mkU8 (l : List Std.U8) (h : l.length ≤ Usize.max) : Slice Std.U8 := Slice.from l h
def mkU16 (l : List Std.U16) (h : l.length ≤ Usize.max) : Slice Std.U16 := Slice.from l h

/-- Combined driver: run the extracted encoder, then the extracted syndrome
    computation, and fold all three fidelity checks plus the zero-syndrome
    sample into one Bool. -/
def fullCheck (m k n1 delta : Nat) (g : Nat → Std.U16) (msg : List Std.U16)
    (msgU8l poly : List Std.U8) (hn1 : n1 ≤ Usize.max)
    (hm : msgU8l.length ≤ Usize.max) (hp : poly.length ≤ Usize.max) : Bool :=
  match Result.match (
    hqc_kem.reed_solomon_wa.reed_solomon_encode_wa
      (Slice.from (List.replicate n1 0#u8) (by simpa using hn1))
      (Slice.from msgU8l (by simpa using hm)) (us n1) (us k)
      (Slice.from poly (by simpa using hp))) with
  | MatchResult.ok cdw =>
    match Result.match (
      hqc_kem.reed_solomon_wa.compute_syndromes_wa
        (Slice.from (List.replicate 64 0#u16) (by native_decide)) cdw (us n1) (us delta)) with
    | MatchResult.ok ss =>
      -- (1) encoder fidelity
      ((List.range n1).all (fun j =>
          (UScalar.cast .U16 (cdw.val.getD j 0#u8)) == (cwordOf g msg m k j))) &&
      -- (2) syndrome fidelity
      ((List.range (2*delta)).all (fun i =>
          (ss.val.getD i 0#u16) ==
            (xsum (fun t => tMul (UScalar.cast .U16 (cdw.val.getD t 0#u8)) (betaE i t)) n1))) &&
      -- (3) all extracted syndromes are zero (the sampled ultimate property)
      ((List.range (2*delta)).all (fun i => (ss.val.getD i 0#u16) == 0#u16))
    | MatchResult.div => false
    | MatchResult.vis _ _ => false
  | MatchResult.div => false
  | MatchResult.vis _ _ => false

/-- Table agreement driver: Lfsr's table vs the crate's extracted constant. -/
def polyAgree {n : Std.Usize} (len : Nat) (l : List Std.U16) (a : Array Std.U8 n) : Bool :=
  (List.range len).all (fun q =>
    decide ((l.getD q 0#u16).val = (a.val.getD q 0#u8).val))

/-! ## Parameter set 128 (n1=46, k=16, m=30=2δ, δ=15) -/

theorem poly_agree_128 :
    polyAgree 31 RS_POLY_128 hqc_kem.params.RS_POLY_128 = true := by native_decide

theorem fidelity_128_lcg :
    fullCheck 30 16 46 15 (fun q => RS_POLY_128.getD q 0#u16)
      (msgU16 16 lcgMsg) (msgU8 16 lcgMsg)
      ((List.range 31).map (fun q => hqc_kem.params.RS_POLY_128.val.getD q 0#u8))
      (by native_decide) (by native_decide) (by native_decide) = true := by
  native_decide

theorem fidelity_128_ff :
    fullCheck 30 16 46 15 (fun q => RS_POLY_128.getD q 0#u16)
      (msgU16 16 ffMsg) (msgU8 16 ffMsg)
      ((List.range 31).map (fun q => hqc_kem.params.RS_POLY_128.val.getD q 0#u8))
      (by native_decide) (by native_decide) (by native_decide) = true := by
  native_decide

/-! ## Parameter set 192 (n1=56, k=24, m=32=2δ, δ=16) -/

theorem poly_agree_192 :
    polyAgree 33 RS_POLY_192 hqc_kem.params.RS_POLY_192 = true := by native_decide

theorem fidelity_192_lcg :
    fullCheck 32 24 56 16 (fun q => RS_POLY_192.getD q 0#u16)
      (msgU16 24 lcgMsg) (msgU8 24 lcgMsg)
      ((List.range 33).map (fun q => hqc_kem.params.RS_POLY_192.val.getD q 0#u8))
      (by native_decide) (by native_decide) (by native_decide) = true := by
  native_decide

theorem fidelity_192_ff :
    fullCheck 32 24 56 16 (fun q => RS_POLY_192.getD q 0#u16)
      (msgU16 24 ffMsg) (msgU8 24 ffMsg)
      ((List.range 33).map (fun q => hqc_kem.params.RS_POLY_192.val.getD q 0#u8))
      (by native_decide) (by native_decide) (by native_decide) = true := by
  native_decide

/-! ## Parameter set 256 (n1=90, k=32, m=58=2δ, δ=29) -/

theorem poly_agree_256 :
    polyAgree 59 RS_POLY_256 hqc_kem.params.RS_POLY_256 = true := by native_decide

theorem fidelity_256_lcg :
    fullCheck 58 32 90 29 (fun q => RS_POLY_256.getD q 0#u16)
      (msgU16 32 lcgMsg) (msgU8 32 lcgMsg)
      ((List.range 59).map (fun q => hqc_kem.params.RS_POLY_256.val.getD q 0#u8))
      (by native_decide) (by native_decide) (by native_decide) = true := by
  native_decide

theorem fidelity_256_ff :
    fullCheck 58 32 90 29 (fun q => RS_POLY_256.getD q 0#u16)
      (msgU16 32 ffMsg) (msgU8 32 ffMsg)
      ((List.range 59).map (fun q => hqc_kem.params.RS_POLY_256.val.getD q 0#u8))
      (by native_decide) (by native_decide) (by native_decide) = true := by
  native_decide

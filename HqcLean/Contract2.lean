import HqcKem.Funs
open Aeneas Aeneas.Std Result

-- ============================================================
-- CONTRACT 2 (goal #10773, intent i10790)
--   ∀ m (256 bytes) and error patterns e with Hamming weight < X,
--   reed_muller_decode(reed_muller_encode(m) XOR e) = m,
--   with X = 31 = floor((dmin(RM(1,7)) - 1)/2) = floor((64-1)/2).
--   Basis: spec §3.4 gives RM(1,7) = [128,8,64]; standard RM(1,m)
--   fact dmin = 2^(m-1) = 64.  Corrects the goal's "X=32": a
--   weight-32 error can sit at a distance-32 tie between two
--   codewords (dmin 64), so 32 is NOT guaranteed (fact 10781).
--   FULL EXHAUSTIVE PROOF IS NOT CLAIMED: the space
--   Σ_{w<31} C(128,w)*256 is astronomically large.  What follows is
--   a bounded, labeled subset executed live against the
--   Charon->Aeneas-extracted hqc_kem.reed_muller core
--   (encode_single / expand_and_sum_at / find_peaks, KEMs
--   @9bcd024f0d18641e967ce1e05e86acad31b4ddaf) plus the labeled
--   hand-written driver glue from Contract 1 (fact 10788/10789).
-- ============================================================

def hpassLoop (src dst : Array I16 128#usize) (i fuel : Nat) :
    Result (Array I16 128#usize) :=
  if h : (2*i + 1 < 128 && i + 64 < 128) && fuel != 0 then do
    let a0 ← src.index_usize ((2*i)#usize)
    let a1 ← src.index_usize ((2*i + 1)#usize)
    let s ← lift (a0.wrapping_add a1)
    let d ← lift (a0.wrapping_sub a1)
    let dst1 ← dst.update ((i : Nat)#usize) s
    let dst2 ← dst1.update ((i + 64 : Nat)#usize) d
    hpassLoop src dst2 (i + 1) (fuel - 1)
  else ok dst
termination_by fuel
decreasing_by (simp at h; omega)

def hadamard7 (src : Array I16 128#usize) (n : Nat) :
    Result (Array I16 128#usize) :=
  if hn : n == 0 then ok src
  else do
    let hh ← hpassLoop src (Array.repeat 128#usize 0#i16) 0 64
    hadamard7 hh (n - 1)
termination_by n
decreasing_by
  have h0 : 0 < n := Nat.pos_of_ne_zero (fun hc => hn (by simp [hc]))
  omega

-- [HAND-WRITTEN-FALLBACK glue, same fidelity anchor as Contract 1:
--  cargo test ...workaround_matches_original_256x3, 768/768, fact 10788]
def mkMask (b : Nat) : Result U64 := UScalar.shiftLeft 1#u64 (b % 64)

def applyFlips (lc : Array U64 900#usize) (fs : List (Nat × Nat)) :
    Result (Array U64 900#usize) :=
  match fs with
  | [] => ok lc
  | (w, b) :: rest => do
    let old ← lc.index_usize ((w % 900)#usize)
    let msk ← mkMask b
    let nv ← lift (UScalar.xor old msk)
    let lc' ← lc.update ((w % 900 : Nat)#usize) nv
    applyFlips lc' rest

-- error symbol block = words 0..5 of the 900-word codeword:
-- 6 words = 384 bits = 3 duplicated copies of the 128-bit RM(1,7)
-- codeword of symbol 0 (HQC-128 shape, mult=3, expand rem=276).
-- copy k occupies words 2k..2k+1; logical bit j of copy k is
-- word 2k + j/64, bit j%64.

def C2 (m : U8) (fs : List (Nat × Nat)) : Result U8 := do
  let cw ← hqc_kem.reed_muller.encode_single m
  let c0 ← cw.index_usize 0#usize
  let c1 ← cw.index_usize 1#usize
  let lc0 : Array U64 900#usize := Array.repeat 900#usize 0#u64
  let lc1 ← lc0.update 0#usize c0
  let lc2 ← lc1.update 1#usize c1
  let lc3 ← lc2.update 2#usize c0
  let lc4 ← lc3.update 3#usize c1
  let lc5 ← lc4.update 4#usize c0
  let lc6 ← lc5.update 5#usize c1
  let lc7 ← applyFlips lc6 fs
  let ed ← hqc_kem.reed_muller.expand_and_sum_at
    (Array.repeat 128#usize 0#i16) lc7 0#usize 276#usize 3#usize
  let t ← hadamard7 ed 7
  let t0 ← t.index_usize 0#usize
  let t0' ← lift (t0.wrapping_sub 192#i16)
  let t1 ← t.update 0#usize t0'
  hqc_kem.reed_muller.find_peaks t1 3#usize

def C2ok (m : U8) (fs : List (Nat × Nat)) : Bool :=
  match (Result.match (C2 m fs)) with
  | .ok v => v.bv == m.bv
  | _ => false

theorem bnd {n : Nat} (h : n < 256) : n < 2 ^ UScalarTy.U8.numBits := by
  have h8 : 2 ^ UScalarTy.U8.numBits = 256 := by decide
  rw [h8]; exact h

def byteOf (i : Fin 256) : U8 := U8.ofNatCore i.val (bnd (by omega))
def m0 : U8 := byteOf ⟨0, by omega⟩
def m1 : U8 := byteOf ⟨1, by omega⟩
def m85 : U8 := byteOf ⟨85, by omega⟩
def m170 : U8 := byteOf ⟨170, by omega⟩
def m255 : U8 := byteOf ⟨255, by omega⟩

-- ---- deterministic pattern generators -----------------------
-- logical bits: distinct for distinct i (< 128) since gcd(113,128)=1
def bitsFor (w : Nat) (s : Nat) : List Nat :=
  (List.range (w % 129)).map (fun i => (s + i*113) % 128)

def lcg (s : Nat) : Nat := (s * 1664525 + 1013904223) % 16777216
def lcgIter (s : Nat) (k : Nat) : Nat := match k with | 0 => s | (k+1) => lcgIter (lcg s) k
def seedAt (base : Nat) (k : Nat) : Nat := lcgIter (base % 16777216) k

-- flip logical bit j in ALL 3 duplicated copies (own total weight 3 per logical bit)
def flipsAll (j : Nat) : List (Nat × Nat) :=
  [(j/64, j%64), (2 + j/64, j%64), (4 + j/64, j%64)]
-- flip logical bit j in copy k only
def flipsCopy (k j : Nat) : List (Nat × Nat) := [(2*(k%3) + j/64, j%64)]
-- per-copy weight w: same logical bits in all 3 copies (own total weight 3w)
def flipsAllW (w : Nat) (s : Nat) : List (Nat × Nat) :=
  (bitsFor w s).flatMap flipsAll
-- per-copy weight w concentrated in copy 0 only (own total weight w);
-- adversarial: all error mass on one copy, other two clean
def flipsCopy0W (w : Nat) (s : Nat) : List (Nat × Nat) :=
  (bitsFor w s).map (fun j => (j/64, j%64))

def msgs4 : List (Fin 256) := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨85, by omega⟩, ⟨255, by omega⟩]
def msgs8 : List (Fin 256) :=
  [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨37, by omega⟩, ⟨85, by omega⟩,
   ⟨128, by omega⟩, ⟨170, by omega⟩, ⟨222, by omega⟩, ⟨255, by omega⟩]

-- ---- Family A: EXHAUSTIVE single logical bit (own w=3), 4 msgs × 128 bits
theorem famA : ((List.range 128).all
  (fun b => (msgs4.all (fun i => C2ok (byteOf i) (flipsAll b))))) = true := by native_decide

-- ---- Family B: sampled per-copy weight 2 (boundary family, own w=6), 8 msgs × 8 seeds
theorem famB : ((List.range 8).all
  (fun k => (msgs8.all (fun i => C2ok (byteOf i) (flipsAllW 2 (seedAt 987654321 k)))))) = true := by native_decide

-- ---- Family C: seeded sampling per-copy weights 3..30, 4 msgs × 4 seeds × 10 weights
def cWeights : List Nat := [3,6,9,12,15,18,21,24,27,30]
theorem famC : ((cWeights.zipIdx).all
  (fun p => (List.range 4).all
    (fun k => (msgs4.all (fun i =>
      C2ok (byteOf i) (flipsAllW p.1 (seedAt (424243 + 7777*p.2) k))))))) = true := by native_decide

-- ---- Family D: concentrated errors — entire weight in copy 0 only
def dCases : List (Nat × Nat) := [(1,11),(16,22),(31,33),(32,44)]
def famDconcentrated : Bool :=
  dCases.all (fun p => (msgs4.all (fun i =>
    C2ok (byteOf i) (flipsCopy0W p.1 (seedAt p.2 1)))))
def famDtailseeded : Bool :=
  dCases.all (fun p => C2ok (byteOf ⟨200, by omega⟩) (List.map (fun j => (j/64, j%64)) (bitsFor p.1 p.2)))

theorem famD : (famDconcentrated && famDtailseeded) = true := by native_decide

-- ---- Family E: boundary, bits 0..30 (per-copy w=31) and 0..31 (per-copy w=32)
def famE31 : Bool := (msgs8.all (fun i => C2ok (byteOf i) (flipsAllW 31 0)))
def famE32 : Bool := (msgs8.all (fun i => C2ok (byteOf i) (flipsAllW 32 0)))
-- concentrated w=32 in one copy (still inside two-clean-copies regime)
def famE32c : Bool := (msgs8.all (fun i => C2ok (byteOf i) (flipsCopy0W 32 0)))

#eval famE31
#eval famE32
#eval famE32c

-- ---- Family 0 (sanity anchor): zero-error, full 256-byte domain through the SAME driver
theorem famZero : ((List.ofFn (fun i : Fin 256 => C2ok (byteOf i) [])).all id) = true := by native_decide

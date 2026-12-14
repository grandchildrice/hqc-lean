import HqcKem
import Aeneas
open Aeneas Aeneas.Std Result ControlFlow Error

/-!
# Contract 3, continuation (intent i10815, goal #10803) — Layer 1

The GF(256) "fast algebra layer" over the EXTRACTED tables (`hqc_kem.gf256.GF_EXP` /
`GF_LOG` of the RS-rooted extraction in i10809/c3/HqcKem.lean, KEMs hqc-kem
@ 9bcd024f0d18641e967ce1e05e86acad31b4ddaf):

1. characterize the extracted bitwise `gf256.gf_mul` on the CANONICAL domain
   (values < 256) by its log/antilog table identity
   `gf_mul x y = GF_EXP[(GF_LOG x + GF_LOG y) % 255]` (zero special-cased to 0),
   via native_decide over the complete 256 x 256 canonical square
   (Contract-1 precedent; the all-canonical invariant is carried as an explicit
   hypothesis — fact #10811: gf_mul is a field multiplication ONLY there, and
   every RS-layer call site passes canonical values);
2. derive from the table identity: commutativity, associativity (via log/antilog
   roundtrips + Nat mod arithmetic, no 256^3 enumeration), multiplicative
   identity, and the GF_EXP addition law `GF_EXP[(i+j)%255] = GF_EXP[i]*GF_EXP[j]`;
3. distributivity over xor over the full canonical cube, by native_decide over a
   precomputed 256x256 multiplication cube (top-level driver with let-bound
   tables and Nat-recursive enumeration — allocation-free sweep of all
   2^24 triples).

Evaluation discipline (as in i10809/c3/Contract3.lean): `native_decide` closes
properties by *compiled* evaluation; an exhaustive enumeration over a full
finite domain (all 256 canonical values, all 255 exponent indices, the full
256^3 canonical cube) is a COMPLETE case analysis, not sampling. Kernel
`decide` cannot unfold Aeneas partial_fixpoint definitions, so evaluation
proofs must be native_decide (fact #10811, verified there).
-/

/-! ## Part 0: bridges (adapted from i10809/c3/Contract3.lean) -/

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

/-- Nat-indexed complete enumeration driver over `i < n`.
    Structural recursion on a Nat fuel; allocations stay O(1) per step
    (contrast List.ofFn, which would build 16.7M-element lists in the cube
    check below). -/
def natAll (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | n+1 => p n && natAll n p

theorem natAll_forall {n : Nat} {p : Nat → Bool} (h : natAll n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    simp only [natAll, Bool.and_eq_true] at h
    obtain ⟨hn, hrest⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact ih hrest i hlt
    · subst heq; exact hn

/-! ## Part 1: canonical values, xor laws -/

/-- Embed a Nat as Std.U16 (BitVec 16, truncating). -/
def cv (i : Nat) : Std.U16 := ⟨BitVec.ofNat 16 i⟩

theorem cv_val (i : Nat) : (cv i).val = i % 65536 := by
  simp only [cv, UScalar.val]
  exact BitVec.toNat_ofNat i 16

/-- cv behaves as the identity embedding on any value below 65536. -/
theorem cv_val_lt {i : Nat} (h : i < 65536) : (cv i).val = i := by
  rw [cv_val, Nat.mod_eq_of_lt h]

/-- Every Std.U16 equals `cv` of its value. -/
theorem u16_eq_cv (x : Std.U16) : cv x.val = x := by
  apply UScalar.val_eq_imp
  have hisLt : x.bv.toNat < 65536 := by
    have h := x.bv.isLt
    have h2 : (2:Nat) ^ 16 = 65536 := by decide
    rw [h2] at h
    exact h
  have hlt : x.val < 65536 := hisLt
  rw [cv_val, Nat.mod_eq_of_lt hlt]

theorem cv_zero : cv 0 = 0#u16 := by native_decide
theorem cv_one : cv 1 = 1#u16 := by native_decide

/-- Canonical predicate: the RS-layer call sites only pass values < 256. -/
def canonical (x : Std.U16) : Prop := x.val < 256

theorem u16_zero_val : (0#u16 : Std.U16).val = 0 := by native_decide
theorem u16_one_val : (1#u16 : Std.U16).val = 1 := by native_decide

/-- xor laws on the full Std.U16 domain, by transfer to Nat xor via
    `BitVec.toNat_xor` and `UScalar.val_eq_imp` (rfl-level, full 65536-value
    domain, no enumeration needed). -/
theorem u16_xor_comm (x y : Std.U16) : x ^^^ y = y ^^^ x := by
  apply UScalar.val_eq_imp
  simp only [UScalar.val, UScalar.bv_xor, BitVec.toNat_xor]
  rw [Nat.xor_comm]

theorem u16_xor_assoc (x y z : Std.U16) : x ^^^ (y ^^^ z) = (x ^^^ y) ^^^ z := by
  apply UScalar.val_eq_imp
  simp only [UScalar.val, UScalar.bv_xor, BitVec.toNat_xor]
  rw [Nat.xor_assoc]

theorem u16_xor_self (x : Std.U16) : x ^^^ x = 0#u16 := by
  apply UScalar.val_eq_imp
  rw [u16_zero_val]
  simp only [UScalar.val, UScalar.bv_xor, BitVec.toNat_xor]
  rw [Nat.xor_self]

theorem u16_xor_zero (x : Std.U16) : x ^^^ 0#u16 = x := by
  apply UScalar.val_eq_imp
  simp only [UScalar.val, UScalar.bv_xor, BitVec.toNat_xor]
  have h0 : 0#u16.bv.toNat = 0 := u16_zero_val
  rw [h0, Nat.xor_zero]

/-- Canonical-square enumeration driver (complete, 256 x 256). -/
def byte2All (p : Std.U16 → Std.U16 → Bool) : Bool :=
  natAll 256 (fun a => natAll 256 (fun b => p (cv a) (cv b)))

theorem byte2All_forall {p : Std.U16 → Std.U16 → Bool} (h : byte2All p = true) :
    ∀ x y : Std.U16, x.val < 256 → y.val < 256 → p x y = true := by
  intro x y hx hy
  have h1 : natAll 256 (fun b => p (cv x.val) (cv b)) = true :=
    natAll_forall h (x.val) hx
  have h2 : p (cv x.val) (cv y.val) = true := natAll_forall h1 (y.val) hy
  rw [← u16_eq_cv x, ← u16_eq_cv y]
  exact h2

/-- The canonical domain is closed under xor (complete 256 x 256 enumeration). -/
theorem u16_xor_canonical {x y : Std.U16} (hx : x.val < 256) (hy : y.val < 256) :
    (x ^^^ y).val < 256 := by
  have h : byte2All (fun a b => decide ((a ^^^ b).val < 256)) = true := by
    native_decide
  have := byte2All_forall h x y hx hy
  exact of_decide_eq_true this

/-! ## Part 2: the extracted tables, fast lookups, the table identity -/

/-- Fast lookup into the extracted GF_EXP table (258 entries; all uses carry
    an index bound). -/
def E (i : Nat) : Std.U16 := hqc_kem.gf256.GF_EXP.val.getD i 0#u16

/-- Fast lookup into the extracted GF_LOG table (256 entries). -/
def L (v : Nat) : Std.U16 := hqc_kem.gf256.GF_LOG.val.getD v 0#u16

/-- Table multiplication: the log/antilog characterization of gf_mul.
    `GF_LOG[0] = 0` by the crate's convention, so the table identity
    special-cases zero operands (gf256.rs comment: `gf_log[0] = 0`). -/
def tMul (x y : Std.U16) : Std.U16 :=
  if x = 0#u16 ∨ y = 0#u16 then 0#u16
  else E (((L x.val).val + (L y.val).val) % 255)

example : tMul 2#u16 128#u16 = 29#u16 := by native_decide
example : tMul 29#u16 29#u16 = 76#u16 := by native_decide
example : tMul 3#u16 5#u16 = 15#u16 := by native_decide

theorem L_zero : (L 0).val = 0 := by native_decide
theorem E_zero : (E 0).val = 1 := by native_decide
theorem L_one : (L 1).val = 0 := by native_decide


/-- **TABLE IDENTITY** (sub-goal (3), step 1): the extracted bitwise
    carry-less `gf256.gf_mul` agrees with the log/antilog table
    multiplication on the full canonical square (complete 256 x 256
    enumeration, 65536 evaluations of the extracted gf_mul). -/
theorem gf_mul_eq_tMul : ∀ x y : Std.U16, x.val < 256 → y.val < 256 →
    hqc_kem.gf256.gf_mul x y = ok (tMul x y) := by
  intro x y hx hy
  have h : byte2All (fun a b => isOkEqU16 (hqc_kem.gf256.gf_mul a b) (tMul a b)) = true := by
    native_decide
  exact (isOkEqU16_eq _ _).mp (byte2All_forall h x y hx hy)

/-! ## Part 3: table-level facts (bounds, roundtrips, addition law) -/

/-- All GF_LOG entries on canonical inputs are exponent indices < 255
    (complete 256-value enumeration). -/
theorem L_lt : ∀ v : Nat, v < 256 → (L v).val < 255 := by
  intro v hv
  have h : natAll 256 (fun v => decide ((L v).val < 255)) = true := by native_decide
  exact of_decide_eq_true (natAll_forall h v hv)

/-- All GF_EXP entries are canonical values < 256 (complete 258-entry
    enumeration). -/
theorem E_canonical : ∀ i : Nat, i < 258 → (E i).val < 256 := by
  intro i hi
  have h : natAll 258 (fun i => decide ((E i).val < 256)) = true := by native_decide
  exact of_decide_eq_true (natAll_forall h i hi)

/-- **Roundtrip 1** (`log of antilog`): for every exponent index e < 255,
    `log (GF_EXP[e]) = e` (complete 255-value enumeration). -/
theorem roundtrip_log_exp : ∀ e : Nat, e < 255 → (L (E e).val).val = e := by
  intro e he
  have h : natAll 255 (fun e => decide ((L (E e).val).val = e)) = true := by native_decide
  exact of_decide_eq_true (natAll_forall h e he)

/-- **Roundtrip 2** (`antilog of log`): for every canonical value v,
    v = 0 or `GF_EXP[log v] = v` (complete 256-value enumeration). -/
theorem roundtrip_exp_log : ∀ v : Nat, v < 256 →
    v = 0 ∨ (E (L v).val).val = v := by
  intro v hv
  have h : natAll 256 (fun v => decide (v = 0 ∨ (E (L v).val).val = v)) = true := by
    native_decide
  exact of_decide_eq_true (natAll_forall h v hv)

/-- Every GF_EXP entry with index < 255 is nonzero. -/
theorem E_ne_zero : ∀ e : Nat, e < 255 → (E e).val ≠ 0 := by
  intro e he h0
  have h1 : (L (E e).val).val = e := roundtrip_log_exp e he
  rw [h0, L_zero] at h1
  subst h1
  rw [E_zero] at h0
  omega

/-- **Addition law**: the table product of two table powers is the table power
    of the exponent sum (complete 255 x 255 enumeration, 65025 evaluations). -/
theorem tMul_exp_add : ∀ i j : Nat, i < 255 → j < 255 →
    (tMul (E i) (E j)).val = (E ((i + j) % 255)).val := by
  intro i j hi hj
  have h : natAll 255 (fun i => natAll 255 (fun j =>
      decide (((tMul (E i) (E j)).val) = ((E ((i + j) % 255)).val)))) = true := by
    native_decide
  have h1 : natAll 255 (fun j =>
      decide (((tMul (E i) (E j)).val) = ((E ((i + j) % 255)).val))) = true :=
    natAll_forall h i hi
  exact of_decide_eq_true (natAll_forall h1 j hj)

/-! ## Part 4: the ring layer over `tMul` -/

theorem tMul_zero_left (y : Std.U16) : tMul 0#u16 y = 0#u16 := by
  simp [tMul]

theorem tMul_zero_right (x : Std.U16) : tMul x 0#u16 = 0#u16 := by
  simp [tMul]

/-- tMul's output is always canonical (the E index is reduced mod 255 < 258 and
    E entries are < 256; zero outputs are canonical too) — holds on the FULL
    u16 domain, no canonicality needed on the inputs. -/
theorem tMul_canonical (x y : Std.U16) : (tMul x y).val < 256 := by
  unfold tMul
  split
  · native_decide
  · apply E_canonical
    have hb : (0:Nat) < 255 := by omega
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hb) (by omega)

/-- tMul of nonzero canonical operands is nonzero (via E_ne_zero). -/
theorem tMul_ne_zero {x y : Std.U16} (hx : x.val < 256) (hy : y.val < 256)
    (hx0 : x ≠ 0#u16) (hy0 : y ≠ 0#u16) : tMul x y ≠ 0#u16 := by
  intro h
  have hc := tMul_canonical x y
  have hval : (tMul x y).val = 0 := by rw [h, u16_zero_val]
  have : tMul x y = E (((L x.val).val + (L y.val).val) % 255) := by
    unfold tMul
    rw [if_neg (fun hc2 => hc2.elim hx0 hy0)]
  rw [this] at hval
  exact E_ne_zero _ (Nat.mod_lt _ (by omega)) hval

/-- Multiplicative identity on canonical values. -/
theorem tMul_one_left : ∀ x : Std.U16, x.val < 256 → tMul 1#u16 x = x := by
  intro x hx
  by_cases hx0 : x = 0#u16
  · rw [hx0]
    exact tMul_zero_left (0#u16 : Std.U16)
  · have hone : (1#u16 : Std.U16) ≠ 0#u16 := by native_decide
    unfold tMul
    rw [if_neg (fun hc => hc.elim hone hx0)]
    rw [u16_one_val, L_one, Nat.zero_add, Nat.mod_eq_of_lt (L_lt x.val hx)]
    have hrt := roundtrip_exp_log x.val hx
    rcases hrt with hv | hv
    · exfalso
      apply hx0
      rw [← u16_eq_cv x, hv, cv_zero]
    · calc E (L x.val) = cv (E (L x.val)).val := (u16_eq_cv _).symm
        _ = cv x.val := by rw [hv]
        _ = x := u16_eq_cv x

/-- Commutativity of the table multiplication (full domain, from Nat.add_comm). -/
theorem tMul_comm (x y : Std.U16) : tMul x y = tMul y x := by
  unfold tMul
  by_cases hx : x = 0#u16
  · rw [hx]; simp
  · by_cases hy : y = 0#u16
    · rw [hy]; simp
    · have h : (((L y.val).val + (L x.val).val) % 255)
              = (((L x.val).val + (L y.val).val) % 255) := by rw [Nat.add_comm]
      by_cases hxy : x = 0#u16 ∨ y = 0#u16
      · rw [if_pos hxy, if_pos (hxy.symm : y = 0#u16 ∨ x = 0#u16)]
      · rw [if_neg hxy, if_neg (fun hc => hxy hc.symm), h]

/-- Associativity of the table multiplication on canonical values (derived
    from the table identity + roundtrip 1 + Nat mod arithmetic; no 256^3
    enumeration). -/
theorem tMul_assoc : ∀ x y z : Std.U16, x.val < 256 → y.val < 256 → z.val < 256 →
    tMul (tMul x y) z = tMul x (tMul y z) := by
  intro x y z hx hy hz
  by_cases hx0 : x = 0#u16
  · simp only [hx0, tMul_zero_left, tMul_zero_right]
  · by_cases hy0 : y = 0#u16
    · simp only [hy0, tMul_zero_left, tMul_zero_right]
    · by_cases hz0 : z = 0#u16
      · simp only [hz0, tMul_zero_left, tMul_zero_right]
      · have hxy : tMul x y = E (((L x.val).val + (L y.val).val) % 255) := by
          unfold tMul
          rw [if_neg (fun hc => hc.elim hx0 hy0)]
        have hyz : tMul y z = E (((L y.val).val + (L z.val).val) % 255) := by
          unfold tMul
          rw [if_neg (fun hc => hc.elim hy0 hz0)]
        have hs : ((L x.val).val + (L y.val).val) % 255 < 255 := Nat.mod_lt _ (by omega)
        have ht : ((L y.val).val + (L z.val).val) % 255 < 255 := Nat.mod_lt _ (by omega)
        have hEs : E (((L x.val).val + (L y.val).val) % 255) ≠ 0#u16 :=
          fun h => E_ne_zero _ hs (by rw [h, u16_zero_val])
        have hEt : E (((L y.val).val + (L z.val).val) % 255) ≠ 0#u16 :=
          fun h => E_ne_zero _ ht (by rw [h, u16_zero_val])
        rw [hxy, hyz]

        have lhs : tMul (E (((L x.val).val + (L y.val).val) % 255)) z
            = E (((((L x.val).val + (L y.val).val) % 255) + (L z.val).val) % 255) := by
          unfold tMul
          rw [if_neg (fun hc => hc.elim hEs hz0)]
          rw [roundtrip_log_exp _ hs]
        have rhs : tMul x (E (((L y.val).val + (L z.val).val) % 255))
            = E (((L x.val).val + (((L y.val).val + (L z.val).val) % 255)) % 255) := by
          unfold tMul
          rw [if_neg (fun hc => hc.elim hx0 hEt)]
          rw [roundtrip_log_exp _ ht]
        rw [lhs, rhs]
        congr 1
        omega

/-! ## Part 5: distributivity over xor — the full canonical cube -/

/-- The 256 x 256 multiplication cube (built once per driver invocation;
    indices are canonical values, entries are tMul (cv a) (cv x)). -/
def mulCube : Array (Array Std.U16) :=
  Array.ofFn (fun a : Fin 256 => Array.ofFn (fun x : Fin 256 => tMul (cv a.val) (cv x.val)))

/-- Bounded 2-D lookup into the cube. -/
def c2get (t : Array (Array Std.U16)) (i j : Nat) : Std.U16 :=
  t.getD i #[] |>.getD j 0#u16

/-- Cube entries equal tMul (proper): complete 256 x 256 enumeration
    (65536 recomputations of tMul). -/
theorem c2get_tMul : ∀ a x : Nat, a < 256 → x < 256 →
    c2get mulCube a x = tMul (cv a) (cv x) := by
  intro a x ha hx
  have h : natAll 256 (fun i => natAll 256 (fun j =>
      decide (c2get mulCube i j = tMul (cv i) (cv j)))) = true := by native_decide
  have h1 : natAll 256 (fun j =>
      decide (c2get mulCube a j = tMul (cv a) (cv j))) = true :=
    natAll_forall h a ha
  exact of_decide_eq_true (natAll_forall h1 x hx)

/-- One distributivity check against a given cube. -/
def distrCheck (cube : Array (Array Std.U16)) (a x y : Nat) : Bool :=
  decide (c2get cube a ((cv x ^^^ cv y).val)
      = (c2get cube a x) ^^^ (c2get cube a y))

/-- The complete canonical-cube sweep for left-distributivity of tMul over
    xor. The cube is passed as a function argument so it is built exactly
    once per sweep (native evaluation of the argument term happens once);
    16 777 216 checks through O(1)-ish core-Array lookups, Nat-recursive
    enumeration, zero List allocations. -/
def distrDriverAux (cube : Array (Array Std.U16)) : Bool :=
  natAll 256 (fun a => natAll 256 (fun x => natAll 256 (fun y => distrCheck cube a x y)))

theorem distrDriverAux_true : distrDriverAux mulCube = true := by native_decide

/-- **LEFT-DISTRIBUTIVITY of the table multiplication over xor** on the full
    canonical domain: 256^3 = 16 777 216 exhaustive checks (the cube sweep
    above). -/
theorem tMul_xor_distrib : ∀ a x y : Std.U16, a.val < 256 → x.val < 256 → y.val < 256 →
    tMul a (x ^^^ y) = (tMul a x) ^^^ (tMul a y) := by
  intro a x y ha hx hy
  have hxy : (x ^^^ y).val < 256 := u16_xor_canonical hx hy
  have h1 : natAll 256 (fun x' =>
      natAll 256 (fun y' => distrCheck mulCube a.val x' y')) = true :=
    natAll_forall distrDriverAux_true a.val ha
  have h2 : natAll 256 (fun y' => distrCheck mulCube a.val x.val y') = true :=
    natAll_forall h1 x.val hx
  have h3 : distrCheck mulCube a.val x.val y.val = true := natAll_forall h2 y.val hy
  unfold distrCheck at h3
  rw [u16_eq_cv x, u16_eq_cv y] at h3
  have h4 : c2get mulCube a.val ((x ^^^ y).val)
      = (c2get mulCube a.val x.val) ^^^ (c2get mulCube a.val y.val) :=
    of_decide_eq_true h3
  rw [c2get_tMul a.val x.val ha hx, c2get_tMul a.val y.val ha hy,
      c2get_tMul a.val ((x ^^^ y).val) ha hxy] at h4
  rw [u16_eq_cv a, u16_eq_cv x, u16_eq_cv y, u16_eq_cv (x ^^^ y)] at h4
  exact h4

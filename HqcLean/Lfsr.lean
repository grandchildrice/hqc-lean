import Layer1
open Aeneas Aeneas.Std Result ControlFlow Error

/-!
# Contract 3, sub-goal (3): the encoder-side zero-syndrome lemma (intent i10823)

This file formalizes fact #10821's complete derivation of the NEVER-CLOSED
algebraic step of Contract 3's encoder side: **the systematic LFSR encoder
produces codewords whose syndromes all vanish, for ALL messages, by
induction on the LFSR steps** — no enumeration of the 256^k message space.

Layer stack (all over the pinned RS-rooted extraction `i10809/c3/HqcKem.lean`
of RustCrypto/KEMs hqc-kem @ 9bcd024f0d18641e967ce1e05e86acad31b4ddaf):

* `Layer1.lean` (fact #10818, compiled green, untouched this round): the
  GF(256) commutative-ring layer over the extracted `GF_EXP`/`GF_LOG` tables
  (`tMul` = the table multiplication, equal to the extracted bitwise
  `gf256.gf_mul` on the canonical square).
* this file: the list-level LFSR algebra — pure Lean math over functions
  `Nat → Std.U16` with the Layer1 ring lemmas, plus the three per-parameter-set
  root conditions (closed by native_decide over the crate's own hardcoded
  generator-polynomial tables, params.rs lines 67-85) and the three
  full-generality zero-syndrome theorems.

The list-level model mirrors the extracted loop bodies exactly
(`reed_solomon_encode_wa_loop1*` chain): register = cdw[0..m), gate feedback
`gate = msg[k-1-s] ^^^ r[m-1]`, simultaneous update
`r'[0] = gate*g[0]`, `r'[j] = r[j-1] ^^^ gate*g[j]` for j in [1,m), tail copy
`cdw[m+i] = msg[i]`; syndrome fold `syn_i = xor_{j<n1} gf_mul(cdw[j],
GF_EXP[((i+1)*j) % 255])` (compute_syndromes_wa, incl. the j=0 trailing-xor
term `cdw[0] = gf_mul(cdw[0], GF_EXP[0])`).

SCOPE/HONESTY: the theorems are over this list/function-level model.
Bridging them to the extracted `Result`-monadic loop functions (Pattern-B
`loop.spec_decr_nat` specs for encode_wa_loop1 / compute_syndromes_wa) is
developed separately in `CopyLoops.lean` and remains partial; a conditional
or full roundtrip theorem above the extracted definitions is NOT claimed
here. See the facts recorded with this intent.
-/

/-! ## Part 0: GF_EXP periodicity (fact #10821's one missing small piece) -/

/-- The extracted 258-entry antilog table is periodic with period 255:
    `GF_EXP[e] = GF_EXP[e % 255]` — complete 258-index enumeration. -/
theorem E_periodic : ∀ e : Nat, e < 258 → E e = E (e % 255) := by
  intro e he
  have h : natAll 258 (fun e => decide ((E e).val = (E (e % 255)).val)) = true := by
    native_decide
  exact UScalar.val_eq_imp _ _ (of_decide_eq_true (natAll_forall h e he))

/-! ## Part 1: xor-sum machinery -/

/-- `xsum f n = f 0 ^^^ f 1 ^^^ ... ^^^ f (n-1)` (top-down peel). -/
def xsum (f : Nat → Std.U16) : Nat → Std.U16
  | 0 => 0#u16
  | n+1 => f n ^^^ xsum f n

theorem xsum_zero (f : Nat → Std.U16) : xsum f 0 = 0#u16 := rfl

theorem xsum_succ (f : Nat → Std.U16) (n : Nat) : xsum f (n+1) = f n ^^^ xsum f n := rfl

theorem xsum_succ_shift {f : Nat → Std.U16} (n : Nat) :
    xsum (fun j => f (j+1)) (n+1) = f (n+1) ^^^ xsum (fun j => f (j+1)) n := rfl

theorem xsum_congr {f g : Nat → Std.U16} (n : Nat) (h : ∀ j, j < n → f j = g j) :
    xsum f n = xsum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [xsum_succ, xsum_succ, h n (by omega), ih (fun j hj => h j (by omega))]

theorem xsum_canonical {f : Nat → Std.U16} (n : Nat) (h : ∀ j, j < n → (f j).val < 256) :
    (xsum f n).val < 256 := by
  induction n with
  | zero => rw [xsum_zero, u16_zero_val]; omega
  | succ n ih =>
    rw [xsum_succ]
    exact u16_xor_canonical (h n (by omega)) (ih (fun j hj => h j (by omega)))

theorem u16_zero_xor (y : Std.U16) : 0#u16 ^^^ y = y := by
  rw [u16_xor_comm]
  exact u16_xor_zero y

theorem xsum_zero_family {f : Nat → Std.U16} (n : Nat) (h : ∀ j, j < n → f j = 0#u16) :
    xsum f n = 0#u16 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [xsum_succ, h n (by omega), ih (fun j hj => h j (by omega)), u16_zero_xor]

/-- Middle-swap and cancellation helpers for xor. -/
theorem xor_swap_mid (x y z : Std.U16) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
  rw [u16_xor_assoc, u16_xor_comm x y, ← u16_xor_assoc]

theorem xor_cancel_right (x y : Std.U16) : (x ^^^ y) ^^^ x = y := by
  rw [← u16_xor_assoc, u16_xor_comm y x, u16_xor_assoc, u16_xor_self, u16_zero_xor]

/-- An xor-chain `w ⊕ (x ⊕ y) ⊕ (z ⊕ y) ⊕ w` cancels both duplicate pairs. -/
theorem xor_cancel_pair (w x y z : Std.U16) :
    w ^^^ ((x ^^^ y) ^^^ ((z ^^^ y) ^^^ w)) = x ^^^ z := by
  rw [xor_swap_mid w (x ^^^ y) ((z ^^^ y) ^^^ w),
    ← u16_xor_assoc x y (w ^^^ ((z ^^^ y) ^^^ w)),
    xor_swap_mid w (z ^^^ y) w,
    u16_xor_self w, u16_xor_zero,
    xor_swap_mid y z y, u16_xor_self y, u16_xor_zero z]

/-- (a^b)^(c^d) = (a^c)^(b^d) -/
theorem xor4_swap (a b c d : Std.U16) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [← u16_xor_assoc, xor_swap_mid b c d, u16_xor_assoc]

/-- Pointwise pair-split of an xor-sum. -/
theorem xsum_pair {F G H : Nat → Std.U16} (n : Nat)
    (h : ∀ j, j < n → F j = G j ^^^ H j) :
    xsum F n = xsum G n ^^^ xsum H n := by
  induction n with
  | zero => rw [xsum_zero, xsum_zero, xsum_zero, u16_zero_xor]
  | succ n ih =>
    calc xsum F (n+1)
        = F n ^^^ xsum F n := xsum_succ _ _
      _ = (G n ^^^ H n) ^^^ (xsum G n ^^^ xsum H n) := by
          rw [h n (by omega), ih (fun j hj => h j (by omega))]
      _ = (G n ^^^ xsum G n) ^^^ (H n ^^^ xsum H n) := xor4_swap _ _ _ _
      _ = xsum G (n+1) ^^^ xsum H (n+1) := by rw [xsum_succ, xsum_succ]

/-- Head-join: peeling the index-0 element out of the sum. -/
theorem xsum_head {f : Nat → Std.U16} (n : Nat) :
    xsum f (n+1) = f 0 ^^^ xsum (fun j => f (j+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc xsum f (n+1+1)
        = f (n+1) ^^^ xsum f (n+1) := xsum_succ _ _
      _ = f (n+1) ^^^ (f 0 ^^^ xsum (fun j => f (j+1)) n) := by rw [ih]
      _ = f 0 ^^^ (f (n+1) ^^^ xsum (fun j => f (j+1)) n) := xor_swap_mid _ _ _
      _ = f 0 ^^^ xsum (fun j => f (j+1)) (n+1) := by rw [xsum_succ_shift]

/-- Pivot split at `a`. -/
theorem xsum_split {f : Nat → Std.U16} (a n : Nat) :
    xsum f (a + n) = xsum f a ^^^ xsum (fun j => f (a + j)) n := by
  induction n with
  | zero => rw [xsum_zero, u16_xor_zero, Nat.add_zero]
  | succ n ih =>
    calc xsum f (a + (n+1))
        = f (a+n) ^^^ xsum f (a+n) := xsum_succ _ _
      _ = f (a+n) ^^^ (xsum f a ^^^ xsum (fun j => f (a + j)) n) := by rw [ih]
      _ = xsum f a ^^^ (f (a+n) ^^^ xsum (fun j => f (a + j)) n) := xor_swap_mid _ _ _
      _ = xsum f a ^^^ xsum (fun j => f (a + j)) (n+1) := by rw [xsum_succ]

/-- Scalar factoring: a common `tMul c` factor comes out of the sum. -/
theorem xsum_scalar {c : Std.U16} {F G : Nat → Std.U16} (n : Nat)
    (hc : c.val < 256) (hG : ∀ j, j < n → (G j).val < 256)
    (h : ∀ j, j < n → F j = tMul c (G j)) :
    xsum F n = tMul c (xsum G n) := by
  induction n with
  | zero => rw [xsum_zero, xsum_zero, tMul_zero_right]
  | succ n ih =>
    calc xsum F (n+1)
        = F n ^^^ xsum F n := xsum_succ _ _
      _ = tMul c (G n) ^^^ tMul c (xsum G n) := by
          rw [h n (by omega), ih (fun j hj => hG j (by omega))
            (fun j hj => h j (by omega))]
      _ = tMul c (G n ^^^ xsum G n) :=
          (tMul_xor_distrib c (G n) (xsum G n) hc (hG n (by omega))
            (xsum_canonical n (fun j hj => hG j (by omega)))).symm
      _ = tMul c (xsum G (n+1)) := by rw [xsum_succ]

/-! ## Part 2: list characterization and reversal -/

def xorFold : List Std.U16 → Std.U16
  | [] => 0#u16
  | x :: l => x ^^^ xorFold l

theorem xorFold_cons (x : Std.U16) (l : List Std.U16) :
    xorFold (x :: l) = x ^^^ xorFold l := rfl

theorem xorFold_snoc (l : List Std.U16) (a : Std.U16) :
    xorFold (l ++ [a]) = xorFold l ^^^ a := by
  induction l with
  | nil =>
    show a ^^^ 0#u16 = 0#u16 ^^^ a
    rw [u16_xor_zero, u16_zero_xor]
  | cons x xs ih =>
    rw [List.cons_append, xorFold_cons, ih, xorFold_cons, u16_xor_assoc]

theorem xorFold_reverse (l : List Std.U16) : xorFold l.reverse = xorFold l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    calc xorFold (x :: xs).reverse
        = xorFold (xs.reverse ++ [x]) := by rw [List.reverse_cons]
      _ = xorFold xs.reverse ^^^ x := xorFold_snoc _ _
      _ = xorFold xs ^^^ x := by rw [ih]
      _ = x ^^^ xorFold xs := u16_xor_comm _ _
      _ = xorFold (x :: xs) := (xorFold_cons _ _).symm

theorem xsum_eq_xorFold (f : Nat → Std.U16) (n : Nat) :
    xsum f n = xorFold ((List.range n).map f) := by
  induction n with
  | zero => rw [List.range_zero]; rfl
  | succ n ih =>
    rw [xsum_succ, ih, List.range_succ, List.map_append, List.map_singleton,
      xorFold_snoc]
    exact u16_xor_comm _ _

theorem range_reverse_map (n : Nat) :
    (List.range n).reverse = (List.range n).map (fun i => n-1-i) := by
  rw [List.range_eq_range', List.reverse_range', ← List.range_eq_range']
  simp only [Nat.zero_add]

/-- Reversal: summing a family in reverse index order gives the same xor-sum. -/
theorem xsum_reversal {G : Nat → Std.U16} (n : Nat) :
    xsum (fun t => G (n-1-t)) n = xsum G n := by
  rw [xsum_eq_xorFold, xsum_eq_xorFold]
  have hmap : (List.range n).map (fun t => G (n-1-t)) = ((List.range n).map G).reverse := by
    rw [← List.map_reverse, range_reverse_map, List.map_map]
    have hfun : (G ∘ fun i => n-1-i) = (fun t => G (n-1-t)) := by
      funext t
      rfl
    rw [hfun]
  rw [hmap, xorFold_reverse]

/-! ## Part 3: the evaluation points `betaE` -/

/-- `betaE i j` = the j-th power of the i-th syndrome evaluation point
    `beta_i = GF_EXP[(i+1) % 255]`, as read off the extracted table. -/
def betaE (i j : Nat) : Std.U16 := E (((i+1)*j) % 255)

theorem betaE_canonical (i j : Nat) : (betaE i j).val < 256 := by
  unfold betaE
  apply E_canonical
  have h : ((i+1)*j) % 255 < 255 := Nat.mod_lt _ (by omega)
  omega

theorem betaE_zero (i : Nat) : betaE i 0 = 1#u16 := by
  show E (((i+1)*0) % 255) = 1#u16
  rw [Nat.mul_zero, Nat.zero_mod]
  exact UScalar.val_eq_imp _ _ (by rw [E_zero, u16_one_val])

/-- The exponent-addition law at the evaluation point:
    `beta_i^(j+1) = beta_i * beta_i^j` (Layer1's `tMul_exp_add`). -/
theorem betaE_succ (i j : Nat) : betaE i (j+1) = tMul (betaE i 1) (betaE i j) := by
  apply UScalar.val_eq_imp
  have h1 : ((i+1)*1) % 255 < 255 := Nat.mod_lt _ (by omega)
  have h2 : ((i+1)*j) % 255 < 255 := Nat.mod_lt _ (by omega)
  have h := tMul_exp_add (((i+1)*1) % 255) (((i+1)*j) % 255) h1 h2
  have hnat : (((i+1)*1) % 255 + ((i+1)*j) % 255) % 255 = ((i+1)*(j+1)) % 255 := by
    rw [Nat.mul_one, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_succ,
      Nat.add_comm (i+1) ((i+1)*j)]
  show (E ((i+1)*(j+1) % 255)).val
      = (tMul (E (((i+1)*1) % 255)) (E (((i+1)*j) % 255))).val
  rw [h, hnat]

theorem tMul_one_right {x : Std.U16} (hx : x.val < 256) : tMul x 1#u16 = x := by
  rw [tMul_comm]
  exact tMul_one_left x hx

theorem tMul_xor_distrib_left {a x y : Std.U16}
    (ha : a.val < 256) (hx : x.val < 256) (hy : y.val < 256) :
    tMul (x ^^^ y) a = tMul x a ^^^ tMul y a := by
  rw [tMul_comm (x ^^^ y) a, tMul_xor_distrib a x y ha hx hy, tMul_comm a x, tMul_comm a y]

/-- Middle reassociation: `a ⊗ (b ⊗ c) = b ⊗ (a ⊗ c)` on canonical values. -/
theorem tMul_reassoc_mid {a b c : Std.U16}
    (ha : a.val < 256) (hb : b.val < 256) (hc : c.val < 256) :
    tMul a (tMul b c) = tMul b (tMul a c) := by
  rw [← tMul_assoc a b c ha hb hc, tMul_comm a b, tMul_assoc b a c hb ha hc]

/-! ## Part 4: the D-value of the consumed prefix -/

/-- `DsumF d m i s` — fact #10821's `D_s(i)`: the value the register's
    syndrome-evaluation is driven to after consuming `d 0 ... d (s-1)`. -/
def DsumF (d : Nat → Std.U16) (m i : Nat) : Nat → Std.U16
  | 0 => 0#u16
  | s+1 => tMul (d s) (betaE i m) ^^^ tMul (betaE i 1) (DsumF d m i s)

theorem DsumF_zero (d : Nat → Std.U16) (m i : Nat) : DsumF d m i 0 = 0#u16 := rfl

theorem DsumF_succ_eq (d : Nat → Std.U16) (m i s : Nat) :
    DsumF d m i (s+1) = tMul (d s) (betaE i m) ^^^ tMul (betaE i 1) (DsumF d m i s) := rfl

/-- Pointwise characterization: `D_s(i) = xor_{t<s} d t * beta_i^(m+s-1-t)`. -/
theorem DsumF_char (d : Nat → Std.U16) (m i s : Nat)
    (hd : ∀ t, t < s → (d t).val < 256) :
    DsumF d m i s = xsum (fun t => tMul (d t) (betaE i (m + s - 1 - t))) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [DsumF_succ_eq, xsum_succ, ih (fun t ht => hd t (by omega))]
    have htop : tMul (d s) (betaE i (m + (s+1) - 1 - s)) = tMul (d s) (betaE i m) := by
      have hidx : m + (s+1) - 1 - s = m := by omega
      rw [hidx]
    rw [htop]
    have hrest : xsum (fun t => tMul (d t) (betaE i (m + (s+1) - 1 - t))) s
        = tMul (betaE i 1) (xsum (fun t => tMul (d t) (betaE i (m + s - 1 - t))) s) := by
      apply xsum_scalar s (betaE_canonical i 1)
        (fun j _ => tMul_canonical (d j) (betaE i (m + s - 1 - j)))
      intro j hj
      have hidx : m + (s+1) - 1 - j = (m + s - 1 - j) + 1 := by omega
      show tMul (d j) (betaE i (m + (s+1) - 1 - j))
          = tMul (betaE i 1) (tMul (d j) (betaE i (m + s - 1 - j)))
      rw [hidx, betaE_succ]
      exact tMul_reassoc_mid (hd j (by omega)) (betaE_canonical i 1)
        (betaE_canonical i (m + s - 1 - j))
    rw [hrest]

/-! ## Part 5: the LFSR (list-level mirror of `reed_solomon_encode_wa_loop1`) -/

/-- One step of the division-LFSR: simultaneous update of the register
    `r'[0] = gate ⊗ g[0]`, `r'[j] = r[j-1] ^^^ gate ⊗ g[j]`
    (extracted `reed_solomon_encode_wa_loop1_loop1.body` + the cdw[0] update). -/
def lfsrStep (g : Nat → Std.U16) (gate : Std.U16) (r : Nat → Std.U16) : Nat → Std.U16 :=
  fun q => if q = 0 then tMul gate (g 0) else r (q-1) ^^^ tMul gate (g q)

theorem lfsrStep_zero (g : Nat → Std.U16) (gate : Std.U16) (r : Nat → Std.U16) :
    lfsrStep g gate r 0 = tMul gate (g 0) := by
  unfold lfsrStep
  rw [if_pos rfl]

theorem lfsrStep_succ (g : Nat → Std.U16) (gate : Std.U16) (r : Nat → Std.U16) (q : Nat) :
    lfsrStep g gate r (q+1) = r q ^^^ tMul gate (g (q+1)) := by
  unfold lfsrStep
  rw [if_neg (by omega), Nat.add_sub_cancel]

/-- The run: `lfsrRun g d m k j r` applies `k` further steps to register `r`,
    consuming `d j, d (j+1), ...` (extracted `reed_solomon_encode_wa_loop1`
    outer loop over `0..k`, whose gate is `msg[k-1-s] ^^^ r[m-1]`). -/
def lfsrRun (g d : Nat → Std.U16) (m : Nat) : Nat → Nat → (Nat → Std.U16) → (Nat → Std.U16)
  | 0, _, r => r
  | fuel+1, j, r => lfsrRun g d m fuel (j+1) (lfsrStep g (d j ^^^ r (m-1)) r)

theorem lfsrRun_zero (g d : Nat → Std.U16) (m j : Nat) (r : Nat → Std.U16) :
    lfsrRun g d m 0 j r = r := rfl

theorem lfsrRun_succ (g d : Nat → Std.U16) (m fuel j : Nat) (r : Nat → Std.U16) :
    lfsrRun g d m (fuel+1) j r
      = lfsrRun g d m fuel (j+1) (lfsrStep g (d j ^^^ r (m-1)) r) := rfl

/-- **THE STEP LEMMA** (fact #10821's core algebra): under the root condition
    `G_i = beta_i^m`, one LFSR step transforms the invariant
    `E_i(r) = D_j(i)` into `E_i(r') = D_{j+1}(i)`. -/
theorem lfsr_step_inv {g d r : Nat → Std.U16} {M i j : Nat}
    (hmg : ∀ q, q < M+1 → (g q).val < 256)
    (hdj : (d j).val < 256)
    (hroot : xsum (fun q => tMul (g q) (betaE i q)) (M+1) = betaE i (M+1))
    (rcan : ∀ q, q < M+1 → (r q).val < 256)
    (rinv : xsum (fun q => tMul (r q) (betaE i q)) (M+1) = DsumF d (M+1) i j) :
    (∀ q, q < M+1 → ((lfsrStep g (d j ^^^ r M) r) q).val < 256) ∧
    xsum (fun q => tMul ((lfsrStep g (d j ^^^ r M) r) q) (betaE i q)) (M+1)
      = DsumF d (M+1) i (j+1) := by
  have htopcan : (r M).val < 256 := rcan M (by omega)
  have hgatecan : ((d j) ^^^ r M).val < 256 := u16_xor_canonical hdj htopcan
  have hb1 : (betaE i 1).val < 256 := betaE_canonical i 1
  have hEc : ∀ q : Nat, (betaE i q).val < 256 := betaE_canonical i
  constructor
  · intro q hq
    by_cases hq0 : q = 0
    · rw [hq0, lfsrStep_zero]
      exact tMul_canonical _ _
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      rw [lfsrStep_succ]
      exact u16_xor_canonical (rcan q' (by omega)) (tMul_canonical _ _)
  · -- the algebra
    have hRcan : ∀ q : Nat, q < M+1 → (tMul (r q) (betaE i q)).val < 256 :=
      fun q _ => tMul_canonical _ _
    have hGcan : ∀ q : Nat, q < M+1 → (tMul (g q) (betaE i q)).val < 256 :=
      fun q _ => tMul_canonical _ _
    have hRfull : (xsum (fun q => tMul (r q) (betaE i q)) (M+1)).val < 256 :=
      xsum_canonical _ hRcan
    have hGfull : (xsum (fun q => tMul (g q) (betaE i q)) (M+1)).val < 256 :=
      xsum_canonical _ hGcan
    -- head join of the new register's evaluation
    rw [xsum_head]
    -- the index-0 term: gate * g[0] * beta^0 = gate * g[0]
    have hg0 : (g 0).val < 256 := hmg 0 (by omega)
    have hterm0 : tMul (lfsrStep g (d j ^^^ r M) r 0) (betaE i 0)
        = tMul (d j ^^^ r M) (g 0) := by
      rw [lfsrStep_zero, betaE_zero, tMul_one_right (tMul_canonical _ _)]
    rw [hterm0]
    -- the body terms split into the two tMul-families
    have hshift : xsum (fun jj => tMul (lfsrStep g (d j ^^^ r M) r (jj+1)) (betaE i (jj+1))) M
        = xsum (fun jj => tMul (betaE i 1) (tMul (r jj) (betaE i jj))
            ^^^ tMul (d j ^^^ r M) (tMul (g (jj+1)) (betaE i (jj+1)))) M := by
      apply xsum_congr
      intro jj hjj
      show tMul (lfsrStep g (d j ^^^ r M) r (jj+1)) (betaE i (jj+1))
          = tMul (betaE i 1) (tMul (r jj) (betaE i jj))
            ^^^ tMul (d j ^^^ r M) (tMul (g (jj+1)) (betaE i (jj+1)))
      rw [lfsrStep_succ]
      rw [tMul_xor_distrib_left (betaE_canonical i (jj+1))
        (rcan jj (by omega)) (tMul_canonical _ _)]
      have h1 : tMul (r jj) (betaE i (jj+1)) = tMul (betaE i 1) (tMul (r jj) (betaE i jj)) := by
        rw [betaE_succ i jj]
        exact tMul_reassoc_mid (rcan jj (by omega)) (betaE_canonical i 1) (betaE_canonical i jj)
      rw [h1]
      rw [← tMul_assoc (d j ^^^ r M) (g (jj+1)) (betaE i (jj+1)) hgatecan
        (hmg (jj+1) (by omega)) (betaE_canonical i (jj+1))]
    rw [hshift, xsum_pair M (fun jj _ => rfl)]
    -- factor the scalars out of both family sums
    rw [xsum_scalar M hb1 (fun _ _ => tMul_canonical _ _) (fun _ _ => rfl),
      xsum_scalar M hgatecan (fun _ _ => tMul_canonical _ _) (fun _ _ => rfl)]
    -- relate the inner sums to the full sums
    have hMsum : xsum (fun q => tMul (r q) (betaE i q)) M
        = xsum (fun q => tMul (r q) (betaE i q)) (M+1) ^^^ tMul (r M) (betaE i M) := by
      rw [xsum_succ]
      exact (xor_cancel_right _ _).symm
    have hQ : xsum (fun jj => tMul (g (jj+1)) (betaE i (jj+1))) M
        = xsum (fun q => tMul (g q) (betaE i q)) (M+1) ^^^ g 0 := by
      have hhead := xsum_head (f := fun q => tMul (g q) (betaE i q)) M
      rw [hhead, betaE_zero, tMul_one_right hg0]
      exact (xor_cancel_right _ _).symm
    rw [hMsum, hQ, hroot]
    -- distribute over the two xor-sums
    rw [tMul_xor_distrib (betaE i 1) _ _ hb1 hRfull (tMul_canonical _ _),
      tMul_xor_distrib (d j ^^^ r M) _ _ hgatecan (betaE_canonical i (M+1)) hg0]
    -- fold the top term: betaE i 1 * (r M * betaE i M) = r M * betaE i (M+1)
    rw [← tMul_reassoc_mid htopcan hb1 (betaE_canonical i M), betaE_succ i M]
    -- decompose the gate's remaining product and cancel both duplicate pairs
    rw [tMul_xor_distrib_left (tMul_canonical (betaE i 1) (betaE i M)) hdj htopcan]
    rw [xor_cancel_pair (tMul (d j ^^^ r M) (g 0))
      (tMul (betaE i 1) (xsum (fun q => tMul (r q) (betaE i q)) (M + 1)))
      (tMul (r M) (tMul (betaE i 1) (betaE i M)))
      (tMul (d j) (tMul (betaE i 1) (betaE i M)))]
    rw [rinv, ← betaE_succ i M]
    exact (u16_xor_comm _ _).trans (DsumF_succ_eq d (M+1) i j).symm

/-- The root condition on the generator coefficients: the truncated
    evaluation `G_i = xor_{j<m} g_j * beta_i^j` equals `beta_i^m` — exactly
    "g(beta_i) = 0 for the monic completion of g" (g[m] is never read by the
    extracted loop; monicity is baked into the gate feedback). -/
def rootCond (g : Nat → Std.U16) (m i : Nat) : Prop :=
  xsum (fun q => tMul (g q) (betaE i q)) m = betaE i m

/-- The run lemma: the invariant `E_i(r) = D_j(i)` is preserved through
    arbitrary-length runs (induction on the remaining number of steps). -/
theorem lfsr_run_inv {g d : Nat → Std.U16} {m i : Nat} (hm : 0 < m)
    (hmg : ∀ q, q < m → (g q).val < 256)
    (hmd : ∀ t, (d t).val < 256)
    (hroot : rootCond g m i)
    (fuel j : Nat) (r : Nat → Std.U16)
    (rcan : ∀ q, q < m → (r q).val < 256)
    (rinv : xsum (fun q => tMul (r q) (betaE i q)) m = DsumF d m i j) :
    (∀ q, q < m → ((lfsrRun g d m fuel j r) q).val < 256) ∧
    xsum (fun q => tMul ((lfsrRun g d m fuel j r) q) (betaE i q)) m
      = DsumF d m i (j + fuel) := by
  induction fuel generalizing j r with
  | zero =>
    rw [lfsrRun_zero]
    exact ⟨rcan, rinv⟩
  | succ fuel ih =>
    rw [lfsrRun_succ]
    obtain ⟨M, hmeq⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
    subst hmeq
    obtain ⟨hstepCan, hstepInv⟩ :=
      lfsr_step_inv (g := g) (d := d) (r := r) (M := M) (i := i) (j := j) hmg (hmd j) hroot
        rcan rinv
    obtain ⟨hcan2, hinv2⟩ :=
      ih (j+1) (lfsrStep g (d j ^^^ r (M+1-1)) r) hstepCan hstepInv
    refine ⟨hcan2, ?_⟩
    have hidx : j + (fuel + 1) = (j + 1) + fuel := by omega
    rw [hidx]
    exact hinv2

/-! ## Part 6: the full-generality list-level zero-syndrome theorem -/

/-- getD of a byte-canonical message list is canonical. -/
theorem getD_canonical_msg {l : List Std.U16} (hcan : ∀ x ∈ l, x.val < 256) (q : Nat) :
    (l.getD q 0#u16).val < 256 := by
  induction l generalizing q with
  | nil =>
    show (0#u16).val < 256
    rw [u16_zero_val]
    omega
  | cons x xs ih =>
    cases q with
    | zero => exact hcan x (List.mem_cons.mpr (Or.inl rfl))
    | succ q => exact ih (fun y hy => hcan y (List.mem_cons.mpr (Or.inr hy))) q

/-- The list-level codeword of the systematic encoder: the `m` register
    positions of the LFSR, then the `k` message bytes
    (extracted `reed_solomon_encode_wa_loop2` tail copy). -/
def cwordOf (g : Nat → Std.U16) (msg : List Std.U16) (m k : Nat) : Nat → Std.U16 :=
  fun j => if j < m
    then (lfsrRun g (fun t => msg.getD (k-1-t) 0#u16) m k 0 (fun _ => 0#u16)) j
    else msg.getD (j - m) 0#u16

/-- **MAIN THEOREM (list level)**: for every message, every canonical
    generator table satisfying the root condition, and every syndrome index
    i (of the 2δ = m syndrome positions), the systematic LFSR encoder
    produces a codeword whose i-th syndrome vanishes. Full message-domain
    generality — no enumeration of the 256^k message space. -/
theorem lfsr_zero_syndrome {g : Nat → Std.U16} {msg : List Std.U16} {m k i : Nat}
    (hm : 0 < m)
    (hmsg : msg.length = k)
    (hcanmsg : ∀ x ∈ msg, x.val < 256)
    (hmg : ∀ q, q < m → (g q).val < 256)
    (hroot : rootCond g m i) :
    xsum (fun j => tMul (cwordOf g msg m k j) (betaE i j)) (m + k) = 0#u16 := by
  have hmd : ∀ t, (msg.getD (k-1-t) 0#u16).val < 256 :=
    fun t => getD_canonical_msg hcanmsg (k-1-t)
  -- the zero register satisfies the base invariant
  have hr0can : ∀ q, q < m → ((fun _ => 0#u16) q).val < 256 := by
    intro q hq
    show (0#u16).val < 256
    rw [u16_zero_val]
    omega
  have hr0inv : xsum (fun q => tMul ((fun _ => 0#u16) q) (betaE i q)) m
      = DsumF (fun t => msg.getD (k-1-t) 0#u16) m i 0 := by
    rw [xsum_zero_family m (fun j _ => by
      show tMul ((fun _ : Nat => 0#u16) j) (betaE i j) = 0#u16
      exact tMul_zero_left (betaE i j)), DsumF_zero]
  obtain ⟨hregcan, hreginv⟩ :=
    lfsr_run_inv (d := fun t => msg.getD (k-1-t) 0#u16) hm hmg hmd hroot k 0 (fun _ => 0#u16)
      hr0can hr0inv
  -- split the codeword evaluation at the register/message boundary
  rw [xsum_split m k]
  -- register part equals D_k(i)
  have hfirst : xsum (fun j => tMul (cwordOf g msg m k j) (betaE i j)) m
      = DsumF (fun t => msg.getD (k-1-t) 0#u16) m i k := by
    rw [xsum_congr m (fun j hj => by
      show tMul (cwordOf g msg m k j) (betaE i j)
          = tMul ((lfsrRun g (fun t => msg.getD (k-1-t) 0#u16) m k 0 (fun _ => 0#u16)) j)
              (betaE i j)
      simp only [cwordOf, if_pos hj])]
    rw [Nat.zero_add] at hreginv
    exact hreginv
  rw [hfirst]
  -- message part equals D_k(i) as well (by index reversal)
  have hsecond : xsum (fun j => tMul (cwordOf g msg m k (m + j)) (betaE i (m + j))) k
      = DsumF (fun t => msg.getD (k-1-t) 0#u16) m i k := by
    rw [xsum_congr k (fun j _ => by
      show tMul (cwordOf g msg m k (m + j)) (betaE i (m + j))
          = tMul (msg.getD j 0#u16) (betaE i (m + j))
      have hmn : ¬ (m + j < m) := by omega
      have hij : (m + j) - m = j := by omega
      simp only [cwordOf, if_neg hmn, hij])]
    rw [← xsum_reversal (G := fun j => tMul (msg.getD j 0#u16) (betaE i (m + j))) k]
    rw [xsum_congr k (fun t _ => by
      show tMul (msg.getD (k-1-t) 0#u16) (betaE i (m + (k-1-t)))
          = tMul (msg.getD (k-1-t) 0#u16) (betaE i (m + k - 1 - t))
      have hidx : m + (k-1-t) = m + k - 1 - t := by omega
      rw [hidx])]
    exact (DsumF_char (fun t => msg.getD (k-1-t) 0#u16) m i k (fun t _ => hmd t)).symm
  rw [hsecond, u16_xor_self]

/-! ## Part 7: the three HQC parameter sets

The generator-polynomial tables are the crate's own hardcoded constants
(hqc-kem/src/params.rs lines 67-85 at the pinned commit
9bcd024f0d18641e967ce1e05e86acad31b4ddaf), read as GF elements via `cv`.
The per-set root conditions are then checked by complete enumeration
(native_decide over all 2δ syndrome indices of the 2δ-coefficient sum) — a
closed-term finite check, not sampling: a passing check certifies that the
table (with the implicit monic leading coefficient the loop never reads) IS
the Reed-Solomon generator polynomial vanishing at beta^1..beta^{2δ}. -/

/-- RS generator polynomial for HQC-128 (degree 30 = 2*delta, delta=15). -/
def RS_POLY_128 : List Std.U16 :=
  [cv 89, cv 69, cv 153, cv 116, cv 176, cv 117, cv 111, cv 75, cv 73, cv 233, cv 242, cv 233, cv 65, cv 210, cv 21, cv 139, cv 103, cv 173, cv 67, cv 118, cv 105, cv 210, cv 174, cv 110, cv 74, cv 69, cv 228, cv 82, cv 255, cv 181, cv 1]

/-- RS generator polynomial for HQC-192 (degree 32 = 2*delta, delta=16). -/
def RS_POLY_192 : List Std.U16 :=
  [cv 45, cv 216, cv 239, cv 24, cv 253, cv 104, cv 27, cv 40, cv 107, cv 50, cv 163, cv 210, cv 227, cv 134, cv 224, cv 158, cv 119, cv 13, cv 158, cv 1, cv 238, cv 164, cv 82, cv 43, cv 15, cv 232, cv 246, cv 142, cv 50, cv 189, cv 29, cv 232, cv 1]

/-- RS generator polynomial for HQC-256 (degree 58 = 2*delta, delta=29). -/
def RS_POLY_256 : List Std.U16 :=
  [cv 49, cv 167, cv 49, cv 39, cv 200, cv 121, cv 124, cv 91, cv 240, cv 63, cv 148, cv 71, cv 150, cv 123, cv 87, cv 101, cv 32, cv 215, cv 159, cv 71, cv 201, cv 115, cv 97, cv 210, cv 186, cv 183, cv 141, cv 217, cv 123, cv 12, cv 31, cv 243, cv 180, cv 219, cv 152, cv 239, cv 99, cv 141, cv 4, cv 246, cv 191, cv 144, cv 8, cv 232, cv 47, cv 27, cv 141, cv 178, cv 130, cv 64, cv 124, cv 47, cv 39, cv 188, cv 216, cv 48, cv 199, cv 187, cv 1]

theorem RS_POLY_128_canonical : ∀ q, q < 30 → (RS_POLY_128.getD q 0#u16).val < 256 := by
  intro q hq
  have h : natAll 30 (fun q => decide ((RS_POLY_128.getD q 0#u16).val < 256)) = true := by
    native_decide
  exact of_decide_eq_true (natAll_forall h q hq)

theorem RS_POLY_192_canonical : ∀ q, q < 32 → (RS_POLY_192.getD q 0#u16).val < 256 := by
  intro q hq
  have h : natAll 32 (fun q => decide ((RS_POLY_192.getD q 0#u16).val < 256)) = true := by
    native_decide
  exact of_decide_eq_true (natAll_forall h q hq)

theorem RS_POLY_256_canonical : ∀ q, q < 58 → (RS_POLY_256.getD q 0#u16).val < 256 := by
  intro q hq
  have h : natAll 58 (fun q => decide ((RS_POLY_256.getD q 0#u16).val < 256)) = true := by
    native_decide
  exact of_decide_eq_true (natAll_forall h q hq)

/-- Root condition, HQC-128: complete 30-index enumeration of the 30-term
    truncated generator evaluation. -/
theorem rootCond_128 : ∀ i, i < 30 →
    xsum (fun q => tMul (RS_POLY_128.getD q 0#u16) (betaE i q)) 30 = betaE i 30 := by
  intro i hi
  have h : natAll 30 (fun i => decide (
      (xsum (fun q => tMul (RS_POLY_128.getD q 0#u16) (betaE i q)) 30).val
        = (betaE i 30).val)) = true := by
    native_decide
  exact UScalar.val_eq_imp _ _ (of_decide_eq_true (natAll_forall h i hi))

/-- Root condition, HQC-192. -/
theorem rootCond_192 : ∀ i, i < 32 →
    xsum (fun q => tMul (RS_POLY_192.getD q 0#u16) (betaE i q)) 32 = betaE i 32 := by
  intro i hi
  have h : natAll 32 (fun i => decide (
      (xsum (fun q => tMul (RS_POLY_192.getD q 0#u16) (betaE i q)) 32).val
        = (betaE i 32).val)) = true := by
    native_decide
  exact UScalar.val_eq_imp _ _ (of_decide_eq_true (natAll_forall h i hi))

/-- Root condition, HQC-256. -/
theorem rootCond_256 : ∀ i, i < 58 →
    xsum (fun q => tMul (RS_POLY_256.getD q 0#u16) (betaE i q)) 58 = betaE i 58 := by
  intro i hi
  have h : natAll 58 (fun i => decide (
      (xsum (fun q => tMul (RS_POLY_256.getD q 0#u16) (betaE i q)) 58).val
        = (betaE i 58).val)) = true := by
    native_decide
  exact UScalar.val_eq_imp _ _ (of_decide_eq_true (natAll_forall h i hi))

/-- **HQC-128 full-generality zero-syndrome theorem** (m=30, k=16, n1=46):
    for EVERY 16-byte message and EVERY syndrome index i < 30, the
    systematically-encoded codeword has vanishing i-th syndrome. -/
theorem zero_syndrome_128 (msg : List Std.U16)
    (hcan : ∀ x ∈ msg, x.val < 256) (hlen : msg.length = 16) :
    ∀ i, i < 30 → xsum (fun j => tMul (cwordOf (fun q => RS_POLY_128.getD q 0#u16) msg 30 16 j)
        (betaE i j)) 46 = 0#u16 := by
  intro i hi
  exact lfsr_zero_syndrome (msg := msg) (m := 30) (k := 16) (i := i)
    (by omega) hlen hcan RS_POLY_128_canonical (rootCond_128 i hi)

/-- **HQC-192 full-generality zero-syndrome theorem** (m=32, k=24, n1=56). -/
theorem zero_syndrome_192 (msg : List Std.U16)
    (hcan : ∀ x ∈ msg, x.val < 256) (hlen : msg.length = 24) :
    ∀ i, i < 32 → xsum (fun j => tMul (cwordOf (fun q => RS_POLY_192.getD q 0#u16) msg 32 24 j)
        (betaE i j)) 56 = 0#u16 := by
  intro i hi
  exact lfsr_zero_syndrome (msg := msg) (m := 32) (k := 24) (i := i)
    (by omega) hlen hcan RS_POLY_192_canonical (rootCond_192 i hi)

/-- **HQC-256 full-generality zero-syndrome theorem** (m=58, k=32, n1=90). -/
theorem zero_syndrome_256 (msg : List Std.U16)
    (hcan : ∀ x ∈ msg, x.val < 256) (hlen : msg.length = 32) :
    ∀ i, i < 58 → xsum (fun j => tMul (cwordOf (fun q => RS_POLY_256.getD q 0#u16) msg 58 32 j)
        (betaE i j)) 90 = 0#u16 := by
  intro i hi
  exact lfsr_zero_syndrome (msg := msg) (m := 58) (k := 32) (i := i)
    (by omega) hlen hcan RS_POLY_256_canonical (rootCond_256 i hi)

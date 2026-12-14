import SynBridge

open Aeneas Aeneas.Std Result ControlFlow Error WP

/-!
# Contract 3, the encode_wa bridges (intent i10835, item 2)

Pattern-B (`loop.spec_decr_nat`) specs of the EXTRACTED encoder side
(`hqc_kem.reed_solomon_wa.reed_solomon_encode_wa*`, i10809/c3/HqcKem.lean,
RS-rooted extraction of RustCrypto/KEMs hqc-kem
@9bcd024f0d18641e967ce1e05e86acad31b4ddaf), linking the Result-monadic
loops to the list-level LFSR model of Lfsr.lean (`lfsrRun`/`lfsrStep`,
fact #10824):

- E0: the zeroing loop `reed_solomon_encode_wa_loop0`;
- E1: the register-copy loop `reed_solomon_encode_wa_loop1_loop0`
  (cdw[0..m) into the 90-element tmp array);
- E2: the LFSR shift loop `reed_solomon_encode_wa_loop1_loop1`
  (one `lfsrStep` sweep over positions 1..m);
- D:  the gate loop `reed_solomon_encode_wa_loop1` itself — the extracted
  loop is the byte-level realization of `lfsrRun` on the zero register.

Everything stays canonical by construction: every byte/xor value is
u8-derived (val < 256), so all `gf_mul` call sites are in the canonical
subdomain (fact #10811's caveat is respected automatically here).
-/

set_option maxHeartbeats 4000000

/-! ## Shared helpers -/

theorem u90val : (90#usize : Std.Usize).val = 90 := by native_decide

/-- Val-injectivity for U16. -/
theorem u16_val_eq_eq {x y : Std.U16} (h : x.val = y.val) : x = y := by
  apply U16.bv_eq_imp_eq
  exact BitVec.eq_of_toNat_eq h

/-- The u8->u16 cast distributes over xor (bv proof via setWidth_xor). -/
theorem cast16_xor (x y : Std.U8) :
    UScalar.cast .U16 (x ^^^ y) = UScalar.cast .U16 x ^^^ UScalar.cast .U16 y := by
  apply U16.bv_eq_imp_eq
  have h1 : (UScalar.cast .U16 (x ^^^ y)).bv = BitVec.setWidth 16 (x.bv ^^^ y.bv) := rfl
  have h2 : ((UScalar.cast .U16 x) ^^^ (UScalar.cast .U16 y)).bv
      = BitVec.setWidth 16 x.bv ^^^ BitVec.setWidth 16 y.bv := by
    rw [UScalar.bv_xor]
    rfl
  rw [h1, h2, BitVec.setWidth_xor]

/-- Cast down to u8 and back up is the identity on canonical u16 (< 256). -/
theorem cast816_idem {z : Std.U16} (hz : z.val < 256) :
    UScalar.cast .U16 (UScalar.cast .U8 z) = z := by
  apply u16_val_eq_eq
  have h8 : (UScalarTy.U8.numBits) = 8 := by native_decide
  have h16 : (UScalarTy.U16.numBits) = 16 := by native_decide
  have e1 : (UScalar.cast .U16 (UScalar.cast .U8 z)).val
      = (UScalar.cast .U8 z).val % 2 ^ UScalarTy.U16.numBits := UScalar.cast_val_eq _ _
  have e2 : (UScalar.cast .U8 z).val
      = z.val % 2 ^ UScalarTy.U8.numBits := UScalar.cast_val_eq _ _
  rw [e1, e2, h8, h16]
  omega

/-- The u16 view of a byte slice. -/
def regF (dfl : Std.U8) (s : Slice Std.U8) : Nat → Std.U16 :=
  fun j => UScalar.cast .U16 (s.val.getD j dfl)

/-- The u16 view of a byte array (the 90-element encoder tmp type). -/
def regA (dfl : Std.U8) (a : Array Std.U8 90#usize) : Nat → Std.U16 :=
  fun j => UScalar.cast .U16 (a.val.getD j dfl)

/-- The generator table, as the model sees it. -/
def gpoly (dfl : Std.U8) (rs_poly : Slice Std.U8) : Nat → Std.U16 :=
  fun q => UScalar.cast .U16 (rs_poly.val.getD q dfl)

/-- The message stream the LFSR consumes (msg[k-1-t], reversed). -/
def dmsg (dfl : Std.U8) (msg : Slice Std.U8) (k : Nat) : Nat → Std.U16 :=
  fun t => UScalar.cast .U16 (msg.val.getD (k - 1 - t) dfl)

/-- u8-cast values are always canonical. -/
theorem cast_u8_canonical (x : Std.U8) : (UScalar.cast .U16 x).val < 256 := by
  rw [U8.cast_U16_val_eq]
  exact U8.lt_succ_max x

private theorem lift_cast_u16_val' (x : Std.U8) :
    lift (UScalar.cast .U16 x) ⦃ y => y = UScalar.cast .U16 x ⦄ := by
  simp only [lift, spec_ok]

private theorem lift_cast_u8_val' (x : Std.U16) :
    lift (UScalar.cast .U8 x) ⦃ y => y = UScalar.cast .U8 x ⦄ := by
  simp only [lift, spec_ok]

private theorem gf_mul_ok' {x y : Std.U16} (hx : x.val < 256) (hy : y.val < 256) :
    hqc_kem.gf256.gf_mul x y ⦃ z => z = tMul x y ⦄ := by
  rw [gf_mul_eq_tMul x y hx hy]
  exact (spec_ok (tMul x y)).2 rfl

/-- Mathlib's `getD`/getElem bridge for `List.set` at the written position. -/
private theorem list_getD_set_self {α : Type _} {l : List α} {i : Nat} {a d : α}
    (h : i < l.length) : (l.set i a).getD i d = a := by
  have h1 : i < (l.set i a).length := by rw [List.length_set]; exact h
  rw [List.getD_eq_getElem _ _ h1, List.getElem_set_self h1]

/-- Mathlib's `getD`/getElem bridge for `List.set` at an untouched position. -/
private theorem list_getD_set_ne {α : Type _} {l : List α} {i j : Nat} {a d : α}
    (hne : i ≠ j) (hj : j < l.length) : (l.set i a).getD j d = l.getD j d := by
  have h1 : j < (l.set i a).length := by rw [List.length_set]; exact hj
  rw [List.getD_eq_getElem _ _ h1, List.getElem_set_ne hne h1, ← List.getD_eq_getElem _ _ hj]

/-! ## E0: the zeroing loop -/

/-- The zeroing loop: after `n1` iterations, every position `j < n1` of the
output slice is `0#u8`, length preserved. -/
theorem encode_zero_loop_spec
    (dfl : Std.U8) (cdw : Slice Std.U8) (n1 : Nat)
    (hncdw : n1 ≤ cdw.val.length)
    (iter : core.ops.range.Range Std.Usize)
    (hend : iter.«end».val = n1) (hstart : iter.start.val = 0) :
    hqc_kem.reed_solomon_wa.reed_solomon_encode_wa_loop0 iter cdw
    ⦃ out => out.val.length = cdw.val.length ∧
      ∀ j, j < n1 → out.val.getD j dfl = 0#u8 ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (st : core.ops.range.Range Std.Usize × Slice Std.U8) =>
      n1 - st.1.start.val)
    (inv := fun (st : core.ops.range.Range Std.Usize × Slice Std.U8) =>
      st.1.«end».val = n1 ∧ st.1.start.val ≤ n1 ∧
      st.2.val.length = cdw.val.length ∧
      (∀ j, j < st.1.start.val → st.2.val.getD j dfl = 0#u8))
    (post := fun (m : Slice Std.U8) => m.val.length = cdw.val.length ∧
      ∀ j, j < n1 → m.val.getD j dfl = 0#u8)
    (x := (iter, cdw))
  · -- hBody
    intro st hinv
    obtain ⟨iter1, m1⟩ := st
    obtain ⟨hend1, hstart1, hlen1, hcopy1⟩ := hinv
    dsimp only at hend1 hstart1 hlen1 hcopy1
    simp only [hqc_kem.reed_solomon_wa.reed_solomon_encode_wa_loop0.body]
    by_cases hlt : iter1.start.val < iter1.«end».val
    · -- some case
      have hlt' : iter1.start.val < n1 := by omega
      have hibound : iter1.start.val < m1.val.length := by omega
      apply spec_bind (range_next_usize iter1 hlt)
      intro x Hx
      obtain ⟨o, iter2⟩ := x
      obtain ⟨ho, hstart2, hend2⟩ := Hx
      cases o with
      | none => exact absurd ho (by simp)
      | some i =>
        have hii : i = iter1.start := Option.some.inj ho
        subst hii
        apply spec_bind (Slice.update_spec m1 iter1.start (0#u8) hibound)
        intro s hupd
        simp only [spec_ok]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [hend2, hend1]
        · omega
        · rw [hupd, Slice.set_val_eq, List.length_set]
          exact hlen1
        · intro j hj
          rw [hupd, Slice.set_val_eq]
          have hcs : j = iter1.start.val ∨ j < iter1.start.val := by omega
          cases hcs with
          | inl hje => subst hje; rw [list_getD_set_self (by omega)]
          | inr hjl => rw [list_getD_set_ne (by omega) (by omega)]; exact hcopy1 j hjl
        · omega
    · -- none case: iterator exhausted
      have hge : iter1.start.val ≥ n1 := by omega
      apply spec_bind (range_next_usize_none iter1 (by omega))
      intro x Hx
      obtain ⟨o, iter2⟩ := x
      obtain ⟨ho, _⟩ := Hx
      cases o with
      | none =>
        apply (spec_ok (done m1)).2
        exact ⟨hlen1, fun j hj => hcopy1 j (by omega)⟩
      | some j => exact absurd ho (by simp)
  · -- hInv
    dsimp only
    exact ⟨hend, by omega, rfl, fun j hj => absurd hj (by omega)⟩

/-! ## E1: the register-copy loop -/

/-- The register-copy loop: after `m` iterations, `tmp[t] = cdw[t]` for
every `t < m` (the delayed state for the LFSR shift). -/
theorem encode_tmpcopy_loop_spec
    (dfl : Std.U8) (cdw : Slice Std.U8) (tmp : Array Std.U8 90#usize) (m : Nat)
    (hm90 : m ≤ 90)
    (hcdw : m ≤ cdw.val.length)
    (iter : core.ops.range.Range Std.Usize)
    (hend : iter.«end».val = m) (hstart : iter.start.val = 0) :
    hqc_kem.reed_solomon_wa.reed_solomon_encode_wa_loop1_loop0 iter cdw tmp
    ⦃ out => ∀ t, t < m → out.val.getD t dfl = cdw.val.getD t dfl ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (st : core.ops.range.Range Std.Usize × Array Std.U8 90#usize) =>
      m - st.1.start.val)
    (inv := fun (st : core.ops.range.Range Std.Usize × Array Std.U8 90#usize) =>
      st.1.«end».val = m ∧ st.1.start.val ≤ m ∧
      (∀ t, t < st.1.start.val → st.2.val.getD t dfl = cdw.val.getD t dfl))
    (post := fun (a : Array Std.U8 90#usize) => ∀ t, t < m →
      a.val.getD t dfl = cdw.val.getD t dfl)
    (x := (iter, tmp))
  · -- hBody
    intro st hinv
    obtain ⟨iter1, a1⟩ := st
    obtain ⟨hend1, hstart1, hcopy1⟩ := hinv
    dsimp only at hend1 hstart1 hcopy1
    simp only [hqc_kem.reed_solomon_wa.reed_solomon_encode_wa_loop1_loop0.body]
    by_cases hlt : iter1.start.val < iter1.«end».val
    · -- some case
      have hlt' : iter1.start.val < m := by omega
      have hcdwb : iter1.start.val < cdw.val.length := by omega
      have hprop : a1.val.length = 90 := by
        have := a1.property
        rw [u90val] at this
        exact this
      have harrb : iter1.start.val < a1.val.length := by omega
      apply spec_bind (range_next_usize iter1 hlt)
      intro x Hx
      obtain ⟨o, iter2⟩ := x
      obtain ⟨ho, hstart2, hend2⟩ := Hx
      cases o with
      | none => exact absurd ho (by simp)
      | some i =>
        have hii : i = iter1.start := Option.some.inj ho
        subst hii
        apply spec_bind (Slice.index_usize_spec cdw iter1.start hcdwb)
        intro i1 hidx
        apply spec_bind (Array.update_spec a1 iter1.start i1 harrb)
        intro a2 hupd
        simp only [spec_ok]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · rw [hend2, hend1]
        · omega
        · intro t ht
          rw [hupd, Array.set_val_eq]
          have hcs : t = iter1.start.val ∨ t < iter1.start.val := by omega
          cases hcs with
          | inl hte =>
            subst hte
            rw [list_getD_set_self harrb]
            exact hidx.trans (List.getD_eq_getElem _ _ hcdwb).symm
          | inr htl =>
            rw [list_getD_set_ne (by omega) (by omega)]
            exact hcopy1 t htl
        · omega
    · -- none case: iterator exhausted
      have hge : iter1.start.val ≥ m := by omega
      apply spec_bind (range_next_usize_none iter1 (by omega))
      intro x Hx
      obtain ⟨o, iter2⟩ := x
      obtain ⟨ho, _⟩ := Hx
      cases o with
      | none =>
        apply (spec_ok (done a1)).2
        exact fun t ht => hcopy1 t (by omega)
      | some j => exact absurd ho (by simp)
  · -- hInv
    dsimp only
    exact ⟨hend, by omega, fun t ht => absurd ht (by omega)⟩

/-! ## E2: the LFSR shift loop -/

/-- The LFSR shift loop: after the sweep over positions `1..m`, every
position `t ∈ [1, m)` of the output slice holds the model value
`tmp[t-1] ^^^ (gate * g[t])` (u16 view), where `gate` is the byte-level
gate value and `g` the generator table view; length preserved. -/
theorem encode_shift_loop_spec
    (dfl : Std.U8)
    (cdw : Slice Std.U8) (rs_poly : Slice Std.U8)
    (tmp : Array Std.U8 90#usize) (gate_value : Std.U8)
    (m : Nat)
    (hm : 1 ≤ m)
    (hm90 : m ≤ 90)
    (hcdw : m ≤ cdw.val.length)
    (hpoly : m ≤ rs_poly.val.length)
    (iter : core.ops.range.Range Std.Usize)
    (hend : iter.«end».val = m) (hstart : iter.start.val = 1) :
    hqc_kem.reed_solomon_wa.reed_solomon_encode_wa_loop1_loop1 iter cdw rs_poly tmp gate_value
    ⦃ out => out.val.length = cdw.val.length ∧
      ∀ t, 1 ≤ t → t < m → regF dfl out t
        = regA dfl tmp (t-1) ^^^ tMul (UScalar.cast .U16 gate_value)
            (gpoly dfl rs_poly t) ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (st : core.ops.range.Range Std.Usize × Slice Std.U8) =>
      m - st.1.start.val)
    (inv := fun (st : core.ops.range.Range Std.Usize × Slice Std.U8) =>
      st.1.«end».val = m ∧ 1 ≤ st.1.start.val ∧ st.1.start.val ≤ m ∧
      st.2.val.length = cdw.val.length ∧
      (∀ t, 1 ≤ t → t < st.1.start.val → regF dfl st.2 t
        = regA dfl tmp (t-1) ^^^ tMul (UScalar.cast .U16 gate_value)
            (gpoly dfl rs_poly t)))
    (post := fun (s : Slice Std.U8) => s.val.length = cdw.val.length ∧
      ∀ t, 1 ≤ t → t < m → regF dfl s t
        = regA dfl tmp (t-1) ^^^ tMul (UScalar.cast .U16 gate_value)
            (gpoly dfl rs_poly t))
    (x := (iter, cdw))
  · -- hBody
    intro st hinv
    obtain ⟨iter1, m1⟩ := st
    obtain ⟨hend1, hge1, hle1, hlen1, hcopy1⟩ := hinv
    dsimp only at hend1 hge1 hle1 hlen1 hcopy1
    simp only [hqc_kem.reed_solomon_wa.reed_solomon_encode_wa_loop1_loop1.body]
    by_cases hlt : iter1.start.val < iter1.«end».val
    · -- some case: k_idx = iter1.start in [1, m)
      have hlt' : iter1.start.val < m := by omega
      have hprop : tmp.val.length = 90 := by
        have := tmp.property
        rw [u90val] at this
        exact this
      apply spec_bind (range_next_usize iter1 hlt)
      intro x Hx
      obtain ⟨o, iter2⟩ := x
      obtain ⟨ho, hstart2, hend2⟩ := Hx
      cases o with
      | none => exact absurd ho (by simp)
      | some k_idx =>
        have hkk : k_idx = iter1.start := Option.some.inj ho
        subst hkk
        -- i = k_idx - 1
        have hsubp : (1#usize : Std.Usize).val ≤ iter1.start.val := by
          rw [u1val]
          omega
        apply spec_bind (UScalar.sub_spec hsubp)
        intro i hisub
        obtain ⟨hisubv, _⟩ := hisub
        rw [u1val] at hisubv
        -- i1 = tmp[i]
        have harrb : i.val < tmp.val.length := by omega
        apply spec_bind (Array.index_usize_spec tmp i harrb)
        intro i1 hidxA
        -- i2 = cast u16 gate_value
        apply spec_bind (lift_cast_u16_val' gate_value)
        intro i2 hi2
        -- i3 = rs_poly[k_idx]
        have hpolyb : iter1.start.val < rs_poly.val.length := by omega
        apply spec_bind (Slice.index_usize_spec rs_poly iter1.start hpolyb)
        intro i3 hidx3
        -- i4 = cast u16 i3
        apply spec_bind (lift_cast_u16_val' i3)
        intro i4 hi4
        -- i5 = gf_mul i2 i4 (canonical inputs)
        have hi2can : i2.val < 256 := by rw [hi2]; exact cast_u8_canonical gate_value
        have hi4can : i4.val < 256 := by rw [hi4]; exact cast_u8_canonical i3
        apply spec_bind (gf_mul_ok' hi2can hi4can)
        intro i5 hgf
        -- i6 = cast u8 i5
        apply spec_bind (lift_cast_u8_val' i5)
        intro i6 hi6
        -- i7 = i1 ^^^ i6
        apply spec_bind (UScalar.xor_spec i1 i6)
        intro i7 hi7x
        obtain ⟨_, hi7bv⟩ := hi7x
        -- s = cdw.update k_idx i7
        have hcdwb : iter1.start.val < m1.val.length := by omega
        apply spec_bind (Slice.update_spec m1 iter1.start i7 hcdwb)
        intro s hupd
        simp only [spec_ok]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [hend2, hend1]
        · omega
        · omega
        · rw [hupd, Slice.set_val_eq, List.length_set]
          exact hlen1
        · -- the copy part: written position + already-written positions
          intro t ht1 ht2
          have hcs : t = iter1.start.val ∨ t < iter1.start.val := by omega
          cases hcs with
          | inl hte =>
            subst hte
            simp only [regF, regA, gpoly]
            rw [hupd, Slice.set_val_eq, list_getD_set_self hcdwb]
            -- value-level chain
            have hi7v : i7 = i1 ^^^ i6 := by
              apply U8.bv_eq_imp_eq
              rw [hi7bv, UScalar.bv_xor]
            rw [hi7v, cast16_xor]
            -- the tmp side
            rw [hidxA, ← List.getD_eq_getElem _ _ harrb]
            -- the gf_mul side
            have hi5can : i5.val < 256 := by
              rw [hgf]
              exact (tMul_canonical _ _)
            rw [hi6, cast816_idem hi5can, hgf, hi2, hi4, hidx3,
              ← List.getD_eq_getElem _ _ hpolyb]
            rw [hisubv]
          | inr htl =>
            simp only [regF]
            rw [hupd, Slice.set_val_eq]
            have hjb : t < m1.val.length := by omega
            rw [list_getD_set_ne (by omega) hjb]
            exact hcopy1 t ht1 htl
        · omega
    · -- none case: iterator exhausted
      have hge : iter1.start.val ≥ m := by omega
      apply spec_bind (range_next_usize_none iter1 (by omega))
      intro x Hx
      obtain ⟨o, iter2⟩ := x
      obtain ⟨ho, _⟩ := Hx
      cases o with
      | none =>
        apply (spec_ok (done m1)).2
        exact ⟨hlen1, fun t ht1 ht2 => hcopy1 t ht1 (by omega)⟩
      | some j => exact absurd ho (by simp)
  · -- hInv
    dsimp only
    exact ⟨hend, by omega, by omega, rfl, fun t ht1 ht2 => absurd ht2 (by omega)⟩

/-! ## The gate loop -/

theorem u8_zero_val : (0#u8 : Std.U8).val = 0 := by native_decide

/-- The u16 cast of the zero byte is the zero u16. -/
theorem cast16_zero : UScalar.cast .U16 (0#u8) = 0#u16 := by
  apply u16_val_eq_eq
  have h16 : (UScalarTy.U16.numBits) = 16 := by native_decide
  rw [UScalar.cast_val_eq, h16, u8_zero_val, u16_zero_val]
  omega

/-- Unrolling a run from the back: the last step of `lfsrRun g d m (fuel+1) j r`
    is `lfsrStep g (d (fuel+j) ^^^ R (m-1)) R` with `R = lfsrRun g d m fuel j r`. -/
theorem lfsrRun_last {g d : Nat → Std.U16} (m : Nat) (fuel : Nat) :
    ∀ (j : Nat) (r : Nat → Std.U16) (q : Nat),
    lfsrRun g d m (fuel+1) j r q
      = lfsrStep g (d (fuel+j) ^^^ (lfsrRun g d m fuel j r) (m-1))
          (lfsrRun g d m fuel j r) q := by
  induction fuel with
  | zero =>
    intro j r q
    show lfsrRun g d m (0+1) j r q
      = lfsrStep g (d (0+j) ^^^ (lfsrRun g d m 0 j r) (m-1)) (lfsrRun g d m 0 j r) q
    rw [lfsrRun_succ, lfsrRun_zero]
    simp only [Nat.zero_add]
    rfl
  | succ fuel ih =>
    intro j r q
    rw [lfsrRun_succ, ih, lfsrRun_succ]
    have hidx : fuel + (j + 1) = (fuel + 1) + j := by omega
    rw [hidx]

/-- The gate loop `reed_solomon_encode_wa_loop1`: after `k` gate steps the
extracted loop's parity region [0, m) is exactly the byte view of the
model register `lfsrRun g d m k 0 (fun _ => 0)` (= the register part of
`cwordOf`), for a zero-initialized parity region. -/
theorem encode_gate_loop_spec
    (dfl : Std.U8) (cdw msg rs_poly : Slice Std.U8) (n1 k : Std.Usize)
    (m : Nat)
    (hk1 : 1 ≤ k.val) (hm : 0 < m) (hm90 : m ≤ 90)
    (hcdw : n1.val ≤ cdw.val.length) (hmsg : k.val ≤ msg.val.length)
    (hpoly : m ≤ rs_poly.val.length)
    (hmk : m = n1.val - k.val)
    (hzero : ∀ j, j < m → cdw.val.getD j dfl = 0#u8)
    (iter : core.ops.range.Range Std.Usize)
    (hend : iter.«end».val = k.val) (hstart : iter.start.val = 0) :
    hqc_kem.reed_solomon_wa.reed_solomon_encode_wa_loop1 iter cdw msg n1 k rs_poly
    ⦃ out => out.val.length = cdw.val.length ∧
      ∀ j, j < m → regF dfl out j
        = lfsrRun (gpoly dfl rs_poly) (dmsg dfl msg k.val) m k.val 0 (fun _ => 0#u16) j ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (st : core.ops.range.Range Std.Usize × Slice Std.U8) =>
      k.val - st.1.start.val)
    (inv := fun (st : core.ops.range.Range Std.Usize × Slice Std.U8) =>
      st.1.«end».val = k.val ∧ st.1.start.val ≤ k.val ∧
      st.2.val.length = cdw.val.length ∧
      (∀ j, j < m → regF dfl st.2 j
        = lfsrRun (gpoly dfl rs_poly) (dmsg dfl msg k.val) m st.1.start.val 0
            (fun _ => 0#u16) j))
    (post := fun (s : Slice Std.U8) => s.val.length = cdw.val.length ∧
      ∀ j, j < m → regF dfl s j
        = lfsrRun (gpoly dfl rs_poly) (dmsg dfl msg k.val) m k.val 0 (fun _ => 0#u16) j)
    (x := (iter, cdw))
  · -- hBody
    intro st hinv
    obtain ⟨iter1, m1⟩ := st
    obtain ⟨hend1, hstart1, hlen1, hreg1⟩ := hinv
    dsimp only at hend1 hstart1 hlen1 hreg1
    simp only [hqc_kem.reed_solomon_wa.reed_solomon_encode_wa_loop1.body]
    by_cases hlt : iter1.start.val < iter1.«end».val
    · -- some case: gate index i = iter1.start < k
      have hlt' : iter1.start.val < k.val := by omega
      have hmcdw : m ≤ cdw.val.length := by omega
      apply spec_bind (range_next_usize iter1 hlt)
      intro x Hx
      obtain ⟨o, iter2⟩ := x
      obtain ⟨ho, hstart2, hend2⟩ := Hx
      cases o with
      | none => exact absurd ho (by simp)
      | some i =>
        have hii : i = iter1.start := Option.some.inj ho
        subst hii
        -- m := n1 - k (usize sub, cannot underflow since k <= n1)
        have hnk : k.val ≤ n1.val := by omega
        apply spec_bind (UScalar.sub_spec hnk)
        intro mus hmsub
        obtain ⟨hmsubv, _⟩ := hmsub
        -- tmp := Array.repeat 90 0 (pure); tmp1 = copy of cdw[0..mus)
        have hmval : mus.val = m := by rw [hmsubv]; omega
        apply spec_bind (encode_tmpcopy_loop_spec dfl m1
          (Array.repeat 90#usize 0#u8) (m := mus.val)
          (by omega) (show mus.val ≤ m1.val.length by omega)
          { start := 0#usize, «end» := mus } (by rfl) u0val)
        intro tmp1 htmp
        -- i1 = k - 1
        have hk1' : (1#usize : Std.Usize).val ≤ k.val := by rw [u1val]; omega
        apply spec_bind (UScalar.sub_spec hk1')
        intro i1 hsub1
        obtain ⟨hsub1v, _⟩ := hsub1
        rw [u1val] at hsub1v
        -- i2 = i1 - i (msg index from the back)
        have hi1b : iter1.start.val ≤ i1.val := by omega
        apply spec_bind (UScalar.sub_spec hi1b)
        intro i2 hsub2
        obtain ⟨hsub2v, _⟩ := hsub2
        -- i3 = msg[i2]
        have hmsgb : i2.val < msg.val.length := by omega
        apply spec_bind (Slice.index_usize_spec msg i2 hmsgb)
        intro i3 hidx3
        -- i4 = m - 1
        have hm1 : (1#usize : Std.Usize).val ≤ mus.val := by rw [u1val]; omega
        apply spec_bind (UScalar.sub_spec hm1)
        intro i4 hsub4
        obtain ⟨hsub4v, _⟩ := hsub4
        rw [u1val] at hsub4v
        -- i5 = tmp1[i4]
        have hprop : tmp1.val.length = 90 := by
          have := tmp1.property
          rw [u90val] at this
          exact this
        have hi4b : i4.val < tmp1.val.length := by omega
        apply spec_bind (Array.index_usize_spec tmp1 i4 hi4b)
        intro i5 hidx5
        -- gate_value = i3 ^^^ i5
        apply spec_bind (UScalar.xor_spec i3 i5)
        intro gate_value hgvx
        obtain ⟨_, hgvbv⟩ := hgvx
        -- cdw1 = the shift loop over [1, m)
        apply spec_bind (encode_shift_loop_spec dfl m1 rs_poly tmp1 gate_value
          (m := mus.val) (by omega) (by omega) (show mus.val ≤ m1.val.length by omega)
          (by omega) { start := 1#usize, «end» := mus } (by rfl) u1val)
        intro cdw1 hshift
        obtain ⟨hlen2, hshiftval⟩ := hshift
        -- i6 = cast u16 gate_value
        apply spec_bind (lift_cast_u16_val' gate_value)
        intro i6 hi6x
        -- i7 = rs_poly[0]
        have hp0 : (0#usize : Std.Usize).val < rs_poly.val.length := by
          rw [u0val]; omega
        apply spec_bind (Slice.index_usize_spec rs_poly 0#usize hp0)
        intro i7 hidx7
        -- i8 = cast u16 i7
        apply spec_bind (lift_cast_u16_val' i7)
        intro i8 hi8x
        -- i9 = gf_mul i6 i8
        have hi6can : i6.val < 256 := by rw [hi6x]; exact cast_u8_canonical gate_value
        have hi8can : i8.val < 256 := by rw [hi8x]; exact cast_u8_canonical i7
        apply spec_bind (gf_mul_ok' hi6can hi8can)
        intro i9 hi9x
        -- i10 = cast u8 i9
        apply spec_bind (lift_cast_u8_val' i9)
        intro i10 hi10x
        -- s = cdw1.update 0 i10
        have h0b : (0#usize : Std.Usize).val < cdw1.val.length := by
          rw [u0val]; omega
        apply spec_bind (Slice.update_spec cdw1 0#usize i10 h0b)
        intro s hupd
        simp only [spec_ok]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [hend2, hend1]
        · omega
        · rw [hupd, Slice.set_val_eq, List.length_set, hlen2]
          exact hlen1
        · -- the register invariant: new state = lfsrStep of the run
          intro j hj
          -- the gate value as the model sees it (expanded form)
          have hgv : gate_value = i3 ^^^ i5 := by
            apply U8.bv_eq_imp_eq
            rw [hgvbv, UScalar.bv_xor]
          have hgate : UScalar.cast .U16 gate_value
              = UScalar.cast .U16 (msg.val.getD (k.val - 1 - iter1.start.val) dfl)
                ^^^ ((lfsrRun (gpoly dfl rs_poly) (dmsg dfl msg k.val) m
                  iter1.start.val 0 (fun _ => 0#u16)) (m-1)) := by
            rw [hgv, cast16_xor, hidx3, ← List.getD_eq_getElem (↑msg) dfl hmsgb,
              show (↑i2) = k.val - 1 - iter1.start.val from by omega,
              hidx5, ← List.getD_eq_getElem (↑tmp1) dfl hi4b,
              show (↑i4) = m - 1 from by omega,
              htmp (m-1) (by omega)]
            have hrm : UScalar.cast .U16 (m1.val.getD (m-1) dfl)
              = lfsrRun (gpoly dfl rs_poly) (dmsg dfl msg k.val) m iter1.start.val 0
                  (fun _ => 0#u16) (m-1) := hreg1 (m-1) (by omega)
            rw [hrm]
          -- rewrite the run through its last-step unrolling
          have hrun := lfsrRun_last (g := gpoly dfl rs_poly) (d := dmsg dfl msg k.val) m
            iter1.start.val 0 (fun _ => 0#u16) j
          rw [Nat.add_zero] at hrun
          rw [hstart2, hrun]
          rw [show iter1.start.val + 0 = iter1.start.val from by omega]
          by_cases hj0 : j = 0
          · -- position 0: s[0] = the feedback product
            subst hj0
            simp only [regF, gpoly, dmsg]
            have h0b' : 0 < cdw1.val.length := by rw [u0val] at h0b; exact h0b
            rw [hupd, Slice.set_val_eq, u0val, list_getD_set_self h0b']
            have hgpoly0 : i7 = (rs_poly.val).getD (0#usize : Std.Usize).val dfl := by
              rw [hidx7]
              exact (List.getD_eq_getElem _ _ hp0).symm
            rw [hi10x, cast816_idem (by rw [hi9x]; exact tMul_canonical _ _), hi9x,
              hi6x, hi8x, hgpoly0, u0val]
            rw [hgate, lfsrStep_zero]
            rfl
          · -- position j in [1, m): the shifted register value
            have hj1 : 1 ≤ j := by omega
            have hjm : j < mus.val := by omega
            simp only [regF, regA, gpoly, dmsg]
            have h0ne : 0 ≠ j := by omega
            have hjb : j < cdw1.val.length := by omega
            rw [hupd, Slice.set_val_eq, u0val]
            rw [list_getD_set_ne h0ne hjb]
            have hsh : UScalar.cast .U16 (cdw1.val.getD j dfl)
              = UScalar.cast .U16 (tmp1.val.getD (j-1) dfl)
                ^^^ tMul (UScalar.cast .U16 gate_value)
                    (UScalar.cast .U16 (rs_poly.val.getD j dfl)) :=
              hshiftval j hj1 hjm
            rw [hsh]
            rw [htmp (j-1) (by omega)]
            have hrj : UScalar.cast .U16 (m1.val.getD (j-1) dfl)
              = lfsrRun (gpoly dfl rs_poly) (dmsg dfl msg k.val) m iter1.start.val 0
                  (fun _ => 0#u16) (j-1) := hreg1 (j-1) (by omega)
            rw [hrj, hgate]
            conv => rhs; arg 4; rw [show j = j - 1 + 1 from by omega]
            rw [lfsrStep_succ, show j - 1 + 1 = j from by omega]
            rfl
        · omega
    · -- none case: iterator exhausted
      have hge : iter1.start.val ≥ k.val := by omega
      apply spec_bind (range_next_usize_none iter1 (by omega))
      intro x Hx
      obtain ⟨o, iter2⟩ := x
      obtain ⟨ho, _⟩ := Hx
      cases o with
      | none =>
        have hsk : iter1.start.val = k.val := by omega
        rw [hsk] at hreg1
        apply (spec_ok (done m1)).2
        exact ⟨hlen1, fun j hj => hreg1 j hj⟩
      | some j => exact absurd ho (by simp)
  · -- hInv
    dsimp only
    refine ⟨hend, by omega, rfl, ?_⟩
    intro j hj
    have hz : cdw.val.getD j dfl = 0#u8 := hzero j hj
    rw [hstart]
    show UScalar.cast .U16 (cdw.val.getD j dfl) = (fun _ : Nat => 0#u16) j
    rw [hz, cast16_zero]

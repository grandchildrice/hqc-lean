import Lfsr

open Aeneas Aeneas.Std Result ControlFlow Error WP

/-!
# Contract 3, the compute_syndromes bridge (intent i10826, item 3)

Pattern-B (`loop.spec_decr_nat`) spec of the EXTRACTED syndrome
computation, linking the Result-monadic loops to the list-level `xsum`
model of Lfsr.lean (fact #10824):

  for every syndrome index `i < 2*delta`, the extracted
  `compute_syndromes_wa` writes, at position `i`, exactly the model value
    `xsum (fun t => tMul (cast cdw[t]) (betaE i t)) n1`.

Layer proven here: the inner fold `compute_syndromes_wa_loop0_loop0`
(positions 1..n-1). The fold order reconciles with `xsum` because the
extracted fold xors on the left and `xsum_succ` xors the new element on
the left of the tail as well, so each step extension is `u16_xor_comm`.
-/

set_option maxHeartbeats 2000000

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

/-- Re-export of the range-iterator step specs (as in CopyLoops.lean). -/
theorem range_next_usize (range : core.ops.range.Range Std.Usize)
    (hlt : range.start.val < range.«end».val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize range
    ⦃ (opt : Option Std.Usize) (range' : core.ops.range.Range Std.Usize) =>
      opt = some range.start ∧
      range'.start.val = range.start.val + 1 ∧
      range'.«end» = range.«end» ⦄ :=
  core.iter.range.IteratorRange.next_UScalar_some_spec (by intro x; rfl) (by intro a b; rfl)
    range hlt

theorem range_next_usize_none (range : core.ops.range.Range Std.Usize)
    (hge : range.start.val ≥ range.«end».val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize range
    ⦃ (opt : Option Std.Usize) (range' : core.ops.range.Range Std.Usize) =>
      opt = none ∧ range' = range ⦄ :=
  core.iter.range.IteratorRange.next_UScalar_none_spec (by intro a b; rfl) range hge

/-- usize literal value facts (opaque atoms for omega otherwise). -/
theorem u1val : (1#usize : Std.Usize).val = 1 := by native_decide
theorem u255val : (255#usize : Std.Usize).val = 255 := by native_decide

/-- Fully-typed lift-cast lemma (u8 -> u16). -/
private theorem lift_cast_u16_val (x : Std.U8) :
    lift (UScalar.cast .U16 x) ⦃ y => y = UScalar.cast .U16 x ⦄ := by
  simp only [lift, spec_ok]

/-- gf_mul as a step lemma (canonical inputs, via Layer1's table identity). -/
private theorem gf_mul_ok {x y : Std.U16} (hx : x.val < 256) (hy : y.val < 256) :
    hqc_kem.gf256.gf_mul x y ⦃ z => z = tMul x y ⦄ := by
  rw [gf_mul_eq_tMul x y hx hy]
  exact (spec_ok (tMul x y)).2 rfl

/-! ## The inner fold loop -/

theorem syn_inner_loop_spec
    (dflu8 : Std.U8) (dfl16 : Std.U16) (cdw : Slice Std.U8) (i : Std.Usize)
    (syn : Slice Std.U16) (n : Nat)
    (hilen : i.val < syn.val.length)
    (hcdw : n ≤ cdw.val.length)
    (h1n : 1 ≤ n)
    (hpmul : (i.val + 1) * n ≤ UScalar.max .Usize)
    (iter : core.ops.range.Range Std.Usize)
    (hend : iter.«end».val = n) (hstart : iter.start.val = 1) :
    hqc_kem.reed_solomon_wa.compute_syndromes_wa_loop0_loop0 iter syn cdw i
    ⦃ out => out.val.length = syn.val.length ∧
      out.val.getD i.val dfl16 =
        (syn.val.getD i.val dfl16) ^^^
          xsum (fun t => tMul (UScalar.cast .U16 (cdw.val.getD (1+t) dflu8))
            (betaE i.val (1+t))) (n - 1) ∧
      (∀ q, q ≠ i.val → q < syn.val.length →
        out.val.getD q dfl16 = syn.val.getD q dfl16) ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (st : core.ops.range.Range Std.Usize × Slice Std.U16) => n - st.1.start.val)
    (inv := fun (st : core.ops.range.Range Std.Usize × Slice Std.U16) =>
      st.1.«end».val = n ∧ 1 ≤ st.1.start.val ∧ st.1.start.val ≤ n ∧
      st.2.val.length = syn.val.length ∧
      (∀ q, q ≠ i.val → q < syn.val.length →
        st.2.val.getD q dfl16 = syn.val.getD q dfl16) ∧
      st.2.val.getD i.val dfl16 =
        (syn.val.getD i.val dfl16) ^^^
          xsum (fun t => tMul (UScalar.cast .U16 (cdw.val.getD (1+t) dflu8))
            (betaE i.val (1+t))) (st.1.start.val - 1))
    (post := fun (m : Slice Std.U16) => m.val.length = syn.val.length ∧
      m.val.getD i.val dfl16 =
        (syn.val.getD i.val dfl16) ^^^
          xsum (fun t => tMul (UScalar.cast .U16 (cdw.val.getD (1+t) dflu8))
            (betaE i.val (1+t))) (n - 1) ∧
      (∀ q, q ≠ i.val → q < syn.val.length →
        m.val.getD q dfl16 = syn.val.getD q dfl16))
    (x := (iter, syn))
  · -- hBody
    intro st hinv
    obtain ⟨iter1, m1⟩ := st
    obtain ⟨hend1, hge1, hle1, hlen1, hoth1, hpos1⟩ := hinv
    dsimp only at hend1 hge1 hle1 hlen1 hoth1 hpos1
    simp only [hqc_kem.reed_solomon_wa.compute_syndromes_wa_loop0_loop0.body]
    by_cases hlt : iter1.start.val < iter1.«end».val
    · -- some case
      have hlt' : iter1.start.val < n := by omega
      have hcdwj : iter1.start.val < cdw.val.length := by omega
      apply spec_bind (range_next_usize iter1 hlt)
      intro x Hx
      obtain ⟨o, iter2⟩ := x
      obtain ⟨ho, hstart2, hend2⟩ := Hx
      cases o with
      | none => exact absurd ho (by simp)
      | some j =>
        have hjj : j = iter1.start := Option.some.inj ho
        subst hjj
        -- i1 = i + 1 (usize add)
        have hi1max : i.val + 1 ≤ UScalar.max .Usize := by
          rw [UScalar.max_USize_eq]
          have h1 : syn.val.length ≤ Usize.max := syn.property
          omega
        apply spec_bind (UScalar.add_spec hi1max)
        intro i1 hadd1
        rw [u1val] at hadd1
        -- i2 = i1 * j (usize mul)
        have hmulmax : i1.val * iter1.start.val ≤ UScalar.max .Usize := by
          rw [UScalar.max_USize_eq, hadd1]
          have h1 : (↑i + 1) * iter1.start.val ≤ (↑i + 1) * n :=
            Nat.mul_le_mul_left _ hle1
          have h2 := hpmul
          rw [UScalar.max_USize_eq] at h2
          omega
        apply spec_bind (UScalar.mul_spec hmulmax)
        intro i2 hmul
        -- pow = i2 % 255 (usize rem)
        apply spec_bind (UScalar.rem_spec i2 (by native_decide))
        intro pow hpow
        rw [u255val] at hpow
        have hpowlt : pow.val < 255 := by
          rw [hpow]
          have : (i1.val * iter1.start.val) % 255 < 255 := Nat.mod_lt _ (by native_decide)
          omega
        -- i3 = cdw[j]
        apply spec_bind (Slice.index_usize_spec cdw iter1.start hcdwj)
        intro i3 hidx3
        -- i4 = cast u16 i3
        apply spec_bind (lift_cast_u16_val i3)
        intro i4 hi4
        -- i5 = GF_EXP[pow]
        have hGFlen : pow.val < hqc_kem.gf256.GF_EXP.val.length := by
          have : hqc_kem.gf256.GF_EXP.val.length = 258 := by native_decide
          omega
        apply spec_bind (Array.index_usize_spec hqc_kem.gf256.GF_EXP pow hGFlen)
        intro i5 hidx5
        have hi5can : i5.val < 256 := by
          rw [hidx5]
          rw [← List.getD_eq_getElem _ _ hGFlen]
          exact E_canonical pow.val (by omega)
        have hi4can : i4.val < 256 := by
          rw [hi4, U8.cast_U16_val_eq]
          exact U8.lt_succ_max _
        -- i6 = gf_mul i4 i5
        apply spec_bind (gf_mul_ok hi4can hi5can)
        intro i6 hgf
        -- i7 = syndromes[i]
        have hibound : i.val < m1.val.length := by omega
        apply spec_bind (Slice.index_usize_spec m1 i hibound)
        intro i7 hidx7
        -- i8 = i7 ^^^ i6
        apply spec_bind (UScalar.xor_spec i7 i6)
        intro i8 hi8
        obtain ⟨_, hi8bv⟩ := hi8
        -- s = syndromes.update i i8
        apply spec_bind (Slice.update_spec m1 i i8 hibound)
        intro s hupd
        simp only [spec_ok]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [hend2, hend1]
        · omega
        · omega
        · rw [hupd, Slice.set_val_eq, List.length_set]
          exact hlen1
        · -- other positions untouched at i's update
          intro q hq hqlt
          rw [hupd, Slice.set_val_eq]
          have hjb : q < m1.val.length := by omega
          rw [list_getD_set_ne (by omega) hjb]
          exact hoth1 q hq (by omega)
        · -- position i: the extended accumulator
          rw [hupd, Slice.set_val_eq, list_getD_set_self hibound]
          -- i8 = i7 ^^^ i6 (value-level equality)
          have hi8eq : i8 = i7 ^^^ i6 := by
            apply U16.bv_eq_imp_eq
            rw [hi8bv, UScalar.bv_xor]
          rw [hi8eq]
          -- rewrite i7 into getD form (the current accumulator)
          rw [hidx7, ← List.getD_eq_getElem _ _ hibound]
          -- the accumulated value before this step, from the invariant
          rw [hpos1]
          -- the addend: i6 = tMul i4 i5 with the table/model identification
          rw [hgf, hi4, hidx3, ← List.getD_eq_getElem (↑cdw) dflu8 hcdwj]
          have hi5eq : i5 = E pow.val := by
            rw [hidx5]
            exact (List.getD_eq_getElem _ _ hGFlen).symm
          rw [hi5eq]
          -- normalize the segment count on the target side: iter2.start - 1
          -- = (iter1.start - 1) + 1
          have hcount : iter2.start.val - 1 = (iter1.start.val - 1) + 1 := by omega
          rw [hcount, xsum_succ]
          -- normalize the fresh segment index 1 + (iter1.start - 1)
          have hindex : 1 + (iter1.start.val - 1) = iter1.start.val := by omega
          rw [hindex]
          -- betaE identification: betaE i start = E pow
          have hbeta : betaE i.val iter1.start.val = E pow.val := by
            show E (((i.val + 1) * iter1.start.val) % 255) = E pow.val
            rw [← hadd1, ← hmul, ← hpow]
          rw [hbeta]
          -- the order shuffle: (a ^ x) ^ d = a ^ (d ^ x)
          rw [← u16_xor_assoc]
          exact congrArg (fun X => syn.val.getD i.val dfl16 ^^^ X) (u16_xor_comm _ _)
        · omega
    · -- none case: iterator exhausted
      apply spec_bind (range_next_usize_none iter1 (by omega))
      intro x Hx
      obtain ⟨o, iter2⟩ := x
      obtain ⟨ho, _⟩ := Hx
      cases o with
      | none =>
        apply (spec_ok (done m1)).2
        refine ⟨hlen1, ?_, fun q hq hqlt => hoth1 q hq hqlt⟩
        have hsn : iter1.start.val = n := by omega
        rw [hsn] at hpos1
        exact hpos1
      | some j => exact absurd ho (by simp)
  · -- hInv
    dsimp only
    refine ⟨hend, by omega, by omega, rfl, fun q hq hqlt => rfl, ?_⟩
    have : xsum (fun t => tMul (UScalar.cast .U16 (cdw.val.getD (1+t) dflu8))
        (betaE i.val (1+t))) (iter.start.val - 1) = 0#u16 := by
      rw [hstart, Nat.sub_self, xsum_zero]
    rw [this, u16_xor_zero]

/-! ## The outer syndrome loop -/

/-- usize literal value facts for the outer loop. -/
theorem u0val : (0#usize : Std.Usize).val = 0 := by native_decide
theorem u2val : (2#usize : Std.Usize).val = 2 := by native_decide

/-- The full compute_syndromes bridge: the extracted function's output at
    every syndrome index `q < 2*delta` is the model `xsum` fold. -/
theorem compute_syndromes_wa_spec
    (dflu8 : Std.U8) (dfl16 : Std.U16) (cdw : Slice Std.U8)
    (syndromes : Slice Std.U16) (n1 : Std.Usize) (delta : Std.Usize)
    (h1n : 1 ≤ n1.val)
    (hsynlen : 2 * delta.val ≤ syndromes.val.length)
    (hcdw : n1.val ≤ cdw.val.length)
    (hpmullo : (2 * delta.val) * n1.val ≤ UScalar.max .Usize) :
    hqc_kem.reed_solomon_wa.compute_syndromes_wa syndromes cdw n1 delta
    ⦃ out => out.val.length = syndromes.val.length ∧
      (∀ q, q < 2 * delta.val → out.val.getD q dfl16 =
        xsum (fun t => tMul (UScalar.cast .U16 (cdw.val.getD t dflu8)) (betaE q t)) n1.val) ∧
      (∀ q, 2 * delta.val ≤ q → q < syndromes.val.length →
        out.val.getD q dfl16 = syndromes.val.getD q dfl16) ⦄ := by
  -- unfold compute_syndromes_wa: 2#usize * delta then loop0 {0, i}
  have h2max : (2#usize).val * delta.val ≤ UScalar.max .Usize := by
    rw [u2val, UScalar.max_USize_eq]
    have h3 : 2 * delta.val ≤ 2 * delta.val * n1.val :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h2 := hpmullo
    rw [UScalar.max_USize_eq] at h2
    omega
  simp only [hqc_kem.reed_solomon_wa.compute_syndromes_wa]
  apply spec_bind (UScalar.mul_spec h2max)
  intro sz0 hsz0
  rw [u2val] at hsz0
  apply loop.spec_decr_nat
    (measure := fun (st : core.ops.range.Range Std.Usize × Slice Std.U16) => 2 * delta.val - st.1.start.val)
    (inv := fun (st : core.ops.range.Range Std.Usize × Slice Std.U16) =>
      st.1.«end».val = sz0.val ∧ st.1.start.val ≤ sz0.val ∧
      st.2.val.length = syndromes.val.length ∧
      (∀ q, q < st.1.start.val → st.2.val.getD q dfl16 =
        xsum (fun t => tMul (UScalar.cast .U16 (cdw.val.getD t dflu8)) (betaE q t)) n1.val) ∧
      (∀ q, st.1.start.val ≤ q → q < syndromes.val.length →
        st.2.val.getD q dfl16 = syndromes.val.getD q dfl16))
    (post := fun (m : Slice Std.U16) => m.val.length = syndromes.val.length ∧
      (∀ q, q < 2 * delta.val → m.val.getD q dfl16 =
        xsum (fun t => tMul (UScalar.cast .U16 (cdw.val.getD t dflu8)) (betaE q t)) n1.val) ∧
      (∀ q, 2 * delta.val ≤ q → q < syndromes.val.length →
        m.val.getD q dfl16 = syndromes.val.getD q dfl16))
    (x := ({ start := 0#usize, «end» := sz0 }, syndromes))
  · -- hBody
    intro st hinv
    obtain ⟨iter1, m1⟩ := st
    obtain ⟨hend1, hstart1, hlen1, hcopy1, hcopyb⟩ := hinv
    dsimp only at hend1 hstart1 hlen1 hcopy1 hcopyb
    simp only [hqc_kem.reed_solomon_wa.compute_syndromes_wa_loop0.body]
    by_cases hlt : iter1.start.val < iter1.«end».val
    · -- some case
      have hlt' : iter1.start.val < sz0.val := by omega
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
        -- s = syndromes.update i 0#u16 (zero the position)
        apply spec_bind (Slice.update_spec m1 iter1.start (0#u16) hibound)
        intro s hupd
        have hslen : s.val.length = m1.val.length := by
          rw [hupd, Slice.set_val_eq, List.length_set]
        -- length of the zeroed slice
        have hpmuli : (iter1.start.val + 1) * n1.val ≤ UScalar.max .Usize := by
          have h1 : iter1.start.val + 1 ≤ 2 * delta.val := by omega
          have h2 : (iter1.start.val + 1) * n1.val ≤ (2 * delta.val) * n1.val :=
            Nat.mul_le_mul_right _ h1
          have h3 := hpmullo
          rw [UScalar.max_USize_eq] at h3
          omega
        have hlenS : iter1.start.val < s.val.length := by
          rw [hupd, Slice.set_val_eq, List.length_set]
          exact hibound
        -- the inner fold over 1..n1 (apply the inner spec lemma)
        apply spec_bind (syn_inner_loop_spec dflu8 dfl16 cdw iter1.start s n1.val
          hlenS hcdw h1n hpmuli { start := 1#usize, «end» := n1 }
          (by rfl) u1val)
        intro syndromes1 hinner
        obtain ⟨hlenin, hposin, hothin⟩ := hinner
        -- i1 = cdw[0]
        have hcdw0 : (0#usize : Std.Usize).val < cdw.val.length := by
          rw [u0val]
          omega
        apply spec_bind (Slice.index_usize_spec cdw 0#usize hcdw0)
        intro i1 hidx1
        -- i2 = cast u16 i1
        apply spec_bind (lift_cast_u16_val i1)
        intro i2 hi2
        -- i3 = syndromes1[i]
        have hib2 : iter1.start.val < syndromes1.val.length := by omega
        apply spec_bind (Slice.index_usize_spec syndromes1 iter1.start hib2)
        intro i3 hidx3
        -- i4 = i3 ^^^ i2
        apply spec_bind (UScalar.xor_spec i3 i2)
        intro i4 hi4
        obtain ⟨_, hi4bv⟩ := hi4
        -- s1 = syndromes1.update i i4
        apply spec_bind (Slice.update_spec syndromes1 iter1.start i4 hib2)
        intro s1 hupd1
        simp only [spec_ok]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [hend2, hend1]
        · omega
        · rw [hupd1, Slice.set_val_eq, List.length_set, hlenin]
          rw [hupd, Slice.set_val_eq, List.length_set]
          exact hlen1
        · -- written positions extension
          intro q hq
          have hcs : q = iter1.start.val ∨ q < iter1.start.val := by omega
          cases hcs with
          | inl hqe =>
            subst hqe
            rw [hupd1, Slice.set_val_eq, list_getD_set_self hib2]
            have hi4eq : i4 = i3 ^^^ i2 := by
              apply U16.bv_eq_imp_eq
              rw [hi4bv, UScalar.bv_xor]
            rw [hi4eq, hidx3, ← List.getD_eq_getElem (↑syndromes1) dfl16 hib2]
            -- the inner fold value at position start
            rw [hposin]
            -- the pre-call position value is the zeroed slot
            rw [hupd, Slice.set_val_eq, list_getD_set_self hibound]
            rw [u16_zero_xor]
            -- i2 is the cast of cdw[0]; normalize into the getD form
            rw [hi2, hidx1, ← List.getD_eq_getElem (↑cdw) dflu8 hcdw0]
            -- the cdw[0] term as the model f 0, via betaE start 0 = 1 and tMul_one_right
            have hc0 : betaE iter1.start.val 0 = 1#u16 := betaE_zero _
            have hxcan : (UScalar.cast .U16 (cdw.val.getD 0 dflu8)).val < 256 := by
              rw [U8.cast_U16_val_eq]
              exact U8.lt_succ_max _
            have hx0 : tMul (UScalar.cast .U16 (cdw.val.getD 0 dflu8)) 1#u16
                = UScalar.cast .U16 (cdw.val.getD 0 dflu8) :=
              tMul_one_right hxcan
            have hn1 : n1.val = 1 + (n1.val - 1) := by omega
            rw [u0val]
            rw [hn1, xsum_split]
            have hcnt : 1 + (n1.val - 1) - 1 = n1.val - 1 := by omega
            rw [hcnt]
            rw [xsum_succ, xsum_zero, u16_xor_zero]
            rw [hc0, hx0]
            exact u16_xor_comm _ _
          | inr hql =>
            have hqin : q ≠ iter1.start.val ∧ q < syndromes1.val.length := by omega
            have hqlt : q < syndromes.val.length := by omega
            rw [hupd1, Slice.set_val_eq]
            have hjb : q < syndromes1.val.length := by omega
            rw [list_getD_set_ne (by omega) hjb]
            rw [hothin q (by omega) (by omega)]
            -- the zeroed slot s agrees with m1 away from start
            rw [hupd, Slice.set_val_eq]
            have hjb2 : q < m1.val.length := by omega
            rw [list_getD_set_ne (by omega) hjb2]
            -- q < iter1.start: the outer copy invariant applies directly
            exact hcopy1 q hql
        · -- untouched suffix shrunk
          intro q hqle hqlt
          have hcs : q = iter1.start.val ∨ iter1.start.val < q := by omega
          cases hcs with
          | inl hqe =>
            subst hqe
            -- position q = start was written this round: it is now the new value,
            -- which the hqle hypothesis cannot reach (start+1 <= start is absurd)
            omega
          | inr hqgt =>
            rw [hupd1, Slice.set_val_eq]
            have hjb : q < syndromes1.val.length := by omega
            rw [list_getD_set_ne (by omega) hjb]
            rw [hothin q (by omega) (by omega)]
            -- the zeroed slot s agrees with m1 away from start
            rw [hupd, Slice.set_val_eq]
            have hjb2 : q < m1.val.length := by omega
            rw [list_getD_set_ne (by omega) hjb2]
            exact hcopyb q (by omega) hqlt
        · omega
    · -- none case: iterator exhausted, start = sz0 = 2*delta
      have hge : iter1.start.val ≥ sz0.val := by omega
      apply spec_bind (range_next_usize_none iter1 (by omega))
      intro x Hx
      obtain ⟨o, iter2⟩ := x
      obtain ⟨ho, _⟩ := Hx
      cases o with
      | none =>
        apply (spec_ok (done m1)).2
        refine ⟨hlen1, ?_, ?_⟩
        · intro q hq
          exact hcopy1 q (by omega)
        · intro q hq hqlen
          exact hcopyb q (by omega) hqlen
      | some j => exact absurd ho (by simp)
  · -- hInv: the initial state {{start := 0}, syndromes}
    dsimp only
    refine ⟨rfl, (by rw [u0val]; omega), rfl, ?_, fun q hq hqlt => rfl⟩
    intro q hq
    rw [u0val] at hq
    omega

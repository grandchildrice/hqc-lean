import Layer1
open Aeneas Aeneas.Std Result ControlFlow Error WP

/-!
# Contract 3, Pattern-B copy-loop specs (intent i10823)

The three copy loops of the RS layer, specified over the EXTRACTED
`Result`-monadic loop functions (i10809/c3/HqcKem.lean, RS-rooted extraction
of RustCrypto/KEMs hqc-kem @ 9bcd024f0d18641e967ce1e05e86acad31b4ddaf) via
`loop.spec_decr_nat` (Pattern B of i10804/aeneas-src/documentation/
proof-strategies.md):

1. `reed_solomon_decode_wa_loop1` — the decode tail read-back
   `msg[i] = cdw[parity_len + i]`;
2. `reed_solomon_encode_wa_loop2` — the encode tail copy
   `cdw[n1-k+i] = msg[i]`;
3. `reed_solomon_decode_wa_loop0` — the decode xor loop
   `cdw[i] ^^^= truncate(error_values[i])`.

Each theorem is stated on the extracted loop function; the specifications
are on the immutable list model (`.val`), which is exactly the bridging
layer fact #10820 required between list-level math and the extracted loops.
-/

set_option maxHeartbeats 1000000
set_option linter.tacticCheckInstances true

-- Re-export the range specs (verified prefix of i10815/c3/ProbeLoops.lean).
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

/-! ## 1. The decode tail read-back loop -/

/-- The read-back loop: after `k` iterations starting at 0, `out` has its
    low `k` positions equal to `cdw[parity_len + j]`, length preserved. -/
theorem decode_readback_loop_spec
    (dfl : Std.U8) (cdw : Slice Std.U8) (msg : Slice Std.U8) (parity_len : Std.Usize) (k : Nat)
    (hklen : k ≤ msg.val.length)
    (hcdw : parity_len.val + k ≤ cdw.val.length)
    (iter : core.ops.range.Range Std.Usize)
    (hend : iter.«end».val = k) (hstart : iter.start.val = 0) :
    hqc_kem.reed_solomon_wa.reed_solomon_decode_wa_loop1 iter msg cdw parity_len
    ⦃ out => out.val.length = msg.val.length ∧
              ∀ j, j < k → out.val.getD j dfl = cdw.val.getD (parity_len.val + j) dfl ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (st : core.ops.range.Range Std.Usize × Slice Std.U8) => k - st.1.start.val)
    (inv := fun (st : core.ops.range.Range Std.Usize × Slice Std.U8) =>
      st.1.«end».val = k ∧ st.1.start.val ≤ k ∧
      st.2.val.length = msg.val.length ∧
      ∀ j, j < st.1.start.val → st.2.val.getD j dfl = cdw.val.getD (parity_len.val + j) dfl)
    (post := fun (m : Slice Std.U8) => m.val.length = msg.val.length ∧
      ∀ j, j < k → m.val.getD j dfl = cdw.val.getD (parity_len.val + j) dfl)
    (x := (iter, msg))
  · -- hBody
    intro st hinv
    obtain ⟨iter1, m1⟩ := st
    obtain ⟨hend1, hstart1, hlen1, hcopy1⟩ := hinv
    dsimp only at hend1 hstart1 hlen1 hcopy1
    simp only [hqc_kem.reed_solomon_wa.reed_solomon_decode_wa_loop1.body]
    by_cases hlt : iter1.start.val < iter1.«end».val
    · -- some case
      have hlt' : iter1.start.val < k := by omega
      have hmaxul : parity_len.val + iter1.start.val ≤ UScalar.max .Usize := by
        rw [UScalar.max_USize_eq]
        have h1 : cdw.val.length ≤ Usize.max := cdw.property
        omega
      have hcdwlen : parity_len.val + iter1.start.val < cdw.val.length := by omega
      apply spec_bind (range_next_usize iter1 hlt)
      intro x Hx
      obtain ⟨o, iter2⟩ := x
      obtain ⟨ho, hstart2, hend2⟩ := Hx
      cases o with
      | none => exact absurd ho (by simp)
      | some i =>
        have hii : i = iter1.start := Option.some.inj ho
        subst hii
        apply spec_bind (UScalar.add_spec hmaxul)
        intro i1 hadd
        have hlengcdw : cdw.length = cdw.val.length := rfl
        apply spec_bind (Slice.index_usize_spec cdw i1 (by rw [hlengcdw]; omega))
        intro i2 hidx
        have hmbound : iter1.start.val < m1.val.length := by omega
        apply spec_bind (Slice.update_spec m1 iter1.start i2 hmbound)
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
          | inl hje =>
            subst hje
            rw [list_getD_set_self hmbound]
            rw [← hadd]
            have hib : i1.val < cdw.val.length := by rw [hadd]; exact hcdwlen
            rw [List.getD_eq_getElem _ _ hib]
            exact hidx
          | inr hjl =>
            rw [list_getD_set_ne (by omega) (by omega)]
            exact hcopy1 j hjl
        · omega
    · -- none case: iterator exhausted
      apply spec_bind (range_next_usize_none iter1 (by omega))
      intro x Hx
      obtain ⟨o, iter2⟩ := x
      obtain ⟨ho, _⟩ := Hx
      cases o with
      | none =>
        apply (spec_ok (done m1)).2
        exact ⟨hlen1, fun j hj => hcopy1 j (by omega)⟩
      | some i => exact absurd ho (by simp)
  · -- hInv
    dsimp only
    exact ⟨hend, by omega, rfl, fun j hj => absurd hj (by omega)⟩

/-! ## 2. The encode tail-copy loop -/

/-- Pure-`lift` spec bridge for the u16->u8 cast term (fully typed: no
    universe metavariable left for `apply` to postpone as a stray goal). -/
private theorem lift_cast_u8_val (x : Std.U16) :
    lift (UScalar.cast .U8 x) ⦃ y => y = UScalar.cast .U8 x ⦄ := by
  simp only [lift, spec_ok]

/-- The encode tail-copy loop: after `k` iterations, `cdw[n1-k+j] = msg[j]`
    for all `j < k`, length preserved. -/
theorem encode_tailcopy_loop_spec
    (dfl : Std.U8) (msg : Slice Std.U8) (cdw : Slice Std.U8) (n1 k : Std.Usize)
    (hklen : k.val ≤ msg.val.length)
    (hkn1 : k.val ≤ n1.val) (hn1len : n1.val ≤ cdw.val.length)
    (iter : core.ops.range.Range Std.Usize)
    (hend : iter.«end».val = k.val) (hstart : iter.start.val = 0) :
    hqc_kem.reed_solomon_wa.reed_solomon_encode_wa_loop2 iter cdw msg n1 k
    ⦃ out => out.val.length = cdw.val.length ∧
      (∀ j, j < k.val → out.val.getD (n1.val - k.val + j) dfl = msg.val.getD j dfl) ∧
      (∀ q, (q < n1.val - k.val ∨ n1.val ≤ q) → q < cdw.val.length →
        out.val.getD q dfl = cdw.val.getD q dfl) ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (st : core.ops.range.Range Std.Usize × Slice Std.U8) => k.val - st.1.start.val)
    (inv := fun (st : core.ops.range.Range Std.Usize × Slice Std.U8) =>
      st.1.«end».val = k.val ∧ st.1.start.val ≤ k.val ∧
      st.2.val.length = cdw.val.length ∧
      (∀ j, j < st.1.start.val → st.2.val.getD (n1.val - k.val + j) dfl = msg.val.getD j dfl) ∧
      (∀ q, (q < n1.val - k.val ∨ n1.val ≤ q) → q < cdw.val.length →
        st.2.val.getD q dfl = cdw.val.getD q dfl))
    (post := fun (m : Slice Std.U8) => m.val.length = cdw.val.length ∧
      (∀ j, j < k.val → m.val.getD (n1.val - k.val + j) dfl = msg.val.getD j dfl) ∧
      (∀ q, (q < n1.val - k.val ∨ n1.val ≤ q) → q < cdw.val.length →
        m.val.getD q dfl = cdw.val.getD q dfl))
    (x := (iter, cdw))
  · -- hBody
    intro st hinv
    obtain ⟨iter1, m1⟩ := st
    obtain ⟨hend1, hstart1, hlen1, hcopy1, hunch1⟩ := hinv
    dsimp only at hend1 hstart1 hlen1 hcopy1 hunch1
    simp only [hqc_kem.reed_solomon_wa.reed_solomon_encode_wa_loop2.body]
    by_cases hlt : iter1.start.val < iter1.«end».val
    · -- some case
      have hlt' : iter1.start.val < k.val := by omega
      have hmsgb : iter1.start.val < msg.val.length := by omega
      apply spec_bind (range_next_usize iter1 hlt)
      intro x Hx
      obtain ⟨o, iter2⟩ := x
      obtain ⟨ho, hstart2, hend2⟩ := Hx
      cases o with
      | none => exact absurd ho (by simp)
      | some i =>
        have hii : i = iter1.start := Option.some.inj ho
        subst hii
        apply spec_bind (Slice.index_usize_spec msg iter1.start hmsgb)
        intro i1 hidx1
        apply spec_bind (UScalar.sub_spec hkn1)
        intro i2 hsub
        obtain ⟨hsubv, _⟩ := hsub
        have hmax : i2.val + iter1.start.val ≤ UScalar.max .Usize := by
          rw [UScalar.max_USize_eq]
          have h1 : cdw.val.length ≤ Usize.max := cdw.property
          omega
        apply spec_bind (UScalar.add_spec hmax)
        intro i3 hadd2
        have hlenm1 : m1.val.length = cdw.val.length := hlen1
        have hcdwb : i3.val < m1.val.length := by omega
        apply spec_bind (Slice.update_spec m1 i3 i1 hcdwb)
        intro s hupd
        simp only [spec_ok]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [hend2, hend1]
        · omega
        · rw [hupd, Slice.set_val_eq, List.length_set]
          exact hlen1
        · intro j hj
          rw [hupd, Slice.set_val_eq]
          have hcs : j = iter1.start.val ∨ j < iter1.start.val := by omega
          cases hcs with
          | inl hje =>
            subst hje
            rw [show n1.val - k.val + iter1.start.val = i3.val from by omega]
            rw [list_getD_set_self hcdwb, hidx1]
            exact (List.getD_eq_getElem _ _ hmsgb).symm
          | inr hjl =>
            have hjb : n1.val - k.val + j < m1.val.length := by omega
            rw [list_getD_set_ne (by omega) hjb]
            exact hcopy1 j hjl
        · -- untouched positions: the write lands in [n1-k, n1), never here
          intro q hq hqlen
          rw [hupd, Slice.set_val_eq]
          have hqb : q < m1.val.length := by omega
          rw [list_getD_set_ne (by omega) hqb]
          exact hunch1 q hq hqlen
        · omega
    · -- none case: iterator exhausted
      apply spec_bind (range_next_usize_none iter1 (by omega))
      intro x Hx
      obtain ⟨o, iter2⟩ := x
      obtain ⟨ho, _⟩ := Hx
      cases o with
      | none =>
        apply (spec_ok (done m1)).2
        refine ⟨hlen1, fun j hj => hcopy1 j (by omega), ?_⟩
        intro q hq hqlen
        exact hunch1 q hq hqlen
      | some i => exact absurd ho (by simp)
  · -- hInv
    dsimp only
    refine ⟨hend, by omega, rfl, fun j hj => absurd hj (by omega), ?_⟩
    intro q _ _
    rfl

/-! ## 3. The decode xor loop -/

/-- The decode xor loop: after `n` iterations starting from 0,
    `out[j] = cdw[j] ^^^ cast(err[j])` for all `j < n`, length preserved.
    The invariant carries two parts: the written prefix (positions below the
    iterator index hold the xored value) and the untouched suffix (positions at
    or above the iterator index still hold the original codeword). -/
theorem decode_xor_loop_spec
    (dfl : Std.U8) (dfl16 : Std.U16) (cdw : Slice Std.U8)
    (error_values : Array Std.U16 90#usize) (n : Nat)
    (hncdw : n ≤ cdw.val.length)
    (hnerr : n ≤ error_values.val.length)
    (iter : core.ops.range.Range Std.Usize)
    (hend : iter.«end».val = n) (hstart : iter.start.val = 0) :
    hqc_kem.reed_solomon_wa.reed_solomon_decode_wa_loop0 iter cdw error_values
    ⦃ out => out.val.length = cdw.val.length ∧
      ∀ j, j < n → out.val.getD j dfl =
        (cdw.val.getD j dfl) ^^^ (UScalar.cast .U8 (error_values.val.getD j dfl16)) ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (st : core.ops.range.Range Std.Usize × Slice Std.U8) => n - st.1.start.val)
    (inv := fun (st : core.ops.range.Range Std.Usize × Slice Std.U8) =>
      st.1.«end».val = n ∧ st.1.start.val ≤ n ∧
      st.2.val.length = cdw.val.length ∧
      (∀ j, j < st.1.start.val → st.2.val.getD j dfl =
        (cdw.val.getD j dfl) ^^^ (UScalar.cast .U8 (error_values.val.getD j dfl16))) ∧
      (∀ j, st.1.start.val ≤ j → j < n → st.2.val.getD j dfl = cdw.val.getD j dfl))
    (post := fun (m : Slice Std.U8) => m.val.length = cdw.val.length ∧
      ∀ j, j < n → m.val.getD j dfl =
        (cdw.val.getD j dfl) ^^^ (UScalar.cast .U8 (error_values.val.getD j dfl16)))
    (x := (iter, cdw))
  · -- hBody
    intro st hinv
    obtain ⟨iter1, m1⟩ := st
    obtain ⟨hend1, hstart1, hlen1, hcopy1, hcopyb⟩ := hinv
    dsimp only at hend1 hstart1 hlen1 hcopy1 hcopyb
    simp only [hqc_kem.reed_solomon_wa.reed_solomon_decode_wa_loop0.body]
    by_cases hlt : iter1.start.val < iter1.«end».val
    · -- some case
      have hlt' : iter1.start.val < n := by omega
      have hcdwb : iter1.start.val < m1.val.length := by omega
      have herrb : iter1.start.val < error_values.val.length := by omega
      have hcdb : iter1.start.val < cdw.val.length := by omega
      apply spec_bind (range_next_usize iter1 hlt)
      intro x Hx
      obtain ⟨o, iter2⟩ := x
      obtain ⟨ho, hstart2, hend2⟩ := Hx
      cases o with
      | none => exact absurd ho (by simp)
      | some i =>
        have hii : i = iter1.start := Option.some.inj ho
        subst hii
        apply spec_bind (Array.index_usize_spec error_values iter1.start herrb)
        intro i1 hidxA
        apply spec_bind (lift_cast_u8_val i1)
        intro i2 hi2
        have hlengm1 : m1.length = m1.val.length := rfl
        apply spec_bind (Slice.index_usize_spec m1 iter1.start (by rw [hlengm1]; omega))
        intro i3 hidx3
        apply spec_bind (UScalar.xor_spec i3 i2)
        intro i4 hi4
        obtain ⟨_, hi4bv⟩ := hi4
        apply spec_bind (Slice.update_spec m1 iter1.start i4 hcdwb)
        intro s hupd
        simp only [spec_ok]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [hend2, hend1]
        · omega
        · rw [hupd, Slice.set_val_eq, List.length_set]
          exact hlen1
        · -- written prefix extended
          intro j hj
          rw [hupd, Slice.set_val_eq]
          have hcs : j = iter1.start.val ∨ j < iter1.start.val := by omega
          cases hcs with
          | inl hje =>
            subst hje
            rw [list_getD_set_self hcdwb]
            -- i4 = cdw[start] ^^^ cast(err[start])
            apply U8.bv_eq_imp_eq
            rw [hi4bv, hi2, hidxA, UScalar.bv_xor]
            congr 1
            · -- i3.bv = (cdw[start]).bv, via untouched-suffix on m1
              have hut := hcopyb iter1.start.val (Nat.le_refl _) hlt'
              rw [List.getD_eq_getElem _ _ hcdwb, List.getD_eq_getElem _ _ hcdb] at hut
              rw [hidx3, List.getD_eq_getElem _ _ hcdb]
              exact congrArg _ hut
            · -- the err-read agrees as getD
              rw [List.getD_eq_getElem _ _ herrb]
          | inr hjl =>
            have hjb : j < m1.val.length := by omega
            rw [list_getD_set_ne (by omega) hjb]
            exact hcopy1 j hjl
        · -- untouched suffix shrunk
          intro j hjle hjn
          rw [hupd, Slice.set_val_eq]
          have hjb : j < m1.val.length := by omega
          rw [list_getD_set_ne (by omega) hjb]
          exact hcopyb j (by omega) hjn
        · omega
    · -- none case: iterator exhausted
      apply spec_bind (range_next_usize_none iter1 (by omega))
      intro x Hx
      obtain ⟨o, iter2⟩ := x
      obtain ⟨ho, _⟩ := Hx
      cases o with
      | none =>
        apply (spec_ok (done m1)).2
        exact ⟨hlen1, fun j hj => hcopy1 j (by omega)⟩
      | some i => exact absurd ho (by simp)
  · -- hInv
    dsimp only
    refine ⟨hend, by omega, rfl, fun j hj => absurd hj (by omega), ?_⟩
    intro j hjle hjn
    rfl

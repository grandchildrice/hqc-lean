import EncodeBridge
import CopyLoops

open Aeneas Aeneas.Std Result ControlFlow Error WP

/-!
# Contract 3 final assembly (intent i10845, goal #10844)

Pure composition of the already-green zero-sorry pieces of Contract 3
(Lfsr.lean #10824, SynBridge.lean #10836, EncodeBridge.lean #10837/#10838,
CopyLoops.lean #10827/#10828, and — segment-wise — Contract3.lean #10811)
into the composed theorems of the assembly round:

  (c) the `getD_map_cast` bridge lemma (below);
  (b) `encode_wa_full_spec` — the extracted `reed_solomon_encode_wa`
      characterized by one single postcondition over the full codeword;
  (d) `extracted_encode_zero_syndromes` — the extracted encoder's output
      has all-vanishing computed syndromes (bridging to the list-level
      `lfsr_zero_syndrome` of Lfsr.lean);
  (e) `rs_roundtrip_128/192/256` — the Contract-3 closure theorem per
      parameter set: `reed_solomon_decode_wa` applied to the extracted
      `reed_solomon_encode_wa` output reads the message back, for every
      message, over the extracted definitions.

This file deliberately does NOT import Contract3.lean: the two files both
define a root-level `isOkEqU16` (Layer1.lean's and Contract3.lean's), so
their oleans cannot be co-imported. The handful of Contract3 definitions
needed here are restated under the `asm` namespace below; the zero-pipeline
closure facts of Contract3.lean (`zero_syn_pipeline_128/192/256`, fact
#10811) are re-derived here segment-wise with exact per-stage values.

Pipeline pins: Charon 0.1.313, Aeneas nightly-2026.11.07-c5eb4a2,
Lean 4.35.0; extraction source RustCrypto/KEMs hqc-kem
@9bcd024f0d18641e967ce1e05e86acad31b4ddaf (RS-rooted working copy),
C oracle gitlab.com/pqc-hqc/hqc @06567ccbad10580d78dd7863b15d23f41076d57f
(read-only). -/

/-! ## Copied Contract3 pieces (under `asm`, identical definitions) -/

namespace asm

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

end asm

/-! ## Item (c): the `getD_map_cast` bridge -/

/-- **Item (c) of the assembly list.** At every in-range position `j`, reading
the `u16`-cast of the byte at `j` directly equals reading position `j` of the
cast of the whole list, whatever the two defaults are (in range the defaults
are never taken). This is the bridge that turns the extracted codec's
`cast (msg.getD j dfl)` reads into `msgList.getD j` reads over
`msgList = msg.map cast`, the list the model `cwordOf` of Lfsr.lean consumes.
(The out-of-range case never arises in the composition: every read below is
at a position below the message length.) -/
theorem getD_map_cast (dflu8 : Std.U8) (dfl16 : Std.U16)
    (l : List Std.U8) (j : Nat) (hj : j < l.length) :
    (List.map (UScalar.cast .U16) l).getD j dfl16
      = UScalar.cast .U16 (l.getD j dflu8) := by
  have hlen : (List.map (UScalar.cast .U16) l).length = l.length :=
    List.length_map _
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_map _

/-- The same bridge stated as a function equality on the whole reversed
message stream: the `dmsg` view the extracted gate loop uses equals the
model's `fun t => msgList.getD (k-1-t) 0` view pointwise (hence everywhere,
every read position is either `k-1-t ≤ k-1 < length` or the truncation `0`,
both in range). -/
theorem dmsg_eq_model (dfl : Std.U8) (msg : Slice Std.U8) (k : Nat)
    (hk1 : 1 ≤ k) (hlen : k ≤ msg.val.length) :
    dmsg dfl msg k
      = fun t => (List.map (UScalar.cast .U16) msg.val).getD (k - 1 - t) 0#u16 := by
  funext t
  unfold dmsg
  have hpos : k - 1 - t < msg.val.length := by omega
  rw [getD_map_cast dfl 0#u16 msg.val (k - 1 - t) hpos]

/-- List equality from length plus pointwise `getD` agreement (used to turn
the per-position syndrome facts into `s1.val = replicate 58 0`). -/
theorem list_eq_of_getD {α : Type _} (dfl : α) : ∀ (l1 l2 : List α),
    l1.length = l2.length →
    (∀ q, q < l1.length → l1.getD q dfl = l2.getD q dfl) → l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 hlen _
    cases l2 with
    | nil => rfl
    | cons y ys => simp at hlen
  | cons x xs ih =>
    intro l2 hlen hget
    cases l2 with
    | nil => simp at hlen
    | cons y ys =>
      have hxy : x = y := by
        have h0 := hget 0 (by simp)
        simpa using h0
      subst hxy
      have hlen' : xs.length = ys.length := by
        simp only [List.length_cons] at hlen
        exact Nat.succ.inj hlen
      have hget' : ∀ q, q < xs.length → xs.getD q dfl = ys.getD q dfl := by
        intro q hq
        exact hget (q+1) (by simp only [List.length_cons]; omega)
      exact congrArg (fun t => x :: t) (ih ys hlen' hget')

/-! ## Item (b): `encode_wa_full_spec` — the extracted encoder, one postcondition -/

/-- **Item (b) of the assembly list.** Sequential composition of the three
green Pattern-B loop specs — E0 (`encode_zero_loop_spec`), the LFSR gate loop
(`encode_gate_loop_spec`, fact #10838) and the tail copy
(`encode_tailcopy_loop_spec`, the *untouched-positions-extended* version of
item (a)) — into a single postcondition on the whole extracted
`reed_solomon_encode_wa`: the output's first `n1` positions are the LFSR
register part (`lfsrRun` = the register part of the model `cwordOf`) followed
by the systematic message copy, and the length is preserved. This is the
extracted-codeword characterization every downstream step consumes. -/
theorem encode_wa_full_spec (dfl : Std.U8) (cdw msg rs_poly : Slice Std.U8)
    (n1 k : Std.Usize) (m : Nat)
    (hk1 : 1 ≤ k.val) (hm : 0 < m) (hm90 : m ≤ 90)
    (hcdw : n1.val ≤ cdw.val.length) (hmsg : k.val ≤ msg.val.length)
    (hpoly : m ≤ rs_poly.val.length) (hkn1 : k.val ≤ n1.val)
    (hmk : m = n1.val - k.val) :
    hqc_kem.reed_solomon_wa.reed_solomon_encode_wa cdw msg n1 k rs_poly
    ⦃ out => out.val.length = cdw.val.length ∧
      (∀ j, j < m → regF dfl out j =
        lfsrRun (gpoly dfl rs_poly) (dmsg dfl msg k.val) m k.val 0 (fun _ => 0#u16) j) ∧
      (∀ j, m ≤ j → j < n1.val → regF dfl out j =
        UScalar.cast .U16 (msg.val.getD (j - m) dfl)) ⦄ := by
  have hmn1 : m ≤ n1.val := by omega
  simp only [hqc_kem.reed_solomon_wa.reed_solomon_encode_wa]
  apply spec_bind
    (encode_zero_loop_spec dfl cdw n1.val hcdw
      { start := 0#usize, «end» := n1 } (by rfl) u0val)
  intro cdw1 hE0
  obtain ⟨hlen1, hzero1⟩ := hE0
  apply spec_bind
    (encode_gate_loop_spec dfl cdw1 msg rs_poly n1 k m hk1 hm hm90
      (by omega) hmsg hpoly hmk (fun j hj => hzero1 j (by omega))
      { start := 0#usize, «end» := k } (by rfl) u0val)
  intro cdw2 hGate
  obtain ⟨hlen2, hreg2⟩ := hGate
  refine spec_mono (encode_tailcopy_loop_spec dfl msg cdw2 n1 k hmsg hkn1 (by omega)
      { start := 0#usize, «end» := k } (by rfl) u0val) ?_
  intro out hTC
  obtain ⟨hlen3, hwritten3, hunch3⟩ := hTC
  refine ⟨hlen3.trans (hlen2.trans hlen1), ?_, ?_⟩
  · -- register part: untouched by the tail copy, value from the gate loop
    intro j hj
    have h1 : out.val.getD j dfl = cdw2.val.getD j dfl :=
      hunch3 j (Or.inl (by omega)) (by omega)
    calc regF dfl out j = UScalar.cast .U16 (out.val.getD j dfl) := rfl
      _ = UScalar.cast .U16 (cdw2.val.getD j dfl) := by rw [h1]
      _ = regF dfl cdw2 j := rfl
      _ = lfsrRun (gpoly dfl rs_poly) (dmsg dfl msg k.val) m k.val 0 (fun _ => 0#u16) j :=
          hreg2 j hj
  · -- message part: the positions the tail copy wrote
    intro j hjm hjn
    have hjm' : j - m < k.val := by omega
    have hjm'' : n1.val - k.val + (j - m) = j := by omega
    have hout : out.val.getD j dfl = msg.val.getD (j - m) dfl := by
      have hw := hwritten3 (j - m) hjm'
      rw [hjm''] at hw
      exact hw
    show UScalar.cast .U16 (out.val.getD j dfl) =
      UScalar.cast .U16 (msg.val.getD (j - m) dfl)
    rw [hout]

/-! ## Item (d): `extracted_encode_zero_syndromes` -/

/-- **Item (d) of the assembly list.** The conditional extracted-level
zero-syndrome theorem: under the root condition on the generator table,
applying the extracted `compute_syndromes_wa` to the output of the extracted
`reed_solomon_encode_wa` yields all-zero syndromes at every syndrome
position `q < 2δ`, for every message (full generality over messages, no
enumeration — the message domain is bridged to the list-level
`lfsr_zero_syndrome` of Lfsr.lean, fact #10824). Closure chain per the
report: compute_syndromes_wa_spec (#10836) → normalize `n1 = m+k` →
position-wise `xsum_congr` split (register part via item (b)'s gate equality +
`dmsg_eq_model`, message part via the tail copy + item (c)'s
`getD_map_cast`) → `lfsr_zero_syndrome` (#10824). -/
theorem extracted_encode_zero_syndromes
    (dfl : Std.U8) (dfl16 : Std.U16)
    (cdw msg rs_poly : Slice Std.U8) (syn : Slice Std.U16)
    (n1 k delta : Std.Usize) (m : Nat)
    (hk1 : 1 ≤ k.val) (hm : 0 < m) (hm90 : m ≤ 90)
    (hcdw : n1.val ≤ cdw.val.length)
    (hmsgk : k.val ≤ msg.val.length)
    (hlen : msg.val.length = k.val)
    (hcanmsg : ∀ x ∈ msg.val, x.val < 256)
    (hpoly : m ≤ rs_poly.val.length) (hkn1 : k.val ≤ n1.val)
    (hmk : m = n1.val - k.val)
    (hn1 : m + k.val = n1.val)
    (h2d : 2 * delta.val = m)
    (hroot : ∀ i, i < m → rootCond (gpoly dfl rs_poly) m i)
    (hsynlen : 2 * delta.val ≤ syn.val.length)
    (hsynmax : syn.val.length ≤ UScalar.max .Usize)
    (hpml : (2 * delta.val) * n1.val ≤ UScalar.max .Usize)
    (h1n : 1 ≤ n1.val) :
    Std.bind (hqc_kem.reed_solomon_wa.reed_solomon_encode_wa cdw msg n1 k rs_poly)
      (fun e => hqc_kem.reed_solomon_wa.compute_syndromes_wa syn e n1 delta)
    ⦃ out => out.val.length = syn.val.length ∧
      (∀ q, q < 2 * delta.val → out.val.getD q dfl16 = 0#u16) ⦄ := by
  apply spec_bind
    (encode_wa_full_spec dfl cdw msg rs_poly n1 k m hk1 hm hm90 hcdw hmsgk hpoly
      hkn1 hmk)
  intro e hEnc
  obtain ⟨helen, hreg, hmsgp⟩ := hEnc
  apply spec_mono
    (compute_syndromes_wa_spec dfl dfl16 e syn n1 delta h1n hsynlen
      (by rw [helen]; exact hcdw) hpml)
  intro s hSyn
  obtain ⟨hslen, hsynev, hsunch⟩ := hSyn
  refine ⟨hslen, ?_⟩
  intro q hq
  rw [hsynev q hq, ← hn1]
  -- the model list and generator view
  set msgList := List.map (UScalar.cast .U16) msg.val with hmsgList
  have hmlen : msgList.length = k.val := by
    rw [hmsgList, List.length_map, hlen]
  have hmlencan : ∀ x ∈ msgList, x.val < 256 := by
    intro x hx
    rw [hmsgList] at hx
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hx
    rw [← hxy]
    exact cast_u8_canonical y
  have hgcan : ∀ q, q < m → ((gpoly dfl rs_poly) q).val < 256 := by
    intro q _
    exact cast_u8_canonical _
  -- the dmsg/gate view equals the model d view
  have hdmod : dmsg dfl msg k.val
      = fun t => msgList.getD (k.val - 1 - t) 0#u16 :=
    dmsg_eq_model dfl msg k.val hk1 (by omega)
  have hregmod : ∀ j, j < m → regF dfl e j
      = lfsrRun (gpoly dfl rs_poly) (fun t => msgList.getD (k.val - 1 - t) 0#u16)
          m k.val 0 (fun _ => 0#u16) j := by
    intro j hj
    rw [hreg j hj, hdmod]
  -- pointwise bridge: extracted read = model codeword value
  have hbr : xsum (fun t => tMul (UScalar.cast .U16 (e.val.getD t dfl)) (betaE q t)) (m + k.val)
      = xsum (fun j => tMul (cwordOf (gpoly dfl rs_poly) msgList m k j) (betaE q j))
          (m + k.val) := by
    apply xsum_congr (m + k.val)
    intro j hj
    unfold cwordOf
    by_cases hjm : j < m
    · rw [if_pos hjm, ← hregmod j hjm]
      rfl
    · rw [if_neg hjm]
      have hjmk : j - m < k.val := by omega
      show tMul (regF dfl e j) (betaE q j)
        = tMul (msgList.getD (j - m) 0#u16) (betaE q j)
      rw [hmsgp j (by omega) (by omega),
          ← getD_map_cast dfl 0#u16 msg.val (j - m) (by rw [hlen]; omega)]
  rw [hbr]
  exact lfsr_zero_syndrome (msg := msgList) (m := m) (k := k.val) (i := q)
    (by omega) hmlen hmlencan hgcan (hroot q (by omega))

/-! ## Item (e): the Contract-3 closure theorem, per parameter set -/

namespace asm

/-- Extract a value and its postcondition from any `spec`: a `spec m p`
    which holds forces `m` to be a successful `ok` (div/fail/vis all make
    the spec false), and hands over the value satisfying `p`. -/
theorem spec_det {α : Type _} {m : Result α} {p : Post α} (h : spec m p) :
    ∃ x, m = ok x ∧ p x := by
  cases m with
  | ret x => exact ⟨x, rfl, (spec_ok x).mp h⟩
  | div => exact (spec_div.mp h).elim
  | vis e k => exact (spec_vis e k).mp h |>.elim

/-- Pure-lift pair collapse: binding a `lift`-ed pure pair with an
    uncurried continuation is just the continuation applied. -/
theorem bind_lift_uncurry {α β γ : Type _} (X : α × β)
    (k : α → β → Result γ) :
    Std.bind (lift X) (uncurry k) = k X.1 X.2 := by
  simp only [lift, bind_ok, uncurry]

/-- Pure-lift collapse (single binder). -/
theorem bind_lift {α β : Type _} (X : α) (k : α → Result β) :
    Std.bind (lift X) k = k X := by
  simp only [lift, bind_ok]

/-- Three-binds-to-composed: lets a chain `add >> fft >> retrieve >> rest`
    be regrouped as `(add >> fft >> retrieve) >> rest`. -/
theorem bind3_assoc {α β γ δ : Type _} (M : Result α) (f : α → Result β)
    (g : β → Result γ) (h : γ → Result δ) :
    Std.bind M (fun x => Std.bind (f x) (fun y => Std.bind (g y) h))
      = Std.bind (Std.bind M (fun x => Std.bind (f x) (fun y => g y))) h := by
  simp only [Std.bind_assoc, bind_pure]

/-- Array re-slicing roundtrip: `to_slice (from_slice a s) = s` when the
    length matches (used at every `to_slice_mut` write-back site). -/
theorem to_slice_from_slice {α : Type _} {n : Std.Usize} (a : Array α n)
    (s : Slice α) (h : s.val.length = n.val) :
    Array.to_slice (Array.from_slice a s) = s := by
  apply Slice.ext
  rw [Array.val_to_slice]
  exact Array.from_slice_val a s h

/-- `from_slice` writes back the slice's value when lengths match. -/
theorem from_slice_val {α : Type _} {n : Std.Usize} (a : Array α n)
    (s : Slice α) (h : s.val.length = n.val) :
    (Array.from_slice a s).val = s.val :=
  Array.from_slice_val a s h

end asm

namespace asm

open Aeneas Aeneas.Std Result ControlFlow Error

/-- The exact sigma' the ELP step computes on zero syndromes: [1,0,...,0] (32). -/
def sigZ : Slice Std.U16 := Slice.from (1#u16 :: List.replicate 31 0#u16) (by native_decide)

theorem sigZ_val : sigZ.val = 1#u16 :: List.replicate 31 0#u16 := Slice.from_val _ _

/-- The exact z polynomial computed on zero syndromes: [1,0,...,0] (90). -/
def zZ : Slice Std.U16 := Slice.from (1#u16 :: List.replicate 89 0#u16) (by native_decide)

theorem zZ_val : zZ.val = 1#u16 :: List.replicate 89 0#u16 := Slice.from_val _ _

/-- The exact error_values computed on zero syndromes: all zero (90). -/
def evZ : Slice Std.U16 := Slice.from (List.replicate 90 0#u16) (by native_decide)

theorem evZ_val : evZ.val = List.replicate 90 0#u16 := Slice.from_val _ _

/-- The exact FFT-retrieved error polynomial on zero syndromes: all zero
    (256, u8). -/
def errZ : Array Std.U8 256#usize := Array.from (List.replicate 256 0#u8) (by native_decide)

theorem errZ_val : errZ.val = List.replicate 256 0#u8 := by
  unfold errZ
  exact Array.from_val _ (by native_decide)

/-! ### Granular closed-term checks (native_decide), one per stage -/

/-! ### Granular closed-term checks (native_decide), one per stage -/

/-- The zero-syndrome sigma input slices, in the exact syntactic form the
    unfolded `reed_solomon_decode_wa` chain uses them. -/
abbrev synIn : Slice Std.U16 := Array.to_slice (Array.repeat 58#usize 0#u16)
abbrev sigmaIn : Slice Std.U16 := (Array.to_slice_mut (Array.repeat 32#usize 0#u16)).1
abbrev zIndex : Slice Std.U16 := (Array.to_slice_mut (Array.repeat 90#usize 0#u16)).1

/-- Bool projection: the ELP step on the zero-syndrome inputs computes
    deg = 0 and leaves sigma = [1, 0, ..., 0]. -/
def elpOk (delta : Std.Usize) : Bool :=
  match Result.match (hqc_kem.reed_solomon_wa.compute_elp_wa sigmaIn synIn delta) with
  | MatchResult.ok (d, s) => (d == 0#u16) && decide (s.val = 1#u16 :: List.replicate 31 0#u16)
  | MatchResult.div => false
  | MatchResult.vis _ _ => false

theorem elp_eq (delta : Std.Usize) (h : elpOk delta = true) :
    hqc_kem.reed_solomon_wa.compute_elp_wa sigmaIn synIn delta
      = ok (0#u16, sigZ) := by
  unfold elpOk at h
  cases hm : Result.match (hqc_kem.reed_solomon_wa.compute_elp_wa sigmaIn synIn delta) with
  | ok p =>
    obtain ⟨d, s⟩ := p
    rw [hm] at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨hd, hs⟩ := h
    have hsZ : s = sigZ := (Slice.eq_iff s sigZ).mpr (by rw [sigZ_val]; exact hs)
    subst hd
    rw [hsZ] at hm
    exact match_ok_cases hm
  | div => rw [hm] at h; simp at h
  | vis e k => rw [hm] at h; simp at h

/-- Bool projection: `delta+1 >> fft >> retrieve_error_poly` on the
    zero-syndrome inputs computes the all-zero error polynomial. -/
def retOk (delta fftParam : Std.Usize) : Bool :=
  match Result.match (Std.bind (delta + 1#usize) fun i =>
      Std.bind (hqc_kem.fft.fft w0 sigZ i fftParam) fun w1 =>
      hqc_kem.fft.fft_retrieve_error_poly error0 w1) with
  | MatchResult.ok a => decide (a = errZ)
  | MatchResult.div => false
  | MatchResult.vis _ _ => false

theorem ret_eq (delta fftParam : Std.Usize) (h : retOk delta fftParam = true) :
    (Std.bind ((delta : Std.Usize) + 1#usize) fun i =>
      Std.bind (hqc_kem.fft.fft w0 sigZ i fftParam) fun w1 =>
      hqc_kem.fft.fft_retrieve_error_poly error0 w1) = ok errZ := by
  unfold retOk at h
  cases hm : Result.match (Std.bind ((delta : Std.Usize) + 1#usize) fun i =>
      Std.bind (hqc_kem.fft.fft w0 sigZ i fftParam) fun w1 =>
      hqc_kem.fft.fft_retrieve_error_poly error0 w1) with
  | ok a =>
    rw [hm] at h
    have ha : a = errZ := of_decide_eq_true h
    subst ha
    exact match_ok_cases hm
  | div => rw [hm] at h; simp at h
  | vis e k => rw [hm] at h; simp at h

/-- **Factored (d)-core**: given the single-postcondition characterization
    of an extracted encoder output (item (b)'s postconditions as
    hypotheses), every model syndrome of that codeword vanishes. Used by
    both item (d) and item (e). -/
theorem syndrome_zero_from_spec (dfl : Std.U8)
    (msg rs_poly : Slice Std.U8) (e : Slice Std.U8)
    (n1 k delta : Std.Usize) (m : Nat)
    (hk1 : 1 ≤ k.val) (hm : 0 < m)
    (hmsgk : k.val ≤ msg.val.length) (hlen : msg.val.length = k.val)
    (hcanmsg : ∀ x ∈ msg.val, x.val < 256)
    (hpoly : m ≤ rs_poly.val.length) (hkn1 : k.val ≤ n1.val)
    (hmk : m = n1.val - k.val) (hn1 : m + k.val = n1.val)
    (h2d : 2 * delta.val = m)
    (hroot : ∀ i, i < m → rootCond (gpoly dfl rs_poly) m i)
    (hreg : ∀ j, j < m → regF dfl e j =
      lfsrRun (gpoly dfl rs_poly) (dmsg dfl msg k.val) m k.val 0 (fun _ => 0#u16) j)
    (hmsgp : ∀ j, m ≤ j → j < n1.val → regF dfl e j =
      UScalar.cast .U16 (msg.val.getD (j - m) dfl)) :
    ∀ q, q < 2 * delta.val →
      xsum (fun t => tMul (UScalar.cast .U16 (e.val.getD t dfl)) (betaE q t)) n1.val
        = 0#u16 := by
  intro q hq
  rw [← hn1]
  set msgList := List.map (UScalar.cast .U16) msg.val with hmsgList
  have hmlen : msgList.length = k.val := by
    rw [hmsgList, List.length_map, hlen]
  have hmlencan : ∀ x ∈ msgList, x.val < 256 := by
    intro x hx
    rw [hmsgList] at hx
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hx
    rw [← hxy]
    exact cast_u8_canonical y
  have hgcan : ∀ q, q < m → ((gpoly dfl rs_poly) q).val < 256 := by
    intro q _
    exact cast_u8_canonical _
  have hdmod : dmsg dfl msg k.val
      = fun t => msgList.getD (k.val - 1 - t) 0#u16 :=
    dmsg_eq_model dfl msg k.val hk1 (by omega)
  have hregmod : ∀ j, j < m → regF dfl e j
      = lfsrRun (gpoly dfl rs_poly) (fun t => msgList.getD (k.val - 1 - t) 0#u16)
          m k.val 0 (fun _ => 0#u16) j := by
    intro j hj
    rw [hreg j hj, hdmod]
  have hbr : xsum (fun t => tMul (UScalar.cast .U16 (e.val.getD t dfl)) (betaE q t)) (m + k.val)
      = xsum (fun j => tMul (cwordOf (gpoly dfl rs_poly) msgList m k j) (betaE q j))
          (m + k.val) := by
    apply xsum_congr (m + k.val)
    intro j hj
    unfold cwordOf
    by_cases hjm : j < m
    · rw [if_pos hjm, ← hregmod j hjm]
      rfl
    · rw [if_neg hjm]
      have hjmk : j - m < k.val := by omega
      show tMul (regF dfl e j) (betaE q j)
        = tMul (msgList.getD (j - m) 0#u16) (betaE q j)
      rw [hmsgp j (by omega) (by omega),
          ← getD_map_cast dfl 0#u16 msg.val (j - m) (by rw [hlen]; omega)]
  rw [hbr]
  exact lfsr_zero_syndrome (msg := msgList) (m := m) (k := k.val) (i := q)
    (by omega) hmlen hmlencan hgcan (hroot q (by omega))

/-- Bool projection: the z-poly step on the zero-syndrome pipeline computes
    z = [1, 0, ..., 0] (length 90). -/
def zOk (delta : Std.Usize) : Bool :=
  match Result.match (hqc_kem.reed_solomon.compute_z_poly zIndex sigZ 0#u16 synIn delta) with
  | MatchResult.ok s => decide (s.val = 1#u16 :: List.replicate 89 0#u16)
  | MatchResult.div => false
  | MatchResult.vis _ _ => false

theorem z_eq (delta : Std.Usize) (h : zOk delta = true) :
    hqc_kem.reed_solomon.compute_z_poly zIndex sigZ 0#u16 synIn delta
      = ok zZ := by
  unfold zOk at h
  cases hm : Result.match (hqc_kem.reed_solomon.compute_z_poly zIndex sigZ 0#u16 synIn delta) with
  | ok s =>
    rw [hm] at h
    have hs : s = zZ := (Slice.eq_iff s zZ).mpr (by rw [zZ_val]; exact of_decide_eq_true h)
    subst hs
    exact match_ok_cases hm
  | div => rw [hm] at h; simp at h
  | vis e k => rw [hm] at h; simp at h

/-- Bool projection: the error-values step on the zero-syndrome pipeline
    computes all-zero error values (length 90). -/
def evOk (n1 delta : Std.Usize) : Bool :=
  match Result.match
      (hqc_kem.reed_solomon_wa.compute_error_values_wa zIndex zZ errZ n1 delta) with
  | MatchResult.ok s => decide (s.val = List.replicate 90 0#u16)
  | MatchResult.div => false
  | MatchResult.vis _ _ => false

theorem ev_eq (n1 delta : Std.Usize) (h : evOk n1 delta = true) :
    hqc_kem.reed_solomon_wa.compute_error_values_wa zIndex zZ errZ n1 delta
      = ok evZ := by
  unfold evOk at h
  cases hm : Result.match
      (hqc_kem.reed_solomon_wa.compute_error_values_wa zIndex zZ errZ n1 delta) with
  | ok s =>
    rw [hm] at h
    have hs : s = evZ := (Slice.eq_iff s evZ).mpr (by rw [evZ_val]; exact of_decide_eq_true h)
    subst hs
    exact match_ok_cases hm
  | div => rw [hm] at h; simp at h
  | vis e k => rw [hm] at h; simp at h

/-! ### The root condition over the crate's own generator tables -/

/-- Bool projection: the root condition over the crate's own RS_POLY_128
    table, viewed through `gpoly` (u16-cast of each byte), at every
    register index. The byte default is fixed to `0#u8` here; it only
    affects out-of-range reads, which never occur inside the 30-quarter. -/
def rootOk128 : Bool :=
  natAll 30 (fun i => decide (
      (xsum (fun q => tMul (gpoly 0#u8 (Array.to_slice hqc_kem.params.RS_POLY_128) q)
          (betaE i q)) 30).val = (betaE i 30).val))

theorem rootCond_crate_128 (h : rootOk128 = true) :
    ∀ i, i < 30 → rootCond (gpoly 0#u8 (Array.to_slice hqc_kem.params.RS_POLY_128)) 30 i := by
  intro i hi
  have hv := of_decide_eq_true (natAll_forall h i hi)
  exact UScalar.val_eq_imp _ _ hv

/-! ### usize literal value facts for the 128 parameter set -/

theorem u46val : (46#usize : Std.Usize).val = 46 := by native_decide
theorem u16val : (16#usize : Std.Usize).val = 16 := by native_decide
theorem u15val : (15#usize : Std.Usize).val = 15 := by native_decide
theorem u30val : (30#usize : Std.Usize).val = 30 := by native_decide
theorem u4val : (4#usize : Std.Usize).val = 4 := by native_decide

theorem u58val : (58#usize : Std.Usize).val = 58 := by native_decide
theorem arr58len : (Array.repeat 58#usize (0#u16 : Std.U16)).val.length = 58 := by
  rw [Array.repeat_val, List.length_replicate, u58val]

/-- Collapse lemma: the decode-side `2#usize * delta` computes `ok 30#usize`
    for the 128 parameter set. -/
def mulOk128 : Bool :=
  match Result.match ((2#usize : Std.Usize) * 15#usize) with
  | MatchResult.ok z => (z == 30#usize)
  | MatchResult.div => false
  | MatchResult.vis _ _ => false

theorem mulEq128 (h : mulOk128 = true) :
    (2#usize : Std.Usize) * 15#usize = ok 30#usize := by
  unfold mulOk128 at h
  cases hm : Result.match ((2#usize : Std.Usize) * 15#usize) with
  | ok z =>
    rw [hm] at h
    have hz : z = 30#usize := eq_of_beq h
    subst hz
    exact match_ok_cases hm
  | div => rw [hm] at h; simp at h
  | vis e k => rw [hm] at h; simp at h


/-! ### Dev stubs for the compile-confirmed Bool-checks (fact #10851) -/

/-- The HQC-128 ELP check, compile-confirmed by `native_decide` (also
    independently re-confirmed in BoolChecks.lean, fact #10851). -/
theorem elpOk128 : elpOk (15#usize : Std.Usize) = true := by native_decide
/-- The HQC-128 z-poly check, compile-confirmed by `native_decide`. -/
theorem zOk128 : zOk (15#usize : Std.Usize) = true := by native_decide
/-- The HQC-128 error-values check, compile-confirmed by `native_decide`. -/
theorem evOk128 : evOk (46#usize : Std.Usize) (15#usize : Std.Usize) = true := by
  native_decide
/-- The HQC-128 fft-retrieve check, compile-confirmed by `native_decide`. -/
theorem retOk128 : retOk (15#usize : Std.Usize) (4#usize : Std.Usize) = true := by
  native_decide
/-- The HQC-128 mul-collapse check, compile-confirmed by `native_decide`. -/
theorem mulOk128_true : mulOk128 = true := by native_decide
/-- The HQC-128 root-condition check over the crate's own RS_POLY_128 table,
    compile-confirmed by `native_decide`. -/
theorem rootOk128_true : rootOk128 = true := by native_decide

/-! ### Monadic plumbing helpers for the decode_wa ladder -/

theorem to_slice_mut_fst {α : Type _} {n : Std.Usize} (a : Array α n) :
    (Array.to_slice_mut a).1 = Array.to_slice a := rfl

theorem to_slice_mut_snd {α : Type _} {n : Std.Usize} (a : Array α n) :
    (Array.to_slice_mut a).2 = Array.from_slice a := rfl

/-- The write-back-then-re-slice composite: binding `lift (to_slice
    (from_slice a s))` with k is just `k s` when the length matches. Used at
    every `to_slice_mut` write-back site of the decode chain. -/
theorem bind_slice_back {α β : Type _} {n : Std.Usize} (a : Array α n) (s : Slice α)
    (h : s.val.length = n.val) (k : Slice α → Result β) :
    Std.bind (lift (Array.to_slice (Array.from_slice a s))) k = k s := by
  rw [to_slice_from_slice a s h]
  exact bind_lift s k

/-- Distinct bytes stay distinct after the U8→U16 widening cast. -/
theorem cast_u16_inj (x y : Std.U8) (h : UScalar.cast .U16 x = UScalar.cast .U16 y) :
    x = y := by
  apply UScalar.val_eq_imp
  have hx : (UScalar.cast .U16 x).val = x.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq .U16 x (by simp)
  have hy : (UScalar.cast .U16 y).val = y.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq .U16 y (by simp)
  rw [← hx, ← hy]
  exact congrArg UScalar.val h

/-! ### usize literal value facts and cast helpers of the tail -/

theorem u32val : (32#usize : Std.Usize).val = 32 := by native_decide
theorem u90val : (90#usize : Std.Usize).val = 90 := by native_decide

theorem castU8_zero : UScalar.cast .U8 (0#u16 : Std.U16) = 0#u8 := by
  apply UScalar.val_eq_imp
  show (UScalar.cast .U8 (0#u16 : Std.U16)).val = (0#u8 : Std.U8).val
  rw [UScalar.cast_val_eq]
  native_decide

theorem u8_xor_zero (x : Std.U8) : x ^^^ (0#u8 : Std.U8) = x := by
  apply UScalar.val_eq_imp
  simp only [UScalar.val, UScalar.bv_xor, BitVec.toNat_xor]
  have h0 : (0#u8 : Std.U8).bv.toNat = 0 := by native_decide
  rw [h0, Nat.xor_zero]

theorem getD_replicate_zero (n q : Nat) (hq : q < n) :
    (List.replicate n (0#u16 : Std.U16)).getD q (dfl : Std.U16) = 0#u16 := by
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_replicate]; omega)]
  exact List.getElem_replicate (by simp only [List.length_replicate]; omega)

/-! ### THE CONTRACT-3 CLOSURE THEOREM, HQC-128 parameter set -/

/-- **THE CONTRACT-3 CLOSURE THEOREM, HQC-128 parameter set** (n1=46,
    k=16, delta=15, fft_param=4, m=2δ=30) — the round-trip property of
    Contract 3 over the EXTRACTED definitions, for EVERY 16-byte message:
    the extracted `reed_solomon_encode_wa` over the crate's own RS_POLY_128
    generator table succeeds with some codeword `e`, and the extracted
    `reed_solomon_decode_wa` applied to that `e` succeeds and reads the
    original message back — `m1` equals `msg` position-wise on all 16
    message bytes, and the xor stage left the codeword unchanged. Full
    generality over messages: no enumeration, the message domain is
    covered by the list-level zero-syndrome theorem (#10824) carried
    through the extraction bridges. -/
theorem rs_roundtrip_128 (msg cdw0 buf : Slice Std.U8)
    (hlen : msg.val.length = 16)
    (hcan : ∀ x ∈ msg.val, x.val < 256)
    (hcdw0 : 46 ≤ cdw0.val.length)
    (hbuf : 16 ≤ buf.val.length) :
    ∃ e m1 c1,
      hqc_kem.reed_solomon_wa.reed_solomon_encode_wa cdw0 msg 46#usize 16#usize
        (Array.to_slice hqc_kem.params.RS_POLY_128) = ok e ∧
      hqc_kem.reed_solomon_wa.reed_solomon_decode_wa buf e 46#usize 16#usize 15#usize 4#usize
        = ok (m1, c1) ∧
      (∀ j, j < 16 → m1.val.getD j 0#u8 = msg.val.getD j 0#u8) ∧
      (∀ j, j < 46 → c1.val.getD j 0#u8 = e.val.getD j 0#u8) := by
  -- ============ encoder side: item (b) + (d) facts ============
  have hcdw0' : (46#usize : Std.Usize).val ≤ cdw0.val.length := by
    rw [u46val]; exact hcdw0
  have hmsgk : (16#usize : Std.Usize).val ≤ msg.val.length := by
    rw [u16val, hlen]
  have hpoly : 30 ≤ (Array.to_slice hqc_kem.params.RS_POLY_128).val.length := by
    have h31 : hqc_kem.params.RS_POLY_128.val.length = 31 := by native_decide
    rw [Array.val_to_slice]
    omega
  have hkn1 : (16#usize : Std.Usize).val ≤ (46#usize : Std.Usize).val := by
    rw [u16val, u46val]; omega
  have hmk : 30 = (46#usize : Std.Usize).val - (16#usize : Std.Usize).val := by
    rw [u46val, u16val]
  have hroot := rootCond_crate_128 rootOk128_true
  have hlen' : msg.val.length = (16#usize : Std.Usize).val := by
    rw [u16val, hlen]
  obtain ⟨e, heq, helen, hreg, hmsgp⟩ :=
    spec_det (encode_wa_full_spec (dfl := 0#u8) cdw0 msg
      (Array.to_slice hqc_kem.params.RS_POLY_128) 46#usize 16#usize 30
      (by rw [u16val]; omega) (by omega) (by omega) hcdw0' hmsgk hpoly hkn1 hmk)
  -- the model-syndrome vanishing on the extracted codeword:
  have hzsum := syndrome_zero_from_spec (dfl := 0#u8) msg
    (Array.to_slice hqc_kem.params.RS_POLY_128) e 46#usize 16#usize 15#usize 30
    (by rw [u16val]; omega) (by omega) hmsgk hlen' hcan hpoly hkn1 hmk
    (by rw [u46val, u16val]) (by native_decide)
    hroot hreg hmsgp
  -- ============ the decoder side, as one spec over the extracted chain ============
  have hchain : spec (hqc_kem.reed_solomon_wa.reed_solomon_decode_wa buf e
      46#usize 16#usize 15#usize 4#usize)
      (fun r => ∃ m1 c1 : Slice Std.U8, r = (m1, c1) ∧
        (∀ j, j < 16 → m1.val.getD j 0#u8 = msg.val.getD j 0#u8) ∧
        (∀ j, j < 46 → c1.val.getD j 0#u8 = e.val.getD j 0#u8)) := by
    simp only [hqc_kem.reed_solomon_wa.reed_solomon_decode_wa]
    -- bind#1: the syndromes lift-pair
    rw [bind_lift_uncurry]
    -- facts about the 58-length zero syndromes buffer
    have hview58 : (Array.to_slice_mut (Array.repeat 58#usize (0#u16 : Std.U16))).1.val
        = List.replicate 58 0#u16 := by
      rw [to_slice_mut_fst, Array.val_to_slice, Array.repeat_val, u58val]
    have hsynlen58 : (Array.to_slice_mut (Array.repeat 58#usize (0#u16 : Std.U16))).1.val.length
        = 58 := by
      rw [hview58, List.length_replicate]
    have hpmullo : (2 * (15#usize : Std.Usize).val) * (46#usize : Std.Usize).val
        ≤ UScalar.max .Usize := by
      rw [u15val, u46val, UScalar.max_USize_eq]; native_decide
    -- bind#2: the syndromes computation, spec'd
    apply spec_bind (compute_syndromes_wa_spec (dflu8 := 0#u8) (dfl16 := 0#u16)
      (cdw := e)
      (syndromes := (Array.to_slice_mut (Array.repeat 58#usize (0#u16 : Std.U16))).1)
      (n1 := 46#usize) (delta := 15#usize)
      (by rw [u46val]; omega)
      (by rw [u15val, hsynlen58]; omega)
      (by rw [u46val, helen]; omega)
      hpmullo)
    intro s1 hSyn
    obtain ⟨hlen58, hsynz, hunch⟩ := hSyn
    -- s1 = synIn: the computed syndromes slice is the all-zero 58 view
    have hs1 : s1 = synIn := by
      apply (Slice.eq_iff s1 synIn).mpr
      have hsynval : synIn.val = List.replicate 58 0#u16 := by
        rw [synIn, Array.val_to_slice, Array.repeat_val, u58val]
      have hlen1 : s1.val.length = 58 := by
        rw [hlen58, hview58, List.length_replicate]
      have hlen2 : synIn.val.length = 58 := by
        rw [hsynval, List.length_replicate]
      apply list_eq_of_getD (0#u16 : Std.U16)
      · rw [hlen1, hlen2]
      · intro q hq
        by_cases hq30 : q < 30
        · rw [hsynz q (by rw [u15val]; omega), hzsum q (by rw [u15val]; omega), hsynval]
          exact (getD_replicate_zero 58 q (by omega)).symm
        · have hq58 : q < 58 := by omega
          rw [hunch q (by rw [u15val]; omega) hq58, hview58, hsynval]
    subst hs1
    -- bind#3: the sigma lift-pair
    rw [bind_lift_uncurry]
    simp only [to_slice_mut_snd]
    -- bind#4: the syndromes write-back re-slice: s3 = synIn
    have hsynlen58' : synIn.val.length = (58#usize : Std.Usize).val := by
      rw [synIn, Array.val_to_slice, Array.repeat_val, List.length_replicate, u58val]
    rw [bind_slice_back _ synIn hsynlen58']
    -- bind#5: the ELP step, closed by elp_eq
    rw [elp_eq (15#usize : Std.Usize) elpOk128, bind_ok]
    simp only [uncurry_apply_pair]
    -- bind#6: the sigma write-back re-slice: s5 = sigZ
    have hsigZlen : sigZ.val.length = (32#usize : Std.Usize).val := by
      rw [sigZ_val]; simp only [List.length_cons, List.length_replicate, u32val]
    rw [bind_slice_back _ sigZ hsigZlen]
    -- binds #7-#9: the fft triple, closed by ret_eq (the goal spells the
    -- 256-arrays as literals; fold them into w0/error0, rfl-equal, so that
    -- ret_eq's syntactic pattern matches)
    have hw0 : Array.repeat 256#usize (0#u16 : Std.U16) = w0 := rfl
    have herr0 : Array.repeat 256#usize (0#u8 : Std.U8) = error0 := rfl
    rw [bind3_assoc, hw0, herr0, ret_eq (15#usize : Std.Usize) (4#usize : Std.Usize) retOk128,
      bind_ok]
    -- bind#10: the z lift-pair
    rw [bind_lift_uncurry]
    simp only [to_slice_mut_snd]
    -- bind#11: the sigma write-back re-slice (again): s7 = sigZ
    rw [bind_slice_back _ sigZ hsigZlen]
    -- bind#12: the syndromes write-back re-slice (again): s8 = synIn
    rw [bind_slice_back _ synIn hsynlen58']
    -- bind#13: the z-poly step, closed by z_eq
    rw [z_eq (15#usize : Std.Usize) zOk128, bind_ok]
    -- bind#14: the error_values lift-pair
    rw [bind_lift_uncurry]
    simp only [to_slice_mut_snd]
    -- bind#15: the z write-back re-slice: s11 = zZ
    have hzZlen : zZ.val.length = (90#usize : Std.Usize).val := by
      rw [zZ_val]; simp only [List.length_cons, List.length_replicate, u90val]
    rw [bind_slice_back _ zZ hzZlen]
    -- bind#16: the error-values step, closed by ev_eq
    rw [ev_eq (46#usize : Std.Usize) (15#usize : Std.Usize) evOk128, bind_ok]
    -- the all-zero error_values array (the write-back of evZ)
    have harrE : (Array.from_slice (Array.repeat 90#usize (0#u16 : Std.U16)) evZ).val
        = List.replicate 90 0#u16 := by
      rw [from_slice_val _ evZ (by rw [evZ_val, List.length_replicate, u90val]), evZ_val]
    have hzeroerr : ∀ q, q < 90 →
        (Array.from_slice (Array.repeat 90#usize (0#u16 : Std.U16)) evZ).val.getD q
          (0#u16 : Std.U16) = 0#u16 := by
      intro q hq
      rw [harrE]
      exact getD_replicate_zero 90 q hq
    -- bind#17: the xor loop, spec'd
    apply spec_bind (decode_xor_loop_spec (dfl := 0#u8) (dfl16 := 0#u16) (cdw := e)
      (error_values := Array.from_slice (Array.repeat 90#usize (0#u16 : Std.U16)) evZ)
      (n := (46#usize : Std.Usize).val)
      (by rw [u46val, helen]; omega)
      (by rw [harrE, List.length_replicate, u46val]; omega)
      { start := 0#usize, «end» := 46#usize } (by rfl) (by rfl))
    intro cdw1 hCx
    obtain ⟨hlenCx, hxor⟩ := hCx
    -- bind#18: the mul collapse, closed by mulEq128
    rw [mulEq128 mulOk128_true, bind_ok]
    -- bind#19: the read-back loop, spec'd
    apply spec_bind (decode_readback_loop_spec (dfl := 0#u8) (cdw := cdw1) (msg := buf)
      (parity_len := 30#usize) (k := (16#usize : Std.Usize).val)
      (by rw [u16val]; exact hbuf)
      (by rw [u30val, u16val, hlenCx, helen]; omega)
      { start := 0#usize, «end» := 16#usize } (by rfl) (by rfl))
    intro msg1 hRb
    obtain ⟨hlenM, hread⟩ := hRb
    -- ============ final pulse: spec (ok (msg1, cdw1)) P ============
    rw [spec_ok]
    refine ⟨msg1, cdw1, rfl, ?_, ?_⟩
    · -- the message read-back
      intro j hj
      have hzeroerrj : (Array.from_slice (Array.repeat 90#usize (0#u16 : Std.U16)) evZ).val.getD
          (30 + j) (0#u16 : Std.U16) = 0#u16 := hzeroerr (30 + j) (by omega)
      have hx := hxor (30 + j) (by rw [u46val]; omega)
      rw [hzeroerrj, castU8_zero, u8_xor_zero] at hx
      rw [hread j (by rw [u16val]; omega), u30val, hx]
      apply cast_u16_inj
      have hm := hmsgp (30 + j) (by omega) (by rw [u46val]; omega)
      have hrf : regF (0#u8 : Std.U8) e (30 + j)
          = UScalar.cast .U16 (e.val.getD (30 + j) 0#u8) := rfl
      rw [hrf, Nat.add_sub_cancel_left] at hm
      exact hm
    · -- the codeword is the codeword (xor with zero error values)
      intro j hj
      have hzeroerrj : (Array.from_slice (Array.repeat 90#usize (0#u16 : Std.U16)) evZ).val.getD j
          (0#u16 : Std.U16) = 0#u16 := hzeroerr j (by omega)
      have hx := hxor j (by rw [u46val]; omega)
      rw [hzeroerrj, castU8_zero, u8_xor_zero] at hx
      exact hx
  obtain ⟨rp, hrok, hP⟩ := spec_det hchain
  obtain ⟨m1, c1, hrok2, hmsg1, hcdw1⟩ := hP
  exact ⟨e, m1, c1, heq, hrok.trans (congrArg ok hrok2), hmsg1, hcdw1⟩

/-! ### Contract-3 closure theorem, 192 parameter set -/

/-- Bool projection: the root condition over the crate's own RS_POLY_192
    table, viewed through `gpoly` (u16-cast of each byte), at every
    register index of the 32-quarter. -/
def rootOk192 : Bool :=
  natAll 32 (fun i => decide (
      (xsum (fun q => tMul (gpoly 0#u8 (Array.to_slice hqc_kem.params.RS_POLY_192) q)
          (betaE i q)) 32).val = (betaE i 32).val))

theorem rootCond_crate_192 (h : rootOk192 = true) :
    ∀ i, i < 32 → rootCond (gpoly 0#u8 (Array.to_slice hqc_kem.params.RS_POLY_192)) 32 i := by
  intro i hi
  have hv := of_decide_eq_true (natAll_forall h i hi)
  exact UScalar.val_eq_imp _ _ hv

theorem u56val : (56#usize : Std.Usize).val = 56 := by native_decide
theorem u24val : (24#usize : Std.Usize).val = 24 := by native_decide

/-- Collapse lemma: the decode-side `2#usize * delta` computes `ok 32#usize`
    for the 192 parameter set. -/
def mulOk192 : Bool :=
  match Result.match ((2#usize : Std.Usize) * 16#usize) with
  | MatchResult.ok z => (z == 32#usize)
  | MatchResult.div => false
  | MatchResult.vis _ _ => false

theorem mulEq192 (h : mulOk192 = true) :
    (2#usize : Std.Usize) * 16#usize = ok 32#usize := by
  unfold mulOk192 at h
  cases hm : Result.match ((2#usize : Std.Usize) * 16#usize) with
  | ok z =>
    rw [hm] at h
    have hz : z = 32#usize := eq_of_beq h
    subst hz
    exact match_ok_cases hm
  | div => rw [hm] at h; simp at h
  | vis e k => rw [hm] at h; simp at h

theorem elpOk192 : elpOk (16#usize : Std.Usize) = true := by native_decide
theorem zOk192 : zOk (16#usize : Std.Usize) = true := by native_decide
theorem evOk192 : evOk (56#usize : Std.Usize) (16#usize : Std.Usize) = true := by
  native_decide
theorem retOk192 : retOk (16#usize : Std.Usize) (5#usize : Std.Usize) = true := by
  native_decide
theorem mulOk192_true : mulOk192 = true := by native_decide
theorem rootOk192_true : rootOk192 = true := by native_decide

/-- **THE CONTRACT-3 CLOSURE THEOREM, HQC-192 parameter set** (n1=56,
    k=24, delta=16, fft_param=5, m=2δ=32) — the round-trip property of
    Contract 3 over the EXTRACTED definitions, for EVERY 24-byte message:
    the extracted `reed_solomon_encode_wa` over the crate's own RS_POLY_192
    generator table succeeds with some codeword `e`, and the extracted
    `reed_solomon_decode_wa` applied to that `e` succeeds and reads the
    original message back — `m1` equals `msg` position-wise on all 24
    message bytes, and the xor stage left the codeword unchanged. Full
    generality over messages: no enumeration, the message domain is
    covered by the list-level zero-syndrome theorem (#10824) carried
    through the extraction bridges. Every per-set Bool-check of this
    theorem (rootOk/elpOk/zOk/evOk/retOk/mulOk) was compile-confirmed
    by native_decide in BoolChecks.lean / BoolChecks192_256.lean. -/
theorem rs_roundtrip_192 (msg cdw0 buf : Slice Std.U8)
    (hlen : msg.val.length = 24)
    (hcan : ∀ x ∈ msg.val, x.val < 256)
    (hcdw0 : 56 ≤ cdw0.val.length)
    (hbuf : 24 ≤ buf.val.length) :
    ∃ e m1 c1,
      hqc_kem.reed_solomon_wa.reed_solomon_encode_wa cdw0 msg 56#usize 24#usize
        (Array.to_slice hqc_kem.params.RS_POLY_192) = ok e ∧
      hqc_kem.reed_solomon_wa.reed_solomon_decode_wa buf e 56#usize 24#usize 16#usize 5#usize
        = ok (m1, c1) ∧
      (∀ j, j < 24 → m1.val.getD j 0#u8 = msg.val.getD j 0#u8) ∧
      (∀ j, j < 56 → c1.val.getD j 0#u8 = e.val.getD j 0#u8) := by
  -- ============ encoder side: item (b) + (d) facts ============
  have hcdw0' : (56#usize : Std.Usize).val ≤ cdw0.val.length := by
    rw [u56val]; exact hcdw0
  have hmsgk : (24#usize : Std.Usize).val ≤ msg.val.length := by
    rw [u24val, hlen]
  have hpoly : 32 ≤ (Array.to_slice hqc_kem.params.RS_POLY_192).val.length := by
    have h31 : hqc_kem.params.RS_POLY_192.val.length = 33 := by native_decide
    rw [Array.val_to_slice]
    omega
  have hkn1 : (24#usize : Std.Usize).val ≤ (56#usize : Std.Usize).val := by
    rw [u24val, u56val]; omega
  have hmk : 32 = (56#usize : Std.Usize).val - (24#usize : Std.Usize).val := by
    rw [u56val, u24val]
  have hroot := rootCond_crate_192 rootOk192_true
  have hlen' : msg.val.length = (24#usize : Std.Usize).val := by
    rw [u24val, hlen]
  obtain ⟨e, heq, helen, hreg, hmsgp⟩ :=
    spec_det (encode_wa_full_spec (dfl := 0#u8) cdw0 msg
      (Array.to_slice hqc_kem.params.RS_POLY_192) 56#usize 24#usize 32
      (by rw [u24val]; omega) (by omega) (by omega) hcdw0' hmsgk hpoly hkn1 hmk)
  -- the model-syndrome vanishing on the extracted codeword:
  have hzsum := syndrome_zero_from_spec (dfl := 0#u8) msg
    (Array.to_slice hqc_kem.params.RS_POLY_192) e 56#usize 24#usize 16#usize 32
    (by rw [u24val]; omega) (by omega) hmsgk hlen' hcan hpoly hkn1 hmk
    (by rw [u56val, u24val]) (by native_decide)
    hroot hreg hmsgp
  -- ============ the decoder side, as one spec over the extracted chain ============
  have hchain : spec (hqc_kem.reed_solomon_wa.reed_solomon_decode_wa buf e
      56#usize 24#usize 16#usize 5#usize)
      (fun r => ∃ m1 c1 : Slice Std.U8, r = (m1, c1) ∧
        (∀ j, j < 24 → m1.val.getD j 0#u8 = msg.val.getD j 0#u8) ∧
        (∀ j, j < 56 → c1.val.getD j 0#u8 = e.val.getD j 0#u8)) := by
    simp only [hqc_kem.reed_solomon_wa.reed_solomon_decode_wa]
    -- bind#1: the syndromes lift-pair
    rw [bind_lift_uncurry]
    -- facts about the 58-length zero syndromes buffer
    have hview58 : (Array.to_slice_mut (Array.repeat 58#usize (0#u16 : Std.U16))).1.val
        = List.replicate 58 0#u16 := by
      rw [to_slice_mut_fst, Array.val_to_slice, Array.repeat_val, u58val]
    have hsynlen58 : (Array.to_slice_mut (Array.repeat 58#usize (0#u16 : Std.U16))).1.val.length
        = 58 := by
      rw [hview58, List.length_replicate]
    have hpmullo : (2 * (16#usize : Std.Usize).val) * (56#usize : Std.Usize).val
        ≤ UScalar.max .Usize := by
      rw [u16val, u56val, UScalar.max_USize_eq]; native_decide
    -- bind#2: the syndromes computation, spec'd
    apply spec_bind (compute_syndromes_wa_spec (dflu8 := 0#u8) (dfl16 := 0#u16)
      (cdw := e)
      (syndromes := (Array.to_slice_mut (Array.repeat 58#usize (0#u16 : Std.U16))).1)
      (n1 := 56#usize) (delta := 16#usize)
      (by rw [u56val]; omega)
      (by rw [u16val, hsynlen58]; omega)
      (by rw [u56val, helen]; omega)
      hpmullo)
    intro s1 hSyn
    obtain ⟨hlen58, hsynz, hunch⟩ := hSyn
    -- s1 = synIn: the computed syndromes slice is the all-zero 58 view
    have hs1 : s1 = synIn := by
      apply (Slice.eq_iff s1 synIn).mpr
      have hsynval : synIn.val = List.replicate 58 0#u16 := by
        rw [synIn, Array.val_to_slice, Array.repeat_val, u58val]
      have hlen1 : s1.val.length = 58 := by
        rw [hlen58, hview58, List.length_replicate]
      have hlen2 : synIn.val.length = 58 := by
        rw [hsynval, List.length_replicate]
      apply list_eq_of_getD (0#u16 : Std.U16)
      · rw [hlen1, hlen2]
      · intro q hq
        by_cases hq30 : q < 32
        · rw [hsynz q (by rw [u16val]; omega), hzsum q (by rw [u16val]; omega), hsynval]
          exact (getD_replicate_zero 58 q (by omega)).symm
        · have hq58 : q < 58 := by omega
          rw [hunch q (by rw [u16val]; omega) hq58, hview58, hsynval]
    subst hs1
    -- bind#3: the sigma lift-pair
    rw [bind_lift_uncurry]
    simp only [to_slice_mut_snd]
    -- bind#4: the syndromes write-back re-slice: s3 = synIn
    have hsynlen58' : synIn.val.length = (58#usize : Std.Usize).val := by
      rw [synIn, Array.val_to_slice, Array.repeat_val, List.length_replicate, u58val]
    rw [bind_slice_back _ synIn hsynlen58']
    -- bind#5: the ELP step, closed by elp_eq
    rw [elp_eq (16#usize : Std.Usize) elpOk192, bind_ok]
    simp only [uncurry_apply_pair]
    -- bind#6: the sigma write-back re-slice: s5 = sigZ
    have hsigZlen : sigZ.val.length = (32#usize : Std.Usize).val := by
      rw [sigZ_val]; simp only [List.length_cons, List.length_replicate, u32val]
    rw [bind_slice_back _ sigZ hsigZlen]
    -- binds #7-#9: the fft triple, closed by ret_eq (the goal spells the
    -- 256-arrays as literals; fold them into w0/error0, rfl-equal, so that
    -- ret_eq's syntactic pattern matches)
    have hw0 : Array.repeat 256#usize (0#u16 : Std.U16) = w0 := rfl
    have herr0 : Array.repeat 256#usize (0#u8 : Std.U8) = error0 := rfl
    rw [bind3_assoc, hw0, herr0, ret_eq (16#usize : Std.Usize) (5#usize : Std.Usize) retOk192,
      bind_ok]
    -- bind#10: the z lift-pair
    rw [bind_lift_uncurry]
    simp only [to_slice_mut_snd]
    -- bind#11: the sigma write-back re-slice (again): s7 = sigZ
    rw [bind_slice_back _ sigZ hsigZlen]
    -- bind#12: the syndromes write-back re-slice (again): s8 = synIn
    rw [bind_slice_back _ synIn hsynlen58']
    -- bind#13: the z-poly step, closed by z_eq
    rw [z_eq (16#usize : Std.Usize) zOk192, bind_ok]
    -- bind#14: the error_values lift-pair
    rw [bind_lift_uncurry]
    simp only [to_slice_mut_snd]
    -- bind#15: the z write-back re-slice: s11 = zZ
    have hzZlen : zZ.val.length = (90#usize : Std.Usize).val := by
      rw [zZ_val]; simp only [List.length_cons, List.length_replicate, u90val]
    rw [bind_slice_back _ zZ hzZlen]
    -- bind#16: the error-values step, closed by ev_eq
    rw [ev_eq (56#usize : Std.Usize) (16#usize : Std.Usize) evOk192, bind_ok]
    -- the all-zero error_values array (the write-back of evZ)
    have harrE : (Array.from_slice (Array.repeat 90#usize (0#u16 : Std.U16)) evZ).val
        = List.replicate 90 0#u16 := by
      rw [from_slice_val _ evZ (by rw [evZ_val, List.length_replicate, u90val]), evZ_val]
    have hzeroerr : ∀ q, q < 90 →
        (Array.from_slice (Array.repeat 90#usize (0#u16 : Std.U16)) evZ).val.getD q
          (0#u16 : Std.U16) = 0#u16 := by
      intro q hq
      rw [harrE]
      exact getD_replicate_zero 90 q hq
    -- bind#17: the xor loop, spec'd
    apply spec_bind (decode_xor_loop_spec (dfl := 0#u8) (dfl16 := 0#u16) (cdw := e)
      (error_values := Array.from_slice (Array.repeat 90#usize (0#u16 : Std.U16)) evZ)
      (n := (56#usize : Std.Usize).val)
      (by rw [u56val, helen]; omega)
      (by rw [harrE, List.length_replicate, u56val]; omega)
      { start := 0#usize, «end» := 56#usize } (by rfl) (by rfl))
    intro cdw1 hCx
    obtain ⟨hlenCx, hxor⟩ := hCx
    -- bind#18: the mul collapse, closed by mulEq128
    rw [mulEq192 mulOk192_true, bind_ok]
    -- bind#19: the read-back loop, spec'd
    apply spec_bind (decode_readback_loop_spec (dfl := 0#u8) (cdw := cdw1) (msg := buf)
      (parity_len := 32#usize) (k := (24#usize : Std.Usize).val)
      (by rw [u24val]; exact hbuf)
      (by rw [u32val, u24val, hlenCx, helen]; omega)
      { start := 0#usize, «end» := 24#usize } (by rfl) (by rfl))
    intro msg1 hRb
    obtain ⟨hlenM, hread⟩ := hRb
    -- ============ final pulse: spec (ok (msg1, cdw1)) P ============
    rw [spec_ok]
    refine ⟨msg1, cdw1, rfl, ?_, ?_⟩
    · -- the message read-back
      intro j hj
      have hzeroerrj : (Array.from_slice (Array.repeat 90#usize (0#u16 : Std.U16)) evZ).val.getD
          (32 + j) (0#u16 : Std.U16) = 0#u16 := hzeroerr (32 + j) (by omega)
      have hx := hxor (32 + j) (by rw [u56val]; omega)
      rw [hzeroerrj, castU8_zero, u8_xor_zero] at hx
      rw [hread j (by rw [u24val]; omega), u32val, hx]
      apply cast_u16_inj
      have hm := hmsgp (32 + j) (by omega) (by rw [u56val]; omega)
      have hrf : regF (0#u8 : Std.U8) e (32 + j)
          = UScalar.cast .U16 (e.val.getD (32 + j) 0#u8) := rfl
      rw [hrf, Nat.add_sub_cancel_left] at hm
      exact hm
    · -- the codeword is the codeword (xor with zero error values)
      intro j hj
      have hzeroerrj : (Array.from_slice (Array.repeat 90#usize (0#u16 : Std.U16)) evZ).val.getD j
          (0#u16 : Std.U16) = 0#u16 := hzeroerr j (by omega)
      have hx := hxor j (by rw [u56val]; omega)
      rw [hzeroerrj, castU8_zero, u8_xor_zero] at hx
      exact hx
  obtain ⟨rp, hrok, hP⟩ := spec_det hchain
  obtain ⟨m1, c1, hrok2, hmsg1, hcdw1⟩ := hP
  exact ⟨e, m1, c1, heq, hrok.trans (congrArg ok hrok2), hmsg1, hcdw1⟩

/-! ### Contract-3 closure theorem, 256 parameter set -/

/-- Bool projection: the root condition over the crate's own RS_POLY_256
    table, viewed through `gpoly` (u16-cast of each byte), at every
    register index of the 58-quarter. -/
def rootOk256 : Bool :=
  natAll 58 (fun i => decide (
      (xsum (fun q => tMul (gpoly 0#u8 (Array.to_slice hqc_kem.params.RS_POLY_256) q)
          (betaE i q)) 58).val = (betaE i 58).val))

theorem rootCond_crate_256 (h : rootOk256 = true) :
    ∀ i, i < 58 → rootCond (gpoly 0#u8 (Array.to_slice hqc_kem.params.RS_POLY_256)) 58 i := by
  intro i hi
  have hv := of_decide_eq_true (natAll_forall h i hi)
  exact UScalar.val_eq_imp _ _ hv

theorem u29val : (29#usize : Std.Usize).val = 29 := by native_decide

/-- Collapse lemma: the decode-side `2#usize * delta` computes `ok 58#usize`
    for the 256 parameter set. -/
def mulOk256 : Bool :=
  match Result.match ((2#usize : Std.Usize) * 29#usize) with
  | MatchResult.ok z => (z == 58#usize)
  | MatchResult.div => false
  | MatchResult.vis _ _ => false

theorem mulEq256 (h : mulOk256 = true) :
    (2#usize : Std.Usize) * 29#usize = ok 58#usize := by
  unfold mulOk256 at h
  cases hm : Result.match ((2#usize : Std.Usize) * 29#usize) with
  | ok z =>
    rw [hm] at h
    have hz : z = 58#usize := eq_of_beq h
    subst hz
    exact match_ok_cases hm
  | div => rw [hm] at h; simp at h
  | vis e k => rw [hm] at h; simp at h

theorem elpOk256 : elpOk (29#usize : Std.Usize) = true := by native_decide
theorem zOk256 : zOk (29#usize : Std.Usize) = true := by native_decide
theorem evOk256 : evOk (90#usize : Std.Usize) (29#usize : Std.Usize) = true := by
  native_decide
theorem retOk256 : retOk (29#usize : Std.Usize) (5#usize : Std.Usize) = true := by
  native_decide
theorem mulOk256_true : mulOk256 = true := by native_decide
theorem rootOk256_true : rootOk256 = true := by native_decide

/-- **THE CONTRACT-3 CLOSURE THEOREM, HQC-256 parameter set** (n1=90,
    k=32, delta=29, fft_param=5, m=2δ=58) — the round-trip property of
    Contract 3 over the EXTRACTED definitions, for EVERY 32-byte message:
    the extracted `reed_solomon_encode_wa` over the crate's own RS_POLY_256
    generator table succeeds with some codeword `e`, and the extracted
    `reed_solomon_decode_wa` applied to that `e` succeeds and reads the
    original message back — `m1` equals `msg` position-wise on all 32
    message bytes, and the xor stage left the codeword unchanged. Full
    generality over messages: no enumeration, the message domain is
    covered by the list-level zero-syndrome theorem (#10824) carried
    through the extraction bridges. Every per-set Bool-check of this
    theorem (rootOk/elpOk/zOk/evOk/retOk/mulOk) was compile-confirmed
    by native_decide in BoolChecks.lean / BoolChecks192_256.lean. -/
theorem rs_roundtrip_256 (msg cdw0 buf : Slice Std.U8)
    (hlen : msg.val.length = 32)
    (hcan : ∀ x ∈ msg.val, x.val < 256)
    (hcdw0 : 90 ≤ cdw0.val.length)
    (hbuf : 32 ≤ buf.val.length) :
    ∃ e m1 c1,
      hqc_kem.reed_solomon_wa.reed_solomon_encode_wa cdw0 msg 90#usize 32#usize
        (Array.to_slice hqc_kem.params.RS_POLY_256) = ok e ∧
      hqc_kem.reed_solomon_wa.reed_solomon_decode_wa buf e 90#usize 32#usize 29#usize 5#usize
        = ok (m1, c1) ∧
      (∀ j, j < 32 → m1.val.getD j 0#u8 = msg.val.getD j 0#u8) ∧
      (∀ j, j < 90 → c1.val.getD j 0#u8 = e.val.getD j 0#u8) := by
  -- ============ encoder side: item (b) + (d) facts ============
  have hcdw0' : (90#usize : Std.Usize).val ≤ cdw0.val.length := by
    rw [u90val]; exact hcdw0
  have hmsgk : (32#usize : Std.Usize).val ≤ msg.val.length := by
    rw [u32val, hlen]
  have hpoly : 58 ≤ (Array.to_slice hqc_kem.params.RS_POLY_256).val.length := by
    have h31 : hqc_kem.params.RS_POLY_256.val.length = 59 := by native_decide
    rw [Array.val_to_slice]
    omega
  have hkn1 : (32#usize : Std.Usize).val ≤ (90#usize : Std.Usize).val := by
    rw [u32val, u90val]; omega
  have hmk : 58 = (90#usize : Std.Usize).val - (32#usize : Std.Usize).val := by
    rw [u90val, u32val]
  have hroot := rootCond_crate_256 rootOk256_true
  have hlen' : msg.val.length = (32#usize : Std.Usize).val := by
    rw [u32val, hlen]
  obtain ⟨e, heq, helen, hreg, hmsgp⟩ :=
    spec_det (encode_wa_full_spec (dfl := 0#u8) cdw0 msg
      (Array.to_slice hqc_kem.params.RS_POLY_256) 90#usize 32#usize 58
      (by rw [u32val]; omega) (by omega) (by omega) hcdw0' hmsgk hpoly hkn1 hmk)
  -- the model-syndrome vanishing on the extracted codeword:
  have hzsum := syndrome_zero_from_spec (dfl := 0#u8) msg
    (Array.to_slice hqc_kem.params.RS_POLY_256) e 90#usize 32#usize 29#usize 58
    (by rw [u32val]; omega) (by omega) hmsgk hlen' hcan hpoly hkn1 hmk
    (by rw [u90val, u32val]) (by native_decide)
    hroot hreg hmsgp
  -- ============ the decoder side, as one spec over the extracted chain ============
  have hchain : spec (hqc_kem.reed_solomon_wa.reed_solomon_decode_wa buf e
      90#usize 32#usize 29#usize 5#usize)
      (fun r => ∃ m1 c1 : Slice Std.U8, r = (m1, c1) ∧
        (∀ j, j < 32 → m1.val.getD j 0#u8 = msg.val.getD j 0#u8) ∧
        (∀ j, j < 90 → c1.val.getD j 0#u8 = e.val.getD j 0#u8)) := by
    simp only [hqc_kem.reed_solomon_wa.reed_solomon_decode_wa]
    -- bind#1: the syndromes lift-pair
    rw [bind_lift_uncurry]
    -- facts about the 58-length zero syndromes buffer
    have hview58 : (Array.to_slice_mut (Array.repeat 58#usize (0#u16 : Std.U16))).1.val
        = List.replicate 58 0#u16 := by
      rw [to_slice_mut_fst, Array.val_to_slice, Array.repeat_val, u58val]
    have hsynlen58 : (Array.to_slice_mut (Array.repeat 58#usize (0#u16 : Std.U16))).1.val.length
        = 58 := by
      rw [hview58, List.length_replicate]
    have hpmullo : (2 * (29#usize : Std.Usize).val) * (90#usize : Std.Usize).val
        ≤ UScalar.max .Usize := by
      rw [u29val, u90val, UScalar.max_USize_eq]; native_decide
    -- bind#2: the syndromes computation, spec'd
    apply spec_bind (compute_syndromes_wa_spec (dflu8 := 0#u8) (dfl16 := 0#u16)
      (cdw := e)
      (syndromes := (Array.to_slice_mut (Array.repeat 58#usize (0#u16 : Std.U16))).1)
      (n1 := 90#usize) (delta := 29#usize)
      (by rw [u90val]; omega)
      (by rw [u29val, hsynlen58])
      (by rw [u90val, helen]; omega)
      hpmullo)
    intro s1 hSyn
    obtain ⟨hlen58, hsynz, hunch⟩ := hSyn
    -- s1 = synIn: the computed syndromes slice is the all-zero 58 view
    have hs1 : s1 = synIn := by
      apply (Slice.eq_iff s1 synIn).mpr
      have hsynval : synIn.val = List.replicate 58 0#u16 := by
        rw [synIn, Array.val_to_slice, Array.repeat_val, u58val]
      have hlen1 : s1.val.length = 58 := by
        rw [hlen58, hview58, List.length_replicate]
      have hlen2 : synIn.val.length = 58 := by
        rw [hsynval, List.length_replicate]
      apply list_eq_of_getD (0#u16 : Std.U16)
      · rw [hlen1, hlen2]
      · intro q hq
        by_cases hq30 : q < 58
        · rw [hsynz q (by rw [u29val]; omega), hzsum q (by rw [u29val]; omega), hsynval]
          exact (getD_replicate_zero 58 q (by omega)).symm
        · have hq58 : q < 58 := by omega
          rw [hunch q (by rw [u29val]; omega) hq58, hview58, hsynval]
    subst hs1
    -- bind#3: the sigma lift-pair
    rw [bind_lift_uncurry]
    simp only [to_slice_mut_snd]
    -- bind#4: the syndromes write-back re-slice: s3 = synIn
    have hsynlen58' : synIn.val.length = (58#usize : Std.Usize).val := by
      rw [synIn, Array.val_to_slice, Array.repeat_val, List.length_replicate, u58val]
    rw [bind_slice_back _ synIn hsynlen58']
    -- bind#5: the ELP step, closed by elp_eq
    rw [elp_eq (29#usize : Std.Usize) elpOk256, bind_ok]
    simp only [uncurry_apply_pair]
    -- bind#6: the sigma write-back re-slice: s5 = sigZ
    have hsigZlen : sigZ.val.length = (32#usize : Std.Usize).val := by
      rw [sigZ_val]; simp only [List.length_cons, List.length_replicate, u32val]
    rw [bind_slice_back _ sigZ hsigZlen]
    -- binds #7-#9: the fft triple, closed by ret_eq (the goal spells the
    -- 256-arrays as literals; fold them into w0/error0, rfl-equal, so that
    -- ret_eq's syntactic pattern matches)
    have hw0 : Array.repeat 256#usize (0#u16 : Std.U16) = w0 := rfl
    have herr0 : Array.repeat 256#usize (0#u8 : Std.U8) = error0 := rfl
    rw [bind3_assoc, hw0, herr0, ret_eq (29#usize : Std.Usize) (5#usize : Std.Usize) retOk256,
      bind_ok]
    -- bind#10: the z lift-pair
    rw [bind_lift_uncurry]
    simp only [to_slice_mut_snd]
    -- bind#11: the sigma write-back re-slice (again): s7 = sigZ
    rw [bind_slice_back _ sigZ hsigZlen]
    -- bind#12: the syndromes write-back re-slice (again): s8 = synIn
    rw [bind_slice_back _ synIn hsynlen58']
    -- bind#13: the z-poly step, closed by z_eq
    rw [z_eq (29#usize : Std.Usize) zOk256, bind_ok]
    -- bind#14: the error_values lift-pair
    rw [bind_lift_uncurry]
    simp only [to_slice_mut_snd]
    -- bind#15: the z write-back re-slice: s11 = zZ
    have hzZlen : zZ.val.length = (90#usize : Std.Usize).val := by
      rw [zZ_val]; simp only [List.length_cons, List.length_replicate, u90val]
    rw [bind_slice_back _ zZ hzZlen]
    -- bind#16: the error-values step, closed by ev_eq
    rw [ev_eq (90#usize : Std.Usize) (29#usize : Std.Usize) evOk256, bind_ok]
    -- the all-zero error_values array (the write-back of evZ)
    have harrE : (Array.from_slice (Array.repeat 90#usize (0#u16 : Std.U16)) evZ).val
        = List.replicate 90 0#u16 := by
      rw [from_slice_val _ evZ (by rw [evZ_val, List.length_replicate, u90val]), evZ_val]
    have hzeroerr : ∀ q, q < 90 →
        (Array.from_slice (Array.repeat 90#usize (0#u16 : Std.U16)) evZ).val.getD q
          (0#u16 : Std.U16) = 0#u16 := by
      intro q hq
      rw [harrE]
      exact getD_replicate_zero 90 q hq
    -- bind#17: the xor loop, spec'd
    apply spec_bind (decode_xor_loop_spec (dfl := 0#u8) (dfl16 := 0#u16) (cdw := e)
      (error_values := Array.from_slice (Array.repeat 90#usize (0#u16 : Std.U16)) evZ)
      (n := (90#usize : Std.Usize).val)
      (by rw [u90val, helen]; omega)
      (by rw [harrE, List.length_replicate, u90val])
      { start := 0#usize, «end» := 90#usize } (by rfl) (by rfl))
    intro cdw1 hCx
    obtain ⟨hlenCx, hxor⟩ := hCx
    -- bind#18: the mul collapse, closed by mulEq128
    rw [mulEq256 mulOk256_true, bind_ok]
    -- bind#19: the read-back loop, spec'd
    apply spec_bind (decode_readback_loop_spec (dfl := 0#u8) (cdw := cdw1) (msg := buf)
      (parity_len := 58#usize) (k := (32#usize : Std.Usize).val)
      (by rw [u32val]; exact hbuf)
      (by rw [u58val, u32val, hlenCx, helen]; omega)
      { start := 0#usize, «end» := 32#usize } (by rfl) (by rfl))
    intro msg1 hRb
    obtain ⟨hlenM, hread⟩ := hRb
    -- ============ final pulse: spec (ok (msg1, cdw1)) P ============
    rw [spec_ok]
    refine ⟨msg1, cdw1, rfl, ?_, ?_⟩
    · -- the message read-back
      intro j hj
      have hzeroerrj : (Array.from_slice (Array.repeat 90#usize (0#u16 : Std.U16)) evZ).val.getD
          (58 + j) (0#u16 : Std.U16) = 0#u16 := hzeroerr (58 + j) (by omega)
      have hx := hxor (58 + j) (by rw [u90val]; omega)
      rw [hzeroerrj, castU8_zero, u8_xor_zero] at hx
      rw [hread j (by rw [u32val]; omega), u58val, hx]
      apply cast_u16_inj
      have hm := hmsgp (58 + j) (by omega) (by rw [u90val]; omega)
      have hrf : regF (0#u8 : Std.U8) e (58 + j)
          = UScalar.cast .U16 (e.val.getD (58 + j) 0#u8) := rfl
      rw [hrf, Nat.add_sub_cancel_left] at hm
      exact hm
    · -- the codeword is the codeword (xor with zero error values)
      intro j hj
      have hzeroerrj : (Array.from_slice (Array.repeat 90#usize (0#u16 : Std.U16)) evZ).val.getD j
          (0#u16 : Std.U16) = 0#u16 := hzeroerr j (by omega)
      have hx := hxor j (by rw [u90val]; omega)
      rw [hzeroerrj, castU8_zero, u8_xor_zero] at hx
      exact hx
  obtain ⟨rp, hrok, hP⟩ := spec_det hchain
  obtain ⟨m1, c1, hrok2, hmsg1, hcdw1⟩ := hP
  exact ⟨e, m1, c1, heq, hrok.trans (congrArg ok hrok2), hmsg1, hcdw1⟩

import Layer1

open Aeneas Aeneas.Std Result ControlFlow Error

/-! Probe: can `native_decide` evaluate the extracted `loop`-combinator
    functions (partial_fixpoint / Part.fix)? -/

def us (n : Nat) : Std.Usize := ⟨BitVec.ofNat UScalarTy.Usize.numBits n⟩

def zero5 : Result (Slice Std.U8) :=
  hqc_kem.reed_solomon_wa.reed_solomon_encode_wa_loop0
    { start := 0#usize, «end» := us 5 }
    (Slice.from [1#u8, 2#u8, 3#u8, 4#u8, 5#u8] (by native_decide))

def zero5check : Bool :=
  match Result.match zero5 with
  | MatchResult.ok out => (List.range 5).all (fun j => (out.val.getD j 9#u8) = 0#u8)
  | MatchResult.div => false
  | MatchResult.vis _ _ => false

theorem probe_loop_eval : zero5check = true := by native_decide

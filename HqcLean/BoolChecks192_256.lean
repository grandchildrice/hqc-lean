import Asm

open Aeneas Aeneas.Std Result ControlFlow Error WP

/-!
# Intent i10850, stretch gate: compile-confirm the per-parameter-set
Bool-checks for HQC-192 and HQC-256 before replicating the roundtrip theorem.

Per-set parameters (crate params.rs / HqcKem.lean extraction):
- HQC-192: n1=56, k=24, delta=16, fft=5, RS_POLY_192 (33 bytes), m=2δ=32
- HQC-256: n1=90, k=32, delta=29, fft=5, RS_POLY_256 (59 bytes), m=2δ=58
If any check below fails, that parameter set honestly stays OPEN and no
theorem is claimed for it.
-/

namespace asm192

/-- Bool projection: the root condition over the crate's own RS_POLY_192
    table, viewed through `gpoly`, at every register index 0..31. -/
def rootOk192 : Bool :=
  natAll 32 (fun i => decide (
      (xsum (fun q => tMul (gpoly 0#u8 (Array.to_slice hqc_kem.params.RS_POLY_192) q)
          (betaE i q)) 32).val = (betaE i 32).val))

/-- Bool projection: the decode-side mul collapse 2#usize * 16#usize. -/
def mulOk192 : Bool :=
  match Result.match ((2#usize : Std.Usize) * 16#usize) with
  | MatchResult.ok z => (z == 32#usize)
  | MatchResult.div => false
  | MatchResult.vis _ _ => false

example : rootOk192 = true := by native_decide
example : mulOk192 = true := by native_decide
-- the middle-pipeline checkers are parameterized in delta/n1/fft_param
example : asm.elpOk (16#usize : Std.Usize) = true := by native_decide
example : asm.zOk (16#usize : Std.Usize) = true := by native_decide
example : asm.evOk (56#usize : Std.Usize) (16#usize : Std.Usize) = true := by native_decide
example : asm.retOk (16#usize : Std.Usize) (5#usize : Std.Usize) = true := by native_decide
-- table length facts + the h2d hypothesis of the 192 set
example : hqc_kem.params.RS_POLY_192.val.length = 33 := by native_decide
example : 2 * (16#usize : Std.Usize).val = 32 := by native_decide

end asm192

namespace asm256

/-- Bool projection: the root condition over the crate's own RS_POLY_256
    table, viewed through `gpoly`, at every register index 0..57. -/
def rootOk256 : Bool :=
  natAll 58 (fun i => decide (
      (xsum (fun q => tMul (gpoly 0#u8 (Array.to_slice hqc_kem.params.RS_POLY_256) q)
          (betaE i q)) 58).val = (betaE i 58).val))

/-- Bool projection: the decode-side mul collapse 2#usize * 29#usize. -/
def mulOk256 : Bool :=
  match Result.match ((2#usize : Std.Usize) * 29#usize) with
  | MatchResult.ok z => (z == 58#usize)
  | MatchResult.div => false
  | MatchResult.vis _ _ => false

example : rootOk256 = true := by native_decide
example : mulOk256 = true := by native_decide
example : asm.elpOk (29#usize : Std.Usize) = true := by native_decide
example : asm.zOk (29#usize : Std.Usize) = true := by native_decide
example : asm.evOk (90#usize : Std.Usize) (29#usize : Std.Usize) = true := by native_decide
example : asm.retOk (29#usize : Std.Usize) (5#usize : Std.Usize) = true := by native_decide
example : hqc_kem.params.RS_POLY_256.val.length = 59 := by native_decide
example : 2 * (29#usize : Std.Usize).val = 58 := by native_decide

end asm256

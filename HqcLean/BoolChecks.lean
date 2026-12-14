import Asm

open Aeneas Aeneas.Std Result ControlFlow Error WP

/-!
# Intent i10850, step (1): compile-confirm the PREDICTED-never-confirmed
native_decide Bool-checks of the red tail (fact #10847 honesty note (i)).

Every check below was predicted when the tail was drafted in i10845 but never
compiled-confirmed. If any of them comes back `false`, the item-(e) attempt is
stopped as an honest blocker, per the intent's own budget-guard rule.
-/

-- ELP step (Berlekamp-Massey) on the zero-syndrome inputs: deg = 0 and
-- sigma = [1, 0, ..., 0] (length 32), at delta = 15 (HQC-128).
example : asm.elpOk (15#usize : Std.Usize) = true := by native_decide

-- z-poly step on the zero-syndrome pipeline: z = [1, 0, ..., 0] (length 90).
example : asm.zOk (15#usize : Std.Usize) = true := by native_decide

-- error-values step on the zero-syndrome pipeline: all zero (length 90).
example : asm.evOk (46#usize : Std.Usize) (15#usize : Std.Usize) = true := by
  native_decide

-- delta+1 >> fft >> fft_retrieve_error_poly composed segment: the all-zero
-- error polynomial (256, u8), at delta = 15, fft_param = 4.
example : asm.retOk (15#usize : Std.Usize) (4#usize : Std.Usize) = true := by
  native_decide

-- Decode-side mul collapse: 2#usize * 15#usize computes ok 30#usize.
example : asm.mulOk128 = true := by native_decide

-- Root condition over the crate's own RS_POLY_128 generator table at every
-- register index of the 30-quarter.
example : asm.rootOk128 = true := by native_decide

-- The two small cast helpers of the tail.
example : UScalar.cast .U8 (0#u16 : Std.U16) = 0#u8 := by
  apply UScalar.val_eq_imp
  show (UScalar.cast .U8 (0#u16 : Std.U16)).val = (0#u8 : Std.U8).val
  rw [UScalar.cast_val_eq]
  native_decide

example (x : Std.U8) : x ^^^ (0#u8 : Std.U8) = x := by
  apply UScalar.val_eq_imp
  simp only [UScalar.val, UScalar.bv_xor, BitVec.toNat_xor]
  have h0 : (0#u8 : Std.U8).bv.toNat = 0 := by native_decide
  rw [h0, Nat.xor_zero]

-- The RS_POLY_128 table length fact used by the tail's hypothesis list.
example : hqc_kem.params.RS_POLY_128.val.length = 31 := by native_decide

-- The h2d hypothesis: 2 * (15#usize : Std.Usize).val = 30.
example : 2 * (15#usize : Std.Usize).val = 30 := by native_decide

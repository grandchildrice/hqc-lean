import ModelCheck10826

open Aeneas Aeneas.Std Result ControlFlow Error

/-! Negative controls for ModelCheck10826 (sanity: the drivers must be
    sensitive — a wrong model must make the check false). -/

-- Control 1: wrong register length in the model (m=29 instead of 30: the
-- cwordOf model misaligns register vs tail): must evaluate to false.
theorem NEG_control_shift :
    fullCheck 29 16 46 15 (fun q => RS_POLY_128.getD q 0#u16)
      (msgU16 16 lcgMsg) (msgU8 16 lcgMsg)
      ((List.range 31).map (fun q => hqc_kem.params.RS_POLY_128.val.getD q 0#u8))
      (by native_decide) (by native_decide) (by native_decide) = false := by
  native_decide

-- Control 2: mismatched parameter set (use the 192 table with 128 params):
-- must evaluate to false.
theorem NEG_control_table :
    fullCheck 30 16 46 15 (fun q => RS_POLY_192.getD q 0#u16)
      (msgU16 16 lcgMsg) (msgU8 16 lcgMsg)
      ((List.range 31).map (fun q => hqc_kem.params.RS_POLY_128.val.getD q 0#u8))
      (by native_decide) (by native_decide) (by native_decide) = false := by
  native_decide

-- Control 3: wrong table length passed to polyAgree (expects true for 31;
-- the 256-table is 59 long, index 31+ must disagree): must evaluate to false.
theorem NEG_control_poly :
    polyAgree 59 RS_POLY_128 hqc_kem.params.RS_POLY_256 = false := by
  native_decide

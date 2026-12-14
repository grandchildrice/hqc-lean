import Asm
open Aeneas Aeneas.Std Result ControlFlow Error WP

/-! Final verification probe (intent i10850): the three per-parameter-set
Contract-3 closure theorems exist in the freshly built Asm.olean with their
full statements. -/

#check @asm.rs_roundtrip_128
#check @asm.rs_roundtrip_192
#check @asm.rs_roundtrip_256

-- and the helpers really are there:
#check @asm.elpOk128
#check @asm.elpOk192
#check @asm.elpOk256
#check @asm.rootCond_crate_192
#check @asm.rootCond_crate_256
#check @asm.mulEq192
#check @asm.mulEq256

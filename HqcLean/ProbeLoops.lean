import HqcKem
import Aeneas
open Aeneas Aeneas.Std Result ControlFlow Error

/-!
# Contract 3: copy-loop probes

The usize Range-iterator step specifications (Pattern-B prerequisites) that
the copy-loop proofs in `CopyLoops.lean` build on. An earlier draft of this
file carried a `sorry`-containing decode-read-back skeleton; it was removed
rather than shipped, and the actual copy-loop lemmas were developed from
scratch, complete and sorry-free, in `CopyLoops.lean`.
-/

-- Probe: CloneUsize / PartialOrdUsize instance facts
example : core.clone.CloneUsize.clone = fun x => ok x := by rfl

example (a b : Std.Usize) :
    core.cmp.PartialOrdUsize.lt a b = ok (decide (a.val < b.val)) := by rfl

-- Probe: usize range-next spec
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

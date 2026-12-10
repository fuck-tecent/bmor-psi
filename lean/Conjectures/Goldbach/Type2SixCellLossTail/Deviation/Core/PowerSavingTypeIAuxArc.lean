import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Core.PowerSavingDefs

/-
Candidate port from goldbach-frontier b9a1090c996159da138958e0939535a836e49d63.
Original authors and contributors; Apache-2.0. Exact inputs and source removals are bound in the adjacent manifest.
Isolated static candidate: no compilation or formal verification has been run.
-/


/-! Comparing the two lifted rational approximations on the shell. -/

namespace Goldbach.GlobalDeviation.TypeI
open Goldbach
variable {σ : ℝ}

open Finset
open scoped Classical

noncomputable section

theorem shell_exponent_pos (p : PSExponents) : 0 < a p - p.s := by
  have hm := p.margin
  unfold rangeGap at hm
  unfold a c
  linarith [p.c_lt]

end
end Goldbach.GlobalDeviation.TypeI

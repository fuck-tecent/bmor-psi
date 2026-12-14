import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.PowerSavingDefs
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.ModelMajorAux2

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.PowerSavingRankRangeAuxWindow (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.PowerSavingRankRange

open Finset
open scoped Classical

noncomputable section

lemma torusDist_neg (y : ℝ) : torusDist (-y) = torusDist y := by
  have h (z : ℝ) : torusDist (-z) ≤ torusDist z := calc
    _ ≤ |-z - ((-round z : ℤ) : ℝ)| := round_le (-z) (-round z)
    _ = _ := by
      rw [Int.cast_neg, show -z - -(round z : ℝ) = -(z - (round z : ℝ)) by ring, abs_neg]
      rfl
  exact le_antisymm (h y) (by simpa only [neg_neg] using h (-y))

end
end Goldbach.PowerSavingRankRange

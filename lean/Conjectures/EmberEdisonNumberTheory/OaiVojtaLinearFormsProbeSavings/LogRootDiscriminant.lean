import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC

open NumberField Real

 
def logRootDiscriminant (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)| / Module.finrank ℚ K

variable (K : Type*) [Field K] [NumberField K]

lemma logRootDiscriminant_nonneg : 0 ≤ logRootDiscriminant K := by
  unfold logRootDiscriminant
  refine div_nonneg (log_nonneg ?_) (by positivity)
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

end OAI.NumberTheory.ABC

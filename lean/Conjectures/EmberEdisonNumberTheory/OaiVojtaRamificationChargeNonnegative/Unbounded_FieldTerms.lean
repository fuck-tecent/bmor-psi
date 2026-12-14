import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain

namespace OAI.NumberTheory.Vojta.Unbounded
def charge (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : ℝ :=
  (∑ᶠ w : HeightOneSpectrum (𝓞 E),
    ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm)
    / Module.finrank ℚ E


lemma charge_nonneg (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : 0 ≤ charge F E := by
  unfold charge
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply finsum_nonneg
  intro w
  have hidx : 1 ≤ w.asIdeal.ramificationIdx (𝓞 F) :=
    Nat.succ_le_of_lt (w.asIdeal.ramificationIdx_pos (𝓞 F))
  have hnorm : 1 ≤ w.asIdeal.absNorm :=
    Nat.one_le_iff_ne_zero.mpr (fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hidx))
    (Real.log_nonneg (by exact_mod_cast hnorm))

end OAI.NumberTheory.Vojta.Unbounded
end

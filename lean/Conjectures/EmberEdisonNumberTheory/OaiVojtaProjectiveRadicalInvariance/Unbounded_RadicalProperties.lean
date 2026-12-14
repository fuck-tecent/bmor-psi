import Conjectures.EmberEdisonNumberTheory.OaiVojtaProjectiveHeightRadical.Unbounded_ProjectiveRadical

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.Vojta.Unbounded
variable {ι E : Type} [Field E] [NumberField E]

lemma tupleHeight_smul [Finite ι] (a : ι → E) {t : E} (ht : t ≠ 0) :
    tupleHeight (t • a) = tupleHeight a := by
  simp only [tupleHeight, Height.logHeight_smul_eq_logHeight _ ht]

lemma radical_smul (a : ι → E) {t : E} (ht : t ≠ 0) :
    radical (t • a) = radical a := by
  classical
  unfold radical
  refine finsum_congr fun v => if_congr ?_ rfl rfl
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
    mul_right_inj' ((v.valuation E).ne_zero_iff.mpr ht)]

end OAI.NumberTheory.Vojta.Unbounded

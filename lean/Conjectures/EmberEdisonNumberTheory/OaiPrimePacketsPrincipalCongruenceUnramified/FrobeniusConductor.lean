import Conjectures.EmberEdisonNumberTheory.OaiPrimePacketsUnramifiedAwayDiscriminant.FrobeniusConductor

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.PrimeDegreePackets
open scoped NumberField
variable (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
variable [Algebra F E]

lemma unramified_of_principal_congruence (a : 𝓞 F)
    (hc : a - 1 ∈ Ideal.span ({((NumberField.discr E).natAbs : 𝓞 F)} : Set (𝓞 F)))
    (P : Ideal (𝓞 F)) [P.IsPrime] (ha : a ∈ P)
    (Q : Ideal (𝓞 E)) [Q.IsPrime] (hQ : Q.under (𝓞 F) = P) :
    Algebra.IsUnramifiedAt (𝓞 F) Q := by
  apply unramified_of_absDiscr_not_mem F E P Q hQ
  intro hN
  have hle : Ideal.span ({((NumberField.discr E).natAbs : 𝓞 F)} : Set (𝓞 F)) ≤ P :=
    (Ideal.span_singleton_le_iff_mem P).mpr hN
  have hone : (1 : 𝓞 F) ∈ P := by
    simpa only [sub_sub_cancel] using P.sub_mem ha (hle hc)
  exact Ideal.IsPrime.ne_top' ((Ideal.eq_top_iff_one P).mpr hone)

end OAI.PrimeDegreePackets

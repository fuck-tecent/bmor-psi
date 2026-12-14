import Conjectures.EmberEdisonNumberTheory.OaiCubicGramEisensteinCoordinates.Definitions
import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.CubicFirstMoment

lemma isCoprime_of_residue_isUnit {q x : Eisenstein}
    (hx : IsUnit (Ideal.Quotient.mk (modulus q) x)) : IsCoprime q x := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (Residues q)ˣ).val
  have he : Ideal.Quotient.mk (modulus q) (x*v) = Ideal.Quotient.mk (modulus q) 1 := by
    rw [map_mul,← hu,hv,map_one]
    exact u.mul_inv
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  refine ⟨-w,v,?_⟩
  linear_combination hw

end OAI.CubicFirstMoment

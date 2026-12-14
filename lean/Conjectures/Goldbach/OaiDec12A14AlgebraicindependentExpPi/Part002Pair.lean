import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part001Option

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Fields.Pair
section

/-! Algebraic independence of pairs. -/

section

namespace IntermediateField

universe u

variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E] {x y : E}

theorem ai_pair_iff :
    AlgebraicIndependent F ![x, y] ↔
      Transcendental F y ∧ Transcendental F⟮y⟯ x := by
  rw [← algebraicIndependent_equiv (finSuccEquiv 1).symm, ai_option]
  rw [algebraicIndependent_singleton_iff 0, Set.range_unique]
  rfl

end IntermediateField

end
end

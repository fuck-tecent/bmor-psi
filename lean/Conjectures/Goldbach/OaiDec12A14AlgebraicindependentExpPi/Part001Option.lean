import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Fields.Option
section

/-! Optional extra coordinate for algebraic independence. -/

noncomputable section

namespace IntermediateField

open Set

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {K : IntermediateField F E}
    {ι : Type*} {x : ι → E} {a : E}

theorem ai_option_iff :
    AlgebraicIndependent F (fun i : Option ι => i.elim a x) ↔
    AlgebraicIndependent F x ∧ Transcendental (adjoin F (range x)) a := by
  rw [AlgebraicIndependent.option_iff, transcendental_adjoin_iff]

theorem ai_option_iff' :
    AlgebraicIndependent K (fun i : Option ι => i.elim a x) ↔
    AlgebraicIndependent K x ∧ Transcendental (K.adjoinSet (range x)) a :=
  ai_option_iff

theorem ai_option {x : Option ι → E} :
    AlgebraicIndependent F x ↔ AlgebraicIndependent F (x ∘ some) ∧
    Transcendental (adjoin F (range (x ∘ some))) (x none) := by
  rw [← ai_option_iff, show (fun i : Option ι => i.elim (x none) (x ∘ some)) = x
    from funext (by rintro (_ | _) <;> rfl)]

theorem ai_option' {x : Option ι → E} :
    AlgebraicIndependent K x ↔ AlgebraicIndependent K (x ∘ some) ∧
    Transcendental (K.adjoinSet (range (x ∘ some))) (x none) :=
  ai_option

end IntermediateField

end
end

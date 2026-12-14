import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part026MarkCount
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part042HeightProperties

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.Four.Sufficiency.CurveEstimateStatement
section

/-!
# Four terms on a non-exceptional curve

`Sufficiency` is the statement needed to show **sufficiency** of removing the
curves of the two exceptional types in Theorem C, abstracting from the
embedding in the plane. Use the tuple of coordinate ratios generating
the curve function field. The hypothesis says that the geometric genus
is at least two or that the log genus `2 * g - 2 + r`, times the factor
`c`, strictly exceeds the degree. We require the values of the coordinates
to lie in `E`, but it's immaterial here if `E` does not contain a fixed
field of definition of the curve itself. Values at poles are declared
zero; such points (as well as those where a coordinate vanishes) are
absorbed in the constant.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Four

def Sufficiency : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] [IsCurve F]
    (x : Fin 4 → F), (∀ i, x i ≠ 0) →
    IntermediateField.adjoin K (Set.range x) = ⊤ →
    ∀ c : ℝ, 0 < c →
    (2 ≤ genus F ∨
     (deg (lineDiv x) : ℝ) < c * (2 * (genus F : ℝ) - 2 + (marks x).ncard)) →
    ∀ u : ℝ, 0 < u → ∃ C : ℝ,
      ∀ (P : Place F) (E : Num) [NumberField E],
        (∀ i, P.res (x i) ∈ E) →
        hgt (P.res ∘ x) ≤ c * rad E (P.res ∘ x) + C * cost u E

end OAI.NumberTheory.Vojta.Unbounded.Four

end

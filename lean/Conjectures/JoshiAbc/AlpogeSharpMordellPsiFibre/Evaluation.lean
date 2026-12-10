import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.ResidueField

namespace PsiFibre

open CategoryTheory AlgebraicGeometry

/-- A local frame in rational functions evaluates to a nonzero vector at a field point. -/
theorem evaluateFrame {E : Type} [Field E] {X : Scheme.{0}} [IsIntegral X]
    (q : Spec (.of E) ⟶ X) {ι : Type} (s : ι → X.functionField) (u : X.functionField)
    (hs : ∀ j, u * s j ∈ (algebraMap (X.presheaf.stalk (q (IsLocalRing.closedPoint E))) X.functionField).range)
    (hu : ∃ j, u * s j ≠ 0 ∧ (u * s j)⁻¹ ∈
      (algebraMap (X.presheaf.stalk (q (IsLocalRing.closedPoint E))) X.functionField).range) :
    ∃ a : ι → E, a ≠ 0 ∧ ∀ j, ∃ v : X.presheaf.stalk (q (IsLocalRing.closedPoint E)),
      algebraMap _ X.functionField v = u * s j ∧ (Scheme.stalkClosedPointTo q) v = a j := by
  classical
  choose v hv using hs
  refine ⟨fun j => Scheme.stalkClosedPointTo q (v j), ?_, fun j => ⟨v j, hv j, rfl⟩⟩
  obtain ⟨j, hn, w, hw⟩ := hu
  have hp : v j * w = 1 := by
    apply IsFractionRing.injective (X.presheaf.stalk (q (IsLocalRing.closedPoint E))) X.functionField
    rw [map_mul, hv, hw, mul_inv_cancel₀ hn, map_one]
  intro hz
  have he := congrFun hz j
  change (Scheme.stalkClosedPointTo q) (v j) = 0 at he
  have h := congrArg (fun a => (Scheme.stalkClosedPointTo q) a) hp
  simp [he] at h

end PsiFibre

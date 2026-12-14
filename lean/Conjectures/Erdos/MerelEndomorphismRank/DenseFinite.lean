import Mathlib

namespace MERLocalSeparated

open CategoryTheory AlgebraicGeometry

lemma closed_detect {Ω : Type} [Field Ω] [IsAlgClosed Ω] {X Y S : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of Ω)) [LocallyOfFiniteType p] [AlgebraicGeometry.IsReduced X]
    (f g : X ⟶ Y) (i : Y ⟶ S) [IsSeparated i] (hi : f ≫ i = g ≫ i)
    (h : ∀ c : Spec (CommRingCat.of Ω) ⟶ X, c ≫ p = 𝟙 _ → c ≫ f = c ≫ g) : f = g := by
  have : JacobsonSpace ↥X := LocallyOfFiniteType.jacobsonSpace p
  refine ext_of_fromSpecResidueField_eq f g i (closedPoints X)
    (dense_iff_closure_eq.mpr closure_closedPoints) ?_ hi
  intro x hx
  change IsClosed {x} at hx
  rw [← cancel_epi (Spec.map (residueFieldIsoBase p x hx).hom)]
  simpa only [pointOfClosedPoint, Category.assoc] using
    h (pointOfClosedPoint p x hx) (pointOfClosedPoint_comp p x hx)

end MERLocalSeparated

import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeometricOpenPoints.Statements

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry.Lang

 

lemma points_open {S T X : Scheme} (π : X ⟶ S) (U : X.Opens)
    (i : T ⟶ S) :
    Set.BijOn (· ≫ U.ι)
      {x : T ⟶ U.toScheme | x ≫ U.ι ≫ π = i}
      {x : T ⟶ X | x ≫ π = i ∧ Set.range x ⊆ U} := by
  refine ⟨?_, fun _ _ _ _ => (cancel_mono U.ι).mp, ?_⟩
  · intro x hx
    refine ⟨(Category.assoc ..).trans hx, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (x z).property
  · rintro x ⟨hx, hu⟩
    have h : Set.range x ⊆ Set.range U.ι := U.range_ι.symm ▸ hu
    exact ⟨_, by simp [hx], IsOpenImmersion.lift_fac U.ι x h⟩

 





lemma generic_is_point {S T X A M : Scheme.{0}} (π : X ⟶ S) (W : X.Opens)
    (i : T ⟶ S) (m : M ⟶ A) (generic : T ⟶ A)
    (e : pullback m generic ≅ pullback (W.ι ≫ π) i)
    (he : e.hom ≫ pullback.snd _ _ = pullback.snd _ _) (s : sectionsOf m) :
    (sectionBC s generic ≫ e.hom ≫ pullback.fst _ _ ≫ W.ι) ≫ π = i := by
  rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition,
    ← Category.assoc e.hom, he]
  exact (pullback.lift_snd_assoc ..).trans (Category.id_comp _)

end OAI.NumberTheory.Vojta.Geometry.Lang

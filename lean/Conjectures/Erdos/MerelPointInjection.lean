import Mathlib.AlgebraicGeometry.Morphisms.Flat

theorem Conjectures.Erdos.MerelPointInjection : (by
  classical
  exact
    ∀ (K L : Type) [Field K] [Field L] [Algebra K L],
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let T := AlgebraicGeometry.Spec (CommRingCat.of L)
    let i : Quiver.Hom T S := AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap K L))
    ∀ X : AlgebraicGeometry.Scheme.{0},
    Function.Injective (fun p : Quiver.Hom S X => CategoryTheory.CategoryStruct.comp i p)) := by
  intro K L _ _ _ S T i X f g h
  have hs : AlgebraicGeometry.Surjective i := by
    rw [AlgebraicGeometry.surjective_iff]
    intro y
    exact ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩
  have he : CategoryTheory.Epi i := AlgebraicGeometry.Flat.epi_of_flat_of_surjective i
  exact (CategoryTheory.cancel_epi i).mp h

import Mathlib

open CategoryTheory AlgebraicGeometry

namespace MerelPointModel

variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω]

private lemma affine_coords (R : CommRingCat.{0}) (i : CommRingCat.of K ⟶ R)
    (z : R ⟶ CommRingCat.of Ω) (hi : RingHom.FiniteType i.hom)
    (hz : i ≫ z = CommRingCat.ofHom (algebraMap K Ω)) :
    ∃ s : Finset Ω, ∀ L : IntermediateField K Ω, (s : Set Ω) ⊆ L →
      ∀ b : R, z.hom b ∈ L := by
  classical
  let : Algebra K R := i.hom.toAlgebra
  let : Algebra.FiniteType K R := hi
  let f : R →ₐ[K] Ω := { z.hom with
    commutes' := fun x => congrArg (fun h : CommRingCat.of K ⟶ CommRingCat.of Ω => h.hom x) hz }
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := K) (A := R)
  refine ⟨t.image f, ?_⟩
  intro L h b
  have le : Algebra.adjoin K (t : Set R) ≤ L.toSubalgebra.comap f :=
    Algebra.adjoin_le fun x hx => h (Finset.mem_image_of_mem f hx)
  rw [ht] at le
  exact le (show b ∈ (⊤ : Subalgebra K R) from trivial)

private lemma coords {X : Scheme.{0}} (π : X ⟶ Spec (.of K)) [LocallyOfFiniteType π]
    (x : Spec (.of Ω) ⟶ X) (hx : x ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K Ω))) :
    ∃ s : Finset Ω, ∀ L : IntermediateField K Ω, (s : Set Ω) ⊆ L →
      ∃ y : Spec (.of L) ⟶ X, y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L)) ∧
        Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫ y = x := by
  obtain ⟨R, j, hj, y, hy⟩ := Scheme.exists_Spec_apply_eq (x (IsLocalRing.closedPoint Ω))
  have hsubset : Set.range x ⊆ Set.range j := by
    rintro _ ⟨a,rfl⟩
    obtain rfl := Subsingleton.elim a (IsLocalRing.closedPoint Ω)
    exact ⟨y,hy⟩
  let u := IsOpenImmersion.lift j x hsubset
  let i := Spec.preimage (j ≫ π)
  let z := Spec.preimage u
  have hi : LocallyOfFiniteType (Spec.map i) := by
    rw [Spec.map_preimage]
    infer_instance
  have hz : i ≫ z = CommRingCat.ofHom (algebraMap K Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← Category.assoc,
      IsOpenImmersion.lift_fac, hx]
  obtain ⟨s, hs⟩ := affine_coords R i z (HasRingHomProperty.Spec_iff.mp hi) hz
  refine ⟨s, ?_⟩
  intro L h
  let g : R ⟶ CommRingCat.of L := CommRingCat.ofHom (z.hom.codRestrict L (hs L h))
  have hg : i ≫ g = CommRingCat.ofHom (algebraMap K L) := by
    ext a
    exact congrArg (fun h : CommRingCat.of K ⟶ CommRingCat.of Ω => h.hom a) hz
  have he : g ≫ CommRingCat.ofHom (algebraMap L Ω) = z := by ext; rfl
  refine ⟨Spec.map g ≫ j, ?_, ?_⟩
  · rw [Category.assoc, ← Spec.map_preimage (j ≫ π), ← Spec.map_comp, hg]
  · rw [← Category.assoc, ← Spec.map_comp, he, Spec.map_preimage, IsOpenImmersion.lift_fac]

end MerelPointModel

theorem Conjectures.Erdos.MerelFinitePointModel : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let q : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    ∀ X : O, AlgebraicGeometry.LocallyOfFiniteType X.hom →
    ∀ T : Finset (H q X),
    ∃ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L ∧ IsGalois K L ∧
      let B : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap K L)))
      ∃ v : H q B, v.left = AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K))) ∧
        ∀ x ∈ T, ∃ y : H B X, m v y = x) := by
  classical
  intro K _ _ S O H m q X hX T
  choose s hs using fun x : (q ⟶ X) =>
    MerelPointModel.coords X.hom (Ω := AlgebraicClosure K) x.left (Over.w x)
  let U := T.biUnion s
  let E := FiniteGaloisIntermediateField.adjoin K (U : Set (AlgebraicClosure K))
  let L := E.toIntermediateField
  refine ⟨L, E.finiteDimensional, E.isGalois, ?_⟩
  intro B
  let v : q ⟶ B := Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K)))) (by
    change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    rw [← Spec.map_comp]
    rfl)
  refine ⟨v, rfl, ?_⟩
  intro x hx
  obtain ⟨y, hy, he⟩ := hs x L (fun a ha =>
    FiniteGaloisIntermediateField.subset_adjoin K (U : Set (AlgebraicClosure K))
      (Finset.mem_biUnion.mpr ⟨x, hx, ha⟩))
  exact ⟨Over.homMk y hy, by ext1; exact he⟩

import Mathlib

open CategoryTheory AlgebraicGeometry

namespace FixedPoint19

open Polynomial in
lemma descend {K L : Type} [Field K] [Fintype K] [Field L] [Algebra K L]
    (x : L) (h : x ^ Fintype.card K = x) : ∃ y : K, algebraMap K L y = x := by
  let P := (X ^ Fintype.card K - X : K[X])
  have hs : P.Splits := by
    unfold P
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, Finset.card_val,
      Finset.card_univ, natDegree_X_pow_sub_X Fintype.one_lt_card]
  have h0 : P ≠ 0 := X_pow_sub_X_ne_zero Fintype.one_lt_card
  have hr : (P.map (algebraMap K L)).IsRoot x := by
    simp only [P, Polynomial.map_sub, Polynomial.map_pow, map_X, IsRoot.def, eval_sub, eval_pow,
      eval_X, sub_eq_zero, h]
  exact hs.mem_range_of_isRoot h0 hr

lemma affine {K L : Type} [Field K] [Fintype K] [Field L] [Algebra K L]
    {B : CommRingCat.{0}} (r : B ⟶ CommRingCat.of L)
    (h : r ≫ CommRingCat.ofHom (FiniteField.frobeniusAlgHom K L).toRingHom = r) :
    ∃ t : B ⟶ CommRingCat.of K, t ≫ CommRingCat.ofHom (algebraMap K L) = r := by
  have h' (z : B) : (r z : L) ^ Fintype.card K = r z :=
    congrArg (fun f : B ⟶ CommRingCat.of L => f z) h
  choose g hg using fun z => descend (K := K) (L := L) (r.hom z) (h' z)
  have hi := (algebraMap K L).injective
  let t : B →+* K :=
    { toFun := g
      map_zero' := hi (by rw [hg, map_zero, map_zero])
      map_one' := hi (by rw [hg, map_one, map_one])
      map_add' := fun a b => hi (by rw [hg, map_add, map_add, hg, hg])
      map_mul' := fun a b => hi (by rw [hg, map_mul, map_mul, hg, hg]) }
  exact ⟨CommRingCat.ofHom t, CommRingCat.hom_ext (RingHom.ext hg)⟩

lemma lift_point {K L : Type} [Field K] [Fintype K] [Field L] [Algebra K L]
    {X : Scheme.{0}} (x : Spec (CommRingCat.of L) ⟶ X)
    (h : Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom K L).toRingHom) ≫ x = x) :
    ∃ y : Spec (CommRingCat.of K) ⟶ X, Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ y = x := by
  let U := X.affineOpenCover
  let a := IsLocalRing.closedPoint L
  let i := U.idx (x a)
  have hs : Set.range x ⊆ Set.range (U.f i) := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z a]
    exact U.covers (x a)
  let p := IsOpenImmersion.lift (U.f i) x hs
  obtain ⟨r,hr⟩ := Spec.map_surjective p
  have hw : Spec.map r ≫ U.f i = x := by
    rw [hr]
    exact IsOpenImmersion.lift_fac _ _ hs
  rw [← hw, ← Spec.map_comp_assoc, cancel_mono, Spec.map_inj] at h
  obtain ⟨t, ht⟩ := affine r h
  exact ⟨Spec.map t ≫ U.f i, by rw [← Spec.map_comp_assoc,ht,hw]⟩

lemma epi {K L : Type} [Field K] [Field L] [Algebra K L] :
    Epi (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  have _ : Surjective (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
    apply (surjective_iff _).mpr
    intro y
    exact ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩
  have _ : Flat (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  exact Flat.epi_of_flat_of_surjective _

end FixedPoint19

set_option maxHeartbeats 800000 in
theorem Conjectures.Erdos.MerelFrobeniusFixed : (
by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let L := AlgebraicClosure K
    let q := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap K L)))
    let π := AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (FiniteField.frobeniusAlgHom K L).toRingHom)
    ∀ X : O, ∀ x : H q X,
      CategoryTheory.CategoryStruct.comp π x.left = x.left ↔
        ∃! y : H pt X, CategoryTheory.CategoryStruct.comp q.hom y.left = x.left
) := by
  classical
  intro K _ _ S O H m pt L q π X x
  have _ : Epi q.hom := FixedPoint19.epi (K := K) (L := L)
  constructor
  · intro h
    obtain ⟨y, hy⟩ := FixedPoint19.lift_point (K := K) (L := L) x.left h
    have he : q.hom ≫ y = x.left := hy
    have hw : y ≫ X.hom = 𝟙 S := by
      rw [← cancel_epi q.hom, ← Category.assoc, he, Over.w, Category.comp_id]
    refine ⟨Over.homMk y hw, he, ?_⟩
    intro z hz
    exact Over.OverMorphism.ext ((cancel_epi q.hom).mp (hz.trans he.symm))
  · rintro ⟨y, hy, _⟩
    have hp : π ≫ q.hom = q.hom := by
      change Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom K L).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K L)) = Spec.map (CommRingCat.ofHom (algebraMap K L))
      rw [← Spec.map_comp, Spec.map_inj]
      exact CommRingCat.hom_ext (RingHom.ext fun a => (FiniteField.frobeniusAlgHom K L).commutes a)
    rw [← hy, ← Category.assoc, hp]

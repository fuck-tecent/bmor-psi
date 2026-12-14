import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace MerelQFrob

variable {K : Type} [Field K] [Fintype K] {A B : CommRingCat.{0}}

def fm (p : Spec A ⟶ Spec (CommRingCat.of K)) : A ⟶ A :=
  let _ : Algebra K A := (Spec.preimage p).hom.toAlgebra
  CommRingCat.ofHom (FiniteField.frobeniusAlgHom K A).toRingHom

def F (p : Spec A ⟶ Spec (CommRingCat.of K)) : Spec A ⟶ Spec A :=
  Spec.map (fm p)

lemma natural (p : Spec A ⟶ Spec (CommRingCat.of K))
    (q : Spec B ⟶ Spec (CommRingCat.of K)) (x : Spec A ⟶ Spec B) :
    F p ≫ x = x ≫ F q := by
  obtain ⟨g,rfl⟩ := Spec.map_surjective x
  rw [F,F,← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  ext t
  exact (map_pow g.hom t (Fintype.card K)).symm

lemma base (p : Spec A ⟶ Spec (CommRingCat.of K)) : F p ≫ p = p := by
  have hk : fm (𝟙 (Spec (CommRingCat.of K))) = 𝟙 _ := by
    ext t
    exact FiniteField.pow_card (t : K)
  rw [natural p (𝟙 _) p,F,hk,Spec.map_id,Category.comp_id]

variable (X : Over (Spec (CommRingCat.of K)))

def act (x : Spec A ⟶ X.left) := F (x ≫ X.hom) ≫ x

lemma act_nat (f : Spec B ⟶ Spec A) (x : Spec A ⟶ X.left) :
    f ≫ act X x = act X (f ≫ x) := by
  rw [act,act,← Category.assoc,← natural ((f ≫ x) ≫ X.hom) (x ≫ X.hom) f,
    Category.assoc]

lemma build (L : Type) [Field L] :
    ∃ f : X.left ⟶ X.left, f ≫ X.hom = X.hom ∧
      ∀ x : Spec (CommRingCat.of L) ⟶ X.left, x ≫ f = act X x := by
  let U := X.left.affineOpenCover
  have h (i j : U.I₀) : pullback.fst (U.f i) (U.f j) ≫ act X (U.f i) =
      pullback.snd (U.f i) (U.f j) ≫ act X (U.f j) := by
    let V := (pullback (U.f i) (U.f j)).affineOpenCover
    refine V.openCover.hom_ext _ _ fun k => ?_
    change V.f k ≫ pullback.fst (U.f i) (U.f j) ≫ act X (U.f i) =
      V.f k ≫ pullback.snd (U.f i) (U.f j) ≫ act X (U.f j)
    rw [← Category.assoc,← Category.assoc (V.f k) (pullback.snd _ _),
      act_nat,act_nat,Category.assoc,Category.assoc,pullback.condition]
  let f := U.openCover.glueMorphisms (fun i => act X (U.f i)) h
  have e (i : U.I₀) : U.f i ≫ f = act X (U.f i) :=
    U.openCover.ι_glueMorphisms (fun i => act X (U.f i)) h i
  refine ⟨f,?_,?_⟩
  · have hw (i : U.I₀) : U.f i ≫ f ≫ X.hom = U.f i ≫ X.hom := by
      rw [← Category.assoc,e,act,Category.assoc,base]
    exact U.openCover.hom_ext _ _ hw
  · intro x
    let P : Spec (CommRingCat.of L) := Classical.choice inferInstance
    let i := U.idx (x P)
    have hs : Set.range x ⊆ Set.range (U.f i) := by
      rintro _ ⟨y,rfl⟩
      have hy : y = P := @Subsingleton.elim (PrimeSpectrum L) inferInstance _ _
      rw [hy]
      exact U.covers (x P)
    let t := IsOpenImmersion.lift (U.f i) x hs
    have et : t ≫ U.f i = x := IsOpenImmersion.lift_fac _ _ _
    calc
      x ≫ f = t ≫ U.f i ≫ f := by rw [← Category.assoc,et]
      _ = t ≫ act X (U.f i) := by rw [e]
      _ = act X x := by rw [act_nat,et]

end MerelQFrob

theorem Conjectures.Erdos.MerelFrobeniusMap : (by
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
    ∀ g : ℕ, 1 ≤ g →
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = g →
    let frob := fun F : H X X => ∀ x : H q X,
      (m x F).left = CategoryTheory.CategoryStruct.comp π x.left
    ∃ F : H X X, frob F) := by
  classical
  intro K _ _ S O H m _pt L q π _g _hg _AV X _G _hX _hd _frob
  obtain ⟨f,w,e⟩ := MerelQFrob.build X L
  refine ⟨Over.homMk f w,?_⟩
  intro x
  exact e x.left

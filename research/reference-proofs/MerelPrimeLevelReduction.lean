import Mathlib

/-!
# Two level fields for uniform torsion, Section 6.2

The inputs PrimeLevel and Geometric are desk statements, not axioms.
The first conditional proof recovers the exact three-division task.
The second obtains a common field for levels three and five with
the absolute degree bound used before Lemma 6.5.
-/

namespace MerelPrimeLevelReduction

def PrimeLevel : Prop := (
by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let q : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)),
    AlgebraicGeometry.LocallyOfFiniteType X.hom →
    (∀ (Y Z : O) (f : H Y Z) (u v : H Z X),
      m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)) →
    letI : AddCommGroup (H q X) := G q
    ∀ (p r : ℕ) [Fact (Nat.Prime p)], 1 ≤ r →
    Set.encard {x : H q X | p • x = 0} = ((p^r : ℕ) : ENat) →
    ∃ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L ∧ IsGalois K L ∧
      (Module.finrank K L ∣ ∏ j : Fin r, (p^r - p^j.val)) ∧
      let B : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap K L)))
      ∃ v : H q B, v.left = AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K))) ∧
        ∀ h : H q q, m h v = v →
          ∀ x : H q X, p • x = 0 → m h x = x
)
def Geometric : Prop := (
by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K] (g n : ℕ), 1 ≤ g → 1 ≤ n →
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = g →
    let q : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    letI : AddCommGroup (H q X) := G q
    Set.encard {x : H q X | n • x = 0} = ((n ^ (2*g) : ℕ) : ENat)
)
def ThreeField : Prop := (
by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K] (g : ℕ), 1 ≤ g →
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = g →
    let q : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    letI : AddCommGroup (H q X) := G q
    ∃ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L ∧
      Module.finrank K L ≤ ∏ j : Fin (2*g), (3^(2*g) - 3^j.val) ∧
      let B : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap K L)))
      ∃ v : H q B, v.left = AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K))) ∧
        ∀ h : H q q, m h v = v →
    ∀ x : H q X, 3 • x = 0 → m h x = x
)

theorem three_from_prime (h : PrimeLevel) (hg : Geometric) : ThreeField := by
  classical
  intro K _ _ g hgpos S O H m pt AV X G hX dim q
  let _ := G q
  have hcard := hg K g 3 hgpos (by norm_num) X G hX dim
  obtain ⟨L,hfin,_,hdiv,v,hv,hfix⟩ :=
    h K X G (by have := hX.2.1; infer_instance) hX.2.2.2 3 (2*g) (by omega) hcard
  refine ⟨L,hfin, Nat.le_of_dvd ?_ hdiv, v,hv,hfix⟩
  exact Finset.prod_pos fun j _ => Nat.sub_pos_of_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 3) j.isLt)

#print axioms three_from_prime

open CategoryTheory AlgebraicGeometry

def BothLevels : Prop := (
by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K] (g : ℕ), 1 ≤ g →
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = g →
    let q : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    letI : AddCommGroup (H q X) := G q
    let order := fun p : ℕ => ∏ j : Fin (2*g), (p^(2*g) - p^j.val)
    ∃ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L ∧
      Module.finrank ℚ L ≤ Module.finrank ℚ K * order 3 * order 5 ∧
      ∀ h : H q q,
        h.left ≫ AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K))) =
          AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K))) →
        ∀ x : H q X, 3 • x = 0 ∨ 5 • x = 0 → m h x = x
)

theorem common_level (h : PrimeLevel) (hg : Geometric) : BothLevels := by
  classical
  intro K _ _ g hgpos S O H m pt AV X G hX dim q
  let _ := G q
  intro order
  let v := fun L : IntermediateField K (AlgebraicClosure K) =>
    Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K)))
  have level (p : ℕ) [hp : Fact (Nat.Prime p)] :
      ∃ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L ∧
        Module.finrank K L ≤ order p ∧
        ∀ a : H q q, a.left ≫ v L = v L → ∀ x : H q X, p • x = 0 → m a x = x := by
    have card := hg K g p hgpos hp.out.pos X G hX dim
    obtain ⟨L,fin,_,dvd,w,hw,fix⟩ :=
      h K X G (by have := hX.2.1; infer_instance) hX.2.2.2 p (2*g) (by omega) card
    refine ⟨L,fin,Nat.le_of_dvd ?_ dvd,?_⟩
    · exact Finset.prod_pos fun j _ => Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp.out.one_lt j.isLt)
    intro a ha
    apply fix a
    ext1
    change a.left ≫ w.left = w.left
    rw [hw]
    exact ha
  obtain ⟨L,fl,dl,al⟩ := level 3
  obtain ⟨M,fm,dm,am⟩ := @level 5 ⟨by decide⟩
  let F := L ⊔ M
  refine ⟨F,by unfold F; infer_instance,?_,?_⟩
  · rw [← Module.finrank_mul_finrank ℚ K F, mul_assoc]
    exact Nat.mul_le_mul_left _ ((IntermediateField.finrank_sup_le L M).trans (Nat.mul_le_mul dl dm))
  intro a ha x hx
  have down (T : IntermediateField K (AlgebraicClosure K)) (ht : T ≤ F) :
      a.left ≫ v T = v T := by
    let i := CommRingCat.ofHom (IntermediateField.inclusion ht).toRingHom
    have hv : v T = v F ≫ Spec.map i := by
      unfold v
      rw [← Spec.map_comp]
      rfl
    rw [hv,← Category.assoc,ha]
  exact hx.elim (al a (down L le_sup_left) x) (am a (down M le_sup_right) x)

#print axioms common_level
end MerelPrimeLevelReduction

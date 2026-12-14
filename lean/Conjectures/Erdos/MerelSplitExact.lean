import Mathlib
import Conjectures.Erdos.MerelProjectorBaseChange
import Conjectures.Erdos.MerelProjectorDescent
import Conjectures.Erdos.MerelProjectorTorsion

open CategoryTheory

namespace MerelSplitLocal

lemma transfer {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (j : G →+ H) (hj : Function.Injective j) :
    Set.encard {x : G | IsOfFinAddOrder x} ≤ Set.encard {y : H | IsOfFinAddOrder y} := by
  rw [← hj.encard_image]
  apply Set.encard_le_encard
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨n,hn,h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,by rw [← map_nsmul,h,map_zero]⟩

end MerelSplitLocal

set_option maxHeartbeats 2000000 in
theorem Conjectures.Erdos.MerelSplitExact : (by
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
    let E := fun (B : O) => ∀ T : O, H T B → H T X → H T X
    let lin := fun (B : O) (f : E B) =>
      (∀ (T U : O) (u : H T U) (p : H U B) (x : H U X),
        m u (f U p x) = f T (m u p) (m u x)) ∧
      ∀ (T : O) (p : H T B) (x y : H T X),
        f T p (@Add.add _ (G T).toAdd x y) =
          @Add.add _ (G T).toAdd (f T p x) (f T p y)
    let P := fun (B : O) (n : ℕ) (f : E B) => lin B f ∧
      (∀ (T : O) (p : H T B) (x : H T X),
        letI := G T
        f T p (f T p x) = n • f T p x) ∧
      (∃ (T : O) (p : H T B) (x : H T X), letI := G T; f T p x ≠ 0) ∧
      (∃ (T : O) (p : H T B) (x : H T X), letI := G T; f T p x ≠ n • x)
    ∀ n : ℕ, 1 ≤ n →
    ∀ f : E q, P q n f →
    letI := G pt
    let N := Set.encard {x : H pt X | IsOfFinAddOrder x}
    ∃ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L ∧
      Module.finrank K L ≤ ∏ j : Fin (2*g), (3^(2*g) - 3^j.val) ∧
    let S := AlgebraicGeometry.Spec (CommRingCat.of L)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    let tors := fun (Y : O) (J : ∀ T : O, AddCommGroup (H T Y)) =>
      letI := J pt
      Set.encard {y : H pt Y | IsOfFinAddOrder y}
    ∃ (b : ℕ), 1 ≤ b ∧ b < g ∧
    ∃ (Y Z : O) (J : ∀ T : O, AddCommGroup (H T Y)) (D : ∀ T : O, AddCommGroup (H T Z)),
      AV Y J ∧ AV Z D ∧ topologicalKrullDim Y.left = b ∧
      topologicalKrullDim Z.left = (g-b : ℕ) ∧ N ≤ tors Y J * tors Z D) := by
  classical
  intro K _ _ g hg S O H m pt AV X G hX hx q E lin P n hn f hf
  obtain ⟨L,hL,hd,_,_,r,hr,_⟩ :=
    Conjectures.Erdos.MerelProjectorDescent K g hg X G hX hx n hn f hf
  have _ : NumberField L := NumberField.of_module_finite K L
  obtain ⟨W,F,hW,hw,_,_,_,e,_,_,_,_,_,hl,⟨hee,h0,hm⟩,j,hj,_⟩ :=
    Conjectures.Erdos.MerelProjectorBaseChange K g hg X G hX hx n hn L hL r hr
  obtain ⟨b,hb,hbg,Y,J,hY,hy,Z,D,hZ,hz,hc⟩ :=
    Conjectures.Erdos.MerelProjectorTorsion L g hg W F hW hw n hn e hl hee h0 hm
  let _ := G pt
  let _ := F (CategoryTheory.Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of L))))
  exact ⟨L,hL,hd,b,hb,hbg,Y,Z,J,D,hY,hZ,hy,hz,(MerelSplitLocal.transfer j hj).trans hc⟩

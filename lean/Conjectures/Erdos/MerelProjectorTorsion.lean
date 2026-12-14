import Mathlib
import Conjectures.Erdos.MerelTorsionExactImage
import Conjectures.Erdos.MerelProjectorImage
import Conjectures.Erdos.MerelProjectorTorsion.Finish
import Conjectures.Erdos.MerelProjectorTorsion.Projector

open CategoryTheory AlgebraicGeometry MerelProjNorm

set_option maxHeartbeats 2800000 in
theorem Conjectures.Erdos.MerelProjectorTorsion : (by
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
    let lin := fun {U V : O} (A : ∀ T : O, AddCommGroup (H T U))
        (B : ∀ T : O, AddCommGroup (H T V)) (h : H U V) =>
      ∀ (T : O) (x y : H T U), m (@Add.add _ (A T).toAdd x y) h =
        @Add.add _ (B T).toAdd (m x h) (m y h)
    letI : AddCommGroup (H X X) := G X
    ∀ (n : ℕ), 1 ≤ n → ∀ f : H X X, lin G G f →
    m f f = n • f → f ≠ 0 → f ≠ n • (CategoryTheory.CategoryStruct.id X : H X X) →
    let tors := fun (Y : O) (J : ∀ T : O, AddCommGroup (H T Y)) =>
      letI : AddCommGroup (H pt Y) := J pt
      Set.encard {y : H pt Y | IsOfFinAddOrder y}
    ∃ (b : ℕ), 1 ≤ b ∧ b < g ∧
    ∃ (Y : O) (J : ∀ T : O, AddCommGroup (H T Y)), AV Y J ∧
    topologicalKrullDim Y.left = b ∧
    ∃ (Z : O) (D : ∀ T : O, AddCommGroup (H T Z)), AV Z D ∧
      topologicalKrullDim Z.left = (g-b : ℕ) ∧
      tors X G ≤ tors Y J * tors Z D) := by
  classical
  intro K _ _ g hg S O H m pt AV X G hX hx lin n hn f hf he h0 hm tors
  let _ : AddCommGroup (H X X) := G X
  let p : H X X := n • (𝟙 X : H X X) - f
  obtain ⟨hf',he',h0',hm',hp⟩ := complement G hX.2.2.2 n f hf he h0 hm
  obtain ⟨b,hb,hb',Y,J,hY,hy,i,hci,hi,s,hs,hss,hsi⟩ :=
    Conjectures.Erdos.MerelProjectorImage K g hg X G hX hx n hn f hf he h0 hm
  obtain ⟨c,hc,_,Z,D,hZ,hz,j,hcj,hj,r,hr,hrs,hrj⟩ :=
    Conjectures.Erdos.MerelProjectorImage K g hg X G hX hx n hn p hf' he' h0' hm'
  have _ : IsProper X.hom := hX.1
  have _ : Smooth Y.hom := hY.2.1
  have _ : Smooth Z.hom := hZ.2.1
  have _ : AlgebraicGeometry.IsReduced Y.left := MPTLocalGeometry.reduced_scheme Y.hom
  have _ : AlgebraicGeometry.IsReduced Z.left := MPTLocalGeometry.reduced_scheme Z.hom
  obtain ⟨P,pG,pJ,pD,pr⟩ := for_diagram n G J D hX.2.2.2 hY.2.2.2 hZ.2.2.2
    i j s r hi hj hs hr hci hcj f p hsi hrj rfl he' hp
  have goodX : Good X P.G := by rw [pG]; exact hX
  have goodY : Good Y P.H := by rw [pJ]; exact hY
  have goodZ : Good Z P.D := by rw [pD]; exact hZ
  obtain ⟨W,L,hW,hw,card⟩ := finish P hn goodX goodY goodZ hg hb hc hx hy hz
  rw [pG,pJ] at card
  exact ⟨b,hb,hb',Y,J,hY,hy,W,L,hW,hw,card⟩

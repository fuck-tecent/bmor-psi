import Mathlib
import Conjectures.Erdos.MerelGeometricFiber
import Conjectures.Erdos.MerelFrobeniusMap
import Conjectures.Erdos.MerelFrobeniusSupport
import Conjectures.Erdos.MerelRosatiAnnihilator
import Conjectures.Erdos.MerelWeilPoints.MwRoots
import Conjectures.Erdos.MerelWeilPoints.MwFixed

open AlgebraicGeometry CategoryTheory

theorem Conjectures.Erdos.MerelWeilPoints : (by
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
    ∃ N : ℕ, Set.encard (Set.univ : Set (H pt X)) = (N : ENat) ∧
      (N : ℝ) ≤ (1 + Real.sqrt (Fintype.card K : ℝ))^(2*g) ∧
      ∃ α : Fin (2*g) → ℂ, (∀ j, ‖α j‖ = Real.sqrt (Fintype.card K : ℝ)) ∧
        (N : ℂ) = ∏ j, (1 - α j)) := by
  classical
  intro K _ _ S O H m pt L q π g hg AV X G hX hdim
  let _ := G X
  let _ := G q
  obtain ⟨F,hF⟩ := Conjectures.Erdos.MerelFrobeniusMap K g hg X G hX hdim
  obtain ⟨P,hP⟩ := Conjectures.Erdos.MerelFrobeniusDegree K g hg X G hX hdim F hF
  obtain ⟨Q,_,hk,hQ⟩ := Conjectures.Erdos.MerelRosatiAnnihilator K g hg X G hX hdim F hF
  have hh := Conjectures.Erdos.MerelFrobeniusSupport K g hg X G hX hdim F hF P Q hP hk
  have : GeometricallyConnected X.hom := hX.2.2.1
  have : ConnectedSpace X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := X.hom)
  let y := Classical.arbitrary (↥X.left)
  let N := ((1:ℕ) • (𝟙 X : X ⟶ X) - F).left.finrank y
  have he : P.eval 1 = (N:ℤ) := by
    simpa only [Nat.cast_one] using hP.2.2 1 (Nat.coprime_one_left _) y
  refine ⟨N, Mw.count G hX hg hdim F hF y, ?_⟩
  exact Mw.roots P (2*g) N (Real.sqrt (Fintype.card K : ℝ)) hP.1 hP.2.1 he
    (fun z hz => hQ z (hh z hz))

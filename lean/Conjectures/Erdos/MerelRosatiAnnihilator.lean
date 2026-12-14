import Mathlib
import Conjectures.Erdos.MerelRosatiAnnihilator.MrSynthesis

theorem Conjectures.Erdos.MerelRosatiAnnihilator : (by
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
    ∀ F : H X X, frob F →
    letI : AddCommGroup (H q X) := G q
    let kills := fun Q : Polynomial ℤ => ∀ x : H q X,
      (∑ i ∈ Q.support, Q.coeff i • ((fun z : H q X => m z F)^[i] x)) = 0
    ∃ Q : Polynomial ℤ, Q.Monic ∧ kills Q ∧
      ∀ z : ℂ, Polynomial.aeval z Q = 0 → ‖z‖ = Real.sqrt (Fintype.card K : ℝ)) := by
  classical
  intro K _ _ S O H m _pt L q π g hg AV X G hX hdim frob F hF
  exact MrBridge.solve G hX hg hdim F hF

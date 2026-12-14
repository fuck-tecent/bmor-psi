import Mathlib
import Conjectures.Erdos.MerelPoincareRetraction.T13

open CategoryTheory AlgebraicGeometry MerelProjNorm MerelDifferential MerelDifferential.Trace

set_option maxHeartbeats 2800000 in
theorem Conjectures.Erdos.MerelPoincareRetraction : (by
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
    ∀ (b : ℕ), 1 ≤ b → b < g →
    ∀ (Y : O) (J : ∀ T : O, AddCommGroup (H T Y)), AV Y J →
    topologicalKrullDim Y.left = b →
    ∀ i : H Y X, AlgebraicGeometry.IsClosedImmersion i.left → lin J G i →
    letI : AddCommGroup (H Y Y) := J Y
    ∃ (n : ℕ), 1 ≤ n ∧ ∃ r : H X Y, lin G J r ∧
      m i r = n • (CategoryTheory.CategoryStruct.id Y : H Y Y)) := by
  classical
  intro K _ _ g hg S O H m pt AV X G hX hx lin b hb hb' Y J hY hy i hci hi
  have _ : IsProper X.hom := hX.1
  have _ : Smooth X.hom := hX.2.1
  have _ : GeometricallyConnected X.hom := hX.2.2.1
  have _ : IsProper Y.hom := hY.1
  have _ : Smooth Y.hom := hY.2.1
  have _ : GeometricallyConnected Y.hom := hY.2.2.1
  have _ : Mono i := Over.mono_of_mono_left i
  have _ : IsIntegral X.left := integral_all G hX.2.2.2
  have _ : IsIntegral Y.left := integral_all J hY.2.2.2
  obtain ⟨u,x,hη⟩ := generic_exists (X := X)
  have _ : CharZero X.left.functionField := (RingHom.charZero_iff u.hom.injective).mp inferInstance
  have _ : Mono x.left := by
    unfold Generic at hη
    rw [hη]
    infer_instance
  obtain ⟨L,_,E,_,δ,_,a,hfin,halg,⟨P⟩⟩ :=
    frame_exists G hX.2.2.2 J hY.2.2.2 i x hη
  obtain ⟨n,hn,r,hr⟩ := P.obtain_relation hX.2.2.2 hY.2.2.2 hi halg hfin
  exact ⟨n,hn,finish G hX.2.2.2 J hY.2.2.2 hη i r n hr⟩

import Conjectures.Erdos.MerelGeometricDetection
import Conjectures.Erdos.MerelSilverbergField
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Topology.KrullDimension

theorem Conjectures.Erdos.MerelProjectorDescent : (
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
    ∃ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L ∧
      Module.finrank K L ≤ ∏ j : Fin (2*g), (3^(2*g) - 3^j.val) ∧
      let B : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap K L)))
      ∃ v : H q B, v.left = AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K))) ∧
        ∃ r : E B, P B n r ∧
          ∀ (T : O) (p : H T q) (x : H T X), r T (m p v) x = f T p x
) := by
  classical
  intro K _ _ g hg S O H m _pt AV X G hAV hdim q E lin P n _hn f hf
  obtain ⟨L, hFD, hdeg, v, hv, _, hdesc⟩ :=
    Conjectures.Erdos.MerelSilverbergField K g hg X G hAV hdim
  let B : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
    (CommRingCat.ofHom (algebraMap K L)))
  obtain ⟨r, hr, hreq⟩ := hdesc f hf.1
  have hr1 : ∀ (T U : O) (u : H T U) (p : H U B) (x : H U X),
      m u (r U p x) = r T (m u p) (m u x) := hr.1
  have hr2 : ∀ (T : O) (p : H T B) (x y : H T X),
      r T p (@Add.add _ (G T).toAdd x y) = @Add.add _ (G T).toAdd (r T p x) (r T p y) := hr.2
  let rr : E B := fun T p x => r T p (r T p x)
  let nr : E B := fun T p x =>
    letI := G T
    n • r T p x
  have hrr : lin B rr := by
    refine ⟨fun T U u p x => ?_, fun T p x y => ?_⟩
    · dsimp only [rr]
      rw [hr1, hr1]
    · dsimp only [rr]
      rw [hr2, hr2]
  have hnr : lin B nr := by
    refine ⟨fun T U u p x => ?_, fun T p x y => ?_⟩
    · dsimp only [nr]
      let _ : AddCommGroup (H T X) := G T
      let _ : AddCommGroup (H U X) := G U
      let pull : H U X →+ H T X := AddMonoidHom.mk' (fun y => m u y) (hAV.2.2.2 T U u)
      calc m u (n • r U p x) = pull (n • r U p x) := rfl
        _ = n • pull (r U p x) := map_nsmul pull n (r U p x)
        _ = n • r T (m u p) (m u x) := congrArg (fun z => n • z) (hr1 T U u p x)
    · dsimp only [nr]
      let _ : AddCommGroup (H T X) := G T
      exact (congrArg (fun z => n • z) (hr2 T p x y)).trans (smul_add n (r T p x) (r T p y))
  have hrr_eq : rr = nr :=
    Conjectures.Erdos.MerelGeometricDetection K g hg X G hAV hdim L hFD v hv rr nr hrr hnr
      (fun T p x => by
        dsimp only [rr, nr]
        rw [hreq T p x, hreq T p (f T p x)]
        exact hf.2.1 T p x)
  have hsq : ∀ (T : O) (p : H T B) (x : H T X), letI := G T; r T p (r T p x) = n • r T p x :=
    fun T p x => congrFun (congrFun (congrFun hrr_eq T) p) x
  obtain ⟨T0, p0, x0, h0⟩ := hf.2.2.1
  obtain ⟨T1, p1, x1, h1⟩ := hf.2.2.2
  refine ⟨L, hFD, hdeg, v, hv, r, ⟨hr, hsq, ?_, ?_⟩, hreq⟩
  · refine ⟨T0, m p0 v, x0, ?_⟩
    rw [hreq T0 p0 x0]
    exact h0
  · refine ⟨T1, m p1 v, x1, ?_⟩
    rw [hreq T1 p1 x1]
    exact h1

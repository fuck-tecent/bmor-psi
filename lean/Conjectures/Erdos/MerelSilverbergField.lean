import Mathlib
import Conjectures.Erdos.MerelFixedFieldDescent
import Conjectures.Erdos.MerelThreeDivisionField
import Conjectures.Erdos.MerelEndomorphismInvariance

theorem Conjectures.Erdos.MerelSilverbergField : (by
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
    ∃ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L ∧
      Module.finrank K L ≤ ∏ j : Fin (2*g), (3^(2*g) - 3^j.val) ∧
      let B : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap K L)))
      ∃ v : H q B, v.left = AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K))) ∧
        (∀ h : H q q, m h v = v →
    ∀ x : H q X, 3 • x = 0 → m h x = x) ∧
        ∀ f : E q, lin q f →
    ∃ r : E B, lin B r ∧
      ∀ (T : O) (p : H T q) (x : H T X), r T (m p v) x = f T p x) := by
  classical
  intro K _ _ g hg S O H m _pt _ X G hX hdim q E lin
  obtain ⟨L,hL,hdeg,v,hv,hstab⟩ := Conjectures.Erdos.MerelThreeDivisionField K g hg X G hX hdim
  refine ⟨L,hL,hdeg,v,hv,hstab,?_⟩
  intro f hf
  exact Conjectures.Erdos.MerelFixedFieldDescent K g hg X G hX hdim L hL v hv f hf
    (fun h hhv => Conjectures.Erdos.MerelEndomorphismInvariance K g hg X G hX hdim h (hstab h hhv) f hf)

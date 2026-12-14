import Mathlib
import Conjectures.Erdos.MerelEndomorphismRank.Action
import Conjectures.Erdos.MerelEndomorphismRank.Cancellation

open AlgebraicGeometry CategoryTheory MerelTower

set_option maxHeartbeats 4200000 in
theorem Conjectures.Erdos.MerelEndomorphismRank : (by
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
    let sub := ∃ (h : ℕ), 1 ≤ h ∧ h < g ∧
      ∃ (Y : O) (p : H Y q) (i : H Y X),
        AlgebraicGeometry.IsProper p.left ∧ AlgebraicGeometry.Smooth p.left ∧
        AlgebraicGeometry.GeometricallyConnected p.left ∧ topologicalKrullDim Y.left = h ∧
        (∀ T : O, Function.Injective (fun y : H T Y => (m y p, m y i))) ∧
        ∀ (T : O) (t : H T q),
          letI := G T
          ∃ D : AddSubgroup (H T X), ∀ x, (x ∈ D ↔ ∃ y : H T Y, m y p = t ∧ m y i = x)
    ¬ sub →
    let E := fun (B : O) => ∀ T : O, H T B → H T X → H T X
    let lin := fun (B : O) (f : E B) =>
      (∀ (T U : O) (u : H T U) (p : H U B) (x : H U X),
        m u (f U p x) = f T (m u p) (m u x)) ∧
      ∀ (T : O) (p : H T B) (x y : H T X),
        f T p (@Add.add _ (G T).toAdd x y) =
          @Add.add _ (G T).toAdd (f T p x) (f T p y)
    let independent := fun r : ℕ =>
      ∃ F : Fin r → E q, (∀ i, lin q (F i)) ∧
        ∀ c : Fin r → ℤ, (∀ (T : O) (p : H T q) (x : H T X),
          letI := G T
          (∑ i, c i • F i T p x) = 0) → ∀ i, c i = 0
    ∃ r : ℕ, 1 ≤ r ∧ r ∣ 2*g ∧ ∀ j : ℕ, (independent j ↔ j ≤ r)) := by
  classical
  intro K _ _ g hg S O H m _pt _ X G hX hx q _ hsimple _ _ _
  let _ : ∀ Y : O, AddCommGroup (H Y X) := G
  have : IsProper X.hom := hX.1
  have : Smooth X.hom := hX.2.1
  have : GeometricallyConnected X.hom := hX.2.2.1
  have hG : NaturalGroup G := hX.2.2.2
  obtain ⟨U,p,D,hD⟩ := detectable g hg X G hG hx
  let κ := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  have hκ : IsIntegralHom κ := by
    apply (IsIntegralHom.SpecMap_iff).mpr
    exact algebraMap_isIntegral_iff.mpr inferInstance
  exact classify (q := q) (G := G) hG hD (by omega)
    (Relative.cancel X G hG κ g hx hsimple)

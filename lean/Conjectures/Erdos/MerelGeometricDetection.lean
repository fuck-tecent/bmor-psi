import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem Conjectures.Erdos.MerelGeometricDetection : (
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
    ∀ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L →
      let B : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap K L)))
    ∀ v : H q B, v.left = AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K))) →
    ∀ f r : E B, lin B f → lin B r →
    (∀ (T : O) (p : H T q) (x : H T X), f T (m p v) x = r T (m p v) x) →
    f = r
) := by
  classical
  intro K _ _ g hg S O H m pt AV X G hAV hdim q E lin L hL B v hv f r hf hr heq
  funext T p x
  change f T p x = r T p x
  let W := pullback p.left v.left
  let U : O := Over.mk (pullback.fst p.left v.left ≫ T.hom)
  let a : U ⟶ T := Over.homMk (pullback.fst p.left v.left) rfl
  let b : U ⟶ q := Over.homMk (pullback.snd p.left v.left) (by
    change pullback.snd p.left v.left ≫ q.hom = pullback.fst p.left v.left ≫ T.hom
    rw [← Over.w v, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w p])
  have hab : a ≫ p = b ≫ v := by
    apply Over.OverMorphism.ext
    exact pullback.condition
  have hflat : Flat v.left := by
    rw [hv, Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have hsurj : Surjective v.left := by
    constructor
    intro y
    refine ⟨⟨⊥,Ideal.isPrime_bot⟩, ?_⟩
    have hsub : Subsingleton (PrimeSpectrum L) := inferInstance
    exact @Subsingleton.elim (PrimeSpectrum L) hsub _ _
  have hepi : Epi a.left := Flat.epi_of_flat_of_surjective (pullback.fst p.left v.left)
  apply Over.OverMorphism.ext
  apply (cancel_epi a.left).mp
  have hnatF := hf.1 U T a p x
  have hnatR := hr.1 U T a p x
  change a ≫ f T p x = f U (a ≫ p) (a ≫ x) at hnatF
  change a ≫ r T p x = r U (a ≫ p) (a ≫ x) at hnatR
  have hwhole : a ≫ f T p x = a ≫ r T p x := by
    rw [hnatF, hnatR, hab]
    exact heq U b (a ≫ x)
  exact congrArg (fun h : U ⟶ X => h.left) hwhole

import Mathlib
import Conjectures.Erdos.MerelGeometricTorsion.Degree

open CategoryTheory AlgebraicGeometry MGTLocalCompact

set_option maxHeartbeats 2000000 in
theorem Conjectures.Erdos.MerelGeometricTorsion : (by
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
    Set.encard {x : H q X | n • x = 0} = ((n ^ (2*g) : ℕ) : ENat)) := by
  classical
  intro K _ _ g n hg hn S O H m pt AV X G hX hx q
  let _ : AddCommGroup (H q X) := G q
  let _ : AddCommGroup (H X X) := G X
  let f : H X X := n • (𝟙 X : H X X)
  have hfin : IsFinite f.left := MGTLocal.finite K g n hg hn X G hX hx
  have het : Etale f.left := MGTLocal.etale K g n hg hn X G hX hx
  have hr (v : X.left) : f.left.finrank v = n^(2*g) :=
    MGTLocal.degree K g n hg hn X G hX hx v
  have act (x : H q X) : x ≫ f = n • x := by
    have h := map_nsmul (pull X G hX.2.2.2 x) n (𝟙 X : H X X)
    change x ≫ f = n • (x ≫ 𝟙 X) at h
    rwa [Category.comp_id] at h
  let raw : H q X → (q.left ⟶ X.left) := fun x => x.left
  have inj : Function.Injective raw := fun _ _ h => Over.OverMorphism.ext h
  let z : H q X := 0
  have him : raw '' {x : H q X | n • x = z} =
      {x : q.left ⟶ X.left | x ≫ f.left = z.left} := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact congrArg raw ((act v).trans hv)
    · intro h
      change x ≫ f.left = z.left at h
      have hw : x ≫ X.hom = q.hom := by
        have hw' := congrArg (fun a => a ≫ X.hom) h
        simpa only [Category.assoc,Over.w] using hw'
      let u : H q X := Over.homMk x hw
      refine ⟨u,?_,rfl⟩
      change n • u = z
      rw [← act]
      exact inj h
  change Set.encard {x : H q X | n • x = z} = _
  rw [← inj.encard_image, him]
  exact MGTLocalSections.pointCount (AlgebraicClosure K) X.left X.left f.left hfin het (n^(2*g)) hr z.left

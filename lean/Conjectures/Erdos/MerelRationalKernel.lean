import Mathlib
import Conjectures.Erdos.MerelGeometricTorsion

theorem Conjectures.Erdos.MerelRationalKernel : (by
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
    letI : AddCommGroup (H pt X) := G pt
    Set.encard {x : H pt X | n • x = 0} ≤ ((n ^ (2*g) : ℕ) : ENat)) := by
  classical
  intro K _ _ g n hg hn S O H m pt AV X G hX hdim
  let q : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
    (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
  let _ : AddCommGroup (H pt X) := G pt
  let _ : AddCommGroup (H q X) := G q
  have hgeo : Set.encard {x : H q X | n • x = 0} = ((n ^ (2*g) : ℕ) : ENat) :=
    Conjectures.Erdos.MerelGeometricTorsion K g n hg hn X G hX hdim
  let T := AlgebraicGeometry.Spec (CommRingCat.of (AlgebraicClosure K))
  let i : Quiver.Hom T S := AlgebraicGeometry.Spec.map
    (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  have _ : AlgebraicGeometry.Surjective i := by
    apply (AlgebraicGeometry.surjective_iff i).mpr
    intro y
    exact ⟨Classical.arbitrary T, Subsingleton.elim _ _⟩
  have _ : CategoryTheory.Epi i := AlgebraicGeometry.Flat.epi_of_flat_of_surjective i
  let e : H q pt := CategoryTheory.Over.homMk q.hom (CategoryTheory.Category.comp_id _)
  let pull : H pt X →+ H q X :=
    AddMonoidHom.mk' (fun z => m e z) (hX.2.2.2 q pt e)
  have hinj : Function.Injective pull := by
    intro a b h
    apply CategoryTheory.Over.OverMorphism.ext
    exact (CategoryTheory.cancel_epi i).mp (congrArg (fun t : H q X => t.left) h)
  have hmap : Set.MapsTo pull {x : H pt X | n • x = 0} {x : H q X | n • x = 0} := by
    intro x hx
    change n • x = 0 at hx
    change n • pull x = 0
    rw [← map_nsmul, hx, map_zero]
  exact (Set.encard_le_encard_of_injOn hmap hinj.injOn).trans_eq hgeo

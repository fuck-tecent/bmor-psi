import Conjectures.Erdos.MerelMulEtale
import Conjectures.Erdos.MerelMulFinite
import Conjectures.Erdos.MerelGeometricFiber

/-!
# Counting geometric torsion using a finite étale fiber

These propositions reproduce the five desk signatures verbatim. The
degree computation is an input. In particular the argument never uses
the size of the kernel to prove the rank of multiplication.
-/

namespace MerelKernelFiber

def FiniteMul : Prop := (
by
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
    letI : AddCommGroup (H X X) := G X
    let f : H X X := n • (CategoryTheory.CategoryStruct.id X : H X X)
    AlgebraicGeometry.IsFinite f.left
)

def EtaleMul : Prop := (
by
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
    letI : AddCommGroup (H X X) := G X
    let f : H X X := n • (CategoryTheory.CategoryStruct.id X : H X X)
    AlgebraicGeometry.Etale f.left
)

def Degree : Prop := (
by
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
    letI : AddCommGroup (H X X) := G X
    let f : H X X := n • (CategoryTheory.CategoryStruct.id X : H X X)
    ∀ y : X.left, AlgebraicGeometry.Scheme.Hom.finrank f.left y = n^(2*g)
)

def RankAtOnePoint : Prop := (
by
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
    letI : AddCommGroup (H X X) := G X
    let f : H X X := n • (CategoryTheory.CategoryStruct.id X : H X X)
    ∃ y : X.left, AlgebraicGeometry.Scheme.Hom.finrank f.left y = n^(2*g)
)

def Fiber : Prop := (
by
  classical
  exact
    ∀ (F : Type) [Field F] [IsAlgClosed F],
    let T := AlgebraicGeometry.Spec (CommRingCat.of F)
    ∀ (X Y : AlgebraicGeometry.Scheme.{0}) (f : Quiver.Hom X Y),
    AlgebraicGeometry.IsFinite f → AlgebraicGeometry.Etale f →
    ∀ d : ℕ, (∀ y : Y, AlgebraicGeometry.Scheme.Hom.finrank f y = d) →
    ∀ p : Quiver.Hom T Y,
    Set.encard {x : Quiver.Hom T X | CategoryTheory.CategoryStruct.comp x f = p} = (d : ENat)
)

def Geometric : Prop := (
by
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
    Set.encard {x : H q X | n • x = 0} = ((n ^ (2*g) : ℕ) : ENat)
)

open CategoryTheory AlgebraicGeometry

theorem degree_of_one_point (hf : FiniteMul) (he : EtaleMul)
    (h : RankAtOnePoint) : Degree := by
  classical
  intro K _ _ g n hg hn S O H m pt AV X G hX hx
  let : AddCommGroup (H X X) := G X
  let f : H X X := n • (𝟙 X : H X X)
  have : IsFinite f.left := hf K g n hg hn X G hX hx
  have : Etale f.left := he K g n hg hn X G hX hx
  have : GeometricallyConnected X.hom := hX.2.2.1
  have : ConnectedSpace X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := X.hom)
  obtain ⟨z,hz⟩ := h K g n hg hn X G hX hx
  change ∀ y : X.left, Scheme.Hom.finrank f.left y = n^(2*g)
  intro y
  exact (f.left.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace y z).trans hz

#print axioms degree_of_one_point

theorem geometric_of_degree (hf : FiniteMul) (he : EtaleMul) (hd : Degree)
    (hc : Fiber) : Geometric := by
  classical
  intro K _ _ g n hg hn S O H m pt AV X G hX hx q
  let : AddCommGroup (H X X) := G X
  let : AddCommGroup (H q X) := G q
  let f : H X X := n • (𝟙 X : H X X)
  have hfin : IsFinite f.left := hf K g n hg hn X G hX hx
  have het : Etale f.left := he K g n hg hn X G hX hx
  have hdeg : ∀ y : X.left, Scheme.Hom.finrank f.left y = n^(2*g) :=
    hd K g n hg hn X G hX hx
  have act (x : H q X) : x ≫ f = n • x := by
    let e : H X X →+ H q X := AddMonoidHom.mk' (fun u => x ≫ u) (hX.2.2.2 q X x)
    change e (n • (𝟙 X : H X X)) = _
    rw [map_nsmul]
    change n • (x ≫ 𝟙 X) = _
    rw [Category.comp_id]
  let z : H q X := 0
  let A := {x : H q X | n • x = 0}
  let B := {x : q.left ⟶ X.left | x ≫ f.left = z.left}
  have lift (x : B) : x.val ≫ X.hom = q.hom := by
    have h : x.val ≫ f.left = z.left := x.property
    calc
      _ = x.val ≫ f.left ≫ X.hom := by rw [Over.w]
      _ = _ := by rw [← Category.assoc, h, Over.w]
  let equiv : A ≃ B :=
    { toFun := fun x => ⟨x.val.left, by
        have h : x.val ≫ f = z := (act x.val).trans x.property
        exact congrArg (fun u : H q X => u.left) h⟩
      invFun := fun x => ⟨Over.homMk x.val (lift x), by
        change n • (Over.homMk x.val (lift x) : H q X) = z
        rw [← act]
        apply Over.OverMorphism.ext
        exact x.property⟩
      left_inv := fun x => by apply Subtype.ext; apply Over.OverMorphism.ext; rfl
      right_inv := fun x => by apply Subtype.ext; rfl }
  exact (Set.encard_congr equiv).trans
    (hc (AlgebraicClosure K) X.left X.left f.left hfin het (n^(2*g)) hdeg z.left)

#print axioms geometric_of_degree
end MerelKernelFiber

open MerelKernelFiber

theorem MerelKernelFiber.from_rank (hd : Degree) : Geometric :=
  geometric_of_degree Conjectures.Erdos.MerelMulFinite
    Conjectures.Erdos.MerelMulEtale hd Conjectures.Erdos.MerelGeometricFiber

theorem MerelKernelFiber.from_one_point (h : RankAtOnePoint) : Geometric :=
  from_rank (degree_of_one_point Conjectures.Erdos.MerelMulFinite
    Conjectures.Erdos.MerelMulEtale h)

#print axioms MerelKernelFiber.from_rank
#print axioms MerelKernelFiber.from_one_point

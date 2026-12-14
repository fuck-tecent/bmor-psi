import MerelKernelFiber
import MerelPrimeLevelReduction
import Conjectures.Erdos.MerelPointInjection
import Conjectures.Erdos.MerelPrimeLevel

/-! The sole remaining rank hypothesis is at one point for each prime.
Compile the two sibling reference modules first. They are outside trusted imports. -/
namespace MerelPrimeRank
open CategoryTheory AlgebraicGeometry MerelKernelFiber

def PrimeRank : Prop := (
by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K] (g n : ℕ), 1 ≤ g → Nat.Prime n →
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let _pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = g →
    letI : AddCommGroup (H X X) := G X
    let f : H X X := n • (CategoryTheory.CategoryStruct.id X : H X X)
    ∃ y : X.left, AlgebraicGeometry.Scheme.Hom.finrank f.left y = n^(2*g)
)


theorem count_all {A : Type} [AddCommGroup A] (r : ℕ)
    (hp : ∀ p : ℕ, Nat.Prime p → ∀ z : A,
      {x : A | p • x = z}.encard = ((p^r : ℕ) : ENat)) (n : ℕ) (hn : 1 ≤ n) (z : A) :
    {x : A | n • x = z}.encard = ((n^r : ℕ) : ENat) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · simp [h1]
    obtain ⟨p,pr,hpn⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨m,rfl⟩ := hpn
    have hm : 0 < m := Nat.pos_of_ne_zero (by intro hm; simp [hm] at hn)
    let T := {y : A | m • y = z}
    let F := fun y : A => {x : A | p • x = y}
    have ht : T.encard = ((m^r : ℕ) : ENat) :=
      ih m (by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right pr.one_lt hm) hm
    have ft := Set.finite_of_encard_eq_coe ht
    have dis : T.PairwiseDisjoint F := by
      intro a _ b _ hab
      exact Set.disjoint_left.mpr fun x (ha : p • x = a) (hb : p • x = b) =>
        hab (ha.symm.trans hb)
    have eq : {x : A | (p*m) • x = z} = ⋃ y ∈ T, F y := by
      ext x
      simp [T,F,mul_comm p m,mul_smul]
    rw [eq,ft.encard_biUnion dis, finsum_mem_eq_finite_toFinset_sum _ ft]
    simp only [F,hp p pr, Finset.sum_const, nsmul_eq_mul, ← ft.encard_eq_coe_toFinset_card,
      ht, mul_pow, Nat.cast_mul, mul_comm]


theorem fibers_at_rank : (
by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K] (g n : ℕ), 1 ≤ g → 1 ≤ n →
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let _pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = g →
    let q : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    letI : AddCommGroup (H q X) := G q
    letI : AddCommGroup (H X X) := G X
    let f : H X X := n • (CategoryTheory.CategoryStruct.id X : H X X)
    ∀ y : X.left, ∀ z : H q X,
      Set.encard {x : H q X | n • x = z} = ((Scheme.Hom.finrank f.left y) : ENat)
) := by
  classical
  intro K _ _ g n hg hn S O H m pt AV X G hX hx q
  let : AddCommGroup (H X X) := G X
  let : AddCommGroup (H q X) := G q
  let f : H X X := n • (𝟙 X : H X X)
  change ∀ y : X.left, ∀ z : H q X, _ = ((Scheme.Hom.finrank f.left y) : ENat)
  intro y z
  have hfin : IsFinite f.left := Conjectures.Erdos.MerelMulFinite K g n hg hn X G hX hx
  have het : Etale f.left := Conjectures.Erdos.MerelMulEtale K g n hg hn X G hX hx
  have : GeometricallyConnected X.hom := hX.2.2.1
  have : ConnectedSpace X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := X.hom)
  have hdeg : ∀ a : X.left, Scheme.Hom.finrank f.left a = Scheme.Hom.finrank f.left y :=
    fun a => f.left.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace a y
  have act (x : H q X) : x ≫ f = n • x := by
    let e : H X X →+ H q X := AddMonoidHom.mk' (fun u => x ≫ u) (hX.2.2.2 q X x)
    change e (n • (𝟙 X : H X X)) = _
    rw [map_nsmul]
    change n • (x ≫ 𝟙 X) = _
    rw [Category.comp_id]
  let A := {x : H q X | n • x = z}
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
    (Conjectures.Erdos.MerelGeometricFiber (AlgebraicClosure K) X.left X.left f.left hfin het _ hdeg z.left)


theorem geometric (h : PrimeRank) : MerelKernelFiber.Geometric := by
  classical
  intro K _ _ g n hg hn S O H m pt AV X G hX hx q
  let : AddCommGroup (H q X) := G q
  apply count_all (A := H q X) (2*g) _ n hn (0 : H q X)
  intro p hp z
  obtain ⟨y,hy⟩ := h K g p hg hp X G hX hx
  exact (fibers_at_rank K g p hg hp.pos X G hX hx y z).trans (congrArg Nat.cast hy)

theorem degree (h : PrimeRank) : Degree := by
  classical
  intro K _ _ g n hg hn S O H m pt AV X G hX hx
  let q : O := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
  let : AddCommGroup (H q X) := G q
  let : AddCommGroup (H X X) := G X
  change ∀ y : X.left, Scheme.Hom.finrank (n • (𝟙 X : H X X)).left y = n^(2*g)
  intro y
  have e := (fibers_at_rank K g n hg hn X G hX hx y (0 : H q X)).symm.trans
    (geometric h K g n hg hn X G hX hx)
  exact Nat.cast_injective (R := ENat) e

theorem three (h : PrimeRank) : MerelPrimeLevelReduction.ThreeField :=
  MerelPrimeLevelReduction.three_from_prime Conjectures.Erdos.MerelPrimeLevel (geometric h)

theorem both (h : PrimeRank) : MerelPrimeLevelReduction.BothLevels :=
  MerelPrimeLevelReduction.common_level Conjectures.Erdos.MerelPrimeLevel (geometric h)


theorem rational (h : PrimeRank) : (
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
    letI : AddCommGroup (H pt X) := G pt
    Set.encard {x : H pt X | n • x = 0} ≤ ((n ^ (2*g) : ℕ) : ENat)
) := by
  classical
  intro K _ _ g n hg hn S O H m pt AV X G hX hx
  let q : O := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
  let : AddCommGroup (H q X) := G q
  let : AddCommGroup (H pt X) := G pt
  let j : H q pt := Over.homMk q.hom (Category.comp_id _)
  let e : H pt X →+ H q X := AddMonoidHom.mk' (fun u => j ≫ u) (hX.2.2.2 q pt j)
  have hinj : Function.Injective e := by
    intro x y hxy
    apply Over.OverMorphism.ext
    apply Conjectures.Erdos.MerelPointInjection K (AlgebraicClosure K) X.left
    exact congrArg (fun u : H q X => u.left) hxy
  apply le_of_le_of_eq _ (geometric h K g n hg hn X G hX hx)
  apply Set.encard_le_encard_of_injOn (f := e) _ hinj.injOn
  intro x hzero
  change n • e x = 0
  rw [← map_nsmul, show n • x = 0 from hzero, map_zero]

#print axioms rational
#print axioms degree
#print axioms geometric
#print axioms three
#print axioms both
end MerelPrimeRank

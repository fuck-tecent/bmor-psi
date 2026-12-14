import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book013LocalField

-- GaloisCohomology.ProfiniteIntegers.TopologicalGeneration
section
namespace ClassFormation

open Set
open scoped Topology Pointwise

universe u v

section

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def TopologicallyGenerates (X : Set G) : Prop :=
  (Subgroup.closure X).topologicalClosure = ⊤

theorem topologicallyGenerates_iff_dense {X : Set G} :
    TopologicallyGenerates (G := G) X ↔
      Dense ((Subgroup.closure X : Subgroup G) : Set G) := by
  rw [TopologicallyGenerates, SetLike.ext'_iff, Subgroup.topologicalClosure_coe,
    Subgroup.coe_top, dense_iff_closure_eq]

def closedSubgroupGenerated (X : Set G) : ClosedSubgroup G where
  toSubgroup := (Subgroup.closure X).topologicalClosure
  isClosed' := Subgroup.isClosed_topologicalClosure _

def closedSubgroupGeneratedMap {A : Type v} (φ : A → G) :
    A → (closedSubgroupGenerated (G := G) (Set.range φ) : Subgroup G) :=
  fun a =>
    ⟨φ a, Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure ⟨a, rfl⟩)⟩

theorem closedSubgroupGeneratedMap_topologicallyGenerates {A : Type v}
    (φ : A → G) :
    TopologicallyGenerates
      (G := (closedSubgroupGenerated (G := G) (Set.range φ) : Subgroup G))
      (Set.range (closedSubgroupGeneratedMap (G := G) φ)) := by
  let K : ClosedSubgroup G := closedSubgroupGenerated (G := G) (Set.range φ)
  let φK : A → (K : Subgroup G) := closedSubgroupGeneratedMap (G := G) φ
  let L : Subgroup (K : Subgroup G) := Subgroup.closure (Set.range φK)
  have hmap :
      Subgroup.map (K : Subgroup G).subtype L =
        Subgroup.closure (Set.range φ) := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      rintro y ⟨a, rfl⟩
      exact Subgroup.subset_closure ⟨a, rfl⟩
    · rw [Subgroup.closure_le]
      rintro y ⟨a, rfl⟩
      change φ a ∈ Subgroup.map (K : Subgroup G).subtype L
      exact ⟨φK a, Subgroup.subset_closure ⟨a, rfl⟩, rfl⟩
  have himage :
      ((Subtype.val : ↥(K : Subgroup G) → G) ''
          ((L : Subgroup ↥(K : Subgroup G)) : Set ↥(K : Subgroup G))) =
        ((Subgroup.map (K : Subgroup G).subtype L : Subgroup G) : Set G) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, hzy⟩
      exact ⟨z, hz, hzy⟩
  rw [topologicallyGenerates_iff_dense, dense_iff_closure_eq]
  ext y
  constructor
  · intro _
    simp only [mem_univ]
  · intro _
    change y ∈ closure ((L : Subgroup K) : Set K)
    rw [closure_subtype]
    change (y : G) ∈
      closure
        (((Subtype.val : ↥(K : Subgroup G) → G) ''
          ((L : Subgroup ↥(K : Subgroup G)) : Set ↥(K : Subgroup G))))
    rw [himage, hmap]
    change (y : G) ∈
      ((Subgroup.closure (Set.range φ)).topologicalClosure : Set G)
    exact y.2

theorem map_mem_closedSubgroupGenerated_image
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : G →ₜ* H) {X : Set G} {y : G}
    (hy : y ∈ (closedSubgroupGenerated (G := G) X : Subgroup G)) :
    φ y ∈ (closedSubgroupGenerated (G := H) (φ '' X) : Subgroup H) := by
  let K : Subgroup G :=
    (closedSubgroupGenerated (G := H) (φ '' X) : Subgroup H).comap
      (φ : G →* H)
  have hX : X ⊆ K := by
    intro x hx
    exact Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure ⟨x, hx, rfl⟩)
  have hKclosed : IsClosed (K : Set G) := by
    change IsClosed {x : G | φ x ∈
      (closedSubgroupGenerated (G := H) (φ '' X) : Subgroup H)}
    exact (closedSubgroupGenerated (G := H) (φ '' X)).isClosed'.preimage
      φ.continuous
  exact
    (Subgroup.topologicalClosure_minimal _
      ((Subgroup.closure_le (K := K)).2 hX) hKclosed) hy

theorem map_mem_closedSubgroupGenerated_singleton
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : G →ₜ* H) (x : G) {y : G}
    (hy : y ∈
      (closedSubgroupGenerated (G := G) ({x} : Set G) : Subgroup G)) :
    φ y ∈
      (closedSubgroupGenerated (G := H) ({φ x} : Set H) : Subgroup H) := by
  simpa using
    (map_mem_closedSubgroupGenerated_image (G := G) (H := H) φ
      (X := ({x} : Set G)) hy)

theorem topologicallyGenerates_singleton_of_denseRange_mint
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : Multiplicative ℤ →* H) (hf : DenseRange f) :
    TopologicallyGenerates
      (G := H) ({f (Multiplicative.ofAdd 1)} : Set H) := by
  let g : H := f (Multiplicative.ofAdd 1)
  have hsubset :
      Set.range f ⊆
        (((Subgroup.closure ({g} : Set H)).topologicalClosure : Subgroup H) :
          Set H) := by
    intro y hy
    rcases hy with ⟨n, rfl⟩
    have hz : f n ∈ Subgroup.zpowers g := by
      have hEq : f n = g ^ n.toAdd := by
        simpa [g] using (MonoidHom.apply_mint (f := f) (n := n))
      rw [hEq]
      exact (Subgroup.zpowers g).zpow_mem (Subgroup.mem_zpowers g) n.toAdd
    exact Subgroup.le_topologicalClosure _
      (by simpa [g, Subgroup.zpowers_eq_closure] using hz)
  have hclosure :
      closure (Set.range f) ⊆
        (((Subgroup.closure ({g} : Set H)).topologicalClosure : Subgroup H) :
          Set H) :=
    closure_minimal hsubset (Subgroup.isClosed_topologicalClosure _)
  rw [TopologicallyGenerates]
  apply top_unique
  intro x _hx
  have hx' : x ∈ closure (Set.range f) := by
    rw [hf.closure_range]
    simp only [mem_univ]
  exact hclosure hx'

theorem topologicallyGenerates_image_of_continuousSurjective
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G →* H) (hf : Continuous f) (hfsurj : Function.Surjective f)
    {X : Set G} (hX : TopologicallyGenerates (G := G) X) :
    TopologicallyGenerates (G := H) (f '' X) := by
  have hmap :
      (Subgroup.closure X).map f = Subgroup.closure (f '' X) := by
    simpa using MonoidHom.map_closure f X
  have htop :
      ((Subgroup.closure X).map f).topologicalClosure = ⊤ := by
    exact DenseRange.topologicalClosure_map_subgroup
      (f := f) (hf := hf) (hf' := hfsurj.denseRange)
      (by simpa [TopologicallyGenerates] using hX)
  rw [TopologicallyGenerates, ← hmap]
  exact htop

theorem topologicallyGenerates_quotient_image
    (N : Subgroup G) [N.Normal]
    {X : Set G} (hX : TopologicallyGenerates (G := G) X) :
    TopologicallyGenerates
      (G := G ⧸ N) ((QuotientGroup.mk' N) '' X) :=
  topologicallyGenerates_image_of_continuousSurjective
    (G := G) (H := G ⧸ N) (QuotientGroup.mk' N)
    continuous_quotient_mk' (QuotientGroup.mk'_surjective N) hX

end

end ClassFormation
end


-- GaloisCohomology.ProfiniteIntegers.ProfiniteIntegerCore
section
namespace ClassFormation

open scoped Topology

structure ZHatIndex where
  modulus : ℕ
  positive : 0 < modulus

instance (i : ZHatIndex) : NeZero i.modulus :=
  ⟨Nat.ne_of_gt i.positive⟩

def zHatIndex (n : ℕ) (hn : 0 < n) : ZHatIndex :=
  ⟨n, hn⟩

abbrev ZHatAmbient : Type 0 :=
  ∀ i : ZHatIndex, ZMod i.modulus

def zHatDiagonal : ℤ →+* ZHatAmbient where
  toFun a i := (a : ZMod i.modulus)
  map_zero' := by
    funext i
    exact Int.cast_zero
  map_one' := by
    funext i
    exact Int.cast_one
  map_add' a b := by
    funext i
    exact Int.cast_add a b
  map_mul' a b := by
    funext i
    exact Int.cast_mul a b

def zHatIntegerSubring : Subring ZHatAmbient :=
  zHatDiagonal.range

abbrev ZHatClosureModel : Type 0 :=
  zHatIntegerSubring.topologicalClosure

def ZHat : Type 0 :=
  ZHatClosureModel

instance : CommRing ZHat := by
  change CommRing ZHatClosureModel
  infer_instance

instance : TopologicalSpace ZHat := by
  change TopologicalSpace ZHatClosureModel
  infer_instance

instance : IsTopologicalRing ZHat := by
  change IsTopologicalRing ZHatClosureModel
  infer_instance

instance : T2Space ZHat := by
  change T2Space ZHatClosureModel
  infer_instance

instance : TotallyDisconnectedSpace ZHat := by
  change TotallyDisconnectedSpace ZHatClosureModel
  infer_instance

instance : CompactSpace ZHat :=
  Topology.IsClosedEmbedding.compactSpace
    (Subring.isClosed_topologicalClosure zHatIntegerSubring).isClosedEmbedding_subtypeVal

def zHatProfiniteAddGrp : ProfiniteAddGrp :=
  ProfiniteAddGrp.of ZHat

instance : TotallyDisconnectedSpace (Multiplicative ZHat) := by
  change TotallyDisconnectedSpace ZHat
  infer_instance

def zHatMulProfiniteGrp : ProfiniteGrp :=
  ProfiniteGrp.of (Multiplicative ZHat)

def zHatReduction (n : ℕ) (hn : 0 < n) :
    ContinuousAddMonoidHom ZHat (ZMod n) where
  toFun x := (show ZHatClosureModel from x).1 (zHatIndex n hn)
  map_zero' := rfl
  map_add' _ _ := rfl
  continuous_toFun := by
    change Continuous
      (fun x : ZHatClosureModel => x.1 (zHatIndex n hn))
    exact (continuous_apply (zHatIndex n hn)).comp continuous_subtype_val

@[simp] theorem zHatReduction_intCast (n : ℕ) (hn : 0 < n) (a : ℤ) :
    zHatReduction n hn (a : ZHat) = (a : ZMod n) :=
  rfl

@[simp] theorem zHatReduction_one (n : ℕ) (hn : 0 < n) :
    zHatReduction n hn (1 : ZHat) = 1 := by
  simpa only [Int.cast_one] using zHatReduction_intCast n hn 1

namespace ZHat

theorem ext {x y : ZHat}
    (h : ∀ n (hn : 0 < n), zHatReduction n hn x = zHatReduction n hn y) :
    x = y := by
  apply Subtype.ext
  funext i
  rcases i with ⟨n, hn⟩
  exact h n hn

end ZHat

theorem zHatReduction_transition {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hmn : m ∣ n) (x : ZHat) :
    ZMod.castHom hmn (ZMod m) (zHatReduction n hn x) =
      zHatReduction m hm x := by
  let f : ZHatAmbient → ZMod m :=
    fun z => ZMod.castHom hmn (ZMod m) (z (zHatIndex n hn))
  let g : ZHatAmbient → ZMod m :=
    fun z => z (zHatIndex m hm)
  have hfg : Set.EqOn f g (zHatIntegerSubring : Set ZHatAmbient) := by
    rintro _ ⟨a, rfl⟩
    exact map_intCast (ZMod.castHom hmn (ZMod m)) a
  have hf : Continuous f :=
    continuous_of_discreteTopology.comp (continuous_apply (zHatIndex n hn))
  have hg : Continuous g :=
    continuous_apply (zHatIndex m hm)
  exact hfg.closure hf hg x.property

theorem denseRange_intCast_zHat :
    DenseRange (Int.castRingHom ZHat) := by
  have hinclusion : DenseRange
      (Set.inclusion (Subring.le_topologicalClosure zHatIntegerSubring)) := by
    apply (denseRange_inclusion_iff
      (Subring.le_topologicalClosure zHatIntegerSubring)).2
    change closure (zHatIntegerSubring : Set ZHatAmbient) ⊆
      closure (zHatIntegerSubring : Set ZHatAmbient)
    exact Set.Subset.rfl
  have hdiagonal : DenseRange zHatDiagonal.rangeRestrict :=
    zHatDiagonal.rangeRestrict_surjective.denseRange
  have hcomp : DenseRange
      (Set.inclusion (Subring.le_topologicalClosure zHatIntegerSubring) ∘
        zHatDiagonal.rangeRestrict) :=
    hinclusion.comp hdiagonal
      (continuous_inclusion
        (Subring.le_topologicalClosure zHatIntegerSubring))
  have heq :
      Set.inclusion (Subring.le_topologicalClosure zHatIntegerSubring) ∘
          zHatDiagonal.rangeRestrict =
        (fun a : ℤ => Int.castRingHom ZHat a) := by
    funext a
    apply Subtype.ext
    funext i
    rfl
  rw [heq] at hcomp
  exact hcomp

theorem zHatOne_topologicallyGenerates :
    TopologicallyGenerates
      (G := Multiplicative ZHat)
      ({Multiplicative.ofAdd (1 : ZHat)} : Set (Multiplicative ZHat)) := by
  let f : Multiplicative ℤ →* Multiplicative ZHat :=
    AddMonoidHom.toMultiplicative (Int.castRingHom ZHat).toAddMonoidHom
  have hf : DenseRange f := by
    have hOfAdd :
        DenseRange (Multiplicative.ofAdd : ZHat → Multiplicative ZHat) :=
      (show Function.Surjective
          (Multiplicative.ofAdd : ZHat → Multiplicative ZHat) from
        fun x => ⟨Multiplicative.toAdd x, rfl⟩).denseRange
    have hCast :
        DenseRange
          (Multiplicative.ofAdd ∘ fun a : ℤ => (a : ZHat)) :=
      hOfAdd.comp denseRange_intCast_zHat continuous_id
    have hToAdd :
        DenseRange (Multiplicative.toAdd : Multiplicative ℤ → ℤ) :=
      (show Function.Surjective
          (Multiplicative.toAdd : Multiplicative ℤ → ℤ) from
        fun a => ⟨Multiplicative.ofAdd a, rfl⟩).denseRange
    simpa [f, Function.comp_def] using
      hCast.comp hToAdd continuous_of_discreteTopology
  simpa [f] using
    (topologicallyGenerates_singleton_of_denseRange_mint f hf)

end ClassFormation
end


-- GaloisCohomology.ProfiniteIntegers.ProfiniteInteger
section
namespace ClassFormation

noncomputable section

theorem proCIntegerOne_pow_nat_injective :
    Function.Injective (fun n : ℕ =>
      (Multiplicative.ofAdd (1 : ZHat)) ^ n) := by
  intro a b hab
  let m := a + b + 1
  have hm : 0 < m := by simp [m]
  have ha : a < m := by omega
  have hb : b < m := by omega
  have habAdd := congrArg Multiplicative.toAdd hab
  have habAdd' : a • (1 : ZHat) = b • (1 : ZHat) := by
    simpa using habAdd
  have habRed := congrArg (fun z : ZHat => zHatReduction m hm z) habAdd'
  have hredOne : zHatReduction m hm (1 : ZHat) = 1 :=
    rfl
  change zHatReduction m hm (a • (1 : ZHat)) =
      zHatReduction m hm (b • (1 : ZHat)) at habRed
  rw [map_nsmul, map_nsmul, hredOne] at habRed
  have hval := congrArg ZMod.val habRed
  simpa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using hval

def zHatMulNat (n : ℕ) : ContinuousAddMonoidHom ZHat ZHat where
  toFun := fun x => n • x
  map_zero' := nsmul_zero n
  map_add' := fun x y => nsmul_add x y n
  continuous_toFun := continuous_nsmul n

@[simp]
theorem zHatMulNat_apply (n : ℕ) (x : ZHat) :
    zHatMulNat n x = n • x :=
  rfl

private theorem zmod_cast_eq_of_nsmul_eq
    {n m : ℕ} (hn : 0 < n) {a b : ZMod (n * m)}
    (h : n • a = n • b) :
    ZMod.castHom (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) (ZMod m) a =
      ZMod.castHom (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) (ZMod m) b := by
  rcases ZMod.intCast_surjective a with ⟨a, rfl⟩
  rcases ZMod.intCast_surjective b with ⟨b, rfl⟩
  rw [ZMod.castHom_apply, ZMod.castHom_apply]
  rw [ZMod.cast_intCast
      (R := ZMod m) (n := n * m) (m := m)
      (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) a,
    ZMod.cast_intCast
      (R := ZMod m) (n := n * m) (m := m)
      (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) b]
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hzero : (n • ((a - b : ℤ) : ZMod (n * m))) = 0 := by
    rw [Int.cast_sub, nsmul_sub, h, sub_self]
  have hdiv : ((n * m : ℕ) : ℤ) ∣ (n : ℤ) * (a - b) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [nsmul_eq_mul, Int.cast_natCast, Int.cast_mul] using hzero
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  apply (mul_dvd_mul_iff_left hn0).mp
  simpa [Nat.cast_mul] using hdiv

theorem zHatMulNat_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (zHatMulNat n) := by
  intro x y hxy
  apply ZHat.ext
  intro m hm
  have hnm : 0 < n * m := Nat.mul_pos hn hm
  have hdiv : m ∣ n * m := ⟨n, by simp [Nat.mul_comm]⟩
  have hj : n • zHatReduction (n * m) hnm x =
      n • zHatReduction (n * m) hnm y := by
    simpa only [zHatMulNat_apply, map_nsmul] using
      congrArg (fun z : ZHat => zHatReduction (n * m) hnm z) hxy
  rw [← zHatReduction_transition hm hnm hdiv x,
    ← zHatReduction_transition hm hnm hdiv y]
  exact zmod_cast_eq_of_nsmul_eq hn hj

theorem isClosed_zHatMulNat_range (n : ℕ) :
    IsClosed ((zHatMulNat n).toAddMonoidHom.range : Set ZHat) := by
  rw [AddMonoidHom.coe_range]
  exact (isCompact_range (map_continuous (zHatMulNat n))).isClosed

@[simp]
theorem zHatReduction_int (n : ℕ) (hn : 0 < n) (a : ℤ) :
    zHatReduction n hn
        ((Int.castRingHom ZHat) a) =
      (a : ZMod n) :=
  rfl

theorem zHatReduction_surjective (n : ℕ) (hn : 0 < n) :
    Function.Surjective (zHatReduction n hn) := by
  intro a
  rcases ZMod.intCast_surjective a with ⟨a, rfl⟩
  exact ⟨(Int.castRingHom ZHat) a, rfl⟩

@[simp]
theorem zHatMulNat_int (n : ℕ) (a : ℤ) :
    zHatMulNat n ((Int.castRingHom ZHat) a) =
      (Int.castRingHom ZHat) ((n : ℤ) * a) := by
  apply ZHat.ext
  intro m hm
  change n • (a : ZMod m) = (((n : ℤ) * a : ℤ) : ZMod m)
  simp [nsmul_eq_mul]

theorem zHatMulNat_range_eq_ker_reduction (n : ℕ) (hn : 0 < n) :
    (zHatMulNat n).toAddMonoidHom.range =
      (zHatReduction n hn).toAddMonoidHom.ker := by
  apply AddSubgroup.ext
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    change zHatReduction n hn (zHatMulNat n x) = 0
    change n • zHatReduction n hn x = 0
    simp [nsmul_eq_mul]
  · intro hy
    let K : Set ZHat :=
      ((zHatReduction n hn).toAddMonoidHom.ker : Set ZHat)
    let D : Set ZHat :=
      Set.range (Int.castRingHom ZHat)
    have hKopen : IsOpen K := by
      change IsOpen ((zHatReduction n hn) ⁻¹' ({0} : Set (ZMod n)))
      have hzeroOpen : IsOpen ({0} : Set (ZMod n)) := isOpen_discrete _
      exact hzeroOpen.preimage (map_continuous (zHatReduction n hn))
    have hDdense : Dense D := by
      exact denseRange_intCast_zHat
    have hKD : K ∩ D ⊆
        ((zHatMulNat n).toAddMonoidHom.range : Set ZHat) := by
      rintro _ ⟨hzK, a, rfl⟩
      have ha0 : (a : ZMod n) = 0 := by
        simpa [K] using hzK
      have hna : (n : ℤ) ∣ a :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd a n).mp ha0
      rcases hna with ⟨b, rfl⟩
      refine ⟨(Int.castRingHom ZHat) b, ?_⟩
      exact zHatMulNat_int n b
    have hyClosure : y ∈ closure (K ∩ D) :=
      (hDdense.open_subset_closure_inter hKopen) hy
    exact (closure_minimal hKD (isClosed_zHatMulNat_range n)) hyClosure

theorem zHatMulNat_range_index (n : ℕ) (hn : 0 < n) :
    (zHatMulNat n).toAddMonoidHom.range.index = n := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [zHatMulNat_range_eq_ker_reduction n hn,
    AddSubgroup.index_ker]
  rw [AddMonoidHom.range_eq_top_of_surjective
    (zHatReduction n hn).toAddMonoidHom (zHatReduction_surjective n hn)]
  calc
    Nat.card (↑(⊤ : AddSubgroup (ZMod n))) = Nat.card (ZMod n) :=
      Nat.card_congr
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, AddSubgroup.mem_top x⟩
          left_inv := fun x => Subtype.ext rfl
          right_inv := fun _ => rfl }
    _ = n := Nat.card_zmod n

theorem zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero
    (H : AddSubgroup ZHat) (hH : H.index ≠ 0) :
    H = (zHatMulNat H.index).toAddMonoidHom.range := by
  have hle : (zHatMulNat H.index).toAddMonoidHom.range ≤ H := by
    rintro y ⟨x, rfl⟩
    exact H.nsmul_index_mem x
  have hrangeIndex :
      (zHatMulNat H.index).toAddMonoidHom.range.index = H.index :=
    zHatMulNat_range_index H.index (Nat.pos_of_ne_zero hH)
  have hrel :
      (zHatMulNat H.index).toAddMonoidHom.range.relIndex H = 1 := by
    have heq :
        (zHatMulNat H.index).toAddMonoidHom.range.relIndex H * H.index =
          H.index :=
      (AddSubgroup.relIndex_mul_index hle).trans hrangeIndex
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hH)
    simpa only [one_mul] using heq
  exact le_antisymm (AddSubgroup.relIndex_eq_one.mp hrel) hle

theorem zHatAddSubgroup_eq_mulNat_range_of_index_eq
    (H : AddSubgroup ZHat) {n : ℕ} (hn : 0 < n) (hindex : H.index = n) :
    H = (zHatMulNat n).toAddMonoidHom.range := by
  subst n
  exact zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero H
    (Nat.ne_of_gt hn)

theorem zHatAddSubgroup_eq_mulNat_range_of_finite_quotient
    (H : AddSubgroup ZHat) [Finite (ZHat ⧸ H)] :
    H = (zHatMulNat H.index).toAddMonoidHom.range :=
  zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero H
    H.index_ne_zero_of_finite

noncomputable def zHatMulNatRangeEquiv (n : ℕ) (hn : 0 < n) :
    ZHat ≃ₜ+ (zHatMulNat n).toAddMonoidHom.range := by
  let e : ZHat ≃+ (zHatMulNat n).toAddMonoidHom.range :=
    AddMonoidHom.ofInjective (zHatMulNat_injective hn)
  have he : Continuous e := by
    change Continuous fun x : ZHat =>
      (⟨zHatMulNat n x, ⟨x, rfl⟩⟩ : (zHatMulNat n).toAddMonoidHom.range)
    exact Continuous.subtype_mk (map_continuous (zHatMulNat n)) fun x => ⟨x, rfl⟩
  let h : ZHat ≃ₜ (zHatMulNat n).toAddMonoidHom.range :=
    he.homeoOfEquivCompactToT2
  exact
    { e with
      continuous_toFun := h.continuous
      continuous_invFun := h.symm.continuous }

noncomputable def zHatDivide (n : ℕ) (hn : 0 < n) :
    ContinuousAddMonoidHom ((zHatMulNat n).toAddMonoidHom.range) ZHat :=
  (zHatMulNatRangeEquiv n hn).symm

@[simp]
theorem zHatMulNat_zHatDivide (n : ℕ) (hn : 0 < n)
    (y : (zHatMulNat n).toAddMonoidHom.range) :
    zHatMulNat n (zHatDivide n hn y) = y.1 := by
  change ((zHatMulNatRangeEquiv n hn)
    ((zHatMulNatRangeEquiv n hn).symm y)).1 = y.1
  exact congrArg Subtype.val ((zHatMulNatRangeEquiv n hn).apply_symm_apply y)

@[simp]
theorem zHatDivide_zHatMulNat (n : ℕ) (hn : 0 < n) (x : ZHat) :
    zHatDivide n hn
      ⟨zHatMulNat n x, ⟨x, rfl⟩⟩ = x := by
  change (zHatMulNatRangeEquiv n hn).symm
    ((zHatMulNatRangeEquiv n hn) x) = x
  exact (zHatMulNatRangeEquiv n hn).symm_apply_apply x

end
end ClassFormation
end


-- ValuedFieldTheory.Valuation.DiscreteValuationField.ResidueField
section
namespace ValuationTheory

noncomputable section

universe u v w

namespace DiscreteValuationField
namespace ResidueField

variable {R : Type u} {S : Type v} {T : Type w}

section LocalRing

variable [CommRing R] [IsLocalRing R]

theorem residue_eq_residue_iff_sub_mem_maximalIdeal (x y : R) :
    IsLocalRing.residue R x = IsLocalRing.residue R y ↔
      x - y ∈ IsLocalRing.maximalIdeal R := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]

theorem residue_sub_eq_zero_iff (x y : R) :
    IsLocalRing.residue R (x - y) = 0 ↔
      IsLocalRing.residue R x = IsLocalRing.residue R y := by
  rw [IsLocalRing.residue_eq_zero_iff,
    residue_eq_residue_iff_sub_mem_maximalIdeal]

end LocalRing

section FieldLift

variable [CommRing R] [IsLocalRing R] [Field S]
variable (f : R →+* S) [IsLocalHom f]

theorem lift_eq_of_comp_residue_eq
    (g : IsLocalRing.ResidueField R →+* S)
    (hg : g.comp (IsLocalRing.residue R) = f) :
    g = IsLocalRing.ResidueField.lift f := by
  ext x
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
  have hr := congr_arg (fun h : R →+* S => h r) hg
  simpa [RingHom.comp_apply, IsLocalRing.ResidueField.lift_residue_apply] using hr

end FieldLift

section LocalHom

variable [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
variable (f : R →+* S) [IsLocalHom f]

theorem comap_maximalIdeal_eq :
    (IsLocalRing.maximalIdeal S).comap f = IsLocalRing.maximalIdeal R :=
  IsLocalRing.maximalIdeal_comap f

theorem map_injective :
    Function.Injective (IsLocalRing.ResidueField.map f) := by
  intro x y hxy
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
  obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective y
  rw [IsLocalRing.ResidueField.map_residue,
    IsLocalRing.ResidueField.map_residue] at hxy
  rw [residue_eq_residue_iff_sub_mem_maximalIdeal]
  have hsubS : f (r - s) ∈ IsLocalRing.maximalIdeal S := by
    rw [map_sub]
    exact
      (residue_eq_residue_iff_sub_mem_maximalIdeal
        (R := S) (f r) (f s)).1 hxy
  have hpre : r - s ∈ (IsLocalRing.maximalIdeal S).comap f := hsubS
  rwa [comap_maximalIdeal_eq f] at hpre

theorem map_eq_zero_iff (x : IsLocalRing.ResidueField R) :
    IsLocalRing.ResidueField.map f x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    exact map_injective f (by simpa using hx)
  · intro hx
    rw [hx, map_zero]

theorem map_eq_map_iff (x y : IsLocalRing.ResidueField R) :
    IsLocalRing.ResidueField.map f x = IsLocalRing.ResidueField.map f y ↔
      x = y := by
  constructor
  · intro hxy
    exact map_injective f hxy
  · intro h
    rw [h]

noncomputable def ringEquivOfSurjective
    (hsurj : Function.Surjective (IsLocalRing.ResidueField.map f)) :
    IsLocalRing.ResidueField R ≃+* IsLocalRing.ResidueField S :=
  RingEquiv.ofBijective (IsLocalRing.ResidueField.map f)
    ⟨map_injective f, hsurj⟩

@[simp]
theorem ringEquivOfSurjective_apply
    (hsurj : Function.Surjective (IsLocalRing.ResidueField.map f))
    (x : IsLocalRing.ResidueField R) :
    ringEquivOfSurjective f hsurj x =
      IsLocalRing.ResidueField.map f x :=
  rfl

theorem residue_map_eq_zero_iff (x : R) :
    IsLocalRing.residue S (f x) = 0 ↔ IsLocalRing.residue R x = 0 := by
  rw [← IsLocalRing.ResidueField.map_residue f x]
  exact map_eq_zero_iff f (IsLocalRing.residue R x)

theorem residue_map_eq_iff (x y : R) :
    IsLocalRing.residue S (f x) = IsLocalRing.residue S (f y) ↔
      IsLocalRing.residue R x = IsLocalRing.residue R y := by
  simpa [IsLocalRing.ResidueField.map_residue f] using
    map_eq_map_iff f (IsLocalRing.residue R x) (IsLocalRing.residue R y)

theorem map_residue_eq_residue_iff_sub_mem_maximalIdeal (x : R) (y : S) :
    IsLocalRing.ResidueField.map f (IsLocalRing.residue R x) =
        IsLocalRing.residue S y ↔
      f x - y ∈ IsLocalRing.maximalIdeal S := by
  simpa [IsLocalRing.ResidueField.map_residue f x] using
    residue_eq_residue_iff_sub_mem_maximalIdeal (R := S) (f x) y

theorem residue_eq_map_residue_iff_sub_mem_maximalIdeal (y : S) (x : R) :
    IsLocalRing.residue S y =
        IsLocalRing.ResidueField.map f (IsLocalRing.residue R x) ↔
      y - f x ∈ IsLocalRing.maximalIdeal S := by
  simpa [IsLocalRing.ResidueField.map_residue f x] using
    residue_eq_residue_iff_sub_mem_maximalIdeal (R := S) y (f x)

end LocalHom

section Algebra

variable [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
variable [Algebra R S] [IsLocalHom (algebraMap R S)]

theorem algebraMap_eq_map_algebraMap :
    algebraMap (IsLocalRing.ResidueField R)
        (IsLocalRing.ResidueField S) =
      IsLocalRing.ResidueField.map (algebraMap R S) := by
  ext x
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
  simp [IsLocalRing.ResidueField.map_residue,
    IsLocalRing.ResidueField.algebraMap_residue]

theorem map_algebraMap_injective :
    Function.Injective
      (IsLocalRing.ResidueField.map (algebraMap R S)) :=
  map_injective (algebraMap R S)

theorem map_algebraMap_eq_zero_iff (x : IsLocalRing.ResidueField R) :
    IsLocalRing.ResidueField.map (algebraMap R S) x = 0 ↔ x = 0 :=
  map_eq_zero_iff (algebraMap R S) x

theorem residue_algebraMap_eq_zero_iff (x : R) :
    IsLocalRing.residue S (algebraMap R S x) = 0 ↔
      IsLocalRing.residue R x = 0 :=
  residue_map_eq_zero_iff (algebraMap R S) x

theorem residue_algebraMap_eq_iff (x y : R) :
    IsLocalRing.residue S (algebraMap R S x) =
        IsLocalRing.residue S (algebraMap R S y) ↔
      IsLocalRing.residue R x = IsLocalRing.residue R y :=
  residue_map_eq_iff (algebraMap R S) x y

theorem algebraMap_residue_eq_residue_iff_sub_mem_maximalIdeal
    (x : R) (y : S) :
    algebraMap (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S)
        (IsLocalRing.residue R x) = IsLocalRing.residue S y ↔
      algebraMap R S x - y ∈ IsLocalRing.maximalIdeal S := by
  rw [algebraMap_eq_map_algebraMap]
  exact map_residue_eq_residue_iff_sub_mem_maximalIdeal (algebraMap R S) x y

end Algebra

section AlgEquiv

variable [CommRing T] [IsLocalRing T]
variable [CommRing R] [IsLocalRing R] [Algebra T R]
variable [CommRing S] [IsLocalRing S] [Algebra T S]
variable [IsLocalHom (algebraMap T R)] [IsLocalHom (algebraMap T S)]

noncomputable def algEquivOfAlgEquiv
    (e : R ≃ₐ[T] S) :
    IsLocalRing.ResidueField R ≃ₐ[IsLocalRing.ResidueField T]
      IsLocalRing.ResidueField S := by
  letI : IsLocalHom (e.toRingEquiv : R →+* S) :=
    IsLocalHom.of_surjective (e.toRingEquiv : R →+* S) e.surjective
  letI : IsLocalHom (e.symm.toRingEquiv : S →+* R) :=
    IsLocalHom.of_surjective (e.symm.toRingEquiv : S →+* R) e.symm.surjective
  exact
    { IsLocalRing.ResidueField.mapEquiv e.toRingEquiv with
      commutes' := by
        intro x
        obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective x
        simp [IsLocalRing.ResidueField.algebraMap_residue,
          IsLocalRing.ResidueField.map_residue, e.commutes t] }

@[simp]
theorem algEquivOfAlgEquiv_apply
    (e : R ≃ₐ[T] S)
    (x : IsLocalRing.ResidueField R) :
    algEquivOfAlgEquiv e x =
      IsLocalRing.ResidueField.map e.toRingEquiv x :=
  rfl

theorem algEquivOfAlgEquiv_apply_eq_mapEquiv
    (e : R ≃ₐ[T] S)
    (x : IsLocalRing.ResidueField R) :
    algEquivOfAlgEquiv e x =
      IsLocalRing.ResidueField.mapEquiv e.toRingEquiv x :=
  rfl

theorem algEquivOfAlgEquiv_symm_apply_eq_mapEquiv
    (e : R ≃ₐ[T] S)
    (x : IsLocalRing.ResidueField S) :
    (algEquivOfAlgEquiv e).symm x =
      IsLocalRing.ResidueField.mapEquiv e.symm.toRingEquiv x :=
  rfl

@[simp]
theorem algEquivOfAlgEquiv_apply_residue
    (e : R ≃ₐ[T] S) (x : R) :
    algEquivOfAlgEquiv e (IsLocalRing.residue R x) =
      IsLocalRing.residue S (e x) := by
  let : IsLocalHom (e.toRingEquiv : R →+* S) :=
    IsLocalHom.of_surjective (e.toRingEquiv : R →+* S) e.surjective
  change IsLocalRing.ResidueField.map e.toRingEquiv
      (IsLocalRing.residue R x) = IsLocalRing.residue S (e x)
  rfl

@[simp]
theorem algEquivOfAlgEquiv_symm_apply_residue
    (e : R ≃ₐ[T] S) (x : S) :
    (algEquivOfAlgEquiv e).symm (IsLocalRing.residue S x) =
      IsLocalRing.residue R (e.symm x) := by
  let : IsLocalHom (e.symm.toRingEquiv : S →+* R) :=
    IsLocalHom.of_surjective (e.symm.toRingEquiv : S →+* R) e.symm.surjective
  rw [algEquivOfAlgEquiv_symm_apply_eq_mapEquiv]
  change IsLocalRing.ResidueField.map e.symm.toRingEquiv
      (IsLocalRing.residue S x) = IsLocalRing.residue R (e.symm x)
  rfl

@[simp]
theorem algEquivOfAlgEquiv_symm
    (e : R ≃ₐ[T] S) :
    (algEquivOfAlgEquiv e).symm = algEquivOfAlgEquiv e.symm := by
  ext x
  rfl

@[simp]
theorem algEquivOfAlgEquiv_refl :
    algEquivOfAlgEquiv (AlgEquiv.refl : R ≃ₐ[T] R) =
      (AlgEquiv.refl :
        IsLocalRing.ResidueField R ≃ₐ[IsLocalRing.ResidueField T]
          IsLocalRing.ResidueField R) := by
  ext x
  simp [algEquivOfAlgEquiv]

@[simp]
theorem algEquivOfAlgEquiv_trans
    {U : Type*} [CommRing U] [IsLocalRing U] [Algebra T U]
    [IsLocalHom (algebraMap T U)]
    (eRS : R ≃ₐ[T] S) (eSU : S ≃ₐ[T] U) :
    (algEquivOfAlgEquiv eRS).trans (algEquivOfAlgEquiv eSU) =
      algEquivOfAlgEquiv (eRS.trans eSU) := by
  ext x
  rw [algEquivOfAlgEquiv]
  exact congr_arg (fun f => f x)
    (IsLocalRing.ResidueField.mapEquiv_trans
      eRS.toRingEquiv eSU.toRingEquiv).symm

end AlgEquiv

end ResidueField
end DiscreteValuationField

end

end ValuationTheory
end


-- ValuedFieldTheory.Valuation.AbsoluteValue.Theory.ExponentialValuations
section
noncomputable section

open Filter
open scoped BigOperators Topology

namespace LubinTate
namespace Valuations

structure ExponentialValuation (K : Type*) [Field K] where

  toFun : K → WithTop ℝ

  eq_top_iff : ∀ x, toFun x = ⊤ ↔ x = 0

  map_mul : ∀ x y, toFun (x * y) = toFun x + toFun y

  map_add_min : ∀ x y, min (toFun x) (toFun y) ≤ toFun (x + y)

instance exponentialValuationCoeFun {K : Type*} [Field K] :
    CoeFun (ExponentialValuation K) (fun _ => K → WithTop ℝ) where
  coe v := v.toFun

def TrivialExponentialValuation {K : Type*} [Field K]
    (v : ExponentialValuation K) : Prop :=
  ∀ x : K, x ≠ 0 → v x = 0

def EquivalentExponentialValuations {K : Type*} [Field K]
    (v w : ExponentialValuation K) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ x : K, x ≠ 0 → ∃ r : ℝ,
    w x = (r : WithTop ℝ) ∧ v x = ((s * r : ℝ) : WithTop ℝ)

def AssociatedAbsoluteValue {K : Type*} [Field K]
    (v : ExponentialValuation K) (q : ℝ) (abv : AbsoluteValue K ℝ) : Prop :=
  1 < q ∧ ∀ x : K, x ≠ 0 → ∃ r : ℝ,
    v x = (r : WithTop ℝ) ∧ abv x = Real.rpow q (-r)

def exponentialValuationRing {K : Type*} [Field K]
    (v : ExponentialValuation K) : Set K :=
  {x | (0 : WithTop ℝ) ≤ v x}

theorem exponentialValuation_ne_top_of_ne_zero {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : K} (hx : x ≠ 0) :
    v x ≠ ⊤ := by
  intro htop
  exact hx ((v.eq_top_iff x).mp htop)

theorem exponentialValuation_exists_real_of_ne_zero {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : K} (hx : x ≠ 0) :
    ∃ r : ℝ, v x = (r : WithTop ℝ) := by
  rcases WithTop.ne_top_iff_exists.mp
      (exponentialValuation_ne_top_of_ne_zero v hx) with ⟨r, hr⟩
  exact ⟨r, hr.symm⟩

@[simp]
theorem exponentialValuation_one {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    v (1 : K) = 0 := by
  obtain ⟨r, hr⟩ :=
    exponentialValuation_exists_real_of_ne_zero v (one_ne_zero : (1 : K) ≠ 0)
  have hmul := v.map_mul (1 : K) (1 : K)
  rw [one_mul, hr] at hmul
  have hmul_real : r = r + r :=
    WithTop.coe_eq_coe.mp (by simpa [WithTop.coe_add] using hmul)
  have hr0 : r = 0 := by linarith
  simp [hr, hr0]

@[simp]
theorem exponentialValuation_neg_one {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    v (-1 : K) = 0 := by
  obtain ⟨r, hr⟩ :=
    exponentialValuation_exists_real_of_ne_zero v
      (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0))
  have hmul := v.map_mul (-1 : K) (-1 : K)
  have hsq : (-1 : K) * (-1 : K) = 1 := by ring
  rw [hsq, exponentialValuation_one v, hr] at hmul
  have hmul_real : (0 : ℝ) = r + r :=
    WithTop.coe_eq_coe.mp (by simpa [WithTop.coe_add] using hmul)
  have hr0 : r = 0 := by linarith
  simp [hr, hr0]

@[simp]
theorem exponentialValuation_neg {K : Type*} [Field K]
    (v : ExponentialValuation K) (x : K) :
    v (-x) = v x := by
  rw [← neg_one_mul, v.map_mul, exponentialValuation_neg_one, zero_add]

theorem exponentialValuation_ne_zero_of_value_eq_zero {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : K} (hx : v x = 0) :
    x ≠ 0 := by
  intro hzero
  have htop : v x = ⊤ := (v.eq_top_iff x).mpr hzero
  rw [hx] at htop
  simp at htop

theorem exponentialValuation_inv_of_value_eq_zero {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : K} (hx : v x = 0) :
    v x⁻¹ = 0 := by
  have hx0 : x ≠ 0 := exponentialValuation_ne_zero_of_value_eq_zero v hx
  have hmul := v.map_mul x x⁻¹
  rw [mul_inv_cancel₀ hx0, exponentialValuation_one v, hx] at hmul
  simpa using hmul.symm

theorem exponentialValuation_inv_value {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : K} (hx : x ≠ 0) {r : ℝ}
    (hval : v x = (r : WithTop ℝ)) :
    v x⁻¹ = ((-r : ℝ) : WithTop ℝ) := by
  obtain ⟨s, hs⟩ :=
    exponentialValuation_exists_real_of_ne_zero v (inv_ne_zero hx)
  have hmul := v.map_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, exponentialValuation_one v, hval, hs] at hmul
  have hmul_real : (0 : ℝ) = r + s :=
    WithTop.coe_eq_coe.mp (by simpa [WithTop.coe_add] using hmul)
  have hs_eq : s = -r := by
    linarith
  simp [hs, hs_eq]

def exponentialValuationSubring {K : Type*} [Field K]
    (v : ExponentialValuation K) : Subring K := by
  refine
    { carrier := exponentialValuationRing v
      zero_mem' := ?zeroClosure, one_mem' := ?oneClosure, add_mem' := ?addClosure, neg_mem' := ?negClosure, mul_mem' := ?mulClosure }
  case zeroClosure =>
    change (0 : WithTop ℝ) ≤ v (0 : K)
    rw [(v.eq_top_iff 0).mpr rfl]
    simp
  case oneClosure =>
    change (0 : WithTop ℝ) ≤ v (1 : K)
    simp
  case addClosure =>
    intro x y hx hy
    change (0 : WithTop ℝ) ≤ v (x + y)
    exact (le_min hx hy).trans (v.map_add_min x y)
  case negClosure =>
    intro x hx
    change (0 : WithTop ℝ) ≤ v x at hx
    change (0 : WithTop ℝ) ≤ v (-x)
    simpa using hx
  case mulClosure =>
    intro x y hx hy
    change (0 : WithTop ℝ) ≤ v (x * y)
    rw [v.map_mul]
    exact add_nonneg hx hy

theorem mem_exponentialValuationSubring_iff {K : Type*} [Field K]
    (v : ExponentialValuation K) (x : K) :
    x ∈ exponentialValuationSubring v ↔ (0 : WithTop ℝ) ≤ v x :=
  Iff.rfl

theorem exponentialValuationRing_mem_or_inv_mem {K : Type*} [Field K]
    (v : ExponentialValuation K) (x : K) :
    x ∈ exponentialValuationRing v ∨ x⁻¹ ∈ exponentialValuationRing v := by
  by_cases hx : x = 0
  · left
    subst x
    change (0 : WithTop ℝ) ≤ v (0 : K)
    rw [(v.eq_top_iff 0).mpr rfl]
    simp
  · obtain ⟨r, hr⟩ := exponentialValuation_exists_real_of_ne_zero v hx
    by_cases hr_nonneg : 0 ≤ r
    · left
      change (0 : WithTop ℝ) ≤ v x
      rw [hr]
      exact WithTop.coe_le_coe.mpr hr_nonneg
    · right
      have hneg_nonneg : 0 ≤ -r := by
        linarith
      change (0 : WithTop ℝ) ≤ v x⁻¹
      rw [exponentialValuation_inv_value v hx hr]
      exact WithTop.coe_le_coe.mpr hneg_nonneg

theorem exponentialValuationSubring_mem_or_inv_mem {K : Type*} [Field K]
    (v : ExponentialValuation K) (x : K) :
    x ∈ exponentialValuationSubring v ∨
      x⁻¹ ∈ exponentialValuationSubring v := by
  simpa [exponentialValuationSubring] using
    exponentialValuationRing_mem_or_inv_mem v x

def exponentialValuationSubringAsValuationSubring
    {K : Type*} [Field K] (v : ExponentialValuation K) :
    ValuationSubring K :=
  ValuationSubring.ofSubring (exponentialValuationSubring v)
    (exponentialValuationSubring_mem_or_inv_mem v)

theorem mem_exponentialValuationSubringAsValuationSubring_iff
    {K : Type*} [Field K] (v : ExponentialValuation K) (x : K) :
    x ∈ exponentialValuationSubringAsValuationSubring v ↔
      (0 : WithTop ℝ) ≤ v x :=
  Iff.rfl

def exponentialUnitSet {K : Type*} [Field K]
    (v : ExponentialValuation K) : Set K :=
  {x | v x = 0}

def exponentialMaxIdealSet {K : Type*} [Field K]
    (v : ExponentialValuation K) : Set K :=
  {x | (0 : WithTop ℝ) < v x}

theorem equivalentExponentialValuations_value_nonneg_iff
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) (x : K) :
    (0 : WithTop ℝ) ≤ v x ↔ (0 : WithTop ℝ) ≤ w x := by
  rcases hequiv with ⟨s, hs_pos, hscale⟩
  by_cases hx : x = 0
  · subst x
    simp [(v.eq_top_iff 0).mpr rfl, (w.eq_top_iff 0).mpr rfl]
  · rcases hscale x hx with ⟨r, hw, hv⟩
    constructor
    · intro hv_nonneg
      have hsr_nonneg : 0 ≤ s * r := by
        have hwt :
            ((0 : ℝ) : WithTop ℝ) ≤ ((s * r : ℝ) : WithTop ℝ) := by
          simpa [hv] using hv_nonneg
        exact WithTop.coe_le_coe.mp hwt
      have hr_nonneg : 0 ≤ r :=
        nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hsr_nonneg) hs_pos
      have hwt : ((0 : ℝ) : WithTop ℝ) ≤ (r : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr hr_nonneg
      simpa [hw] using hwt
    · intro hw_nonneg
      have hr_nonneg : 0 ≤ r := by
        have hwt : ((0 : ℝ) : WithTop ℝ) ≤ (r : WithTop ℝ) := by
          simpa [hw] using hw_nonneg
        exact WithTop.coe_le_coe.mp hwt
      have hsr_nonneg : 0 ≤ s * r :=
        mul_nonneg (le_of_lt hs_pos) hr_nonneg
      have hwt :
          ((0 : ℝ) : WithTop ℝ) ≤ ((s * r : ℝ) : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr hsr_nonneg
      simpa [hv] using hwt

theorem equivalentExponentialValuations_value_eq_zero_iff
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) (x : K) :
    v x = 0 ↔ w x = 0 := by
  rcases hequiv with ⟨s, hs_pos, hscale⟩
  by_cases hx : x = 0
  · subst x
    simp [(v.eq_top_iff 0).mpr rfl, (w.eq_top_iff 0).mpr rfl]
  · rcases hscale x hx with ⟨r, hw, hv⟩
    constructor
    · intro hv_zero
      have hsr_zero : s * r = 0 := by
        exact WithTop.coe_eq_coe.mp (by simpa [hv] using hv_zero)
      have hr_zero : r = 0 :=
        (mul_eq_zero.mp hsr_zero).resolve_left hs_pos.ne'
      simp [hw, hr_zero]
    · intro hw_zero
      have hr_zero : r = 0 := by
        exact WithTop.coe_eq_coe.mp (by simpa [hw] using hw_zero)
      simp [hv, hr_zero]

theorem equivalentExponentialValuations_value_pos_iff
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) (x : K) :
    (0 : WithTop ℝ) < v x ↔ (0 : WithTop ℝ) < w x := by
  constructor
  · intro hv_pos
    have hw_nonneg :
        (0 : WithTop ℝ) ≤ w x :=
      (equivalentExponentialValuations_value_nonneg_iff hequiv x).mp
        (le_of_lt hv_pos)
    have hw_ne_zero : w x ≠ 0 := by
      intro hw_zero
      have hv_zero :
          v x = 0 :=
        (equivalentExponentialValuations_value_eq_zero_iff hequiv x).mpr
          hw_zero
      exact (ne_of_gt hv_pos) hv_zero
    exact lt_of_le_of_ne hw_nonneg (Ne.symm hw_ne_zero)
  · intro hw_pos
    have hv_nonneg :
        (0 : WithTop ℝ) ≤ v x :=
      (equivalentExponentialValuations_value_nonneg_iff hequiv x).mpr
        (le_of_lt hw_pos)
    have hv_ne_zero : v x ≠ 0 := by
      intro hv_zero
      have hw_zero :
          w x = 0 :=
        (equivalentExponentialValuations_value_eq_zero_iff hequiv x).mp
          hv_zero
      exact (ne_of_gt hw_pos) hw_zero
    exact lt_of_le_of_ne hv_nonneg (Ne.symm hv_ne_zero)

theorem equivalentExponentialValuations_ring_eq
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) :
    exponentialValuationRing v = exponentialValuationRing w := by
  ext x
  exact equivalentExponentialValuations_value_nonneg_iff hequiv x

theorem equivalentExponentialValuations_subring_eq
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) :
    exponentialValuationSubring v = exponentialValuationSubring w := by
  ext x
  exact equivalentExponentialValuations_value_nonneg_iff hequiv x

theorem equivalentExponentialValuations_valuationSubring_eq
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) :
    exponentialValuationSubringAsValuationSubring v =
      exponentialValuationSubringAsValuationSubring w := by
  ext x
  exact equivalentExponentialValuations_value_nonneg_iff hequiv x

theorem equivalentExponentialValuations_unitSet_eq
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) :
    exponentialUnitSet v = exponentialUnitSet w := by
  ext x
  exact equivalentExponentialValuations_value_eq_zero_iff hequiv x

theorem equivalentExponentialValuations_maxIdealSet_eq
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) :
    exponentialMaxIdealSet v = exponentialMaxIdealSet w := by
  ext x
  exact equivalentExponentialValuations_value_pos_iff hequiv x

theorem associatedAbsoluteValue_le_one_iff
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {q : ℝ} {abv : AbsoluteValue K ℝ}
    (hassoc : AssociatedAbsoluteValue v q abv) {x : K} (hx : x ≠ 0) :
    abv x ≤ 1 ↔ (0 : WithTop ℝ) ≤ v x := by
  rcases hassoc.2 x hx with ⟨r, hval, habv⟩
  have hq : 1 < q := hassoc.1
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq_not_le_one : ¬ q ≤ 1 := not_le.mpr hq
  constructor
  · intro habv_le
    have hpow : q ^ (-r) ≤ 1 := by
      simpa [habv] using habv_le
    have hneg_nonpos : -r ≤ 0 := by
      rcases (Real.rpow_le_one_iff_of_pos hq_pos).mp hpow with hcase | hcase
      · exact hcase.2
      · exact (hq_not_le_one hcase.1).elim
    have hr_nonneg : 0 ≤ r := by linarith
    have hwt : ((0 : ℝ) : WithTop ℝ) ≤ (r : WithTop ℝ) :=
      WithTop.coe_le_coe.mpr hr_nonneg
    simpa [hval] using hwt
  · intro hval_nonneg
    have hr_nonneg : 0 ≤ r := by
      have hwt : ((0 : ℝ) : WithTop ℝ) ≤ (r : WithTop ℝ) := by
        simpa [hval] using hval_nonneg
      exact WithTop.coe_le_coe.mp hwt
    have hneg_nonpos : -r ≤ 0 := by linarith
    have hpow : q ^ (-r) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hq) hneg_nonpos
    simpa [habv] using hpow

theorem associatedAbsoluteValue_lt_one_iff
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {q : ℝ} {abv : AbsoluteValue K ℝ}
    (hassoc : AssociatedAbsoluteValue v q abv) {x : K} (hx : x ≠ 0) :
    abv x < 1 ↔ (0 : WithTop ℝ) < v x := by
  rcases hassoc.2 x hx with ⟨r, hval, habv⟩
  have hq : 1 < q := hassoc.1
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq_not_lt_one : ¬ q < 1 := not_lt.mpr (le_of_lt hq)
  constructor
  · intro habv_lt
    have hpow : q ^ (-r) < 1 := by
      simpa [habv] using habv_lt
    have hneg_neg : -r < 0 := by
      rcases (Real.rpow_lt_one_iff_of_pos hq_pos).mp hpow with hcase | hcase
      · exact hcase.2
      · exact (hq_not_lt_one hcase.1).elim
    have hr_pos : 0 < r := by linarith
    have hwt : ((0 : ℝ) : WithTop ℝ) < (r : WithTop ℝ) :=
      WithTop.coe_lt_coe.mpr hr_pos
    simpa [hval] using hwt
  · intro hval_pos
    have hr_pos : 0 < r := by
      have hwt : ((0 : ℝ) : WithTop ℝ) < (r : WithTop ℝ) := by
        simpa [hval] using hval_pos
      exact WithTop.coe_lt_coe.mp hwt
    have hneg_neg : -r < 0 := by linarith
    have hpow : q ^ (-r) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hq hneg_neg
    simpa [habv] using hpow

theorem associatedAbsoluteValue_eq_one_iff
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {q : ℝ} {abv : AbsoluteValue K ℝ}
    (hassoc : AssociatedAbsoluteValue v q abv) {x : K} (hx : x ≠ 0) :
    abv x = 1 ↔ v x = 0 := by
  constructor
  · intro habv_one
    have hle : (0 : WithTop ℝ) ≤ v x :=
      (associatedAbsoluteValue_le_one_iff
        (v := v) (q := q) (abv := abv) hassoc hx).mp
        (le_of_eq habv_one)
    have hnlt : ¬ (0 : WithTop ℝ) < v x := by
      intro hvpos
      have habv_lt :
          abv x < 1 :=
        (associatedAbsoluteValue_lt_one_iff
          (v := v) (q := q) (abv := abv) hassoc hx).mpr hvpos
      exact (not_lt_of_ge (le_of_eq habv_one.symm)) habv_lt
    exact le_antisymm (le_of_not_gt hnlt) hle
  · intro hvzero
    have hle : abv x ≤ 1 :=
      (associatedAbsoluteValue_le_one_iff
        (v := v) (q := q) (abv := abv) hassoc hx).mpr
        (by simp [hvzero])
    have hnlt : ¬ abv x < 1 := by
      intro habv_lt
      have hvpos :
          (0 : WithTop ℝ) < v x :=
        (associatedAbsoluteValue_lt_one_iff
          (v := v) (q := q) (abv := abv) hassoc hx).mp habv_lt
      simp [hvzero] at hvpos
    exact le_antisymm hle (le_of_not_gt hnlt)

theorem associatedAbsoluteValue_ring_eq_closed_unit_ball
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {q : ℝ} {abv : AbsoluteValue K ℝ}
    (hassoc : AssociatedAbsoluteValue v q abv) :
    exponentialValuationRing v = {x : K | abv x ≤ 1} := by
  ext x
  by_cases hx : x = 0
  · subst x
    simp [exponentialValuationRing, (v.eq_top_iff 0).mpr rfl]
  · simpa [exponentialValuationRing] using
      (associatedAbsoluteValue_le_one_iff
        (v := v) (q := q) (abv := abv) hassoc hx).symm

theorem associatedAbsoluteValue_unitSet_eq_unit_sphere
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {q : ℝ} {abv : AbsoluteValue K ℝ}
    (hassoc : AssociatedAbsoluteValue v q abv) :
    exponentialUnitSet v = {x : K | abv x = 1} := by
  ext x
  by_cases hx : x = 0
  · subst x
    simp [exponentialUnitSet, (v.eq_top_iff 0).mpr rfl]
  · simpa [exponentialUnitSet] using
      (associatedAbsoluteValue_eq_one_iff
        (v := v) (q := q) (abv := abv) hassoc hx).symm

theorem associatedAbsoluteValue_maxIdealSet_eq_open_unit_ball
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {q : ℝ} {abv : AbsoluteValue K ℝ}
    (hassoc : AssociatedAbsoluteValue v q abv) :
    exponentialMaxIdealSet v = {x : K | abv x < 1} := by
  ext x
  by_cases hx : x = 0
  · subst x
    simp [exponentialMaxIdealSet, (v.eq_top_iff 0).mpr rfl]
  · simpa [exponentialMaxIdealSet] using
      (associatedAbsoluteValue_lt_one_iff
        (v := v) (q := q) (abv := abv) hassoc hx).symm

theorem exponentialUnitSet_subset_ring {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    exponentialUnitSet v ⊆ exponentialValuationRing v := by
  intro x hx
  change (0 : WithTop ℝ) ≤ v x
  rw [hx]

theorem exponentialMaxIdealSet_subset_ring {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    exponentialMaxIdealSet v ⊆ exponentialValuationRing v := by
  intro x hx
  change (0 : WithTop ℝ) < v x at hx
  change (0 : WithTop ℝ) ≤ v x
  exact le_of_lt hx

def exponentialMaxIdeal {K : Type*} [Field K]
    (v : ExponentialValuation K) : Ideal (exponentialValuationSubring v) := by
  refine
    { carrier := {x | (0 : WithTop ℝ) < v (x : K)}
      zero_mem' := ?zeroClosure, add_mem' := ?addClosure, smul_mem' := ?smulClosure }
  case zeroClosure =>
    change (0 : WithTop ℝ) < v (0 : K)
    rw [(v.eq_top_iff 0).mpr rfl]
    simp
  case addClosure =>
    intro x y hx hy
    change (0 : WithTop ℝ) < v ((x + y : exponentialValuationSubring v) : K)
    have hmin : (0 : WithTop ℝ) < min (v (x : K)) (v (y : K)) :=
      lt_min hx hy
    exact lt_of_lt_of_le hmin (by simpa using v.map_add_min (x : K) (y : K))
  case smulClosure =>
    intro a x hx
    change (0 : WithTop ℝ) < v ((a : K) * (x : K))
    have ha : (0 : WithTop ℝ) ≤ v (a : K) := a.property
    rw [v.map_mul]
    have hx_le : v (x : K) ≤ v (a : K) + v (x : K) := by
      simpa [zero_add] using
        (add_le_add ha (le_rfl : v (x : K) ≤ v (x : K)))
    exact lt_of_lt_of_le hx hx_le

theorem mem_exponentialMaxIdeal_iff {K : Type*} [Field K]
    (v : ExponentialValuation K) (x : exponentialValuationSubring v) :
    x ∈ exponentialMaxIdeal v ↔ (0 : WithTop ℝ) < v (x : K) :=
  Iff.rfl

theorem one_not_mem_exponentialMaxIdeal {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    (1 : exponentialValuationSubring v) ∉ exponentialMaxIdeal v := by
  change ¬ (0 : WithTop ℝ) < v (1 : K)
  simp

theorem not_mem_exponentialMaxIdeal_iff_value_eq_zero {K : Type*} [Field K]
    (v : ExponentialValuation K) (x : exponentialValuationSubring v) :
    x ∉ exponentialMaxIdeal v ↔ v (x : K) = 0 := by
  constructor
  · intro hx
    change ¬ (0 : WithTop ℝ) < v (x : K) at hx
    exact le_antisymm (le_of_not_gt hx) x.property
  · intro hx
    change ¬ (0 : WithTop ℝ) < v (x : K)
    simp [hx]

theorem isUnit_of_exponentialValuation_eq_zero {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : exponentialValuationSubring v}
    (hx : v (x : K) = 0) :
    IsUnit x := by
  rw [Submonoid.isUnit_iff_and (S := exponentialValuationSubring v) (a := x)]
  constructor
  · exact exponentialValuation_ne_zero_of_value_eq_zero v hx
  · change (0 : WithTop ℝ) ≤ v ((x : K)⁻¹)
    simp [exponentialValuation_inv_of_value_eq_zero v hx]

theorem exponentialValuation_eq_zero_of_isUnit {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : exponentialValuationSubring v}
    (hx : IsUnit x) :
    v (x : K) = 0 := by
  have hx_inv :=
    (Submonoid.isUnit_iff_and (S := exponentialValuationSubring v) (a := x)).mp hx
  have hx_nonneg : (0 : WithTop ℝ) ≤ v (x : K) := x.property
  have hinv_nonneg : (0 : WithTop ℝ) ≤ v ((x : K)⁻¹) := hx_inv.2
  have hmul := v.map_mul (x : K) ((x : K)⁻¹)
  rw [mul_inv_cancel₀ hx_inv.1, exponentialValuation_one v] at hmul
  have hx_le_zero : v (x : K) ≤ 0 := by
    calc
      v (x : K) ≤ v (x : K) + v ((x : K)⁻¹) :=
        le_add_of_nonneg_right hinv_nonneg
      _ = 0 := hmul.symm
  exact le_antisymm hx_le_zero hx_nonneg

theorem isUnit_of_not_mem_exponentialMaxIdeal {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : exponentialValuationSubring v}
    (hx : x ∉ exponentialMaxIdeal v) :
    IsUnit x :=
  isUnit_of_exponentialValuation_eq_zero v
    ((not_mem_exponentialMaxIdeal_iff_value_eq_zero v x).mp hx)

theorem not_mem_exponentialMaxIdeal_of_isUnit {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : exponentialValuationSubring v}
    (hx : IsUnit x) :
    x ∉ exponentialMaxIdeal v := by
  have hzero : v (x : K) = 0 :=
    exponentialValuation_eq_zero_of_isUnit v hx
  change ¬ (0 : WithTop ℝ) < v (x : K)
  simp [hzero]

theorem isUnit_iff_not_mem_exponentialMaxIdeal {K : Type*} [Field K]
    (v : ExponentialValuation K) (x : exponentialValuationSubring v) :
    IsUnit x ↔ x ∉ exponentialMaxIdeal v := by
  constructor
  · exact not_mem_exponentialMaxIdeal_of_isUnit v
  · exact isUnit_of_not_mem_exponentialMaxIdeal v

theorem associatedAbsoluteValue_isUnit_iff_eq_one
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {q : ℝ} {abv : AbsoluteValue K ℝ}
    (hassoc : AssociatedAbsoluteValue v q abv)
    (x : exponentialValuationSubring v) :
    IsUnit x ↔ abv (x : K) = 1 := by
  constructor
  · intro hx
    have hvzero : v (x : K) = 0 :=
      exponentialValuation_eq_zero_of_isUnit v hx
    have hx0 : (x : K) ≠ 0 :=
      exponentialValuation_ne_zero_of_value_eq_zero v hvzero
    exact
      (associatedAbsoluteValue_eq_one_iff
        (v := v) (q := q) (abv := abv) hassoc hx0).mpr hvzero
  · intro habv_one
    have hx0 : (x : K) ≠ 0 := by
      intro hx_zero
      have hzero : abv (x : K) = 0 := by
        simp [hx_zero]
      rw [hzero] at habv_one
      norm_num at habv_one
    have hvzero : v (x : K) = 0 :=
      (associatedAbsoluteValue_eq_one_iff
        (v := v) (q := q) (abv := abv) hassoc hx0).mp habv_one
    exact isUnit_of_exponentialValuation_eq_zero v hvzero

theorem exponentialMaxIdeal_isMaximal {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    (exponentialMaxIdeal v).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  constructor
  · exact one_not_mem_exponentialMaxIdeal v
  · intro J x hIJ hx_not_mem hxJ
    exact (Ideal.eq_top_iff_one J).mp
      (J.eq_top_of_isUnit_mem hxJ
        ((isUnit_iff_not_mem_exponentialMaxIdeal v x).mpr hx_not_mem))

instance exponentialValuationSubringIsLocalRing {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    IsLocalRing (exponentialValuationSubring v) :=
  IsLocalRing.of_nonunits_add fun x y hx hy => by
    have hx_mem : x ∈ exponentialMaxIdeal v := by
      by_contra hx_not_mem
      exact hx ((isUnit_iff_not_mem_exponentialMaxIdeal v x).mpr hx_not_mem)
    have hy_mem : y ∈ exponentialMaxIdeal v := by
      by_contra hy_not_mem
      exact hy ((isUnit_iff_not_mem_exponentialMaxIdeal v y).mpr hy_not_mem)
    have hxy_mem : x + y ∈ exponentialMaxIdeal v :=
      (exponentialMaxIdeal v).add_mem hx_mem hy_mem
    exact fun hxy_unit =>
      (not_mem_exponentialMaxIdeal_of_isUnit v hxy_unit) hxy_mem

theorem exponentialMaxIdeal_eq_maximalIdeal {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    exponentialMaxIdeal v =
      IsLocalRing.maximalIdeal (exponentialValuationSubring v) :=
  IsLocalRing.eq_maximalIdeal (exponentialMaxIdeal_isMaximal v)

def DiscreteExponentialValuation {K : Type*} [Field K]
    (v : ExponentialValuation K) : Prop :=
  ∃ s : ℝ, 0 < s ∧
    (∀ x : K, x ≠ 0 → ∃ m : ℤ, v x = (((m : ℝ) * s : ℝ) : WithTop ℝ)) ∧
      ∃ π : K, v π = (s : WithTop ℝ)

def NormalizedExponentialValuation {K : Type*} [Field K]
    (v : ExponentialValuation K) : Prop :=
  DiscreteExponentialValuation v ∧
    (∀ x : K, x ≠ 0 → ∃ m : ℤ, v x = ((m : ℝ) : WithTop ℝ)) ∧
      ∃ π : K, v π = (1 : WithTop ℝ)

def PrimeElementFor {K : Type*} [Field K]
    (v : ExponentialValuation K) (π : K) : Prop :=
  π ≠ 0 ∧ v π = (1 : WithTop ℝ)

theorem primeElementFor_of_value_eq_one {K : Type*} [Field K]
    (v : ExponentialValuation K) {π : K}
    (hπ : v π = (1 : WithTop ℝ)) :
    PrimeElementFor v π := by
  constructor
  · intro hzero
    have htop : v π = ⊤ := (v.eq_top_iff π).mpr hzero
    rw [hπ] at htop
    simp at htop
  · exact hπ

theorem normalizedExponentialValuation_exists_primeElement
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) :
    ∃ π : K, PrimeElementFor v π := by
  rcases hv.2.2 with ⟨π, hπ⟩
  exact ⟨π, primeElementFor_of_value_eq_one v hπ⟩

def primeElementInValuationSubring {K : Type*} [Field K]
    (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) :
    exponentialValuationSubring v :=
  ⟨π, by
    change (0 : WithTop ℝ) ≤ v π
    rw [hπ.2]
    change ((0 : ℝ) : WithTop ℝ) ≤ ((1 : ℝ) : WithTop ℝ)
    exact WithTop.coe_le_coe.mpr zero_le_one⟩

theorem primeElement_mem_exponentialMaxIdeal
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) :
    primeElementInValuationSubring v hπ ∈ exponentialMaxIdeal v := by
  change (0 : WithTop ℝ) < v π
  rw [hπ.2]
  change ((0 : ℝ) : WithTop ℝ) < ((1 : ℝ) : WithTop ℝ)
  exact WithTop.coe_lt_coe.mpr zero_lt_one

theorem primeElement_mem_maximalIdeal
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) :
    primeElementInValuationSubring v hπ ∈
      IsLocalRing.maximalIdeal (exponentialValuationSubring v) := by
  rw [← exponentialMaxIdeal_eq_maximalIdeal v]
  exact primeElement_mem_exponentialMaxIdeal v hπ

theorem primeElementInValuationSubring_ne_zero
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) :
    primeElementInValuationSubring v hπ ≠ 0 := by
  intro hzero
  exact hπ.1 (by
    simpa [primeElementInValuationSubring] using
      congrArg (fun x : exponentialValuationSubring v => (x : K)) hzero)

theorem primeElementInValuationSubring_not_isUnit
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) :
    ¬ IsUnit (primeElementInValuationSubring v hπ) := by
  intro hunit
  exact
    (not_mem_exponentialMaxIdeal_of_isUnit v hunit)
      (primeElement_mem_exponentialMaxIdeal v hπ)

theorem primeElementFor_inv_value {K : Type*} [Field K]
    (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) :
    v π⁻¹ = ((-1 : ℝ) : WithTop ℝ) := by
  obtain ⟨s, hs⟩ :=
    exponentialValuation_exists_real_of_ne_zero v (inv_ne_zero hπ.1)
  have hmul := v.map_mul π π⁻¹
  rw [mul_inv_cancel₀ hπ.1, exponentialValuation_one v, hπ.2, hs] at hmul
  have hmul_real : (0 : ℝ) = 1 + s :=
    WithTop.coe_eq_coe.mp (by simpa [WithTop.coe_add] using hmul)
  have hs_eq : s = -1 := by
    linarith
  simp [hs, hs_eq]

theorem primeElementFor_pow_value {K : Type*} [Field K]
    (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    v (π ^ n) = ((n : ℝ) : WithTop ℝ) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [pow_succ, v.map_mul, ih, hπ.2]
      norm_num [Nat.cast_succ, WithTop.coe_add]

theorem primeElementFor_pow_ne_zero {K : Type*} [Field K]
    (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    π ^ n ≠ 0 :=
  pow_ne_zero n hπ.1

theorem primeElementFor_zpow_value {K : Type*} [Field K]
    (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) (m : ℤ) :
    v (π ^ m) = ((m : ℝ) : WithTop ℝ) := by
  cases m with
  | ofNat n =>
      simpa [zpow_natCast] using primeElementFor_pow_value v hπ n
  | negSucc n =>
      have hpow_ne : π ^ (n + 1) ≠ 0 :=
        pow_ne_zero (n + 1) hπ.1
      have hpow_val :
          v (π ^ (n + 1)) = (((n + 1 : ℕ) : ℝ) : WithTop ℝ) :=
        primeElementFor_pow_value v hπ (n + 1)
      have hinv :
          v ((π ^ (n + 1))⁻¹) =
            ((-(((n + 1 : ℕ) : ℝ)) : ℝ) : WithTop ℝ) :=
        exponentialValuation_inv_value v hpow_ne hpow_val
      simpa [zpow_negSucc, Int.cast_negSucc, Nat.cast_add, Nat.cast_one] using hinv

theorem primeElementFor_unit_mul_zpow_value
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π)
    (u : exponentialValuationSubring v) (hu : IsUnit u) (m : ℤ) :
    v ((u : K) * π ^ m) = ((m : ℝ) : WithTop ℝ) := by
  have hu_val : v (u : K) = 0 :=
    exponentialValuation_eq_zero_of_isUnit v hu
  rw [v.map_mul, hu_val, primeElementFor_zpow_value v hπ m]
  simp

theorem normalizedExponentialValuation_exists_unit_mul_zpow
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π x : K}
    (hπ : PrimeElementFor v π) (hx : x ≠ 0) :
    ∃ m : ℤ, ∃ u : exponentialValuationSubring v,
      IsUnit u ∧ x = (u : K) * π ^ m := by
  rcases hv.2.1 x hx with ⟨m, hm⟩
  have hπm_ne : π ^ m ≠ 0 :=
    zpow_ne_zero m hπ.1
  have hπm_val : v (π ^ m) = ((m : ℝ) : WithTop ℝ) :=
    primeElementFor_zpow_value v hπ m
  have hπm_inv_val :
      v ((π ^ m)⁻¹) = ((-(m : ℝ) : ℝ) : WithTop ℝ) :=
    exponentialValuation_inv_value v hπm_ne hπm_val
  let uK : K := x * (π ^ m)⁻¹
  have hu_val : v uK = 0 := by
    dsimp [uK]
    rw [v.map_mul, hm, hπm_inv_val]
    norm_num [WithTop.coe_add]
  have hu_mem : uK ∈ exponentialValuationSubring v := by
    change (0 : WithTop ℝ) ≤ v uK
    rw [hu_val]
  let u : exponentialValuationSubring v := ⟨uK, hu_mem⟩
  have hu_val_sub : v (u : K) = 0 := by
    simpa [u, uK] using hu_val
  refine ⟨m, u, isUnit_of_exponentialValuation_eq_zero v hu_val_sub, ?_⟩
  change x = (x * (π ^ m)⁻¹) * π ^ m
  rw [mul_assoc, inv_mul_cancel₀ hπm_ne, mul_one]

theorem primeElementFor_unit_mul_zpow_unit_unique
    {K : Type*} [Field K] {v : ExponentialValuation K} {π : K}
    (hπ : PrimeElementFor v π) {m : ℤ}
    {u t : exponentialValuationSubring v}
    (h : (u : K) * π ^ m = (t : K) * π ^ m) :
    u = t := by
  apply Subtype.ext
  exact mul_right_cancel₀ (zpow_ne_zero m hπ.1) h

theorem primeElementFor_unit_mul_zpow_exponent_unique
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π)
    {m n : ℤ} {u t : exponentialValuationSubring v}
    (hu : IsUnit u) (ht : IsUnit t)
    (h : (u : K) * π ^ m = (t : K) * π ^ n) :
    m = n := by
  have hmval := primeElementFor_unit_mul_zpow_value v hπ u hu m
  have hnval := primeElementFor_unit_mul_zpow_value v hπ t ht n
  have hcoe : ((m : ℝ) : WithTop ℝ) = ((n : ℝ) : WithTop ℝ) := by
    rw [← hmval, h, hnval]
  have hreal : (m : ℝ) = (n : ℝ) :=
    WithTop.coe_eq_coe.mp hcoe
  exact Int.cast_inj.mp hreal

theorem primeElementFor_unit_mul_zpow_unique
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π)
    {m n : ℤ} {u t : exponentialValuationSubring v}
    (hu : IsUnit u) (ht : IsUnit t)
    (h : (u : K) * π ^ m = (t : K) * π ^ n) :
    m = n ∧ u = t := by
  have hmn : m = n :=
    primeElementFor_unit_mul_zpow_exponent_unique v hπ hu ht h
  have hunit : u = t := by
    apply primeElementFor_unit_mul_zpow_unit_unique hπ
    simpa [hmn] using h
  exact ⟨hmn, hunit⟩

theorem normalizedExponentialValuation_exists_unique_unit_mul_zpow
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π x : K}
    (hπ : PrimeElementFor v π) (hx : x ≠ 0) :
    ∃ m : ℤ, ∃ u : exponentialValuationSubring v,
      IsUnit u ∧ x = (u : K) * π ^ m ∧
        ∀ n : ℤ, ∀ t : exponentialValuationSubring v,
          IsUnit t → x = (t : K) * π ^ n → n = m ∧ t = u := by
  rcases normalizedExponentialValuation_exists_unit_mul_zpow hv hπ hx with
    ⟨m, u, hu, hrep⟩
  refine ⟨m, u, hu, hrep, ?_⟩
  intro n t ht ht_rep
  have htu : (t : K) * π ^ n = (u : K) * π ^ m := by
    rw [← ht_rep, hrep]
  have huniq :=
    primeElementFor_unit_mul_zpow_unique v hπ ht hu htu
  exact huniq

theorem primeElementInValuationSubring_pow_value
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    v ((primeElementInValuationSubring v hπ : exponentialValuationSubring v) ^ n : K) =
      ((n : ℝ) : WithTop ℝ) := by
  change v (π ^ n) = ((n : ℝ) : WithTop ℝ)
  exact primeElementFor_pow_value v hπ n

theorem exponentialMaxIdeal_eq_span_primeElement_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    exponentialMaxIdeal v =
      Ideal.span
        ({primeElementInValuationSubring v hπ} :
          Set (exponentialValuationSubring v)) := by
  apply le_antisymm
  · intro x hx
    change (0 : WithTop ℝ) < v (x : K) at hx
    by_cases hx0 : (x : K) = 0
    · have hx_eq : x = 0 := Subtype.ext hx0
      rw [hx_eq]
      exact
        Ideal.zero_mem
          (Ideal.span
            ({primeElementInValuationSubring v hπ} :
              Set (exponentialValuationSubring v)))
    · rcases hv.2.1 (x : K) hx0 with ⟨m, hm⟩
      have hxpos_real : (0 : ℝ) < (m : ℝ) := by
        have hxpos_wt :
            ((0 : ℝ) : WithTop ℝ) < ((m : ℝ) : WithTop ℝ) := by
          simpa [hm] using hx
        exact WithTop.coe_lt_coe.mp hxpos_wt
      have hm_pos : (0 : ℤ) < m := by
        exact Int.cast_pos.mp hxpos_real
      have hm_ge_one : (1 : ℤ) ≤ m := by
        omega
      have hm_sub_nonneg : (0 : ℝ) ≤ (m : ℝ) - 1 := by
        have hm_real : (1 : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast hm_ge_one
        linarith
      have hπinv : v π⁻¹ = ((-1 : ℝ) : WithTop ℝ) :=
        primeElementFor_inv_value v hπ
      have hy_val :
          v ((x : K) * π⁻¹) = (((m : ℝ) - 1 : ℝ) : WithTop ℝ) := by
        rw [v.map_mul, hm, hπinv]
        simp [sub_eq_add_neg, add_comm]
      have hy_mem : (x : K) * π⁻¹ ∈ exponentialValuationSubring v := by
        change (0 : WithTop ℝ) ≤ v ((x : K) * π⁻¹)
        rw [hy_val]
        change ((0 : ℝ) : WithTop ℝ) ≤ (((m : ℝ) - 1 : ℝ) : WithTop ℝ)
        exact WithTop.coe_le_coe.mpr hm_sub_nonneg
      let y : exponentialValuationSubring v := ⟨(x : K) * π⁻¹, hy_mem⟩
      refine Ideal.mem_span_singleton'.mpr ⟨y, ?_⟩
      apply Subtype.ext
      change ((x : K) * π⁻¹) * π = (x : K)
      rw [mul_assoc, inv_mul_cancel₀ hπ.1, mul_one]
  · exact
      (Ideal.span_singleton_le_iff_mem
        (I := exponentialMaxIdeal v)
        (x := primeElementInValuationSubring v hπ)).mpr
        (primeElement_mem_exponentialMaxIdeal v hπ)

theorem maximalIdeal_eq_span_primeElement_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    IsLocalRing.maximalIdeal (exponentialValuationSubring v) =
      Ideal.span
        ({primeElementInValuationSubring v hπ} :
          Set (exponentialValuationSubring v)) := by
  rw [← exponentialMaxIdeal_eq_maximalIdeal v]
  exact exponentialMaxIdeal_eq_span_primeElement_of_normalized hv hπ

theorem span_primeElement_isMaximal_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    (Ideal.span
      ({primeElementInValuationSubring v hπ} :
        Set (exponentialValuationSubring v))).IsMaximal := by
  rw [← maximalIdeal_eq_span_primeElement_of_normalized hv hπ]
  exact IsLocalRing.maximalIdeal.isMaximal (exponentialValuationSubring v)

theorem span_primeElement_isPrime_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    (Ideal.span
      ({primeElementInValuationSubring v hπ} :
        Set (exponentialValuationSubring v))).IsPrime :=
  Ideal.IsMaximal.isPrime
    (span_primeElement_isMaximal_of_normalized hv hπ)

theorem primeElementInValuationSubring_prime_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    Prime (primeElementInValuationSubring v hπ) :=
  (Ideal.span_singleton_prime
    (primeElementInValuationSubring_ne_zero v hπ)).mp
    (span_primeElement_isPrime_of_normalized hv hπ)

theorem primeElementInValuationSubring_irreducible_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    Irreducible (primeElementInValuationSubring v hπ) :=
  (primeElementInValuationSubring_prime_of_normalized hv hπ).irreducible

theorem exponentialMaxIdeal_pow_eq_span_primeElement_pow_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    (exponentialMaxIdeal v) ^ n =
      Ideal.span
        ({(primeElementInValuationSubring v hπ) ^ n} :
          Set (exponentialValuationSubring v)) := by
  rw [exponentialMaxIdeal_eq_span_primeElement_of_normalized hv hπ]
  exact Ideal.span_singleton_pow (primeElementInValuationSubring v hπ) n

def uniformizerPowerIdeal {O : Type*} [CommRing O] (π : O) (n : ℕ) : Ideal O :=
  Ideal.span ({π ^ n} : Set O)

theorem uniformizerPowerIdeal_mem_iff_value_ge_of_pow_value
    {K : Type*} [Field K] (v : ExponentialValuation K)
    {π : K} (πR : exponentialValuationSubring v)
    (hπR : (πR : K) = π) {s : ℝ} (hπ0 : π ≠ 0)
    (hpow : ∀ n : ℕ, v (π ^ n) = (((n : ℝ) * s : ℝ) : WithTop ℝ))
    (n : ℕ) (x : exponentialValuationSubring v) :
    x ∈ uniformizerPowerIdeal πR n ↔
      (((n : ℝ) * s : ℝ) : WithTop ℝ) ≤ v (x : K) := by
  constructor
  · intro hx
    rw [uniformizerPowerIdeal, Ideal.mem_span_singleton'] at hx
    rcases hx with ⟨a, ha⟩
    have hcast : (x : K) = (a : K) * π ^ n := by
      have hcast0 :=
        congrArg (fun y : exponentialValuationSubring v => (y : K)) ha.symm
      simpa [hπR] using hcast0
    have ha_nonneg : (0 : WithTop ℝ) ≤ v (a : K) := a.property
    have hpow_val :
        v (π ^ n) = (((n : ℝ) * s : ℝ) : WithTop ℝ) :=
      hpow n
    have hx_val :
        v (x : K) = v (a : K) + (((n : ℝ) * s : ℝ) : WithTop ℝ) := by
      rw [hcast, v.map_mul, hpow_val]
    calc
      (((n : ℝ) * s : ℝ) : WithTop ℝ) =
          0 + (((n : ℝ) * s : ℝ) : WithTop ℝ) := by simp
      _ ≤ v (a : K) + (((n : ℝ) * s : ℝ) : WithTop ℝ) := add_le_add ha_nonneg le_rfl
      _ = v (x : K) := hx_val.symm
  · intro hx
    by_cases hx0 : (x : K) = 0
    · have hx_eq : x = 0 := Subtype.ext hx0
      rw [hx_eq]
      exact Ideal.zero_mem (uniformizerPowerIdeal πR n)
    · obtain ⟨r, hr⟩ := exponentialValuation_exists_real_of_ne_zero v hx0
      have hn_le_r : (n : ℝ) * s ≤ r := by
        have hle :
            ((((n : ℝ) * s : ℝ) : WithTop ℝ) ≤ ((r : ℝ) : WithTop ℝ)) := by
          simpa [hr] using hx
        exact WithTop.coe_le_coe.mp hle
      have hpow_ne : π ^ n ≠ 0 := pow_ne_zero n hπ0
      have hpow_val :
          v (π ^ n) = (((n : ℝ) * s : ℝ) : WithTop ℝ) :=
        hpow n
      have hinv_val :
          v ((π ^ n)⁻¹) = ((-((n : ℝ) * s) : ℝ) : WithTop ℝ) :=
        exponentialValuation_inv_value v hpow_ne hpow_val
      let aK : K := (x : K) * (π ^ n)⁻¹
      have ha_val :
          v aK = (((r - (n : ℝ) * s) : ℝ) : WithTop ℝ) := by
        dsimp [aK]
        rw [v.map_mul, hr, hinv_val]
        simp [sub_eq_add_neg, add_comm]
      have ha_mem : aK ∈ exponentialValuationSubring v := by
        change (0 : WithTop ℝ) ≤ v aK
        rw [ha_val]
        exact WithTop.coe_le_coe.mpr (sub_nonneg.mpr hn_le_r)
      let a : exponentialValuationSubring v := ⟨aK, ha_mem⟩
      rw [uniformizerPowerIdeal, Ideal.mem_span_singleton']
      refine ⟨a, ?_⟩
      apply Subtype.ext
      change ((x : K) * (π ^ n)⁻¹) * (πR : K) ^ n = (x : K)
      rw [hπR, mul_assoc, inv_mul_cancel₀ hpow_ne, mul_one]

theorem uniformizerPowerIdeal_le_ideal_of_mem_value_eq_of_pow_value
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {π : K} (πR : exponentialValuationSubring v)
    (hπR : (πR : K) = π) {s : ℝ} (hπ0 : π ≠ 0)
    (hpow : ∀ n : ℕ, v (π ^ n) = (((n : ℝ) * s : ℝ) : WithTop ℝ))
    {I : Ideal (exponentialValuationSubring v)} {n : ℕ}
    {x : exponentialValuationSubring v}
    (hxI : x ∈ I)
    (hxval : v (x : K) = (((n : ℝ) * s : ℝ) : WithTop ℝ)) :
    uniformizerPowerIdeal πR n ≤ I := by
  have hpow_ne : π ^ n ≠ 0 := pow_ne_zero n hπ0
  have hpow_val :
      v (π ^ n) = (((n : ℝ) * s : ℝ) : WithTop ℝ) :=
    hpow n
  have hinv_val :
      v ((π ^ n)⁻¹) = ((-((n : ℝ) * s) : ℝ) : WithTop ℝ) :=
    exponentialValuation_inv_value v hpow_ne hpow_val
  let uK : K := (x : K) * (π ^ n)⁻¹
  have hu_val : v uK = 0 := by
    dsimp [uK]
    rw [v.map_mul, hxval, hinv_val]
    change ((((n : ℝ) * s + -((n : ℝ) * s) : ℝ) : WithTop ℝ) = 0)
    simp
  have hu_mem : uK ∈ exponentialValuationSubring v := by
    change (0 : WithTop ℝ) ≤ v uK
    rw [hu_val]
  let u : exponentialValuationSubring v := ⟨uK, hu_mem⟩
  have hu_subval : v (u : K) = 0 := by
    simpa [u, uK] using hu_val
  have hu_unit : IsUnit u :=
    isUnit_of_exponentialValuation_eq_zero v hu_subval
  have hx_repr : x = u * πR ^ n := by
    apply Subtype.ext
    change (x : K) = ((x : K) * (π ^ n)⁻¹) * (πR : K) ^ n
    rw [hπR, mul_assoc, inv_mul_cancel₀ hpow_ne, mul_one]
  rw [uniformizerPowerIdeal, Ideal.span_singleton_le_iff_mem]
  rcases hu_unit with ⟨uUnit, huUnit⟩
  have hxI' : u * πR ^ n ∈ I := by
    simpa [hx_repr] using hxI
  have hmem :
      ((uUnit⁻¹ : (exponentialValuationSubring v)ˣ) :
          exponentialValuationSubring v) *
        (u * πR ^ n) ∈ I :=
    I.mul_mem_left _ hxI'
  simpa [← huUnit, mul_assoc] using hmem

theorem ideal_exists_min_value_of_nat_indexed_values
    {O α : Type*} [CommRing O] [Preorder α]
    (value : O → α) (weight : ℕ → α) (hweight : Monotone weight)
    (hvalue : ∀ x : O, x ≠ 0 → ∃ n : ℕ, value x = weight n)
    (I : Ideal O) (hI : I ≠ ⊥) :
    ∃ n : ℕ, ∃ x : O,
      x ∈ I ∧ x ≠ 0 ∧ value x = weight n ∧
        ∀ y : O, y ∈ I → y ≠ 0 → weight n ≤ value y := by
  classical
  have hnonzero : ∃ x : O, x ∈ I ∧ x ≠ 0 := by
    by_contra h
    push Not at h
    apply hI
    apply le_antisymm
    · intro x hx
      simp [h x hx]
    · exact bot_le
  let P : ℕ → Prop := fun n => ∃ x : O, x ∈ I ∧ x ≠ 0 ∧ value x = weight n
  have hP : ∃ n : ℕ, P n := by
    rcases hnonzero with ⟨x, hxI, hx0⟩
    rcases hvalue x hx0 with ⟨n, hn⟩
    exact ⟨n, x, hxI, hx0, hn⟩
  let n : ℕ := Nat.find hP
  rcases Nat.find_spec hP with ⟨x, hxI, hx0, hxval⟩
  refine ⟨n, x, hxI, hx0, hxval, ?_⟩
  intro y hyI hy0
  rcases hvalue y hy0 with ⟨m, hm⟩
  have hnm : n ≤ m := Nat.find_min' hP ⟨y, hyI, hy0, hm⟩
  exact (hweight hnm).trans_eq hm.symm

theorem uniformizerPowerIdeal_mem_iff_value_ge
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ)
    (x : exponentialValuationSubring v) :
    x ∈ uniformizerPowerIdeal (primeElementInValuationSubring v hπ) n ↔
      ((n : ℝ) : WithTop ℝ) ≤ v (x : K) := by
  simpa [mul_one] using
    uniformizerPowerIdeal_mem_iff_value_ge_of_pow_value
      (v := v) (π := π) (πR := primeElementInValuationSubring v hπ)
      rfl (s := 1) hπ.1
      (fun n => by
        simpa [mul_one] using primeElementFor_pow_value v hπ n)
      n x

theorem exists_nat_index_of_nonneg_int_multiple
    {a : WithTop ℝ} {s : ℝ} (ha : 0 ≤ a) (hs : 0 < s)
    (h : ∃ m : ℤ, a = (((m : ℝ) * s : ℝ) : WithTop ℝ)) :
    ∃ n : ℕ, a = (((n : ℝ) * s : ℝ) : WithTop ℝ) := by
  rcases h with ⟨m, rfl⟩
  cases m with
  | ofNat n => exact ⟨n, by simp⟩
  | negSucc n =>
      have hmneg : ((Int.negSucc n : ℤ) : ℝ) < 0 := by
        have hcast :
            ((Int.negSucc n : ℤ) : ℝ) = -((n : ℝ) + 1) := by
          norm_num [Int.cast_negSucc]
        rw [hcast]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
      exact False.elim <| (not_lt_of_ge (WithTop.coe_le_coe.mp ha))
        (mul_neg_of_neg_of_pos hmneg hs)

theorem normalizedExponentialValuation_subring_exists_nat_value
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v)
    {x : exponentialValuationSubring v} (hx : (x : K) ≠ 0) :
    ∃ n : ℕ, v (x : K) = ((n : ℝ) : WithTop ℝ) := by
  have hindexed :
      ∃ m : ℤ, v (x : K) = (((m : ℝ) * 1 : ℝ) : WithTop ℝ) := by
    rcases hv.2.1 (x : K) hx with ⟨m, hm⟩
    exact ⟨m, by simpa using hm⟩
  rcases exists_nat_index_of_nonneg_int_multiple x.property zero_lt_one hindexed with
    ⟨n, hn⟩
  exact ⟨n, by simpa using hn⟩

theorem uniformizerPowerIdeal_le_ideal_of_mem_value_eq
    {K : Type*} [Field K] {v : ExponentialValuation K} {π : K}
    (hπ : PrimeElementFor v π)
    {I : Ideal (exponentialValuationSubring v)} {n : ℕ}
    {x : exponentialValuationSubring v}
    (hxI : x ∈ I)
    (hxval : v (x : K) = ((n : ℝ) : WithTop ℝ)) :
    uniformizerPowerIdeal (primeElementInValuationSubring v hπ) n ≤ I := by
  exact
    uniformizerPowerIdeal_le_ideal_of_mem_value_eq_of_pow_value
      (v := v) (π := π) (πR := primeElementInValuationSubring v hπ)
      rfl (s := 1) hπ.1
      (fun n => by
        simpa [mul_one] using primeElementFor_pow_value v hπ n)
      hxI (by simpa [mul_one] using hxval)

theorem nonzero_ideal_eq_uniformizerPowerIdeal
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π)
    (I : Ideal (exponentialValuationSubring v)) (hI : I ≠ ⊥) :
    ∃ n : ℕ,
      I = uniformizerPowerIdeal (primeElementInValuationSubring v hπ) n := by
  have hvalue :
      ∀ x : exponentialValuationSubring v, x ≠ 0 →
        ∃ n : ℕ, v (x : K) = ((n : ℝ) : WithTop ℝ) := by
    intro x hx
    apply normalizedExponentialValuation_subring_exists_nat_value hv
    intro hxK
    exact hx (Subtype.ext hxK)
  rcases ideal_exists_min_value_of_nat_indexed_values
      (value := fun x : exponentialValuationSubring v => v (x : K))
      (weight := fun n : ℕ => ((n : ℝ) : WithTop ℝ))
      (fun _ _ hnm => WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hnm))
      hvalue I hI with
    ⟨n, x, hxI, _hx0, hxval, hmin⟩
  refine ⟨n, le_antisymm ?_ ?_⟩
  · intro y hyI
    rw [uniformizerPowerIdeal_mem_iff_value_ge v hπ n y]
    by_cases hyK0 : (y : K) = 0
    · have hyval_top : v (y : K) = ⊤ := (v.eq_top_iff (y : K)).mpr hyK0
      rw [hyval_top]
      simp
    · have hy0 : y ≠ 0 := by
        intro hy0
        exact hyK0 (by
          simpa using
            congrArg (fun z : exponentialValuationSubring v => (z : K)) hy0)
      exact hmin y hyI hy0
  · exact uniformizerPowerIdeal_le_ideal_of_mem_value_eq hπ hxI hxval

theorem normalizedExponentialValuationSubring_isPrincipalIdealRing
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    IsPrincipalIdealRing (exponentialValuationSubring v) := by
  constructor
  intro I
  by_cases hI : I = ⊥
  · rw [hI]
    exact ⟨0, by simp⟩
  · rcases nonzero_ideal_eq_uniformizerPowerIdeal hv hπ I hI with
      ⟨n, hIn⟩
    refine ⟨(primeElementInValuationSubring v hπ) ^ n, ?_⟩
    rw [hIn, uniformizerPowerIdeal]

theorem normalizedExponentialValuationSubring_isDiscreteValuationRing
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    IsDiscreteValuationRing (exponentialValuationSubring v) := by
  have : IsPrincipalIdealRing (exponentialValuationSubring v) :=
    normalizedExponentialValuationSubring_isPrincipalIdealRing hv hπ
  refine { not_a_field' := ?_ }
  intro hmax
  have hπ_mem :
      primeElementInValuationSubring v hπ ∈
        IsLocalRing.maximalIdeal (exponentialValuationSubring v) :=
    primeElement_mem_maximalIdeal v hπ
  have hπ_bot :
      primeElementInValuationSubring v hπ ∈
        (⊥ : Ideal (exponentialValuationSubring v)) := by
    simpa [hmax] using hπ_mem
  have hπ_zero : primeElementInValuationSubring v hπ = 0 := by
    simpa using hπ_bot
  exact primeElementInValuationSubring_ne_zero v hπ hπ_zero

def discretePrimeElementInValuationSubring
    {K : Type*} [Field K] (v : ExponentialValuation K)
    {π : K} {s : ℝ} (hs : 0 ≤ s) (hπ : v π = (s : WithTop ℝ)) :
    exponentialValuationSubring v :=
  ⟨π, by
    change (0 : WithTop ℝ) ≤ v π
    rw [hπ]
    exact WithTop.coe_le_coe.mpr hs⟩

theorem discretePrimeElement_ne_zero_of_value
    {K : Type*} [Field K] (v : ExponentialValuation K)
    {π : K} {s : ℝ} (hπ : v π = (s : WithTop ℝ)) :
    π ≠ 0 := by
  intro hzero
  have htop : v π = ⊤ := (v.eq_top_iff π).mpr hzero
  rw [hπ] at htop
  simp at htop

theorem discretePrimeElement_pow_value
    {K : Type*} [Field K] (v : ExponentialValuation K)
    {π : K} {s : ℝ} (hπ : v π = (s : WithTop ℝ)) (n : ℕ) :
    v (π ^ n) = (((n : ℝ) * s : ℝ) : WithTop ℝ) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [pow_succ, v.map_mul, ih, hπ]
      change ((((n : ℝ) * s + s : ℝ) : WithTop ℝ) =
        ((((n + 1 : ℕ) : ℝ) * s : ℝ) : WithTop ℝ))
      congr 1
      norm_num [Nat.cast_succ]
      ring

theorem discreteExponentialValuation_subring_exists_nat_value
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {s : ℝ} (hs : 0 < s)
    (hvalues : ∀ x : K, x ≠ 0 → ∃ m : ℤ,
      v x = (((m : ℝ) * s : ℝ) : WithTop ℝ))
    {x : exponentialValuationSubring v} (hx : (x : K) ≠ 0) :
    ∃ n : ℕ, v (x : K) = (((n : ℝ) * s : ℝ) : WithTop ℝ) := by
  exact exists_nat_index_of_nonneg_int_multiple x.property hs (hvalues (x : K) hx)

theorem discrete_uniformizerPowerIdeal_mem_iff_value_ge
    {K : Type*} [Field K] (v : ExponentialValuation K)
    {π : K} {s : ℝ} (hs : 0 < s) (hπ : v π = (s : WithTop ℝ))
    (n : ℕ) (x : exponentialValuationSubring v) :
    x ∈ uniformizerPowerIdeal
        (discretePrimeElementInValuationSubring v (le_of_lt hs) hπ) n ↔
      (((n : ℝ) * s : ℝ) : WithTop ℝ) ≤ v (x : K) := by
  have hπ0 : π ≠ 0 := discretePrimeElement_ne_zero_of_value v hπ
  exact
    uniformizerPowerIdeal_mem_iff_value_ge_of_pow_value
      (v := v) (π := π)
      (πR := discretePrimeElementInValuationSubring v (le_of_lt hs) hπ)
      rfl (s := s) hπ0 (discretePrimeElement_pow_value v hπ) n x

theorem discreteUniformizerPowerIdeal_le_ideal_of_mem_value_eq
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {π : K} {s : ℝ} (hs : 0 < s) (hπ : v π = (s : WithTop ℝ))
    {I : Ideal (exponentialValuationSubring v)} {n : ℕ}
    {x : exponentialValuationSubring v}
    (hxI : x ∈ I)
    (hxval : v (x : K) = (((n : ℝ) * s : ℝ) : WithTop ℝ)) :
    uniformizerPowerIdeal
      (discretePrimeElementInValuationSubring v (le_of_lt hs) hπ) n ≤ I := by
  have hπ0 : π ≠ 0 := discretePrimeElement_ne_zero_of_value v hπ
  exact
    uniformizerPowerIdeal_le_ideal_of_mem_value_eq_of_pow_value
      (v := v) (π := π)
      (πR := discretePrimeElementInValuationSubring v (le_of_lt hs) hπ)
      rfl (s := s) hπ0 (discretePrimeElement_pow_value v hπ) hxI hxval

theorem discreteExponentialValuationSubring_isPrincipalIdealRing
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : DiscreteExponentialValuation v) :
    IsPrincipalIdealRing (exponentialValuationSubring v) := by
  rcases hv with ⟨s, hs, hvalues, π, hπ⟩
  let πR : exponentialValuationSubring v :=
    discretePrimeElementInValuationSubring v (le_of_lt hs) hπ
  constructor
  intro I
  by_cases hI : I = ⊥
  · rw [hI]
    exact ⟨0, by simp⟩
  · have hvalue :
        ∀ x : exponentialValuationSubring v, x ≠ 0 →
          ∃ n : ℕ, v (x : K) = (((n : ℝ) * s : ℝ) : WithTop ℝ) := by
      intro x hx
      apply discreteExponentialValuation_subring_exists_nat_value hs hvalues
      intro hxK
      exact hx (Subtype.ext hxK)
    rcases ideal_exists_min_value_of_nat_indexed_values
        (value := fun x : exponentialValuationSubring v => v (x : K))
        (weight := fun n : ℕ => (((n : ℝ) * s : ℝ) : WithTop ℝ))
        (fun _ _ hnm => WithTop.coe_le_coe.mpr
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnm) (le_of_lt hs)))
        hvalue I hI with ⟨n, x, hxI, _hx0, hxval, hmin⟩
    refine ⟨πR ^ n, le_antisymm ?_ ?_⟩
    · intro y hyI
      change y ∈ uniformizerPowerIdeal πR n
      rw [discrete_uniformizerPowerIdeal_mem_iff_value_ge v hs hπ n y]
      by_cases hyK0 : (y : K) = 0
      · have hyval_top : v (y : K) = ⊤ := (v.eq_top_iff (y : K)).mpr hyK0
        rw [hyval_top]
        simp
      · have hy0 : y ≠ 0 := by
          intro hy0
          exact hyK0 (by
            simpa using
              congrArg (fun z : exponentialValuationSubring v => (z : K)) hy0)
        exact hmin y hyI hy0
    · change uniformizerPowerIdeal πR n ≤ I
      exact discreteUniformizerPowerIdeal_le_ideal_of_mem_value_eq hs hπ hxI hxval

theorem discreteExponentialValuationSubring_isDiscreteValuationRing
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : DiscreteExponentialValuation v) :
    IsDiscreteValuationRing (exponentialValuationSubring v) := by
  rcases hv with ⟨s, hs, hvalues, π, hπ⟩
  have hv' : DiscreteExponentialValuation v :=
    ⟨s, hs, hvalues, π, hπ⟩
  have : IsPrincipalIdealRing (exponentialValuationSubring v) :=
    discreteExponentialValuationSubring_isPrincipalIdealRing hv'
  refine { not_a_field' := ?_ }
  intro hmax
  let πR : exponentialValuationSubring v :=
    discretePrimeElementInValuationSubring v (le_of_lt hs) hπ
  have hπ_mem :
      πR ∈ IsLocalRing.maximalIdeal (exponentialValuationSubring v) := by
    rw [← exponentialMaxIdeal_eq_maximalIdeal v]
    change (0 : WithTop ℝ) < v π
    rw [hπ]
    exact WithTop.coe_lt_coe.mpr hs
  have hπ_bot : πR ∈ (⊥ : Ideal (exponentialValuationSubring v)) := by
    simpa [hmax] using hπ_mem
  have hπ_zero : πR = 0 := by
    simpa using hπ_bot
  have hπ_ne : π ≠ 0 := discretePrimeElement_ne_zero_of_value v hπ
  exact hπ_ne (by
    simpa [πR, discretePrimeElementInValuationSubring] using
      congrArg (fun x : exponentialValuationSubring v => (x : K)) hπ_zero)
end Valuations
end LubinTate
end
end


-- ValuedFieldTheory.Valuation.AbsoluteValue.Theory.Core
section
noncomputable section

open Filter
open scoped BigOperators Topology

namespace LubinTate
namespace Valuations

theorem uniformizerPowerIdeal_primeElement_eq_exponentialMaxIdeal_pow_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    uniformizerPowerIdeal (primeElementInValuationSubring v hπ) n =
      (exponentialMaxIdeal v) ^ n := by
  rw [uniformizerPowerIdeal]
  exact (exponentialMaxIdeal_pow_eq_span_primeElement_pow_of_normalized
    hv hπ n).symm

theorem uniformizerPowerIdeal_primeElement_eq_maximalIdeal_pow_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    uniformizerPowerIdeal (primeElementInValuationSubring v hπ) n =
      (IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n := by
  rw [← exponentialMaxIdeal_eq_maximalIdeal v]
  exact uniformizerPowerIdeal_primeElement_eq_exponentialMaxIdeal_pow_of_normalized
    hv hπ n

noncomputable def residue_addEquiv_maximalIdeal_pow_quotient
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    (exponentialValuationSubring v ⧸
      IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ≃+
      Ideal.map
        (Ideal.Quotient.mk
          ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ (n + 1)))
        ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n) := by
  haveI : IsDiscreteValuationRing (exponentialValuationSubring v) :=
    normalizedExponentialValuationSubring_isDiscreteValuationRing hv hπ
  exact
    (Ideal.quotEquivPowQuotPowSucc
      (IsPrincipalIdealRing.principal
        (IsLocalRing.maximalIdeal (exponentialValuationSubring v)))
      (IsDiscreteValuationRing.not_a_field (exponentialValuationSubring v))
      n).toAddEquiv.trans
      (Ideal.powQuotPowSuccLinearEquivMapMkPowSuccPow
        (IsLocalRing.maximalIdeal (exponentialValuationSubring v)) n).toAddEquiv

noncomputable def residue_addEquiv_uniformizerPowerIdeal_quotient
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    (exponentialValuationSubring v ⧸
      uniformizerPowerIdeal (primeElementInValuationSubring v hπ) 1) ≃+
      Ideal.map
        (Ideal.Quotient.mk
          (uniformizerPowerIdeal (primeElementInValuationSubring v hπ) (n + 1)))
        (uniformizerPowerIdeal (primeElementInValuationSubring v hπ) n) := by
  rw [uniformizerPowerIdeal_primeElement_eq_maximalIdeal_pow_of_normalized hv hπ 1,
    pow_one,
    uniformizerPowerIdeal_primeElement_eq_maximalIdeal_pow_of_normalized hv hπ n,
    uniformizerPowerIdeal_primeElement_eq_maximalIdeal_pow_of_normalized hv hπ (n + 1)]
  exact residue_addEquiv_maximalIdeal_pow_quotient hv hπ n

def uniformizerGradedPiece {O : Type*} [CommRing O] (π : O) (n : ℕ) : Type _ :=
  (uniformizerPowerIdeal π n) ⧸
    (Submodule.comap (uniformizerPowerIdeal π n).subtype
      (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
        Submodule O (uniformizerPowerIdeal π n))

instance uniformizerGradedPieceAddCommGroup
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    AddCommGroup (uniformizerGradedPiece π n) := by
  change AddCommGroup
    ((uniformizerPowerIdeal π n) ⧸
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n)))
  infer_instance

instance uniformizerGradedPieceModule
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    Module O (uniformizerGradedPiece π n) := by
  change Module O
    ((uniformizerPowerIdeal π n) ⧸
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n)))
  infer_instance

def uniformizerGradedPieceConcreteLinearEquiv
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    uniformizerGradedPiece π n ≃ₗ[O]
      ((uniformizerPowerIdeal π n) ⧸
        (Submodule.comap (uniformizerPowerIdeal π n).subtype
          (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
            Submodule O (uniformizerPowerIdeal π n))) := by
  change
    ((uniformizerPowerIdeal π n) ⧸
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n))) ≃ₗ[O]
    ((uniformizerPowerIdeal π n) ⧸
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n)))
  exact LinearEquiv.refl O _

def uniformizerGradedPieceMk
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    uniformizerPowerIdeal π n →ₗ[O] uniformizerGradedPiece π n := by
  change uniformizerPowerIdeal π n →ₗ[O]
    ((uniformizerPowerIdeal π n) ⧸
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n)))
  exact Submodule.mkQ _

@[simp] theorem uniformizerGradedPieceConcreteLinearEquiv_mk
    {O : Type*} [CommRing O] (π : O) (n : ℕ)
    (a : uniformizerPowerIdeal π n) :
    uniformizerGradedPieceConcreteLinearEquiv π n
        (uniformizerGradedPieceMk π n a) =
      Submodule.Quotient.mk a :=
  rfl

theorem uniformizerGradedPieceMk_surjective
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    Function.Surjective (uniformizerGradedPieceMk π n) :=
  Submodule.mkQ_surjective _

protected theorem uniformizerGradedPiece.inductionOn
    {O : Type*} [CommRing O] (π : O) (n : ℕ)
    {motive : uniformizerGradedPiece π n → Prop}
    (q : uniformizerGradedPiece π n)
    (h : ∀ a : uniformizerPowerIdeal π n,
      motive (uniformizerGradedPieceMk π n a)) :
    motive q := by
  change motive
    (show
      (uniformizerPowerIdeal π n) ⧸
        (Submodule.comap (uniformizerPowerIdeal π n).subtype
          (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
            Submodule O (uniformizerPowerIdeal π n)) from q)
  refine Quotient.inductionOn q ?_
  intro a
  exact h a

def uniformizerGradedPieceLinearLift
    {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M]
    (π : O) (n : ℕ)
    (f : uniformizerPowerIdeal π n →ₗ[O] M)
    (h :
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n)) ≤ f.ker) :
    uniformizerGradedPiece π n →ₗ[O] M := by
  change
    ((uniformizerPowerIdeal π n) ⧸
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n))) →ₗ[O] M
  exact
    (Submodule.comap (uniformizerPowerIdeal π n).subtype
      (uniformizerPowerIdeal π (n + 1) : Submodule O O)).liftQ f h

@[simp] theorem uniformizerGradedPieceLinearLift_mk
    {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M]
    (π : O) (n : ℕ)
    (f : uniformizerPowerIdeal π n →ₗ[O] M)
    (h :
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n)) ≤ f.ker)
    (a : uniformizerPowerIdeal π n) :
    uniformizerGradedPieceLinearLift π n f h
        (uniformizerGradedPieceMk π n a) = f a :=
  rfl

theorem uniformizerGradedPieceMk_eq_zero_iff
    {O : Type*} [CommRing O] (π : O) (n : ℕ)
    (a : uniformizerPowerIdeal π n) :
    uniformizerGradedPieceMk π n a = 0 ↔
      a ∈
        (Submodule.comap (uniformizerPowerIdeal π n).subtype
          (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
            Submodule O (uniformizerPowerIdeal π n)) := by
  change
    (Submodule.Quotient.mk a :
      (uniformizerPowerIdeal π n) ⧸
        (Submodule.comap (uniformizerPowerIdeal π n).subtype
          (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
            Submodule O (uniformizerPowerIdeal π n))) = 0 ↔ _
  exact
    Submodule.Quotient.mk_eq_zero
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O))

def HigherUnit {O : Type*} [CommRing O] (π : O) (n : ℕ) (u : Oˣ) : Prop :=
  ∃ a : O, (u : O) = 1 + π ^ n * a

theorem higherUnit_iff_sub_one_mem_powerIdeal {O : Type*} [CommRing O]
    (π : O) (n : ℕ) (u : Oˣ) :
    HigherUnit π n u ↔ (u : O) - 1 ∈ uniformizerPowerIdeal π n := by
  constructor
  · rintro ⟨a, ha⟩
    rw [uniformizerPowerIdeal, Ideal.mem_span_singleton']
    refine ⟨a, ?_⟩
    rw [ha]
    ring
  · intro hu
    rw [uniformizerPowerIdeal, Ideal.mem_span_singleton'] at hu
    rcases hu with ⟨a, ha⟩
    use a
    calc
      (u : O) = 1 + ((u : O) - 1) := by ring
      _ = 1 + a * π ^ n := by rw [← ha]
      _ = 1 + π ^ n * a := by ring

def higherUnitSubgroup {O : Type*} [CommRing O] (π : O) (n : ℕ) : Subgroup Oˣ where
  carrier := {u | HigherUnit π n u}
  one_mem' := by
    use 0
    simp
  mul_mem' := by
    rintro u v ⟨a, ha⟩ ⟨b, hb⟩
    use a + b + π ^ n * a * b
    calc
      ((u * v : Oˣ) : O) = (u : O) * (v : O) := rfl
      _ = (1 + π ^ n * a) * (1 + π ^ n * b) := by rw [ha, hb]
      _ = 1 + π ^ n * (a + b + π ^ n * a * b) := by ring
  inv_mem' := by
    rintro u ⟨a, ha⟩
    use -((u⁻¹ : Oˣ) : O) * a
    have hmul : ((u⁻¹ : Oˣ) : O) * (u : O) = 1 := by
      simp
    calc
      ((u⁻¹ : Oˣ) : O) =
          ((u⁻¹ : Oˣ) : O) * (u : O) -
            ((u⁻¹ : Oˣ) : O) * ((u : O) - 1) := by
        ring
      _ = 1 - ((u⁻¹ : Oˣ) : O) * ((u : O) - 1) := by
        rw [hmul]
      _ = 1 + π ^ n * (-((u⁻¹ : Oˣ) : O) * a) := by
        rw [ha]
        ring

@[simp]
theorem mem_higherUnitSubgroup {O : Type*} [CommRing O]
    {π : O} {n : ℕ} {u : Oˣ} :
    u ∈ higherUnitSubgroup π n ↔ HigherUnit π n u :=
  Iff.rfl

theorem mem_higherUnitSubgroup_iff_sub_one_mem_powerIdeal
    {O : Type*} [CommRing O] {π : O} {n : ℕ} {u : Oˣ} :
    u ∈ higherUnitSubgroup π n ↔ (u : O) - 1 ∈ uniformizerPowerIdeal π n := by
  exact Iff.trans mem_higherUnitSubgroup
    (higherUnit_iff_sub_one_mem_powerIdeal π n u)

theorem mem_higherUnitSubgroup_primeElement_iff_sub_one_mem_maximalIdeal_pow
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) {n : ℕ}
    {u : (exponentialValuationSubring v)ˣ} :
    u ∈ higherUnitSubgroup (primeElementInValuationSubring v hπ) n ↔
      (u : exponentialValuationSubring v) - 1 ∈
        (IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n := by
  rw [mem_higherUnitSubgroup_iff_sub_one_mem_powerIdeal,
    uniformizerPowerIdeal_primeElement_eq_maximalIdeal_pow_of_normalized hv hπ n]

theorem higherUnit_coeff_unique {O : Type*} [CommRing O] [IsDomain O]
    {π : O} {n : ℕ} (hπ0 : π ≠ 0) {u : Oˣ} {a b : O}
    (ha : (u : O) = 1 + π ^ n * a)
    (hb : (u : O) = 1 + π ^ n * b) :
    a = b := by
  have hpow : π ^ n ≠ 0 := pow_ne_zero n hπ0
  have hmul : π ^ n * a = π ^ n * b := by
    have h : 1 + π ^ n * a = 1 + π ^ n * b := by
      rw [← ha, ← hb]
    exact add_left_cancel h
  exact mul_left_cancel₀ hpow hmul

noncomputable def chosenHigherUnitCoeff {O : Type*} [CommRing O]
    (π : O) (n : ℕ) (u : higherUnitSubgroup π n) : O :=
  Classical.choose (show HigherUnit π n (u : Oˣ) from u.property)

theorem chosenHigherUnitCoeff_spec {O : Type*} [CommRing O]
    (π : O) (n : ℕ) (u : higherUnitSubgroup π n) :
    ((u : Oˣ) : O) = 1 + π ^ n * chosenHigherUnitCoeff π n u :=
  Classical.choose_spec (show HigherUnit π n (u : Oˣ) from u.property)

theorem chosenHigherUnitCoeff_eq_of_repr {O : Type*} [CommRing O] [IsDomain O]
    {π : O} {n : ℕ} (hπ0 : π ≠ 0) {u : higherUnitSubgroup π n} {a : O}
    (ha : ((u : Oˣ) : O) = 1 + π ^ n * a) :
    chosenHigherUnitCoeff π n u = a :=
  higherUnit_coeff_unique hπ0 (chosenHigherUnitCoeff_spec π n u) ha

theorem higherUnitSubgroup_succ_le {O : Type*} [CommRing O]
    (π : O) (n : ℕ) :
    higherUnitSubgroup π (n + 1) ≤ higherUnitSubgroup π n := by
  rintro u ⟨a, ha⟩
  use π * a
  calc
    (u : O) = 1 + π ^ (n + 1) * a := ha
    _ = 1 + π ^ n * (π * a) := by
      rw [pow_succ']
      ring

theorem higherUnitSubgroup_zero_eq_top {O : Type*} [CommRing O]
    (π : O) :
    higherUnitSubgroup π 0 = ⊤ := by
  ext u
  constructor
  · intro _
    trivial
  · intro _
    use (u : O) - 1
    calc
      (u : O) = 1 + ((u : O) - 1) := by ring
      _ = 1 + π ^ 0 * ((u : O) - 1) := by ring

theorem higherUnitSubgroup_le_of_le {O : Type*} [CommRing O]
    (π : O) {m n : ℕ} (hmn : m ≤ n) :
    higherUnitSubgroup π n ≤ higherUnitSubgroup π m := by
  rintro u ⟨a, ha⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  use π ^ k * a
  calc
    (u : O) = 1 + π ^ (m + k) * a := ha
    _ = 1 + π ^ m * (π ^ k * a) := by
      rw [pow_add]
      ring

theorem isUnit_one_add_of_mem_maximalIdeal {O : Type*} [CommRing O] [IsLocalRing O]
    {x : O} (hx : x ∈ IsLocalRing.maximalIdeal O) :
    IsUnit (1 + x) := by
  have hx_nonunit : x ∈ nonunits O := (IsLocalRing.mem_maximalIdeal x).mp hx
  have hneg_nonunit : -x ∈ nonunits O := by
    rw [mem_nonunits_iff] at hx_nonunit ⊢
    exact mt (fun h => (IsUnit.neg_iff x).mp h) hx_nonunit
  have hunit : IsUnit (1 - (-x)) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-x) hneg_nonunit
  simpa using hunit

def unitReduction {O : Type*} [CommRing O] (I : Ideal O) : Oˣ →* (O ⧸ I)ˣ :=
  Units.map (Ideal.Quotient.mk I).toMonoidHom

@[simp]
theorem unitReduction_apply {O : Type*} [CommRing O] (I : Ideal O) (u : Oˣ) :
    (unitReduction I u : O ⧸ I) = Ideal.Quotient.mk I (u : O) :=
  rfl

theorem unitReduction_ker_powerIdeal {O : Type*} [CommRing O]
    (π : O) (n : ℕ) :
    (unitReduction (uniformizerPowerIdeal π n)).ker = higherUnitSubgroup π n := by
  ext u
  constructor
  · intro hu
    have hval :
        Ideal.Quotient.mk (uniformizerPowerIdeal π n) (u : O) = 1 := by
      simpa [unitReduction] using congrArg Units.val hu
    have hmem : (u : O) - 1 ∈ uniformizerPowerIdeal π n := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simp [map_sub, hval]
    rw [uniformizerPowerIdeal, Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨a, ha⟩
    use a
    calc
      (u : O) = 1 + ((u : O) - 1) := by ring
      _ = 1 + π ^ n * a := by rw [ha]
  · rintro ⟨a, ha⟩
    rw [MonoidHom.mem_ker]
    ext
    change Ideal.Quotient.mk (uniformizerPowerIdeal π n) (u : O) = 1
    rw [ha]
    rw [← (Ideal.Quotient.mk (uniformizerPowerIdeal π n)).map_one]
    apply Ideal.Quotient.eq.mpr
    have hπ : π ^ n ∈ uniformizerPowerIdeal π n :=
      Ideal.subset_span (by simp)
    simpa using (uniformizerPowerIdeal π n).mul_mem_right a hπ

theorem unitReduction_ker_maximalIdeal_pow_primeElement_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    (unitReduction
      ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n)).ker =
      higherUnitSubgroup (primeElementInValuationSubring v hπ) n := by
  rw [← uniformizerPowerIdeal_primeElement_eq_maximalIdeal_pow_of_normalized hv hπ n]
  exact unitReduction_ker_powerIdeal (primeElementInValuationSubring v hπ) n

theorem unitReduction_surjective_of_isLocalHom {O : Type*} [CommRing O]
    (I : Ideal O) [IsLocalHom (Ideal.Quotient.mk I)] :
    Function.Surjective (unitReduction I) := by
  exact IsLocalRing.surjective_units_map_of_local_ringHom
    (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective inferInstance

theorem unitReduction_isLocalHom_maximalIdeal_pow_of_pos
    {K : Type*} [Field K] (v : ExponentialValuation K)
    {n : ℕ} (hn : 1 ≤ n) :
    IsLocalHom
      (Ideal.Quotient.mk
        ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n)) := by
  have hn0 : n ≠ 0 := by
    omega
  have hpow_le :
      (IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n ≤
        IsLocalRing.maximalIdeal (exponentialValuationSubring v) :=
    Ideal.pow_le_self hn0
  exact
    isLocalHom_of_le_jacobson_bot
      ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n)
      (hpow_le.trans
        (IsLocalRing.maximalIdeal_le_jacobson
          (⊥ : Ideal (exponentialValuationSubring v))))

noncomputable def unitsModPowerIdealEquivOfSurjective {O : Type*} [CommRing O]
    (π : O) (n : ℕ)
    (hsurj : Function.Surjective (unitReduction (uniformizerPowerIdeal π n))) :
    Oˣ ⧸ higherUnitSubgroup π n ≃* (O ⧸ uniformizerPowerIdeal π n)ˣ :=
  (QuotientGroup.quotientMulEquivOfEq
      (unitReduction_ker_powerIdeal π n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (unitReduction (uniformizerPowerIdeal π n)) hsurj)

noncomputable def unitsModPowerIdealEquivOfIsLocalHom {O : Type*} [CommRing O]
    (π : O) (n : ℕ) [IsLocalHom (Ideal.Quotient.mk (uniformizerPowerIdeal π n))] :
    Oˣ ⧸ higherUnitSubgroup π n ≃* (O ⧸ uniformizerPowerIdeal π n)ˣ :=
  unitsModPowerIdealEquivOfSurjective π n
    (unitReduction_surjective_of_isLocalHom (uniformizerPowerIdeal π n))

noncomputable def unitsModMaximalIdealPowEquivOfSurjectiveNormalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ)
    (hsurj : Function.Surjective
      (unitReduction
        ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n))) :
    ((exponentialValuationSubring v)ˣ ⧸
        higherUnitSubgroup (primeElementInValuationSubring v hπ) n) ≃*
      (exponentialValuationSubring v ⧸
        (IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n)ˣ :=
  (QuotientGroup.quotientMulEquivOfEq
      (unitReduction_ker_maximalIdeal_pow_primeElement_of_normalized
        hv hπ n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (unitReduction
        ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n))
      hsurj)

noncomputable def unitsModMaximalIdealPowEquivOfNormalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) {n : ℕ} (hn : 1 ≤ n) :
    ((exponentialValuationSubring v)ˣ ⧸
        higherUnitSubgroup (primeElementInValuationSubring v hπ) n) ≃*
      (exponentialValuationSubring v ⧸
        (IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n)ˣ := by
  letI : IsLocalHom
      (Ideal.Quotient.mk
        ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n)) :=
    unitReduction_isLocalHom_maximalIdeal_pow_of_pos v hn
  exact unitsModMaximalIdealPowEquivOfSurjectiveNormalized hv hπ n
    (unitReduction_surjective_of_isLocalHom
      ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n))

theorem uniformizerPowerIdeal_le_span_singleton {O : Type*} [CommRing O]
    {π : O} {n : ℕ} (hn : 1 ≤ n) :
    uniformizerPowerIdeal π n ≤ Ideal.span ({π} : Set O) := by
  cases n with
  | zero => cases hn
  | succ n =>
      rw [uniformizerPowerIdeal, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨π ^ n, by simp [pow_succ, mul_comm]⟩

theorem uniformizerPowerIdeal_le_jacobson_bot {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) :
    uniformizerPowerIdeal π n ≤ Ideal.jacobson (⊥ : Ideal O) := by
  have hmax : (Ideal.span ({π} : Set O)).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hπ
  have hspan : Ideal.span ({π} : Set O) = IsLocalRing.maximalIdeal O :=
    IsLocalRing.eq_maximalIdeal hmax
  exact (uniformizerPowerIdeal_le_span_singleton (π := π) hn).trans
    (by rw [hspan]; exact IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal O))

theorem unitReduction_isLocalHom_of_dvr {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) :
    IsLocalHom (Ideal.Quotient.mk (uniformizerPowerIdeal π n)) :=
  isLocalHom_of_le_jacobson_bot (uniformizerPowerIdeal π n)
    (uniformizerPowerIdeal_le_jacobson_bot hπ hn)

noncomputable def higherUnitCoeffModHom {O : Type*}
    [CommRing O] [IsDomain O] {π : O} (hπ0 : π ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    higherUnitSubgroup π n →*
      Multiplicative (O ⧸ Ideal.span ({π} : Set O)) where
  toFun u :=
    Multiplicative.ofAdd
      (Ideal.Quotient.mk (Ideal.span ({π} : Set O)) (chosenHigherUnitCoeff π n u))
  map_one' := by
    apply Multiplicative.ofAdd.injective
    change Ideal.Quotient.mk (Ideal.span ({π} : Set O))
        (chosenHigherUnitCoeff π n (1 : higherUnitSubgroup π n)) = 0
    have hcoeff :
        chosenHigherUnitCoeff π n (1 : higherUnitSubgroup π n) = 0 := by
      apply chosenHigherUnitCoeff_eq_of_repr hπ0
      simp
    rw [hcoeff]
    simp
  map_mul' u v := by
    apply Multiplicative.ofAdd.injective
    let I : Ideal O := Ideal.span ({π} : Set O)
    let cu : O := chosenHigherUnitCoeff π n u
    let cv : O := chosenHigherUnitCoeff π n v
    let cuv : O := chosenHigherUnitCoeff π n (u * v)
    have hu : ((u : Oˣ) : O) = 1 + π ^ n * cu :=
      chosenHigherUnitCoeff_spec π n u
    have hv : ((v : Oˣ) : O) = 1 + π ^ n * cv :=
      chosenHigherUnitCoeff_spec π n v
    have hrepr : (((u * v : higherUnitSubgroup π n) : Oˣ) : O) =
        1 + π ^ n * (cu + cv + π ^ n * cu * cv) := by
      calc
        (((u * v : higherUnitSubgroup π n) : Oˣ) : O) =
            ((u : Oˣ) : O) * ((v : Oˣ) : O) := rfl
        _ = (1 + π ^ n * cu) * (1 + π ^ n * cv) := by rw [hu, hv]
        _ = 1 + π ^ n * (cu + cv + π ^ n * cu * cv) := by ring
    have hcuv : cuv = cu + cv + π ^ n * cu * cv :=
      chosenHigherUnitCoeff_eq_of_repr hπ0 hrepr
    change Ideal.Quotient.mk I cuv =
      Ideal.Quotient.mk I cu + Ideal.Quotient.mk I cv
    rw [hcuv]
    change Ideal.Quotient.mk I (cu + cv + π ^ n * cu * cv) =
      Ideal.Quotient.mk I (cu + cv)
    apply Ideal.Quotient.eq.mpr
    have hpow_mem : π ^ n * cu * cv ∈ I := by
      have hbase : π ^ n ∈ uniformizerPowerIdeal π n :=
        Ideal.subset_span (by simp)
      have hmem' : π ^ n * (cu * cv) ∈ I :=
        uniformizerPowerIdeal_le_span_singleton (π := π) hn
          ((uniformizerPowerIdeal π n).mul_mem_right (cu * cv) hbase)
      simpa [mul_assoc] using hmem'
    have hdiff : (cu + cv + π ^ n * cu * cv) - (cu + cv) = π ^ n * cu * cv := by
      ring
    simpa [I, hdiff]
      using hpow_mem

theorem higherUnitCoeffModHom_ker {O : Type*}
    [CommRing O] [IsDomain O] {π : O} (hπ0 : π ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    (higherUnitCoeffModHom (O := O) hπ0 n hn).ker =
      Subgroup.comap (higherUnitSubgroup π n).subtype
        (higherUnitSubgroup π (n + 1)) := by
  ext u
  constructor
  · intro hu
    have hzero :
        Ideal.Quotient.mk (Ideal.span ({π} : Set O)) (chosenHigherUnitCoeff π n u) = 0 := by
      simpa [higherUnitCoeffModHom] using congrArg Multiplicative.toAdd hu
    have hmem : chosenHigherUnitCoeff π n u ∈ Ideal.span ({π} : Set O) := by
      exact Ideal.Quotient.eq_zero_iff_mem.mp hzero
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨b, hb⟩
    change (u : Oˣ) ∈ higherUnitSubgroup π (n + 1)
    use b
    calc
      ((u : Oˣ) : O) = 1 + π ^ n * chosenHigherUnitCoeff π n u :=
        chosenHigherUnitCoeff_spec π n u
      _ = 1 + π ^ (n + 1) * b := by
        rw [hb]
        rw [pow_succ']
        ring
  · intro hu
    rw [MonoidHom.mem_ker]
    apply Multiplicative.ofAdd.injective
    change Ideal.Quotient.mk (Ideal.span ({π} : Set O)) (chosenHigherUnitCoeff π n u) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    change (u : Oˣ) ∈ higherUnitSubgroup π (n + 1) at hu
    rcases hu with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    apply chosenHigherUnitCoeff_eq_of_repr hπ0
    calc
      ((u : Oˣ) : O) = 1 + π ^ (n + 1) * b := hb
      _ = 1 + π ^ n * (π * b) := by
        rw [pow_succ']
        ring

theorem higherUnitCoeffModHom_surjective {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) (n : ℕ) (hn : 1 ≤ n) :
    Function.Surjective (higherUnitCoeffModHom (O := O) hπ.ne_zero n hn) := by
  intro y
  refine Multiplicative.rec ?_ y
  intro yadd
  refine Quotient.inductionOn yadd ?_
  intro a
  have hx_mem : π ^ n * a ∈ IsLocalRing.maximalIdeal O := by
    rw [hπ.maximalIdeal_eq]
    have hbase : π ^ n ∈ uniformizerPowerIdeal π n :=
      Ideal.subset_span (by simp)
    exact uniformizerPowerIdeal_le_span_singleton (π := π) hn
      ((uniformizerPowerIdeal π n).mul_mem_right a hbase)
  have hunit : IsUnit (1 + π ^ n * a) :=
    isUnit_one_add_of_mem_maximalIdeal hx_mem
  let u0 : Oˣ := hunit.unit
  have hu0 : (u0 : O) = 1 + π ^ n * a := hunit.unit_spec
  let u : higherUnitSubgroup π n :=
    ⟨u0, ⟨a, hu0⟩⟩
  refine ⟨u, ?_⟩
  apply Multiplicative.ofAdd.injective
  change Ideal.Quotient.mk (Ideal.span ({π} : Set O)) (chosenHigherUnitCoeff π n u) =
    Ideal.Quotient.mk (Ideal.span ({π} : Set O)) a
  rw [chosenHigherUnitCoeff_eq_of_repr hπ.ne_zero]
  exact hu0

noncomputable def higherUnitOneAdd {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) (n : ℕ) (hn : 1 ≤ n) (a : O) :
    higherUnitSubgroup π n :=
  let hmem : π ^ n * a ∈ IsLocalRing.maximalIdeal O := by
    rw [hπ.maximalIdeal_eq]
    have hbase : π ^ n ∈ uniformizerPowerIdeal π n :=
      Ideal.subset_span (by simp)
    exact uniformizerPowerIdeal_le_span_singleton (π := π) hn
      ((uniformizerPowerIdeal π n).mul_mem_right a hbase)
  let hunit : IsUnit (1 + π ^ n * a) :=
    isUnit_one_add_of_mem_maximalIdeal hmem
  ⟨hunit.unit, ⟨a, hunit.unit_spec⟩⟩

theorem higherUnitOneAdd_val {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) (n : ℕ) (hn : 1 ≤ n) (a : O) :
    (((higherUnitOneAdd hπ n hn a : higherUnitSubgroup π n) : Oˣ) : O) =
      1 + π ^ n * a := by
  simp [higherUnitOneAdd]

theorem chosenHigherUnitCoeff_oneAdd {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) (n : ℕ) (hn : 1 ≤ n) (a : O) :
    chosenHigherUnitCoeff π n (higherUnitOneAdd hπ n hn a) = a :=
  chosenHigherUnitCoeff_eq_of_repr hπ.ne_zero
    (higherUnitOneAdd_val hπ n hn a)

theorem higherUnitCoeffModHom_oneAdd {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) (n : ℕ) (hn : 1 ≤ n) (a : O) :
    higherUnitCoeffModHom (O := O) hπ.ne_zero n hn
      (higherUnitOneAdd hπ n hn a) =
        Multiplicative.ofAdd
          (Ideal.Quotient.mk (Ideal.span ({π} : Set O)) a) := by
  change
    Multiplicative.ofAdd
        (Ideal.Quotient.mk (Ideal.span ({π} : Set O))
          (chosenHigherUnitCoeff π n (higherUnitOneAdd hπ n hn a))) =
      Multiplicative.ofAdd
        (Ideal.Quotient.mk (Ideal.span ({π} : Set O)) a)
  rw [chosenHigherUnitCoeff_oneAdd]

theorem higherUnitCoeffModHom_apply_of_repr {O : Type*}
    [CommRing O] [IsDomain O] {π : O} (hπ0 : π ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {u : higherUnitSubgroup π n} {a : O}
    (ha : ((u : Oˣ) : O) = 1 + π ^ n * a) :
    higherUnitCoeffModHom (O := O) hπ0 n hn u =
      Multiplicative.ofAdd
        (Ideal.Quotient.mk (Ideal.span ({π} : Set O)) a) := by
  change
    Multiplicative.ofAdd
        (Ideal.Quotient.mk (Ideal.span ({π} : Set O))
          (chosenHigherUnitCoeff π n u)) =
      Multiplicative.ofAdd
        (Ideal.Quotient.mk (Ideal.span ({π} : Set O)) a)
  rw [chosenHigherUnitCoeff_eq_of_repr hπ0 ha]

noncomputable def higherUnitGradedPieceMulEquivResidue {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) (n : ℕ) (hn : 1 ≤ n) :
    ((higherUnitSubgroup π n) ⧸
      Subgroup.comap (higherUnitSubgroup π n).subtype
        (higherUnitSubgroup π (n + 1))) ≃*
      Multiplicative (O ⧸ Ideal.span ({π} : Set O)) :=
  (QuotientGroup.quotientMulEquivOfEq
      (higherUnitCoeffModHom_ker (O := O) hπ.ne_zero n hn).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (higherUnitCoeffModHom (O := O) hπ.ne_zero n hn)
      (higherUnitCoeffModHom_surjective hπ n hn))

theorem units_reduction_kernel
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    (unitReduction (uniformizerPowerIdeal π n)).ker = higherUnitSubgroup π n :=
  unitReduction_ker_powerIdeal π n

theorem units_reduction_surjective
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (unitReduction (uniformizerPowerIdeal π n)) := by
  let : IsLocalHom (Ideal.Quotient.mk (uniformizerPowerIdeal π n)) :=
    unitReduction_isLocalHom_of_dvr hπ hn
  exact unitReduction_surjective_of_isLocalHom (uniformizerPowerIdeal π n)

noncomputable def units_quotient_equiv
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) :
    Oˣ ⧸ higherUnitSubgroup π n ≃* (O ⧸ uniformizerPowerIdeal π n)ˣ := by
  exact unitsModPowerIdealEquivOfSurjective π n
    (units_reduction_surjective hπ hn)

@[simp]
theorem units_quotient_equiv_mk
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) (u : Oˣ) :
    units_quotient_equiv hπ hn (QuotientGroup.mk u) =
      unitReduction (uniformizerPowerIdeal π n) u := by
  change QuotientGroup.kerLift (unitReduction (uniformizerPowerIdeal π n))
      ((QuotientGroup.quotientMulEquivOfEq
        (unitReduction_ker_powerIdeal π n).symm) (QuotientGroup.mk u)) =
    unitReduction (uniformizerPowerIdeal π n) u
  rw [QuotientGroup.quotientMulEquivOfEq_mk]
  exact QuotientGroup.kerLift_mk (unitReduction (uniformizerPowerIdeal π n)) u

theorem higher_unit_coeff_kernel
    {O : Type*} [CommRing O] [IsDomain O]
    {π : O} (hπ0 : π ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (higherUnitCoeffModHom (O := O) hπ0 n hn).ker =
      Subgroup.comap (higherUnitSubgroup π n).subtype
        (higherUnitSubgroup π (n + 1)) :=
  higherUnitCoeffModHom_ker (O := O) hπ0 n hn

theorem higher_unit_coeff_surjective
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (higherUnitCoeffModHom (O := O) hπ.ne_zero n hn) :=
  higherUnitCoeffModHom_surjective hπ n hn

noncomputable def higher_unit_graded_equiv
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) :
    Additive
      ((higherUnitSubgroup π n) ⧸
        Subgroup.comap (higherUnitSubgroup π n).subtype
          (higherUnitSubgroup π (n + 1))) ≃+
      (O ⧸ Ideal.span ({π} : Set O)) :=
  MulEquiv.toAdditiveLeft
    (higherUnitGradedPieceMulEquivResidue hπ n hn)

end Valuations
end LubinTate

end
end


-- ValuedFieldTheory.Valuation.AbsoluteValue.Nonarchimedean
section
noncomputable section

open Filter
open scoped Topology

namespace AbsoluteValue

private theorem finset_sum_le
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    {ι : Type*} (s : Finset ι) (f : ι → K) :
    v (s.sum f) ≤ s.sum (fun i => v (f i)) := by
  classical
  refine Finset.induction_on s ?empty ?insert
  · simp
  · intro i s his ih
    rw [Finset.sum_insert his, Finset.sum_insert his]
    exact (v.add_le (f i) (s.sum f)).trans
      (by
        simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left ih (v (f i)))

private theorem nat_bound_ge_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {C : ℝ}
    (hC : ∀ n : ℕ, v (n : K) ≤ C) :
    1 ≤ C := by
  simpa using hC 1

private theorem add_pow_le_of_bounded_nat
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {C : ℝ}
    (hC : ∀ n : ℕ, v (n : K) ≤ C) (x y : K) (n : ℕ) :
    v ((x + y) ^ n) ≤
      ((n + 1 : ℕ) : ℝ) * C * (max (v x) (v y)) ^ n := by
  classical
  let M : ℝ := max (v x) (v y)
  have hC_nonneg : 0 ≤ C :=
    (zero_le_one : (0 : ℝ) ≤ 1).trans
      (nat_bound_ge_one v hC)
  have hM_nonneg : 0 ≤ M :=
    (v.nonneg x).trans (le_max_left (v x) (v y))
  have hsum_le :
      v ((Finset.range (n + 1)).sum
          (fun m => x ^ m * y ^ (n - m) * (n.choose m : K))) ≤
        (Finset.range (n + 1)).sum
          (fun m => v (x ^ m * y ^ (n - m) * (n.choose m : K))) :=
    finset_sum_le v (Finset.range (n + 1))
      (fun m => x ^ m * y ^ (n - m) * (n.choose m : K))
  have hterm :
      ∀ m ∈ Finset.range (n + 1),
        v (x ^ m * y ^ (n - m) * (n.choose m : K)) ≤ C * M ^ n := by
    intro m hm
    have hmle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hxpow : v (x ^ m) ≤ M ^ m := by
      rw [map_pow]
      exact pow_le_pow_left₀ (v.nonneg x) (le_max_left (v x) (v y)) m
    have hypow : v (y ^ (n - m)) ≤ M ^ (n - m) := by
      rw [map_pow]
      exact pow_le_pow_left₀ (v.nonneg y) (le_max_right (v x) (v y)) (n - m)
    have hxy :
        v (x ^ m) * v (y ^ (n - m)) ≤ M ^ m * M ^ (n - m) :=
      mul_le_mul hxpow hypow (v.nonneg (y ^ (n - m))) (pow_nonneg hM_nonneg m)
    have hchoose : v ((n.choose m : ℕ) : K) ≤ C := hC (n.choose m)
    calc
      v (x ^ m * y ^ (n - m) * (n.choose m : K))
          = v (x ^ m) * v (y ^ (n - m)) * v ((n.choose m : ℕ) : K) := by
              rw [map_mul, map_mul]
      _ ≤ (M ^ m * M ^ (n - m)) * C := by
              exact mul_le_mul hxy hchoose
                (v.nonneg ((n.choose m : ℕ) : K))
                (mul_nonneg (pow_nonneg hM_nonneg m)
                  (pow_nonneg hM_nonneg (n - m)))
      _ = C * M ^ n := by
              rw [← pow_add, Nat.add_sub_of_le hmle]
              ring
  calc
    v ((x + y) ^ n)
        = v ((Finset.range (n + 1)).sum
            (fun m => x ^ m * y ^ (n - m) * (n.choose m : K))) := by
            rw [add_pow]
    _ ≤ (Finset.range (n + 1)).sum
          (fun m => v (x ^ m * y ^ (n - m) * (n.choose m : K))) := hsum_le
    _ ≤ (Finset.range (n + 1)).sum (fun _m => C * M ^ n) :=
          Finset.sum_le_sum hterm
    _ = ((n + 1 : ℕ) : ℝ) * C * M ^ n := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private theorem tendsto_linear_bound_rpow_inv
    {C : ℝ} (hC : 0 < C) :
    Tendsto
      (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)))
      atTop (𝓝 1) := by
  have hCroot :
      Tendsto (fun n : ℕ => C ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun t : ℝ => C ^ t) 0 :=
      Real.continuousAt_const_rpow hC.ne'
    have hzero : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hroot := hcont.tendsto.comp hzero
    change Tendsto (fun n : ℕ => C ^ ((n : ℝ)⁻¹)) atTop (𝓝 (C ^ (0 : ℝ))) at hroot
    simpa [Real.rpow_zero] using hroot
  have hshiftReal :
      Tendsto (fun x : ℝ => x ^ ((1 : ℝ) / (1 * x + (-1)))) atTop (𝓝 1) :=
    tendsto_rpow_div_mul_add 1 1 (-1) zero_ne_one
  have hshiftNat :
      Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ ((n : ℝ)⁻¹)))
        atTop (𝓝 1) := by
    have hnatshift : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    refine (hshiftReal.comp hnatshift).congr' ?_
    exact Eventually.of_forall fun n => by
      simp [Nat.cast_add, Nat.cast_one, one_div, add_assoc]
  have htarget :
      Tendsto
        (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)))
        atTop (𝓝 (1 * 1)) := by
    refine (hshiftNat.mul hCroot).congr' ?_
    exact Eventually.of_forall fun n => by
      have hn_nonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) := by positivity
      have hmul :=
        (Real.mul_rpow (z := ((n : ℝ)⁻¹)) hn_nonneg (le_of_lt hC)).symm
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  simpa using htarget

private theorem add_le_root_bound_of_bounded_nat
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {C : ℝ}
    (hC : ∀ n : ℕ, v (n : K) ≤ C) (x y : K)
    {n : ℕ} (hn : n ≠ 0) :
    v (x + y) ≤
      ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)) *
        max (v x) (v y) := by
  classical
  let M : ℝ := max (v x) (v y)
  have hC_pos : 0 < C :=
    zero_lt_one.trans_le (nat_bound_ge_one v hC)
  have hM_nonneg : 0 ≤ M :=
    (v.nonneg x).trans (le_max_left (v x) (v y))
  by_cases hMzero : M = 0
  · have hx_le_zero : v x ≤ 0 := by
      simpa [M, hMzero] using (le_max_left (v x) (v y))
    have hy_le_zero : v y ≤ 0 := by
      simpa [M, hMzero] using (le_max_right (v x) (v y))
    have hxzero : x = 0 := (v.eq_zero).mp (le_antisymm hx_le_zero (v.nonneg x))
    have hyzero : y = 0 := (v.eq_zero).mp (le_antisymm hy_le_zero (v.nonneg y))
    simp [hxzero, hyzero]
  · have hpow :
        (v (x + y)) ^ n ≤ ((n + 1 : ℕ) : ℝ) * C * M ^ n := by
      simpa [map_pow, M] using add_pow_le_of_bounded_nat v hC x y n
    have hright_nonneg :
        0 ≤ ((n + 1 : ℕ) : ℝ) * C * M ^ n := by
      exact mul_nonneg
        (mul_nonneg (by positivity) (le_of_lt hC_pos))
        (pow_nonneg hM_nonneg n)
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hroot :
        v (x + y) ≤
          (((n + 1 : ℕ) : ℝ) * C * M ^ n) ^ ((n : ℝ)⁻¹) := by
      rw [Real.le_rpow_inv_iff_of_pos (v.nonneg (x + y)) hright_nonneg hn_pos]
      simpa [Real.rpow_natCast] using hpow
    calc
      v (x + y)
          ≤ (((n + 1 : ℕ) : ℝ) * C * M ^ n) ^ ((n : ℝ)⁻¹) := hroot
      _ = ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)) * M := by
            have hcoef_nonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) * C :=
              mul_nonneg (by positivity) (le_of_lt hC_pos)
            rw [Real.mul_rpow hcoef_nonneg (pow_nonneg hM_nonneg n)]
            rw [Real.pow_rpow_inv_natCast hM_nonneg hn]
      _ = ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)) *
            max (v x) (v y) := by
            rfl

private theorem isNonarchimedean_of_bounded_nat
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : ∃ C : ℝ, ∀ n : ℕ, v (n : K) ≤ C) :
    IsNonarchimedean (v : K → ℝ) := by
  rcases hnonarch with ⟨C, hC⟩
  have hC_pos : 0 < C :=
    zero_lt_one.trans_le (nat_bound_ge_one v hC)
  intro x y
  let M : ℝ := max (v x) (v y)
  have hlim :
      Tendsto
        (fun n : ℕ =>
          ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)) * M)
        atTop (𝓝 M) := by
    simpa using
      (tendsto_linear_bound_rpow_inv hC_pos).mul
        (tendsto_const_nhds (x := M))
  have heventually :
      ∀ᶠ n : ℕ in atTop,
        v (x + y) ≤
          ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)) * M := by
    refine eventually_atTop.2 ⟨1, ?_⟩
    intro n hn
    exact add_le_root_bound_of_bounded_nat
      (v := v) hC x y (n := n) (by omega)
  have hle :
      v (x + y) ≤ M :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim heventually
  simpa [M] using hle

theorem isNonarchimedean_iff_bounded_nat
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    IsNonarchimedean (v : K → ℝ) ↔
      ∃ C : ℝ, ∀ n : ℕ, v (n : K) ≤ C := by
  constructor
  · intro h
    exact ⟨1, fun n => h.apply_natCast_le_one (by simp) (by simp)⟩
  · exact isNonarchimedean_of_bounded_nat v

end AbsoluteValue

end
end


-- ValuedFieldTheory.Valuation.Topology.Models
section
universe u v

namespace WithTopology

variable {X : Type u} {t : TopologicalSpace X}

def homeomorph {α : Type u} {topology : TopologicalSpace α} :
    @Homeomorph (WithTopology α topology) α
      (inferInstance : TopologicalSpace (WithTopology α topology)) topology where
  toEquiv := WithTopology.equiv α topology
  continuous_toFun := continuous_ofTopology topology
  continuous_invFun := continuous_toTopology topology

theorem tendsto_nhds_iff {ι : Type v} {l : Filter ι}
    {f : ι → WithTopology X t} {x : WithTopology X t} :
    Filter.Tendsto f l (nhds x) ↔
      Filter.Tendsto (fun i => (f i).ofTopology) l
        (@nhds X t x.ofTopology) := by
  have h :=
    (homeomorph (α := X) (topology := t)).isEmbedding.tendsto_nhds_iff
    (f := f) (l := l) (y := x)
  exact h

end WithTopology
end


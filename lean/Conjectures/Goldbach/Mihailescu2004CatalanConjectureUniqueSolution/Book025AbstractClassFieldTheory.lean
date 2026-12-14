import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book018AbstractClassFieldTheory

-- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.FiniteNormQuotient
section
universe u

namespace ClassFormation

open KummerTheory

open CyclicCohomology

noncomputable section

section finiteNorms

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

def finiteNormSubgroup (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    AddSubgroup (ambientFixedAddSubgroup A K) :=
  (relativeNorm A K L hLK).range

def FiniteNormQuotient (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :=
  ambientFixedAddSubgroup A K ⧸ finiteNormSubgroup A K L hLK

instance finiteNormQuotientAddCommGroup
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    AddCommGroup (FiniteNormQuotient A K L hLK) := by
  unfold FiniteNormQuotient
  infer_instance

def finiteNormQuotientConcreteEquiv
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    FiniteNormQuotient A K L hLK ≃+
      ambientFixedAddSubgroup A K ⧸ finiteNormSubgroup A K L hLK := by
  unfold FiniteNormQuotient
  exact AddEquiv.refl _

def finiteNormClassHom
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    ambientFixedAddSubgroup A K →+ FiniteNormQuotient A K L hLK := by
  unfold FiniteNormQuotient
  exact QuotientAddGroup.mk' (finiteNormSubgroup A K L hLK)

def finiteNormClass
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : ambientFixedAddSubgroup A K) :
    FiniteNormQuotient A K L hLK :=
  finiteNormClassHom A K L hLK a

@[simp]
theorem finiteNormClass_zero
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    finiteNormClass A K L hLK 0 = 0 := by
  exact map_zero (finiteNormClassHom A K L hLK)

@[simp]
theorem finiteNormClass_add
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a b : ambientFixedAddSubgroup A K) :
    finiteNormClass A K L hLK (a + b) =
      finiteNormClass A K L hLK a + finiteNormClass A K L hLK b := by
  exact map_add (finiteNormClassHom A K L hLK) a b

@[simp]
theorem finiteNormClass_sub
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a b : ambientFixedAddSubgroup A K) :
    finiteNormClass A K L hLK (a - b) =
      finiteNormClass A K L hLK a - finiteNormClass A K L hLK b := by
  exact map_sub (finiteNormClassHom A K L hLK) a b

@[simp]
theorem finiteNormClass_nsmul
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (n : ℕ) (a : ambientFixedAddSubgroup A K) :
    finiteNormClass A K L hLK (n • a) =
      n • finiteNormClass A K L hLK a := by
  exact map_nsmul (finiteNormClassHom A K L hLK) n a

@[simp]
theorem finiteNormQuotientConcreteEquiv_finiteNormClass
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : ambientFixedAddSubgroup A K) :
    finiteNormQuotientConcreteEquiv A K L hLK
        (finiteNormClass A K L hLK a) =
      QuotientAddGroup.mk' (finiteNormSubgroup A K L hLK) a := by
  rfl

@[simp]
theorem finiteNormClass_eq_zero_iff
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : ambientFixedAddSubgroup A K) :
    finiteNormClass A K L hLK a = 0 ↔
      a ∈ finiteNormSubgroup A K L hLK := by
  unfold finiteNormClass finiteNormClassHom FiniteNormQuotient
  exact QuotientAddGroup.eq_zero_iff _

theorem finiteNormClass_surjective
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    Function.Surjective (finiteNormClass A K L hLK) := by
  intro q
  change ambientFixedAddSubgroup A K ⧸
    finiteNormSubgroup A K L hLK at q
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective
    (finiteNormSubgroup A K L hLK) q
  exact ⟨a, rfl⟩

theorem FiniteNormQuotient.induction_on
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    {motive : FiniteNormQuotient A K L hLK → Prop}
    (q : FiniteNormQuotient A K L hLK)
    (h : ∀ a, motive (finiteNormClass A K L hLK a)) : motive q := by
  obtain ⟨a, rfl⟩ := finiteNormClass_surjective A K L hLK q
  exact h a

def finiteNormQuotientLift
    {B : Type*} [AddCommGroup B]
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (f : ambientFixedAddSubgroup A K →+ B)
    (hf : finiteNormSubgroup A K L hLK ≤ f.ker) :
    FiniteNormQuotient A K L hLK →+ B := by
  unfold FiniteNormQuotient
  exact QuotientAddGroup.lift (finiteNormSubgroup A K L hLK) f hf

@[simp]
theorem finiteNormQuotientLift_finiteNormClass
    {B : Type*} [AddCommGroup B]
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (f : ambientFixedAddSubgroup A K →+ B)
    (hf : finiteNormSubgroup A K L hLK ≤ f.ker)
    (a : ambientFixedAddSubgroup A K) :
    finiteNormQuotientLift A K L hLK f hf
        (finiteNormClass A K L hLK a) = f a := by
  rfl

theorem finiteNormQuotient_degree_nsmul_eq_zero
    (A : Rep ℤ G) (E : DegreeData.FiniteAbstractExtension G)
    (q : FiniteNormQuotient A E.base E.field E.below) :
    (E.degree : ℕ) • q = 0 := by
  refine FiniteNormQuotient.induction_on A E.base E.field E.below (motive := fun z => (E.degree : ℕ) • z = 0) q ?_
  intro a
  unfold finiteNormClass
  rw [← map_nsmul]
  apply (finiteNormClass_eq_zero_iff A E.base E.field E.below _).2
  refine ⟨fixedFieldInclusion A E.base E.field E.below a, ?_⟩
  exact relativeNorm_fixedFieldInclusion A E a

end finiteNorms

section finiteIntermediateField

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace DegreeData

def fieldAsMaximalUnramifiedIntermediate (D : DegreeData G)
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    FiniteIntermediateField (D.maximalUnramifiedField L) K where
  field := L
  above := D.maximalUnramifiedField_le L
  below := hLK
  finite := hfinite

end DegreeData

end finiteIntermediateField

section quotientMaps

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace DegreeData

theorem maximalUnramifiedNormSubgroup_le_finiteNormSubgroup
    (D : DegreeData G) (A : Rep ℤ G)
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    D.maximalUnramifiedNormSubgroup A K L ≤
      finiteNormSubgroup A K L hLK := by
  rw [D.maximalUnramifiedNormSubgroup_eq_infiniteNormSubgroup]
  rw [infiniteNormSubgroup]
  refine iInf_le_of_le (D.fieldAsMaximalUnramifiedIntermediate K L hLK) ?_
  rfl

theorem maximalUnramifiedNormSubgroup_le_finiteNormClassHom_ker
    (D : DegreeData G) (A : Rep ℤ G)
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    D.maximalUnramifiedNormSubgroup A K L ≤
      (finiteNormClassHom A K L hLK).ker := by
  intro a ha
  exact (finiteNormClass_eq_zero_iff A K L hLK a).2
    (D.maximalUnramifiedNormSubgroup_le_finiteNormSubgroup A K L hLK ha)

def maximalUnramifiedToFiniteNormQuotient
    (D : DegreeData G) (A : Rep ℤ G)
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    D.MaximalUnramifiedNormQuotient A K L →+
      FiniteNormQuotient A K L hLK :=
  D.maximalUnramifiedNormQuotientLift A K L
    (finiteNormClassHom A K L hLK)
    (D.maximalUnramifiedNormSubgroup_le_finiteNormClassHom_ker A K L hLK)

@[simp]
theorem maximalUnramifiedToFiniteNormQuotient_maximalUnramifiedNormClass
    (D : DegreeData G) (A : Rep ℤ G)
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : ambientFixedAddSubgroup A K) :
    D.maximalUnramifiedToFiniteNormQuotient A K L hLK
        (D.maximalUnramifiedNormClass A K L a) =
      finiteNormClass A K L hLK a := by
  exact D.maximalUnramifiedNormQuotientLift_maximalUnramifiedNormClass
    A K L (finiteNormClassHom A K L hLK)
    (D.maximalUnramifiedNormSubgroup_le_finiteNormClassHom_ker A K L hLK) a

end DegreeData

end quotientMaps

end
end ClassFormation
end


-- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.FiniteGaloisSubextension
section
namespace ClassFormation

open KummerTheory

open CyclicCohomology

noncomputable section

universe u

section GroupOnly

variable {G : Type u} [Group G] [TopologicalSpace G]

structure FiniteGaloisSubextension (K : ClosedSubgroup G) where

  field : ClosedSubgroup G

  below : field.toSubgroup ≤ K.toSubgroup

  normal : (extensionSubgroup K field below).Normal

  finite : Finite (K.toSubgroup ⧸ extensionSubgroup K field below)

namespace FiniteGaloisSubextension

variable {K : ClosedSubgroup G}

def toGaloisSubextension (L : FiniteGaloisSubextension K) :
    DegreeData.GaloisSubextension K where
  field := L.field
  below := L.below
  normal := L.normal

def toFiniteAbstractExtension (L : FiniteGaloisSubextension K) :
    DegreeData.FiniteAbstractExtension G where
  field := L.field
  base := K
  below := L.below
  finiteQuotient := L.finite

def extensionQuotient (L : FiniteGaloisSubextension K) : Type u :=
  K.toSubgroup ⧸ extensionSubgroup K L.field L.below

def IsUnramified (L : FiniteGaloisSubextension K) (D : DegreeData G) : Prop :=
  L.toFiniteAbstractExtension.IsUnramified D

def IsTotallyRamified (L : FiniteGaloisSubextension K)
    (D : DegreeData G) : Prop :=
  L.toFiniteAbstractExtension.IsTotallyRamified D

instance extensionSubgroup_normalInstance (L : FiniteGaloisSubextension K) :
    (extensionSubgroup K L.field L.below).Normal :=
  L.normal

instance extensionQuotient_groupInstance (L : FiniteGaloisSubextension K) :
    Group L.extensionQuotient := by
  change Group
    (K.toSubgroup ⧸ extensionSubgroup K L.field L.below)
  infer_instance

instance extensionQuotient_finiteInstance (L : FiniteGaloisSubextension K) :
    Finite L.extensionQuotient :=
  L.finite

def extensionQuotientMulEquiv (L : FiniteGaloisSubextension K) :
    L.extensionQuotient ≃*
      (K.toSubgroup ⧸ extensionSubgroup K L.field L.below) :=
  MulEquiv.refl _

def extensionQuotientMk (L : FiniteGaloisSubextension K) :
    K.toSubgroup →* L.extensionQuotient :=
  QuotientGroup.mk' (extensionSubgroup K L.field L.below)

@[simp]
theorem extensionQuotientMk_apply (L : FiniteGaloisSubextension K)
    (k : K.toSubgroup) :
    L.extensionQuotientMulEquiv (L.extensionQuotientMk k) =
      (QuotientGroup.mk k :
        K.toSubgroup ⧸ extensionSubgroup K L.field L.below) :=
  rfl

@[simp]
theorem extensionQuotientMk_eq_one_iff (L : FiniteGaloisSubextension K)
    (k : K.toSubgroup) :
    L.extensionQuotientMk k = 1 ↔
      k ∈ extensionSubgroup K L.field L.below := by
  constructor
  · intro h
    apply (QuotientGroup.eq_one_iff k).1
    calc
      (QuotientGroup.mk k :
          K.toSubgroup ⧸ extensionSubgroup K L.field L.below) =
          L.extensionQuotientMulEquiv (L.extensionQuotientMk k) :=
        (L.extensionQuotientMk_apply k).symm
      _ = L.extensionQuotientMulEquiv 1 := congrArg L.extensionQuotientMulEquiv h
      _ = 1 := L.extensionQuotientMulEquiv.map_one
  · intro hk
    apply L.extensionQuotientMulEquiv.injective
    rw [L.extensionQuotientMk_apply, L.extensionQuotientMulEquiv.map_one]
    exact (QuotientGroup.eq_one_iff k).2 hk

theorem extensionQuotientMk_surjective (L : FiniteGaloisSubextension K) :
    Function.Surjective L.extensionQuotientMk := by
  intro q
  obtain ⟨k, hk⟩ := QuotientGroup.mk'_surjective
    (extensionSubgroup K L.field L.below) (L.extensionQuotientMulEquiv q)
  refine ⟨k, L.extensionQuotientMulEquiv.injective ?_⟩
  rw [L.extensionQuotientMk_apply]
  exact hk

def toGaloisExtensionQuotientMulEquiv (L : FiniteGaloisSubextension K) :
    L.extensionQuotient ≃* L.toGaloisSubextension.extensionQuotient :=
  L.extensionQuotientMulEquiv.trans
    L.toGaloisSubextension.extensionQuotientMulEquiv.symm

protected theorem extensionQuotient_inductionOn
    (L : FiniteGaloisSubextension K) {motive : L.extensionQuotient → Prop}
    (q : L.extensionQuotient)
    (mk : ∀ k : K.toSubgroup, motive (L.extensionQuotientMk k)) :
    motive q := by
  exact @Quotient.inductionOn' K.toSubgroup
    (QuotientGroup.leftRel (extensionSubgroup K L.field L.below))
    motive q mk

@[simp]
theorem toGaloisSubextension_isUnramified_iff
    (L : FiniteGaloisSubextension K) (D : DegreeData G) :
    L.toGaloisSubextension.IsUnramified D ↔ L.IsUnramified D :=
  Iff.rfl

@[simp]
theorem toGaloisSubextension_isTotallyRamified_iff
    (L : FiniteGaloisSubextension K) (D : DegreeData G) :
    L.toGaloisSubextension.IsTotallyRamified D ↔ L.IsTotallyRamified D :=
  Iff.rfl

theorem isUnramified_toGaloisSubextension
    (L : FiniteGaloisSubextension K) (D : DegreeData G)
    (hL : L.IsUnramified D) :
    L.toGaloisSubextension.IsUnramified D :=
  (L.toGaloisSubextension_isUnramified_iff D).2 hL

theorem isTotallyRamified_toGaloisSubextension
    (L : FiniteGaloisSubextension K) (D : DegreeData G)
    (hL : L.IsTotallyRamified D) :
    L.toGaloisSubextension.IsTotallyRamified D :=
  (L.toGaloisSubextension_isTotallyRamified_iff D).2 hL

theorem isUnramified_iff_inertia_le (L : FiniteGaloisSubextension K)
    (D : DegreeData G) :
    L.IsUnramified D ↔
      K.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤ L.field.toSubgroup :=
  L.toFiniteAbstractExtension.isUnramified_iff_inertia_le D

theorem isTotallyRamified_iff_image_le (L : FiniteGaloisSubextension K)
    (D : DegreeData G) :
    L.IsTotallyRamified D ↔
      K.toSubgroup.map D.degree.toMonoidHom ≤
        L.field.toSubgroup.map D.degree.toMonoidHom :=
  L.toFiniteAbstractExtension.isTotallyRamified_iff_image_le D

noncomputable def toFiniteAbstractFieldExtension
    {K : FiniteAbstractField G} (L : FiniteGaloisSubextension K.field) :
    FiniteAbstractFieldExtension G := by
  letI : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field L.below) :=
    L.finite
  exact FiniteAbstractFieldExtension.ofInclusion L.field K L.below

theorem finite_extension_trans
    {P L K : ClosedSubgroup G}
    (hPL : P.toSubgroup ≤ L.toSubgroup)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hPLfinite : Finite
      (L.toSubgroup ⧸ extensionSubgroup L P hPL)]
    [hLKfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    Finite (K.toSubgroup ⧸ extensionSubgroup K P (hPL.trans hLK)) := by
  have hPL0 : P.toSubgroup.relIndex L.toSubgroup ≠ 0 := by
    rw [Subgroup.relIndex]
    exact @Subgroup.index_ne_zero_of_finite L.toSubgroup _
      (extensionSubgroup L P hPL) hPLfinite
  have hLK0 : L.toSubgroup.relIndex K.toSubgroup ≠ 0 := by
    rw [Subgroup.relIndex]
    exact @Subgroup.index_ne_zero_of_finite K.toSubgroup _
      (extensionSubgroup K L hLK) hLKfinite
  apply Nat.finite_of_card_ne_zero
  change (extensionSubgroup K P (hPL.trans hLK)).index ≠ 0
  simpa [Subgroup.relIndex] using
    Subgroup.relIndex_ne_zero_trans hPL0 hLK0

theorem finite_extension_over_intermediate
    {P M K : ClosedSubgroup G}
    (hPK : P.toSubgroup ≤ K.toSubgroup)
    (hMK : M.toSubgroup ≤ K.toSubgroup)
    (hPM : P.toSubgroup ≤ M.toSubgroup)
    [hPKfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K P hPK)] :
    Finite (M.toSubgroup ⧸ extensionSubgroup M P hPM) := by
  have hPK0 : P.toSubgroup.relIndex K.toSubgroup ≠ 0 := by
    rw [Subgroup.relIndex]
    exact @Subgroup.index_ne_zero_of_finite K.toSubgroup _
      (extensionSubgroup K P hPK) hPKfinite
  have hPM0 : P.toSubgroup.relIndex M.toSubgroup ≠ 0 := by
    intro hzero
    have hmul := Subgroup.relIndex_mul_relIndex
      P.toSubgroup M.toSubgroup K.toSubgroup hPM hMK
    rw [hzero, zero_mul] at hmul
    exact hPK0 hmul.symm
  apply Nat.finite_of_card_ne_zero
  change (extensionSubgroup M P hPM).index ≠ 0
  simpa [Subgroup.relIndex] using hPM0

theorem finite_intermediate_extension
    {P M K : ClosedSubgroup G}
    (hPK : P.toSubgroup ≤ K.toSubgroup)
    (hPM : P.toSubgroup ≤ M.toSubgroup)
    (hMK : M.toSubgroup ≤ K.toSubgroup)
    [hPKfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K P hPK)] :
    Finite (K.toSubgroup ⧸ extensionSubgroup K M hMK) := by
  have hPK0 : P.toSubgroup.relIndex K.toSubgroup ≠ 0 := by
    rw [Subgroup.relIndex]
    exact @Subgroup.index_ne_zero_of_finite K.toSubgroup _
      (extensionSubgroup K P hPK) hPKfinite
  have hMK0 : M.toSubgroup.relIndex K.toSubgroup ≠ 0 := by
    intro hzero
    have hmul := Subgroup.relIndex_mul_relIndex
      P.toSubgroup M.toSubgroup K.toSubgroup hPM hMK
    rw [hzero, mul_zero] at hmul
    exact hPK0 hmul.symm
  apply Nat.finite_of_card_ne_zero
  change (extensionSubgroup K M hMK).index ≠ 0
  simpa [Subgroup.relIndex] using hMK0

def baseChange (M : FiniteGaloisSubextension K) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup) : FiniteGaloisSubextension L where
  field := L ⊓ M.field
  below := inf_le_left
  normal := by
    let f : L.toSubgroup →* K.toSubgroup := Subgroup.inclusion hLK
    have heq : extensionSubgroup L (L ⊓ M.field) inf_le_left =
        (extensionSubgroup K M.field M.below).comap f := by
      ext x
      rw [mem_extensionSubgroup_iff, Subgroup.mem_comap,
        mem_extensionSubgroup_iff]
      change (x : G) ∈ L ⊓ M.field ↔ (x : G) ∈ M.field
      exact ⟨fun hx => hx.2, fun hx => ⟨x.property, hx⟩⟩
    rw [heq]
    let : (extensionSubgroup K M.field M.below).Normal := M.normal
    infer_instance
  finite := by
    let f : L.toSubgroup →* K.toSubgroup := Subgroup.inclusion hLK
    let E := extensionSubgroup K M.field M.below
    have heq : extensionSubgroup L (L ⊓ M.field) inf_le_left = E.comap f := by
      ext x
      rw [mem_extensionSubgroup_iff, Subgroup.mem_comap]
      dsimp only [E, f, Subgroup.inclusion]
      rw [mem_extensionSubgroup_iff]
      change (x : G) ∈ L ⊓ M.field ↔ (x : G) ∈ M.field
      exact ⟨fun hx => hx.2, fun hx => ⟨x.property, hx⟩⟩
    let : Finite (K.toSubgroup ⧸ E) := M.finite
    let : E.Normal := M.normal
    have hE0 : E.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have hrel0 : E.relIndex f.range ≠ 0 := by
      intro hzero
      have hdvd : E.relIndex f.range ∣ E.index :=
        E.relIndex_dvd_index_of_normal f.range
      rw [hzero, zero_dvd_iff] at hdvd
      exact hE0 hdvd
    apply Nat.finite_of_card_ne_zero
    change (extensionSubgroup L (L ⊓ M.field) inf_le_left).index ≠ 0
    rw [heq, E.index_comap f]
    exact hrel0

def refl (K : ClosedSubgroup G) : FiniteGaloisSubextension K where
  field := K
  below := le_rfl
  normal := by
    have htop : extensionSubgroup K K le_rfl = ⊤ := by
      rw [eq_top_iff]
      intro x _
      exact x.2
    rw [htop]
    infer_instance
  finite := by
    have htop : extensionSubgroup K K le_rfl = ⊤ := by
      rw [eq_top_iff]
      intro x _
      exact x.2
    rw [htop]
    infer_instance

def compositum (L₁ L₂ : FiniteGaloisSubextension K) :
    FiniteGaloisSubextension K where
  field := L₁.field ⊓ L₂.field
  below := fun _ h => L₁.below h.1
  normal := by
    have heq : extensionSubgroup K (L₁.field ⊓ L₂.field)
        (fun _ h => L₁.below h.1) =
        extensionSubgroup K L₁.field L₁.below ⊓
          extensionSubgroup K L₂.field L₂.below := by
      ext k
      simp only [Subgroup.mem_inf, mem_extensionSubgroup_iff]
      constructor
      · intro hk
        exact ⟨hk.1, hk.2⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨h₁, h₂⟩
    rw [heq]
    let : (extensionSubgroup K L₁.field L₁.below).Normal := L₁.normal
    let : (extensionSubgroup K L₂.field L₂.below).Normal := L₂.normal
    infer_instance
  finite := by
    have heq : extensionSubgroup K (L₁.field ⊓ L₂.field)
        (fun _ h => L₁.below h.1) =
        extensionSubgroup K L₁.field L₁.below ⊓
          extensionSubgroup K L₂.field L₂.below := by
      ext k
      simp only [Subgroup.mem_inf, mem_extensionSubgroup_iff]
      constructor
      · intro hk
        exact ⟨hk.1, hk.2⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨h₁, h₂⟩
    let : (extensionSubgroup K L₁.field L₁.below).FiniteIndex :=
      @Subgroup.finiteIndex_of_finite_quotient K.toSubgroup _
        (extensionSubgroup K L₁.field L₁.below) L₁.finite
    let : (extensionSubgroup K L₂.field L₂.below).FiniteIndex :=
      @Subgroup.finiteIndex_of_finite_quotient K.toSubgroup _
        (extensionSubgroup K L₂.field L₂.below) L₂.finite
    rw [heq]
    exact Subgroup.finite_quotient_of_finiteIndex

theorem compositum_le_left (L₁ L₂ : FiniteGaloisSubextension K) :
    (L₁.compositum L₂).field.toSubgroup ≤ L₁.field.toSubgroup :=
  inf_le_left

theorem compositum_le_right (L₁ L₂ : FiniteGaloisSubextension K) :
    (L₁.compositum L₂).field.toSubgroup ≤ L₂.field.toSubgroup :=
  inf_le_right

end FiniteGaloisSubextension

end GroupOnly

section Representation

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace FiniteGaloisSubextension

variable {K : ClosedSubgroup G}

theorem finiteNormSubgroup_compositum_le_left
    (A : Rep ℤ G) (L₁ L₂ : FiniteGaloisSubextension K) :
    letI := (L₁.compositum L₂).finite
    letI := L₁.finite
    finiteNormSubgroup A K (L₁.compositum L₂).field
        (L₁.compositum L₂).below ≤
      finiteNormSubgroup A K L₁.field L₁.below := by
  let P := L₁.compositum L₂
  let hPL₁ := L₁.compositum_le_left L₂
  let : Finite (K.toSubgroup ⧸
      extensionSubgroup K P.field P.below) := P.finite
  let : Finite (K.toSubgroup ⧸
      extensionSubgroup K L₁.field L₁.below) := L₁.finite
  have hPKindex : P.field.toSubgroup.relIndex K.toSubgroup ≠ 0 := by
    rw [Subgroup.relIndex]
    exact Subgroup.index_ne_zero_of_finite
  have hPLindex : P.field.toSubgroup.relIndex L₁.field.toSubgroup ≠ 0 := by
    intro hzero
    have hmul := Subgroup.relIndex_mul_relIndex
      P.field.toSubgroup L₁.field.toSubgroup K.toSubgroup hPL₁ L₁.below
    rw [hzero, zero_mul] at hmul
    exact hPKindex hmul.symm
  let hPLfinite : Finite (L₁.field.toSubgroup ⧸
      extensionSubgroup L₁.field P.field hPL₁) := by
    apply Nat.finite_of_card_ne_zero
    change (extensionSubgroup L₁.field P.field hPL₁).index ≠ 0
    simpa [Subgroup.relIndex] using hPLindex
  let T : DegreeData.FiniteTower G := {
    top := P.field
    middle := L₁.field
    base := K
    top_le_middle := hPL₁
    middle_le_base := L₁.below
    finiteTopQuotient := hPLfinite
    finiteBaseQuotient := L₁.finite }
  rintro x ⟨a, rfl⟩
  refine ⟨relativeNorm A L₁.field P.field hPL₁ a, ?_⟩
  exact T.norm_trans_apply A a

theorem finiteNormSubgroup_compositum_le_right
    (A : Rep ℤ G) (L₁ L₂ : FiniteGaloisSubextension K) :
    letI := (L₁.compositum L₂).finite
    letI := L₂.finite
    finiteNormSubgroup A K (L₁.compositum L₂).field
        (L₁.compositum L₂).below ≤
      finiteNormSubgroup A K L₂.field L₂.below := by
  simpa [compositum, inf_comm] using
    finiteNormSubgroup_compositum_le_left A L₂ L₁

end FiniteGaloisSubextension

end Representation

end
end ClassFormation
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.Norm.Quotients
section
namespace LocalFieldTheory

noncomputable section

universe u v

namespace DiscreteValuationField
namespace ValuedNorm

variable {G : Type u} {H : Type v} [Group G] [Group H]
variable {vG : MultiplicativeIntegerValuation G}
variable {vH : MultiplicativeIntegerValuation H}
variable (N : ValuedNorm vG vH)

@[simp] theorem valuation_apply (x : H) :
    vG.val (N.toHom x) = (N.residueDegree : ℤ) * vH.val x :=
  N.valuation_formula x

@[simp] theorem valuation_apply_div (x y : H) :
    vG.val (N.toHom (x / y)) =
      (N.residueDegree : ℤ) * (vH.val x - vH.val y) := by
  rw [N.valuation_apply, vH.val_div]

@[simp] theorem valuation_apply_uniformizer_zpow {ϖH : H}
    (hϖH : vH.IsUniformizer ϖH) (n : ℤ) :
    vG.val (N.toHom (ϖH ^ n)) = (N.residueDegree : ℤ) * n := by
  rw [N.valuation_apply, vH.val_uniformizer_zpow hϖH n]

@[simp] theorem valuation_apply_uniformizer_pow {ϖH : H}
    (hϖH : vH.IsUniformizer ϖH) (n : ℕ) :
    vG.val (N.toHom (ϖH ^ n)) = (N.residueDegree : ℤ) * (n : ℤ) := by
  rw [N.valuation_apply, vH.val_uniformizer_pow hϖH n]

@[simp] theorem valuation_apply_zeroSubgroup_mul_uniformizer_zpow
    {ϖH u : H} (hϖH : vH.IsUniformizer ϖH)
    (hu : u ∈ vH.zeroSubgroup) (n : ℤ) :
    vG.val (N.toHom (u * ϖH ^ n)) = (N.residueDegree : ℤ) * n := by
  rw [N.valuation_apply, vH.valuation_uniformizer_normal_form hϖH hu n]

@[simp] theorem valuation_apply_zeroSubgroup_mul_uniformizer_pow
    {ϖH u : H} (hϖH : vH.IsUniformizer ϖH)
    (hu : u ∈ vH.zeroSubgroup) (n : ℕ) :
    vG.val (N.toHom (u * ϖH ^ n)) =
      (N.residueDegree : ℤ) * (n : ℤ) := by
  rw [N.valuation_apply]
  have hv := vH.valuation_uniformizer_normal_form hϖH hu (n : ℤ)
  simpa using congrArg (fun m : ℤ => (N.residueDegree : ℤ) * m) hv

@[simp] theorem valuationHom_apply_norm (x : H) :
    vG.valuationHom (N.toHom x) =
      vH.valuationHom x ^ (N.residueDegree : ℤ) := by
  rw [MultiplicativeIntegerValuation.valuationHom_apply,
    N.valuation_apply,
    MultiplicativeIntegerValuation.valuationHom_apply,
    mul_comm (N.residueDegree : ℤ) (vH.val x),
    Int.ofAdd_mul]

@[simp] theorem toAdd_valuationHom_apply_norm (x : H) :
    Multiplicative.toAdd (vG.valuationHom (N.toHom x)) =
      (N.residueDegree : ℤ) *
        Multiplicative.toAdd (vH.valuationHom x) := by
  rw [N.valuationHom_apply_norm, Int.toAdd_zpow,
    MultiplicativeIntegerValuation.valuationHom_apply, toAdd_ofAdd,
    mul_comm (vH.val x) (N.residueDegree : ℤ)]

@[simp] theorem valuationHom_apply_norm_div (x y : H) :
    vG.valuationHom (N.toHom (x / y)) =
      vH.valuationHom (x / y) ^ (N.residueDegree : ℤ) :=
  N.valuationHom_apply_norm (x / y)

theorem maps_zeroSubgroup {x : H} (hx : x ∈ vH.zeroSubgroup) :
    N.toHom x ∈ vG.zeroSubgroup := by
  rw [MultiplicativeIntegerValuation.mem_zeroSubgroup_iff,
    N.valuation_apply,
    (MultiplicativeIntegerValuation.mem_zeroSubgroup_iff vH x).mp hx,
    mul_zero]

def normSubgroup : Subgroup G :=
  N.toHom.range

theorem residueDegree_dvd_valuation_of_mem_normSubgroup
    {x : G} (hx : x ∈ N.normSubgroup) :
    (N.residueDegree : ℤ) ∣ vG.val x := by
  rcases hx with ⟨y, rfl⟩
  exact ⟨vH.val y, N.valuation_apply y⟩

theorem exists_normSubgroup_val_eq_residueDegree_mul_of_uniformizer
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH) (n : ℤ) :
    ∃ x : G, x ∈ N.normSubgroup ∧
      vG.val x = (N.residueDegree : ℤ) * n :=
  ⟨N.toHom (ϖH ^ n),
    (MonoidHom.mem_range (f := N.toHom)).2 ⟨ϖH ^ n, rfl⟩,
    N.valuation_apply_uniformizer_zpow hϖH n⟩

theorem exists_normSubgroup_val_eq_iff_residueDegree_dvd_of_uniformizer
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH) (m : ℤ) :
    (∃ x : G, x ∈ N.normSubgroup ∧ vG.val x = m) ↔
      (N.residueDegree : ℤ) ∣ m := by
  constructor
  · rintro ⟨x, hx, hxm⟩
    rw [← hxm]
    exact N.residueDegree_dvd_valuation_of_mem_normSubgroup hx
  · rintro ⟨n, hm⟩
    rcases
      N.exists_normSubgroup_val_eq_residueDegree_mul_of_uniformizer hϖH n
        with ⟨x, hx, hvx⟩
    exact ⟨x, hx, by rw [hvx, ← hm]⟩

theorem valuationHom_mem_integerMultipleSubgroup_of_mem_normSubgroup
    {x : G} (hx : x ∈ N.normSubgroup) :
    vG.valuationHom x ∈ integerMultipleSubgroup (N.residueDegree : ℤ) := by
  rw [mem_integerMultipleSubgroup_iff,
    MultiplicativeIntegerValuation.valuationHom_apply,
    toAdd_ofAdd]
  exact N.residueDegree_dvd_valuation_of_mem_normSubgroup hx

theorem valuationHom_norm_mem_integerMultipleSubgroup (x : H) :
    vG.valuationHom (N.toHom x) ∈
      integerMultipleSubgroup (N.residueDegree : ℤ) :=
  N.valuationHom_mem_integerMultipleSubgroup_of_mem_normSubgroup
    ((MonoidHom.mem_range (f := N.toHom)).2 ⟨x, rfl⟩)

@[simp] theorem coe_quotientZeroSubgroupEquivValueSubgroup_norm_mk
    (x : H) :
    ((vG.quotientZeroSubgroupEquivValueSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup (N.toHom x)) : vG.valueSubgroup) :
      Multiplicative ℤ) =
      vH.valuationHom x ^ (N.residueDegree : ℤ) := by
  rw [MultiplicativeIntegerValuation.coe_quotientZeroSubgroupEquivValueSubgroup_mk]
  exact N.valuationHom_apply_norm x

@[simp] theorem toAdd_quotientZeroSubgroupEquivValueSubgroup_norm_mk
    (x : H) :
    Multiplicative.toAdd
      (((vG.quotientZeroSubgroupEquivValueSubgroup
          (QuotientGroup.mk' vG.zeroSubgroup (N.toHom x)) : vG.valueSubgroup) :
        Multiplicative ℤ)) =
      (N.residueDegree : ℤ) * vH.val x := by
  rw [N.coe_quotientZeroSubgroupEquivValueSubgroup_norm_mk,
    Int.toAdd_zpow,
    MultiplicativeIntegerValuation.valuationHom_apply, toAdd_ofAdd,
    mul_comm (vH.val x) (N.residueDegree : ℤ)]

theorem quotientZeroSubgroup_value_mem_integerMultipleSubgroup_of_mem_normSubgroup
    {x : G} (hx : x ∈ N.normSubgroup) :
    ((vG.quotientZeroSubgroupEquivValueSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup x) : vG.valueSubgroup) :
      Multiplicative ℤ) ∈
      integerMultipleSubgroup (N.residueDegree : ℤ) := by
  change (N.residueDegree : ℤ) ∣
    Multiplicative.toAdd
      (((vG.quotientZeroSubgroupEquivValueSubgroup
          (QuotientGroup.mk' vG.zeroSubgroup x) : vG.valueSubgroup) :
        Multiplicative ℤ))
  rw [vG.toAdd_quotientZeroSubgroupEquivValueSubgroup_mk]
  exact N.valuationHom_mem_integerMultipleSubgroup_of_mem_normSubgroup hx

theorem quotientZeroSubgroup_value_norm_mem_integerMultipleSubgroup
    (x : H) :
    ((vG.quotientZeroSubgroupEquivValueSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup (N.toHom x)) : vG.valueSubgroup) :
      Multiplicative ℤ) ∈
      integerMultipleSubgroup (N.residueDegree : ℤ) :=
  N.quotientZeroSubgroup_value_mem_integerMultipleSubgroup_of_mem_normSubgroup
    ((MonoidHom.mem_range (f := N.toHom)).2 ⟨x, rfl⟩)

theorem quotientZeroSubgroup_value_div_mem_integerMultipleSubgroup_of_div_mem_normSubgroup
    {x y : G} (hxy : x / y ∈ N.normSubgroup) :
    ((vG.quotientZeroSubgroupEquivValueSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup (x / y)) : vG.valueSubgroup) :
      Multiplicative ℤ) ∈
      integerMultipleSubgroup (N.residueDegree : ℤ) :=
  N.quotientZeroSubgroup_value_mem_integerMultipleSubgroup_of_mem_normSubgroup
    hxy

theorem residueDegree_dvd_valuation_difference_of_div_mem_normSubgroup
    {x y : G} (hxy : x / y ∈ N.normSubgroup) :
    (N.residueDegree : ℤ) ∣ vG.val x - vG.val y := by
  have h := N.residueDegree_dvd_valuation_of_mem_normSubgroup hxy
  simpa [vG.val_div] using h

theorem exists_valuation_difference_eq_residueDegree_mul_of_div_mem_normSubgroup
    {x y : G} (hxy : x / y ∈ N.normSubgroup) :
    ∃ n : ℤ, vG.val x - vG.val y = (N.residueDegree : ℤ) * n :=
  N.residueDegree_dvd_valuation_difference_of_div_mem_normSubgroup hxy

theorem exists_valuation_difference_eq_mul_residueDegree_of_div_mem_normSubgroup
    {x y : G} (hxy : x / y ∈ N.normSubgroup) :
    ∃ n : ℤ, vG.val x - vG.val y = n * (N.residueDegree : ℤ) := by
  rcases
    N.exists_valuation_difference_eq_residueDegree_mul_of_div_mem_normSubgroup
      hxy with ⟨n, hn⟩
  exact ⟨n, by rw [hn, mul_comm]⟩

theorem valuation_difference_eq_residueDegree_mul_of_norm_eq_div
    {x y : G} {z : H} (hz : N.toHom z = x / y) :
    vG.val x - vG.val y = (N.residueDegree : ℤ) * vH.val z := by
  calc
    vG.val x - vG.val y = vG.val (x / y) := (vG.val_div x y).symm
    _ = vG.val (N.toHom z) := by rw [← hz]
    _ = (N.residueDegree : ℤ) * vH.val z := N.valuation_apply z

theorem valuation_difference_eq_mul_residueDegree_of_norm_eq_div
    {x y : G} {z : H} (hz : N.toHom z = x / y) :
    vG.val x - vG.val y = vH.val z * (N.residueDegree : ℤ) := by
  rw [N.valuation_difference_eq_residueDegree_mul_of_norm_eq_div hz,
    mul_comm]

theorem exists_zeroSubgroup_mul_norm_uniformizer_zpow_eq_of_mem_normSubgroup
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    {x : G} (hx : x ∈ N.normSubgroup) :
    ∃ u : G, u ∈ vG.zeroSubgroup ∧
      ∃ n : ℤ, x = u * N.toHom (ϖH ^ n) := by
  rcases N.residueDegree_dvd_valuation_of_mem_normSubgroup hx with ⟨n, hn⟩
  have hval :
      vG.val x = vG.val (N.toHom (ϖH ^ n)) := by
    rw [N.valuation_apply_uniformizer_zpow hϖH n, hn]
  rcases vG.exists_zeroSubgroup_mul_eq_of_val_eq hval with ⟨u, hu, hux⟩
  exact ⟨u, hu, n, hux.symm⟩

theorem mem_normSubgroup_of_residueDegree_dvd_val_of_zeroSubgroup_le
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup)
    {x : G} (hx : (N.residueDegree : ℤ) ∣ vG.val x) :
    x ∈ N.normSubgroup := by
  rcases hx with ⟨n, hn⟩
  have hval :
      vG.val x = vG.val (N.toHom (ϖH ^ n)) := by
    rw [N.valuation_apply_uniformizer_zpow hϖH n, hn]
  rcases vG.exists_zeroSubgroup_mul_eq_of_val_eq hval with ⟨u, hu, hux⟩
  have hu_norm : u ∈ N.normSubgroup := hzero hu
  have hnorm : u * N.toHom (ϖH ^ n) ∈ N.normSubgroup :=
    N.normSubgroup.mul_mem hu_norm
      ((MonoidHom.mem_range (f := N.toHom)).2 ⟨ϖH ^ n, rfl⟩)
  simpa [← hux] using hnorm

theorem mem_normSubgroup_iff_residueDegree_dvd_val_of_zeroSubgroup_le
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x : G) :
    x ∈ N.normSubgroup ↔ (N.residueDegree : ℤ) ∣ vG.val x := by
  constructor
  · exact N.residueDegree_dvd_valuation_of_mem_normSubgroup
  · exact N.mem_normSubgroup_of_residueDegree_dvd_val_of_zeroSubgroup_le
      hϖH hzero

theorem div_mem_normSubgroup_iff_residueDegree_dvd_valuation_difference_of_zeroSubgroup_le
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x y : G) :
    x / y ∈ N.normSubgroup ↔
      (N.residueDegree : ℤ) ∣ vG.val x - vG.val y := by
  rw [N.mem_normSubgroup_iff_residueDegree_dvd_val_of_zeroSubgroup_le
      hϖH hzero (x / y),
    vG.val_div]

theorem div_mem_normSubgroup_iff_inv_mul_mem_normSubgroup
    [(N.normSubgroup).Normal] (x y : G) :
    x / y ∈ N.normSubgroup ↔ y⁻¹ * x ∈ N.normSubgroup := by
  simpa [div_eq_mul_inv] using
    ((inferInstance : (N.normSubgroup).Normal).mem_comm_iff
      (a := x) (b := y⁻¹))

theorem inv_mul_mem_normSubgroup_iff_div_mem_normSubgroup
    [(N.normSubgroup).Normal] (x y : G) :
    y⁻¹ * x ∈ N.normSubgroup ↔ x / y ∈ N.normSubgroup :=
  (N.div_mem_normSubgroup_iff_inv_mul_mem_normSubgroup x y).symm

theorem inv_mul_mem_normSubgroup_iff_residueDegree_dvd_valuation_difference_of_zeroSubgroup_le
    [(N.normSubgroup).Normal]
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x y : G) :
    y⁻¹ * x ∈ N.normSubgroup ↔
      (N.residueDegree : ℤ) ∣ vG.val x - vG.val y := by
  rw [N.inv_mul_mem_normSubgroup_iff_div_mem_normSubgroup x y,
    N.div_mem_normSubgroup_iff_residueDegree_dvd_valuation_difference_of_zeroSubgroup_le
      hϖH hzero x y]

def valueModResidueDegreeHom :
    G →* Multiplicative ℤ ⧸ integerMultipleSubgroup (N.residueDegree : ℤ) :=
  (QuotientGroup.mk'
      (integerMultipleSubgroup (N.residueDegree : ℤ))).comp
    vG.valuationHom

@[simp] theorem valueModResidueDegreeHom_apply (x : G) :
    N.valueModResidueDegreeHom x =
      QuotientGroup.mk' (integerMultipleSubgroup (N.residueDegree : ℤ))
        (vG.valuationHom x) :=
  rfl

theorem valueModResidueDegreeHom_apply_ofAdd (x : G) :
    N.valueModResidueDegreeHom x =
      QuotientGroup.mk' (integerMultipleSubgroup (N.residueDegree : ℤ))
        (Multiplicative.ofAdd (vG.val x)) := by
  rw [N.valueModResidueDegreeHom_apply,
    MultiplicativeIntegerValuation.valuationHom_apply]

theorem valueModResidueDegreeHom_surjective_of_uniformizer
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG) :
    Function.Surjective N.valueModResidueDegreeHom := by
  intro q
  rcases
    QuotientGroup.mk'_surjective
      (integerMultipleSubgroup (N.residueDegree : ℤ)) q with
    ⟨m, rfl⟩
  exact ⟨ϖG ^ Multiplicative.toAdd m, by
    rw [N.valueModResidueDegreeHom_apply,
      MultiplicativeIntegerValuation.valuationHom_apply,
      vG.val_uniformizer_zpow hϖG (Multiplicative.toAdd m),
      ofAdd_toAdd]⟩

theorem mem_valueModResidueDegreeHom_ker_iff (x : G) :
    x ∈ N.valueModResidueDegreeHom.ker ↔
      (N.residueDegree : ℤ) ∣ vG.val x := by
  change N.valueModResidueDegreeHom x = 1 ↔
    (N.residueDegree : ℤ) ∣ vG.val x
  rw [N.valueModResidueDegreeHom_apply,
    MultiplicativeIntegerValuation.valuationHom_apply]
  simp [QuotientGroup.mk'_apply]

def zeroSubgroupQuotientToValueModResidueDegree :
    G ⧸ vG.zeroSubgroup →*
      Multiplicative ℤ ⧸ integerMultipleSubgroup (N.residueDegree : ℤ) :=
  QuotientGroup.map vG.zeroSubgroup
    (integerMultipleSubgroup (N.residueDegree : ℤ)) vG.valuationHom (by
      intro x hx
      change vG.valuationHom x ∈
        integerMultipleSubgroup (N.residueDegree : ℤ)
      rw [mem_integerMultipleSubgroup_iff,
        MultiplicativeIntegerValuation.valuationHom_apply, toAdd_ofAdd,
        (MultiplicativeIntegerValuation.mem_zeroSubgroup_iff vG x).1 hx]
      exact dvd_zero (N.residueDegree : ℤ))

@[simp] theorem zeroSubgroupQuotientToValueModResidueDegree_mk (x : G) :
    N.zeroSubgroupQuotientToValueModResidueDegree
        (QuotientGroup.mk' vG.zeroSubgroup x) =
      QuotientGroup.mk' (integerMultipleSubgroup (N.residueDegree : ℤ))
        (vG.valuationHom x) := by
  simp [zeroSubgroupQuotientToValueModResidueDegree]

theorem zeroSubgroupQuotientToValueModResidueDegree_mk_ofAdd (x : G) :
    N.zeroSubgroupQuotientToValueModResidueDegree
        (QuotientGroup.mk' vG.zeroSubgroup x) =
      QuotientGroup.mk' (integerMultipleSubgroup (N.residueDegree : ℤ))
        (Multiplicative.ofAdd (vG.val x)) := by
  rw [N.zeroSubgroupQuotientToValueModResidueDegree_mk x,
    MultiplicativeIntegerValuation.valuationHom_apply]

theorem zeroSubgroupQuotientToValueModResidueDegree_surjective_of_uniformizer
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG) :
    Function.Surjective N.zeroSubgroupQuotientToValueModResidueDegree := by
  intro q
  rcases
    QuotientGroup.mk'_surjective
      (integerMultipleSubgroup (N.residueDegree : ℤ)) q with
    ⟨m, rfl⟩
  exact ⟨QuotientGroup.mk' vG.zeroSubgroup
      (ϖG ^ Multiplicative.toAdd m), by
    rw [N.zeroSubgroupQuotientToValueModResidueDegree_mk,
      MultiplicativeIntegerValuation.valuationHom_apply,
      vG.val_uniformizer_zpow hϖG (Multiplicative.toAdd m),
      ofAdd_toAdd]⟩

theorem zeroSubgroupQuotientToValueModResidueDegree_mk_eq_one_iff
    (x : G) :
    N.zeroSubgroupQuotientToValueModResidueDegree
        (QuotientGroup.mk' vG.zeroSubgroup x) = 1 ↔
      (N.residueDegree : ℤ) ∣ vG.val x := by
  rw [N.zeroSubgroupQuotientToValueModResidueDegree_mk,
    MultiplicativeIntegerValuation.valuationHom_apply]
  simp [QuotientGroup.mk'_apply]

theorem zeroSubgroupQuotientToValueModResidueDegree_mk_eq_iff
    (x y : G) :
    N.zeroSubgroupQuotientToValueModResidueDegree
        (QuotientGroup.mk' vG.zeroSubgroup x) =
      N.zeroSubgroupQuotientToValueModResidueDegree
        (QuotientGroup.mk' vG.zeroSubgroup y) ↔
      (N.residueDegree : ℤ) ∣ vG.val x - vG.val y := by
  rw [N.zeroSubgroupQuotientToValueModResidueDegree_mk x,
    N.zeroSubgroupQuotientToValueModResidueDegree_mk y,
    MultiplicativeIntegerValuation.valuationHom_apply,
    MultiplicativeIntegerValuation.valuationHom_apply]
  simpa [QuotientGroup.mk'_apply, ← ofAdd_sub,
    ofAdd_mem_integerMultipleSubgroup_iff] using
    (QuotientGroup.eq_iff_div_mem
      (N := integerMultipleSubgroup (N.residueDegree : ℤ))
      (x := Multiplicative.ofAdd (vG.val x))
      (y := Multiplicative.ofAdd (vG.val y)))

theorem valueModResidueDegreeHom_ker_eq_valuationHom_comap :
    N.valueModResidueDegreeHom.ker =
      (integerMultipleSubgroup (N.residueDegree : ℤ)).comap
        vG.valuationHom := by
  rw [valueModResidueDegreeHom,
    ← MonoidHom.comap_ker
      (QuotientGroup.mk'
        (integerMultipleSubgroup (N.residueDegree : ℤ)))
      vG.valuationHom,
    QuotientGroup.ker_mk']

def residueDegreeClassSubgroup :
    Subgroup (G ⧸ vG.zeroSubgroup) :=
  Subgroup.map (QuotientGroup.mk' vG.zeroSubgroup)
    N.valueModResidueDegreeHom.ker

instance residueDegreeClassSubgroup_normal :
    N.residueDegreeClassSubgroup.Normal := by
  dsimp [residueDegreeClassSubgroup]
  infer_instance

theorem mem_residueDegreeClassSubgroup_iff
    (q : G ⧸ vG.zeroSubgroup) :
    q ∈ N.residueDegreeClassSubgroup ↔
      ∃ x : G, x ∈ N.valueModResidueDegreeHom.ker ∧
        QuotientGroup.mk' vG.zeroSubgroup x = q :=
  Iff.rfl

theorem residueDegreeClassSubgroup_mk_mem {x : G}
    (hx : (N.residueDegree : ℤ) ∣ vG.val x) :
    QuotientGroup.mk' vG.zeroSubgroup x ∈
      N.residueDegreeClassSubgroup :=
  Subgroup.mem_map_of_mem (QuotientGroup.mk' vG.zeroSubgroup)
    ((N.mem_valueModResidueDegreeHom_ker_iff x).2 hx)

theorem zeroSubgroupQuotientToValueModResidueDegree_ker_eq_residueDegreeClassSubgroup :
    N.zeroSubgroupQuotientToValueModResidueDegree.ker =
      N.residueDegreeClassSubgroup := by
  rw [zeroSubgroupQuotientToValueModResidueDegree, QuotientGroup.ker_map,
    ← N.valueModResidueDegreeHom_ker_eq_valuationHom_comap]
  rfl

theorem mem_zeroSubgroupQuotientToValueModResidueDegree_ker_iff
    (q : G ⧸ vG.zeroSubgroup) :
    q ∈ N.zeroSubgroupQuotientToValueModResidueDegree.ker ↔
      q ∈ N.residueDegreeClassSubgroup := by
  rw [N.zeroSubgroupQuotientToValueModResidueDegree_ker_eq_residueDegreeClassSubgroup]

theorem quotientZeroSubgroup_mk_mem_residueDegreeClassSubgroup_iff
    (x : G) :
    QuotientGroup.mk' vG.zeroSubgroup x ∈
        N.residueDegreeClassSubgroup ↔
      (N.residueDegree : ℤ) ∣ vG.val x := by
  rw [← N.mem_zeroSubgroupQuotientToValueModResidueDegree_ker_iff
      (QuotientGroup.mk' vG.zeroSubgroup x),
    MonoidHom.mem_ker,
    N.zeroSubgroupQuotientToValueModResidueDegree_mk_eq_one_iff x]

theorem zeroSubgroupQuotientToValueModResidueDegree_eq_one_iff_mem_residueDegreeClassSubgroup
    (q : G ⧸ vG.zeroSubgroup) :
    N.zeroSubgroupQuotientToValueModResidueDegree q = 1 ↔
      q ∈ N.residueDegreeClassSubgroup := by
  rw [← MonoidHom.mem_ker,
    N.mem_zeroSubgroupQuotientToValueModResidueDegree_ker_iff q]

theorem zeroSubgroupQuotientToValueModResidueDegree_eq_one_iff_exists_residueDegree_repr
    (q : G ⧸ vG.zeroSubgroup) :
    N.zeroSubgroupQuotientToValueModResidueDegree q = 1 ↔
      ∃ x : G, (N.residueDegree : ℤ) ∣ vG.val x ∧
        QuotientGroup.mk' vG.zeroSubgroup x = q := by
  rw [N.zeroSubgroupQuotientToValueModResidueDegree_eq_one_iff_mem_residueDegreeClassSubgroup
      q,
    N.mem_residueDegreeClassSubgroup_iff q]
  constructor
  · rintro ⟨x, hx, hxq⟩
    exact ⟨x, (N.mem_valueModResidueDegreeHom_ker_iff x).1 hx, hxq⟩
  · rintro ⟨x, hx, hxq⟩
    exact ⟨x, (N.mem_valueModResidueDegreeHom_ker_iff x).2 hx, hxq⟩

theorem zeroSubgroupQuotientToValueModResidueDegree_eq_iff_div_mem_residueDegreeClassSubgroup
    (q r : G ⧸ vG.zeroSubgroup) :
    N.zeroSubgroupQuotientToValueModResidueDegree q =
        N.zeroSubgroupQuotientToValueModResidueDegree r ↔
      q / r ∈ N.residueDegreeClassSubgroup := by
  rw [← N.zeroSubgroupQuotientToValueModResidueDegree_ker_eq_residueDegreeClassSubgroup,
    MonoidHom.mem_ker,
    MonoidHom.map_div,
    div_eq_one]

noncomputable def zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG) :
    (G ⧸ vG.zeroSubgroup) ⧸ N.residueDegreeClassSubgroup ≃*
      Multiplicative ℤ ⧸ integerMultipleSubgroup (N.residueDegree : ℤ) :=
  (QuotientGroup.quotientMulEquivOfEq
    (N.zeroSubgroupQuotientToValueModResidueDegree_ker_eq_residueDegreeClassSubgroup).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (φ := N.zeroSubgroupQuotientToValueModResidueDegree)
      (N.zeroSubgroupQuotientToValueModResidueDegree_surjective_of_uniformizer hϖG))

@[simp] theorem zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree_mk
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    (q : G ⧸ vG.zeroSubgroup) :
    N.zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree hϖG
        (QuotientGroup.mk' N.residueDegreeClassSubgroup q) =
      N.zeroSubgroupQuotientToValueModResidueDegree q := by
  change QuotientGroup.kerLift N.zeroSubgroupQuotientToValueModResidueDegree
      ((QuotientGroup.quotientMulEquivOfEq
        N.zeroSubgroupQuotientToValueModResidueDegree_ker_eq_residueDegreeClassSubgroup.symm)
        (QuotientGroup.mk q)) = N.zeroSubgroupQuotientToValueModResidueDegree q
  rw [QuotientGroup.quotientMulEquivOfEq_mk]
  exact QuotientGroup.kerLift_mk N.zeroSubgroupQuotientToValueModResidueDegree q

@[simp] theorem zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree_mk_mk
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG) (x : G) :
    N.zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree hϖG
        (QuotientGroup.mk' N.residueDegreeClassSubgroup
          (QuotientGroup.mk' vG.zeroSubgroup x)) =
      QuotientGroup.mk' (integerMultipleSubgroup (N.residueDegree : ℤ))
        (Multiplicative.ofAdd (vG.val x)) := by
  rw [N.zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree_mk hϖG,
    N.zeroSubgroupQuotientToValueModResidueDegree_mk_ofAdd x]

@[simp] theorem zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree_symm_mk_val
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG) (x : G) :
    (N.zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree hϖG).symm
        (QuotientGroup.mk' (integerMultipleSubgroup (N.residueDegree : ℤ))
          (Multiplicative.ofAdd (vG.val x))) =
      QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup x) := by
  apply (N.zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree hϖG).injective
  calc
    N.zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree hϖG
        ((N.zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree hϖG).symm
          (QuotientGroup.mk' (integerMultipleSubgroup (N.residueDegree : ℤ))
            (Multiplicative.ofAdd (vG.val x)))) =
      QuotientGroup.mk' (integerMultipleSubgroup (N.residueDegree : ℤ))
        (Multiplicative.ofAdd (vG.val x)) := by
        exact
          (N.zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree hϖG).apply_symm_apply _
    _ =
      N.zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree hϖG
        (QuotientGroup.mk' N.residueDegreeClassSubgroup
          (QuotientGroup.mk' vG.zeroSubgroup x)) := by
        rw [N.zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree_mk_mk
          hϖG x]

@[simp] theorem zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree_symm_mk_ofAdd
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG) (n : ℤ) :
    (N.zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree hϖG).symm
        (QuotientGroup.mk' (integerMultipleSubgroup (N.residueDegree : ℤ))
          (Multiplicative.ofAdd n)) =
      QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup (ϖG ^ n)) := by
  apply (N.zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree hϖG).injective
  rw [N.zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree_mk_mk
      hϖG (ϖG ^ n),
    vG.val_uniformizer_zpow hϖG n]
  simp

theorem zeroQuotientModuloResidueDegreeClass_mk_eq_one_iff
    (q : G ⧸ vG.zeroSubgroup) :
    QuotientGroup.mk' N.residueDegreeClassSubgroup q = 1 ↔
      q ∈ N.residueDegreeClassSubgroup := by
  simp [QuotientGroup.mk'_apply]

theorem zeroQuotientModuloResidueDegreeClass_mk_mk_eq_one_iff
    (x : G) :
    QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup x) = 1 ↔
      (N.residueDegree : ℤ) ∣ vG.val x := by
  rw [N.zeroQuotientModuloResidueDegreeClass_mk_eq_one_iff,
    N.quotientZeroSubgroup_mk_mem_residueDegreeClassSubgroup_iff x]

theorem zeroQuotientModuloResidueDegreeClass_mk_eq_iff_div_mem
    (q r : G ⧸ vG.zeroSubgroup) :
    QuotientGroup.mk' N.residueDegreeClassSubgroup q =
        QuotientGroup.mk' N.residueDegreeClassSubgroup r ↔
      q / r ∈ N.residueDegreeClassSubgroup := by
  simpa [QuotientGroup.mk'_apply] using
    (QuotientGroup.eq_iff_div_mem
      (N := N.residueDegreeClassSubgroup) (x := q) (y := r))

theorem zeroQuotientModuloResidueDegreeClass_mk_mk_eq_iff_residueDegree_dvd
    (x y : G) :
    QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup x) =
      QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup y) ↔
      (N.residueDegree : ℤ) ∣ vG.val x - vG.val y := by
  rw [N.zeroQuotientModuloResidueDegreeClass_mk_eq_iff_div_mem]
  rw [← (QuotientGroup.mk' vG.zeroSubgroup).map_div x y,
    N.quotientZeroSubgroup_mk_mem_residueDegreeClassSubgroup_iff (x / y),
    vG.val_div x y]

theorem zeroQuotientModuloResidueDegreeClass_uniformizer_zpow_mk_eq_iff
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG) (m n : ℤ) :
    QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup (ϖG ^ m)) =
      QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup (ϖG ^ n)) ↔
      (N.residueDegree : ℤ) ∣ m - n := by
  rw [N.zeroQuotientModuloResidueDegreeClass_mk_mk_eq_iff_residueDegree_dvd,
    vG.val_uniformizer_zpow hϖG m, vG.val_uniformizer_zpow hϖG n]

theorem zeroQuotientModuloResidueDegreeClass_uniformizer_zpow_mk_eq_of_sub_dvd
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG) {m n : ℤ}
    (hmn : (N.residueDegree : ℤ) ∣ m - n) :
    QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup (ϖG ^ m)) =
      QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup (ϖG ^ n)) :=
  (N.zeroQuotientModuloResidueDegreeClass_uniformizer_zpow_mk_eq_iff
    hϖG m n).2 hmn

theorem zeroQuotientModuloResidueDegreeClass_uniformizer_zpow_mk_eq_one_iff
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG) (n : ℤ) :
    QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup (ϖG ^ n)) = 1 ↔
      (N.residueDegree : ℤ) ∣ n := by
  rw [N.zeroQuotientModuloResidueDegreeClass_mk_mk_eq_one_iff,
    vG.val_uniformizer_zpow hϖG n]

theorem residueDegree_dvd_add_residueDegree_mul_sub (n k : ℤ) :
    (N.residueDegree : ℤ) ∣
      (n + (N.residueDegree : ℤ) * k) - n := by
  refine ⟨k, ?_⟩
  ring

theorem valueModResidueDegreeHom_uniformizer_zpow_add_residueDegree_mul_eq
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG) (n k : ℤ) :
    N.valueModResidueDegreeHom
        (ϖG ^ (n + (N.residueDegree : ℤ) * k)) =
      N.valueModResidueDegreeHom (ϖG ^ n) := by
  rw [N.valueModResidueDegreeHom_apply_ofAdd,
    N.valueModResidueDegreeHom_apply_ofAdd,
    vG.val_uniformizer_zpow hϖG (n + (N.residueDegree : ℤ) * k),
    vG.val_uniformizer_zpow hϖG n]
  have hmem :
      Multiplicative.ofAdd (n + (N.residueDegree : ℤ) * k) /
          Multiplicative.ofAdd n ∈
        integerMultipleSubgroup (N.residueDegree : ℤ) := by
    rw [← ofAdd_sub, ofAdd_mem_integerMultipleSubgroup_iff]
    exact N.residueDegree_dvd_add_residueDegree_mul_sub n k
  simp [QuotientGroup.mk'_apply]

theorem zeroSubgroupQuotientToValueModResidueDegree_uniformizer_zpow_add_residueDegree_mul_mk_eq
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG) (n k : ℤ) :
    N.zeroSubgroupQuotientToValueModResidueDegree
        (QuotientGroup.mk' vG.zeroSubgroup
          (ϖG ^ (n + (N.residueDegree : ℤ) * k))) =
      N.zeroSubgroupQuotientToValueModResidueDegree
        (QuotientGroup.mk' vG.zeroSubgroup (ϖG ^ n)) := by
  rw [N.zeroSubgroupQuotientToValueModResidueDegree_mk_eq_iff,
    vG.val_uniformizer_zpow hϖG (n + (N.residueDegree : ℤ) * k),
    vG.val_uniformizer_zpow hϖG n]
  exact N.residueDegree_dvd_add_residueDegree_mul_sub n k

theorem zeroQuotientModuloResidueDegreeClass_uniformizer_zpow_add_residueDegree_mul_mk_eq
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG) (n k : ℤ) :
    QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup
          (ϖG ^ (n + (N.residueDegree : ℤ) * k))) =
      QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup (ϖG ^ n)) :=
  N.zeroQuotientModuloResidueDegreeClass_uniformizer_zpow_mk_eq_of_sub_dvd
    hϖG (N.residueDegree_dvd_add_residueDegree_mul_sub n k)

theorem zeroQuotientModuloResidueDegreeClass_mk_eq_uniformizer_zpow_val
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG) (x : G) :
    QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup x) =
      QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup (ϖG ^ vG.val x)) := by
  rw [N.zeroQuotientModuloResidueDegreeClass_mk_mk_eq_iff_residueDegree_dvd,
    vG.val_uniformizer_zpow hϖG (vG.val x), sub_self]
  exact dvd_zero (N.residueDegree : ℤ)

theorem zeroQuotientModuloResidueDegreeClass_mk_eq_uniformizerClass_zpow_val
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG) (x : G) :
    QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup x) =
      (QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup ϖG)) ^ vG.val x := by
  rw [← (QuotientGroup.mk' N.residueDegreeClassSubgroup).map_zpow
      (QuotientGroup.mk' vG.zeroSubgroup ϖG) (vG.val x),
    ← (QuotientGroup.mk' vG.zeroSubgroup).map_zpow ϖG (vG.val x)]
  exact N.zeroQuotientModuloResidueDegreeClass_mk_eq_uniformizer_zpow_val
    hϖG x

theorem zeroQuotientModuloResidueDegreeClass_mk_eq_uniformizerClass_zpow_iff
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG) (x : G) (n : ℤ) :
    QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup x) =
      (QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup ϖG)) ^ n ↔
      (N.residueDegree : ℤ) ∣ vG.val x - n := by
  rw [← (QuotientGroup.mk' N.residueDegreeClassSubgroup).map_zpow
      (QuotientGroup.mk' vG.zeroSubgroup ϖG) n,
    ← (QuotientGroup.mk' vG.zeroSubgroup).map_zpow ϖG n,
    N.zeroQuotientModuloResidueDegreeClass_mk_mk_eq_iff_residueDegree_dvd,
    vG.val_uniformizer_zpow hϖG n]

theorem zeroQuotientModuloResidueDegreeClass_uniformizerClass_zpow_eq_iff
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG) (m n : ℤ) :
    (QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup ϖG)) ^ m =
      (QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup ϖG)) ^ n ↔
      (N.residueDegree : ℤ) ∣ m - n := by
  rw [← (QuotientGroup.mk' N.residueDegreeClassSubgroup).map_zpow
      (QuotientGroup.mk' vG.zeroSubgroup ϖG) m,
    ← (QuotientGroup.mk' N.residueDegreeClassSubgroup).map_zpow
      (QuotientGroup.mk' vG.zeroSubgroup ϖG) n,
    ← (QuotientGroup.mk' vG.zeroSubgroup).map_zpow ϖG m,
    ← (QuotientGroup.mk' vG.zeroSubgroup).map_zpow ϖG n]
  exact N.zeroQuotientModuloResidueDegreeClass_uniformizer_zpow_mk_eq_iff
    hϖG m n

theorem zeroQuotientModuloResidueDegreeClass_uniformizerClass_zpow_eq_of_sub_dvd
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG) {m n : ℤ}
    (hmn : (N.residueDegree : ℤ) ∣ m - n) :
    (QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup ϖG)) ^ m =
      (QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup ϖG)) ^ n :=
  (N.zeroQuotientModuloResidueDegreeClass_uniformizerClass_zpow_eq_iff
    hϖG m n).2 hmn

theorem zeroQuotientModuloResidueDegreeClass_uniformizerClass_zpow_add_residueDegree_mul_eq
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG) (n k : ℤ) :
    (QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup ϖG)) ^
        (n + (N.residueDegree : ℤ) * k) =
      (QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup ϖG)) ^ n :=
  N.zeroQuotientModuloResidueDegreeClass_uniformizerClass_zpow_eq_of_sub_dvd
    hϖG (N.residueDegree_dvd_add_residueDegree_mul_sub n k)

theorem zeroQuotientModuloResidueDegreeClass_uniformizerClass_zpow_residueDegree_eq_one
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG) :
    (QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup ϖG)) ^ (N.residueDegree : ℤ) = 1 := by
  rw [← (QuotientGroup.mk' N.residueDegreeClassSubgroup).map_zpow
      (QuotientGroup.mk' vG.zeroSubgroup ϖG) (N.residueDegree : ℤ),
    ← (QuotientGroup.mk' vG.zeroSubgroup).map_zpow
      ϖG (N.residueDegree : ℤ)]
  exact (N.zeroQuotientModuloResidueDegreeClass_uniformizer_zpow_mk_eq_one_iff
    hϖG (N.residueDegree : ℤ)).2 (dvd_refl (N.residueDegree : ℤ))

theorem zeroQuotientModuloResidueDegreeClass_uniformizerClass_zpow_eq_one_iff
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG) (n : ℤ) :
    (QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup ϖG)) ^ n = 1 ↔
      (N.residueDegree : ℤ) ∣ n := by
  rw [← (QuotientGroup.mk' N.residueDegreeClassSubgroup).map_zpow
      (QuotientGroup.mk' vG.zeroSubgroup ϖG) n,
    ← (QuotientGroup.mk' vG.zeroSubgroup).map_zpow ϖG n]
  exact N.zeroQuotientModuloResidueDegreeClass_uniformizer_zpow_mk_eq_one_iff
    hϖG n

theorem zeroQuotientModuloResidueDegreeClass_generated_by_uniformizerClass
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    (q : (G ⧸ vG.zeroSubgroup) ⧸ N.residueDegreeClassSubgroup) :
    ∃ n : ℤ, q =
      (QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup ϖG)) ^ n := by
  refine QuotientGroup.induction_on q ?_
  intro q₀
  refine QuotientGroup.induction_on q₀ ?_
  intro x
  exact ⟨vG.val x,
    N.zeroQuotientModuloResidueDegreeClass_mk_eq_uniformizerClass_zpow_val
      hϖG x⟩

theorem zeroQuotientModuloResidueDegreeClass_closure_uniformizerClass_eq_top
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG) :
    Subgroup.closure
        (Set.singleton (QuotientGroup.mk' N.residueDegreeClassSubgroup
          (QuotientGroup.mk' vG.zeroSubgroup ϖG)) :
          Set ((G ⧸ vG.zeroSubgroup) ⧸ N.residueDegreeClassSubgroup)) =
      ⊤ := by
  apply le_antisymm
  · exact le_top
  · intro q hq
    rcases N.zeroQuotientModuloResidueDegreeClass_generated_by_uniformizerClass
        hϖG q with ⟨n, hqpow⟩
    rw [hqpow]
    exact Subgroup.zpow_mem
      (Subgroup.closure
        (Set.singleton (QuotientGroup.mk' N.residueDegreeClassSubgroup
          (QuotientGroup.mk' vG.zeroSubgroup ϖG)) :
          Set ((G ⧸ vG.zeroSubgroup) ⧸ N.residueDegreeClassSubgroup)))
      (Subgroup.subset_closure (by rfl)) n

@[simp] theorem zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree_uniformizerClass_zpow
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG) (n : ℤ) :
    N.zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree hϖG
        ((QuotientGroup.mk' N.residueDegreeClassSubgroup
          (QuotientGroup.mk' vG.zeroSubgroup ϖG)) ^ n) =
      QuotientGroup.mk' (integerMultipleSubgroup (N.residueDegree : ℤ))
        (Multiplicative.ofAdd n) := by
  rw [← (QuotientGroup.mk' N.residueDegreeClassSubgroup).map_zpow
      (QuotientGroup.mk' vG.zeroSubgroup ϖG) n,
    ← (QuotientGroup.mk' vG.zeroSubgroup).map_zpow ϖG n,
    N.zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree_mk_mk
      hϖG (ϖG ^ n),
    vG.val_uniformizer_zpow hϖG n]

@[simp]
theorem
zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree_symm_mk_ofAdd_uniformizerClass_zpow
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG) (n : ℤ) :
    (N.zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree hϖG).symm
        (QuotientGroup.mk' (integerMultipleSubgroup (N.residueDegree : ℤ))
          (Multiplicative.ofAdd n)) =
      (QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup ϖG)) ^ n := by
  rw [N.zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree_symm_mk_ofAdd
      hϖG n,
    ← (QuotientGroup.mk' N.residueDegreeClassSubgroup).map_zpow
      (QuotientGroup.mk' vG.zeroSubgroup ϖG) n,
    ← (QuotientGroup.mk' vG.zeroSubgroup).map_zpow ϖG n]

theorem valueModResidueDegreeHom_ker_eq_normSubgroup_of_zeroSubgroup_le
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) :
    N.valueModResidueDegreeHom.ker = N.normSubgroup := by
  ext x
  rw [N.mem_valueModResidueDegreeHom_ker_iff,
    N.mem_normSubgroup_iff_residueDegree_dvd_val_of_zeroSubgroup_le
      hϖH hzero x]

def normSubgroupClassInZeroQuotient : Subgroup (G ⧸ vG.zeroSubgroup) :=
  Subgroup.map (QuotientGroup.mk' vG.zeroSubgroup) N.normSubgroup

instance normSubgroupClassInZeroQuotient_normal
    [(N.normSubgroup).Normal] :
    N.normSubgroupClassInZeroQuotient.Normal := by
  dsimp [normSubgroupClassInZeroQuotient]
  infer_instance

theorem mem_normSubgroupClassInZeroQuotient_iff
    (q : G ⧸ vG.zeroSubgroup) :
    q ∈ N.normSubgroupClassInZeroQuotient ↔
      ∃ x : G, x ∈ N.normSubgroup ∧
        QuotientGroup.mk' vG.zeroSubgroup x = q :=
  Iff.rfl

theorem normSubgroupClassInZeroQuotient_mk_mem {x : G}
    (hx : x ∈ N.normSubgroup) :
    QuotientGroup.mk' vG.zeroSubgroup x ∈
      N.normSubgroupClassInZeroQuotient :=
  Subgroup.mem_map_of_mem (QuotientGroup.mk' vG.zeroSubgroup) hx

theorem residueDegreeClassSubgroup_eq_normSubgroupClassInZeroQuotient_of_zeroSubgroup_le
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) :
    N.residueDegreeClassSubgroup =
      N.normSubgroupClassInZeroQuotient := by
  rw [residueDegreeClassSubgroup, normSubgroupClassInZeroQuotient,
    N.valueModResidueDegreeHom_ker_eq_normSubgroup_of_zeroSubgroup_le
      hϖH hzero]

noncomputable def zeroQuotientModuloResidueDegreeClassEquivNormClass
    [(N.normSubgroup).Normal]
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) :
    (G ⧸ vG.zeroSubgroup) ⧸ N.residueDegreeClassSubgroup ≃*
      (G ⧸ vG.zeroSubgroup) ⧸ N.normSubgroupClassInZeroQuotient :=
  QuotientGroup.quotientMulEquivOfEq
    (N.residueDegreeClassSubgroup_eq_normSubgroupClassInZeroQuotient_of_zeroSubgroup_le
      hϖH hzero)

@[simp] theorem zeroQuotientModuloResidueDegreeClassEquivNormClass_mk
    [(N.normSubgroup).Normal]
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup)
    (q : G ⧸ vG.zeroSubgroup) :
    N.zeroQuotientModuloResidueDegreeClassEquivNormClass hϖH hzero
        (QuotientGroup.mk' N.residueDegreeClassSubgroup q) =
      QuotientGroup.mk' N.normSubgroupClassInZeroQuotient q := by
  rfl

@[simp] theorem zeroQuotientModuloResidueDegreeClassEquivNormClass_mk_mk
    [(N.normSubgroup).Normal]
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x : G) :
    N.zeroQuotientModuloResidueDegreeClassEquivNormClass hϖH hzero
        (QuotientGroup.mk' N.residueDegreeClassSubgroup
          (QuotientGroup.mk' vG.zeroSubgroup x)) =
      QuotientGroup.mk' N.normSubgroupClassInZeroQuotient
        (QuotientGroup.mk' vG.zeroSubgroup x) := by
  rw [N.zeroQuotientModuloResidueDegreeClassEquivNormClass_mk hϖH hzero]

@[simp] theorem zeroQuotientModuloResidueDegreeClassEquivNormClass_symm_mk
    [(N.normSubgroup).Normal]
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup)
    (q : G ⧸ vG.zeroSubgroup) :
    (N.zeroQuotientModuloResidueDegreeClassEquivNormClass hϖH hzero).symm
        (QuotientGroup.mk' N.normSubgroupClassInZeroQuotient q) =
      QuotientGroup.mk' N.residueDegreeClassSubgroup q := by
  apply (N.zeroQuotientModuloResidueDegreeClassEquivNormClass hϖH hzero).injective
  calc
    N.zeroQuotientModuloResidueDegreeClassEquivNormClass hϖH hzero
        ((N.zeroQuotientModuloResidueDegreeClassEquivNormClass hϖH hzero).symm
          (QuotientGroup.mk' N.normSubgroupClassInZeroQuotient q)) =
      QuotientGroup.mk' N.normSubgroupClassInZeroQuotient q := by
        exact
          (N.zeroQuotientModuloResidueDegreeClassEquivNormClass hϖH hzero).apply_symm_apply _
    _ =
      N.zeroQuotientModuloResidueDegreeClassEquivNormClass hϖH hzero
        (QuotientGroup.mk' N.residueDegreeClassSubgroup q) := by
        rw [N.zeroQuotientModuloResidueDegreeClassEquivNormClass_mk hϖH hzero q]

@[simp] theorem zeroQuotientModuloResidueDegreeClassEquivNormClass_symm_mk_mk
    [(N.normSubgroup).Normal]
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x : G) :
    (N.zeroQuotientModuloResidueDegreeClassEquivNormClass hϖH hzero).symm
        (QuotientGroup.mk' N.normSubgroupClassInZeroQuotient
          (QuotientGroup.mk' vG.zeroSubgroup x)) =
      QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup x) := by
  rw [N.zeroQuotientModuloResidueDegreeClassEquivNormClass_symm_mk hϖH hzero]

@[simp] theorem zeroQuotientModuloResidueDegreeClassEquivNormClass_uniformizerClass_zpow
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (n : ℤ) :
    N.zeroQuotientModuloResidueDegreeClassEquivNormClass hϖH hzero
        ((QuotientGroup.mk' N.residueDegreeClassSubgroup
          (QuotientGroup.mk' vG.zeroSubgroup ϖG)) ^ n) =
      (QuotientGroup.mk' N.normSubgroupClassInZeroQuotient
        (QuotientGroup.mk' vG.zeroSubgroup ϖG)) ^ n := by
  let _hϖG := hϖG
  rw [← (QuotientGroup.mk' N.residueDegreeClassSubgroup).map_zpow
      (QuotientGroup.mk' vG.zeroSubgroup ϖG) n,
    ← (QuotientGroup.mk' N.normSubgroupClassInZeroQuotient).map_zpow
      (QuotientGroup.mk' vG.zeroSubgroup ϖG) n,
    ← (QuotientGroup.mk' vG.zeroSubgroup).map_zpow ϖG n,
    N.zeroQuotientModuloResidueDegreeClassEquivNormClass_mk_mk
      hϖH hzero (ϖG ^ n)]

@[simp] theorem zeroQuotientModuloResidueDegreeClassEquivNormClass_symm_uniformizerClass_zpow
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (n : ℤ) :
    (N.zeroQuotientModuloResidueDegreeClassEquivNormClass hϖH hzero).symm
        ((QuotientGroup.mk' N.normSubgroupClassInZeroQuotient
          (QuotientGroup.mk' vG.zeroSubgroup ϖG)) ^ n) =
      (QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup ϖG)) ^ n := by
  let _hϖG := hϖG
  rw [← (QuotientGroup.mk' N.normSubgroupClassInZeroQuotient).map_zpow
      (QuotientGroup.mk' vG.zeroSubgroup ϖG) n,
    ← (QuotientGroup.mk' N.residueDegreeClassSubgroup).map_zpow
      (QuotientGroup.mk' vG.zeroSubgroup ϖG) n,
    ← (QuotientGroup.mk' vG.zeroSubgroup).map_zpow ϖG n]
  rw [N.zeroQuotientModuloResidueDegreeClassEquivNormClass_symm_mk_mk
    hϖH hzero (ϖG ^ n)]

def zeroSubgroupQuotientToNormQuotient [(N.normSubgroup).Normal]
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) :
    G ⧸ vG.zeroSubgroup →* G ⧸ N.normSubgroup :=
  QuotientGroup.map vG.zeroSubgroup N.normSubgroup (MonoidHom.id G) (by
      intro x hx
      exact hzero hx)

@[simp] theorem zeroSubgroupQuotientToNormQuotient_mk
    [(N.normSubgroup).Normal]
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x : G) :
    N.zeroSubgroupQuotientToNormQuotient hzero
        (QuotientGroup.mk' vG.zeroSubgroup x) =
      QuotientGroup.mk' N.normSubgroup x := by
  exact QuotientGroup.map_mk' vG.zeroSubgroup N.normSubgroup
    (MonoidHom.id G) (fun _ hx => hzero hx) x

theorem zeroSubgroupQuotientToNormQuotient_surjective
    [(N.normSubgroup).Normal]
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) :
    Function.Surjective (N.zeroSubgroupQuotientToNormQuotient hzero) := by
  intro q
  rcases QuotientGroup.mk'_surjective N.normSubgroup q with ⟨x, rfl⟩
  exact ⟨QuotientGroup.mk' vG.zeroSubgroup x, by
    rw [N.zeroSubgroupQuotientToNormQuotient_mk hzero x]⟩

theorem zeroSubgroupQuotientToNormQuotient_mk_eq_one_iff
    [(N.normSubgroup).Normal]
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x : G) :
    N.zeroSubgroupQuotientToNormQuotient hzero
        (QuotientGroup.mk' vG.zeroSubgroup x) = 1 ↔
      x ∈ N.normSubgroup := by
  rw [N.zeroSubgroupQuotientToNormQuotient_mk hzero x]
  simp [QuotientGroup.mk'_apply]

theorem zeroSubgroupQuotientToNormQuotient_ker_eq_normSubgroupClassInZeroQuotient
    [(N.normSubgroup).Normal]
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) :
    (N.zeroSubgroupQuotientToNormQuotient hzero).ker =
      N.normSubgroupClassInZeroQuotient := by
  exact (QuotientGroup.ker_map vG.zeroSubgroup N.normSubgroup
    (MonoidHom.id G) (fun _ hx => hzero hx)).trans
    (congrArg (Subgroup.map (QuotientGroup.mk' vG.zeroSubgroup))
      (Subgroup.comap_id N.normSubgroup))

theorem zeroSubgroupQuotientToValueModResidueDegree_ker_eq_normSubgroupClassInZeroQuotient
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) :
    N.zeroSubgroupQuotientToValueModResidueDegree.ker =
      N.normSubgroupClassInZeroQuotient := by
  rw [N.zeroSubgroupQuotientToValueModResidueDegree_ker_eq_residueDegreeClassSubgroup,
    N.residueDegreeClassSubgroup_eq_normSubgroupClassInZeroQuotient_of_zeroSubgroup_le
      hϖH hzero]

theorem mem_zeroSubgroupQuotientToNormQuotient_ker_iff
    [(N.normSubgroup).Normal]
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup)
    (q : G ⧸ vG.zeroSubgroup) :
    q ∈ (N.zeroSubgroupQuotientToNormQuotient hzero).ker ↔
      q ∈ N.normSubgroupClassInZeroQuotient := by
  rw [N.zeroSubgroupQuotientToNormQuotient_ker_eq_normSubgroupClassInZeroQuotient
    hzero]

theorem quotientZeroSubgroup_mk_mem_normSubgroupClassInZeroQuotient_iff
    [(N.normSubgroup).Normal]
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x : G) :
    QuotientGroup.mk' vG.zeroSubgroup x ∈
        N.normSubgroupClassInZeroQuotient ↔
      x ∈ N.normSubgroup := by
  rw [← N.mem_zeroSubgroupQuotientToNormQuotient_ker_iff hzero
      (QuotientGroup.mk' vG.zeroSubgroup x),
    MonoidHom.mem_ker,
    N.zeroSubgroupQuotientToNormQuotient_mk hzero x]
  simp [QuotientGroup.mk'_apply]

theorem zeroSubgroupQuotientToNormQuotient_eq_one_iff_mem_normSubgroupClassInZeroQuotient
    [(N.normSubgroup).Normal]
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup)
    (q : G ⧸ vG.zeroSubgroup) :
    N.zeroSubgroupQuotientToNormQuotient hzero q = 1 ↔
      q ∈ N.normSubgroupClassInZeroQuotient := by
  rw [← MonoidHom.mem_ker,
    N.mem_zeroSubgroupQuotientToNormQuotient_ker_iff hzero q]

theorem zeroSubgroupQuotientToNormQuotient_eq_one_iff_exists_normSubgroup_repr
    [(N.normSubgroup).Normal]
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup)
    (q : G ⧸ vG.zeroSubgroup) :
    N.zeroSubgroupQuotientToNormQuotient hzero q = 1 ↔
      ∃ x : G, x ∈ N.normSubgroup ∧
        QuotientGroup.mk' vG.zeroSubgroup x = q := by
  rw [N.zeroSubgroupQuotientToNormQuotient_eq_one_iff_mem_normSubgroupClassInZeroQuotient
      hzero q,
    N.mem_normSubgroupClassInZeroQuotient_iff q]

theorem zeroSubgroupQuotientToNormQuotient_eq_iff_div_mem_normSubgroupClassInZeroQuotient
    [(N.normSubgroup).Normal]
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup)
    (q r : G ⧸ vG.zeroSubgroup) :
    N.zeroSubgroupQuotientToNormQuotient hzero q =
        N.zeroSubgroupQuotientToNormQuotient hzero r ↔
      q / r ∈ N.normSubgroupClassInZeroQuotient := by
  rw [← N.zeroSubgroupQuotientToNormQuotient_ker_eq_normSubgroupClassInZeroQuotient
      hzero,
    MonoidHom.mem_ker,
    MonoidHom.map_div,
    div_eq_one]

noncomputable def zeroQuotientModuloNormClassEquivNormQuotient
    [(N.normSubgroup).Normal]
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) :
    (G ⧸ vG.zeroSubgroup) ⧸ N.normSubgroupClassInZeroQuotient ≃*
      G ⧸ N.normSubgroup :=
  QuotientGroup.quotientQuotientEquivQuotient
    vG.zeroSubgroup N.normSubgroup hzero

@[simp] theorem zeroQuotientModuloNormClassEquivNormQuotient_mk
    [(N.normSubgroup).Normal]
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup)
    (q : G ⧸ vG.zeroSubgroup) :
    N.zeroQuotientModuloNormClassEquivNormQuotient hzero
        (QuotientGroup.mk' N.normSubgroupClassInZeroQuotient q) =
      N.zeroSubgroupQuotientToNormQuotient hzero q := by
  change
    QuotientGroup.quotientQuotientEquivQuotientAux
        vG.zeroSubgroup N.normSubgroup hzero q =
      N.zeroSubgroupQuotientToNormQuotient hzero q
  exact
    (QuotientGroup.quotientQuotientEquivQuotientAux_mk
      (N := vG.zeroSubgroup) (M := N.normSubgroup) (h := hzero) q)

@[simp] theorem zeroQuotientModuloNormClassEquivNormQuotient_mk_mk
    [(N.normSubgroup).Normal]
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x : G) :
    N.zeroQuotientModuloNormClassEquivNormQuotient hzero
        (QuotientGroup.mk' N.normSubgroupClassInZeroQuotient
          (QuotientGroup.mk' vG.zeroSubgroup x)) =
      QuotientGroup.mk' N.normSubgroup x := by
  rw [N.zeroQuotientModuloNormClassEquivNormQuotient_mk hzero,
    N.zeroSubgroupQuotientToNormQuotient_mk hzero x]

noncomputable def zeroQuotientModuloResidueDegreeClassEquivNormQuotient
    [(N.normSubgroup).Normal]
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) :
    (G ⧸ vG.zeroSubgroup) ⧸ N.residueDegreeClassSubgroup ≃*
      G ⧸ N.normSubgroup :=
  (N.zeroQuotientModuloResidueDegreeClassEquivNormClass hϖH hzero).trans
    (N.zeroQuotientModuloNormClassEquivNormQuotient hzero)

@[simp] theorem zeroQuotientModuloResidueDegreeClassEquivNormQuotient_mk
    [(N.normSubgroup).Normal]
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup)
    (q : G ⧸ vG.zeroSubgroup) :
    N.zeroQuotientModuloResidueDegreeClassEquivNormQuotient hϖH hzero
        (QuotientGroup.mk' N.residueDegreeClassSubgroup q) =
      N.zeroSubgroupQuotientToNormQuotient hzero q := by
  calc
    N.zeroQuotientModuloResidueDegreeClassEquivNormQuotient hϖH hzero
        (QuotientGroup.mk' N.residueDegreeClassSubgroup q) =
      N.zeroQuotientModuloNormClassEquivNormQuotient hzero
        (N.zeroQuotientModuloResidueDegreeClassEquivNormClass hϖH hzero
          (QuotientGroup.mk' N.residueDegreeClassSubgroup q)) := rfl
    _ = N.zeroSubgroupQuotientToNormQuotient hzero q := by
      rw [N.zeroQuotientModuloResidueDegreeClassEquivNormClass_mk hϖH hzero q,
        N.zeroQuotientModuloNormClassEquivNormQuotient_mk hzero q]

@[simp] theorem zeroQuotientModuloResidueDegreeClassEquivNormQuotient_mk_mk
    [(N.normSubgroup).Normal]
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x : G) :
    N.zeroQuotientModuloResidueDegreeClassEquivNormQuotient hϖH hzero
        (QuotientGroup.mk' N.residueDegreeClassSubgroup
          (QuotientGroup.mk' vG.zeroSubgroup x)) =
      QuotientGroup.mk' N.normSubgroup x := by
  rw [N.zeroQuotientModuloResidueDegreeClassEquivNormQuotient_mk hϖH hzero,
    N.zeroSubgroupQuotientToNormQuotient_mk hzero x]

@[simp] theorem zeroQuotientModuloResidueDegreeClassEquivNormQuotient_symm_mk
    [(N.normSubgroup).Normal]
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x : G) :
    (N.zeroQuotientModuloResidueDegreeClassEquivNormQuotient hϖH hzero).symm
        (QuotientGroup.mk' N.normSubgroup x) =
      QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup x) := by
  apply (N.zeroQuotientModuloResidueDegreeClassEquivNormQuotient hϖH hzero).injective
  calc
    N.zeroQuotientModuloResidueDegreeClassEquivNormQuotient hϖH hzero
        ((N.zeroQuotientModuloResidueDegreeClassEquivNormQuotient hϖH hzero).symm
          (QuotientGroup.mk' N.normSubgroup x)) =
      QuotientGroup.mk' N.normSubgroup x := by
        exact
          (N.zeroQuotientModuloResidueDegreeClassEquivNormQuotient hϖH hzero).apply_symm_apply _
    _ =
      N.zeroQuotientModuloResidueDegreeClassEquivNormQuotient hϖH hzero
        (QuotientGroup.mk' N.residueDegreeClassSubgroup
          (QuotientGroup.mk' vG.zeroSubgroup x)) := by
        rw [N.zeroQuotientModuloResidueDegreeClassEquivNormQuotient_mk_mk
          hϖH hzero x]

@[simp] theorem zeroQuotientModuloResidueDegreeClassEquivNormQuotient_uniformizerClass_zpow
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (n : ℤ) :
    N.zeroQuotientModuloResidueDegreeClassEquivNormQuotient hϖH hzero
        ((QuotientGroup.mk' N.residueDegreeClassSubgroup
          (QuotientGroup.mk' vG.zeroSubgroup ϖG)) ^ n) =
      (QuotientGroup.mk' N.normSubgroup ϖG) ^ n := by
  let _hϖG := hϖG
  rw [← (QuotientGroup.mk' N.residueDegreeClassSubgroup).map_zpow
      (QuotientGroup.mk' vG.zeroSubgroup ϖG) n,
    ← (QuotientGroup.mk' N.normSubgroup).map_zpow ϖG n,
    ← (QuotientGroup.mk' vG.zeroSubgroup).map_zpow ϖG n,
    N.zeroQuotientModuloResidueDegreeClassEquivNormQuotient_mk_mk
      hϖH hzero (ϖG ^ n)]

@[simp] theorem zeroQuotientModuloResidueDegreeClassEquivNormQuotient_symm_uniformizerClass_zpow
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (n : ℤ) :
    (N.zeroQuotientModuloResidueDegreeClassEquivNormQuotient hϖH hzero).symm
        ((QuotientGroup.mk' N.normSubgroup ϖG) ^ n) =
      (QuotientGroup.mk' N.residueDegreeClassSubgroup
        (QuotientGroup.mk' vG.zeroSubgroup ϖG)) ^ n := by
  let _hϖG := hϖG
  rw [← (QuotientGroup.mk' N.normSubgroup).map_zpow ϖG n,
    N.zeroQuotientModuloResidueDegreeClassEquivNormQuotient_symm_mk
      hϖH hzero (ϖG ^ n),
    ← (QuotientGroup.mk' N.residueDegreeClassSubgroup).map_zpow
      (QuotientGroup.mk' vG.zeroSubgroup ϖG) n,
    ← (QuotientGroup.mk' vG.zeroSubgroup).map_zpow ϖG n]

theorem zeroSubgroupQuotientToValueModResidueDegree_ker_eq_zeroSubgroupQuotientToNormQuotient_ker
    [(N.normSubgroup).Normal]
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) :
    N.zeroSubgroupQuotientToValueModResidueDegree.ker =
      (N.zeroSubgroupQuotientToNormQuotient hzero).ker := by
  rw [N.zeroSubgroupQuotientToValueModResidueDegree_ker_eq_normSubgroupClassInZeroQuotient
      hϖH hzero,
    N.zeroSubgroupQuotientToNormQuotient_ker_eq_normSubgroupClassInZeroQuotient
      hzero]

theorem
zeroSubgroupQuotientToValueModResidueDegree_eq_one_iff_zeroSubgroupQuotientToNormQuotient_eq_one
    [(N.normSubgroup).Normal]
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup)
    (q : G ⧸ vG.zeroSubgroup) :
    N.zeroSubgroupQuotientToValueModResidueDegree q = 1 ↔
      N.zeroSubgroupQuotientToNormQuotient hzero q = 1 := by
  rw [N.zeroSubgroupQuotientToValueModResidueDegree_eq_one_iff_mem_residueDegreeClassSubgroup
      q,
    N.residueDegreeClassSubgroup_eq_normSubgroupClassInZeroQuotient_of_zeroSubgroup_le
      hϖH hzero,
    ← N.zeroSubgroupQuotientToNormQuotient_eq_one_iff_mem_normSubgroupClassInZeroQuotient
      hzero q]

theorem zeroSubgroupQuotientToValueModResidueDegree_eq_iff_zeroSubgroupQuotientToNormQuotient_eq
    [(N.normSubgroup).Normal]
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup)
    (q r : G ⧸ vG.zeroSubgroup) :
    N.zeroSubgroupQuotientToValueModResidueDegree q =
        N.zeroSubgroupQuotientToValueModResidueDegree r ↔
      N.zeroSubgroupQuotientToNormQuotient hzero q =
        N.zeroSubgroupQuotientToNormQuotient hzero r := by
  rw [N.zeroSubgroupQuotientToValueModResidueDegree_eq_iff_div_mem_residueDegreeClassSubgroup
      q r,
    N.residueDegreeClassSubgroup_eq_normSubgroupClassInZeroQuotient_of_zeroSubgroup_le
      hϖH hzero,
    ← N.zeroSubgroupQuotientToNormQuotient_eq_iff_div_mem_normSubgroupClassInZeroQuotient
      hzero q r]

theorem zeroSubgroupQuotientToNormQuotient_mk_eq_iff
    [(N.normSubgroup).Normal]
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x y : G) :
    N.zeroSubgroupQuotientToNormQuotient hzero
        (QuotientGroup.mk' vG.zeroSubgroup x) =
    N.zeroSubgroupQuotientToNormQuotient hzero
        (QuotientGroup.mk' vG.zeroSubgroup y) ↔
      x / y ∈ N.normSubgroup := by
  rw [N.zeroSubgroupQuotientToNormQuotient_mk hzero x,
    N.zeroSubgroupQuotientToNormQuotient_mk hzero y]
  simpa [QuotientGroup.mk'_apply] using
    (QuotientGroup.eq_iff_div_mem
      (N := N.normSubgroup) (x := x) (y := y))

theorem zeroSubgroupQuotientToNormQuotient_mk_eq_iff_inv_mul_mem
    [(N.normSubgroup).Normal]
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x y : G) :
    N.zeroSubgroupQuotientToNormQuotient hzero
        (QuotientGroup.mk' vG.zeroSubgroup x) =
      N.zeroSubgroupQuotientToNormQuotient hzero
        (QuotientGroup.mk' vG.zeroSubgroup y) ↔
      y⁻¹ * x ∈ N.normSubgroup := by
  rw [N.zeroSubgroupQuotientToNormQuotient_mk_eq_iff hzero x y,
    N.div_mem_normSubgroup_iff_inv_mul_mem_normSubgroup x y]

theorem zeroSubgroupQuotientToNormQuotient_mk_eq_one_iff_residueDegree_dvd
    [(N.normSubgroup).Normal]
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x : G) :
    N.zeroSubgroupQuotientToNormQuotient hzero
        (QuotientGroup.mk' vG.zeroSubgroup x) = 1 ↔
      (N.residueDegree : ℤ) ∣ vG.val x := by
  rw [N.zeroSubgroupQuotientToNormQuotient_mk_eq_one_iff hzero x,
    N.mem_normSubgroup_iff_residueDegree_dvd_val_of_zeroSubgroup_le
      hϖH hzero x]

theorem zeroSubgroupQuotientToNormQuotient_mk_eq_iff_residueDegree_dvd
    [(N.normSubgroup).Normal]
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x y : G) :
    N.zeroSubgroupQuotientToNormQuotient hzero
        (QuotientGroup.mk' vG.zeroSubgroup x) =
      N.zeroSubgroupQuotientToNormQuotient hzero
        (QuotientGroup.mk' vG.zeroSubgroup y) ↔
      (N.residueDegree : ℤ) ∣ vG.val x - vG.val y := by
  rw [N.zeroSubgroupQuotientToNormQuotient_mk_eq_iff hzero x y,
    N.div_mem_normSubgroup_iff_residueDegree_dvd_valuation_difference_of_zeroSubgroup_le
      hϖH hzero x y]

theorem zeroSubgroupQuotientToNormQuotient_mk_eq_iff_inv_mul_residueDegree_dvd
    [(N.normSubgroup).Normal]
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x y : G) :
    N.zeroSubgroupQuotientToNormQuotient hzero
        (QuotientGroup.mk' vG.zeroSubgroup x) =
      N.zeroSubgroupQuotientToNormQuotient hzero
        (QuotientGroup.mk' vG.zeroSubgroup y) ↔
      (N.residueDegree : ℤ) ∣ vG.val x - vG.val y := by
  rw [N.zeroSubgroupQuotientToNormQuotient_mk_eq_iff_inv_mul_mem hzero x y,
    N.inv_mul_mem_normSubgroup_iff_residueDegree_dvd_valuation_difference_of_zeroSubgroup_le
      hϖH hzero x y]

noncomputable def normQuotientEquivValueModResidueDegree
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) :
    G ⧸ N.normSubgroup ≃*
      Multiplicative ℤ ⧸ integerMultipleSubgroup (N.residueDegree : ℤ) :=
  (QuotientGroup.quotientMulEquivOfEq
      (N.valueModResidueDegreeHom_ker_eq_normSubgroup_of_zeroSubgroup_le
        hϖH hzero).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      N.valueModResidueDegreeHom
      (N.valueModResidueDegreeHom_surjective_of_uniformizer hϖG))

@[simp] theorem normQuotientEquivValueModResidueDegree_mk
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x : G) :
    N.normQuotientEquivValueModResidueDegree hϖG hϖH hzero
        (QuotientGroup.mk' N.normSubgroup x) =
      QuotientGroup.mk' (integerMultipleSubgroup (N.residueDegree : ℤ))
        (vG.valuationHom x) := by
  change QuotientGroup.kerLift N.valueModResidueDegreeHom
      ((QuotientGroup.quotientMulEquivOfEq
        (N.valueModResidueDegreeHom_ker_eq_normSubgroup_of_zeroSubgroup_le
          hϖH hzero).symm) (QuotientGroup.mk x)) = N.valueModResidueDegreeHom x
  rw [QuotientGroup.quotientMulEquivOfEq_mk]
  exact QuotientGroup.kerLift_mk N.valueModResidueDegreeHom x

theorem normQuotientEquivValueModResidueDegree_mk_ofAdd
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x : G) :
    N.normQuotientEquivValueModResidueDegree hϖG hϖH hzero
        (QuotientGroup.mk' N.normSubgroup x) =
      QuotientGroup.mk' (integerMultipleSubgroup (N.residueDegree : ℤ))
        (Multiplicative.ofAdd (vG.val x)) := by
  rw [N.normQuotientEquivValueModResidueDegree_mk hϖG hϖH hzero x,
    MultiplicativeIntegerValuation.valuationHom_apply]

@[simp] theorem normQuotientEquivValueModResidueDegree_uniformizer_zpow
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (n : ℤ) :
    N.normQuotientEquivValueModResidueDegree hϖG hϖH hzero
        (QuotientGroup.mk' N.normSubgroup (ϖG ^ n)) =
      QuotientGroup.mk' (integerMultipleSubgroup (N.residueDegree : ℤ))
        (Multiplicative.ofAdd n) := by
  rw [N.normQuotientEquivValueModResidueDegree_mk_ofAdd
      hϖG hϖH hzero (ϖG ^ n),
    vG.val_uniformizer_zpow hϖG n]

@[simp] theorem normQuotientEquivValueModResidueDegree_symm_mk_val
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x : G) :
    (N.normQuotientEquivValueModResidueDegree hϖG hϖH hzero).symm
        (QuotientGroup.mk' (integerMultipleSubgroup (N.residueDegree : ℤ))
          (Multiplicative.ofAdd (vG.val x))) =
      QuotientGroup.mk' N.normSubgroup x := by
  apply (N.normQuotientEquivValueModResidueDegree hϖG hϖH hzero).injective
  calc
    N.normQuotientEquivValueModResidueDegree hϖG hϖH hzero
        ((N.normQuotientEquivValueModResidueDegree hϖG hϖH hzero).symm
          (QuotientGroup.mk' (integerMultipleSubgroup (N.residueDegree : ℤ))
            (Multiplicative.ofAdd (vG.val x)))) =
      QuotientGroup.mk' (integerMultipleSubgroup (N.residueDegree : ℤ))
        (Multiplicative.ofAdd (vG.val x)) := by
        exact
          (N.normQuotientEquivValueModResidueDegree hϖG hϖH hzero).apply_symm_apply _
    _ =
      N.normQuotientEquivValueModResidueDegree hϖG hϖH hzero
        (QuotientGroup.mk' N.normSubgroup x) := by
        rw [N.normQuotientEquivValueModResidueDegree_mk_ofAdd
          hϖG hϖH hzero x]

@[simp] theorem normQuotientEquivValueModResidueDegree_symm_mk_ofAdd
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (n : ℤ) :
    (N.normQuotientEquivValueModResidueDegree hϖG hϖH hzero).symm
        (QuotientGroup.mk' (integerMultipleSubgroup (N.residueDegree : ℤ))
          (Multiplicative.ofAdd n)) =
      QuotientGroup.mk' N.normSubgroup (ϖG ^ n) := by
  apply (N.normQuotientEquivValueModResidueDegree hϖG hϖH hzero).injective
  rw [N.normQuotientEquivValueModResidueDegree_uniformizer_zpow
      hϖG hϖH hzero n]
  simp

@[simp] theorem normQuotientEquivValueModResidueDegree_zeroSubgroupQuotientToNormQuotient_mk
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x : G) :
    N.normQuotientEquivValueModResidueDegree hϖG hϖH hzero
        (N.zeroSubgroupQuotientToNormQuotient hzero
          (QuotientGroup.mk' vG.zeroSubgroup x)) =
      N.zeroSubgroupQuotientToValueModResidueDegree
        (QuotientGroup.mk' vG.zeroSubgroup x) := by
  rw [N.zeroSubgroupQuotientToNormQuotient_mk hzero x,
    N.normQuotientEquivValueModResidueDegree_mk hϖG hϖH hzero x,
    N.zeroSubgroupQuotientToValueModResidueDegree_mk x]

@[simp]
theorem
normQuotientEquivValueModResidueDegree_zeroQuotientModuloResidueDegreeClassEquivNormQuotient_mk
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup)
    (q : G ⧸ vG.zeroSubgroup) :
    N.normQuotientEquivValueModResidueDegree hϖG hϖH hzero
        (N.zeroQuotientModuloResidueDegreeClassEquivNormQuotient hϖH hzero
          (QuotientGroup.mk' N.residueDegreeClassSubgroup q)) =
      N.zeroSubgroupQuotientToValueModResidueDegree q := by
  refine QuotientGroup.induction_on q ?_
  intro x
  change
    N.normQuotientEquivValueModResidueDegree hϖG hϖH hzero
        (N.zeroQuotientModuloResidueDegreeClassEquivNormQuotient hϖH hzero
          (QuotientGroup.mk' N.residueDegreeClassSubgroup
            (QuotientGroup.mk' vG.zeroSubgroup x))) =
      N.zeroSubgroupQuotientToValueModResidueDegree
        (QuotientGroup.mk' vG.zeroSubgroup x)
  rw [N.zeroQuotientModuloResidueDegreeClassEquivNormQuotient_mk
      hϖH hzero (QuotientGroup.mk' vG.zeroSubgroup x),
    N.zeroSubgroupQuotientToNormQuotient_mk hzero x,
    N.normQuotientEquivValueModResidueDegree_mk hϖG hϖH hzero x,
    N.zeroSubgroupQuotientToValueModResidueDegree_mk x]

@[simp]
theorem
normQuotientEquivValueModResidueDegree_zeroQuotientModuloResidueDegreeClassEquivNormQuotient_mk_mk
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x : G) :
    N.normQuotientEquivValueModResidueDegree hϖG hϖH hzero
        (N.zeroQuotientModuloResidueDegreeClassEquivNormQuotient hϖH hzero
          (QuotientGroup.mk' N.residueDegreeClassSubgroup
            (QuotientGroup.mk' vG.zeroSubgroup x))) =
      QuotientGroup.mk' (integerMultipleSubgroup (N.residueDegree : ℤ))
        (Multiplicative.ofAdd (vG.val x)) := by
  rw [N.zeroQuotientModuloResidueDegreeClassEquivNormQuotient_mk_mk
      hϖH hzero x,
    N.normQuotientEquivValueModResidueDegree_mk_ofAdd hϖG hϖH hzero x]

theorem zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree_apply_eq_norm_composite
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup)
    (z : (G ⧸ vG.zeroSubgroup) ⧸ N.residueDegreeClassSubgroup) :
    N.zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree hϖG z =
      N.normQuotientEquivValueModResidueDegree hϖG hϖH hzero
        (N.zeroQuotientModuloResidueDegreeClassEquivNormQuotient hϖH hzero z) := by
  refine QuotientGroup.induction_on z ?_
  intro q
  refine QuotientGroup.induction_on q ?_
  intro x
  change
    N.zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree hϖG
        (QuotientGroup.mk' N.residueDegreeClassSubgroup
          (QuotientGroup.mk' vG.zeroSubgroup x)) =
      N.normQuotientEquivValueModResidueDegree hϖG hϖH hzero
        (N.zeroQuotientModuloResidueDegreeClassEquivNormQuotient hϖH hzero
          (QuotientGroup.mk' N.residueDegreeClassSubgroup
            (QuotientGroup.mk' vG.zeroSubgroup x)))
  rw [N.zeroQuotientModuloResidueDegreeClassEquivValueModResidueDegree_mk
      hϖG (QuotientGroup.mk' vG.zeroSubgroup x),
    N.zeroQuotientModuloResidueDegreeClassEquivNormQuotient_mk
      hϖH hzero (QuotientGroup.mk' vG.zeroSubgroup x),
    N.normQuotientEquivValueModResidueDegree_zeroSubgroupQuotientToNormQuotient_mk
      hϖG hϖH hzero x]

end ValuedNorm

end DiscreteValuationField

end

end LocalFieldTheory

universe u v

namespace LocalFieldTheory

noncomputable section

namespace DiscreteValuationField
namespace ValuedNorm

variable {G : Type u} {H : Type v} [Group G] [Group H]
variable {vG : MultiplicativeIntegerValuation G}
variable {vH : MultiplicativeIntegerValuation H}
variable (N : ValuedNorm vG vH)

theorem normQuotient_mk_eq_one_iff_mem [(N.normSubgroup).Normal] (x : G) :
    QuotientGroup.mk' N.normSubgroup x = 1 ↔ x ∈ N.normSubgroup := by
  simp [QuotientGroup.mk'_apply]

theorem normQuotient_mk_eq_iff_div_mem [(N.normSubgroup).Normal] (x y : G) :
    QuotientGroup.mk' N.normSubgroup x =
        QuotientGroup.mk' N.normSubgroup y ↔
      x / y ∈ N.normSubgroup := by
  simpa [QuotientGroup.mk'_apply] using
    (QuotientGroup.eq_iff_div_mem
      (N := N.normSubgroup) (x := x) (y := y))

theorem normQuotient_mk_eq_iff_inv_mul_mem [(N.normSubgroup).Normal]
    (x y : G) :
    QuotientGroup.mk' N.normSubgroup x =
        QuotientGroup.mk' N.normSubgroup y ↔
      y⁻¹ * x ∈ N.normSubgroup := by
  rw [N.normQuotient_mk_eq_iff_div_mem x y,
    N.div_mem_normSubgroup_iff_inv_mul_mem_normSubgroup x y]

theorem normQuotient_mk_eq_iff_residueDegree_dvd_valuation_difference
    [(N.normSubgroup).Normal]
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x y : G) :
    QuotientGroup.mk' N.normSubgroup x =
        QuotientGroup.mk' N.normSubgroup y ↔
      (N.residueDegree : ℤ) ∣ vG.val x - vG.val y := by
  rw [N.normQuotient_mk_eq_iff_div_mem x y,
    N.div_mem_normSubgroup_iff_residueDegree_dvd_valuation_difference_of_zeroSubgroup_le
      hϖH hzero x y]

theorem normQuotient_mk_eq_iff_inv_mul_residueDegree_dvd
    [(N.normSubgroup).Normal]
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x y : G) :
    QuotientGroup.mk' N.normSubgroup x =
        QuotientGroup.mk' N.normSubgroup y ↔
      (N.residueDegree : ℤ) ∣ vG.val x - vG.val y := by
  rw [N.normQuotient_mk_eq_iff_inv_mul_mem x y,
    N.inv_mul_mem_normSubgroup_iff_residueDegree_dvd_valuation_difference_of_zeroSubgroup_le
      hϖH hzero x y]

theorem inv_mul_mem_normSubgroup_of_normQuotient_mk_eq
    [(N.normSubgroup).Normal] {x y : G}
    (hxy : QuotientGroup.mk' N.normSubgroup x =
        QuotientGroup.mk' N.normSubgroup y) :
    y⁻¹ * x ∈ N.normSubgroup :=
  (N.normQuotient_mk_eq_iff_inv_mul_mem x y).1 hxy

theorem normQuotient_mk_eq_of_inv_mul_mem
    [(N.normSubgroup).Normal] {x y : G}
    (hxy : y⁻¹ * x ∈ N.normSubgroup) :
    QuotientGroup.mk' N.normSubgroup x =
      QuotientGroup.mk' N.normSubgroup y :=
  (N.normQuotient_mk_eq_iff_inv_mul_mem x y).2 hxy

theorem normQuotient_mk_eq_of_val_eq [(N.normSubgroup).Normal]
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup)
    {x y : G} (hxy : vG.val x = vG.val y) :
    QuotientGroup.mk' N.normSubgroup x =
      QuotientGroup.mk' N.normSubgroup y := by
  rw [N.normQuotient_mk_eq_iff_div_mem x y]
  exact hzero ((vG.div_mem_zeroSubgroup_iff x y).2 hxy)

theorem normQuotient_mk_eq_uniformizer_zpow_val
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x : G) :
    QuotientGroup.mk' N.normSubgroup x =
      QuotientGroup.mk' N.normSubgroup (ϖG ^ vG.val x) := by
  apply N.normQuotient_mk_eq_of_val_eq hzero
  rw [vG.val_uniformizer_zpow hϖG (vG.val x)]

theorem normQuotient_mk_eq_uniformizer_zpow_iff
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x : G) (n : ℤ) :
    QuotientGroup.mk' N.normSubgroup x =
        QuotientGroup.mk' N.normSubgroup (ϖG ^ n) ↔
      (N.residueDegree : ℤ) ∣ vG.val x - n := by
  rw [N.normQuotient_mk_eq_iff_residueDegree_dvd_valuation_difference
      hϖH hzero x (ϖG ^ n),
    vG.val_uniformizer_zpow hϖG n]

theorem normQuotient_uniformizer_zpow_mk_eq_iff
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (m n : ℤ) :
    QuotientGroup.mk' N.normSubgroup (ϖG ^ m) =
        QuotientGroup.mk' N.normSubgroup (ϖG ^ n) ↔
      (N.residueDegree : ℤ) ∣ m - n := by
  rw [N.normQuotient_mk_eq_iff_residueDegree_dvd_valuation_difference
      hϖH hzero (ϖG ^ m) (ϖG ^ n),
    vG.val_uniformizer_zpow hϖG m, vG.val_uniformizer_zpow hϖG n]

theorem normQuotient_uniformizer_zpow_residueDegree_eq_one
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) :
    QuotientGroup.mk' N.normSubgroup
        (ϖG ^ (N.residueDegree : ℤ)) = 1 := by
  let _hϖG := hϖG
  rw [N.normQuotient_mk_eq_one_iff_mem]
  exact N.mem_normSubgroup_of_residueDegree_dvd_val_of_zeroSubgroup_le
    hϖH hzero (by
      simp)

theorem normQuotient_uniformizer_zpow_add_residueDegree_mul_mk_eq
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (n k : ℤ) :
    QuotientGroup.mk' N.normSubgroup
        (ϖG ^ (n + (N.residueDegree : ℤ) * k)) =
      QuotientGroup.mk' N.normSubgroup (ϖG ^ n) :=
  (N.normQuotient_uniformizer_zpow_mk_eq_iff
    hϖG hϖH hzero (n + (N.residueDegree : ℤ) * k) n).2
    (N.residueDegree_dvd_add_residueDegree_mul_sub n k)

theorem normQuotient_mk_eq_uniformizerClass_zpow_val
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x : G) :
    QuotientGroup.mk' N.normSubgroup x =
      (QuotientGroup.mk' N.normSubgroup ϖG) ^ vG.val x := by
  rw [← (QuotientGroup.mk' N.normSubgroup).map_zpow ϖG (vG.val x)]
  exact N.normQuotient_mk_eq_uniformizer_zpow_val hϖG hzero x

theorem normQuotient_mk_eq_uniformizerClass_zpow_iff
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x : G) (n : ℤ) :
    QuotientGroup.mk' N.normSubgroup x =
        (QuotientGroup.mk' N.normSubgroup ϖG) ^ n ↔
      (N.residueDegree : ℤ) ∣ vG.val x - n := by
  rw [← (QuotientGroup.mk' N.normSubgroup).map_zpow ϖG n]
  exact N.normQuotient_mk_eq_uniformizer_zpow_iff
    hϖG hϖH hzero x n

theorem normQuotient_uniformizerClass_zpow_eq_iff
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (m n : ℤ) :
    (QuotientGroup.mk' N.normSubgroup ϖG) ^ m =
        (QuotientGroup.mk' N.normSubgroup ϖG) ^ n ↔
      (N.residueDegree : ℤ) ∣ m - n := by
  rw [← (QuotientGroup.mk' N.normSubgroup).map_zpow ϖG m,
    ← (QuotientGroup.mk' N.normSubgroup).map_zpow ϖG n]
  exact N.normQuotient_uniformizer_zpow_mk_eq_iff
    hϖG hϖH hzero m n

theorem normQuotient_uniformizerClass_zpow_eq_of_sub_dvd
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) {m n : ℤ}
    (hmn : (N.residueDegree : ℤ) ∣ m - n) :
    (QuotientGroup.mk' N.normSubgroup ϖG) ^ m =
      (QuotientGroup.mk' N.normSubgroup ϖG) ^ n :=
  (N.normQuotient_uniformizerClass_zpow_eq_iff
    hϖG hϖH hzero m n).2 hmn

theorem normQuotient_uniformizerClass_zpow_add_residueDegree_mul_eq
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (n k : ℤ) :
    (QuotientGroup.mk' N.normSubgroup ϖG) ^
        (n + (N.residueDegree : ℤ) * k) =
      (QuotientGroup.mk' N.normSubgroup ϖG) ^ n :=
  N.normQuotient_uniformizerClass_zpow_eq_of_sub_dvd hϖG hϖH hzero
    (N.residueDegree_dvd_add_residueDegree_mul_sub n k)

theorem normQuotient_uniformizerClass_zpow_residueDegree_eq_one
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) :
    (QuotientGroup.mk' N.normSubgroup ϖG) ^ (N.residueDegree : ℤ) = 1 := by
  rw [← (QuotientGroup.mk' N.normSubgroup).map_zpow
    ϖG (N.residueDegree : ℤ)]
  exact N.normQuotient_uniformizer_zpow_residueDegree_eq_one
    hϖG hϖH hzero

theorem normQuotient_uniformizerClass_zpow_eq_one_iff
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (n : ℤ) :
    (QuotientGroup.mk' N.normSubgroup ϖG) ^ n = 1 ↔
      (N.residueDegree : ℤ) ∣ n := by
  rw [← (QuotientGroup.mk' N.normSubgroup).map_zpow ϖG n]
  simpa [zpow_zero, sub_zero] using
    (N.normQuotient_uniformizer_zpow_mk_eq_iff
      hϖG hϖH hzero n 0)

theorem normQuotient_generated_by_uniformizerClass
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup)
    (q : G ⧸ N.normSubgroup) :
    ∃ n : ℤ, q = (QuotientGroup.mk' N.normSubgroup ϖG) ^ n := by
  refine QuotientGroup.induction_on q ?_
  intro x
  exact ⟨vG.val x,
    N.normQuotient_mk_eq_uniformizerClass_zpow_val
      hϖG hzero x⟩

theorem normQuotient_closure_uniformizerClass_eq_top
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) :
    Subgroup.closure
        ({QuotientGroup.mk' N.normSubgroup ϖG} : Set (G ⧸ N.normSubgroup)) =
      ⊤ := by
  apply le_antisymm
  · exact le_top
  · intro q hq
    rcases N.normQuotient_generated_by_uniformizerClass hϖG hzero q with
      ⟨n, hqpow⟩
    rw [hqpow]
    exact Subgroup.zpow_mem
      (Subgroup.closure
        ({QuotientGroup.mk' N.normSubgroup ϖG} : Set (G ⧸ N.normSubgroup)))
      (Subgroup.subset_closure (by simp)) n

@[simp] theorem normQuotientEquivValueModResidueDegree_uniformizerClass_zpow
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (n : ℤ) :
    N.normQuotientEquivValueModResidueDegree hϖG hϖH hzero
        ((QuotientGroup.mk' N.normSubgroup ϖG) ^ n) =
      QuotientGroup.mk' (integerMultipleSubgroup (N.residueDegree : ℤ))
        (Multiplicative.ofAdd n) := by
  rw [← (QuotientGroup.mk' N.normSubgroup).map_zpow ϖG n]
  exact N.normQuotientEquivValueModResidueDegree_uniformizer_zpow
    hϖG hϖH hzero n

@[simp] theorem normQuotientEquivValueModResidueDegree_symm_mk_ofAdd_uniformizerClass_zpow
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (n : ℤ) :
    (N.normQuotientEquivValueModResidueDegree hϖG hϖH hzero).symm
        (QuotientGroup.mk' (integerMultipleSubgroup (N.residueDegree : ℤ))
          (Multiplicative.ofAdd n)) =
      (QuotientGroup.mk' N.normSubgroup ϖG) ^ n := by
  rw [N.normQuotientEquivValueModResidueDegree_symm_mk_ofAdd
      hϖG hϖH hzero n,
    ← (QuotientGroup.mk' N.normSubgroup).map_zpow ϖG n]

noncomputable def normQuotientEquivZMod
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) :
    G ⧸ N.normSubgroup ≃* Multiplicative (ZMod N.residueDegree) :=
  (N.normQuotientEquivValueModResidueDegree hϖG hϖH hzero).trans
    (valueModIntegerMultipleSubgroupEquivZMod (N.residueDegree : ℤ))

@[simp] theorem normQuotientEquivZMod_mk
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x : G) :
    N.normQuotientEquivZMod hϖG hϖH hzero
        (QuotientGroup.mk' N.normSubgroup x) =
      Multiplicative.ofAdd ((vG.val x : ℤ) : ZMod N.residueDegree) := by
  rw [normQuotientEquivZMod, MulEquiv.trans_apply,
    N.normQuotientEquivValueModResidueDegree_mk_ofAdd hϖG hϖH hzero x]
  rfl

@[simp] theorem normQuotientEquivZMod_uniformizer_zpow
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (n : ℤ) :
    N.normQuotientEquivZMod hϖG hϖH hzero
        (QuotientGroup.mk' N.normSubgroup (ϖG ^ n)) =
      Multiplicative.ofAdd ((n : ℤ) : ZMod N.residueDegree) := by
  rw [N.normQuotientEquivZMod_mk hϖG hϖH hzero (ϖG ^ n),
    vG.val_uniformizer_zpow hϖG n]

@[simp] theorem normQuotientEquivZMod_uniformizerClass_zpow
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (n : ℤ) :
    N.normQuotientEquivZMod hϖG hϖH hzero
        ((QuotientGroup.mk' N.normSubgroup ϖG) ^ n) =
      Multiplicative.ofAdd ((n : ℤ) : ZMod N.residueDegree) := by
  rw [← (QuotientGroup.mk' N.normSubgroup).map_zpow ϖG n,
    N.normQuotientEquivZMod_uniformizer_zpow hϖG hϖH hzero n]

@[simp] theorem normQuotientEquivZMod_symm_mk_ofAdd
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (n : ℤ) :
    (N.normQuotientEquivZMod hϖG hϖH hzero).symm
        (Multiplicative.ofAdd ((n : ℤ) : ZMod N.residueDegree)) =
      QuotientGroup.mk' N.normSubgroup (ϖG ^ n) := by
  apply (N.normQuotientEquivZMod hϖG hϖH hzero).injective
  rw [MulEquiv.apply_symm_apply,
    N.normQuotientEquivZMod_uniformizer_zpow hϖG hϖH hzero n]

theorem card_normQuotient_eq_residueDegree
    [(N.normSubgroup).Normal]
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup)
    [NeZero N.residueDegree]
    [Finite (G ⧸ N.normSubgroup)] :
    Nat.card (G ⧸ N.normSubgroup) = N.residueDegree := by
  calc
    Nat.card (G ⧸ N.normSubgroup) =
        Nat.card (Multiplicative (ZMod N.residueDegree)) :=
      Nat.card_congr
        (N.normQuotientEquivZMod hϖG hϖH hzero).toEquiv
    _ = Nat.card (ZMod N.residueDegree) :=
      Nat.card_congr Multiplicative.toAdd
    _ = N.residueDegree := Nat.card_zmod N.residueDegree

theorem uniformizer_zpow_mem_normSubgroup_iff_of_zeroSubgroup_le
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (n : ℤ) :
    ϖG ^ n ∈ N.normSubgroup ↔ (N.residueDegree : ℤ) ∣ n := by
  rw [N.mem_normSubgroup_iff_residueDegree_dvd_val_of_zeroSubgroup_le
      hϖH hzero (ϖG ^ n),
    vG.val_uniformizer_zpow hϖG n]

theorem uniformizer_zpow_div_mem_normSubgroup_iff_of_zeroSubgroup_le
    {ϖG : G} (hϖG : vG.IsUniformizer ϖG)
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (m n : ℤ) :
    ϖG ^ m / ϖG ^ n ∈ N.normSubgroup ↔
      (N.residueDegree : ℤ) ∣ m - n := by
  rw [N.div_mem_normSubgroup_iff_residueDegree_dvd_valuation_difference_of_zeroSubgroup_le
      hϖH hzero (ϖG ^ m) (ϖG ^ n),
    vG.val_uniformizer_zpow hϖG m, vG.val_uniformizer_zpow hϖG n]

theorem mem_normSubgroup_iff_exists_zeroSubgroup_mul_norm_uniformizer_zpow_eq
    {ϖH : H} (hϖH : vH.IsUniformizer ϖH)
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x : G) :
    x ∈ N.normSubgroup ↔
      ∃ u : G, u ∈ vG.zeroSubgroup ∧
        ∃ n : ℤ, x = u * N.toHom (ϖH ^ n) := by
  constructor
  · exact N.exists_zeroSubgroup_mul_norm_uniformizer_zpow_eq_of_mem_normSubgroup
      hϖH
  · rintro ⟨u, hu, n, hx⟩
    rw [hx]
    exact N.normSubgroup.mul_mem (hzero hu)
      ((MonoidHom.mem_range (f := N.toHom)).2 ⟨ϖH ^ n, rfl⟩)

theorem normSubgroup_mul_iff_right {x h : G} (hh : h ∈ N.normSubgroup) :
    x * h ∈ N.normSubgroup ↔ x ∈ N.normSubgroup := by
  constructor
  · intro hxh
    have h : (x * h) * h⁻¹ ∈ N.normSubgroup :=
      N.normSubgroup.mul_mem hxh (N.normSubgroup.inv_mem hh)
    simpa [mul_assoc] using h
  · intro hx
    exact N.normSubgroup.mul_mem hx hh

theorem normSubgroup_mul_iff_left {h x : G} (hh : h ∈ N.normSubgroup) :
    h * x ∈ N.normSubgroup ↔ x ∈ N.normSubgroup := by
  constructor
  · intro hhx
    have h : h⁻¹ * (h * x) ∈ N.normSubgroup :=
      N.normSubgroup.mul_mem (N.normSubgroup.inv_mem hh) hhx
    simpa [mul_assoc] using h
  · intro hx
    exact N.normSubgroup.mul_mem hh hx

theorem normSubgroup_div_iff_right {x h : G} (hh : h ∈ N.normSubgroup) :
    x / h ∈ N.normSubgroup ↔ x ∈ N.normSubgroup := by
  simpa [div_eq_mul_inv] using
    N.normSubgroup_mul_iff_right (x := x) (h := h⁻¹)
      (N.normSubgroup.inv_mem hh)

theorem normSubgroup_div_iff_left {h x : G} (hh : h ∈ N.normSubgroup) :
    h / x ∈ N.normSubgroup ↔ x ∈ N.normSubgroup := by
  constructor
  · intro hhx
    have h : h⁻¹ * (h / x) ∈ N.normSubgroup :=
      N.normSubgroup.mul_mem (N.normSubgroup.inv_mem hh) hhx
    have hxinv : x⁻¹ ∈ N.normSubgroup := by
      simpa [div_eq_mul_inv, mul_assoc] using h
    simpa using N.normSubgroup.inv_mem hxinv
  · intro hx
    exact N.normSubgroup.div_mem hh hx

theorem normSubgroup_mul_norm_iff (x : G) (y : H) :
    x * N.toHom y ∈ N.normSubgroup ↔ x ∈ N.normSubgroup :=
  N.normSubgroup_mul_iff_right
    ((MonoidHom.mem_range (f := N.toHom)).2 ⟨y, rfl⟩)

theorem normSubgroup_norm_mul_iff (y : H) (x : G) :
    N.toHom y * x ∈ N.normSubgroup ↔ x ∈ N.normSubgroup :=
  N.normSubgroup_mul_iff_left
    ((MonoidHom.mem_range (f := N.toHom)).2 ⟨y, rfl⟩)

theorem normSubgroup_div_norm_iff (x : G) (y : H) :
    x / N.toHom y ∈ N.normSubgroup ↔ x ∈ N.normSubgroup :=
  N.normSubgroup_div_iff_right
    ((MonoidHom.mem_range (f := N.toHom)).2 ⟨y, rfl⟩)

theorem normSubgroup_norm_div_iff (y : H) (x : G) :
    N.toHom y / x ∈ N.normSubgroup ↔ x ∈ N.normSubgroup :=
  N.normSubgroup_div_iff_left
    ((MonoidHom.mem_range (f := N.toHom)).2 ⟨y, rfl⟩)

theorem norm_mul_eq_of_norm_eq_div {x y : G} {z : H}
    (hz : N.toHom z = x / y) :
    N.toHom z * y = x := by
  have h := congrArg (fun t : G => t * y) hz
  simpa [div_eq_mul_inv, mul_assoc] using h

theorem norm_eq_div_of_norm_mul_eq {x y : G} {z : H}
    (hz : N.toHom z * y = x) :
    N.toHom z = x / y := by
  have h := congrArg (fun t : G => t * y⁻¹) hz
  simpa [div_eq_mul_inv, mul_assoc] using h

theorem mul_norm_eq_of_norm_eq_inv_mul {x y : G} {z : H}
    (hz : N.toHom z = y⁻¹ * x) :
    y * N.toHom z = x := by
  have h := congrArg (fun t : G => y * t) hz
  simpa [mul_assoc] using h

theorem norm_eq_inv_mul_of_mul_norm_eq {x y : G} {z : H}
    (hz : y * N.toHom z = x) :
    N.toHom z = y⁻¹ * x := by
  have h := congrArg (fun t : G => y⁻¹ * t) hz
  simpa [mul_assoc] using h

theorem div_mem_normSubgroup_iff_exists_norm_mul_eq (x y : G) :
    x / y ∈ N.normSubgroup ↔ ∃ z : H, N.toHom z * y = x := by
  constructor
  · intro hxy
    rcases (MonoidHom.mem_range (f := N.toHom)).1 hxy with ⟨z, hz⟩
    exact ⟨z, N.norm_mul_eq_of_norm_eq_div hz⟩
  · rintro ⟨z, hz⟩
    exact (MonoidHom.mem_range (f := N.toHom)).2
      ⟨z, N.norm_eq_div_of_norm_mul_eq hz⟩

theorem exists_norm_mul_eq_of_div_mem_normSubgroup
    {x y : G} (hxy : x / y ∈ N.normSubgroup) :
    ∃ z : H, N.toHom z * y = x :=
  (N.div_mem_normSubgroup_iff_exists_norm_mul_eq x y).1 hxy

theorem div_mem_normSubgroup_of_exists_norm_mul_eq
    {x y : G} (hxy : ∃ z : H, N.toHom z * y = x) :
    x / y ∈ N.normSubgroup :=
  (N.div_mem_normSubgroup_iff_exists_norm_mul_eq x y).2 hxy

theorem inv_mul_mem_normSubgroup_iff_exists_mul_norm_eq (x y : G) :
    y⁻¹ * x ∈ N.normSubgroup ↔ ∃ z : H, y * N.toHom z = x := by
  constructor
  · intro hxy
    rcases (MonoidHom.mem_range (f := N.toHom)).1 hxy with ⟨z, hz⟩
    exact ⟨z, N.mul_norm_eq_of_norm_eq_inv_mul hz⟩
  · rintro ⟨z, hz⟩
    exact (MonoidHom.mem_range (f := N.toHom)).2
      ⟨z, N.norm_eq_inv_mul_of_mul_norm_eq hz⟩

theorem exists_mul_norm_eq_of_inv_mul_mem_normSubgroup
    {x y : G} (hxy : y⁻¹ * x ∈ N.normSubgroup) :
    ∃ z : H, y * N.toHom z = x :=
  (N.inv_mul_mem_normSubgroup_iff_exists_mul_norm_eq x y).1 hxy

theorem inv_mul_mem_normSubgroup_of_exists_mul_norm_eq
    {x y : G} (hxy : ∃ z : H, y * N.toHom z = x) :
    y⁻¹ * x ∈ N.normSubgroup :=
  (N.inv_mul_mem_normSubgroup_iff_exists_mul_norm_eq x y).2 hxy

theorem normQuotient_mk_eq_iff_exists_mul_norm_eq
    [(N.normSubgroup).Normal] (x y : G) :
    QuotientGroup.mk' N.normSubgroup x =
        QuotientGroup.mk' N.normSubgroup y ↔
      ∃ z : H, y * N.toHom z = x := by
  rw [N.normQuotient_mk_eq_iff_inv_mul_mem x y,
    N.inv_mul_mem_normSubgroup_iff_exists_mul_norm_eq x y]

theorem zeroSubgroupQuotientToNormQuotient_mk_eq_iff_exists_mul_norm_eq
    [(N.normSubgroup).Normal]
    (hzero : vG.zeroSubgroup ≤ N.normSubgroup) (x y : G) :
    N.zeroSubgroupQuotientToNormQuotient hzero
        (QuotientGroup.mk' vG.zeroSubgroup x) =
      N.zeroSubgroupQuotientToNormQuotient hzero
        (QuotientGroup.mk' vG.zeroSubgroup y) ↔
      ∃ z : H, y * N.toHom z = x := by
  rw [N.zeroSubgroupQuotientToNormQuotient_mk_eq_iff_inv_mul_mem hzero x y,
    N.inv_mul_mem_normSubgroup_iff_exists_mul_norm_eq x y]

theorem normSubgroup_eq_sup_of_source_decomposition
    (U : Subgroup H) (P : Subgroup G) (ϖ : H) (γ : G)
    (hdecomp :
      ∀ y : H, ∃ u : H, u ∈ U ∧ ∃ n : ℤ, y = u * ϖ ^ n)
    (hU : Subgroup.map N.toHom U = P)
    (hϖ : N.toHom ϖ = γ) :
    N.normSubgroup = P ⊔ Subgroup.closure ({γ} : Set G) := by
  apply le_antisymm
  · intro x hx
    rcases hx with ⟨y, rfl⟩
    rcases hdecomp y with ⟨u, hu, n, hy⟩
    have hNuP : N.toHom u ∈ P := by
      have hmap : N.toHom u ∈ Subgroup.map N.toHom U := ⟨u, hu, rfl⟩
      simpa [hU] using hmap
    have hγ : γ ^ n ∈ Subgroup.closure ({γ} : Set G) :=
      (Subgroup.closure ({γ} : Set G)).zpow_mem
        (Subgroup.subset_closure (by simp)) n
    rw [hy, N.toHom.map_mul, N.toHom.map_zpow, hϖ]
    exact (P ⊔ Subgroup.closure ({γ} : Set G)).mul_mem
      ((le_sup_left : P ≤ P ⊔ Subgroup.closure ({γ} : Set G)) hNuP)
      ((le_sup_right : Subgroup.closure ({γ} : Set G) ≤
          P ⊔ Subgroup.closure ({γ} : Set G)) hγ)
  · exact sup_le
      (by
        intro x hx
        have hxmap : x ∈ Subgroup.map N.toHom U := by
          simpa [hU] using hx
        rcases hxmap with ⟨u, _hu, hux⟩
        exact ⟨u, hux⟩)
      (by
        rw [Subgroup.closure_le]
        intro x hx
        have hxγ : x = γ := by simpa using hx
        rw [hxγ]
        exact ⟨ϖ, hϖ⟩)

theorem exists_targetSubgroup_mul_generator_zpow_of_mem_normSubgroup
    (U : Subgroup H) (P : Subgroup G) (ϖ : H) (γ : G)
    (hdecomp :
      ∀ y : H, ∃ u : H, u ∈ U ∧ ∃ n : ℤ, y = u * ϖ ^ n)
    (hU : Subgroup.map N.toHom U = P)
    (hϖ : N.toHom ϖ = γ)
    {x : G} (hx : x ∈ N.normSubgroup) :
    ∃ p : G, p ∈ P ∧ ∃ n : ℤ, x = p * γ ^ n := by
  rcases hx with ⟨y, rfl⟩
  rcases hdecomp y with ⟨u, hu, n, hy⟩
  refine ⟨N.toHom u, ?_, n, ?_⟩
  · have hmap : N.toHom u ∈ Subgroup.map N.toHom U := ⟨u, hu, rfl⟩
    simpa [hU] using hmap
  · calc
      N.toHom y = N.toHom (u * ϖ ^ n) := by rw [hy]
      _ = N.toHom u * γ ^ n := by
        rw [N.toHom.map_mul, N.toHom.map_zpow, hϖ]

theorem mem_normSubgroup_of_targetSubgroup_mul_generator_zpow
    (U : Subgroup H) (P : Subgroup G) (ϖ : H) (γ : G)
    (hU : Subgroup.map N.toHom U = P)
    (hϖ : N.toHom ϖ = γ)
    {p x : G} (hp : p ∈ P) {n : ℤ} (hx : x = p * γ ^ n) :
    x ∈ N.normSubgroup := by
  have hpmap : p ∈ Subgroup.map N.toHom U := by
    simpa [hU] using hp
  rcases hpmap with ⟨u, _hu, hup⟩
  refine ⟨u * ϖ ^ n, ?_⟩
  calc
    N.toHom (u * ϖ ^ n) = N.toHom u * N.toHom (ϖ ^ n) := by
      rw [N.toHom.map_mul]
    _ = p * γ ^ n := by rw [N.toHom.map_zpow, hϖ, hup]
    _ = x := hx.symm

theorem mem_normSubgroup_iff_exists_targetSubgroup_mul_generator_zpow
    (U : Subgroup H) (P : Subgroup G) (ϖ : H) (γ : G)
    (hdecomp :
      ∀ y : H, ∃ u : H, u ∈ U ∧ ∃ n : ℤ, y = u * ϖ ^ n)
    (hU : Subgroup.map N.toHom U = P)
    (hϖ : N.toHom ϖ = γ) (x : G) :
    x ∈ N.normSubgroup ↔
      ∃ p : G, p ∈ P ∧ ∃ n : ℤ, x = p * γ ^ n := by
  constructor
  · exact N.exists_targetSubgroup_mul_generator_zpow_of_mem_normSubgroup
      U P ϖ γ hdecomp hU hϖ
  · rintro ⟨p, hp, n, hx⟩
    exact N.mem_normSubgroup_of_targetSubgroup_mul_generator_zpow
      U P ϖ γ hU hϖ hp hx

theorem exists_valuation_generator_multiple_of_mem_normSubgroup
    (U : Subgroup H) (P : Subgroup G) (ϖ : H) (γ : G)
    (hdecomp :
      ∀ y : H, ∃ u : H, u ∈ U ∧ ∃ n : ℤ, y = u * ϖ ^ n)
    (hU : Subgroup.map N.toHom U = P)
    (hϖ : N.toHom ϖ = γ)
    (hP : P ≤ vG.zeroSubgroup)
    {x : G} (hx : x ∈ N.normSubgroup) :
    ∃ n : ℤ, vG.val x = n * vG.val γ := by
  rcases
    N.exists_targetSubgroup_mul_generator_zpow_of_mem_normSubgroup
      U P ϖ γ hdecomp hU hϖ hx with
    ⟨p, hp, n, hxform⟩
  exact ⟨n,
    vG.val_eq_generator_multiple_of_mem_subgroup_mul_zpow
      P hP hp hxform⟩

theorem valuation_generator_of_source_uniformizer
    {ϖ : H} {γ : G}
    (hϖH : vH.IsUniformizer ϖ) (hϖ : N.toHom ϖ = γ) :
    vG.val γ = (N.residueDegree : ℤ) := by
  have h := N.valuation_apply ϖ
  rw [hϖH, mul_one] at h
  rw [← hϖ]
  exact h

theorem targetSubgroup_normal_form_exponent_zero_of_equal_valuation
    (P : Subgroup G) (hP : P ≤ vG.zeroSubgroup)
    {x y p γ : G} (hp : p ∈ P) {n : ℤ}
    (hxy : x / y = p * γ ^ n)
    (hvxy : vG.val x = vG.val y)
    (hγ : vG.val γ ≠ 0) :
    n = 0 := by
  have hquot0 : vG.val (x / y) = 0 :=
    (vG.val_div_eq_zero_iff x y).2 hvxy
  have hform : vG.val (x / y) = n * vG.val γ :=
    vG.val_eq_generator_multiple_of_mem_subgroup_mul_zpow
      P hP hp hxy
  have hn_mul : n * vG.val γ = 0 := by
    rw [← hform, hquot0]
  exact (mul_eq_zero.mp hn_mul).resolve_right hγ

theorem targetSubgroup_quotient_of_mem_normSubgroup_of_equal_valuation
    (U : Subgroup H) (P : Subgroup G) (ϖ : H) (γ : G)
    (hdecomp :
      ∀ y : H, ∃ u : H, u ∈ U ∧ ∃ n : ℤ, y = u * ϖ ^ n)
    (hU : Subgroup.map N.toHom U = P)
    (hϖ : N.toHom ϖ = γ)
    (hP : P ≤ vG.zeroSubgroup)
    (hγ : vG.val γ ≠ 0)
    {x y : G} (hxyN : x / y ∈ N.normSubgroup)
    (hvxy : vG.val x = vG.val y) :
    ∃ p : G, p ∈ P ∧ x / y = p := by
  rcases
    (N.mem_normSubgroup_iff_exists_targetSubgroup_mul_generator_zpow
      U P ϖ γ hdecomp hU hϖ (x / y)).1 hxyN with
    ⟨p, hp, n, hform⟩
  have hn : n = 0 :=
    targetSubgroup_normal_form_exponent_zero_of_equal_valuation
      P hP hp hform hvxy hγ
  exact ⟨p, hp, by simpa [hn] using hform⟩

theorem normSubgroup_quotient_iff_targetSubgroup_of_equal_valuation
    (U : Subgroup H) (P : Subgroup G) (ϖ : H) (γ : G)
    (hdecomp :
      ∀ y : H, ∃ u : H, u ∈ U ∧ ∃ n : ℤ, y = u * ϖ ^ n)
    (hU : Subgroup.map N.toHom U = P)
    (hϖ : N.toHom ϖ = γ)
    (hP : P ≤ vG.zeroSubgroup)
    (hγ : vG.val γ ≠ 0)
    {x y : G} (hvxy : vG.val x = vG.val y) :
    x / y ∈ N.normSubgroup ↔
      ∃ p : G, p ∈ P ∧ x / y = p := by
  constructor
  · intro hxyN
    exact N.targetSubgroup_quotient_of_mem_normSubgroup_of_equal_valuation
      U P ϖ γ hdecomp hU hϖ hP hγ hxyN hvxy
  · rintro ⟨p, hp, hxy⟩
    exact N.mem_normSubgroup_of_targetSubgroup_mul_generator_zpow
      U P ϖ γ hU hϖ hp (n := 0) (by simp [hxy])

theorem targetSubgroup_quotient_of_mem_normSubgroup_of_equal_valuation_of_source_uniformizer
    (U : Subgroup H) (P : Subgroup G) (ϖ : H) (γ : G)
    (hdecomp :
      ∀ y : H, ∃ u : H, u ∈ U ∧ ∃ n : ℤ, y = u * ϖ ^ n)
    (hU : Subgroup.map N.toHom U = P)
    (hϖ : N.toHom ϖ = γ)
    (hP : P ≤ vG.zeroSubgroup)
    (hϖH : vH.IsUniformizer ϖ)
    (hdeg : N.residueDegree ≠ 0)
    {x y : G} (hxyN : x / y ∈ N.normSubgroup)
    (hvxy : vG.val x = vG.val y) :
    ∃ p : G, p ∈ P ∧ x / y = p := by
  apply N.targetSubgroup_quotient_of_mem_normSubgroup_of_equal_valuation
    U P ϖ γ hdecomp hU hϖ hP ?_ hxyN hvxy
  rw [N.valuation_generator_of_source_uniformizer hϖH hϖ]
  exact Int.ofNat_ne_zero.mpr hdeg

theorem normSubgroup_quotient_iff_targetSubgroup_of_equal_valuation_of_source_uniformizer
    (U : Subgroup H) (P : Subgroup G) (ϖ : H) (γ : G)
    (hdecomp :
      ∀ y : H, ∃ u : H, u ∈ U ∧ ∃ n : ℤ, y = u * ϖ ^ n)
    (hU : Subgroup.map N.toHom U = P)
    (hϖ : N.toHom ϖ = γ)
    (hP : P ≤ vG.zeroSubgroup)
    (hϖH : vH.IsUniformizer ϖ)
    (hdeg : N.residueDegree ≠ 0)
    {x y : G} (hvxy : vG.val x = vG.val y) :
    x / y ∈ N.normSubgroup ↔
      ∃ p : G, p ∈ P ∧ x / y = p := by
  apply N.normSubgroup_quotient_iff_targetSubgroup_of_equal_valuation
    U P ϖ γ hdecomp hU hϖ hP ?_ hvxy
  rw [N.valuation_generator_of_source_uniformizer hϖH hϖ]
  exact Int.ofNat_ne_zero.mpr hdeg

theorem equal_valuation_of_targetSubgroup_quotient
    (P : Subgroup G) (hP : P ≤ vG.zeroSubgroup)
    {x y p : G} (hp : p ∈ P) (hxy : x / y = p) :
    vG.val x = vG.val y := by
  have hquot0 : vG.val (x / y) = 0 := by
    rw [hxy]
    exact (vG.mem_zeroSubgroup_iff p).1 (hP hp)
  exact (vG.val_div_eq_zero_iff x y).1 hquot0

end ValuedNorm

end DiscreteValuationField

end

end LocalFieldTheory
end


-- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.FieldRepresentation
section
namespace ClassFormation

open KummerTheory

open CyclicCohomology

noncomputable section

open scoped BigOperators

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

def extensionFixedRepresentationEquiv
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal) :
    (extensionFixedRepresentation A K L hLK hnormal).V ≃+
      ambientFixedAddSubgroup A L where
  toFun x := ⟨x.1, by
    intro l
    exact x.2 ⟨⟨l.1, hLK l.2⟩, l.2⟩⟩
  invFun a := ⟨a.1, by
    intro s
    let l : L.toSubgroup := ⟨s.1.1, s.2⟩
    change A.ρ s.1.1 a.1 = a.1
    exact a.2 l⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv a := by
    apply Subtype.ext
    rfl
  map_add' _ _ := by
    apply Subtype.ext
    rfl

@[simp]
theorem extensionFixedRepresentationEquiv_apply_coe
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    (a : (extensionFixedRepresentation A K L hLK hnormal).V) :
    ((extensionFixedRepresentationEquiv A K L hLK hnormal a :
        ambientFixedAddSubgroup A L) : A.V) = a.1 :=
  rfl

@[simp]
theorem extensionFixedRepresentationEquiv_symm_apply_coe
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    (a : ambientFixedAddSubgroup A L) :
    ((extensionFixedRepresentationEquiv A K L hLK hnormal).symm a).1 = a.1 :=
  rfl

theorem extensionFixedRepresentation_action_coe
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    (q : K.toSubgroup ⧸ extensionSubgroup K L hLK)
    (a : (extensionFixedRepresentation A K L hLK hnormal).V) :
    ((extensionFixedRepresentation A K L hLK hnormal).ρ q a).1 =
      relativeCosetAction A K L hLK
        (extensionFixedRepresentationEquiv A K L hLK hnormal a) q := by
  let := hnormal
  refine Quotient.inductionOn' q ?_
  intro k
  rw [relativeCosetAction_mk]
  rfl

theorem extensionFixedRepresentation_norm_coe
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : (extensionFixedRepresentation A K L hLK hnormal).V) :
    letI := hnormal
    letI := Fintype.ofFinite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)
    ((extensionFixedRepresentation A K L hLK hnormal).norm.asHom.hom a).1 =
      ((relativeNorm A K L hLK
        (extensionFixedRepresentationEquiv A K L hLK hnormal a) :
          ambientFixedAddSubgroup A K) : A.V) := by
  let := hnormal
  let := Fintype.ofFinite
    (K.toSubgroup ⧸ extensionSubgroup K L hLK)
  rw [relativeNorm_apply_coe]
  simp only [Rep.norm, Representation.norm, relativeNormValue]
  let M := extensionFixedRepresentation A K L hLK hnormal
  let : Module ℤ M.V := M.hV2
  change ((∑ q, M.ρ q) a).1 =
    ∑ q, relativeCosetAction A K L hLK
      (extensionFixedRepresentationEquiv A K L hLK hnormal a) q
  rw [LinearMap.sum_apply]
  let coeToAmbient :
      (extensionFixedRepresentation A K L hLK hnormal).V →+ A.V :=
    { toFun := fun x => x.1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change coeToAmbient (∑ q, M.ρ q a) =
    ∑ q, relativeCosetAction A K L hLK
      (extensionFixedRepresentationEquiv A K L hLK hnormal a) q
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro q _
  exact extensionFixedRepresentation_action_coe A K L hLK hnormal q a

end
end ClassFormation
end


import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book098GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book099GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book100GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book101GlobalClassFieldTheory

-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ConductorSupport
section
open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

namespace ConductorialSubgroup

theorem mem_narrowFiniteConductor_support_iff_narrowFiniteLocalConductorExponent_ne_zero
    (H : ConductorialSubgroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ H.narrowFiniteConductor.support ↔
      H.narrowFiniteLocalConductorExponent v ≠ 0 := by
  rw [Finsupp.mem_support_iff,
    H.narrowFiniteConductor_apply_eq_narrowFiniteLocalConductorExponent v]

theorem
    mem_narrowFiniteConductor_support_iff_not_localHigherUnitClassSubgroup_zero_le
    (H : ConductorialSubgroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ H.narrowFiniteConductor.support ↔
      ¬ RayClass.localHigherUnitClassSubgroup v 0 ≤ H.1 := by
  rw [H.mem_narrowFiniteConductor_support_iff_narrowFiniteLocalConductorExponent_ne_zero
      v,
    ne_eq,
    H.narrowFiniteLocalConductorExponent_eq_zero_iff v]

end ConductorialSubgroup

theorem localHigherUnitClassSubgroup_zero_le_ideleClassNorm_range_of_chosenUnramified
    {L : Type}
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    RayClass.localHigherUnitClassSubgroup v 0 ≤
      (OrdinaryIdeleClass.normToBase K L).range := by
  rintro _ ⟨x, hx, rfl⟩
  apply
    Reciprocity.finitePlaceIdeleClass_mem_ideleClassNorm_range_of_mem_chosenLocalNorm
      (K := K) (L := L) v x
  apply
    adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v hunram
  rw [← RayClass.localHigherUnitGroup_zero]
  exact hx

theorem localHigherUnitClassSubgroup_zero_le_ideleClassNorm_range_of_isUnramifiedAt
    {L : Type}
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      Algebra.IsUnramifiedAt (𝓞 K)
        (finitePlaceExtensionCentre
          (K := K) (L := L) v
          (chosenFinitePlaceExtension (L := L) v)).asIdeal) :
    RayClass.localHigherUnitClassSubgroup v 0 ≤
      (OrdinaryIdeleClass.normToBase K L).range :=
  localHigherUnitClassSubgroup_zero_le_ideleClassNorm_range_of_chosenUnramified
    (K := K) (L := L) v
    (chosenFinitePlaceIsUnramified_of_isUnramifiedAt
      (K := K) (L := L) v hunram)

theorem finitePlaceIdeleClass_range_le_ideleClassNorm_range_of_splitsCompletely
    {L : Type}
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      FinitePlaceSplitsCompletely
        (K := K) (L := L) v) :
    (IdeleGroup.finitePlaceIdeleClass v).range ≤
      (OrdinaryIdeleClass.normToBase K L).range := by
  rintro _ ⟨x, rfl⟩
  apply
    Reciprocity.finitePlaceIdeleClass_mem_ideleClassNorm_range_of_mem_chosenLocalNorm
      (K := K) (L := L) v x
  rw [
    chosenFinitePlaceLocalNormSubgroup_eq_top_of_splitsCompletely
      (K := K) (L := L) v hsplit]
  exact Subgroup.mem_top x

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.FiniteAbelianClassification
section
noncomputable section

namespace ClassFormation

open CyclicCohomology KummerTheory

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace FiniteAbelianSubextension

variable {K : ClosedSubgroup G}

local instance extensionQuotient_normal
    {G : Type*} [Group G] [TopologicalSpace G] {K : ClosedSubgroup G}
    (L : FiniteAbelianSubextension K) :
    (extensionSubgroup K L.field L.below).Normal :=
  L.normal

local instance representedQuotient_finite
    {G : Type*} [Group G] [TopologicalSpace G] {K : ClosedSubgroup G}
    (L : FiniteAbelianSubextension K) :
    Finite (K.toSubgroup ⧸ extensionSubgroup K L.field L.below) :=
  L.finite

def NormOpenAddSubgroup (A : Rep ℤ G) (K : ClosedSubgroup G) :=
  {H : AddSubgroup (ambientFixedAddSubgroup A K) //
    IsNormOpen A K (H : Set (ambientFixedAddSubgroup A K))}

instance normOpenAddSubgroupPartialOrder (A : Rep ℤ G)
    (K : ClosedSubgroup G) : PartialOrder (NormOpenAddSubgroup A K) :=
  PartialOrder.lift (fun H => H.1) (fun _ _ h => Subtype.ext h)

def normSubgroupMap (A : Rep ℤ G)
    (L : FiniteAbelianSubextension K) : NormOpenAddSubgroup A K := by
  refine ⟨L.normSubgroup A, ?_⟩
  simpa [FiniteAbelianSubextension.normSubgroup,
    FiniteGaloisSubextension.normSubgroup] using
    ClassFormation.normSubgroup_isOpen A K
      L.toFiniteGaloisExtension

@[simp]
theorem normSubgroupMap_val
    (A : Rep ℤ G) (L : FiniteAbelianSubextension K) :
    (L.normSubgroupMap A).1 = L.normSubgroup A :=
  rfl

theorem sup_normSubgroup_isOpen (A : Rep ℤ G)
    (L₁ L₂ : FiniteAbelianSubextension K) :
    IsNormOpen A K
      ((L₁.normSubgroup A ⊔ L₂.normSubgroup A :
        AddSubgroup (ambientFixedAddSubgroup A K)) :
        Set (ambientFixedAddSubgroup A K)) := by
  apply (normTopology_addSubgroup_isOpen_iff A K
    (L₁.normSubgroup A ⊔ L₂.normSubgroup A)).2
  refine ⟨L₁.toFiniteGaloisExtension, ?_⟩
  change L₁.normSubgroup A ≤ L₁.normSubgroup A ⊔ L₂.normSubgroup A
  exact le_sup_left

private theorem normSubgroup_compositum_eq_inf_of_reciprocity_bijective
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    (K : FiniteAbstractField G)
    (L₁ L₂ : FiniteAbelianSubextension K.field)
    (hbij₁ : Function.Bijective
      (D.finiteReciprocityHom A v hAxiom K L₁.field L₁.below))
    (hbij₂ : Function.Bijective
      (D.finiteReciprocityHom A v hAxiom K L₂.field L₂.below))
    (hbijP : Function.Bijective
      (D.finiteReciprocityHom A v hAxiom K (L₁.compositum L₂).field
        (L₁.compositum L₂).below)) :
    (L₁.compositum L₂).normSubgroup A =
      L₁.normSubgroup A ⊓ L₂.normSubgroup A := by
  let P := L₁.compositum L₂
  let hP₁ : P.field.toSubgroup ≤ L₁.field.toSubgroup := by
    change (L₁.field.toSubgroup ⊓ L₂.field.toSubgroup) ≤
      L₁.field.toSubgroup
    exact inf_le_left
  let hP₂ : P.field.toSubgroup ≤ L₂.field.toSubgroup := by
    change (L₁.field.toSubgroup ⊓ L₂.field.toSubgroup) ≤
      L₂.field.toSubgroup
    exact inf_le_right
  let EKK : FiniteAbstractFieldExtension G :=
    { field := K
      base := K
      below := le_rfl
      finiteQuotient := (FiniteGaloisSubextension.refl K.field).finite }
  let : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field K.field le_rfl) :=
    (FiniteGaloisSubextension.refl K.field).finite
  apply le_antisymm
  · exact normSubgroup_compositum_le_inf A L₁ L₂
  · intro a ha
    have ha₁ : a ∈ finiteNormSubgroup A K.field L₁.field L₁.below := by
      simpa [FiniteAbelianSubextension.normSubgroup] using ha.1
    have ha₂ : a ∈ finiteNormSubgroup A K.field L₂.field L₂.below := by
      simpa [FiniteAbelianSubextension.normSubgroup] using ha.2
    let z : FiniteNormQuotient A K.field P.field P.below :=
      finiteNormClass A K.field P.field P.below a
    obtain ⟨σ, hσ⟩ := hbijP.2 z
    have hz₁ :
        abstractReciprocityNormProjection A K.field L₁.field P.field hP₁ L₁.below z =
          0 := by
      rw [abstractReciprocityNormProjection_finiteNormClass]
      exact (finiteNormClass_eq_zero_iff A K.field L₁.field L₁.below a).2 ha₁
    have hz₂ :
        abstractReciprocityNormProjection A K.field L₂.field P.field hP₂ L₂.below z =
          0 := by
      rw [abstractReciprocityNormProjection_finiteNormClass]
      exact (finiteNormClass_eq_zero_iff A K.field L₂.field L₂.below a).2 ha₂
    have hnat₁ := D.finiteReciprocityNaturality_restriction_norm_commutes
      A v hAxiom EKK L₁.field P.field L₁.below P.below hP₁
    have hnat₂ := D.finiteReciprocityNaturality_restriction_norm_commutes
      A v hAxiom EKK L₂.field P.field L₂.below P.below hP₂
    rw [finiteReciprocityNaturalityNormMap_sameBase_eq_normProjection,
      finiteReciprocityNaturalityRestriction_sameBase_eq_restriction] at hnat₁ hnat₂
    have hres₁ :
        (abstractReciprocityRestriction K.field L₁.field P.field hP₁
          L₁.below).toAdditive
            σ = 0 := by
      apply hbij₁.1
      calc
        D.finiteReciprocityHom A v hAxiom K L₁.field L₁.below
            ((abstractReciprocityRestriction K.field L₁.field P.field hP₁
              L₁.below).toAdditive σ) =
            abstractReciprocityNormProjection A K.field L₁.field P.field hP₁
              L₁.below
                (D.finiteReciprocityHom A v hAxiom K P.field P.below σ) := by
                  exact (DFunLike.congr_fun hnat₁ σ).symm
        _ = abstractReciprocityNormProjection A K.field L₁.field P.field hP₁
              L₁.below z := congrArg _ hσ
        _ = 0 := hz₁
        _ = D.finiteReciprocityHom A v hAxiom K L₁.field L₁.below 0 :=
          (map_zero _).symm
    have hres₂ :
        (abstractReciprocityRestriction K.field L₂.field P.field hP₂
          L₂.below).toAdditive
            σ = 0 := by
      apply hbij₂.1
      calc
        D.finiteReciprocityHom A v hAxiom K L₂.field L₂.below
            ((abstractReciprocityRestriction K.field L₂.field P.field hP₂
              L₂.below).toAdditive σ) =
            abstractReciprocityNormProjection A K.field L₂.field P.field hP₂
              L₂.below
                (D.finiteReciprocityHom A v hAxiom K P.field P.below σ) := by
                  exact (DFunLike.congr_fun hnat₂ σ).symm
        _ = abstractReciprocityNormProjection A K.field L₂.field P.field hP₂
              L₂.below z := congrArg _ hσ
        _ = 0 := hz₂
        _ = D.finiteReciprocityHom A v hAxiom K L₂.field L₂.below 0 :=
          (map_zero _).symm
    have hleft :
        abstractReciprocityRestriction K.field L₁.field P.field hP₁
          L₁.below σ.toMul =
          1 := by
      exact congrArg Additive.toMul hres₁
    have hright :
        abstractReciprocityRestriction K.field L₂.field P.field hP₂
          L₂.below σ.toMul =
          1 := by
      exact congrArg Additive.toMul hres₂
    have hσMul : σ.toMul = 1 := by
      let k : K.field.toSubgroup := Quotient.out σ.toMul
      have hkleft : k ∈ extensionSubgroup K.field L₁.field L₁.below := by
        apply (QuotientGroup.eq_one_iff k).1
        have := hleft
        rw [← Quotient.out_eq' σ.toMul] at this
        exact this
      have hkright : k ∈ extensionSubgroup K.field L₂.field L₂.below := by
        apply (QuotientGroup.eq_one_iff k).1
        have := hright
        rw [← Quotient.out_eq' σ.toMul] at this
        exact this
      have hkP : k ∈ extensionSubgroup K.field P.field P.below := by
        apply (mem_extensionSubgroup_iff K.field P.field P.below k).2
        exact ⟨
          (mem_extensionSubgroup_iff K.field L₁.field L₁.below k).1 hkleft,
          (mem_extensionSubgroup_iff K.field L₂.field L₂.below k).1 hkright⟩
      calc
        σ.toMul = QuotientGroup.mk k := (Quotient.out_eq' σ.toMul).symm
        _ = 1 := (QuotientGroup.eq_one_iff k).2 hkP
    have hσzero : σ = 0 := by
      apply Additive.ext
      exact hσMul
    have hz : z = 0 := by
      calc
        z = D.finiteReciprocityHom A v hAxiom K P.field P.below σ := hσ.symm
        _ = D.finiteReciprocityHom A v hAxiom K P.field P.below 0 :=
          congrArg _ hσzero
        _ = 0 := map_zero _
    change a ∈ finiteNormSubgroup A K.field P.field P.below
    exact (finiteNormClass_eq_zero_iff A K.field P.field P.below a).1 hz

def restriction
    {G : Type*} [Group G] [TopologicalSpace G] {K : ClosedSubgroup G}
    {L₁ L₂ : FiniteAbelianSubextension K} (h₁₂ : L₁ ≤ L₂) :
    L₂.extensionQuotient →* L₁.extensionQuotient := by
  letI : (extensionSubgroup K L₁.field L₁.below).Normal := L₁.normal
  letI : (extensionSubgroup K L₂.field L₂.below).Normal := L₂.normal
  exact L₁.extensionQuotientMulEquiv.symm.toMonoidHom.comp
    ((abstractReciprocityRestriction K L₁.field L₂.field h₁₂ L₁.below).comp
      L₂.extensionQuotientMulEquiv.toMonoidHom)

@[simp]
theorem restriction_mk
    {G : Type*} [Group G] [TopologicalSpace G] {K : ClosedSubgroup G}
    {L₁ L₂ : FiniteAbelianSubextension K} (h₁₂ : L₁ ≤ L₂)
    (k : K.toSubgroup) :
    restriction h₁₂ (L₂.extensionQuotientMk k) =
      L₁.extensionQuotientMk k := by
  apply L₁.extensionQuotientMulEquiv.injective
  simp [restriction]

def compositumRestrictionLeft
    {G : Type*} [Group G] [TopologicalSpace G] {K : ClosedSubgroup G}
    (L₁ L₂ : FiniteAbelianSubextension K) :
    (L₁.compositum L₂).extensionQuotient →* L₁.extensionQuotient :=
  restriction (L₁.le_compositum_left L₂)

def compositumRestrictionRight
    {G : Type*} [Group G] [TopologicalSpace G] {K : ClosedSubgroup G}
    (L₁ L₂ : FiniteAbelianSubextension K) :
    (L₁.compositum L₂).extensionQuotient →* L₂.extensionQuotient :=
  restriction (L₁.le_compositum_right L₂)

@[simp]
theorem compositumRestrictionLeft_mk
    {G : Type*} [Group G] [TopologicalSpace G] {K : ClosedSubgroup G}
    (L₁ L₂ : FiniteAbelianSubextension K) (k : K.toSubgroup) :
    compositumRestrictionLeft L₁ L₂
        ((L₁.compositum L₂).extensionQuotientMk k) =
      L₁.extensionQuotientMk k := by
  exact restriction_mk (L₁.le_compositum_left L₂) k

@[simp]
theorem compositumRestrictionRight_mk
    {G : Type*} [Group G] [TopologicalSpace G] {K : ClosedSubgroup G}
    (L₁ L₂ : FiniteAbelianSubextension K) (k : K.toSubgroup) :
    compositumRestrictionRight L₁ L₂
        ((L₁.compositum L₂).extensionQuotientMk k) =
      L₂.extensionQuotientMk k := by
  exact restriction_mk (L₁.le_compositum_right L₂) k

theorem compositumRestriction_joint_injective
    {G : Type*} [Group G] [TopologicalSpace G] {K : ClosedSubgroup G}
    (L₁ L₂ : FiniteAbelianSubextension K) :
    Function.Injective (fun q : (L₁.compositum L₂).extensionQuotient ↦
      (compositumRestrictionLeft L₁ L₂ q,
        compositumRestrictionRight L₁ L₂ q)) := by
  intro x y
  revert y
  refine (L₁.compositum L₂).extensionQuotient_inductionOn
    (motive := fun x ↦ ∀ y,
      (compositumRestrictionLeft L₁ L₂ x,
        compositumRestrictionRight L₁ L₂ x) =
          (compositumRestrictionLeft L₁ L₂ y,
            compositumRestrictionRight L₁ L₂ y) → x = y) x ?_
  intro a y
  refine (L₁.compositum L₂).extensionQuotient_inductionOn
    (motive := fun y ↦
      (compositumRestrictionLeft L₁ L₂
          ((L₁.compositum L₂).extensionQuotientMk a),
        compositumRestrictionRight L₁ L₂
          ((L₁.compositum L₂).extensionQuotientMk a)) =
        (compositumRestrictionLeft L₁ L₂ y,
          compositumRestrictionRight L₁ L₂ y) →
        (L₁.compositum L₂).extensionQuotientMk a = y) y ?_
  intro b hab
  have hleft :
      L₁.extensionQuotientMk a = L₁.extensionQuotientMk b :=
    congrArg Prod.fst hab
  have hright :
      L₂.extensionQuotientMk a = L₂.extensionQuotientMk b :=
    congrArg Prod.snd hab
  have hleftRaw := congrArg L₁.extensionQuotientMulEquiv hleft
  have hrightRaw := congrArg L₂.extensionQuotientMulEquiv hright
  simp only [L₁.extensionQuotientMk_apply] at hleftRaw
  simp only [L₂.extensionQuotientMk_apply] at hrightRaw
  apply (L₁.compositum L₂).extensionQuotientMulEquiv.injective
  simp only [FiniteAbelianSubextension.extensionQuotientMk_apply]
  apply QuotientGroup.eq.mpr
  apply (mem_extensionSubgroup_iff K (L₁.compositum L₂).field
    (L₁.compositum L₂).below _).2
  exact ⟨
    (mem_extensionSubgroup_iff K L₁.field L₁.below _).1
      (QuotientGroup.eq.mp hleftRaw),
    (mem_extensionSubgroup_iff K L₂.field L₂.below _).1
      (QuotientGroup.eq.mp hrightRaw)⟩

theorem ker_compositumRestrictionLeft_inf_ker_compositumRestrictionRight
    {G : Type*} [Group G] [TopologicalSpace G] {K : ClosedSubgroup G}
    (L₁ L₂ : FiniteAbelianSubextension K) :
    (compositumRestrictionLeft L₁ L₂).ker ⊓
        (compositumRestrictionRight L₁ L₂).ker = ⊥ := by
  ext q
  constructor
  · intro hq
    rw [Subgroup.mem_inf] at hq
    rw [Subgroup.mem_bot]
    apply compositumRestriction_joint_injective L₁ L₂
    apply Prod.ext
    · simpa using hq.1
    · simpa using hq.2
  · intro hq
    rw [Subgroup.mem_bot] at hq
    subst q
    simp

theorem eq_of_le_of_extensionQuotient_card_eq
    {G : Type*} [Group G] [TopologicalSpace G] {K : ClosedSubgroup G}
    {L₁ L₂ : FiniteAbelianSubextension K} (h₁₂ : L₁ ≤ L₂)
    (hcard : Nat.card L₂.extensionQuotient =
      Nat.card L₁.extensionQuotient) :
    L₁ = L₂ := by
  let r := restriction h₁₂
  have hrSurjective : Function.Surjective r := by
    simpa [r, restriction] using
      L₁.extensionQuotientMulEquiv.symm.surjective.comp
        ((abstractReciprocityRestriction_surjective K L₁.field L₂.field
          h₁₂ L₁.below).comp
            L₂.extensionQuotientMulEquiv.surjective)
  have hrBijective : Function.Bijective r :=
    (Nat.bijective_iff_surjective_and_card r).2
      ⟨hrSurjective, hcard⟩
  apply le_antisymm h₁₂
  intro g hg
  let k : K.toSubgroup := ⟨g, L₁.below hg⟩
  have hrOne : r (L₂.extensionQuotientMk k) = 1 := by
    rw [show r (L₂.extensionQuotientMk k) =
      L₁.extensionQuotientMk k by exact restriction_mk h₁₂ k]
    apply L₁.extensionQuotientMulEquiv.injective
    rw [map_one, L₁.extensionQuotientMk_apply]
    apply (QuotientGroup.eq_one_iff k).2
    exact (mem_extensionSubgroup_iff K L₁.field L₁.below k).2 hg
  have hkOne : L₂.extensionQuotientMk k = 1 := by
    apply hrBijective.1
    simpa [r] using hrOne
  have hkOneRaw := congrArg L₂.extensionQuotientMulEquiv hkOne
  simp only [L₂.extensionQuotientMk_apply, map_one] at hkOneRaw
  exact (mem_extensionSubgroup_iff K L₂.field L₂.below k).1
    ((QuotientGroup.eq_one_iff k).1 hkOneRaw)

private theorem le_iff_normSubgroup_le_of_compositum_and_reciprocity
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    (K : FiniteAbstractField G)
    (L₁ L₂ : FiniteAbelianSubextension K.field)
    (hcomp : (L₁.compositum L₂).normSubgroup A =
      L₁.normSubgroup A ⊓ L₂.normSubgroup A)
    (hbijP : Function.Bijective
      (D.finiteReciprocityHom A v hAxiom K (L₁.compositum L₂).field
        (L₁.compositum L₂).below))
    (hbij₂ : Function.Bijective
      (D.finiteReciprocityHom A v hAxiom K L₂.field L₂.below)) :
    L₁ ≤ L₂ ↔ L₂.normSubgroup A ≤ L₁.normSubgroup A := by
  constructor
  · exact normSubgroup_antitone A
  · intro hnorm
    let P := L₁.compositum L₂
    have hNP : P.normSubgroup A = L₂.normSubgroup A := by
      calc
        P.normSubgroup A = L₁.normSubgroup A ⊓ L₂.normSubgroup A := hcomp
        _ = L₂.normSubgroup A := inf_eq_right.mpr hnorm
    let hPfinite : Finite
        (K.field.toSubgroup ⧸ extensionSubgroup K.field P.field P.below) :=
      P.finite
    let hL₂finite : Finite
        (K.field.toSubgroup ⧸ extensionSubgroup K.field L₂.field L₂.below) :=
      L₂.finite
    let hPNormFinite : Finite
        (FiniteNormQuotient A K.field P.field P.below) :=
      Finite.of_surjective
        (D.finiteReciprocityHom A v hAxiom K P.field P.below) hbijP.2
    let hL₂NormFinite : Finite
        (FiniteNormQuotient A K.field L₂.field L₂.below) :=
      Finite.of_surjective
        (D.finiteReciprocityHom A v hAxiom K L₂.field L₂.below) hbij₂.2
    have hnormCard :
        Nat.card (FiniteNormQuotient A K.field P.field P.below) =
          Nat.card (FiniteNormQuotient A K.field L₂.field L₂.below) := by
      apply Nat.card_congr
      exact ((finiteNormQuotientConcreteEquiv A K.field P.field P.below).trans
        ((QuotientAddGroup.quotientAddEquivOfEq (by
          simpa [FiniteAbelianSubextension.normSubgroup] using hNP)).trans
          (finiteNormQuotientConcreteEquiv A K.field L₂.field L₂.below).symm)).toEquiv
    have hPcard :
        Nat.card P.extensionQuotient =
          Nat.card (FiniteNormQuotient A K.field P.field P.below) := by
      change Nat.card (Additive P.extensionQuotient) =
        Nat.card (FiniteNormQuotient A K.field P.field P.below)
      exact Nat.card_congr (Equiv.ofBijective _ hbijP)
    have hL₂card :
        Nat.card L₂.extensionQuotient =
          Nat.card (FiniteNormQuotient A K.field L₂.field L₂.below) := by
      change Nat.card (Additive L₂.extensionQuotient) =
        Nat.card (FiniteNormQuotient A K.field L₂.field L₂.below)
      exact Nat.card_congr (Equiv.ofBijective _ hbij₂)
    have hcard : Nat.card P.extensionQuotient =
        Nat.card L₂.extensionQuotient :=
      hPcard.trans (hnormCard.trans hL₂card.symm)
    have hL₂P : L₂ = P :=
      eq_of_le_of_extensionQuotient_card_eq
        (le_compositum_right L₁ L₂) hcard
    rw [hL₂P]
    exact le_compositum_left L₁ L₂

private theorem normSubgroup_intersection_eq_sup_of_surjective_and_order
    [IsTopologicalGroup G] [CompactSpace G]
    (A : Rep ℤ G) (K : ClosedSubgroup G)
    (L₁ L₂ : FiniteAbelianSubextension K)
    (hsurjective : ∀ H : AddSubgroup (ambientFixedAddSubgroup A K),
      IsNormOpen A K (H : Set (ambientFixedAddSubgroup A K)) →
        ∃ L : FiniteAbelianSubextension K, L.normSubgroup A = H)
    (horder : ∀ X Y : FiniteAbelianSubextension K,
      X ≤ Y ↔ Y.normSubgroup A ≤ X.normSubgroup A) :
    (L₁.intersection L₂).normSubgroup A =
      L₁.normSubgroup A ⊔ L₂.normSubgroup A := by
  apply le_antisymm
  · let H := L₁.normSubgroup A ⊔ L₂.normSubgroup A
    obtain ⟨L, hL⟩ := hsurjective H (sup_normSubgroup_isOpen A L₁ L₂)
    have hLL₁ : L ≤ L₁ := by
      apply (horder L L₁).2
      rw [hL]
      exact le_sup_left
    have hLL₂ : L ≤ L₂ := by
      apply (horder L L₂).2
      rw [hL]
      exact le_sup_right
    have hLintersection : L ≤ L₁.intersection L₂ :=
      le_intersection hLL₁ hLL₂
    have hnorm := normSubgroup_antitone A hLintersection
    rw [hL] at hnorm
    exact hnorm
  · exact sup_normSubgroup_le_intersection A L₁ L₂

end FiniteAbelianSubextension

namespace FiniteGaloisSubextension

variable {K : ClosedSubgroup G} [IsTopologicalGroup G]

local instance classification_extensionQuotient_finite
    (E : FiniteGaloisSubextension K) :
    Finite (K.toSubgroup ⧸ extensionSubgroup K E.field E.below) :=
  E.finite

local instance classification_abelianExtension_normal
    (M : FiniteAbelianSubextension K) :
    (extensionSubgroup K M.field M.below).Normal :=
  M.normal

local instance classification_abelianExtension_finite
    (M : FiniteAbelianSubextension K) :
    Finite (K.toSubgroup ⧸ extensionSubgroup K M.field M.below) :=
  M.finite

theorem classFieldCandidate_field_le
    (E : FiniteGaloisSubextension K) (A : Rep ℤ G)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient)) :
    E.field.toSubgroup ≤
      (ClassFormation.FiniteGaloisSubextension.classFieldCandidate A E H rE).field.toSubgroup := by
  rw [classFieldCandidate_field A E H rE]
  exact E.field_le_intermediateField
    (reciprocityPreimageSubgroup A E H rE)

theorem classFieldCandidate_restriction_eq_one_iff
    (E : FiniteGaloisSubextension K) (A : Rep ℤ G)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient))
    (q : E.extensionQuotient) :
    abstractReciprocityRestriction K
        (ClassFormation.FiniteGaloisSubextension.classFieldCandidate A E H rE).field E.field
        (classFieldCandidate_field_le E A H rE)
        (ClassFormation.FiniteGaloisSubextension.classFieldCandidate A E H rE).below q = 1 ↔
      q ∈ reciprocityPreimageSubgroup A E H rE := by
  let S := reciprocityPreimageSubgroup A E H rE
  let M := ClassFormation.FiniteGaloisSubextension.classFieldCandidate A E H rE
  let hEM := classFieldCandidate_field_le E A H rE
  let k : K.toSubgroup := Quotient.out q
  rw [← Quotient.out_eq' q]
  constructor
  · intro hk
    have hkM : k ∈ extensionSubgroup K M.field M.below :=
      (QuotientGroup.eq_one_iff k).1 hk
    have hkMfield : k.1 ∈ M.field.toSubgroup :=
      (mem_extensionSubgroup_iff K M.field M.below k).1 hkM
    have hkIntermediate : k.1 ∈ (E.intermediateField S).toSubgroup := by
      rw [← classFieldCandidate_field A E H rE]
      exact hkMfield
    have hkIntermediateSubgroup :
        k ∈ extensionSubgroup K (E.intermediateField S)
          (E.intermediateField_le_base S) :=
      (mem_extensionSubgroup_iff K (E.intermediateField S)
        (E.intermediateField_le_base S) k).2 hkIntermediate
    rw [E.extensionSubgroup_intermediateField_eq S] at hkIntermediateSubgroup
    exact hkIntermediateSubgroup
  · intro hkS
    have hkIntermediateSubgroup : k ∈ E.intermediateSubgroup S := hkS
    rw [← E.extensionSubgroup_intermediateField_eq S] at hkIntermediateSubgroup
    have hkIntermediate : k.1 ∈ (E.intermediateField S).toSubgroup :=
      (mem_extensionSubgroup_iff K (E.intermediateField S)
        (E.intermediateField_le_base S) k).1 hkIntermediateSubgroup
    have hkMfield : k.1 ∈ M.field.toSubgroup := by
      rw [classFieldCandidate_field A E H rE]
      exact hkIntermediate
    apply (QuotientGroup.eq_one_iff k).2
    exact (mem_extensionSubgroup_iff K M.field M.below k).2 hkMfield

private theorem classFieldCandidate_normSubgroup_eq_of_reciprocity
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    (K : FiniteAbstractField G)
    (E : FiniteGaloisSubextension K.field)
    (H : AddSubgroup (ambientFixedAddSubgroup A K.field))
    (hEH : ClassFormation.FiniteGaloisSubextension.normSubgroup A E ≤ H)
    (rE : FiniteNormQuotient A K.field E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient))
    (hcompatE : ∀ q : E.extensionQuotient,
      rE.symm (Additive.ofMul (Group.Abelianization.of q)) =
        D.finiteReciprocityHom A v hAxiom K E.field E.below
          (Additive.ofMul q))
    (hbijM : Function.Bijective
      (D.finiteReciprocityHom A v hAxiom K
        (ClassFormation.FiniteGaloisSubextension.classFieldCandidate A E H rE).field
        (ClassFormation.FiniteGaloisSubextension.classFieldCandidate A E H rE).below)) :
    (ClassFormation.FiniteGaloisSubextension.classFieldCandidate A E H rE).normSubgroup A = H := by
  let S := reciprocityPreimageSubgroup A E H rE
  let M := ClassFormation.FiniteGaloisSubextension.classFieldCandidate A E H rE
  let hEM := classFieldCandidate_field_le E A H rE
  let EKK : FiniteAbstractFieldExtension G :=
    { field := K
      base := K
      below := le_rfl
      finiteQuotient := (FiniteGaloisSubextension.refl K.field).finite }
  let : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field K.field le_rfl) :=
    (FiniteGaloisSubextension.refl K.field).finite
  have hnat := D.finiteReciprocityNaturality_restriction_norm_commutes
    A v hAxiom EKK M.field E.field M.below E.below hEM
  rw [finiteReciprocityNaturalityNormMap_sameBase_eq_normProjection,
    finiteReciprocityNaturalityRestriction_sameBase_eq_restriction]
      at hnat
  ext a
  have haClass :=
    reciprocityClass_mem_preimageSubgroup_iff A E H hEH rE a
  let zE : FiniteNormQuotient A K.field E.field E.below :=
    finiteNormClass A K.field E.field E.below a
  let ab : Additive (Group.Abelianization E.extensionQuotient) := rE zE
  let q : E.extensionQuotient := Quotient.out ab.toMul
  let zM : FiniteNormQuotient A K.field M.field M.below :=
    finiteNormClass A K.field M.field M.below a
  have hab : Additive.ofMul (Group.Abelianization.of q) = ab := by
    apply Additive.ext
    exact Quotient.out_eq' ab.toMul
  have hrecE :
      D.finiteReciprocityHom A v hAxiom K E.field E.below
          (Additive.ofMul q) = zE := by
    rw [← hcompatE q, hab, AddEquiv.symm_apply_apply]
  have hcomm :
      D.finiteReciprocityHom A v hAxiom K M.field M.below
          ((abstractReciprocityRestriction K.field M.field E.field hEM M.below).toAdditive
            (Additive.ofMul q)) = zM := by
    calc
      D.finiteReciprocityHom A v hAxiom K M.field M.below
          ((abstractReciprocityRestriction K.field M.field E.field hEM M.below).toAdditive
            (Additive.ofMul q)) =
        abstractReciprocityNormProjection A K.field M.field E.field hEM M.below
          (D.finiteReciprocityHom A v hAxiom K E.field E.below
            (Additive.ofMul q)) := by
              exact (DFunLike.congr_fun hnat (Additive.ofMul q)).symm
      _ = abstractReciprocityNormProjection A K.field M.field E.field hEM M.below zE :=
        congrArg _ hrecE
      _ = zM := by
        rw [abstractReciprocityNormProjection_finiteNormClass]
  change a ∈ finiteNormSubgroup A K.field M.field M.below ↔ a ∈ H
  constructor
  · intro haM
    have hzM : zM = 0 :=
      (finiteNormClass_eq_zero_iff A K.field M.field M.below a).2 haM
    have hresZero :
        (abstractReciprocityRestriction K.field M.field E.field hEM M.below).toAdditive
            (Additive.ofMul q) = 0 := by
      apply hbijM.1
      calc
        D.finiteReciprocityHom A v hAxiom K M.field M.below
            ((abstractReciprocityRestriction K.field M.field E.field hEM M.below).toAdditive
              (Additive.ofMul q)) = zM := hcomm
        _ = 0 := hzM
        _ = D.finiteReciprocityHom A v hAxiom K M.field M.below 0 :=
          (map_zero _).symm
    have hresOne :
        abstractReciprocityRestriction K.field M.field E.field hEM M.below q = 1 := by
      exact congrArg Additive.toMul hresZero
    apply haClass.1
    have hqS :=
      (classFieldCandidate_restriction_eq_one_iff E A H rE q).1
        hresOne
    convert hqS using 1; rfl
  · intro haH
    have hqS : q ∈ S := by
      apply haClass.2 at haH
      convert haH using 1; rfl
    have hresOne :
        abstractReciprocityRestriction K.field M.field E.field hEM M.below q = 1 :=
      (classFieldCandidate_restriction_eq_one_iff E A H rE q).2 hqS
    have hresZero :
        (abstractReciprocityRestriction K.field M.field E.field hEM M.below).toAdditive
            (Additive.ofMul q) = 0 := by
      exact congrArg Additive.ofMul hresOne
    have hzM : zM = 0 := by
      calc
        zM = D.finiteReciprocityHom A v hAxiom K M.field M.below
            ((abstractReciprocityRestriction K.field M.field E.field hEM M.below).toAdditive
              (Additive.ofMul q)) := hcomm.symm
        _ = D.finiteReciprocityHom A v hAxiom K M.field M.below 0 :=
          congrArg _ hresZero
        _ = 0 := map_zero _
    exact (finiteNormClass_eq_zero_iff A K.field M.field M.below a).1 hzM

theorem upperQuotientEquiv_quotientMk_eq_restriction
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : ClosedSubgroup G}
    (E : FiniteGaloisSubextension K) (S : Subgroup E.extensionQuotient)
    [hS : S.Normal] (q : E.extensionQuotient) :
    letI : (extensionSubgroup K E.field E.below).Normal := E.normal
    letI : (extensionSubgroup K (E.intermediateField S)
      (E.intermediateField_le_base S)).Normal :=
      E.intermediateField_normal S hS
    E.upperQuotientEquiv S (QuotientGroup.mk q) =
      abstractReciprocityRestriction K (E.intermediateField S) E.field
        (E.field_le_intermediateField S)
        (E.intermediateField_le_base S) q := by
  let : (extensionSubgroup K E.field E.below).Normal := E.normal
  let : (extensionSubgroup K (E.intermediateField S)
      (E.intermediateField_le_base S)).Normal :=
    E.intermediateField_normal S hS
  refine QuotientGroup.induction_on q ?_
  intro k
  exact E.upperQuotientEquiv_mk_mk S k

end FiniteGaloisSubextension
end ClassFormation

namespace ClassFormation

open CyclicCohomology KummerTheory

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace FiniteAbelianSubextension

variable {D : DegreeData G} {A : Rep ℤ G}

private theorem reciprocityEquiv_bijective
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    (K : FiniteAbstractField G)
    (L : FiniteAbelianSubextension K.field) :
    letI : Finite
        (K.field.toSubgroup ⧸
          extensionSubgroup K.field L.field L.below) := L.finite
    Function.Bijective
      (D.finiteReciprocityHom A v hAxiom K L.field L.below) := by
  let : (extensionSubgroup K.field L.field L.below).Normal := L.normal
  let : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L.field L.below) := L.finite
  let : IsMulCommutative L.toFiniteGaloisExtension.extensionQuotient :=
    L.commutative
  exact ⟨
    v.abstractReciprocity_abelian_finiteReciprocityHom_injective
      hcf hAxiom K L.toFiniteGaloisExtension,
    v.abstractReciprocity_finiteReciprocityHom_surjective
      hcf hAxiom K L.toFiniteGaloisExtension⟩

theorem normSubgroup_compositum
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G)
    (L₁ L₂ : FiniteAbelianSubextension K.field) :
    (L₁.compositum L₂).normSubgroup A =
      L₁.normSubgroup A ⊓ L₂.normSubgroup A := by
  let hAxiom := v.classFieldAxiom_implies_unramifiedUnitCohomology hcf
  exact normSubgroup_compositum_eq_inf_of_reciprocity_bijective
    D A v hAxiom K L₁ L₂
      (reciprocityEquiv_bijective
        v hcf hAxiom K L₁)
      (reciprocityEquiv_bijective
        v hcf hAxiom K L₂)
      (reciprocityEquiv_bijective
        v hcf hAxiom K (L₁.compositum L₂))

theorem le_iff_normSubgroup_le
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G)
    (L₁ L₂ : FiniteAbelianSubextension K.field) :
    L₁ ≤ L₂ ↔ L₂.normSubgroup A ≤ L₁.normSubgroup A := by
  let hAxiom := v.classFieldAxiom_implies_unramifiedUnitCohomology hcf
  exact le_iff_normSubgroup_le_of_compositum_and_reciprocity
    D A v hAxiom K L₁ L₂
      (normSubgroup_compositum v hcf K L₁ L₂)
      (reciprocityEquiv_bijective
        v hcf hAxiom K (L₁.compositum L₂))
      (reciprocityEquiv_bijective
        v hcf hAxiom K L₂)

theorem normSubgroupMap_injective
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) :
    Function.Injective (normSubgroupMap A :
      FiniteAbelianSubextension K.field → NormOpenAddSubgroup A K.field) := by
  intro L₁ L₂ h
  have hnorm : L₁.normSubgroup A = L₂.normSubgroup A := by
    exact congrArg Subtype.val h
  apply le_antisymm
  · apply (le_iff_normSubgroup_le v hcf K L₁ L₂).2
    rw [hnorm]
  · apply (le_iff_normSubgroup_le v hcf K L₂ L₁).2
    rw [hnorm]

theorem classFieldCandidate_normSubgroup_eq
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G)
    (E : FiniteGaloisSubextension K.field)
    (H : AddSubgroup (ambientFixedAddSubgroup A K.field))
    (hEH : ClassFormation.FiniteGaloisSubextension.normSubgroup A E ≤ H) :
    let rE := D.normResidueSymbol A v hcf K E
    (ClassFormation.FiniteGaloisSubextension.classFieldCandidate A E H rE).normSubgroup A = H := by
  dsimp only
  let : (extensionSubgroup K.field E.field E.below).Normal := E.normal
  let : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field E.field E.below) := E.finite
  let hAxiom := v.classFieldAxiom_implies_unramifiedUnitCohomology hcf
  let rE := D.normResidueSymbol A v hcf K E
  let M := ClassFormation.FiniteGaloisSubextension.classFieldCandidate A E H rE
  have hcompatE (q : E.extensionQuotient) :
      rE.symm (Additive.ofMul (Group.Abelianization.of q)) =
        D.finiteReciprocityHom A v hAxiom K E.field E.below
          (Additive.ofMul q) := by
    simpa only [rE, DegreeData.normResidueSymbol, AddEquiv.symm_symm] using
      D.abstractReciprocityEquiv_apply_of A v hcf K E q
  exact
    FiniteGaloisSubextension.classFieldCandidate_normSubgroup_eq_of_reciprocity
      D A v hAxiom K E H hEH rE hcompatE
        (reciprocityEquiv_bijective
          v hcf hAxiom K M)

theorem normSubgroupMap_surjective
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) :
    Function.Surjective (normSubgroupMap A :
      FiniteAbelianSubextension K.field → NormOpenAddSubgroup A K.field) := by
  intro H
  obtain ⟨E, hEH⟩ := normOpenAddSubgroup_contains_finiteNormSubgroup
    A K.field H.1 H.2
  let : (extensionSubgroup K.field E.field E.below).Normal := E.normal
  let : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field E.field E.below) := E.finite
  let rE := D.normResidueSymbol A v hcf K E
  let M := ClassFormation.FiniteGaloisSubextension.classFieldCandidate A E H.1 rE
  have hM : M.normSubgroup A = H.1 := by
    simpa only [rE, M] using
      classFieldCandidate_normSubgroup_eq
        v hcf K E H.1 hEH
  refine ⟨M, ?_⟩
  apply Subtype.ext
  exact hM

theorem normSubgroupMap_bijective
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) :
    Function.Bijective (normSubgroupMap A :
      FiniteAbelianSubextension K.field → NormOpenAddSubgroup A K.field) :=
  ⟨normSubgroupMap_injective v hcf K,
    normSubgroupMap_surjective v hcf K⟩

noncomputable def normSubgroupOrderIso
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) :
    FiniteAbelianSubextension K.field ≃o (NormOpenAddSubgroup A K.field)ᵒᵈ where
  toEquiv := Equiv.ofBijective (normSubgroupMap A)
    (normSubgroupMap_bijective v hcf K)
  map_rel_iff' := by
    intro L₁ L₂
    change L₂.normSubgroup A ≤ L₁.normSubgroup A ↔ L₁ ≤ L₂
    exact (le_iff_normSubgroup_le v hcf K L₁ L₂).symm

@[simp]
theorem normSubgroupOrderIso_apply
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G)
    (L : FiniteAbelianSubextension K.field) :
    (OrderDual.ofDual (normSubgroupOrderIso v hcf K L)).1 =
      L.normSubgroup A :=
  rfl

theorem normSubgroup_intersection
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G)
    (L₁ L₂ : FiniteAbelianSubextension K.field) :
    (L₁.intersection L₂).normSubgroup A =
      L₁.normSubgroup A ⊔ L₂.normSubgroup A := by
  apply normSubgroup_intersection_eq_sup_of_surjective_and_order
    A K.field L₁ L₂
  · intro H hH
    let Hopen : NormOpenAddSubgroup A K.field := ⟨H, hH⟩
    obtain ⟨L, hL⟩ :=
      normSubgroupMap_surjective v hcf K Hopen
    refine ⟨L, ?_⟩
    exact congrArg Subtype.val hL
  · exact le_iff_normSubgroup_le v hcf K

end FiniteAbelianSubextension
end ClassFormation
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.UnramifiedConductor
section
noncomputable section

namespace LocalClassFieldTheory

open scoped ValuativeRel IsMulCommutative
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

theorem normQuotientFiniteOfIsAbelianGalois
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L] :
    Finite (NormQuotient K L) := by
  exact Finite.of_equiv Gal(L / K)
    ((Group.Abelianization.equivOfComm (H := Gal(L / K))).trans
      (abelianizationEquivNormQuotient K L)).toEquiv

noncomputable def
    chosenNormQuotientEquivZModResidueFinrank_of_fieldPrincipalUnits_zero_le
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (hU : LocalFieldTheory.fieldPrincipalUnits K 0 ≤ localNormSubgroup K L) :
    NormQuotient K L ≃*
      Multiplicative
        (ZMod
          (@Module.finrank 𝓀[K] 𝓀[L] _ _
            (IsLocalRing.ResidueField.instModule
              (R := 𝒪[K])
              (S := 𝒪[L])))) := by
  let vK := multiplicativeIntegerValuation K
  let vL := multiplicativeIntegerValuation L
  let ϖK := Classical.choose (multiplicativeIntegerValuation_exists_uniformizer K)
  have hϖK := Classical.choose_spec (multiplicativeIntegerValuation_exists_uniformizer K)
  let ϖL := Classical.choose (multiplicativeIntegerValuation_exists_uniformizer L)
  have hϖL := Classical.choose_spec (multiplicativeIntegerValuation_exists_uniformizer L)
  have hformula :
      ∀ x : Lˣ,
        vK.val (LocalFieldTheory.normUnits K L x) =
          (@Module.finrank 𝓀[K] 𝓀[L] _ _
            (IsLocalRing.ResidueField.instModule
              (R := 𝒪[K])
              (S := 𝒪[L])) : ℤ) * vL.val x := by
    intro x
    simpa [vK, vL, multiplicativeIntegerValuation] using
      (v_normUnits_eq_residue_finrank_mul_of_isGalois K L x)
  have hzero :
      vK.zeroSubgroup ≤ LocalFieldTheory.DiscreteValuationField.fieldNormSubgroup K L := by
    intro x hx
    have hxval : valuationMap K (Additive.ofMul x) = 0 := by
      change vK.val x = 0 at hx
      simpa [vK, multiplicativeIntegerValuation,
        valuationMap_apply] using hx
    obtain ⟨u, hu⟩ :=
      (integerUnitsToFieldUnits_mem_range_iff_valuationMap_eq_zero K x).2 hxval
    have hxU : x ∈ LocalFieldTheory.fieldPrincipalUnits K 0 := by
      rw [← hu]
      exact ⟨u, by simp, rfl⟩
    have hxnorm := hU hxU
    simpa [LocalFieldTheory.DiscreteValuationField.fieldNormSubgroup,
      localNormSubgroup] using hxnorm
  have hsub : localNormSubgroup K L =
      LocalFieldTheory.DiscreteValuationField.fieldNormSubgroup K L := by
    rfl
  exact (normQuotientEquivOfSubgroupEq K L
      (LocalFieldTheory.DiscreteValuationField.fieldNormSubgroup K L) hsub).trans
    (LocalFieldTheory.DiscreteValuationField.fieldNormQuotientEquivZMod
      K L vK vL
        (@Module.finrank 𝓀[K] 𝓀[L] _ _
          (IsLocalRing.ResidueField.instModule
            (R := 𝒪[K])
            (S := 𝒪[L])))
        hformula hϖK hϖL hzero)

theorem card_normQuotient_eq_finrank_of_isAbelianGalois
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L] :
    letI : Finite (NormQuotient K L) :=
      normQuotientFiniteOfIsAbelianGalois K L
    Nat.card (NormQuotient K L) = Module.finrank K L := by
  let : Finite (NormQuotient K L) :=
    normQuotientFiniteOfIsAbelianGalois K L
  let : Finite (Group.Abelianization Gal(L / K)) :=
    Finite.of_equiv Gal(L / K)
      (Group.Abelianization.equivOfComm (H := Gal(L / K))).toEquiv
  calc
    Nat.card (NormQuotient K L) =
        Nat.card (Group.Abelianization Gal(L / K)) :=
      Nat.card_congr (abelianizationEquivNormQuotient K L).toEquiv.symm
    _ = Nat.card Gal(L / K) :=
      Nat.card_congr (Group.Abelianization.equivOfComm
        (H := Gal(L / K))).toEquiv.symm
    _ = Module.finrank K L := galoisGroup_card_eq_finrank K L

theorem fieldPrincipalUnits_zero_le_normSubgroup_of_unramifiedValuation
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    LocalFieldTheory.fieldPrincipalUnits K 0 ≤ localNormSubgroup K L := by
  rw [normSubgroup_eq_unramifiedNormSubgroup_of_isIntegralClosure K L]
  rintro x ⟨u, _hu, rfl⟩
  apply (mem_unramifiedNormSubgroup_iff K (Module.finrank K L) _).2
  rw [valuationMap_apply, v_integerUnitsToFieldUnits]
  exact dvd_zero _

theorem localConductorExponent_eq_zero_of_unramifiedValuation
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    localConductorExponent K L = 0 := by
  exact (localConductorExponent_eq_zero_iff K L).2
    (fieldPrincipalUnits_zero_le_normSubgroup_of_unramifiedValuation K L)

theorem localConductorIdeal_eq_one_of_unramifiedValuation
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    localConductorIdeal K L = 1 := by
  exact (localConductorIdeal_eq_one_iff_exponent_eq_zero K L).2
    (localConductorExponent_eq_zero_of_unramifiedValuation K L)

theorem isFiniteUnramifiedValuationExtension_of_localConductorIdeal_eq_one
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    (hcond : localConductorIdeal K L = 1) :
    LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L := by
  have hU : LocalFieldTheory.fieldPrincipalUnits K 0 ≤ localNormSubgroup K L :=
    (localConductorIdeal_eq_one_iff K L).1 hcond
  let hequiv :=
    chosenNormQuotientEquivZModResidueFinrank_of_fieldPrincipalUnits_zero_le
      K L hU
  let : Finite (NormQuotient K L) :=
    normQuotientFiniteOfIsAbelianGalois K L
  have hcardResidue :
      Nat.card (NormQuotient K L) =
        @Module.finrank 𝓀[K] 𝓀[L] _ _
          (IsLocalRing.ResidueField.instModule
            (R := 𝒪[K])
            (S := 𝒪[L])) := by
    rw [Nat.card_congr hequiv.toEquiv]
    exact Nat.card_zmod
      (@Module.finrank 𝓀[K] 𝓀[L] _ _
        (IsLocalRing.ResidueField.instModule
          (R := 𝒪[K])
          (S := 𝒪[L])))
  have hcardDegree :
      Nat.card (NormQuotient K L) = Module.finrank K L :=
    card_normQuotient_eq_finrank_of_isAbelianGalois K L
  have hDegreeEqResidue :
      Module.finrank K L =
        @Module.finrank 𝓀[K] 𝓀[L] _ _
          (IsLocalRing.ResidueField.instModule
            (R := 𝒪[K])
            (S := 𝒪[L])) :=
    hcardDegree.symm.trans hcardResidue
  have hdegree :=
    maximalIdeal_ramificationIdx_mul_residue_finrank_eq_finrank_of_isIntegralClosure
      K L
  have hp : (𝓂[K] : Ideal 𝒪[K]) ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField
      (IsLocalRing.maximalIdeal.isMaximal 𝒪[K])
      (IsDiscreteValuationRing.not_isField 𝒪[K])
  have hdegreeNew :
      (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[K] *
          @Module.finrank 𝓀[K] 𝓀[L] _ _
            (IsLocalRing.ResidueField.instModule
              (R := 𝒪[K])
              (S := 𝒪[L])) =
        Module.finrank K L := by
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx _ _ hp]
    exact hdegree
  have hfpos :
      0 < @Module.finrank 𝓀[K] 𝓀[L] _ _
        (IsLocalRing.ResidueField.instModule
          (R := 𝒪[K])
          (S := 𝒪[L])) :=
    Module.finrank_pos
  have hcancel :
      (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[K] *
        @Module.finrank 𝓀[K] 𝓀[L] _ _
          (IsLocalRing.ResidueField.instModule
            (R := 𝒪[K])
            (S := 𝒪[L])) =
          1 * @Module.finrank 𝓀[K] 𝓀[L] _ _
            (IsLocalRing.ResidueField.instModule
              (R := 𝒪[K])
              (S := 𝒪[L])) := by
    calc
      _ = Module.finrank K L := hdegreeNew
      _ = @Module.finrank 𝓀[K] 𝓀[L] _ _
          (IsLocalRing.ResidueField.instModule
            (R := 𝒪[K])
            (S := 𝒪[L])) := hDegreeEqResidue
      _ = 1 * @Module.finrank 𝓀[K] 𝓀[L] _ _
          (IsLocalRing.ResidueField.instModule
            (R := 𝒪[K])
            (S := 𝒪[L])) := (one_mul _).symm
  exact ⟨Nat.eq_of_mul_eq_mul_right hfpos hcancel⟩

theorem isFiniteUnramifiedValuationExtension_iff_localConductorIdeal_eq_one
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]] :
    LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L ↔
      localConductorIdeal K L = 1 := by
  constructor
  · intro hunramified
    let : LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L :=
      hunramified
    exact localConductorIdeal_eq_one_of_unramifiedValuation K L
  · exact isFiniteUnramifiedValuationExtension_of_localConductorIdeal_eq_one K L

theorem isUnramifiedValuedExtension_iff_localConductorExponent_eq_zero
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]] :
    IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L ↔
      localConductorExponent K L = 0 :=
  (isFiniteUnramifiedValuationExtension_iff_localConductorIdeal_eq_one
      K L).trans
    (localConductorIdeal_eq_one_iff_exponent_eq_zero K L)

theorem
    not_isUnramifiedValuedExtension_iff_localConductorExponent_ne_zero
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]] :
    ¬ IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L ↔
      localConductorExponent K L ≠ 0 :=
  not_congr
    (isUnramifiedValuedExtension_iff_localConductorExponent_eq_zero
      K L)

end LocalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ConductorInfinitePart
section
open scoped NumberField Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

theorem eraseRealPlace_le
    (m : RayClass.Modulus K) (v : RayClass.RealPlace K) :
    m.eraseRealPlace v ≤ m :=
  ⟨le_rfl, Finset.erase_subset v m.infinitePart⟩

theorem infinitePlaceIdeleClass_range_le_congruenceSubgroup_of_not_mem
    (m : RayClass.Modulus K) (v : RayClass.RealPlace K)
    (hv : v ∉ m.infinitePart) :
    (IdeleGroup.infinitePlaceIdeleClass v.1).range ≤
      m.congruenceSubgroup := by
  rintro _ ⟨x, rfl⟩
  rw [RayClass.Modulus.congruenceSubgroup]
  refine ⟨IdeleGroup.infinitePlaceIdele v.1 x, ?_, rfl⟩
  apply Subgroup.mem_sup_left
  rw [RayClass.Modulus.mem_ideleCongruenceSubgroup_iff]
  refine ⟨?_, ?_⟩
  · rw [RayClass.Modulus.mem_infiniteCongruenceSubgroup_iff]
    intro w hw
    have hwv : w ≠ v := by
      intro hwv
      subst w
      exact hv hw
    have hwv' : w.1 ≠ v.1 := by
      intro h
      exact hwv (Subtype.ext h)
    change
      IdeleGroup.infiniteComponent w.1
          (IdeleGroup.infinitePlaceIdele v.1 x) ∈
        RayClass.infinitePositiveSubgroup w.1
    rw [IdeleGroup.infinitePlaceIdele_infiniteComponent_of_ne
      v.1 w.1 x hwv']
    exact Subgroup.one_mem _
  · rw [RayClass.mem_finiteCongruenceSubgroup_iff]
    intro w
    change
      IdeleGroup.finiteComponent w
          (IdeleGroup.infinitePlaceIdele v.1 x) ∈
        RayClass.localHigherUnitGroup w (m.finitePart w)
    rw [IdeleGroup.infinitePlaceIdele_finiteComponent]
    exact Subgroup.one_mem _

private theorem eraseRealPlace_isDefiningModulus_of_range_le
    (H : Subgroup (IdeleClassGroup K))
    (m : RayClass.Modulus K)
    (hm : IsDefiningModulus H m)
    (v : RayClass.RealPlace K)
    (hvH : (IdeleGroup.infinitePlaceIdeleClass v.1).range ≤ H) :
    IsDefiningModulus H (m.eraseRealPlace v) := by
  let m' : RayClass.Modulus K := m.eraseRealPlace v
  show IsDefiningModulus H m'
  let q : IdeleGroup K →* IdeleClassGroup K :=
    QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
  rw [IsDefiningModulus, RayClass.Modulus.congruenceSubgroup,
    Subgroup.map_le_iff_le_comap]
  apply sup_le
  · intro a ha
    have ha' :=
      (RayClass.Modulus.mem_ideleCongruenceSubgroup_iff m' a).1 ha
    let s : IdeleGroup K :=
      IdeleGroup.infinitePlaceIdele v.1
        (IdeleGroup.infiniteComponent v.1 a)
    let b : IdeleGroup K := a * s⁻¹
    have hsH : q s ∈ H := by
      change
        IdeleGroup.infinitePlaceIdeleClass v.1
            (IdeleGroup.infiniteComponent v.1 a) ∈ H
      apply hvH
      exact ⟨IdeleGroup.infiniteComponent v.1 a, rfl⟩
    have hbCong : b ∈ m.ideleCongruenceSubgroup := by
      rw [RayClass.Modulus.mem_ideleCongruenceSubgroup_iff]
      refine ⟨?_, ?_⟩
      · rw [RayClass.Modulus.mem_infiniteCongruenceSubgroup_iff]
        intro w hw
        by_cases hwv : w = v
        · subst w
          change
            IdeleGroup.infiniteComponent v.1 b ∈
              RayClass.infinitePositiveSubgroup v.1
          dsimp only [b]
          rw [map_mul, map_inv]
          dsimp only [s]
          rw [IdeleGroup.infinitePlaceIdele_infiniteComponent_same,
            mul_inv_cancel]
          exact Subgroup.one_mem _
        · have hw' : w ∈ m'.infinitePart := by
            change w ∈ m.infinitePart.erase v
            exact Finset.mem_erase.mpr ⟨hwv, hw⟩
          have haw :=
            (RayClass.Modulus.mem_infiniteCongruenceSubgroup_iff
              m' a.1).1 ha'.1 w hw'
          have hwv' : w.1 ≠ v.1 := by
            intro h
            exact hwv (Subtype.ext h)
          change
            IdeleGroup.infiniteComponent w.1 b ∈
              RayClass.infinitePositiveSubgroup w.1
          dsimp only [b]
          rw [map_mul, map_inv]
          dsimp only [s]
          rw [IdeleGroup.infinitePlaceIdele_infiniteComponent_of_ne
              v.1 w.1 _ hwv',
            inv_one, mul_one]
          exact haw
      · rw [RayClass.mem_finiteCongruenceSubgroup_iff]
        intro w
        have haw :
            a.2 w ∈ RayClass.localHigherUnitGroup w (m.finitePart w) := by
          simpa [m'] using ha'.2 w
        change
          IdeleGroup.finiteComponent w b ∈
            RayClass.localHigherUnitGroup w (m.finitePart w)
        dsimp only [b]
        rw [map_mul, map_inv]
        dsimp only [s]
        rw [IdeleGroup.infinitePlaceIdele_finiteComponent,
          inv_one, mul_one, IdeleGroup.finiteComponent_apply]
        exact haw
    have hbH : q b ∈ H := by
      apply hm
      rw [RayClass.Modulus.congruenceSubgroup]
      exact ⟨b, Subgroup.mem_sup_left hbCong, rfl⟩
    have hab : a = b * s := by
      dsimp [b]
      group
    change q a ∈ H
    rw [hab, map_mul]
    exact H.mul_mem hbH hsH
  · intro a ha
    change q a ∈ H
    have hqa : q a = 1 :=
      (QuotientGroup.eq_one_iff a).2 ha
    rw [hqa]
    exact H.one_mem

theorem eraseRealPlace_isDefiningModulus_iff
    (H : Subgroup (IdeleClassGroup K))
    (m : RayClass.Modulus K)
    (v : RayClass.RealPlace K) :
    IsDefiningModulus H (m.eraseRealPlace v) ↔
      IsDefiningModulus H m ∧
        (IdeleGroup.infinitePlaceIdeleClass v.1).range ≤ H := by
  constructor
  · intro hm'
    refine ⟨?_, ?_⟩
    · exact
        (RayClass.Modulus.congruenceSubgroup_antitone
          (eraseRealPlace_le m v)).trans hm'
    · exact
        (infinitePlaceIdeleClass_range_le_congruenceSubgroup_of_not_mem
          (m.eraseRealPlace v) v (by simp)).trans hm'
  · rintro ⟨hm, hvH⟩
    exact eraseRealPlace_isDefiningModulus_of_range_le H m hm v hvH

theorem eraseRealPlaces_isDefiningModulus_of_ranges_le
    (H : Subgroup (IdeleClassGroup K))
    (m : RayClass.Modulus K)
    (hm : IsDefiningModulus H m)
    (s : Finset (RayClass.RealPlace K))
    (hs : ∀ v ∈ s,
      (IdeleGroup.infinitePlaceIdeleClass v.1).range ≤ H) :
    IsDefiningModulus H (m.eraseRealPlaces s) := by
  classical
  revert hs
  induction s using Finset.induction_on with
  | empty =>
      intro _hs
      simpa only [RayClass.Modulus.eraseRealPlaces_empty] using hm
  | @insert v s _ ih =>
      intro hs
      rw [RayClass.Modulus.eraseRealPlaces_insert]
      exact
        (eraseRealPlace_isDefiningModulus_iff H
          (m.eraseRealPlaces s) v).2
          ⟨ih (fun w hw => hs w (Finset.mem_insert_of_mem hw)),
            hs v (Finset.mem_insert_self v s)⟩

namespace ConductorialSubgroup

noncomputable def fullConductorInfinitePart
    (H : ConductorialSubgroup K) : Finset (RayClass.RealPlace K) :=
  (Finset.univ : Finset (RayClass.RealPlace K)).filter fun v =>
    ¬ (IdeleGroup.infinitePlaceIdeleClass v.1).range ≤ H.1

@[simp]
theorem mem_fullConductorInfinitePart_iff
    (H : ConductorialSubgroup K) (v : RayClass.RealPlace K) :
    v ∈ H.fullConductorInfinitePart ↔
      ¬ (IdeleGroup.infinitePlaceIdeleClass v.1).range ≤ H.1 := by
  simp only [fullConductorInfinitePart, Finset.mem_filter,
    Finset.mem_univ, true_and]

theorem fullConductorInfinitePart_subset_of_isDefiningModulus
    (H : ConductorialSubgroup K) {m : RayClass.Modulus K}
    (hm : IsDefiningModulus H.1 m) :
    H.fullConductorInfinitePart ⊆ m.infinitePart := by
  intro v hv
  have hvNot := (H.mem_fullConductorInfinitePart_iff v).1 hv
  by_contra hvm
  exact hvNot
    ((infinitePlaceIdeleClass_range_le_congruenceSubgroup_of_not_mem
      m v hvm).trans hm)

noncomputable def fullConductor
    (H : ConductorialSubgroup K) : RayClass.Modulus K where
  finitePart := H.narrowFiniteConductor
  infinitePart := H.fullConductorInfinitePart

theorem fullConductor_isDefiningModulus
    (H : ConductorialSubgroup K) :
    IsDefiningModulus H.1 H.fullConductor := by
  obtain ⟨m, hm, hfinite⟩ :=
    H.exists_definingModulus_finitePart_eq_narrowFiniteConductor
  let s : Finset (RayClass.RealPlace K) :=
    m.infinitePart \ H.fullConductorInfinitePart
  have hs : ∀ v ∈ s,
      (IdeleGroup.infinitePlaceIdeleClass v.1).range ≤ H.1 := by
    intro v hv
    have hvNot : v ∉ H.fullConductorInfinitePart :=
      (Finset.mem_sdiff.mp hv).2
    by_contra hvRange
    exact hvNot (H.mem_fullConductorInfinitePart_iff v |>.2 hvRange)
  have hmErase :
      IsDefiningModulus H.1 (m.eraseRealPlaces s) :=
    eraseRealPlaces_isDefiningModulus_of_ranges_le H.1 m hm s hs
  have hsubset : H.fullConductorInfinitePart ⊆ m.infinitePart :=
    H.fullConductorInfinitePart_subset_of_isDefiningModulus hm
  have hmod : m.eraseRealPlaces s = H.fullConductor := by
    apply RayClass.Modulus.ext
    · simpa only [RayClass.Modulus.finitePart_eraseRealPlaces,
        fullConductor] using hfinite
    · simpa only [RayClass.Modulus.infinitePart_eraseRealPlaces,
        fullConductor, s] using
        Finset.sdiff_sdiff_eq_self hsubset
  rw [← hmod]
  exact hmErase

theorem isDefiningModulus_iff_fullConductor_le
    (H : ConductorialSubgroup K) (m : RayClass.Modulus K) :
    IsDefiningModulus H.1 m ↔ H.fullConductor ≤ m := by
  constructor
  · intro hm
    exact
      ⟨H.narrowFiniteConductor_le hm,
        H.fullConductorInfinitePart_subset_of_isDefiningModulus hm⟩
  · intro hm
    exact
      (RayClass.Modulus.congruenceSubgroup_antitone hm).trans
        H.fullConductor_isDefiningModulus

end ConductorialSubgroup

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- Catalan.Density.AbsoluteT
section
noncomputable section
namespace Catalan.A3

lemma isGalois_T_rat (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    IsGalois ℚ (T p q) := by
  have instGaloisH : IsGalois ℚ (Hsub p q) := isGalois_Hsub_rat p q hp
  have instGaloisM : IsGalois ℚ (Msub p q) := isGalois_Msub_rat p q hp hq
  have instNormalH : Normal ℚ ((Hsub p q).restrictScalars ℚ) := instGaloisH.to_normal
  have instNormalM : Normal ℚ ((Msub p q).restrictScalars ℚ) := instGaloisM.to_normal
  have instNormalT : Normal ℚ (T p q) := by
    change Normal ℚ ((Tsub p q).restrictScalars ℚ)
    rw [Tsub, ← IntermediateField.restrictScalars_sup]
    exact @IntermediateField.normal_sup ℚ Omega _ _ _
      ((Hsub p q).restrictScalars ℚ) ((Msub p q).restrictScalars ℚ) instNormalH instNormalM
  exact {}

end Catalan.A3
end
end


-- Catalan.Density.FixedFieldPlaces
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.A3

lemma fixedField_fullDecomposition_infinite
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (q : ℕ) (hq : q.Prime) (σ : L ≃ₐ[ℚ] L) (hne : σ ≠ 1) (hpow : σ ^ q = 1) :
    let K := IntermediateField.fixedField (Subgroup.zpowers σ)
    letI : IsGalois K L := IsGalois.of_fixed_field L (Subgroup.zpowers σ)
    Set.Infinite {v : HeightOneSpectrum (𝓞 K) |
      finitePlaceDecompositionGroup (K := K) (L := L) v = ⊤} := by
  let K := IntermediateField.fixedField (Subgroup.zpowers σ)
  let instGaloisK : IsGalois K L := IsGalois.of_fixed_field L (Subgroup.zpowers σ)
  let E := IntermediateField.subgroupEquivAlgEquiv (Subgroup.zpowers σ)
  have instCyclic : IsCyclic (L ≃ₐ[K] L) := E.isCyclic.mp inferInstance
  have horder : orderOf σ = q :=
    (hq.eq_one_or_self_of_dvd (orderOf σ) (orderOf_dvd_of_pow_eq_one hpow)).resolve_left
      (fun h => hne (orderOf_eq_one_iff.mp h))
  have hcard : Nat.card (L ≃ₐ[K] L) = q ^ 1 := by
    rw [← Nat.card_congr E.toEquiv, Nat.card_zpowers, horder, pow_one]
  exact GlobalClassFieldTheory.Cohomology.cyclic_prime_power_infinite_fullDecompositionPlaces
    (K := K) (L := L) hq (by decide : 0 < (1 : ℕ)) hcard

end Catalan.A3
end
end


-- Catalan.Density.TConjugate
section
noncomputable section
namespace Catalan.A3
variable (p q : ℕ) [Fact q.Prime]

def restrictAbsoluteTToM (hp : 0 < p) : (T p q ≃ₐ[ℚ] T p q) →* (Msub p q ≃ₐ[ℚ] Msub p q) := by
  have instGaloisM : IsGalois ℚ (Msub p q) := isGalois_Msub_rat p q hp (Fact.out : q.Prime).pos
  exact AlgEquiv.restrictNormalHom (Msub p q)

lemma restrictAbsoluteTToM_commutes (hp : 0 < p)
    (rho : T p q ≃ₐ[ℚ] T p q) (x : Msub p q) :
    algebraMap (Msub p q) (T p q) (restrictAbsoluteTToM p q hp rho x) =
      rho (algebraMap (Msub p q) (T p q) x) := by
  have instGaloisM : IsGalois ℚ (Msub p q) := isGalois_Msub_rat p q hp (Fact.out : q.Prime).pos
  exact rho.restrictNormal_commutes (Msub p q) x

lemma restrictAbsoluteTToM_surjective (hp : 0 < p) :
    Function.Surjective (restrictAbsoluteTToM p q hp) := by
  have instGaloisM : IsGalois ℚ (Msub p q) := isGalois_Msub_rat p q hp (Fact.out : q.Prime).pos
  have instGaloisT : IsGalois ℚ (T p q) := isGalois_T_rat p q hp (Fact.out : q.Prime).pos
  exact AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := Msub p q) (E := T p q)

def conjugateT (hp : 0 < p) (rho : T p q ≃ₐ[ℚ] T p q)
    (sigma : T p q ≃ₐ[Bsub p q] T p q) : T p q ≃ₐ[Bsub p q] T p q := by
  have instGaloisB : IsGalois ℚ (Bsub p q) := isGalois_Bsub_rat p q hp (Fact.out : q.Prime).pos
  exact Kummer.conjugateOver ℚ (Bsub p q) (T p q) rho sigma

lemma conjugateT_apply (hp : 0 < p) (rho : T p q ≃ₐ[ℚ] T p q)
    (sigma : T p q ≃ₐ[Bsub p q] T p q) (x : T p q) :
    conjugateT p q hp rho sigma x = rho (sigma (rho⁻¹ x)) := rfl

lemma conjugateT_restrictScalars (hp : 0 < p) (rho : T p q ≃ₐ[ℚ] T p q)
    (sigma : T p q ≃ₐ[Bsub p q] T p q) :
    (conjugateT p q hp rho sigma).restrictScalars ℚ =
      rho * sigma.restrictScalars ℚ * rho⁻¹ := by
  ext x
  rfl

lemma restrictTToM_conjugate (hp : 0 < p) (rho : T p q ≃ₐ[ℚ] T p q)
    (sigma : T p q ≃ₐ[Bsub p q] T p q) :
    restrictTToM p q (conjugateT p q hp rho sigma) =
      conjugateKummer p q hp (restrictAbsoluteTToM p q hp rho) (restrictTToM p q sigma) := by
  apply AlgEquiv.ext
  intro x
  apply (algebraMap (Msub p q) (T p q)).injective
  have hinv : algebraMap (Msub p q) (T p q) ((restrictAbsoluteTToM p q hp rho)⁻¹ x) =
      rho⁻¹ (algebraMap (Msub p q) (T p q) x) := by
    rw [← map_inv]
    exact restrictAbsoluteTToM_commutes p q hp rho⁻¹ x
  rw [restrictTToM_commutes, conjugateT_apply, conjugateKummer_apply,
    restrictAbsoluteTToM_commutes, restrictTToM_commutes, hinv]

lemma selector_conjugateT (hp : 0 < p) (rho : T p q ≃ₐ[ℚ] T p q)
    (sigma : T p q ≃ₐ[Bsub p q] T p q)
    (hsigma : Selector p q (sigma.restrictScalars ℚ)) :
    Selector p q ((conjugateT p q hp rho sigma).restrictScalars ℚ) := by
  rw [conjugateT_restrictScalars]
  exact selector_conjugate p q hp (Fact.out : q.Prime).pos _ rho hsigma

lemma conjugateT_inv_cancel (hp : 0 < p) (rho : T p q ≃ₐ[ℚ] T p q)
    (sigma : T p q ≃ₐ[Bsub p q] T p q) :
    conjugateT p q hp rho (conjugateT p q hp rho⁻¹ sigma) = sigma := by
  apply AlgEquiv.ext
  intro x
  simp [conjugateT_apply]

lemma conjugateKummer_inv_cancel (hp : 0 < p) (rho : Msub p q ≃ₐ[ℚ] Msub p q)
    (tau : Msub p q ≃ₐ[Bsub p q] Msub p q) :
    conjugateKummer p q hp rho⁻¹ (conjugateKummer p q hp rho tau) = tau := by
  apply AlgEquiv.ext
  intro x
  simp [conjugateKummer_apply]

end Catalan.A3
end
end


-- Catalan.Density.UnramifiedPreservedPrime
section
open NumberField IsDedekindDomain
noncomputable section
namespace Catalan.A3

lemma exists_unramified_preserved_prime
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (q : ℕ) (hq : q.Prime) (σ : L ≃ₐ[ℚ] L) (hne : σ ≠ 1) (hpow : σ ^ q = 1)
    (S : Finset ℕ) :
    ∃ ell : ℕ, ell.Prime ∧ ell ∉ S ∧
      ∃ P : Ideal (𝓞 L), P.IsMaximal ∧ P ≠ ⊥ ∧ (ell : 𝓞 L) ∈ P ∧
        InertiaTrivial ℚ L P ∧ PreservesPrime σ P := by
  classical
  let H := Subgroup.zpowers σ
  let K := IntermediateField.fixedField H
  have instGaloisK : IsGalois K L := IsGalois.of_fixed_field L H
  have hinf : Set.Infinite {v : HeightOneSpectrum (𝓞 K) |
      finitePlaceDecompositionGroup (K := K) (L := L) v = ⊤} :=
    fixedField_fullDecomposition_infinite L q hq σ hne hpow
  have hbadNat := finite_places_above_natSet K S
  have hbadRam : {v : HeightOneSpectrum (𝓞 K) |
      finitePlaceBelow (K := ℚ) v ∈ ramifiedBaseFinitePlaces (K := ℚ) (L := L)}.Finite := by
    simpa only [Finset.mem_coe] using
      Set.Finite.preimage_finitePlaceBelow (K := ℚ) (L := K)
        (ramifiedBaseFinitePlaces (K := ℚ) (L := L)).finite_toSet
  obtain ⟨v, hvfull, hvbad⟩ := hinf.exists_notMem_finite (hbadNat.union hbadRam)
  have hvNat : Rat.HeightOneSpectrum.natGenerator (finitePlaceBelow (K := ℚ) v) ∉ S :=
    fun h => hvbad (Or.inl h)
  have hvRam : finitePlaceBelow (K := ℚ) v ∉ ramifiedBaseFinitePlaces (K := ℚ) (L := L) :=
    fun h => hvbad (Or.inr h)
  let W := finitePlaceExtensionCentre (K := K) (L := L) v
    (chosenFinitePlaceExtension (L := L) v)
  have hWv : finitePlaceBelow (K := K) W = v :=
    finitePlaceBelow_finitePlaceExtensionCentre v (chosenFinitePlaceExtension (L := L) v)
  have hWQ : finitePlaceBelow (K := ℚ) W = finitePlaceBelow (K := ℚ) v := by
    rw [← finitePlaceBelow_finitePlaceBelow (K := ℚ) (M := K) (L := L) W, hWv]
  have hunram : Algebra.IsUnramifiedAt (𝓞 ℚ) W.asIdeal := by
    by_contra hram
    apply hvRam
    apply (mem_ramifiedBaseFinitePlaces_iff (K := ℚ) (L := L) _).mpr
    exact ⟨W, ⟨(congrArg HeightOneSpectrum.asIdeal hWQ).symm⟩, hram⟩
  let τ : L ≃ₐ[K] L := IntermediateField.subgroupEquivAlgEquiv H ⟨σ, Subgroup.mem_zpowers σ⟩
  have hτ : τ.restrictScalars ℚ = σ := by
    ext x
    rfl
  have hτmem : τ ∈ finitePlaceDecompositionGroup (K := K) (L := L) v := by
    rw [hvfull]
    exact Subgroup.mem_top τ
  have hpres : PreservesPrime σ W.asIdeal := by
    have ht := preservesPrime_of_mem_finitePlaceDecompositionGroup K L v τ hτmem
    change PreservesPrime (τ.restrictScalars ℚ) W.asIdeal at ht
    rwa [hτ] at ht
  refine ⟨Rat.HeightOneSpectrum.natGenerator (finitePlaceBelow (K := ℚ) W),
    Rat.HeightOneSpectrum.prime_natGenerator _, ?_, W.asIdeal, inferInstance, W.ne_bot,
    rational_natGenerator_below_mem L W, ?_, hpres⟩
  · rwa [hWQ]
  · exact (inertiaTrivial_iff_isUnramifiedAt ℚ L W.asIdeal W.ne_bot).mpr hunram

end Catalan.A3
end
end


-- Catalan.Thaine.AuxiliaryUniformizer
section
open NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
namespace Catalan.Thaine

def auxiliaryIntegerRoot (p ell : ℕ) [Fact ell.Prime] : 𝓞 (A3.Bsub p ell) :=
  (show IsPrimitiveRoot (auxiliaryRoot p ell) ell from
    IsPrimitiveRoot.coe_submonoidClass_iff.mp
      (A3.primitiveRoot_spec ell (Fact.out : ell.Prime).pos)).toInteger

def auxiliaryUniformizer (p ell : ℕ) [Fact ell.Prime] : 𝓞 (A3.Bsub p ell) :=
  auxiliaryIntegerRoot p ell - 1

def auxiliaryUniformizerRatio (p ell : ℕ) [Fact ell.Prime] (s : (ZMod ell)ˣ) :
    𝓞 (A3.Bsub p ell) :=
  ∑ i ∈ Finset.range (s : ZMod ell).val, auxiliaryIntegerRoot p ell ^ i

private lemma auxiliaryIntegerRoot_primitive (p ell : ℕ) [Fact ell.Prime] :
    IsPrimitiveRoot (auxiliaryIntegerRoot p ell) ell :=
  (IsPrimitiveRoot.coe_submonoidClass_iff.mp
    (A3.primitiveRoot_spec ell (Fact.out : ell.Prime).pos) :
      IsPrimitiveRoot (auxiliaryRoot p ell) ell).toInteger_isPrimitiveRoot

lemma auxiliaryUniformizer_ne_zero (p ell : ℕ) [Fact ell.Prime] :
    auxiliaryUniformizer p ell ≠ 0 :=
  sub_ne_zero.mpr ((auxiliaryIntegerRoot_primitive p ell).ne_one (Fact.out : ell.Prime).one_lt)

lemma auxiliaryUniformizer_action
    (p ell : ℕ) [Fact ell.Prime]
    (tau : A3.Bsub p ell ≃ₐ[A3.F p] A3.Bsub p ell) (s : (ZMod ell)ˣ)
    (htau : tau (auxiliaryRoot p ell) = auxiliaryRoot p ell ^ (s : ZMod ell).val) :
    A3.integralAut tau (auxiliaryUniformizer p ell) =
      auxiliaryUniformizer p ell * auxiliaryUniformizerRatio p ell s := by
  have htauO : A3.integralAut tau (auxiliaryIntegerRoot p ell) =
      auxiliaryIntegerRoot p ell ^ (s : ZMod ell).val := by
    apply RingOfIntegers.ext
    exact htau
  rw [auxiliaryUniformizer, map_sub, map_one, htauO, auxiliaryUniformizerRatio]
  exact (mul_geom_sum (auxiliaryIntegerRoot p ell) (s : ZMod ell).val).symm

lemma auxiliaryUniformizerRatio_residue
    (p ell : ℕ) [Fact ell.Prime] (s : (ZMod ell)ˣ)
    (P : HeightOneSpectrum (𝓞 (A3.Bsub p ell)))
    (hellP : (ell : 𝓞 (A3.Bsub p ell)) ∈ P.asIdeal) :
    auxiliaryUniformizerRatio p ell s ∉ P.asIdeal ∧
      Ideal.Quotient.mk P.asIdeal (auxiliaryUniformizerRatio p ell s) =
        ((s : ZMod ell).val : 𝓞 (A3.Bsub p ell) ⧸ P.asIdeal) := by
  let k := 𝓞 (A3.Bsub p ell) ⧸ P.asIdeal
  let instAuxiliaryRatioField : Field k := Ideal.Quotient.field P.asIdeal
  have instAuxiliaryRatioNeEll : NeZero ell := ⟨(Fact.out : ell.Prime).ne_zero⟩
  have hellzero : (ell : k) = 0 := by
    simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem.mpr hellP)
  have instAuxiliaryRatioChar : CharP k ell :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : ell.Prime)).mpr hellzero
  have hpow : (Ideal.Quotient.mk P.asIdeal (auxiliaryIntegerRoot p ell)) ^ ell = 1 := by
    simpa only [map_pow, map_one] using congrArg (Ideal.Quotient.mk P.asIdeal)
      (auxiliaryIntegerRoot_primitive p ell).pow_eq_one
  have hrootbar : Ideal.Quotient.mk P.asIdeal (auxiliaryIntegerRoot p ell) = 1 := by
    have hzero : (Ideal.Quotient.mk P.asIdeal (auxiliaryIntegerRoot p ell) - 1) ^ ell = 0 := by
      rw [sub_pow_char, hpow]
      simp
    exact sub_eq_zero.mp ((pow_eq_zero_iff (Fact.out : ell.Prime).ne_zero).mp hzero)
  have hratio : Ideal.Quotient.mk P.asIdeal (auxiliaryUniformizerRatio p ell s) =
      ((s : ZMod ell).val : k) := by
    simp only [auxiliaryUniformizerRatio, map_sum, map_pow, hrootbar, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hspos : 0 < (s : ZMod ell).val := ZMod.val_pos.mpr s.ne_zero
  have hslt : (s : ZMod ell).val < ell := ZMod.val_lt _
  have hsne : ((s : ZMod ell).val : k) ≠ 0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt hspos hslt ((CharP.cast_eq_zero_iff k ell _).mp h)
  refine ⟨?_, hratio⟩
  intro hmem
  have hzero := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [hratio] at hzero
  exact hsne hzero

end Catalan.Thaine
end
end


-- Catalan.Density.SelectorSpan
section
noncomputable section
namespace Catalan.A3
variable (p q : ℕ) [Fact q.Prime]
noncomputable local instance instanceSelectorSpan1TGalCommGroup :
    (p q : ℕ) → [Fact (Nat.Prime q)] → CommGroup Gal(Catalan.A3.T p q/↥(Catalan.A3.Bsub p q)) := @TGalCommGroup

noncomputable local instance instanceSelectorSpan2TGalModule :
    (p q : ℕ) → [inst : Fact (Nat.Prime q)] → Module (ZMod q) (Additive Gal(Catalan.A3.T p q/↥(Catalan.A3.Bsub p q))) := @TGalModule

noncomputable local instance instanceSelectorSpan3KummerGalCommGroup :
    (p q : ℕ) → [Fact (Nat.Prime q)] → CommGroup Gal(↥(Catalan.A3.Msub p q)/↥(Catalan.A3.Bsub p q)) := @kummerGalCommGroup

noncomputable local instance instanceSelectorSpan4KummerGalModule :
    (p q : ℕ) → [inst : Fact (Nat.Prime q)] → Module (ZMod q) (Additive Gal(↥(Catalan.A3.Msub p q)/↥(Catalan.A3.Bsub p q))) := @kummerGalModule


def selectorVectors : Set (Additive (T p q ≃ₐ[Bsub p q] T p q)) :=
  {s | Selector p q ((Additive.toMul s).restrictScalars ℚ)}

lemma selectors_span [Fact p.Prime]
    (hp7 : 7 ≤ p) (hq2 : q ≠ 2) (hdegree : ¬ q ∣ (p - 1) / 2) :
    Submodule.span (ZMod q) (selectorVectors p q) = ⊤ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨gamma, tau, _, htau, _, hcyc, hcentral⟩ :=
    exists_cyclic_kummer_centralizer_element p q hp7 hq2 hdegree
  let S : Set (Additive (Msub p q ≃ₐ[Bsub p q] Msub p q)) :=
    Set.range (fun rho : Msub p q ≃ₐ[ℚ] Msub p q =>
      Additive.ofMul (conjugateKummer p q hp rho tau))
  have hS : Submodule.span (ZMod q) S = ⊤ :=
    kummer_conjugates_span p q hp gamma tau hcyc
  have hnonempty : S.Nonempty := Set.range_nonempty _
  have hrange : S ⊆ LinearMap.range (TToMLinear p q) := by
    rw [LinearMap.range_eq_top.mpr (TToMLinear_surjective p q)]
    exact Set.subset_univ S
  have hpre : Submodule.span (ZMod q) ((TToMLinear p q) ⁻¹' S) = ⊤ := by
    rw [Submodule.span_preimage_eq hnonempty hrange, hS, Submodule.comap_top]
  apply top_unique
  rw [← hpre]
  apply Submodule.span_mono
  intro s hs
  obtain ⟨rhoM, hrhoM⟩ := hs
  let sigma : T p q ≃ₐ[Bsub p q] T p q := Additive.toMul s
  have hrM : restrictTToM p q sigma = conjugateKummer p q hp rhoM tau := by
    exact (congrArg Additive.toMul hrhoM).symm
  obtain ⟨rho, hrho⟩ := restrictAbsoluteTToM_surjective p q hp rhoM
  let sigma0 := conjugateT p q hp rho⁻¹ sigma
  have hzero : restrictTToM p q sigma0 = tau := by
    dsimp only [sigma0]
    rw [restrictTToM_conjugate, map_inv, hrho, hrM, conjugateKummer_inv_cancel]
  have hsigma0 : Selector p q (sigma0.restrictScalars ℚ) := by
    apply selector_of_T_lift p q hp tau htau (fun r hr => (hcentral r hr).1) sigma0
    intro x
    rw [← restrictTToM_commutes, hzero]
  have hconj := selector_conjugateT p q hp rho sigma0 hsigma0
  have hback : conjugateT p q hp rho sigma0 = sigma :=
    conjugateT_inv_cancel p q hp rho sigma
  rw [hback] at hconj
  exact hconj

end Catalan.A3
end
end


-- Catalan.Density.CyclicSelectorFamily
section
open NumberField
noncomputable section
namespace Catalan.A3
variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
noncomputable local instance instanceCyclicSelectorFamily1TGalCommGroup :
    (p q : ℕ) → [Fact (Nat.Prime q)] → CommGroup Gal(Catalan.A3.T p q/↥(Catalan.A3.Bsub p q)) := @TGalCommGroup

noncomputable local instance instanceCyclicSelectorFamily2TGalModule :
    (p q : ℕ) → [inst : Fact (Nat.Prime q)] → Module (ZMod q) (Additive Gal(Catalan.A3.T p q/↥(Catalan.A3.Bsub p q))) := @TGalModule

noncomputable local instance instanceCyclicSelectorFamily3KummerGalCommGroup :
    (p q : ℕ) → [Fact (Nat.Prime q)] → CommGroup Gal(↥(Catalan.A3.Msub p q)/↥(Catalan.A3.Bsub p q)) := @kummerGalCommGroup

noncomputable local instance instanceCyclicSelectorFamily4KummerGalModule :
    (p q : ℕ) → [inst : Fact (Nat.Prime q)] → Module (ZMod q) (Additive Gal(↥(Catalan.A3.Msub p q)/↥(Catalan.A3.Bsub p q))) := @kummerGalModule


lemma exists_cyclic_selector_family
    (hp7 : 7 ≤ p) (hq2 : q ≠ 2) (hdegree : ¬ q ∣ (p - 1) / 2) :
    ∃ (gamma : G p (F p)) (tau : Msub p q ≃ₐ[Bsub p q] Msub p q),
      (∀ g : G p (F p), g ∈ Subgroup.zpowers gamma) ∧ tau ≠ 1 ∧
      Function.Surjective
        (LinearMap.toSpanSingleton (Polynomial (ZMod q))
          (Module.AEval' ((UnitModule.unitRepresentation p (F p) q).dual gamma))
          (Module.AEval'.of ((UnitModule.unitRepresentation p (F p) q).dual gamma)
            (kummerFunctional p q tau))) ∧
      Submodule.span (ZMod q)
        {s : Additive (T p q ≃ₐ[Bsub p q] T p q) |
          Selector p q ((Additive.toMul s).restrictScalars ℚ) ∧
          ∃ rho : Msub p q ≃ₐ[ℚ] Msub p q,
            restrictTToM p q (Additive.toMul s) =
              conjugateKummer p q (Fact.out : p.Prime).pos rho tau} = ⊤ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨gamma, tau, hgamma, htau, _, hcyc, hcentral⟩ :=
    exists_cyclic_kummer_centralizer_element p q hp7 hq2 hdegree
  refine ⟨gamma, tau, hgamma, htau, hcyc, ?_⟩
  let S : Set (Additive (Msub p q ≃ₐ[Bsub p q] Msub p q)) :=
    Set.range (fun rho : Msub p q ≃ₐ[ℚ] Msub p q =>
      Additive.ofMul (conjugateKummer p q hp rho tau))
  have hS : Submodule.span (ZMod q) S = ⊤ :=
    kummer_conjugates_span p q hp gamma tau hcyc
  have hnonempty : S.Nonempty := Set.range_nonempty _
  have hrange : S ⊆ LinearMap.range (TToMLinear p q) := by
    rw [LinearMap.range_eq_top.mpr (TToMLinear_surjective p q)]
    exact Set.subset_univ S
  have hpre : Submodule.span (ZMod q) ((TToMLinear p q) ⁻¹' S) = ⊤ := by
    rw [Submodule.span_preimage_eq hnonempty hrange, hS, Submodule.comap_top]
  apply top_unique
  rw [← hpre]
  apply Submodule.span_mono
  intro s hs
  obtain ⟨rhoM, hrhoM⟩ := hs
  let sigma : T p q ≃ₐ[Bsub p q] T p q := Additive.toMul s
  have hrM : restrictTToM p q sigma = conjugateKummer p q hp rhoM tau := by
    exact (congrArg Additive.toMul hrhoM).symm
  obtain ⟨rho, hrho⟩ := restrictAbsoluteTToM_surjective p q hp rhoM
  let sigma0 := conjugateT p q hp rho⁻¹ sigma
  have hzero : restrictTToM p q sigma0 = tau := by
    dsimp only [sigma0]
    rw [restrictTToM_conjugate, map_inv, hrho, hrM, conjugateKummer_inv_cancel]
  have hsigma0 : Selector p q (sigma0.restrictScalars ℚ) := by
    apply selector_of_T_lift p q hp tau htau (fun r hr => (hcentral r hr).1) sigma0
    intro x
    rw [← restrictTToM_commutes, hzero]
  have hconj := selector_conjugateT p q hp rho sigma0 hsigma0
  have hback : conjugateT p q hp rho sigma0 = sigma :=
    conjugateT_inv_cancel p q hp rho sigma
  rw [hback] at hconj
  exact ⟨hconj, rhoM, hrM⟩

end Catalan.A3
end
end


-- Catalan.Thaine.LocalMultiplicity
section
open IsDedekindDomain
noncomputable section
namespace Catalan.Thaine

noncomputable instance heightOneLocalizationDvr
    (R : Type*) [CommRing R] [IsDomain R] [IsDedekindDomain R]
    (P : HeightOneSpectrum R) : IsDiscreteValuationRing (Localization.AtPrime P.asIdeal) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R P.ne_bot
    (Localization.AtPrime P.asIdeal)

lemma local_addVal_eq_emultiplicity
    (R : Type*) [CommRing R] [IsDomain R] [IsDedekindDomain R]
    (P : HeightOneSpectrum R) (a : R) :
    IsDiscreteValuationRing.addVal (Localization.AtPrime P.asIdeal)
        (algebraMap R (Localization.AtPrime P.asIdeal) a) =
      emultiplicity P.asIdeal (Ideal.span {a}) := by
  let S := Localization.AtPrime P.asIdeal
  obtain ⟨pi, hpi⟩ := IsDiscreteValuationRing.exists_irreducible S
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  calc
    (n : ℕ∞) ≤ IsDiscreteValuationRing.addVal S (algebraMap R S a) ↔
        pi ^ n ∣ algebraMap R S a := by
      rw [← hpi.addVal_pow n, IsDiscreteValuationRing.addVal_le_iff_dvd]
    _ ↔ algebraMap R S a ∈ IsLocalRing.maximalIdeal S ^ n := by
      rw [hpi.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    _ ↔ a ∈ P.asIdeal ^ n := by
      change a ∈ (IsLocalRing.maximalIdeal S ^ n).under R ↔ a ∈ P.asIdeal ^ n
      rw [IsLocalization.AtPrime.under_maximalIdeal_pow P.asIdeal S n]
    _ ↔ P.asIdeal ^ n ∣ Ideal.span {a} := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    _ ↔ (n : ℕ∞) ≤ emultiplicity P.asIdeal (Ideal.span {a}) :=
      pow_dvd_iff_le_emultiplicity

end Catalan.Thaine
end
end


-- Catalan.Density.ResidueKernel
section
noncomputable section
namespace Catalan.Kummer

lemma residue_power_iff_of_surjective
    (R S : Type*) [CommRing R] [CommRing S]
    (rho : R →+* S) (hsurj : Function.Surjective rho)
    (I : Ideal R) (hker : RingHom.ker rho = I) (q : ℕ) (u : Rˣ) :
    (∃ v : (R ⧸ I)ˣ, v ^ q = Units.map (Ideal.Quotient.mk I).toMonoidHom u) ↔
      ∃ v : Sˣ, v ^ q = Units.map rho.toMonoidHom u := by
  subst I
  let e : R ⧸ RingHom.ker rho ≃+* S :=
    RingHom.quotientKerEquivOfSurjective hsurj
  have hmk : e.toRingHom.comp (Ideal.Quotient.mk (RingHom.ker rho)) = rho := by
    ext r
    exact RingHom.quotientKerEquivOfSurjective_apply_mk hsurj r
  have hmk' : e.toMonoidHom.comp (Ideal.Quotient.mk (RingHom.ker rho)).toMonoidHom =
      rho.toMonoidHom := congrArg RingHom.toMonoidHom hmk
  have hsymm : e.symm.toRingHom.comp rho = Ideal.Quotient.mk (RingHom.ker rho) :=
    RingHom.quotientKerEquivOfSurjective_symm_comp hsurj
  have hsymm' : e.symm.toMonoidHom.comp rho.toMonoidHom =
      (Ideal.Quotient.mk (RingHom.ker rho)).toMonoidHom :=
    congrArg RingHom.toMonoidHom hsymm
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨Units.map e.toMonoidHom v, ?_⟩
    rw [← map_pow, hv]
    calc
      Units.map e.toMonoidHom
          (Units.map (Ideal.Quotient.mk (RingHom.ker rho)).toMonoidHom u) =
          Units.map (e.toMonoidHom.comp
            (Ideal.Quotient.mk (RingHom.ker rho)).toMonoidHom) u := by
              simp only [Units.map_comp, MonoidHom.comp_apply]
      _ = Units.map rho.toMonoidHom u := by rw [hmk']
  · rintro ⟨v, hv⟩
    refine ⟨Units.map e.symm.toMonoidHom v, ?_⟩
    rw [← map_pow, hv]
    calc
      Units.map e.symm.toMonoidHom (Units.map rho.toMonoidHom u) =
          Units.map (e.symm.toMonoidHom.comp rho.toMonoidHom) u := by
            simp only [Units.map_comp, MonoidHom.comp_apply]
      _ = Units.map (Ideal.Quotient.mk (RingHom.ker rho)).toMonoidHom u := by
        rw [hsymm']

end Catalan.Kummer
end
end


-- Catalan.Density.OrbitAction
section
open scoped BigOperators
noncomputable section
namespace Catalan.Residue
variable {k G V : Type*} [Field k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V]

lemma inverseOrbitMap_algebra_action (pi : Representation k G V) (f : V →ₗ[k] k)
    (Theta : MonoidAlgebra k G) (z : V) (g : G) :
    inverseOrbitMap pi f (pi.asAlgebraHom Theta z) g =
      ∑ h : G, Theta.coeff h * inverseOrbitMap pi f z (h⁻¹ * g) := by
  classical
  refine MonoidAlgebra.induction_linear Theta ?_ ?_ ?_
  · simp [inverseOrbitMap_apply]
  · intro Theta Psi hTheta hPsi
    calc
      inverseOrbitMap pi f (pi.asAlgebraHom (Theta + Psi) z) g =
          inverseOrbitMap pi f ((pi.asAlgebraHom Theta) z +
            (pi.asAlgebraHom Psi) z) g := by
          rw [map_add]
          rfl
      _ = inverseOrbitMap pi f ((pi.asAlgebraHom Theta) z) g +
          inverseOrbitMap pi f ((pi.asAlgebraHom Psi) z) g := by
        rw [LinearMap.map_add]
        rfl
      _ = (∑ h : G, Theta.coeff h * inverseOrbitMap pi f z (h⁻¹ * g)) +
          ∑ h : G, Psi.coeff h * inverseOrbitMap pi f z (h⁻¹ * g) := by
        rw [hTheta, hPsi]
      _ = ∑ h : G, (Theta + Psi).coeff h *
          inverseOrbitMap pi f z (h⁻¹ * g) := by
        rw [MonoidAlgebra.coeff_add]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro h hh
        simp only [Finsupp.add_apply]
        ring
  · intro h m
    rw [Representation.asAlgebraHom_single]
    simp [inverseOrbitMap_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma inverseOrbitMap_canonical_action (pi : Representation k G V) (f : V →ₗ[k] k)
    (z : V) (b : k)
    (hz : ∀ g : G, inverseOrbitMap pi f z g = (1 : MonoidAlgebra k G).coeff g - b)
    (Theta : MonoidAlgebra k G) (g : G) :
    inverseOrbitMap pi f (pi.asAlgebraHom Theta z) g =
      Theta.coeff g - (∑ h : G, Theta.coeff h) * b := by
  classical
  rw [inverseOrbitMap_algebra_action pi f Theta z g]
  simp_rw [hz]
  have hdelta (x : G) :
      (1 : MonoidAlgebra k G).coeff (x⁻¹ * g) = if x = g then 1 else 0 := by
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
    by_cases hx : x = g
    · subst x
      simp
    · have hneq : ¬ (1 : G) = x⁻¹ * g := by
        intro h
        apply hx
        have h' := congrArg (fun y : G => x * y) h
        simpa [mul_assoc] using h'
      rw [Finsupp.single_apply, if_neg hneq, if_neg hx]
  simp_rw [mul_sub, Finset.sum_sub_distrib, hdelta]
  simp_rw [mul_ite]
  simp [Finset.sum_mul]

end Catalan.Residue
end
end


-- Catalan.Thaine.PrimeOrbit
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace Catalan.Thaine

private lemma nat_mem_of_card
    (F : Type*) [Field F] [NumberField F] (ell : ℕ) (v : HeightOneSpectrum (𝓞 F))
    (hcard : Nat.card (𝓞 F ⧸ v.asIdeal) = ell) : (ell : 𝓞 F) ∈ v.asIdeal := by
  have h := v.asIdeal.absNorm_mem
  rwa [Ideal.absNorm_of_ne_bot v.ne_bot, Submodule.cardQuot_apply, hcard] at h

private lemma liesOver_int_of_nat_mem
    (F : Type*) [Field F] [NumberField F] (ell : ℕ) [Fact ell.Prime]
    (v : HeightOneSpectrum (𝓞 F)) (hmem : (ell : 𝓞 F) ∈ v.asIdeal) :
    v.asIdeal.LiesOver (Ideal.span {(ell : ℤ)}) := by
  apply (Ideal.liesOver_span_iff v.isPrime.ne_top
    (Nat.prime_iff_prime_int.mp (Fact.out : ell.Prime))).mpr
  simpa only [map_natCast] using hmem

private lemma prime_equiv_asIdeal
    (F : Type*) [Field F] [NumberField F] (g : F ≃ₐ[ℚ] F) (v : HeightOneSpectrum (𝓞 F)) :
    (HeightOneSpectrum.equivOfRingEquiv (A3.integralAut g) v).asIdeal = g • v.asIdeal := by
  change v.asIdeal.comap (A3.integralAut g).symm.toRingHom = g • v.asIdeal
  calc
    v.asIdeal.comap (A3.integralAut g).symm.toRingHom =
        Ideal.map (A3.integralAut g).toRingHom v.asIdeal :=
      (Ideal.map_comap_of_equiv (I := v.asIdeal) (A3.integralAut g)).symm
    _ = g • v.asIdeal := by
      rw [Ideal.pointwise_smul_def]
      rfl

lemma inertiaDeg_int_eq_one_of_card
    (F : Type*) [Field F] [NumberField F]
    (ell : ℕ) [Fact ell.Prime]
    (v : HeightOneSpectrum (𝓞 F))
    (hcard : Nat.card (𝓞 F ⧸ v.asIdeal) = ell) :
    v.asIdeal.inertiaDeg ℤ = 1 := by
  have instPrimeOrbitInertiaOver : v.asIdeal.LiesOver (Ideal.span {(ell : ℤ)}) :=
    liesOver_int_of_nat_mem F ell v (nat_mem_of_card F ell v hcard)
  have h := Ideal.cardQuot_pow_inertiaDeg (Ideal.span {(ell : ℤ)}) v.asIdeal
  change Nat.card (ℤ ⧸ Ideal.span {(ell : ℤ)}) ^ v.asIdeal.inertiaDeg ℤ =
    Nat.card (𝓞 F ⧸ v.asIdeal) at h
  rw [Int.card_ideal_quot, hcard] at h
  apply Nat.pow_right_injective (Fact.out : ell.Prime).two_le
  simpa only [pow_one] using h

lemma real_prime_stabilizer_eq_bot
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hpe : p ≠ ell)
    (v0 : HeightOneSpectrum (𝓞 (A3.F p)))
    (hcard : Nat.card (𝓞 (A3.F p) ⧸ v0.asIdeal) = ell) :
    MulAction.stabilizer (A3.F p ≃ₐ[ℚ] A3.F p) v0.asIdeal = ⊥ := by
  have instPrimeOrbitStabAbelian : IsAbelianGalois ℚ (A3.F p) :=
    A3.isAbelianGalois_F p (Fact.out : p.Prime).pos
  have hellv : (ell : 𝓞 (A3.F p)) ∈ v0.asIdeal := nat_mem_of_card (A3.F p) ell v0 hcard
  have instPrimeOrbitStabOver : v0.asIdeal.LiesOver (Ideal.span {(ell : ℤ)}) :=
    liesOver_int_of_nat_mem (A3.F p) ell v0 hellv
  apply Subgroup.eq_bot_of_card_eq
  rw [Ideal.card_stabilizer_eq (G := A3.F p ≃ₐ[ℚ] A3.F p)
      (Ideal.span {(ell : ℤ)}) v0.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(ell : ℤ)}) v0.asIdeal
      (A3.F p ≃ₐ[ℚ] A3.F p),
    Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(ell : ℤ)}) v0.asIdeal
      (A3.F p ≃ₐ[ℚ] A3.F p),
    real_prime_ramification_one p ell hpe v0 hellv,
    inertiaDeg_int_eq_one_of_card (A3.F p) ell v0 hcard, one_mul]

lemma exists_real_prime_orbit_equiv
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime] (hpe : p ≠ ell)
    (v0 : HeightOneSpectrum (𝓞 (A3.F p)))
    (hcard : Nat.card (𝓞 (A3.F p) ⧸ v0.asIdeal) = ell) :
    ∃ e : (A3.F p ≃ₐ[ℚ] A3.F p) ≃
        {v : HeightOneSpectrum (𝓞 (A3.F p)) // (ell : 𝓞 (A3.F p)) ∈ v.asIdeal},
      ∀ g, (e g).val = HeightOneSpectrum.equivOfRingEquiv (A3.integralAut g) v0 := by
  have instPrimeOrbitEquivAbelian : IsAbelianGalois ℚ (A3.F p) :=
    A3.isAbelianGalois_F p (Fact.out : p.Prime).pos
  have hellv0 : (ell : 𝓞 (A3.F p)) ∈ v0.asIdeal := nat_mem_of_card (A3.F p) ell v0 hcard
  have instPrimeOrbitEquivOver0 : v0.asIdeal.LiesOver (Ideal.span {(ell : ℤ)}) :=
    liesOver_int_of_nat_mem (A3.F p) ell v0 hellv0
  let f : (A3.F p ≃ₐ[ℚ] A3.F p) →
      {v : HeightOneSpectrum (𝓞 (A3.F p)) // (ell : 𝓞 (A3.F p)) ∈ v.asIdeal} :=
    fun g => ⟨HeightOneSpectrum.equivOfRingEquiv (A3.integralAut g) v0, by
      change (A3.integralAut g).symm (ell : 𝓞 (A3.F p)) ∈ v0.asIdeal
      simpa only [map_natCast] using hellv0⟩
  have hinj : Function.Injective f := by
    intro g h hfg
    have hI : g • v0.asIdeal = h • v0.asIdeal := by
      have heq := congrArg (fun v => v.val.asIdeal) hfg
      simpa only [f, prime_equiv_asIdeal] using heq
    have hmem : g⁻¹ * h ∈ MulAction.stabilizer (A3.F p ≃ₐ[ℚ] A3.F p) v0.asIdeal := by
      apply MulAction.mem_stabilizer_iff.mpr
      rw [mul_smul, ← hI, inv_smul_smul]
    have hidentity : g⁻¹ * h = 1 := by
      simpa only [real_prime_stabilizer_eq_bot p ell hpe v0 hcard, Subgroup.mem_bot] using hmem
    exact inv_mul_eq_one.mp hidentity
  have hsurj : Function.Surjective f := by
    intro v
    have instPrimeOrbitTargetOver : v.val.asIdeal.LiesOver (Ideal.span {(ell : ℤ)}) :=
      liesOver_int_of_nat_mem (A3.F p) ell v.val v.property
    obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
      (Ideal.span {(ell : ℤ)}) v0.asIdeal v.val.asIdeal (A3.F p ≃ₐ[ℚ] A3.F p)
    refine ⟨g, Subtype.ext ?_⟩
    apply HeightOneSpectrum.ext
    exact (prime_equiv_asIdeal (A3.F p) g v0).trans hg
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, ?_⟩
  intro g
  rfl

end Catalan.Thaine
end
end


-- Catalan.Thaine.PrimaryNilpotence
section
noncomputable section
namespace Catalan.Thaine

lemma exists_uniform_primary_exponent
    (A : Type*) [AddCommGroup A] [Finite A] (q : ℕ) :
    ∃ E : ℕ, ∀ a : A, (∃ k : ℕ, (q ^ k) • a = 0) → (q ^ E) • a = 0 := by
  classical
  let e : A → ℕ := fun a => if h : ∃ k : ℕ, (q ^ k) • a = 0 then h.choose else 0
  obtain ⟨a0, hmax⟩ := Finite.exists_max e
  refine ⟨e a0, ?_⟩
  intro a ha
  have hea : (q ^ e a) • a = 0 := by
    dsimp only [e]
    rw [dif_pos ha]
    exact ha.choose_spec
  rw [← Nat.sub_add_cancel (hmax a), pow_add, mul_smul, hea, smul_zero]

lemma exists_primary_action_nilpotence
    (A : Type*) [AddCommGroup A] [Finite A] (q : ℕ)
    (f : A →ₗ[ℤ] A) (hf : ∀ a : A, ∃ b : A, f a = q • b) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ a : A, (∃ k : ℕ, (q ^ k) • a = 0) → (f ^ n) a = 0 := by
  have hiter : ∀ n : ℕ, ∀ a : A, ∃ b : A, (f ^ n) a = (q ^ n) • b := by
    intro n
    induction n with
    | zero =>
      intro a
      exact ⟨a, by simp⟩
    | succ n ih =>
      intro a
      obtain ⟨b, hb⟩ := ih a
      obtain ⟨c, hc⟩ := hf b
      refine ⟨c, ?_⟩
      rw [Module.End.iterate_succ', LinearMap.comp_apply, hb, map_nsmul, hc,
        ← mul_smul, ← pow_succ]
  obtain ⟨E, hE⟩ := exists_uniform_primary_exponent A q
  refine ⟨E, ?_⟩
  intro n hn a ha
  obtain ⟨b, hb⟩ := hiter n a
  have hprimary : ∃ k : ℕ, (q ^ k) • b = 0 := by
    obtain ⟨k, hk⟩ := ha
    refine ⟨k + n, ?_⟩
    rw [pow_add, mul_smul, ← hb, ← map_nsmul, hk, map_zero]
  have hEb := hE b hprimary
  rw [hb, ← Nat.sub_add_cancel hn, pow_add, mul_smul, hEb, smul_zero]

end Catalan.Thaine
end
end


-- Catalan.Thaine.LiteralIntegerClassAction
section
open NumberField
noncomputable section
namespace Catalan.Thaine

def literalIntegerClassAction (p : ℕ) [Fact p.Prime] :
    R p (A3.Bsub p p) →+* Module.End ℤ (Additive (ClassGroup (𝓞 (A3.F p)))) :=
  (integralClassRepresentation (A3.F p)).asAlgebraHom.toRingHom.comp (literalRestrictionRing p)

lemma literalIntegerClassAction_single
    (p : ℕ) [Fact p.Prime] (g : G p (A3.Bsub p p)) (m : ℤ)
    (a : Additive (ClassGroup (𝓞 (A3.F p)))) :
    literalIntegerClassAction p (MonoidAlgebra.single g m) a =
      m • Additive.ofMul (ordinaryClassAction (A3.F p) (literalRestriction p g) (Additive.toMul a)) := by
  change (integralClassRepresentation (A3.F p)).asAlgebraHom
    (literalRestrictionRing p (MonoidAlgebra.single g m)) a = _
  simp only [literalRestrictionRing, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single, Representation.asAlgebraHom_single, LinearMap.smul_apply]
  rfl

lemma literalIntegerClassAction_powerClass
    (p q : ℕ) [Fact p.Prime] (Theta : R p (A3.Bsub p p))
    (a : Additive (ClassGroup (𝓞 (A3.F p)))) :
    UnitQuotient.powerClass q (Additive.toMul (literalIntegerClassAction p Theta a)) =
      (literalClassRepresentation p q).asAlgebraHom (Runge.reduceFull p (A3.Bsub p p) q Theta)
        (UnitQuotient.powerClass q (Additive.toMul a)) := by
  rw [literalClassRepresentation_reduce]
  exact powerClass_integralClassRepresentation p q (A3.F p) (literalRestrictionRing p Theta) a

lemma literalIntegerClassAction_image_nsmul
    (p q : ℕ) [Fact p.Prime] (Theta : R p (A3.Bsub p p))
    (hTheta : ∀ z : UnitQuotient.PowerQuotient (ClassGroup (𝓞 (A3.F p))) q,
      (literalClassRepresentation p q).asAlgebraHom
        (Runge.reduceFull p (A3.Bsub p p) q Theta) z = 0) :
    ∀ a : Additive (ClassGroup (𝓞 (A3.F p))), ∃ b : Additive (ClassGroup (𝓞 (A3.F p))),
      literalIntegerClassAction p Theta a = q • b := by
  apply integralClassRepresentation_image_nsmul p q (A3.F p) (literalRestrictionRing p Theta)
  intro z
  simpa only [literalClassRepresentation_reduce] using hTheta z

end Catalan.Thaine
end
end


-- Catalan.Thaine.LiteralFieldPowers
section
open NumberField
noncomputable section
namespace Catalan.Thaine

lemma literal_field_action_compat
    (p : ℕ) [Fact p.Prime] (g : G p (A3.Bsub p p)) (a : (A3.F p)ˣ) :
    literalFieldUnitMap p (actUnit p (A3.F p) (literalRestriction p g) a) =
      actUnit p (A3.Bsub p p) g (literalFieldUnitMap p a) := by
  apply Units.ext
  exact literalRestriction_commutes p g (a : A3.F p)

lemma literal_field_upow_compat
    (p : ℕ) [Fact p.Prime] (a : (A3.F p)ˣ) (Theta : R p (A3.Bsub p p)) :
    literalFieldUnitMap p (upow p (A3.F p) a (literalRestrictionRing p Theta)) =
      upow p (A3.Bsub p p) (literalFieldUnitMap p a) Theta := by
  refine MonoidAlgebra.induction_linear Theta ?_ ?_ ?_
  · simp only [map_zero, upow_zero, map_one]
  · intro A B hA hB
    simp only [map_add, upow_add, map_mul, hA, hB]
  · intro g m
    simp only [literalRestrictionRing, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single, upow_single, map_zpow, literal_field_action_compat]

lemma literal_field_integral_unit
    (p : ℕ) (u : (𝓞 (A3.F p))ˣ) :
    literalFieldUnitMap p (Units.map (algebraMap (𝓞 (A3.F p)) (A3.F p)).toMonoidHom u) =
      Units.map (algebraMap (𝓞 (A3.Bsub p p)) (A3.Bsub p p)).toMonoidHom (literalRealUnitMap p u) := by
  apply Units.ext
  rfl

end Catalan.Thaine
end
end


-- Catalan.Classical.Euler.Arithmetic
section
namespace Catalan.Euler

lemma sq_of_nonneg_coprime_product (a b c : ℤ) (ha : 0 ≤ a)
    (hab : IsCoprime a b) (h : a * b = c ^ 2) :
    ∃ r : ℤ, 0 ≤ r ∧ a = r ^ 2 := by
  obtain ⟨r, hr | hr⟩ := Int.sq_of_isCoprime hab h
  · exact ⟨|r|, abs_nonneg r, by simpa only [sq_abs] using hr⟩
  · exact ⟨0, le_rfl, by nlinarith [sq_nonneg r]⟩

lemma sq_sub_sq_eq_one (a b : ℤ) (h : a ^ 2 - b ^ 2 = 1) :
    (a = 1 ∨ a = -1) ∧ b = 0 := by
  have hm : (a - b) * (a + b) = 1 := by nlinarith
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Or.inl (by omega), by omega⟩
  · exact ⟨Or.inr (by omega), by omega⟩

lemma euler_factors (x y : ℤ) (h : x ^ 2 = y ^ 3 + 1) :
    (y + 1) * (y ^ 2 - y + 1) = x ^ 2 := by
  nlinarith

lemma euler_y_pos (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ 2 = y ^ 3 + 1) : 0 < y := by
  have hpoly : 0 < y ^ 2 - y + 1 := by nlinarith [sq_nonneg (2 * y - 1)]
  have hf := euler_factors x y h
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hyp : 0 < y + 1 := (mul_pos_iff_of_pos_right hpoly).mp (hf ▸ hx2)
  omega

lemma sq_eq_quadratic (y a : ℤ) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (h : y ^ 2 - y + 1 = a ^ 2) : y = 0 ∨ y = 1 := by
  by_contra! hn
  have hy2 : 2 ≤ y := by omega
  have hlow : (y - 1) ^ 2 < a ^ 2 := by nlinarith
  have hhigh : a ^ 2 < y ^ 2 := by nlinarith
  have haLower : y - 1 < a := by nlinarith
  have haUpper : a < y := by nlinarith
  omega

lemma euler_three_square_factors
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ 2 = y ^ 3 + 1) (h3 : (3 : ℤ) ∣ y + 1) :
    ∃ a b : ℤ, 0 < a ∧ 0 ≤ b ∧ y + 1 = 3 * a ^ 2 ∧ y ^ 2 - y + 1 = 3 * b ^ 2 := by
  have hypos := euler_y_pos x y hx hy h
  obtain ⟨t, ht⟩ := h3
  have htpos : 0 < t := by omega
  have hquad : y ^ 2 - y + 1 = 3 * (3 * t ^ 2 - 3 * t + 1) := by
    have hy' : y = 3 * t - 1 := by omega
    rw [hy']
    ring
  have hf := euler_factors x y h
  rw [ht, hquad] at hf
  have h3x : (3 : ℤ) ∣ x := by
    apply (Int.prime_three.dvd_of_dvd_pow)
    exact ⟨t * (3 * (3 * t ^ 2 - 3 * t + 1)), by simpa only [mul_assoc] using hf.symm⟩
  obtain ⟨u, hu⟩ := h3x
  have hprod : t * (3 * t ^ 2 - 3 * t + 1) = u ^ 2 := by
    rw [hu] at hf
    nlinarith
  have hcop : IsCoprime t (3 * t ^ 2 - 3 * t + 1) :=
    ⟨3 - 3 * t, 1, by ring⟩
  have hB : 0 ≤ 3 * t ^ 2 - 3 * t + 1 := by nlinarith [sq_nonneg (2 * t - 1)]
  obtain ⟨a, ha, hta⟩ := sq_of_nonneg_coprime_product t _ u htpos.le hcop hprod
  obtain ⟨b, hb, hbb⟩ := sq_of_nonneg_coprime_product _ t u hB hcop.symm (by rwa [mul_comm])
  refine ⟨a, b, ?_, hb, ?_, ?_⟩
  · nlinarith [hta]
  · rw [ht, hta]
  · rw [hquad, hbb]

lemma int_sq_ne_two (x : ℤ) : x ^ 2 ≠ 2 := by
  intro h
  have h4 : (x : ZMod 4) ^ 2 = 2 := by
    simpa only [Int.cast_pow, Int.cast_ofNat] using congrArg (fun z : ℤ => (z : ZMod 4)) h
  exact (by decide : ∀ z : ZMod 4, z ^ 2 ≠ 2) (x : ZMod 4) h4

lemma euler_three_dvd_y_add_one
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ 2 = y ^ 3 + 1) :
    (3 : ℤ) ∣ y + 1 := by
  by_contra h3
  have hcop0 : IsCoprime (y + 1) (3 : ℤ) :=
    ((Int.prime_three.coprime_iff_not_dvd).mpr h3).symm
  obtain ⟨a, b, hab⟩ := hcop0
  have hcop : IsCoprime (y + 1) (y ^ 2 - y + 1) := by
    refine ⟨a - b * (y - 2), b, ?_⟩
    linear_combination hab
  have hpoly : 0 ≤ y ^ 2 - y + 1 := by nlinarith [sq_nonneg (2 * y - 1)]
  obtain ⟨r, hr, hsq⟩ := sq_of_nonneg_coprime_product _ _ x hpoly hcop.symm
    (by simpa only [mul_comm] using euler_factors x y h)
  rcases sq_eq_quadratic y r (euler_y_pos x y hx hy h).le hr hsq with h0 | h1
  · exact hy h0
  · apply int_sq_ne_two x
    simpa only [h1, one_pow, one_add_one_eq_two] using h

end Catalan.Euler
end


-- Catalan.Classical.Euler.Sequence
section
namespace Catalan.Euler

private lemma pell_x_step (n : ℕ) : pellX (n + 1) = pellX n * 2 + 3 * pellY n := by
  exact Pell.xn_succ (by decide : 1 < 2) n

private lemma pell_y_step (n : ℕ) : pellY (n + 1) = pellX n + pellY n * 2 := by
  exact Pell.yn_succ (by decide : 1 < 2) n

lemma pell_identity (n : ℕ) :
    (pellX n : ℤ) ^ 2 - 3 * (pellY n : ℤ) ^ 2 = 1 := by
  have h := Pell.pell_eqz (by decide : 1 < 2) n
  change (pellX n : ℤ) * pellX n - 3 * pellY n * pellY n = 1 at h
  nlinarith only [h]

lemma pell_complete (x y : ℕ) (h : (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1) :
    ∃ n : ℕ, x = pellX n ∧ y = pellY n := by
  have hnat : x * x = 3 * y * y + 1 := by
    have he : (x : ℤ) * x = 3 * y * y + 1 := by nlinarith only [h]
    exact_mod_cast he
  apply Pell.eq_pell (by decide : 1 < 2)
  change x * x - 3 * y * y = 1
  omega

lemma pell_x_double (n : ℕ) : pellX (2 * n) + 1 = 2 * pellX n ^ 2 := by
  have hadd := Pell.xn_add (by decide : 1 < 2) n n
  change pellX (n + n) = pellX n * pellX n + 3 * pellY n * pellY n at hadd
  have hnat : pellX n ^ 2 = 3 * pellY n ^ 2 + 1 := by
    have he : (pellX n : ℤ) ^ 2 = 3 * (pellY n : ℤ) ^ 2 + 1 := by
      nlinarith only [pell_identity n]
    exact_mod_cast he
  rw [← two_mul] at hadd
  nlinarith only [hadd, hnat]

lemma pell_y_double (n : ℕ) : pellY (2 * n) = 2 * pellX n * pellY n := by
  have hadd := Pell.yn_add (by decide : 1 < 2) n n
  change pellY (n + n) = pellX n * pellY n + pellY n * pellX n at hadd
  rw [← two_mul] at hadd
  nlinarith only [hadd]

lemma pell_x_odd (n : ℕ) : pellX (2 * n + 1) = (pellY n + pellY (n + 1)) ^ 2 + 1 := by
  have hnat : pellX n ^ 2 = 3 * pellY n ^ 2 + 1 := by
    have he : (pellX n : ℤ) ^ 2 = 3 * (pellY n : ℤ) ^ 2 + 1 := by
      nlinarith only [pell_identity n]
    exact_mod_cast he
  rw [pell_x_step, pell_y_step, pell_y_double]
  nlinarith only [pell_x_double n, hnat]

lemma pell_y_odd (n : ℕ) : pellY (2 * n + 1) + 1 = 2 * pellX n * pellY (n + 1) := by
  rw [pell_y_step (2 * n), pell_y_step n, pell_y_double]
  nlinarith only [pell_x_double n]

lemma pell_x_odd_iff (n : ℕ) : Odd (pellX n) ↔ Even n := by
  cases n with
  | zero => simp [pellX]
  | succ n =>
      have hy := Pell.yn_modEq_two (by decide : 1 < 2) n
      change pellY n % 2 = n % 2 at hy
      have hx := pell_x_step n
      simp only [Nat.odd_iff, Nat.even_iff]
      omega

lemma pell_y_odd_iff (n : ℕ) : Odd (pellY n) ↔ Odd n := by
  have h := Pell.yn_modEq_two (by decide : 1 < 2) n
  change pellY n % 2 = n % 2 at h
  simp only [Nat.odd_iff, h]

lemma pell_x_eq_one_iff (n : ℕ) : pellX n = 1 ↔ n = 0 := by
  change Pell.xn (by decide : 1 < 2) n = Pell.xn (by decide : 1 < 2) 0 ↔ n = 0
  exact (Pell.strictMono_x (by decide : 1 < 2)).injective.eq_iff

lemma pell_y_pos (n : ℕ) (hn : 0 < n) : 0 < pellY n := by
  exact Pell.strictMono_y (by decide : 1 < 2) hn

lemma pell_xy_coprime (n : ℕ) : Nat.Coprime (pellX n) (pellY n) := by
  exact Pell.xy_coprime (by decide : 1 < 2) n

end Catalan.Euler
end


-- Catalan.Thaine.LocalizedPrimaryCriterion
section
noncomputable section
namespace Catalan.Thaine

lemma primary_of_localized_unit_power
    (A D K : Type*) [CommRing A] [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    [Field K] [Algebra A D] [Algebra D K] [Algebra A K] [IsScalarTower A D K]
    [IsFractionRing D K] (q : ℕ) (hq : 0 < q)
    (red : D →+* UnitQuotient.ModSquare A q)
    (hred : ∀ a : A, red (algebraMap A D a) =
      Ideal.Quotient.mk (Ideal.span ({(q : A) ^ 2} : Set A)) a)
    (v : Dˣ) (c : Aˣ) (b : Kˣ)
    (hv : Units.map (algebraMap D K).toMonoidHom v =
      Units.map (algebraMap A K).toMonoidHom c * b ^ q)
    (hvred : Units.map red.toMonoidHom v = 1) :
    c ∈ UnitQuotient.primaryUnits A q := by
  let j : Aˣ →* Dˣ := Units.map (algebraMap A D).toMonoidHom
  let f : Dˣ →* Kˣ := Units.map (algebraMap D K).toMonoidHom
  let r : Dˣ →* (UnitQuotient.ModSquare A q)ˣ := Units.map red.toMonoidHom
  have hcomp : f (j c) = Units.map (algebraMap A K).toMonoidHom c := by
    apply Units.ext
    exact (IsScalarTower.algebraMap_apply A D K (c : A)).symm
  have hd : f ((j c)⁻¹ * v) = b ^ q := by
    rw [map_mul, map_inv, hcomp, hv, inv_mul_cancel_left]
  have hdval : algebraMap D K ((j c)⁻¹ * v : Dˣ) = (b : K) ^ q := by
    exact congrArg (fun z : Kˣ => (z : K)) hd
  obtain ⟨w, hw⟩ := exists_unit_of_power_in_integrally_closed D K q hq (b : K)
    ((j c)⁻¹ * v) hdval
  have hwF : f w = b := by
    apply Units.ext
    exact hw
  have hlocal : v = j c * w ^ q := by
    apply Units.ext
    apply IsFractionRing.injective D K
    change (f v : K) = (f (j c * w ^ q) : K)
    rw [map_mul, map_pow, hcomp, hwF]
    exact congrArg (fun z : Kˣ => (z : K)) hv
  have hrbase : r (j c) = UnitQuotient.modSquareUnit A q c := by
    apply Units.ext
    exact hred (c : A)
  have hres : UnitQuotient.modSquareUnit A q c * (r w) ^ q = 1 := by
    rw [← hrbase, ← map_pow, ← map_mul, ← hlocal]
    exact hvred
  change ∃ z : (UnitQuotient.ModSquare A q)ˣ, z ^ q = UnitQuotient.modSquareUnit A q c
  refine ⟨(r w)⁻¹, ?_⟩
  rw [inv_pow]
  exact (eq_inv_iff_mul_eq_one.mpr hres).symm

end Catalan.Thaine
end
end


-- Catalan.Classical.Lebesgue.Orders
section
namespace Catalan.Lebesgue

lemma lebesgue_even_term_order
    (p j : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : 2 ≤ j) (hjp : 2 * j ≤ p)
    (v : ℤ) (hv : Even v) (hv0 : v ≠ 0) :
    emultiplicity (2 : ℤ) ((p.choose 2 : ℤ) * v ^ 2) <
      emultiplicity (2 : ℤ) ((p.choose (2 * j) : ℤ) * v ^ (2 * j)) := by
  let twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp3 : 3 ≤ p := Nat.succ_le_of_lt (lt_of_le_of_ne hp.two_le (Ne.symm hp2))
  have hj0 : j ≠ 0 := by omega
  have hjodd0 : 2 * j - 1 ≠ 0 := by omega
  have hchoose0 : p.choose 2 ≠ 0 := Nat.choose_ne_zero (le_trans (by decide : 2 ≤ 3) hp3)
  have hchoosej0 : p.choose (2 * j) ≠ 0 := Nat.choose_ne_zero hjp
  have hchooseTail0 : (p - 2).choose (2 * j - 2) ≠ 0 := Nat.choose_ne_zero (by omega)
  have hchoose2 : (2 * j).choose 2 = j * (2 * j - 1) := by
    rw [Nat.choose_two_right]
    calc
      2 * j * (2 * j - 1) / 2 = (j * (2 * j - 1) * 2) / 2 := by congr 1; ring
      _ = j * (2 * j - 1) := Nat.mul_div_cancel _ (by decide)
  have hbin : p.choose (2 * j) * (j * (2 * j - 1)) =
      p.choose 2 * (p - 2).choose (2 * j - 2) := by
    simpa only [hchoose2] using (Nat.choose_mul (n := p) (k := 2 * j) (s := 2) (by omega))
  have hodd : multiplicity 2 (2 * j - 1) = 0 :=
    padicValNat.eq_zero_of_not_dvd (by omega)
  have horder : multiplicity 2 (p.choose (2 * j)) + multiplicity 2 j =
      multiplicity 2 (p.choose 2) + multiplicity 2 ((p - 2).choose (2 * j - 2)) := by
    have hh := congrArg (multiplicity 2) hbin
    rw [padicValNat.mul hchoosej0 (mul_ne_zero hj0 hjodd0),
      padicValNat.mul hj0 hjodd0, hodd, add_zero,
      padicValNat.mul hchoose0 hchooseTail0] at hh
    exact hh
  have hjorder : multiplicity 2 j < 2 * j - 2 :=
    ((padicValNat_le_nat_log j).trans_lt (Nat.log_lt_self 2 hj0)).trans_le (by omega)
  have hvabs0 : v.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hv0
  have hvorder : 1 ≤ multiplicity 2 v.natAbs :=
    one_le_padicValNat_of_dvd hvabs0 (even_iff_two_dvd.mp hv.natAbs)
  have hmain : multiplicity 2 (p.choose 2 * v.natAbs ^ 2) <
      multiplicity 2 (p.choose (2 * j) * v.natAbs ^ (2 * j)) := by
    rw [padicValNat.mul hchoose0 (pow_ne_zero _ hvabs0),
      padicValNat.mul hchoosej0 (pow_ne_zero _ hvabs0),
      padicValNat.pow, padicValNat.pow]
    have hjadd : (2 * j - 2) + 2 = 2 * j := by omega
    have hmul : 2 * j - 2 ≤ (2 * j - 2) * multiplicity 2 v.natAbs := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 * j - 2) hvorder
    have hdist : (2 * j - 2) * multiplicity 2 v.natAbs +
        2 * multiplicity 2 v.natAbs = 2 * j * multiplicity 2 v.natAbs := by
      rw [← Nat.add_mul, hjadd]
    omega
  have hA := Int.emultiplicity_natAbs 2 ((p.choose 2 : ℤ) * v ^ 2)
  have hB := Int.emultiplicity_natAbs 2 ((p.choose (2 * j) : ℤ) * v ^ (2 * j))
  norm_num only [Nat.cast_ofNat] at hA hB
  rw [← hA, ← hB]
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
  rw [← padicValNat_eq_emultiplicity (mul_ne_zero hchoose0 (pow_ne_zero _ hvabs0)),
    ← padicValNat_eq_emultiplicity (mul_ne_zero hchoosej0 (pow_ne_zero _ hvabs0))]
  exact_mod_cast hmain

lemma int_sum_ne_zero_of_unique_min_order
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι) (hi : i ∈ s)
    (f : ι → ℤ) (hfi : f i ≠ 0)
    (hmin : ∀ j ∈ s, j ≠ i →
      emultiplicity (2 : ℤ) (f i) < emultiplicity (2 : ℤ) (f j)) :
    ∑ j ∈ s, f j ≠ 0 := by
  let twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin : emultiplicity (2 : ℤ) (f i) < ⊤ :=
    emultiplicity_lt_top.mpr (padicValRat.finite_int_prime_iff.mpr hfi)
  have hsum : ∀ t : Finset ι,
      (∀ j ∈ t, emultiplicity (2 : ℤ) (f i) < emultiplicity (2 : ℤ) (f j)) →
        emultiplicity (2 : ℤ) (f i) < emultiplicity (2 : ℤ) (∑ j ∈ t, f j) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simpa only [Finset.sum_empty, emultiplicity_zero] using hfin
    | @insert j t hjt ih =>
      intro ht
      rw [Finset.sum_insert hjt]
      apply lt_of_lt_of_le _ min_le_emultiplicity_add
      apply lt_min
      · exact ht j (Finset.mem_insert_self _ _)
      · exact ih (fun k hk => ht k (Finset.mem_insert_of_mem hk))
  have htail := hsum (s.erase i) (fun j hj =>
    hmin j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
  have heq : emultiplicity (2 : ℤ) (∑ j ∈ s, f j) = emultiplicity (2 : ℤ) (f i) := by
    rw [← Finset.sum_erase_add _ _ hi]
    exact emultiplicity_add_of_gt htail
  intro hz
  rw [hz, emultiplicity_zero] at heq
  exact (ne_of_lt hfin) heq.symm

end Catalan.Lebesgue
end


-- Catalan.Classical.KoChao.Inequalities
section
namespace Catalan.KoChao

lemma integer_square_gap (b c : ℤ) (h : b ^ 2 ≠ c ^ 2) :
    2 * |b| - 1 ≤ |b ^ 2 - c ^ 2| := by
  have hne : |b| ≠ |c| := by
    intro he
    apply h
    calc
      b ^ 2 = |b| ^ 2 := (sq_abs b).symm
      _ = |c| ^ 2 := by rw [he]
      _ = c ^ 2 := sq_abs c
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm : 0 ≤ (|c| - |b| - 1) * (|c| + |b| + 1) :=
      mul_nonneg (by omega) (by omega)
    have hsq : b ^ 2 ≤ c ^ 2 := by nlinarith [sq_abs b, sq_abs c]
    rw [abs_of_nonpos (by omega : b ^ 2 - c ^ 2 ≤ 0)]
    nlinarith [sq_abs b, sq_abs c]
  · have hm : 0 ≤ (|b| - |c| - 1) * (|b| + |c| - 1) :=
      mul_nonneg (by omega) (by omega)
    have hsq : c ^ 2 ≤ b ^ 2 := by nlinarith [sq_abs b, sq_abs c]
    rw [abs_of_nonneg (by omega : 0 ≤ b ^ 2 - c ^ 2)]
    nlinarith [sq_abs b, sq_abs c]

lemma oriented_factor_abs_lt
    (q : ℕ) (hq : 5 ≤ q) (z a b : ℤ) (hb : b ≠ 0)
    (hminus : z - 1 = 2 ^ (q - 1) * a ^ q)
    (hplus : z + 1 = 2 * b ^ q) : |a| < |b| := by
  have h2 : (16 : ℤ) ≤ 2 ^ (q - 1) := by
    calc
      (16 : ℤ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (q - 1) := by
        have hq4 : 4 ≤ q - 1 := by omega
        exact pow_le_pow_right₀ (by norm_num) hq4
  have haPow : 2 ^ (q - 1) * |a| ^ q = |z - 1| := by
    rw [hminus, abs_mul, abs_pow, abs_pow]
    norm_num
  have hbPow : 2 * |b| ^ q = |z + 1| := by
    rw [hplus, abs_mul, abs_pow]
    norm_num
  have hbpos : 0 < |b| ^ q := pow_pos (abs_pos.mpr hb) q
  have hz1 : 1 ≤ |z + 1| := by omega
  have htri : |z - 1| ≤ |z + 1| + 2 := by
    calc
      |z - 1| = |(z + 1) + (-2)| := by congr 1; ring
      _ ≤ |z + 1| + |(-2 : ℤ)| := abs_add_le _ _
      _ = |z + 1| + 2 := by norm_num
  have hscaled := mul_le_mul_of_nonneg_right h2 (pow_nonneg (abs_nonneg a) q)
  have hpow : |a| ^ q < |b| ^ q := by nlinarith
  by_contra! hab
  have hpow' : |b| ^ q ≤ |a| ^ q := by gcongr
  omega

lemma oriented_difference_not_square
    (q : ℕ) (hq : 5 ≤ q) (z a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hminus : z - 1 = 2 ^ (q - 1) * a ^ q)
    (hplus : z + 1 = 2 * b ^ q) : ¬ ∃ c : ℤ, b ^ 2 - 2 * a = c ^ 2 := by
  rintro ⟨c, hc⟩
  have hne : b ^ 2 ≠ c ^ 2 := by intro he; apply ha; omega
  have hgap := integer_square_gap b c hne
  have he : b ^ 2 - c ^ 2 = 2 * a := by omega
  rw [he, abs_mul] at hgap
  norm_num at hgap
  have hlt := oriented_factor_abs_lt q hq z a b hb hminus hplus
  omega

lemma oriented_square_identity
    (q : ℕ) (hq : 0 < q) (z a b : ℤ)
    (hminus : z - 1 = 2 ^ (q - 1) * a ^ q)
    (hplus : z + 1 = 2 * b ^ q) :
    (b ^ 2) ^ q - (2 * a) ^ q = (b ^ q - 2) ^ 2 := by
  have h2pow : (2 : ℤ) ^ q = 2 * 2 ^ (q - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ q from hq), pow_succ]
    ring
  have h2a : (2 * a) ^ q = 4 * b ^ q - 4 := by
    rw [mul_pow, h2pow]
    nlinarith only [hminus, hplus]
  have hb2 : (b ^ 2) ^ q = (b ^ q) ^ 2 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [h2a, hb2]
  ring

end Catalan.KoChao
end


-- Catalan.Classical.Euler.SquareIndex
section
namespace Catalan.Euler

lemma pell_y_plus_one_twice_square_of_x_square_trivial
    (htriv : ∀ n a : ℕ, pellX n = a ^ 2 → n = 0)
    (n a : ℕ) (h : pellY n + 1 = 2 * a ^ 2) : n = 1 := by
  have hsquare (u v w : ℕ) (hc : u.Coprime v) (he : u * v = w ^ 2) :
      ∃ t : ℕ, u = t ^ 2 := by
    apply exists_eq_pow_of_mul_eq_pow ?_ he
    change IsUnit (Nat.gcd u v)
    rw [hc.gcd_eq_one]
    exact isUnit_one
  have hnodd : Odd n := (pell_y_odd_iff n).mp (by
    apply Nat.odd_iff.mpr
    omega)
  obtain ⟨m, hm⟩ := hnodd
  have hn : n = 2 * m + 1 := by omega
  subst n
  have hprod : pellX m * pellY (m + 1) = a ^ 2 := by
    have hy := pell_y_odd m
    nlinarith only [hy, h]
  have hstep : pellY (m + 1) = pellX m + 2 * pellY m := by
    simpa only [pellY, pellX, Nat.mul_comm] using Pell.yn_succ (by decide : 1 < 2) m
  by_cases hXm : Odd (pellX m)
  · have hcop : (pellX m).Coprime (pellY (m + 1)) := by
      rw [hstep, Nat.coprime_self_add_right]
      exact hXm.coprime_two_right.mul_right (pell_xy_coprime m)
    obtain ⟨b, hb⟩ := hsquare (pellX m) (pellY (m + 1)) a hcop hprod
    have hm0 := htriv m b hb
    omega
  · have hXeven : Even (pellX m) := (Nat.even_or_odd _).resolve_right hXm
    obtain ⟨u, hu⟩ := hXeven
    have hXu : pellX m = 2 * u := by omega
    have hYnext : pellY (m + 1) = 2 * (u + pellY m) := by
      rw [hstep, hXu]
      ring
    have h4 : a ^ 2 = 4 * (u * (u + pellY m)) := by
      rw [← hprod, hXu, hYnext]
      ring
    have hadvd : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow (by
      rw [h4]
      exact dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _)
    obtain ⟨c, hc⟩ := hadvd
    have hhalf : u * (u + pellY m) = c ^ 2 := by
      rw [hc] at h4
      nlinarith only [h4]
    have hcopUY : u.Coprime (pellY m) := by
      apply Nat.Coprime.of_dvd_left _ (pell_xy_coprime m)
      rw [hXu]
      exact dvd_mul_left u 2
    have hcopHalf : (u + pellY m).Coprime u :=
      (Nat.coprime_self_add_right.mpr hcopUY).symm
    obtain ⟨d, hd⟩ := hsquare (u + pellY m) u c hcopHalf (by
      simpa only [Nat.mul_comm] using hhalf)
    have hYsquare : pellY (m + 1) = 2 * d ^ 2 := by rw [hYnext, hd]
    have hmNotEven : ¬ Even m := fun he => hXm ((pell_x_odd_iff m).mpr he)
    have hmOdd : Odd m := (Nat.even_or_odd m).resolve_left hmNotEven
    obtain ⟨k, hk⟩ := hmOdd
    have hind : m + 1 = 2 * (k + 1) := by omega
    rw [hind, pell_y_double] at hYsquare
    have hprodK : pellX (k + 1) * pellY (k + 1) = d ^ 2 := by
      nlinarith only [hYsquare]
    obtain ⟨e, he⟩ := hsquare (pellX (k + 1)) (pellY (k + 1)) d
      (pell_xy_coprime (k + 1)) hprodK
    have hk0 := htriv (k + 1) e he
    omega

end Catalan.Euler
end


-- Catalan.Classical.Lebesgue.Coordinates
section
namespace Catalan.Lebesgue

lemma gaussian_re_dvd_re_pow_odd (z : GaussianInt) (n : ℕ) (hn : Odd n) :
    z.re ∣ (z ^ n).re
 := by
  obtain ⟨k, rfl⟩ := hn
  induction k with
  | zero => simp
  | succ k ih =>
      have he : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      have hrec : (z ^ (2 * (k + 1) + 1)).re =
          (z ^ (2 * k + 1)).re * (z.re ^ 2 - z.im ^ 2) -
            (z ^ (2 * k + 1)).im * (2 * z.re * z.im) := by
        rw [he, pow_add, pow_two]
        simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
        ring
      obtain ⟨t, ht⟩ := ih
      rw [hrec, ht]
      refine ⟨t * (z.re ^ 2 - z.im ^ 2) - 2 * (z ^ (2 * k + 1)).im * z.im, ?_⟩
      ring

lemma gaussian_re_pow_mod_four_of_even_im
    (z : GaussianInt) (hz : Even z.im) (n : ℕ) :
    (z ^ n).re ≡ z.re ^ n [ZMOD 4]
 := by
  have him (k : ℕ) : Even (z ^ k).im := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, Zsqrtd.im_mul]
        exact (hz.mul_left _).add (ih.mul_right _)
  induction n with
  | zero => simp
  | succ n ih =>
      have hcross : (4 : ℤ) ∣ (z ^ n).im * z.im := by
        obtain ⟨r, hr⟩ := (even_iff_two_dvd.mp (him n))
        obtain ⟨s, hs⟩ := (even_iff_two_dvd.mp hz)
        refine ⟨r * s, ?_⟩
        rw [hr, hs]
        ring
      rw [Int.modEq_iff_dvd] at ih ⊢
      simp only [pow_succ, Zsqrtd.re_mul]
      have he : z.re ^ n * z.re -
          ((z ^ n).re * z.re + (-1) * (z ^ n).im * z.im) =
          (z.re ^ n - (z ^ n).re) * z.re + (z ^ n).im * z.im := by ring
      rw [he]
      exact dvd_add (dvd_mul_of_dvd_left ih _) hcross

end Catalan.Lebesgue
end


-- Catalan.Classical.KoChao.Homogeneous
section
open scoped BigOperators
namespace Catalan.KoChao

lemma gcd_sub_homogeneous_sum
    (q : ℕ) (hq : q.Prime) (A B : ℤ) (hcop : IsCoprime A B) :
    Int.gcd (A - B) (∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i)) = 1 ∨
      Int.gcd (A - B) (∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i)) = q := by
  let S : ℤ := ∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i)
  have hcop_sub_B : IsCoprime (A - B) B := by
    rw [show A - B = A + (-1) * B by ring]
    exact (IsCoprime.add_mul_right_left_iff (x := A) (y := B) (z := -1)).2 hcop
  have hg_sub : (Int.gcd (A - B) S : ℤ) ∣ A - B :=
    Int.gcd_dvd_left (A - B) S
  have hg_sum : (Int.gcd (A - B) S : ℤ) ∣ S :=
    Int.gcd_dvd_right (A - B) S
  have hg_B : IsCoprime (Int.gcd (A - B) S : ℤ) B := by
    obtain ⟨u, v, huv⟩ := hcop_sub_B
    obtain ⟨t, ht⟩ := hg_sub
    refine ⟨u * t, v, ?_⟩
    calc
      (u * t) * (Int.gcd (A - B) S : ℤ) + v * B =
          u * ((Int.gcd (A - B) S : ℤ) * t) + v * B := by ring
      _ = u * (A - B) + v * B := by rw [← ht]
      _ = 1 := huv
  have hg_Bpow : IsCoprime (Int.gcd (A - B) S : ℤ) (B ^ (q - 1)) :=
    hg_B.pow_right
  have hg_qpow : (Int.gcd (A - B) S : ℤ) ∣
      (q : ℤ) * B ^ (q - 1) := by
    apply (dvd_geom_sum₂_iff_of_dvd_sub hg_sub).mp
    exact hg_sum
  have hg_q : (Int.gcd (A - B) S : ℤ) ∣ (q : ℤ) := by
    apply hg_Bpow.dvd_of_dvd_mul_left
    simpa only [mul_comm] using hg_qpow
  have hg_nat : Int.gcd (A - B) S ∣ q :=
    Int.natCast_dvd_natCast.mp hg_q
  have hcases := (Nat.dvd_prime hq).mp hg_nat
  simpa only [S] using hcases

end Catalan.KoChao
end


-- Catalan.Classical.Euler.Bridge
section
namespace Catalan.Euler

lemma pell_complete_int (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ 2 - 3 * y ^ 2 = 1) :
    ∃ n : ℕ, x = (pellX n : ℤ) ∧ y = (pellY n : ℤ) := by
  have hn : (x.natAbs : ℤ) ^ 2 - 3 * (y.natAbs : ℤ) ^ 2 = 1 := by
    simpa only [Int.natCast_natAbs, sq_abs] using h
  obtain ⟨n, hxn, hyn⟩ := pell_complete x.natAbs y.natAbs hn
  refine ⟨n, ?_, ?_⟩
  · simpa only [Int.natCast_natAbs, abs_of_nonneg hx] using
      congrArg (fun a : ℕ => (a : ℤ)) hxn
  · simpa only [Int.natCast_natAbs, abs_of_nonneg hy] using
      congrArg (fun a : ℕ => (a : ℤ)) hyn

lemma euler_solution_pell
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ 2 = y ^ 3 + 1) :
    ∃ a n : ℕ, y + 1 = 3 * (a : ℤ) ^ 2 ∧ pellY n + 1 = 2 * a ^ 2 := by
  obtain ⟨a, b, ha, hb, hya, hquad⟩ := euler_three_square_factors x y hx hy h
    (euler_three_dvd_y_add_one x y hx hy h)
  have hy' : y = 3 * a ^ 2 - 1 := by linarith
  have hb' : b ^ 2 = 3 * a ^ 4 - 3 * a ^ 2 + 1 := by
    rw [hy'] at hquad
    nlinarith only [hquad]
  have hPell : (2 * b) ^ 2 - 3 * (2 * a ^ 2 - 1) ^ 2 = 1 := by
    nlinarith only [hb']
  have hYpos : 0 ≤ 2 * a ^ 2 - 1 := by
    have h1 : 1 ≤ a := ha
    nlinarith
  obtain ⟨n, hXn, hYn⟩ := pell_complete_int (2 * b) (2 * a ^ 2 - 1)
    (by positivity) hYpos hPell
  refine ⟨a.natAbs, n, ?_, ?_⟩
  · simpa only [Int.natCast_natAbs, sq_abs] using hya
  · have he : (pellY n : ℤ) + 1 = 2 * (a.natAbs : ℤ) ^ 2 := by
      rw [Int.natCast_natAbs, sq_abs]
      linarith only [hYn]
    exact_mod_cast he

end Catalan.Euler
end


-- Catalan.Classical.KoChao.Factors
section
namespace Catalan.KoChao

lemma square_base_oriented_factors
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (hxodd : Odd x)
    (h : x ^ 2 = y ^ q + 1) :
    ∃ z a b : ℤ, (z = x ∨ z = -x) ∧ a ≠ 0 ∧ b ≠ 0 ∧ Odd b ∧
      z - 1 = 2 ^ (q - 1) * a ^ q ∧ z + 1 = 2 * b ^ q ∧
      IsCoprime (b ^ 2) (2 * a)
 := by
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have horient : ∃ z k : ℤ, (z = x ∨ z = -x) ∧ z = 4 * k + 1 := by
    obtain ⟨t, ht⟩ := hxodd
    rcases Int.even_or_odd t with he | ho
    · obtain ⟨s, hs⟩ := he
      exact ⟨x, s, Or.inl rfl, by omega⟩
    · obtain ⟨s, hs⟩ := ho
      exact ⟨-x, -s - 1, Or.inr rfl, by omega⟩
  obtain ⟨z, k, hzx, hzk⟩ := horient
  have hzs : z ^ 2 = y ^ q + 1 := by
    rcases hzx with hz | hz <;> simpa only [hz, neg_sq] using h
  let B : ℤ := 2 * k + 1
  have hBodd : Odd B := ⟨k, rfl⟩
  have hcop2 : IsCoprime (2 : ℤ) B := Int.isCoprime_two_left.mpr hBodd
  have hcopHalf : IsCoprime (z - 1) B := by
    obtain ⟨r, s, hrs⟩ := hcop2
    refine ⟨-r, 2 * r + s, ?_⟩
    dsimp only [B] at hrs ⊢
    rw [hzk]
    nlinarith only [hrs]
  have hcop : IsCoprime (2 * (z - 1)) B := hcop2.mul_left hcopHalf
  have hprod : (2 * (z - 1)) * B = y ^ q := by
    dsimp only [B]
    rw [hzk] at hzs ⊢
    nlinarith only [hzs]
  have hprod0 : (2 * (z - 1)) * B ≠ 0 := by
    rw [hprod]
    exact pow_ne_zero q hy
  have hA0 : 2 * (z - 1) ≠ 0 := left_ne_zero_of_mul hprod0
  have hB0 : B ≠ 0 := right_ne_zero_of_mul hprod0
  obtain ⟨c, b, hc, hb⟩ := cassels_coprime_power_factors q hqodd
    (2 * (z - 1)) B y hA0 hB0 (Int.isCoprime_iff_gcd_eq_one.mp hcop) hprod
  have hc0 : c ≠ 0 := by
    intro he
    rw [he, zero_pow hq.ne_zero] at hc
    exact hA0 hc
  have hb0 : b ≠ 0 := by
    intro he
    rw [he, zero_pow hq.ne_zero] at hb
    exact hB0 hb
  have hbodd : Odd b := by
    apply (Int.odd_pow' hq.ne_zero).mp
    rw [← hb]
    exact hBodd
  have hc2 : (2 : ℤ) ∣ c := by
    apply Int.prime_two.dvd_of_dvd_pow
    rw [← hc]
    exact dvd_mul_right 2 (z - 1)
  obtain ⟨a, hca⟩ := hc2
  have ha0 : a ≠ 0 := by
    intro he
    exact hc0 (by simpa only [he, mul_zero] using hca)
  have hpow2 : (2 : ℤ) ^ q = 2 * (2 : ℤ) ^ (q - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hq.one_le, pow_succ']
  have hzminus : z - 1 = 2 ^ (q - 1) * a ^ q := by
    have hh := hc
    rw [hca, mul_pow, hpow2] at hh
    nlinarith only [hh]
  have hzplus : z + 1 = 2 * b ^ q := by
    rw [← hb]
    dsimp only [B]
    omega
  have hcb : IsCoprime c b := by
    apply (IsCoprime.pow_iff hq.pos hq.pos).mp
    rw [← hc, ← hb]
    exact hcop
  have hb2a : IsCoprime b (2 * a) := by
    rw [← hca]
    exact hcb.symm
  exact ⟨z, a, b, hzx, ha0, hb0, hbodd, hzminus, hzplus, hb2a.pow_left⟩

end Catalan.KoChao
end


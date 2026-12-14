import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book020Valuation
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book022AbstractClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book025AbstractClassFieldTheory

-- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.UnramifiedNormQuotient
section
universe u

namespace ClassFormation

open KummerTheory

open CyclicCohomology

noncomputable section

section unramifiedFrobenius

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace DegreeData

def chosenUnramifiedFrobeniusLift
    (D : DegreeData G) (K : FiniteResidueAbstractField D)
    (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hnormal : (extensionSubgroup K.field L hLK).Normal] :
    D.FrobeniusElements K L hLK := by
  let φ : K.field.toSubgroup := Classical.choose
    (D.normalizedDegree_surjective K
      (Multiplicative.ofAdd (1 : ZHat)))
  have hφ : D.normalizedDegree K φ =
      Multiplicative.ofAdd (1 : ZHat) :=
    Classical.choose_spec
      (D.normalizedDegree_surjective K
        (Multiplicative.ofAdd (1 : ZHat)))
  refine ⟨QuotientGroup.mk φ, 1, Nat.zero_lt_one, ?_⟩
  rw [D.extensionNormalizedDegree_mk K L hLK φ, hφ, pow_one]

@[simp]
theorem chosenUnramifiedFrobeniusLift_exponent
    (D : DegreeData G) (K : FiniteResidueAbstractField D)
    (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hnormal : (extensionSubgroup K.field L hLK).Normal] :
    D.frobeniusExponent K L hLK
      (D.chosenUnramifiedFrobeniusLift K L hLK) = 1 := by
  apply proCIntegerOne_pow_nat_injective
  calc
    (Multiplicative.ofAdd (1 : ZHat)) ^
        D.frobeniusExponent K L hLK
          (D.chosenUnramifiedFrobeniusLift K L hLK) =
      D.extensionNormalizedDegree K L hLK
        (D.chosenUnramifiedFrobeniusLift K L hLK).1 :=
      (D.extensionNormalizedDegree_frobenius_eq_pow K L hLK
        (D.chosenUnramifiedFrobeniusLift K L hLK)).symm
    _ = Multiplicative.ofAdd (1 : ZHat) := by
      change D.normalizedDegree K
          (Classical.choose
            (D.normalizedDegree_surjective K
              (Multiplicative.ofAdd (1 : ZHat)))) = _
      exact Classical.choose_spec
        (D.normalizedDegree_surjective K
          (Multiplicative.ofAdd (1 : ZHat)))
    _ = (Multiplicative.ofAdd (1 : ZHat)) ^ 1 := (pow_one _).symm

def unramifiedFrobenius
    (D : DegreeData G) (K : FiniteResidueAbstractField D)
    (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hnormal : (extensionSubgroup K.field L hLK).Normal] :
    K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK :=
  D.frobeniusRestriction K L hLK
    (D.chosenUnramifiedFrobeniusLift K L hLK)

theorem unramifiedFrobenius_generates
    (D : DegreeData G) (K : FiniteResidueAbstractField D)
    (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hnormal : (extensionSubgroup K.field L hLK).Normal]
    [Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hUnramified :
      (DegreeData.AbstractExtension.mk L K.field hLK).IsUnramified D) :
    ∀ x : K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK,
      x ∈ Subgroup.zpowers (D.unramifiedFrobenius K L hLK) := by
  let φ : K.field.toSubgroup := Classical.choose
    (D.normalizedDegree_surjective K
      (Multiplicative.ofAdd (1 : ZHat)))
  have hφ : D.normalizedDegree K φ =
      Multiplicative.ofAdd (1 : ZHat) :=
    Classical.choose_spec
      (D.normalizedDegree_surjective K
        (Multiplicative.ofAdd (1 : ZHat)))
  simpa only [unramifiedFrobenius, chosenUnramifiedFrobeniusLift, φ,
    frobeniusRestriction, extensionRestriction_mk] using
    D.quotient_generator_of_unramified_degree_one
      K L hLK hUnramified φ hφ

theorem unramifiedFrobenius_zmultiples_eq_top
    (D : DegreeData G) (K : FiniteResidueAbstractField D)
    (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hnormal : (extensionSubgroup K.field L hLK).Normal]
    [Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hUnramified :
      (DegreeData.AbstractExtension.mk L K.field hLK).IsUnramified D) :
    AddSubgroup.zmultiples
      (Additive.ofMul (D.unramifiedFrobenius K L hLK)) = ⊤ := by
  ext x
  constructor
  · intro _
    exact AddSubgroup.mem_top x
  · intro _
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
      (D.unramifiedFrobenius_generates K L hLK hUnramified x.toMul)
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨m, ?_⟩
    change Additive.ofMul
      ((D.unramifiedFrobenius K L hLK) ^ m) = x
    exact congrArg Additive.ofMul hm

end DegreeData

end unramifiedFrobenius

section valuationQuotient

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
variable {D : DegreeData G} {A : Rep ℤ G}

namespace ValuationData

private theorem valueModulo_eq_zero_iff
    (v : ValuationData D A) (n : ℕ) (hn : 0 < n)
    (z : v.valueGroup) :
    v.valueModulo n hn z = 0 ↔ ∃ w : v.valueGroup, z = n • w := by
  constructor
  · intro hz
    have hq :
        (QuotientAddGroup.mk' (nsmulWithin v.valueGroup n)) z = 0 := by
      apply (v.cyclic_value_quotients n hn).injective
      change v.valueModulo n hn z = v.valueModulo n hn 0
      rw [hz, map_zero]
    obtain ⟨w, hw⟩ :=
      (QuotientAddGroup.eq_zero_iff z).1 hq
    exact ⟨w, hw.symm⟩
  · rintro ⟨w, rfl⟩
    have hq :
        (QuotientAddGroup.mk' (nsmulWithin v.valueGroup n)) (n • w) = 0 := by
      apply (QuotientAddGroup.eq_zero_iff _).2
      exact ⟨w, rfl⟩
    change (v.cyclic_value_quotients n hn)
        ((QuotientAddGroup.mk' (nsmulWithin v.valueGroup n)) (n • w)) = 0
    rw [hq, map_zero]

def unramifiedValuationHom
    (v : ValuationData D A) (K : FiniteAbstractField G)
    (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)] :
    ambientFixedAddSubgroup A K.field →+
      ZMod ((FiniteAbstractFieldExtension.ofInclusion L K hLK).degree : ℕ) :=
  (v.valueModulo
      ((FiniteAbstractFieldExtension.ofInclusion L K hLK).degree : ℕ)
      (FiniteAbstractFieldExtension.ofInclusion L K hLK).degree.property).comp
    (v.valuationAt K)

theorem finiteNormSubgroup_le_unramifiedValuationHom_ker
    (v : ValuationData D A)
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hUnramified :
      (DegreeData.AbstractExtension.mk L K.field hLK).IsUnramified D) :
    finiteNormSubgroup A K.field L hLK ≤
      (v.unramifiedValuationHom K L hLK).ker := by
  rintro _ ⟨a, rfl⟩
  let E := FiniteAbstractFieldExtension.ofInclusion L K hLK
  let n := (E.degree : ℕ)
  have hUn : E.IsUnramified D := by
    change (DegreeData.AbstractExtension.mk L K.field hLK).IsUnramified D
    exact hUnramified
  have htower := v.normalizedValuation_tower E a
  change (E.residueDegree D : ℕ) • _ = _ at htower
  rw [E.residueDegree_eq_degree_of_isUnramified D hUn] at htower
  have hval : v.valuationAt K (relativeNorm A K.field L hLK a) =
      n • v.valuationAt E.field a := by
    apply Subtype.ext
    exact htower.symm
  change v.valueModulo n E.degree.property
      (v.valuationAt K (relativeNorm A K.field L hLK a)) = 0
  rw [hval]
  exact (v.valueModulo_eq_zero_iff n E.degree.property _).2
    ⟨v.valuationAt E.field a, rfl⟩

def unramifiedNormQuotientValuation
    (v : ValuationData D A)
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hUnramified :
      (DegreeData.AbstractExtension.mk L K.field hLK).IsUnramified D) :
    FiniteNormQuotient A K.field L hLK →+
      ZMod ((FiniteAbstractFieldExtension.ofInclusion L K hLK).degree : ℕ) :=
  finiteNormQuotientLift A K.field L hLK
    (v.unramifiedValuationHom K L hLK)
    (v.finiteNormSubgroup_le_unramifiedValuationHom_ker K L hLK hUnramified)

@[simp]
theorem unramifiedNormQuotientValuation_finiteNormClass
    (v : ValuationData D A)
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hUnramified :
      (DegreeData.AbstractExtension.mk L K.field hLK).IsUnramified D)
    (a : ambientFixedAddSubgroup A K.field) :
    v.unramifiedNormQuotientValuation K L hLK hUnramified
        (finiteNormClass A K.field L hLK a) =
      v.unramifiedValuationHom K L hLK a :=
  rfl

theorem unramifiedNormQuotientValuation_surjective
    (v : ValuationData D A)
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hUnramified :
      (DegreeData.AbstractExtension.mk L K.field hLK).IsUnramified D) :
    Function.Surjective
      (v.unramifiedNormQuotientValuation K L hLK hUnramified) := by
  intro z
  let E := FiniteAbstractFieldExtension.ofInclusion L K hLK
  let n := (E.degree : ℕ)
  obtain ⟨c, hc⟩ :=
    v.valueModulo_surjective n E.degree.property z
  obtain ⟨a, ha⟩ := v.normalizedValuation_surjective K c
  refine ⟨finiteNormClass A K.field L hLK a, ?_⟩
  rw [v.unramifiedNormQuotientValuation_finiteNormClass]
  change v.valueModulo n E.degree.property
      (v.valuationAt K a) = z
  rw [ha]
  exact hc

theorem unramifiedNormQuotientValuation_injective
    (v : ValuationData D A) (hAxiom : SatisfiesUnramifiedUnitCohomology D v)
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hnormal : (extensionSubgroup K.field L hLK).Normal]
    [hfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hUnramified :
      (DegreeData.AbstractExtension.mk L K.field hLK).IsUnramified D) :
    Function.Injective
      (v.unramifiedNormQuotientValuation K L hLK hUnramified) := by
  let E := FiniteAbstractFieldExtension.ofInclusion L K hLK
  let n := (E.degree : ℕ)
  have hUn : E.IsUnramified D := by
    change (DegreeData.AbstractExtension.mk L K.field hLK).IsUnramified D
    exact hUnramified
  have hkernel : ∀ q : FiniteNormQuotient A K.field L hLK,
      v.unramifiedNormQuotientValuation K L hLK hUnramified q = 0 → q = 0 := by
    intro q
    refine FiniteNormQuotient.induction_on A K.field L hLK (motive := fun z => v.unramifiedNormQuotientValuation K L hLK hUnramified z = 0 → z = 0) q ?_
    intro a ha
    change v.unramifiedValuationHom K L hLK a = 0 at ha
    change v.valueModulo n E.degree.property
        (v.valuationAt K a) = 0 at ha
    obtain ⟨z, haz⟩ :=
      (v.valueModulo_eq_zero_iff n E.degree.property
        (v.valuationAt K a)).1 ha
    obtain ⟨b, hb⟩ := v.normalizedValuation_surjective E.field z
    let normb : ambientFixedAddSubgroup A K.field :=
      relativeNorm A K.field L hLK b
    have htower := v.normalizedValuation_tower E b
    change (E.residueDegree D : ℕ) • _ = _ at htower
    rw [E.residueDegree_eq_degree_of_isUnramified D hUn] at htower
    have hnormb : v.valuationAt K normb = n • z := by
      apply Subtype.ext
      calc
        ((v.valuationAt K normb : v.valueGroup) : ZHat) =
            n • ((v.valuationAt E.field b : v.valueGroup) : ZHat) := htower.symm
        _ = n • ((z : v.valueGroup) : ZHat) := by rw [hb]
        _ = (((n • z : v.valueGroup)) : ZHat) := rfl
    let u : v.unitAddSubgroup K :=
      ⟨a - normb, by
        rw [v.mem_unitAddSubgroup_iff, map_sub, haz, hnormb, sub_self]⟩
    let KR := K.toFiniteResidueAbstractField D
    let : (extensionSubgroup KR.field L hLK).Normal := by
      change (extensionSubgroup K.field L hLK).Normal
      exact hnormal
    let : Finite
        (KR.field.toSubgroup ⧸ extensionSubgroup KR.field L hLK) := by
      change Finite
        (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)
      exact hfinite
    obtain ⟨g, hg⟩ :=
      D.exists_quotient_generator_of_unramified
        KR L hLK hUnramified
    let : Fintype
        (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK) :=
      Fintype.ofFinite _
    let Euc : FiniteUnramifiedCyclicExtension D K :=
      { field := L
        below := hLK
        normal := hnormal
        finite := hfinite
        generator := g
        generates := hg
        unramified := hUnramified }
    have hzero :
        CategoryTheory.Limits.IsZero
            (tateCohomology (Euc.unitRepresentation v) 0) ∧
          CategoryTheory.Limits.IsZero
            (tateCohomology (Euc.unitRepresentation v) (-1)) :=
      hAxiom K Euc
    obtain ⟨ε, hε⟩ :=
      v.exists_unit_relativeNorm_eq_of_tateHZero_isZero
        Euc.toFiniteAbstractFieldExtension Euc.normal
          Euc.toFiniteAbstractFieldExtension_isUnramified
          g hg hzero.1 u
    change v.unitAddSubgroup E.field at ε
    change relativeNorm A K.field L hLK ε.1 = u.1 at hε
    apply (finiteNormClass_eq_zero_iff A K.field L hLK a).2
    refine ⟨b + ε.1, ?_⟩
    rw [map_add, hε]
    change normb + (a - normb) = a
    abel
  intro x y hxy
  apply sub_eq_zero.mp
  apply hkernel
  rw [map_sub, hxy, sub_self]

def unramifiedReciprocity_valuationEquiv
    (v : ValuationData D A) (hAxiom : SatisfiesUnramifiedUnitCohomology D v)
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hnormal : (extensionSubgroup K.field L hLK).Normal]
    [Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hUnramified :
      (DegreeData.AbstractExtension.mk L K.field hLK).IsUnramified D) :
    FiniteNormQuotient A K.field L hLK ≃+
      ZMod ((FiniteAbstractFieldExtension.ofInclusion L K hLK).degree : ℕ) :=
  AddEquiv.ofBijective
    (v.unramifiedNormQuotientValuation K L hLK hUnramified)
    ⟨v.unramifiedNormQuotientValuation_injective hAxiom K L hLK
        hUnramified,
      v.unramifiedNormQuotientValuation_surjective K L hLK hUnramified⟩

theorem primeClass_addOrderOf
    (v : ValuationData D A)
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hUnramified :
      (DegreeData.AbstractExtension.mk L K.field hLK).IsUnramified D)
    (π : ambientFixedAddSubgroup A K.field) (hπ : v.IsPrimeElement K π) :
    addOrderOf
      (finiteNormClass A K.field L hLK π) =
      ((FiniteAbstractFieldExtension.ofInclusion L K hLK).degree : ℕ) := by
  let E := FiniteAbstractFieldExtension.ofInclusion L K hLK
  let n := (E.degree : ℕ)
  have hUn : E.IsUnramified D := by
    change (DegreeData.AbstractExtension.mk L K.field hLK).IsUnramified D
    exact hUnramified
  let g : FiniteNormQuotient A K.field L hLK :=
    finiteNormClass A K.field L hLK π
  have hn : 0 < n := E.degree.property
  have hng : n • g = 0 := by
    change n • finiteNormClass A K.field L hLK π = 0
    rw [← finiteNormClass_nsmul]
    apply (finiteNormClass_eq_zero_iff A K.field L hLK _).2
    refine ⟨fixedFieldInclusion A K.field L hLK π, ?_⟩
    have hnorm :=
      relativeNorm_fixedFieldInclusion A E.toFiniteAbstractExtension π
    change relativeNorm A K.field L hLK
        (fixedFieldInclusion A K.field L hLK π) = n • π at hnorm
    exact hnorm
  have hdiv : ∀ m : ℕ, m • g = 0 → n ∣ m := by
    intro m hm
    have hm' :
        finiteNormClass A K.field L hLK (m • π) = 0 := by
      simpa [g] using hm
    have hmNorm := (finiteNormClass_eq_zero_iff A K.field L hLK _).1 hm'
    obtain ⟨b, hb⟩ := hmNorm
    have htower := v.normalizedValuation_tower E b
    change (E.residueDegree D : ℕ) • _ = _ at htower
    rw [E.residueDegree_eq_degree_of_isUnramified D hUn] at htower
    have hval :
        n • ((v.valuationAt E.field b : v.valueGroup) : ZHat) =
          m • (1 : ZHat) := by
      calc
        n • ((v.valuationAt E.field b : v.valueGroup) : ZHat) =
            ((v.valuationAt K (relativeNorm A K.field L hLK b) :
              v.valueGroup) : ZHat) := htower
        _ = ((v.valuationAt K (m • π) : v.valueGroup) : ZHat) := by
          rw [hb]
        _ = m • ((v.valuationAt K π : v.valueGroup) : ZHat) := by
          exact congrArg Subtype.val (map_nsmul (v.valuationAt K) m π)
        _ = m • (1 : ZHat) := by rw [hπ, v.oneValue_coe]
    have hred := congrArg (fun z : ZHat => zHatReduction n hn z) hval
    have hredOne : zHatReduction n hn (1 : ZHat) = 1 := rfl
    have hred' :
        n • zHatReduction n hn
            ((v.valuationAt E.field b : v.valueGroup) : ZHat) =
          m • (1 : ZMod n) := by
      simpa only [map_nsmul, hredOne] using hred
    have hmzero : (m : ZMod n) = 0 := by
      have hmzero' : m • (1 : ZMod n) = 0 := by
        rw [← hred']
        simp [nsmul_eq_mul]
      simpa using hmzero'
    exact (ZMod.natCast_eq_zero_iff m n).1 hmzero
  apply Nat.dvd_antisymm
  · exact (addOrderOf_dvd_iff_nsmul_eq_zero).2 hng
  · exact hdiv (addOrderOf g) (addOrderOf_nsmul_eq_zero g)

theorem primeClass_zmultiples_eq_top
    (v : ValuationData D A) (hAxiom : SatisfiesUnramifiedUnitCohomology D v)
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hnormal : (extensionSubgroup K.field L hLK).Normal]
    [Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hUnramified :
      (DegreeData.AbstractExtension.mk L K.field hLK).IsUnramified D)
    (π : ambientFixedAddSubgroup A K.field) (hπ : v.IsPrimeElement K π) :
    AddSubgroup.zmultiples
      (finiteNormClass A K.field L hLK π) = ⊤ := by
  let e := v.unramifiedReciprocity_valuationEquiv hAxiom K L hLK hUnramified
  let E := FiniteAbstractFieldExtension.ofInclusion L K hLK
  let : NeZero (E.degree : ℕ) :=
    ⟨E.degree.property.ne'⟩
  let : Finite (FiniteNormQuotient A K.field L hLK) :=
    Finite.of_equiv (ZMod (E.degree : ℕ)) (by
      simpa [E] using e.symm.toEquiv)
  apply AddSubgroup.eq_top_of_card_eq
  rw [Nat.card_zmultiples,
    v.primeClass_addOrderOf K L hLK hUnramified π hπ]
  exact ((Nat.card_congr e.toEquiv).trans (Nat.card_zmod _)).symm

end ValuationData

end valuationQuotient

end
end ClassFormation
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.NormFiltration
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
variable (UG : AntitoneSubgroupFiltration G) (UH : AntitoneSubgroupFiltration H)
variable (targetLevel : ℕ → ℕ)

abbrev MapsFiltrationLevels : Prop :=
  ∀ n {x : H}, x ∈ UH.principalUnitSubgroup n →
    N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n)

def mapLevelOfMapsFiltrationLevels
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ) :
    UH.principalUnitSubgroup n →* UG.principalUnitSubgroup (targetLevel n) where
  toFun x := ⟨N.toHom x.1, hN n x.2⟩
  map_one' := by
    apply Subtype.ext
    exact N.toHom.map_one
  map_mul' x y := by
    apply Subtype.ext
    exact N.toHom.map_mul x.1 y.1

@[simp] theorem mapLevelOfMapsFiltrationLevels_apply
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    (x : UH.principalUnitSubgroup n) :
    (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN n x : G) =
      N.toHom x.1 :=
  rfl

theorem maps_principalUnitSubgroup_of_mapsFiltrationLevels
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ) {x : H}
    (hx : x ∈ UH.principalUnitSubgroup n) :
    N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) :=
  hN n hx

theorem maps_principalUnitSubgroup_of_mapsFiltrationLevels_of_le
    (hN : MapsFiltrationLevels N UG UH targetLevel) {n m : ℕ}
    (hm : m ≤ targetLevel n) {x : H}
    (hx : x ∈ UH.principalUnitSubgroup n) :
    N.toHom x ∈ UG.principalUnitSubgroup m :=
  UG.mem_of_mem_of_le hm (hN n hx)

theorem mapsFiltrationLevels_of_le {targetLevel' : ℕ → ℕ}
    (hN : MapsFiltrationLevels N UG UH targetLevel)
    (hle : ∀ n, targetLevel' n ≤ targetLevel n) :
    MapsFiltrationLevels N UG UH targetLevel' := by
  intro n x hx
  exact N.maps_principalUnitSubgroup_of_mapsFiltrationLevels_of_le
    UG UH targetLevel hN (hle n) hx

theorem mapLevelOfMapsFiltrationLevels_surjective_iff
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ) :
    Function.Surjective
      (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN n) ↔
      ∀ y ∈ UG.principalUnitSubgroup (targetLevel n),
        ∃ x ∈ UH.principalUnitSubgroup n, N.toHom x = y := by
  constructor
  · intro hsurj y hy
    rcases hsurj ⟨y, hy⟩ with ⟨x, hx⟩
    exact ⟨x.1, x.2, by
      simpa [mapLevelOfMapsFiltrationLevels_apply] using congr_arg Subtype.val hx⟩
  · intro h y
    rcases h y.1 y.2 with ⟨x, hx, hxy⟩
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

theorem mapLevelOfMapsFiltrationLevels_range_eq_top_iff
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ) :
    (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN n).range = ⊤ ↔
      ∀ y ∈ UG.principalUnitSubgroup (targetLevel n),
        ∃ x ∈ UH.principalUnitSubgroup n, N.toHom x = y := by
  rw [MonoidHom.range_eq_top,
    mapLevelOfMapsFiltrationLevels_surjective_iff N UG UH targetLevel hN n]

def quotientMapOfMapsFiltrationLevels
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    H ⧸ UH.principalUnitSubgroup n →*
      G ⧸ UG.principalUnitSubgroup (targetLevel n) :=
  QuotientGroup.map (UH.principalUnitSubgroup n)
    (UG.principalUnitSubgroup (targetLevel n)) N.toHom (by
      intro x hx
      exact hN n hx)

@[simp] theorem quotientMapOfMapsFiltrationLevels_apply_mk
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x : H) :
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n
        (QuotientGroup.mk x) =
      QuotientGroup.mk (N.toHom x) :=
  rfl

@[simp] theorem quotientMapOfMapsFiltrationLevels_apply_mk'
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x : H) :
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n
        (QuotientGroup.mk' (UH.principalUnitSubgroup n) x) =
      QuotientGroup.mk' (UG.principalUnitSubgroup (targetLevel n))
        (N.toHom x) :=
  rfl

def filtrationPreimageSubgroup (n : ℕ) : Subgroup H :=
  (UG.principalUnitSubgroup (targetLevel n)).comap N.toHom

@[simp] theorem mem_filtrationPreimageSubgroup_iff (n : ℕ) (x : H) :
    x ∈ N.filtrationPreimageSubgroup UG targetLevel n ↔
      N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) :=
  Iff.rfl

theorem principalUnitSubgroup_le_filtrationPreimageSubgroup
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ) :
    UH.principalUnitSubgroup n ≤
      N.filtrationPreimageSubgroup UG targetLevel n := by
  intro x hx
  exact hN n hx

instance filtrationPreimageSubgroup_normal
    (n : ℕ) [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    (N.filtrationPreimageSubgroup UG targetLevel n).Normal := by
  dsimp [filtrationPreimageSubgroup]
  infer_instance

def filtrationPreimageClassInQuotient (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal] :
    Subgroup (H ⧸ UH.principalUnitSubgroup n) :=
  Subgroup.map (QuotientGroup.mk' (UH.principalUnitSubgroup n))
    (N.filtrationPreimageSubgroup UG targetLevel n)

instance filtrationPreimageClassInQuotient_normal
    (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    (N.filtrationPreimageClassInQuotient UG UH targetLevel n).Normal := by
  dsimp [filtrationPreimageClassInQuotient]
  infer_instance

theorem mem_filtrationPreimageClassInQuotient_iff
    (n : ℕ) [(UH.principalUnitSubgroup n).Normal]
    (q : H ⧸ UH.principalUnitSubgroup n) :
    q ∈ N.filtrationPreimageClassInQuotient UG UH targetLevel n ↔
      ∃ x : H, x ∈ N.filtrationPreimageSubgroup UG targetLevel n ∧
        QuotientGroup.mk' (UH.principalUnitSubgroup n) x = q :=
  Iff.rfl

theorem mem_filtrationPreimageClassInQuotient_iff_exists_norm_mem
    (n : ℕ) [(UH.principalUnitSubgroup n).Normal]
    (q : H ⧸ UH.principalUnitSubgroup n) :
    q ∈ N.filtrationPreimageClassInQuotient UG UH targetLevel n ↔
      ∃ x : H, N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) ∧
        QuotientGroup.mk' (UH.principalUnitSubgroup n) x = q := by
  rw [N.mem_filtrationPreimageClassInQuotient_iff UG UH targetLevel n q]
  constructor
  · rintro ⟨x, hx, hxq⟩
    exact ⟨x, hx, hxq⟩
  · rintro ⟨x, hx, hxq⟩
    exact ⟨x, hx, hxq⟩

theorem filtrationPreimageClassInQuotient_mk_mem
    {n : ℕ} [(UH.principalUnitSubgroup n).Normal] {x : H}
    (hx : x ∈ N.filtrationPreimageSubgroup UG targetLevel n) :
    QuotientGroup.mk' (UH.principalUnitSubgroup n) x ∈
      N.filtrationPreimageClassInQuotient UG UH targetLevel n :=
  Subgroup.mem_map_of_mem
    (QuotientGroup.mk' (UH.principalUnitSubgroup n)) hx

theorem quotientMapOfMapsFiltrationLevels_ker_eq_filtrationPreimageClass
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).ker =
      N.filtrationPreimageClassInQuotient UG UH targetLevel n := by
  exact QuotientGroup.ker_map (UH.principalUnitSubgroup n)
    (UG.principalUnitSubgroup (targetLevel n)) N.toHom (fun _ hx => hN n hx)

theorem mem_quotientMapOfMapsFiltrationLevels_ker_iff
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q : H ⧸ UH.principalUnitSubgroup n) :
    q ∈ (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).ker ↔
      q ∈ N.filtrationPreimageClassInQuotient UG UH targetLevel n := by
  rw [N.quotientMapOfMapsFiltrationLevels_ker_eq_filtrationPreimageClass
    UG UH targetLevel hN n]

theorem quotientMapOfMapsFiltrationLevels_eq_one_iff_mem_filtrationPreimageClass
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q : H ⧸ UH.principalUnitSubgroup n) :
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q = 1 ↔
      q ∈ N.filtrationPreimageClassInQuotient UG UH targetLevel n := by
  rw [← MonoidHom.mem_ker,
    N.mem_quotientMapOfMapsFiltrationLevels_ker_iff UG UH targetLevel hN n q]

theorem quotientMapOfMapsFiltrationLevels_eq_one_iff_exists_norm_mem_repr
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q : H ⧸ UH.principalUnitSubgroup n) :
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q = 1 ↔
      ∃ x : H, N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) ∧
        QuotientGroup.mk' (UH.principalUnitSubgroup n) x = q := by
  rw [N.quotientMapOfMapsFiltrationLevels_eq_one_iff_mem_filtrationPreimageClass
      UG UH targetLevel hN n q,
    N.mem_filtrationPreimageClassInQuotient_iff_exists_norm_mem
      UG UH targetLevel n q]

theorem quotientMapOfMapsFiltrationLevels_eq_iff_div_mem_filtrationPreimageClass
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q r : H ⧸ UH.principalUnitSubgroup n) :
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q =
        quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n r ↔
      q / r ∈ N.filtrationPreimageClassInQuotient UG UH targetLevel n := by
  rw [← N.quotientMapOfMapsFiltrationLevels_ker_eq_filtrationPreimageClass
      UG UH targetLevel hN n,
    MonoidHom.mem_ker, MonoidHom.map_div, div_eq_one]

theorem quotientMapOfMapsFiltrationLevels_eq_iff_exists_norm_mem_div_repr
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q r : H ⧸ UH.principalUnitSubgroup n) :
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q =
        quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n r ↔
      ∃ x : H, N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) ∧
        QuotientGroup.mk' (UH.principalUnitSubgroup n) x = q / r := by
  rw [N.quotientMapOfMapsFiltrationLevels_eq_iff_div_mem_filtrationPreimageClass
      UG UH targetLevel hN n q r,
    N.mem_filtrationPreimageClassInQuotient_iff_exists_norm_mem
      UG UH targetLevel n (q / r)]

theorem quotientMapOfMapsFiltrationLevels_eq_iff_inv_mul_mem_filtrationPreimageClass
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q r : H ⧸ UH.principalUnitSubgroup n) :
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q =
        quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n r ↔
      r⁻¹ * q ∈ N.filtrationPreimageClassInQuotient UG UH targetLevel n := by
  rw [N.quotientMapOfMapsFiltrationLevels_eq_iff_div_mem_filtrationPreimageClass
    UG UH targetLevel hN n q r]
  simpa [div_eq_mul_inv] using
    ((inferInstance :
      (N.filtrationPreimageClassInQuotient UG UH targetLevel n).Normal).mem_comm_iff
        (a := q) (b := r⁻¹))

theorem quotientMapOfMapsFiltrationLevels_eq_iff_exists_norm_mem_inv_mul_repr
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q r : H ⧸ UH.principalUnitSubgroup n) :
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q =
        quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n r ↔
      ∃ x : H, N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) ∧
        QuotientGroup.mk' (UH.principalUnitSubgroup n) x = r⁻¹ * q := by
  rw [N.quotientMapOfMapsFiltrationLevels_eq_iff_inv_mul_mem_filtrationPreimageClass
      UG UH targetLevel hN n q r,
    N.mem_filtrationPreimageClassInQuotient_iff_exists_norm_mem
      UG UH targetLevel n (r⁻¹ * q)]

theorem quotientMapOfMapsFiltrationLevels_mk_mem_filtrationPreimageClass_iff
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x : H) :
    QuotientGroup.mk' (UH.principalUnitSubgroup n) x ∈
        N.filtrationPreimageClassInQuotient UG UH targetLevel n ↔
      N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) := by
  rw [← N.quotientMapOfMapsFiltrationLevels_ker_eq_filtrationPreimageClass
    UG UH targetLevel hN n]
  change
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n
        (QuotientGroup.mk' (UH.principalUnitSubgroup n) x) = 1 ↔
      N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n)
  rw [N.quotientMapOfMapsFiltrationLevels_apply_mk' UG UH targetLevel hN n x]
  simp

theorem quotientMapOfMapsFiltrationLevels_injective_iff_filtrationPreimageClass_eq_bot
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    Function.Injective
        (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) ↔
      N.filtrationPreimageClassInQuotient UG UH targetLevel n = ⊥ := by
  rw [← N.quotientMapOfMapsFiltrationLevels_ker_eq_filtrationPreimageClass
    UG UH targetLevel hN n]
  exact (MonoidHom.ker_eq_bot_iff
    (f := quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n)).symm

theorem quotientMapOfMapsFiltrationLevels_injective_iff_forall_norm_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    Function.Injective
        (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) ↔
      ∀ x : H, N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) →
        QuotientGroup.mk' (UH.principalUnitSubgroup n) x = 1 := by
  rw [N.quotientMapOfMapsFiltrationLevels_injective_iff_filtrationPreimageClass_eq_bot
    UG UH targetLevel hN n]
  constructor
  · intro hbot x hx
    have hxmem :
        QuotientGroup.mk' (UH.principalUnitSubgroup n) x ∈
          N.filtrationPreimageClassInQuotient UG UH targetLevel n := by
      exact (N.quotientMapOfMapsFiltrationLevels_mk_mem_filtrationPreimageClass_iff
        UG UH targetLevel hN n x).2 hx
    have hxbot :
        QuotientGroup.mk' (UH.principalUnitSubgroup n) x ∈
          (⊥ : Subgroup (H ⧸ UH.principalUnitSubgroup n)) := by
      simpa [hbot] using hxmem
    simpa [Subgroup.mem_bot] using hxbot
  · intro h
    apply le_antisymm
    · intro q hq
      rw [Subgroup.mem_bot]
      rcases
        (N.mem_filtrationPreimageClassInQuotient_iff_exists_norm_mem
          UG UH targetLevel n q).1 hq with
        ⟨x, hx, hxq⟩
      rw [← hxq]
      exact h x hx
    · intro q hq
      rw [Subgroup.mem_bot] at hq
      subst q
      exact Subgroup.one_mem _

theorem quotientMapOfMapsFiltrationLevels_injective_of_forall_norm_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hKer : ∀ x : H,
      N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) →
        QuotientGroup.mk' (UH.principalUnitSubgroup n) x = 1) :
    Function.Injective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) :=
  (N.quotientMapOfMapsFiltrationLevels_injective_iff_forall_norm_mem
    UG UH targetLevel hN n).2 hKer

theorem quotientModuloFiltrationPreimageClass_mk_eq_one_iff
    (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q : H ⧸ UH.principalUnitSubgroup n) :
    QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q = 1 ↔
      q ∈ N.filtrationPreimageClassInQuotient UG UH targetLevel n := by
  simp [QuotientGroup.mk'_apply]

theorem quotientModuloFiltrationPreimageClass_mk_mk_eq_one_iff
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x : H) :
    QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n)
        (QuotientGroup.mk' (UH.principalUnitSubgroup n) x) = 1 ↔
      N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) := by
  rw [N.quotientModuloFiltrationPreimageClass_mk_eq_one_iff UG UH targetLevel n,
    N.quotientMapOfMapsFiltrationLevels_mk_mem_filtrationPreimageClass_iff
      UG UH targetLevel hN n x]

theorem quotientModuloFiltrationPreimageClass_mk_eq_iff_div_mem
    (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q r : H ⧸ UH.principalUnitSubgroup n) :
    QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q =
      QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n) r ↔
      q / r ∈ N.filtrationPreimageClassInQuotient UG UH targetLevel n := by
  simpa [QuotientGroup.mk'_apply] using
    (QuotientGroup.eq_iff_div_mem
      (N := N.filtrationPreimageClassInQuotient UG UH targetLevel n)
      (x := q) (y := r))

theorem quotientModuloFiltrationPreimageClass_mk_mk_eq_iff
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x y : H) :
    QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n)
        (QuotientGroup.mk' (UH.principalUnitSubgroup n) x) =
      QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n)
        (QuotientGroup.mk' (UH.principalUnitSubgroup n) y) ↔
      N.toHom (x / y) ∈ UG.principalUnitSubgroup (targetLevel n) := by
  rw [N.quotientModuloFiltrationPreimageClass_mk_eq_iff_div_mem
    UG UH targetLevel n]
  rw [← (QuotientGroup.mk' (UH.principalUnitSubgroup n)).map_div x y,
    N.quotientMapOfMapsFiltrationLevels_mk_mem_filtrationPreimageClass_iff
      UG UH targetLevel hN n (x / y)]

theorem quotientModuloFiltrationPreimageClass_mk_mk_eq_iff_inv_mul
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x y : H) :
    QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n)
        (QuotientGroup.mk' (UH.principalUnitSubgroup n) x) =
      QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n)
        (QuotientGroup.mk' (UH.principalUnitSubgroup n) y) ↔
      N.toHom (y⁻¹ * x) ∈ UG.principalUnitSubgroup (targetLevel n) := by
  rw [N.quotientModuloFiltrationPreimageClass_mk_mk_eq_iff
    UG UH targetLevel hN n x y,
    N.toHom.map_div,
    UG.principalUnitSubgroup_div_mem_iff_inv_mul_mem (targetLevel n)
      (N.toHom x) (N.toHom y)]
  simp [N.toHom.map_mul, N.toHom.map_inv]

noncomputable def quotientModuloFiltrationPreimageClassEquivRange
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    (H ⧸ UH.principalUnitSubgroup n) ⧸
        N.filtrationPreimageClassInQuotient UG UH targetLevel n ≃*
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).range :=
  (QuotientGroup.quotientMulEquivOfEq
      (N.quotientMapOfMapsFiltrationLevels_ker_eq_filtrationPreimageClass
        UG UH targetLevel hN n).symm).trans
    (QuotientGroup.quotientKerEquivRange
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n))

@[simp] theorem quotientModuloFiltrationPreimageClassEquivRange_mk
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q : H ⧸ UH.principalUnitSubgroup n) :
    N.quotientModuloFiltrationPreimageClassEquivRange
        UG UH targetLevel hN n
        (QuotientGroup.mk'
          (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q) =
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).rangeRestrict q :=
  rfl

@[simp] theorem quotientModuloFiltrationPreimageClassEquivRange_mk_mk
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x : H) :
    N.quotientModuloFiltrationPreimageClassEquivRange
        UG UH targetLevel hN n
        (QuotientGroup.mk'
          (N.filtrationPreimageClassInQuotient UG UH targetLevel n)
          (QuotientGroup.mk' (UH.principalUnitSubgroup n) x)) =
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).rangeRestrict
        (QuotientGroup.mk' (UH.principalUnitSubgroup n) x) :=
  rfl

@[simp] theorem coe_quotientModuloFiltrationPreimageClassEquivRange_mk
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q : H ⧸ UH.principalUnitSubgroup n) :
    ((N.quotientModuloFiltrationPreimageClassEquivRange
        UG UH targetLevel hN n
        (QuotientGroup.mk'
          (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q) :
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).range) :
        G ⧸ UG.principalUnitSubgroup (targetLevel n)) =
      quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q := by
  rw [N.quotientModuloFiltrationPreimageClassEquivRange_mk
    UG UH targetLevel hN n q]
  rfl

@[simp] theorem coe_quotientModuloFiltrationPreimageClassEquivRange_mk_mk
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x : H) :
    ((N.quotientModuloFiltrationPreimageClassEquivRange
        UG UH targetLevel hN n
        (QuotientGroup.mk'
          (N.filtrationPreimageClassInQuotient UG UH targetLevel n)
          (QuotientGroup.mk' (UH.principalUnitSubgroup n) x)) :
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).range) :
        G ⧸ UG.principalUnitSubgroup (targetLevel n)) =
      QuotientGroup.mk' (UG.principalUnitSubgroup (targetLevel n))
        (N.toHom x) := by
  rw [N.coe_quotientModuloFiltrationPreimageClassEquivRange_mk
    UG UH targetLevel hN n
    (QuotientGroup.mk' (UH.principalUnitSubgroup n) x),
    N.quotientMapOfMapsFiltrationLevels_apply_mk' UG UH targetLevel hN n x]

@[simp] theorem quotientModuloFiltrationPreimageClassEquivRange_symm_rangeRestrict
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q : H ⧸ UH.principalUnitSubgroup n) :
    (N.quotientModuloFiltrationPreimageClassEquivRange
        UG UH targetLevel hN n).symm
        ((quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).rangeRestrict q) =
      QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q := by
  apply (N.quotientModuloFiltrationPreimageClassEquivRange
    UG UH targetLevel hN n).injective
  calc
    N.quotientModuloFiltrationPreimageClassEquivRange
        UG UH targetLevel hN n
        ((N.quotientModuloFiltrationPreimageClassEquivRange
          UG UH targetLevel hN n).symm
          ((quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).rangeRestrict q)) =
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).rangeRestrict q := by
        exact
          (N.quotientModuloFiltrationPreimageClassEquivRange
            UG UH targetLevel hN n).apply_symm_apply _
    _ =
      N.quotientModuloFiltrationPreimageClassEquivRange
        UG UH targetLevel hN n
        (QuotientGroup.mk'
          (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q) := by
        rw [N.quotientModuloFiltrationPreimageClassEquivRange_mk
          UG UH targetLevel hN n q]

@[simp] theorem quotientModuloFiltrationPreimageClassEquivRange_symm_rangeRestrict_mk
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x : H) :
    (N.quotientModuloFiltrationPreimageClassEquivRange
        UG UH targetLevel hN n).symm
        ((quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).rangeRestrict
          (QuotientGroup.mk' (UH.principalUnitSubgroup n) x)) =
      QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n)
        (QuotientGroup.mk' (UH.principalUnitSubgroup n) x) := by
  rw [N.quotientModuloFiltrationPreimageClassEquivRange_symm_rangeRestrict
    UG UH targetLevel hN n]

noncomputable def quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hSurj : Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n)) :
    (H ⧸ UH.principalUnitSubgroup n) ⧸
        N.filtrationPreimageClassInQuotient UG UH targetLevel n ≃*
      G ⧸ UG.principalUnitSubgroup (targetLevel n) :=
  (QuotientGroup.quotientMulEquivOfEq
      (N.quotientMapOfMapsFiltrationLevels_ker_eq_filtrationPreimageClass
        UG UH targetLevel hN n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (φ := quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) hSurj)

@[simp] theorem quotientModuloFiltrationPreimageClassEquivTargetOfSurjective_mk
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hSurj : Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n))
    (q : H ⧸ UH.principalUnitSubgroup n) :
    N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
        UG UH targetLevel hN n hSurj
        (QuotientGroup.mk'
          (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q) =
      quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q := by
  change QuotientGroup.kerLift
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n)
      ((QuotientGroup.quotientMulEquivOfEq
        (N.quotientMapOfMapsFiltrationLevels_ker_eq_filtrationPreimageClass
          UG UH targetLevel hN n).symm) (QuotientGroup.mk q)) =
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q
  rw [QuotientGroup.quotientMulEquivOfEq_mk]
  exact QuotientGroup.kerLift_mk
    (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) q

@[simp] theorem quotientModuloFiltrationPreimageClassEquivTargetOfSurjective_mk_mk
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hSurj : Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n)) (x : H) :
    N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
        UG UH targetLevel hN n hSurj
        (QuotientGroup.mk'
          (N.filtrationPreimageClassInQuotient UG UH targetLevel n)
          (QuotientGroup.mk' (UH.principalUnitSubgroup n) x)) =
      QuotientGroup.mk' (UG.principalUnitSubgroup (targetLevel n))
        (N.toHom x) := by
  rw [N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective_mk
    UG UH targetLevel hN n hSurj,
    N.quotientMapOfMapsFiltrationLevels_apply_mk' UG UH targetLevel hN n x]

theorem coe_quotientModuloFiltrationPreimageClassEquivRange_eq_targetOfSurjective
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hSurj : Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n))
    (z : (H ⧸ UH.principalUnitSubgroup n) ⧸
        N.filtrationPreimageClassInQuotient UG UH targetLevel n) :
    ((N.quotientModuloFiltrationPreimageClassEquivRange
        UG UH targetLevel hN n z :
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).range) :
        G ⧸ UG.principalUnitSubgroup (targetLevel n)) =
      N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
        UG UH targetLevel hN n hSurj z := by
  refine QuotientGroup.induction_on z ?_
  intro q
  change
    ((N.quotientModuloFiltrationPreimageClassEquivRange
        UG UH targetLevel hN n
        (QuotientGroup.mk'
          (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q) :
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).range) :
        G ⧸ UG.principalUnitSubgroup (targetLevel n)) =
      N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
        UG UH targetLevel hN n hSurj
        (QuotientGroup.mk'
          (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q)
  rw [N.coe_quotientModuloFiltrationPreimageClassEquivRange_mk
    UG UH targetLevel hN n q,
    N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective_mk
      UG UH targetLevel hN n hSurj q]

@[simp] theorem quotientModuloFiltrationPreimageClassEquivTargetOfSurjective_symm_map
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hSurj : Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n))
    (q : H ⧸ UH.principalUnitSubgroup n) :
    (N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
        UG UH targetLevel hN n hSurj).symm
        (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q) =
      QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q := by
  apply (N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
    UG UH targetLevel hN n hSurj).injective
  calc
    N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
        UG UH targetLevel hN n hSurj
        ((N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
          UG UH targetLevel hN n hSurj).symm
          (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q)) =
      quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q := by
        exact
          (N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
            UG UH targetLevel hN n hSurj).apply_symm_apply _
    _ =
      N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
        UG UH targetLevel hN n hSurj
        (QuotientGroup.mk'
          (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q) := by
        rw [N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective_mk
          UG UH targetLevel hN n hSurj q]

@[simp] theorem quotientModuloFiltrationPreimageClassEquivTargetOfSurjective_symm_mk
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hSurj : Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n)) (x : H) :
    (N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
        UG UH targetLevel hN n hSurj).symm
        (QuotientGroup.mk' (UG.principalUnitSubgroup (targetLevel n))
          (N.toHom x)) =
      QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n)
        (QuotientGroup.mk' (UH.principalUnitSubgroup n) x) := by
  rw [← N.quotientMapOfMapsFiltrationLevels_apply_mk'
    UG UH targetLevel hN n x,
    N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective_symm_map
      UG UH targetLevel hN n hSurj]

theorem quotientMapOfMapsFiltrationLevels_mk_eq_one_iff
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x : H) :
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n
        (QuotientGroup.mk x) = 1 ↔
      N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) := by
  rw [quotientMapOfMapsFiltrationLevels_apply_mk]
  simp

theorem quotientMapOfMapsFiltrationLevels_mk_eq_iff
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x y : H) :
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n
        (QuotientGroup.mk x) =
      quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n
        (QuotientGroup.mk y) ↔
      N.toHom (x / y) ∈ UG.principalUnitSubgroup (targetLevel n) := by
  rw [quotientMapOfMapsFiltrationLevels_apply_mk,
    quotientMapOfMapsFiltrationLevels_apply_mk]
  simpa [N.toHom.map_div] using
    (QuotientGroup.eq_iff_div_mem
      (N := UG.principalUnitSubgroup (targetLevel n))
      (x := N.toHom x) (y := N.toHom y))

theorem quotientMapOfMapsFiltrationLevels_mk_eq_iff_inv_mul
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x y : H) :
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n
        (QuotientGroup.mk x) =
      quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n
        (QuotientGroup.mk y) ↔
      N.toHom (y⁻¹ * x) ∈ UG.principalUnitSubgroup (targetLevel n) := by
  rw [quotientMapOfMapsFiltrationLevels_mk_eq_iff N UG UH targetLevel hN n x y,
    N.toHom.map_div,
    UG.principalUnitSubgroup_div_mem_iff_inv_mul_mem (targetLevel n)
      (N.toHom x) (N.toHom y)]
  simp [N.toHom.map_mul, N.toHom.map_inv]

theorem quotientMapOfMapsFiltrationLevels_surjective_iff_exists_div_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) ↔
      ∀ g : G, ∃ x : H,
        N.toHom x / g ∈ UG.principalUnitSubgroup (targetLevel n) := by
  constructor
  · intro hsurj g
    rcases hsurj (QuotientGroup.mk g) with ⟨q, hq⟩
    revert hq
    refine QuotientGroup.induction_on q ?_
    intro x hq
    rw [quotientMapOfMapsFiltrationLevels_apply_mk] at hq
    exact ⟨x,
      (QuotientGroup.eq_iff_div_mem
        (N := UG.principalUnitSubgroup (targetLevel n))
        (x := N.toHom x) (y := g)).1 hq⟩
  · intro h gq
    refine QuotientGroup.induction_on gq ?_
    intro g
    rcases h g with ⟨x, hx⟩
    refine ⟨QuotientGroup.mk x, ?_⟩
    rw [quotientMapOfMapsFiltrationLevels_apply_mk]
    exact
      (QuotientGroup.eq_iff_div_mem
        (N := UG.principalUnitSubgroup (targetLevel n))
        (x := N.toHom x) (y := g)).2 hx

theorem quotientMapOfMapsFiltrationLevels_surjective_of_exists_div_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hLift : ∀ g : G, ∃ x : H,
      N.toHom x / g ∈ UG.principalUnitSubgroup (targetLevel n)) :
    Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) :=
  (N.quotientMapOfMapsFiltrationLevels_surjective_iff_exists_div_mem
    UG UH targetLevel hN n).2 hLift

theorem quotientMapOfMapsFiltrationLevels_range_eq_top_iff_exists_div_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).range = ⊤ ↔
      ∀ g : G, ∃ x : H,
        N.toHom x / g ∈ UG.principalUnitSubgroup (targetLevel n) := by
  rw [MonoidHom.range_eq_top,
    N.quotientMapOfMapsFiltrationLevels_surjective_iff_exists_div_mem
      UG UH targetLevel hN n]

theorem quotientMapOfMapsFiltrationLevels_surjective_iff_exists_inv_mul_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) ↔
      ∀ g : G, ∃ x : H,
        g⁻¹ * N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) := by
  rw [N.quotientMapOfMapsFiltrationLevels_surjective_iff_exists_div_mem
    UG UH targetLevel hN n]
  constructor
  · intro h g
    rcases h g with ⟨x, hx⟩
    exact ⟨x,
      (UG.principalUnitSubgroup_div_mem_iff_inv_mul_mem (targetLevel n)
        (N.toHom x) g).1 hx⟩
  · intro h g
    rcases h g with ⟨x, hx⟩
    exact ⟨x,
      (UG.principalUnitSubgroup_inv_mul_mem_iff_div_mem (targetLevel n)
        (N.toHom x) g).1 hx⟩

theorem quotientMapOfMapsFiltrationLevels_surjective_of_exists_inv_mul_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hLift : ∀ g : G, ∃ x : H,
      g⁻¹ * N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n)) :
    Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) :=
  (N.quotientMapOfMapsFiltrationLevels_surjective_iff_exists_inv_mul_mem
    UG UH targetLevel hN n).2 hLift

theorem quotientMapOfMapsFiltrationLevels_comp_targetLevelChange
    {targetLevel' : ℕ → ℕ}
    (hN : MapsFiltrationLevels N UG UH targetLevel)
    (hle : ∀ n, targetLevel' n ≤ targetLevel n) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    [(UG.principalUnitSubgroup (targetLevel' n)).Normal] :
    (UG.quotient_principalUnitSubgroup_mapOfLe (hle n)).comp
        (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) =
      quotientMapOfMapsFiltrationLevels N UG UH targetLevel'
        (N.mapsFiltrationLevels_of_le UG UH targetLevel hN hle) n := by
  apply MonoidHom.ext
  intro q
  refine QuotientGroup.induction_on q ?_
  intro x
  simp [quotientMapOfMapsFiltrationLevels_apply_mk]

theorem quotientMapOfMapsFiltrationLevels_sourceLevelChange
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UH.principalUnitSubgroup m).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    [(UG.principalUnitSubgroup (targetLevel m)).Normal] :
    (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN m).comp
        (UH.quotient_principalUnitSubgroup_mapOfLe hmn) =
      (UG.quotient_principalUnitSubgroup_mapOfLe htarget).comp
        (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) := by
  apply MonoidHom.ext
  intro q
  refine QuotientGroup.induction_on q ?_
  intro x
  simp [quotientMapOfMapsFiltrationLevels_apply_mk]

theorem quotientMapOfMapsFiltrationLevels_surjective_of_targetLevelChange
    {targetLevel' : ℕ → ℕ}
    (hN : MapsFiltrationLevels N UG UH targetLevel)
    (hle : ∀ n, targetLevel' n ≤ targetLevel n) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    [(UG.principalUnitSubgroup (targetLevel' n)).Normal]
    (hSurj : Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n)) :
    Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel'
        (N.mapsFiltrationLevels_of_le UG UH targetLevel hN hle) n) := by
  intro z
  rcases UG.quotient_principalUnitSubgroup_mapOfLe_surjective (hle n) z with
    ⟨y, hy⟩
  rcases hSurj y with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  rw [← N.quotientMapOfMapsFiltrationLevels_comp_targetLevelChange
    UG UH targetLevel hN hle n]
  simp [MonoidHom.comp_apply, hx, hy]

theorem quotientMapOfMapsFiltrationLevels_range_eq_top_of_targetLevelChange
    {targetLevel' : ℕ → ℕ}
    (hN : MapsFiltrationLevels N UG UH targetLevel)
    (hle : ∀ n, targetLevel' n ≤ targetLevel n) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    [(UG.principalUnitSubgroup (targetLevel' n)).Normal]
    (hRange :
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).range =
        ⊤) :
    (quotientMapOfMapsFiltrationLevels N UG UH targetLevel'
      (N.mapsFiltrationLevels_of_le UG UH targetLevel hN hle) n).range =
        ⊤ := by
  rw [MonoidHom.range_eq_top] at hRange ⊢
  exact N.quotientMapOfMapsFiltrationLevels_surjective_of_targetLevelChange
    UG UH targetLevel hN hle n hRange

theorem quotientMapOfMapsFiltrationLevels_surjective_of_sourceLevelChange
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UH.principalUnitSubgroup m).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    [(UG.principalUnitSubgroup (targetLevel m)).Normal]
    (hSurj : Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n)) :
    Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN m) := by
  intro z
  rcases UG.quotient_principalUnitSubgroup_mapOfLe_surjective htarget z with
    ⟨y, hy⟩
  rcases hSurj y with ⟨x, hx⟩
  refine ⟨UH.quotient_principalUnitSubgroup_mapOfLe hmn x, ?_⟩
  change
    ((quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN m).comp
        (UH.quotient_principalUnitSubgroup_mapOfLe hmn)) x = z
  rw [N.quotientMapOfMapsFiltrationLevels_sourceLevelChange
    UG UH targetLevel hN hmn htarget]
  simp [MonoidHom.comp_apply, hx, hy]

def principalUnitSubquotientMapOfMapsFiltrationLevels
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (_hmn : m ≤ n) (_htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    UH.principalUnitSubquotient m n →*
      UG.principalUnitSubquotient (targetLevel m) (targetLevel n) :=
  UH.principalUnitSubquotientLift m n
    ((UG.principalUnitSubquotientMk (targetLevel m) (targetLevel n)).comp
      (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN m))
    (by
      intro x hx
      change UG.principalUnitSubquotientMk (targetLevel m) (targetLevel n)
          (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN m x) = 1
      rw [UG.principalUnitSubquotient_mk_eq_one_iff]
      exact hN n hx)

@[simp] theorem principalUnitSubquotientMapOfMapsFiltrationLevels_apply_mk
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (x : UH.principalUnitSubgroup m) :
    N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget
        (UH.principalUnitSubquotientMk m n x) =
      UG.principalUnitSubquotientMk (targetLevel m) (targetLevel n)
        (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN m x) :=
  rfl

@[simp] theorem coe_principalUnitSubquotientEquivClassInQuotient_map
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (z : UH.principalUnitSubquotient m n) :
    ((UG.principalUnitSubquotientEquivClassInQuotientOfLe htarget
        (N.principalUnitSubquotientMapOfMapsFiltrationLevels
          UG UH targetLevel hN hmn htarget z) :
      UG.principalUnitSubgroupClassInQuotient (targetLevel m)
        (targetLevel n)) :
      G ⧸ UG.principalUnitSubgroup (targetLevel n)) =
      quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n
        ((UH.principalUnitSubquotientEquivClassInQuotientOfLe hmn z :
          UH.principalUnitSubgroupClassInQuotient m n) :
          H ⧸ UH.principalUnitSubgroup n) := by
  refine
    AntitoneSubgroupFiltration.principalUnitSubquotient.inductionOn
      UH m n
        (motive := fun z' ↦
          ((UG.principalUnitSubquotientEquivClassInQuotientOfLe htarget
              (N.principalUnitSubquotientMapOfMapsFiltrationLevels
                UG UH targetLevel hN hmn htarget z') :
            UG.principalUnitSubgroupClassInQuotient (targetLevel m)
              (targetLevel n)) :
            G ⧸ UG.principalUnitSubgroup (targetLevel n)) =
          quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n
            ((UH.principalUnitSubquotientEquivClassInQuotientOfLe hmn z' :
              UH.principalUnitSubgroupClassInQuotient m n) :
              H ⧸ UH.principalUnitSubgroup n)) z ?_
  intro x
  simp

def principalUnitGradedPieceMapOfMapsFiltrationLevels
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    (htarget : targetLevel n ≤ targetLevel (n + 1))
    [(UH.principalUnitSubgroup (n + 1)).Normal]
    [(UG.principalUnitSubgroup (targetLevel (n + 1))).Normal] :
    UH.principalUnitGradedPiece n →*
      UG.principalUnitSubquotient (targetLevel n) (targetLevel (n + 1)) :=
  (N.principalUnitSubquotientMapOfMapsFiltrationLevels
    UG UH targetLevel hN (Nat.le_succ n) htarget).comp
      (UH.principalUnitGradedPieceEquivSubquotient n).toMonoidHom

@[simp] theorem principalUnitGradedPieceMapOfMapsFiltrationLevels_apply_mk
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    (htarget : targetLevel n ≤ targetLevel (n + 1))
    [(UH.principalUnitSubgroup (n + 1)).Normal]
    [(UG.principalUnitSubgroup (targetLevel (n + 1))).Normal]
    (x : UH.principalUnitSubgroup n) :
    N.principalUnitGradedPieceMapOfMapsFiltrationLevels
        UG UH targetLevel hN n htarget
        (UH.principalUnitGradedPieceMk n x) =
      UG.principalUnitSubquotientMk (targetLevel n) (targetLevel (n + 1))
        (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN n x) :=
  rfl

theorem principalUnitSubquotientMapOfMapsFiltrationLevels_mk_eq_one_iff
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (x : UH.principalUnitSubgroup m) :
    N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget
        (UH.principalUnitSubquotientMk m n x) = 1 ↔
      N.toHom (x : H) ∈ UG.principalUnitSubgroup (targetLevel n) := by
  rw [N.principalUnitSubquotientMapOfMapsFiltrationLevels_apply_mk
    UG UH targetLevel hN hmn htarget x]
  simpa [mapLevelOfMapsFiltrationLevels_apply] using
    UG.principalUnitSubquotient_mk_eq_one_iff
      (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN m x)

theorem principalUnitSubquotientMapOfMapsFiltrationLevels_mk_eq_iff_div_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (x y : UH.principalUnitSubgroup m) :
    N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget
        (UH.principalUnitSubquotientMk m n x) =
      N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget
        (UH.principalUnitSubquotientMk m n y) ↔
      N.toHom ((x / y : UH.principalUnitSubgroup m) : H) ∈
        UG.principalUnitSubgroup (targetLevel n) := by
  rw [N.principalUnitSubquotientMapOfMapsFiltrationLevels_apply_mk
      UG UH targetLevel hN hmn htarget x,
    N.principalUnitSubquotientMapOfMapsFiltrationLevels_apply_mk
      UG UH targetLevel hN hmn htarget y]
  simpa [mapLevelOfMapsFiltrationLevels_apply, N.toHom.map_div] using
    UG.principalUnitSubquotient_mk_eq_iff_div_mem
      (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN m x)
      (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN m y)

theorem principalUnitSubquotientMapOfMapsFiltrationLevels_mk_eq_iff_inv_mul_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (x y : UH.principalUnitSubgroup m) :
    N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget
        (UH.principalUnitSubquotientMk m n x) =
      N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget
        (UH.principalUnitSubquotientMk m n y) ↔
      N.toHom ((y⁻¹ * x : UH.principalUnitSubgroup m) : H) ∈
        UG.principalUnitSubgroup (targetLevel n) := by
  rw [N.principalUnitSubquotientMapOfMapsFiltrationLevels_mk_eq_iff_div_mem
      UG UH targetLevel hN hmn htarget x y]
  simpa [N.toHom.map_div, N.toHom.map_mul, N.toHom.map_inv] using
    UG.principalUnitSubgroup_div_mem_iff_inv_mul_mem (targetLevel n)
      (N.toHom (x : H)) (N.toHom (y : H))

theorem principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_iff_exists_div_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    Function.Surjective
        (N.principalUnitSubquotientMapOfMapsFiltrationLevels
          UG UH targetLevel hN hmn htarget) ↔
      ∀ y : UG.principalUnitSubgroup (targetLevel m),
        ∃ x : UH.principalUnitSubgroup m,
          N.toHom (x : H) / (y : G) ∈
            UG.principalUnitSubgroup (targetLevel n) := by
  constructor
  · intro hsurj y
    rcases hsurj
        (UG.principalUnitSubquotientMk (targetLevel m) (targetLevel n) y) with
      ⟨z, hz⟩
    revert hz
    refine
      AntitoneSubgroupFiltration.principalUnitSubquotient.inductionOn
        UH m n
          (motive := fun z' ↦
            N.principalUnitSubquotientMapOfMapsFiltrationLevels
                UG UH targetLevel hN hmn htarget z' =
              UG.principalUnitSubquotientMk
                (targetLevel m) (targetLevel n) y →
            ∃ x : UH.principalUnitSubgroup m,
              N.toHom (x : H) / (y : G) ∈
                UG.principalUnitSubgroup (targetLevel n)) z ?_
    intro x hx
    rw [N.principalUnitSubquotientMapOfMapsFiltrationLevels_apply_mk
      UG UH targetLevel hN hmn htarget x] at hx
    exact ⟨x, by
      simpa [mapLevelOfMapsFiltrationLevels_apply] using
        (UG.principalUnitSubquotient_mk_eq_iff_div_mem
          (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN m x) y).1 hx⟩
  · intro h q
    refine
      AntitoneSubgroupFiltration.principalUnitSubquotient.inductionOn
        UG (targetLevel m) (targetLevel n)
          (motive := fun q' ↦
            ∃ a,
              N.principalUnitSubquotientMapOfMapsFiltrationLevels
                UG UH targetLevel hN hmn htarget a = q') q ?_
    intro y
    rcases h y with ⟨x, hx⟩
    refine ⟨UH.principalUnitSubquotientMk m n x, ?_⟩
    rw [N.principalUnitSubquotientMapOfMapsFiltrationLevels_apply_mk
      UG UH targetLevel hN hmn htarget x]
    exact
      (UG.principalUnitSubquotient_mk_eq_iff_div_mem
        (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN m x) y).2
        (by simpa [mapLevelOfMapsFiltrationLevels_apply] using hx)

theorem principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_of_exists_div_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hLift : ∀ y : UG.principalUnitSubgroup (targetLevel m),
      ∃ x : UH.principalUnitSubgroup m,
        N.toHom (x : H) / (y : G) ∈
          UG.principalUnitSubgroup (targetLevel n)) :
    Function.Surjective
      (N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget) :=
  (N.principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_iff_exists_div_mem
    UG UH targetLevel hN hmn htarget).2 hLift

theorem principalUnitSubquotientMapOfMapsFiltrationLevels_range_eq_top_iff_exists_div_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    (N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget).range = ⊤ ↔
      ∀ y : UG.principalUnitSubgroup (targetLevel m),
        ∃ x : UH.principalUnitSubgroup m,
          N.toHom (x : H) / (y : G) ∈
            UG.principalUnitSubgroup (targetLevel n) := by
  rw [MonoidHom.range_eq_top,
    N.principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_iff_exists_div_mem
      UG UH targetLevel hN hmn htarget]

theorem principalUnitSubquotientMapOfMapsFiltrationLevels_range_eq_top_of_exists_div_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hLift : ∀ y : UG.principalUnitSubgroup (targetLevel m),
      ∃ x : UH.principalUnitSubgroup m,
        N.toHom (x : H) / (y : G) ∈
          UG.principalUnitSubgroup (targetLevel n)) :
    (N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget).range = ⊤ :=
  (N.principalUnitSubquotientMapOfMapsFiltrationLevels_range_eq_top_iff_exists_div_mem
    UG UH targetLevel hN hmn htarget).2 hLift

theorem principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_iff_exists_inv_mul_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    Function.Surjective
        (N.principalUnitSubquotientMapOfMapsFiltrationLevels
          UG UH targetLevel hN hmn htarget) ↔
      ∀ y : UG.principalUnitSubgroup (targetLevel m),
        ∃ x : UH.principalUnitSubgroup m,
          (y : G)⁻¹ * N.toHom (x : H) ∈
            UG.principalUnitSubgroup (targetLevel n) := by
  rw [N.principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_iff_exists_div_mem
    UG UH targetLevel hN hmn htarget]
  constructor
  · intro h y
    rcases h y with ⟨x, hx⟩
    exact ⟨x,
      (UG.principalUnitSubgroup_div_mem_iff_inv_mul_mem (targetLevel n)
        (N.toHom (x : H)) (y : G)).1 hx⟩
  · intro h y
    rcases h y with ⟨x, hx⟩
    exact ⟨x,
      (UG.principalUnitSubgroup_inv_mul_mem_iff_div_mem (targetLevel n)
        (N.toHom (x : H)) (y : G)).1 hx⟩

theorem principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_of_exists_inv_mul_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hLift : ∀ y : UG.principalUnitSubgroup (targetLevel m),
      ∃ x : UH.principalUnitSubgroup m,
        (y : G)⁻¹ * N.toHom (x : H) ∈
          UG.principalUnitSubgroup (targetLevel n)) :
    Function.Surjective
      (N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget) :=
  (N.principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_iff_exists_inv_mul_mem
    UG UH targetLevel hN hmn htarget).2 hLift

theorem principalUnitSubquotientMapOfMapsFiltrationLevels_range_eq_top_iff_exists_inv_mul_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    (N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget).range = ⊤ ↔
      ∀ y : UG.principalUnitSubgroup (targetLevel m),
        ∃ x : UH.principalUnitSubgroup m,
          (y : G)⁻¹ * N.toHom (x : H) ∈
            UG.principalUnitSubgroup (targetLevel n) := by
  rw [MonoidHom.range_eq_top,
    N.principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_iff_exists_inv_mul_mem
      UG UH targetLevel hN hmn htarget]

theorem principalUnitSubquotientMapOfMapsFiltrationLevels_range_eq_top_of_exists_inv_mul_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hLift : ∀ y : UG.principalUnitSubgroup (targetLevel m),
      ∃ x : UH.principalUnitSubgroup m,
        (y : G)⁻¹ * N.toHom (x : H) ∈
          UG.principalUnitSubgroup (targetLevel n)) :
    (N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget).range = ⊤ :=
  (N.principalUnitSubquotientMapOfMapsFiltrationLevels_range_eq_top_iff_exists_inv_mul_mem
    UG UH targetLevel hN hmn htarget).2 hLift

theorem principalUnitGradedPieceMapOfMapsFiltrationLevels_mk_eq_one_iff
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    (htarget : targetLevel n ≤ targetLevel (n + 1))
    [(UH.principalUnitSubgroup (n + 1)).Normal]
    [(UG.principalUnitSubgroup (targetLevel (n + 1))).Normal]
    (x : UH.principalUnitSubgroup n) :
    N.principalUnitGradedPieceMapOfMapsFiltrationLevels
        UG UH targetLevel hN n htarget
        (UH.principalUnitGradedPieceMk n x) = 1 ↔
      N.toHom (x : H) ∈ UG.principalUnitSubgroup (targetLevel (n + 1)) :=
  N.principalUnitSubquotientMapOfMapsFiltrationLevels_mk_eq_one_iff
    UG UH targetLevel hN (Nat.le_succ n) htarget x

theorem principalUnitGradedPieceMapOfMapsFiltrationLevels_mk_eq_iff_div_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    (htarget : targetLevel n ≤ targetLevel (n + 1))
    [(UH.principalUnitSubgroup (n + 1)).Normal]
    [(UG.principalUnitSubgroup (targetLevel (n + 1))).Normal]
    (x y : UH.principalUnitSubgroup n) :
    N.principalUnitGradedPieceMapOfMapsFiltrationLevels
        UG UH targetLevel hN n htarget
        (UH.principalUnitGradedPieceMk n x) =
      N.principalUnitGradedPieceMapOfMapsFiltrationLevels
        UG UH targetLevel hN n htarget
        (UH.principalUnitGradedPieceMk n y) ↔
      N.toHom ((x / y : UH.principalUnitSubgroup n) : H) ∈
        UG.principalUnitSubgroup (targetLevel (n + 1)) :=
  N.principalUnitSubquotientMapOfMapsFiltrationLevels_mk_eq_iff_div_mem
    UG UH targetLevel hN (Nat.le_succ n) htarget x y

theorem principalUnitGradedPieceMapOfMapsFiltrationLevels_mk_eq_iff_inv_mul_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    (htarget : targetLevel n ≤ targetLevel (n + 1))
    [(UH.principalUnitSubgroup (n + 1)).Normal]
    [(UG.principalUnitSubgroup (targetLevel (n + 1))).Normal]
    (x y : UH.principalUnitSubgroup n) :
    N.principalUnitGradedPieceMapOfMapsFiltrationLevels
        UG UH targetLevel hN n htarget
        (UH.principalUnitGradedPieceMk n x) =
      N.principalUnitGradedPieceMapOfMapsFiltrationLevels
        UG UH targetLevel hN n htarget
        (UH.principalUnitGradedPieceMk n y) ↔
      N.toHom ((y⁻¹ * x : UH.principalUnitSubgroup n) : H) ∈
        UG.principalUnitSubgroup (targetLevel (n + 1)) :=
  N.principalUnitSubquotientMapOfMapsFiltrationLevels_mk_eq_iff_inv_mul_mem
    UG UH targetLevel hN (Nat.le_succ n) htarget x y

theorem principalUnitGradedPieceMapOfMapsFiltrationLevels_surjective_iff_exists_div_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    (htarget : targetLevel n ≤ targetLevel (n + 1))
    [(UH.principalUnitSubgroup (n + 1)).Normal]
    [(UG.principalUnitSubgroup (targetLevel (n + 1))).Normal] :
    Function.Surjective
        (N.principalUnitGradedPieceMapOfMapsFiltrationLevels
          UG UH targetLevel hN n htarget) ↔
      ∀ y : UG.principalUnitSubgroup (targetLevel n),
        ∃ x : UH.principalUnitSubgroup n,
          N.toHom (x : H) / (y : G) ∈
            UG.principalUnitSubgroup (targetLevel (n + 1)) :=
  N.principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_iff_exists_div_mem
    UG UH targetLevel hN (Nat.le_succ n) htarget

theorem principalUnitGradedPieceMapOfMapsFiltrationLevels_surjective_iff_exists_inv_mul_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    (htarget : targetLevel n ≤ targetLevel (n + 1))
    [(UH.principalUnitSubgroup (n + 1)).Normal]
    [(UG.principalUnitSubgroup (targetLevel (n + 1))).Normal] :
    Function.Surjective
        (N.principalUnitGradedPieceMapOfMapsFiltrationLevels
          UG UH targetLevel hN n htarget) ↔
      ∀ y : UG.principalUnitSubgroup (targetLevel n),
        ∃ x : UH.principalUnitSubgroup n,
          (y : G)⁻¹ * N.toHom (x : H) ∈
            UG.principalUnitSubgroup (targetLevel (n + 1)) :=
  N.principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_iff_exists_inv_mul_mem
    UG UH targetLevel hN (Nat.le_succ n) htarget

theorem principalUnitGradedPieceMapOfMapsFiltrationLevels_range_eq_top_iff_exists_div_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    (htarget : targetLevel n ≤ targetLevel (n + 1))
    [(UH.principalUnitSubgroup (n + 1)).Normal]
    [(UG.principalUnitSubgroup (targetLevel (n + 1))).Normal] :
    (N.principalUnitGradedPieceMapOfMapsFiltrationLevels
        UG UH targetLevel hN n htarget).range = ⊤ ↔
      ∀ y : UG.principalUnitSubgroup (targetLevel n),
        ∃ x : UH.principalUnitSubgroup n,
          N.toHom (x : H) / (y : G) ∈
            UG.principalUnitSubgroup (targetLevel (n + 1)) :=
  N.principalUnitSubquotientMapOfMapsFiltrationLevels_range_eq_top_iff_exists_div_mem
    UG UH targetLevel hN (Nat.le_succ n) htarget

theorem principalUnitGradedPieceMapOfMapsFiltrationLevels_range_eq_top_iff_exists_inv_mul_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    (htarget : targetLevel n ≤ targetLevel (n + 1))
    [(UH.principalUnitSubgroup (n + 1)).Normal]
    [(UG.principalUnitSubgroup (targetLevel (n + 1))).Normal] :
    (N.principalUnitGradedPieceMapOfMapsFiltrationLevels
        UG UH targetLevel hN n htarget).range = ⊤ ↔
      ∀ y : UG.principalUnitSubgroup (targetLevel n),
        ∃ x : UH.principalUnitSubgroup n,
          (y : G)⁻¹ * N.toHom (x : H) ∈
            UG.principalUnitSubgroup (targetLevel (n + 1)) :=
  N.principalUnitSubquotientMapOfMapsFiltrationLevels_range_eq_top_iff_exists_inv_mul_mem
    UG UH targetLevel hN (Nat.le_succ n) htarget

theorem quotientMapOfMapsFiltrationLevels_range_eq_top_of_sourceLevelChange
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UH.principalUnitSubgroup m).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    [(UG.principalUnitSubgroup (targetLevel m)).Normal]
    (hRange :
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).range =
        ⊤) :
    (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN m).range =
        ⊤ := by
  rw [MonoidHom.range_eq_top] at hRange ⊢
  exact N.quotientMapOfMapsFiltrationLevels_surjective_of_sourceLevelChange
    UG UH targetLevel hN hmn htarget hRange

theorem quotientMapOfMapsFiltrationLevels_surjective_of_surjective
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hSurj : Function.Surjective N.toHom) :
    Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) := by
  intro y
  refine QuotientGroup.induction_on y ?_
  intro g
  rcases hSurj g with ⟨x, rfl⟩
  exact ⟨QuotientGroup.mk x,
    QuotientGroup.map_mk (UH.principalUnitSubgroup n)
      (UG.principalUnitSubgroup (targetLevel n)) N.toHom (fun _ hx => hN n hx) x⟩

end ValuedNorm
end DiscreteValuationField

end

end LocalFieldTheory
end


-- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.CanonicalUnramifiedNormQuotient
section
namespace ClassFormation

open KummerTheory

open CyclicCohomology

noncomputable section

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
variable {D : DegreeData G} {A : Rep ℤ G}

namespace ValuationData

def canonicalValueReduction
    (v : ValuationData D A) (n : ℕ) (hn : 0 < n) :
    v.valueGroup →+ ZMod n :=
  v.valueModulo n hn

@[simp]
theorem canonicalValueReduction_one
    (v : ValuationData D A) (n : ℕ) (hn : 0 < n) :
    v.canonicalValueReduction n hn v.oneValue = 1 := by
  change zHatReduction n hn (1 : ZHat) = 1
  rfl

theorem canonicalValueReduction_surjective
    (v : ValuationData D A) (n : ℕ) (hn : 0 < n) :
    Function.Surjective (v.canonicalValueReduction n hn) :=
  v.valueModulo_surjective n hn

def canonicalValueQuotientHom
    (v : ValuationData D A) (n : ℕ) (hn : 0 < n) :
    (v.valueGroup ⧸ nsmulWithin v.valueGroup n) →+ ZMod n :=
  v.canonicalQuotientMap n hn

@[simp]
theorem canonicalValueQuotientHom_mk
    (v : ValuationData D A) (n : ℕ) (hn : 0 < n)
    (z : v.valueGroup) :
    v.canonicalValueQuotientHom n hn
      (QuotientAddGroup.mk' (nsmulWithin v.valueGroup n) z) =
        v.canonicalValueReduction n hn z := by
  rfl

theorem canonicalValueQuotientHom_surjective
    (v : ValuationData D A) (n : ℕ) (hn : 0 < n) :
    Function.Surjective (v.canonicalValueQuotientHom n hn) :=
  (v.canonical_value_quotient_bijective n hn).2

def canonicalValueQuotientEquiv
    (v : ValuationData D A) (n : ℕ) (hn : 0 < n) :
    (v.valueGroup ⧸ nsmulWithin v.valueGroup n) ≃+ ZMod n :=
  v.cyclic_value_quotients n hn

def canonicalUnramifiedValuationHom
    (v : ValuationData D A) (E : FiniteAbstractFieldExtension G) :
    ambientFixedAddSubgroup A E.base.field →+ ZMod (E.degree : ℕ) :=
  (v.canonicalValueReduction (E.degree : ℕ) E.degree.property).comp
    (v.valuationAt E.base)

theorem finiteNormSubgroup_le_canonicalUnramifiedValuationHom_ker
    (v : ValuationData D A) (E : FiniteAbstractFieldExtension G)
    (hUnramified : E.IsUnramified D) :
    finiteNormSubgroup A E.base.field E.field.field E.below ≤
      (v.canonicalUnramifiedValuationHom E).ker := by
  rintro _ ⟨a, rfl⟩
  let n := (E.degree : ℕ)
  let hn : 0 < n := E.degree.property
  have htower := v.normalizedValuation_tower E a
  have hresidueDegree :
      ((E.toFiniteResidueAbstractExtension D).residueDegree : ℕ) =
        (E.degree : ℕ) := by
    exact E.residueDegree_eq_degree_of_isUnramified D hUnramified
  dsimp only at htower
  rw [hresidueDegree] at htower
  have htower' :
      n • ((v.valuationAt E.field a : v.valueGroup) : ZHat) =
        ((v.valuationAt E.base
          (relativeNorm A E.base.field E.field.field E.below a) :
          v.valueGroup) : ZHat) := by
    simpa [n] using htower
  change zHatReduction n hn
      (v.valuationAt E.base
        (relativeNorm A E.base.field E.field.field E.below a) : ZHat) = 0
  rw [← htower', map_nsmul]
  simp [n]

def canonicalUnramifiedNormQuotientValuation
    (v : ValuationData D A) (E : FiniteAbstractFieldExtension G)
    (hUnramified : E.IsUnramified D) :
    FiniteNormQuotient A E.base.field E.field.field E.below →+
      ZMod (E.degree : ℕ) :=
  finiteNormQuotientLift A E.base.field E.field.field E.below
    (v.canonicalUnramifiedValuationHom E)
    (v.finiteNormSubgroup_le_canonicalUnramifiedValuationHom_ker
      E hUnramified)

@[simp]
theorem canonicalUnramifiedNormQuotientValuation_finiteNormClass
    (v : ValuationData D A) (E : FiniteAbstractFieldExtension G)
    (hUnramified : E.IsUnramified D)
    (a : ambientFixedAddSubgroup A E.base.field) :
    v.canonicalUnramifiedNormQuotientValuation E hUnramified
      (finiteNormClass A E.base.field E.field.field E.below a) =
        v.canonicalUnramifiedValuationHom E a := by
  rfl

theorem canonicalUnramifiedNormQuotientValuation_surjective
    (v : ValuationData D A) (E : FiniteAbstractFieldExtension G)
    (hUnramified : E.IsUnramified D) :
    Function.Surjective
      (v.canonicalUnramifiedNormQuotientValuation E hUnramified) := by
  intro z
  let n := (E.degree : ℕ)
  let hn : 0 < n := E.degree.property
  obtain ⟨w, hw⟩ := v.canonicalValueReduction_surjective n hn z
  obtain ⟨a, ha⟩ := v.normalizedValuation_surjective E.base w
  refine ⟨finiteNormClass A E.base.field E.field.field E.below a, ?_⟩
  rw [v.canonicalUnramifiedNormQuotientValuation_finiteNormClass]
  change v.canonicalValueReduction n hn (v.valuationAt E.base a) = z
  rw [ha]
  exact hw

theorem canonicalUnramifiedNormQuotientValuation_injective
    (v : ValuationData D A) (hAxiom : SatisfiesUnramifiedUnitCohomology D v)
    (E : FiniteAbstractFieldExtension G)
    (hnormal : (extensionSubgroup
      E.base.field E.field.field E.below).Normal)
    (hUnramified : E.IsUnramified D) :
    Function.Injective
      (v.canonicalUnramifiedNormQuotientValuation E hUnramified) := by
  let := hnormal
  let n := (E.degree : ℕ)
  let hn : 0 < n := E.degree.property
  have hkernel : ∀ q : FiniteNormQuotient A E.base.field
      E.field.field E.below,
      v.canonicalUnramifiedNormQuotientValuation E hUnramified q = 0 →
        q = 0 := by
    intro q
    refine FiniteNormQuotient.induction_on A E.base.field E.field.field
      E.below (motive := fun z => v.canonicalUnramifiedNormQuotientValuation E hUnramified z = 0 → z = 0) q ?_
    intro a ha
    change v.canonicalValueReduction n hn (v.valuationAt E.base a) = 0 at ha
    have hqValue :
        (QuotientAddGroup.mk' (nsmulWithin v.valueGroup n)
          (v.valuationAt E.base a)) = 0 := by
      apply (v.canonicalValueQuotientEquiv n hn).injective
      change v.canonicalValueQuotientHom n hn
          (QuotientAddGroup.mk' (nsmulWithin v.valueGroup n)
            (v.valuationAt E.base a)) =
        v.canonicalValueQuotientHom n hn 0
      rw [v.canonicalValueQuotientHom_mk, ha, map_zero]
    obtain ⟨z, haz⟩ :=
      (QuotientAddGroup.eq_zero_iff (v.valuationAt E.base a)).1 hqValue
    have haz' : v.valuationAt E.base a = n • z := haz.symm
    obtain ⟨b, hb⟩ := v.normalizedValuation_surjective E.field z
    let normb : ambientFixedAddSubgroup A E.base.field :=
      relativeNorm A E.base.field E.field.field E.below b
    have htower := v.normalizedValuation_tower E b
    have hresidueDegree :
        ((E.toFiniteResidueAbstractExtension D).residueDegree : ℕ) =
          (E.degree : ℕ) := by
      exact E.residueDegree_eq_degree_of_isUnramified D hUnramified
    dsimp only at htower
    rw [hresidueDegree] at htower
    have hnormb : v.valuationAt E.base normb = n • z := by
      apply Subtype.ext
      calc
        ((v.valuationAt E.base normb : v.valueGroup) : ZHat) =
            n • ((v.valuationAt E.field b : v.valueGroup) : ZHat) := htower.symm
        _ = n • ((z : v.valueGroup) : ZHat) := by rw [hb]
        _ = (((n • z : v.valueGroup)) : ZHat) := rfl
    let u : v.unitAddSubgroup E.base :=
      ⟨a - normb, by
        rw [v.mem_unitAddSubgroup_iff, map_sub, haz', hnormb, sub_self]⟩
    let KR := E.base.toFiniteResidueAbstractField D
    let hnormalKR :
        (extensionSubgroup KR.field E.field.field E.below).Normal := by
      change (extensionSubgroup E.base.field E.field.field E.below).Normal
      exact hnormal
    let hfiniteKR : Finite
        (KR.field.toSubgroup ⧸
          extensionSubgroup KR.field E.field.field E.below) := by
      change Finite (E.base.field.toSubgroup ⧸
        extensionSubgroup E.base.field E.field.field E.below)
      exact E.finiteQuotient
    obtain ⟨g, hg⟩ :=
      D.exists_quotient_generator_of_unramified
        KR E.field.field E.below hUnramified
    let : Fintype (E.base.field.toSubgroup ⧸
        extensionSubgroup E.base.field E.field.field E.below) :=
      Fintype.ofFinite _
    let Euc : FiniteUnramifiedCyclicExtension D E.base :=
      { field := E.field.field
        below := E.below
        normal := hnormal
        finite := E.finiteQuotient
        generator := g
        generates := hg
        unramified := by
          change E.IsUnramified D
          exact hUnramified }
    have hzero :
        CategoryTheory.Limits.IsZero
            (tateCohomology (Euc.unitRepresentation v) 0) ∧
          CategoryTheory.Limits.IsZero
            (tateCohomology (Euc.unitRepresentation v) (-1)) :=
      hAxiom E.base Euc
    obtain ⟨ε, hε⟩ :=
      v.exists_unit_relativeNorm_eq_of_tateHZero_isZero
        Euc.toFiniteAbstractFieldExtension Euc.normal
          Euc.toFiniteAbstractFieldExtension_isUnramified
          g hg hzero.1 u
    change v.unitAddSubgroup E.field at ε
    change relativeNorm A E.base.field E.field.field E.below ε.1 = u.1 at hε
    apply (finiteNormClass_eq_zero_iff A E.base.field E.field.field
      E.below a).2
    refine ⟨b + ε.1, ?_⟩
    rw [map_add, hε]
    change normb + (a - normb) = a
    abel
  intro x y hxy
  apply sub_eq_zero.mp
  apply hkernel
  rw [map_sub, hxy, sub_self]

def canonicalUnramifiedNormQuotientEquiv
    (v : ValuationData D A) (hAxiom : SatisfiesUnramifiedUnitCohomology D v)
    (E : FiniteAbstractFieldExtension G)
    (hnormal : (extensionSubgroup
      E.base.field E.field.field E.below).Normal)
    (hUnramified : E.IsUnramified D) :
    FiniteNormQuotient A E.base.field E.field.field E.below ≃+
      ZMod (E.degree : ℕ) :=
  AddEquiv.ofBijective
    (v.canonicalUnramifiedNormQuotientValuation E hUnramified)
    ⟨v.canonicalUnramifiedNormQuotientValuation_injective
      hAxiom E hnormal hUnramified,
     v.canonicalUnramifiedNormQuotientValuation_surjective
      E hUnramified⟩

end ValuationData

end
end ClassFormation
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.ValueGroup
section
namespace LocalFieldTheory

noncomputable section

namespace DiscreteValuationField

theorem int_lcm_dvd_iff_dvd_and_dvd (d e n : ℤ) :
    ((d.lcm e : ℕ) : ℤ) ∣ n ↔ d ∣ n ∧ e ∣ n := by
  have h :=
    (Int.modEq_and_modEq_iff_modEq_lcm
      (a := n) (b := 0) (m := d) (n := e))
  simpa [Int.modEq_iff_dvd] using h.symm

theorem int_lcm_dvd_of_dvd_of_dvd {d e n : ℤ}
    (hd : d ∣ n) (he : e ∣ n) :
    ((d.lcm e : ℕ) : ℤ) ∣ n :=
  (int_lcm_dvd_iff_dvd_and_dvd d e n).2 ⟨hd, he⟩

theorem integerMultipleSubgroup_lcm_eq_inf (d e : ℤ) :
    integerMultipleSubgroup ((d.lcm e : ℕ) : ℤ) =
      integerMultipleSubgroup d ⊓ integerMultipleSubgroup e := by
  ext n
  change n ∈ integerMultipleSubgroup ((d.lcm e : ℕ) : ℤ) ↔
    n ∈ integerMultipleSubgroup d ∧ n ∈ integerMultipleSubgroup e
  rw [mem_integerMultipleSubgroup_iff,
    mem_integerMultipleSubgroup_iff,
    mem_integerMultipleSubgroup_iff]
  exact int_lcm_dvd_iff_dvd_and_dvd d e (Multiplicative.toAdd n)

theorem integerMultipleSubgroup_le_iff_dvd (a b : ℤ) :
    integerMultipleSubgroup b ≤ integerMultipleSubgroup a ↔ a ∣ b := by
  constructor
  · intro h
    have hb : Multiplicative.ofAdd b ∈ integerMultipleSubgroup b := by
      rw [ofAdd_mem_integerMultipleSubgroup_iff]
    simpa using h hb
  · intro h
    exact integerMultipleSubgroup_le_of_dvd h

theorem int_lcm_dvd_of_integerMultipleSubgroup_le_of_le
    {n d e : ℤ}
    (hd : integerMultipleSubgroup n ≤ integerMultipleSubgroup d)
    (he : integerMultipleSubgroup n ≤ integerMultipleSubgroup e) :
    ((d.lcm e : ℕ) : ℤ) ∣ n := by
  have hle : integerMultipleSubgroup n ≤
      integerMultipleSubgroup d ⊓ integerMultipleSubgroup e :=
    le_inf hd he
  rw [← integerMultipleSubgroup_lcm_eq_inf d e] at hle
  exact (integerMultipleSubgroup_le_iff_dvd ((d.lcm e : ℕ) : ℤ) n).1 hle

namespace MultiplicativeIntegerValuation

variable {G : Type _} [Group G]

def subgroupValueSubgroup
    (V : MultiplicativeIntegerValuation G) (S : Subgroup G) :
    Subgroup (Multiplicative ℤ) where
  carrier := {n | ∃ x : G, x ∈ S ∧ V.valuationHom x = n}
  one_mem' := ⟨1, S.one_mem, V.valuationHom.map_one⟩
  mul_mem' := by
    rintro a b ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, S.mul_mem hx hy, V.valuationHom.map_mul x y⟩
  inv_mem' := by
    rintro a ⟨x, hx, rfl⟩
    exact ⟨x⁻¹, S.inv_mem hx, V.valuationHom.map_inv x⟩

@[simp] theorem mem_subgroupValueSubgroup_iff
    (V : MultiplicativeIntegerValuation G) (S : Subgroup G)
    (n : Multiplicative ℤ) :
    n ∈ V.subgroupValueSubgroup S ↔
      ∃ x : G, x ∈ S ∧ V.valuationHom x = n :=
  Iff.rfl

theorem ofAdd_mem_subgroupValueSubgroup_iff
    (V : MultiplicativeIntegerValuation G) (S : Subgroup G) (n : ℤ) :
    Multiplicative.ofAdd n ∈ V.subgroupValueSubgroup S ↔
      ∃ x : G, x ∈ S ∧ V.val x = n := by
  rw [V.mem_subgroupValueSubgroup_iff S (Multiplicative.ofAdd n)]
  constructor
  · rintro ⟨x, hxS, hx⟩
    rw [V.valuationHom_apply] at hx
    exact ⟨x, hxS, Multiplicative.ofAdd.injective hx⟩
  · rintro ⟨x, hxS, hx⟩
    exact ⟨x, hxS, by rw [V.valuationHom_apply, hx]⟩

theorem subgroupValueSubgroup_mono
    (V : MultiplicativeIntegerValuation G) {S T : Subgroup G}
    (hST : S ≤ T) :
    V.subgroupValueSubgroup S ≤ V.subgroupValueSubgroup T := by
  intro n hn
  rw [V.mem_subgroupValueSubgroup_iff S n] at hn
  rw [V.mem_subgroupValueSubgroup_iff T n]
  rcases hn with ⟨x, hxS, hxn⟩
  exact ⟨x, hST hxS, hxn⟩

theorem subgroupValueSubgroup_le_integerMultipleSubgroup_iff
    (V : MultiplicativeIntegerValuation G) (S : Subgroup G) (d : ℤ) :
    V.subgroupValueSubgroup S ≤ integerMultipleSubgroup d ↔
      ∀ x : G, x ∈ S → d ∣ V.val x := by
  constructor
  · intro h x hx
    have hxvalue : V.valuationHom x ∈ V.subgroupValueSubgroup S := by
      rw [V.mem_subgroupValueSubgroup_iff]
      exact ⟨x, hx, rfl⟩
    have hxmultiple := h hxvalue
    rw [mem_integerMultipleSubgroup_iff] at hxmultiple
    simpa [LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.valuationHom]
      using hxmultiple
  · intro h n hn
    rw [V.mem_subgroupValueSubgroup_iff S n] at hn
    rcases hn with ⟨x, hx, rfl⟩
    rw [mem_integerMultipleSubgroup_iff]
    simpa [LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.valuationHom]
      using h x hx

theorem subgroupValueSubgroup_le_integerMultipleSubgroup_of_le
    (V : MultiplicativeIntegerValuation G) {S T : Subgroup G} {d : ℤ}
    (hST : S ≤ T)
    (hT : V.subgroupValueSubgroup T ≤ integerMultipleSubgroup d) :
    V.subgroupValueSubgroup S ≤ integerMultipleSubgroup d :=
  le_trans (V.subgroupValueSubgroup_mono hST) hT

theorem integerMultipleSubgroup_le_subgroupValueSubgroup_of_exists_mem_val
    (V : MultiplicativeIntegerValuation G) {S : Subgroup G} {n : ℤ}
    (hn : ∃ x : G, x ∈ S ∧ V.val x = n) :
    integerMultipleSubgroup n ≤ V.subgroupValueSubgroup S := by
  rcases hn with ⟨x, hxS, hxval⟩
  intro m hm
  rw [mem_integerMultipleSubgroup_iff] at hm
  rcases hm with ⟨k, hk⟩
  rw [V.mem_subgroupValueSubgroup_iff]
  refine ⟨x ^ k, S.zpow_mem hxS k, ?_⟩
  apply Multiplicative.toAdd.injective
  rw [V.valuationHom_apply, toAdd_ofAdd, V.val_zpow, hxval]
  exact (mul_comm k n).trans hk.symm

theorem int_lcm_dvd_of_exists_mem_val_of_subgroupValueSubgroup_le
    (V : MultiplicativeIntegerValuation G) {S : Subgroup G} {n d e : ℤ}
    (hn : ∃ x : G, x ∈ S ∧ V.val x = n)
    (hd : V.subgroupValueSubgroup S ≤ integerMultipleSubgroup d)
    (he : V.subgroupValueSubgroup S ≤ integerMultipleSubgroup e) :
    ((d.lcm e : ℕ) : ℤ) ∣ n :=
  int_lcm_dvd_of_integerMultipleSubgroup_le_of_le
    (le_trans
      (V.integerMultipleSubgroup_le_subgroupValueSubgroup_of_exists_mem_val hn)
      hd)
    (le_trans
      (V.integerMultipleSubgroup_le_subgroupValueSubgroup_of_exists_mem_val hn)
      he)

theorem int_lcm_dvd_of_exists_mem_val_of_le_of_subgroupValueSubgroup_le
    (V : MultiplicativeIntegerValuation G) {S T : Subgroup G} {n d e : ℤ}
    (hn : ∃ x : G, x ∈ S ∧ V.val x = n)
    (hST : S ≤ T)
    (hd : V.subgroupValueSubgroup T ≤ integerMultipleSubgroup d)
    (he : V.subgroupValueSubgroup T ≤ integerMultipleSubgroup e) :
    ((d.lcm e : ℕ) : ℤ) ∣ n :=
  V.int_lcm_dvd_of_exists_mem_val_of_subgroupValueSubgroup_le hn
    (V.subgroupValueSubgroup_le_integerMultipleSubgroup_of_le hST hd)
    (V.subgroupValueSubgroup_le_integerMultipleSubgroup_of_le hST he)

end MultiplicativeIntegerValuation

end DiscreteValuationField

end

end LocalFieldTheory
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.CohomologyBridge
section
namespace LocalClassFieldTheory

open CyclicCohomology

noncomputable section

open scoped BigOperators

open CyclicCohomology.ProfiniteCohomology.Herbrand
open CategoryTheory

variable (K L : Type) [Field K] [Field L] [Algebra K L]

theorem unitsNormLinearMap_toMul_eq_tateNorm
    [Fintype (Gal(L / K))] (x : Lˣ) :
    Additive.toMul (unitsNormLinearMap K L (Additive.ofMul x)) =
      tateNorm (Gal(L / K)) Lˣ x := by
  have hnorm :
      unitsNormLinearMap K L (Additive.ofMul x) =
        ∑ σ : Gal(L / K), (Rep.ofAlgebraAutOnUnits K L).ρ σ (Additive.ofMul x) := by
    exact LinearMap.sum_apply Finset.univ
      (fun σ : Gal(L / K) => (Rep.ofAlgebraAutOnUnits K L).ρ σ)
      (Additive.ofMul x : Additive Lˣ)
  rw [hnorm]
  calc
    (Additive.toMul
        ((∑ σ : Gal(L / K), (Rep.ofAlgebraAutOnUnits K L).ρ σ (Additive.ofMul x)) :
          Additive Lˣ) : Lˣ) =
        ∏ σ : Gal(L / K),
          (Additive.toMul
            ((Rep.ofAlgebraAutOnUnits K L).ρ σ (Additive.ofMul x) : Additive Lˣ) : Lˣ) := by
      simpa only using additive_toMul_finset_sum_units L Finset.univ
        (fun σ : Gal(L / K) => (Rep.ofAlgebraAutOnUnits K L).ρ σ (Additive.ofMul x))
    _ = tateNorm (Gal(L / K)) Lˣ x := by
      rfl

def additiveFixedUnitsEquivInvariants :
    Additive (fixedSubgroup (Gal(L / K)) Lˣ) ≃+
      unitsInvariantSubmodule K L where
  toFun x := ⟨Additive.ofMul ((Additive.toMul x : fixedSubgroup (Gal(L / K)) Lˣ) : Lˣ), by
    intro σ
    exact congrArg Additive.ofMul ((Additive.toMul x).property σ)⟩
  invFun x := Additive.ofMul ⟨Additive.toMul (x : Additive Lˣ), by
    intro σ
    exact Additive.ofMul.injective (x.property σ)⟩
  left_inv x := rfl
  right_inv x := rfl
  map_add' x y := rfl

def additiveEquivToQuotientHom
    {A M : Type} [AddCommGroup A] [AddCommGroup M]
    (e : A ≃+ M) (N : Submodule ℤ M) : A →+ M ⧸ N :=
  N.mkQ.toAddMonoidHom.comp e.toAddMonoidHom

def additiveHomToMultiplicativeHom
    {G B : Type} [Group G] [AddCommGroup B]
    (f : Additive G →+ B) : G →* Multiplicative B :=
  AddMonoidHom.toMultiplicativeRight f

abbrev multiplicativeQuotientGroup
    {M : Type} [AddCommGroup M] (N : Submodule ℤ M) :
    Group (Multiplicative (M ⧸ N)) :=
  Multiplicative.group

def kernelOfAdditiveQuotientHom
    {G M : Type} [Group G] [AddCommGroup M]
    (N : Submodule ℤ M) (f : G →* Multiplicative (M ⧸ N)) : Subgroup G :=
  @MonoidHom.ker G inferInstance (Multiplicative (M ⧸ N))
    (multiplicativeQuotientGroup N).toMulOneClass f

def quotientMulEquivOfSurjectiveAdditiveQuotient
    {G M : Type} [CommGroup G] [AddCommGroup M]
    (N : Submodule ℤ M) (S : Subgroup G)
    (f : G →* Multiplicative (M ⧸ N))
    (hker : kernelOfAdditiveQuotientHom N f = S)
    (hsurj : Function.Surjective f) :
    G ⧸ S ≃* Multiplicative (M ⧸ N) := by
  letI : Group (Multiplicative (M ⧸ N)) := multiplicativeQuotientGroup N
  exact
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hsurj)

def mulEquivMultiplicativeToEquiv
    {G B : Type} [Group G] [AddCommGroup B]
    (e : G ≃* Multiplicative B) : G ≃ B where
  toFun q := Multiplicative.toAdd (e q)
  invFun q := e.symm (Multiplicative.ofAdd q)
  left_inv q := e.left_inv q
  right_inv q := e.right_inv (Multiplicative.ofAdd q)

def additiveFixedUnitToInvariantsNormQuotientHom
    [Fintype (Gal(L / K))] :
    Additive (fixedSubgroup (Gal(L / K)) Lˣ) →+
      (unitsInvariantSubmodule K L ⧸ unitsTateH0NormSubmodule K L) :=
  additiveEquivToQuotientHom (additiveFixedUnitsEquivInvariants K L)
    (unitsTateH0NormSubmodule K L)

def fixedUnitToInvariantsNormQuotientMonoidHom
    [Fintype (Gal(L / K))] :
    fixedSubgroup (Gal(L / K)) Lˣ →*
      Multiplicative
        (unitsInvariantSubmodule K L ⧸ unitsTateH0NormSubmodule K L) :=
  additiveHomToMultiplicativeHom
    (additiveFixedUnitToInvariantsNormQuotientHom K L)

@[simp]
theorem fixedUnitToInvariantsNormQuotientMonoidHom_apply
    [Fintype (Gal(L / K))] (x : fixedSubgroup (Gal(L / K)) Lˣ) :
    Multiplicative.toAdd
        (fixedUnitToInvariantsNormQuotientMonoidHom K L x) =
      (unitsTateH0NormSubmodule K L).mkQ
        (additiveFixedUnitsEquivInvariants K L (Additive.ofMul x)) :=
  rfl

theorem fixedUnitToInvariantsNormQuotientMonoidHom_ker
    [Fintype (Gal(L / K))] :
    kernelOfAdditiveQuotientHom (unitsTateH0NormSubmodule K L)
        (fixedUnitToInvariantsNormQuotientMonoidHom K L) =
      (tateNormSubgroup (Gal(L / K)) Lˣ).subgroupOf
        (fixedSubgroup (Gal(L / K)) Lˣ) := by
  ext x
  constructor
  · intro hx
    have hx0 := congrArg Multiplicative.toAdd hx
    change
      (unitsTateH0NormSubmodule K L).mkQ
        (additiveFixedUnitsEquivInvariants K L (Additive.ofMul x)) = 0 at hx0
    have hxmem :
        additiveFixedUnitsEquivInvariants K L (Additive.ofMul x) ∈
          unitsTateH0NormSubmodule K L :=
      (Submodule.Quotient.mk_eq_zero (unitsTateH0NormSubmodule K L)).1 hx0
    rcases hxmem with ⟨y, hy⟩
    change (x : Lˣ) ∈ tateNormSubgroup (Gal(L / K)) Lˣ
    refine ⟨Additive.toMul y, ?_⟩
    have hy' := congrArg
      (fun z : unitsInvariantSubmodule K L =>
        Additive.toMul (z : Additive Lˣ)) hy
    change Additive.toMul (unitsNormLinearMap K L y) = (x : Lˣ) at hy'
    rw [tateNormHom_apply,
      ← unitsNormLinearMap_toMul_eq_tateNorm K L (Additive.toMul y)]
    simpa using hy'
  · intro hx
    change (x : Lˣ) ∈ tateNormSubgroup (Gal(L / K)) Lˣ at hx
    rcases hx with ⟨y, hy⟩
    apply Multiplicative.toAdd.injective
    change
      (unitsTateH0NormSubmodule K L).mkQ
        (additiveFixedUnitsEquivInvariants K L (Additive.ofMul x)) = 0
    apply (Submodule.Quotient.mk_eq_zero (unitsTateH0NormSubmodule K L)).2
    change additiveFixedUnitsEquivInvariants K L (Additive.ofMul x) ∈
      LinearMap.range (unitsNormToInvariantsLinearMap K L)
    refine ⟨Additive.ofMul y, ?_⟩
    apply Subtype.ext
    apply Additive.toMul.injective
    change Additive.toMul
      (unitsNormLinearMap K L (Additive.ofMul y)) = (x : Lˣ)
    rw [unitsNormLinearMap_toMul_eq_tateNorm K L y]
    exact hy

theorem fixedUnitToInvariantsNormQuotientMonoidHom_surjective
    [Fintype (Gal(L / K))] :
    Function.Surjective (fixedUnitToInvariantsNormQuotientMonoidHom K L) := by
  intro q
  rcases Submodule.mkQ_surjective (unitsTateH0NormSubmodule K L)
      (Multiplicative.toAdd q) with ⟨z, hz⟩
  let x : fixedSubgroup (Gal(L / K)) Lˣ :=
    Additive.toMul ((additiveFixedUnitsEquivInvariants K L).symm z)
  refine ⟨x, ?_⟩
  apply Multiplicative.toAdd.injective
  change
    (unitsTateH0NormSubmodule K L).mkQ
      (additiveFixedUnitsEquivInvariants K L (Additive.ofMul x)) =
        Multiplicative.toAdd q
  calc
    _ = (unitsTateH0NormSubmodule K L).mkQ z := by
      apply congrArg (unitsTateH0NormSubmodule K L).mkQ
      change additiveFixedUnitsEquivInvariants K L
        ((additiveFixedUnitsEquivInvariants K L).symm z) = z
      exact (additiveFixedUnitsEquivInvariants K L).apply_symm_apply z
    _ = Multiplicative.toAdd q := hz

def herbrandH0MulEquivInvariantsNormQuotient
    [Fintype (Gal(L / K))] :=
  quotientMulEquivOfSurjectiveAdditiveQuotient
    (unitsTateH0NormSubmodule K L)
    ((tateNormSubgroup (Gal(L / K)) Lˣ).subgroupOf
      (fixedSubgroup (Gal(L / K)) Lˣ))
    (fixedUnitToInvariantsNormQuotientMonoidHom K L)
    (fixedUnitToInvariantsNormQuotientMonoidHom_ker K L)
    (fixedUnitToInvariantsNormQuotientMonoidHom_surjective K L)

def herbrandH0EquivTateCohomologyZero [Fintype (Gal(L / K))] :
    HerbrandH0 (Gal(L / K)) Lˣ ≃
      tateCohomology (Rep.ofAlgebraAutOnUnits K L) 0 :=
  (mulEquivMultiplicativeToEquiv
      (herbrandH0MulEquivInvariantsNormQuotient K L)).trans
    (tateUnitsH0IsoInvariantsQuotient K L).symm.toLinearEquiv.toEquiv

theorem cardinalMk_herbrandH0_fieldUnits_eq_tateCohomology_zero
    [Fintype (Gal(L / K))] :
    Cardinal.mk (HerbrandH0 (Gal(L / K)) Lˣ) =
      Cardinal.mk (tateCohomology (Rep.ofAlgebraAutOnUnits K L) 0) :=
  Cardinal.mk_congr (herbrandH0EquivTateCohomologyZero K L)

theorem unitsRhoSub_toMul_eq_sigmaMinusOne
    (g : Gal(L / K)) (x : Lˣ) :
    (Additive.toMul ((Rep.ofAlgebraAutOnUnits K L).ρ g (Additive.ofMul x)) : Lˣ) * x⁻¹ =
      sigmaMinusOne (Gal(L / K)) Lˣ g x := by
  rfl

def additiveNormKernelEquivUnitsNormKer [Fintype (Gal(L / K))] :
    Additive (normKernelSubgroup (Gal(L / K)) Lˣ) ≃+
      LinearMap.ker (unitsNormLinearMap K L) where
  toFun x := ⟨Additive.ofMul
      ((Additive.toMul x : normKernelSubgroup (Gal(L / K)) Lˣ) : Lˣ), by
    apply Additive.toMul.injective
    change Additive.toMul
      (unitsNormLinearMap K L (Additive.ofMul
        ((Additive.toMul x : normKernelSubgroup (Gal(L / K)) Lˣ) : Lˣ))) = 1
    rw [unitsNormLinearMap_toMul_eq_tateNorm K L
      ((Additive.toMul x : normKernelSubgroup (Gal(L / K)) Lˣ) : Lˣ)]
    exact (Additive.toMul x).property⟩
  invFun x := Additive.ofMul ⟨Additive.toMul (x : Additive Lˣ), by
    change tateNorm (Gal(L / K)) Lˣ (Additive.toMul (x : Additive Lˣ)) = 1
    rw [← unitsNormLinearMap_toMul_eq_tateNorm K L
      (Additive.toMul (x : Additive Lˣ))]
    have hx := congrArg Additive.toMul x.property
    exact hx⟩
  left_inv x := rfl
  right_inv x := rfl
  map_add' x y := rfl

def unitsRhoSubToNormKerLinearMap [Fintype (Gal(L / K))]
    (g : Gal(L / K)) :
    Additive Lˣ →ₗ[ℤ] LinearMap.ker (unitsNormLinearMap K L) :=
  ((Rep.ofAlgebraAutOnUnits K L).ρ g - LinearMap.id).codRestrict
    (LinearMap.ker (unitsNormLinearMap K L)) (by
      intro x
      change unitsNormLinearMap K L
        ((Rep.ofAlgebraAutOnUnits K L).ρ g x - x) = 0
      change (Rep.ofAlgebraAutOnUnits K L).norm.asHom.hom
        ((Rep.ofAlgebraAutOnUnits K L).ρ g x - x) = 0
      rw [map_sub]
      apply sub_eq_zero.mpr
      change Representation.norm (Rep.ofAlgebraAutOnUnits K L).ρ
        ((Rep.ofAlgebraAutOnUnits K L).ρ g x) =
          Representation.norm (Rep.ofAlgebraAutOnUnits K L).ρ x
      exact Representation.norm_self_apply (Rep.ofAlgebraAutOnUnits K L).ρ g x)

def additiveNormKernelToUnitsBoundaryQuotientHom
    [Fintype (Gal(L / K))] (g : Gal(L / K)) :
    Additive (normKernelSubgroup (Gal(L / K)) Lˣ) →+
      LinearMap.ker (unitsNormLinearMap K L) ⧸
        LinearMap.range (unitsRhoSubToNormKerLinearMap K L g) :=
  additiveEquivToQuotientHom
    (additiveNormKernelEquivUnitsNormKer K L)
    (LinearMap.range (unitsRhoSubToNormKerLinearMap K L g))

def normKernelToUnitsBoundaryQuotientMonoidHom
    [Fintype (Gal(L / K))] (g : Gal(L / K)) :
    normKernelSubgroup (Gal(L / K)) Lˣ →*
      Multiplicative
        (LinearMap.ker (unitsNormLinearMap K L) ⧸
          LinearMap.range (unitsRhoSubToNormKerLinearMap K L g)) :=
  additiveHomToMultiplicativeHom
    (additiveNormKernelToUnitsBoundaryQuotientHom K L g)

theorem normKernelToUnitsBoundaryQuotientMonoidHom_ker
    [Fintype (Gal(L / K))] (g : Gal(L / K)) :
    kernelOfAdditiveQuotientHom
        (LinearMap.range (unitsRhoSubToNormKerLinearMap K L g))
        (normKernelToUnitsBoundaryQuotientMonoidHom K L g) =
      (augmentationSubgroup (Gal(L / K)) Lˣ g).subgroupOf
        (normKernelSubgroup (Gal(L / K)) Lˣ) := by
  ext x
  constructor
  · intro hx
    have hx0 := congrArg Multiplicative.toAdd hx
    change
      (LinearMap.range (unitsRhoSubToNormKerLinearMap K L g)).mkQ
          (additiveNormKernelEquivUnitsNormKer K L (Additive.ofMul x)) =
        0 at hx0
    have hxmem :
        additiveNormKernelEquivUnitsNormKer K L (Additive.ofMul x) ∈
          LinearMap.range (unitsRhoSubToNormKerLinearMap K L g) :=
      (Submodule.Quotient.mk_eq_zero
        (LinearMap.range (unitsRhoSubToNormKerLinearMap K L g))).1 hx0
    rcases hxmem with ⟨y, hy⟩
    change (x : Lˣ) ∈ augmentationSubgroup (Gal(L / K)) Lˣ g
    refine ⟨Additive.toMul y, ?_⟩
    have hy' := congrArg
      (fun z : LinearMap.ker (unitsNormLinearMap K L) =>
        Additive.toMul (z : Additive Lˣ)) hy
    simp only [unitsRhoSubToNormKerLinearMap,
      additiveNormKernelEquivUnitsNormKer] at hy'
    change
      (Additive.toMul ((Rep.ofAlgebraAutOnUnits K L).ρ g y) : Lˣ) *
        (Additive.toMul y)⁻¹ = (x : Lˣ) at hy'
    rw [sigmaMinusOneHom_apply,
      ← unitsRhoSub_toMul_eq_sigmaMinusOne K L g (Additive.toMul y)]
    exact hy'
  · intro hx
    change (x : Lˣ) ∈ augmentationSubgroup (Gal(L / K)) Lˣ g at hx
    rcases hx with ⟨y, hy⟩
    apply Multiplicative.toAdd.injective
    change
      (LinearMap.range (unitsRhoSubToNormKerLinearMap K L g)).mkQ
          (additiveNormKernelEquivUnitsNormKer K L (Additive.ofMul x)) =
        0
    apply (Submodule.Quotient.mk_eq_zero
      (LinearMap.range (unitsRhoSubToNormKerLinearMap K L g))).2
    refine ⟨Additive.ofMul y, ?_⟩
    apply Subtype.ext
    apply Additive.toMul.injective
    simp only [unitsRhoSubToNormKerLinearMap,
      additiveNormKernelEquivUnitsNormKer]
    change
      (Additive.toMul ((Rep.ofAlgebraAutOnUnits K L).ρ g (Additive.ofMul y)) : Lˣ) * y⁻¹ =
        (x : Lˣ)
    rw [unitsRhoSub_toMul_eq_sigmaMinusOne K L g y]
    exact hy

theorem normKernelToUnitsBoundaryQuotientMonoidHom_surjective
    [Fintype (Gal(L / K))] (g : Gal(L / K)) :
    Function.Surjective
      (normKernelToUnitsBoundaryQuotientMonoidHom K L g) := by
  intro q
  rcases Submodule.mkQ_surjective
      (LinearMap.range (unitsRhoSubToNormKerLinearMap K L g))
      (Multiplicative.toAdd q) with ⟨z, hz⟩
  let x : normKernelSubgroup (Gal(L / K)) Lˣ :=
    Additive.toMul ((additiveNormKernelEquivUnitsNormKer K L).symm z)
  refine ⟨x, ?_⟩
  apply Multiplicative.toAdd.injective
  change
    (LinearMap.range (unitsRhoSubToNormKerLinearMap K L g)).mkQ
        (additiveNormKernelEquivUnitsNormKer K L (Additive.ofMul x)) =
        Multiplicative.toAdd q
  calc
    _ = (LinearMap.range (unitsRhoSubToNormKerLinearMap K L g)).mkQ z := by
      apply congrArg
        (LinearMap.range (unitsRhoSubToNormKerLinearMap K L g)).mkQ
      change additiveNormKernelEquivUnitsNormKer K L
        ((additiveNormKernelEquivUnitsNormKer K L).symm z) = z
      exact (additiveNormKernelEquivUnitsNormKer K L).apply_symm_apply z
    _ = Multiplicative.toAdd q := hz

def herbrandHminusOneMulEquivUnitsBoundaryQuotient
    [Fintype (Gal(L / K))] (g : Gal(L / K)) :
    HerbrandHMinusOne (Gal(L / K)) Lˣ g ≃*
      Multiplicative
        (LinearMap.ker (unitsNormLinearMap K L) ⧸
          LinearMap.range (unitsRhoSubToNormKerLinearMap K L g)) :=
  (HerbrandHMinusOne.equiv (G := Gal(L / K)) (A := Lˣ) g).trans
    (quotientMulEquivOfSurjectiveAdditiveQuotient
      (LinearMap.range (unitsRhoSubToNormKerLinearMap K L g))
      ((augmentationSubgroup (Gal(L / K)) Lˣ g).subgroupOf
        (normKernelSubgroup (Gal(L / K)) Lˣ))
      (normKernelToUnitsBoundaryQuotientMonoidHom K L g)
      (normKernelToUnitsBoundaryQuotientMonoidHom_ker K L g)
      (normKernelToUnitsBoundaryQuotientMonoidHom_surjective K L g))

def herbrandHminusOneEquivUnitsBoundaryQuotient
    [Fintype (Gal(L / K))] (g : Gal(L / K)) :
    HerbrandHMinusOne (Gal(L / K)) Lˣ g ≃
      LinearMap.ker (unitsNormLinearMap K L) ⧸
        LinearMap.range (unitsRhoSubToNormKerLinearMap K L g) :=
  mulEquivMultiplicativeToEquiv
    (herbrandHminusOneMulEquivUnitsBoundaryQuotient K L g)

noncomputable def unitsTateHminusOneIsoBoundaryQuotient
    [FiniteDimensional K L] (g : Gal(L / K))
    (hg : ∀ x : Gal(L / K), x ∈ Subgroup.zpowers g) :
    tateCohomology (Rep.ofAlgebraAutOnUnits K L) (-1) ≅
      ModuleCat.of ℤ
        (LinearMap.ker (unitsNormLinearMap K L) ⧸
          LinearMap.range (unitsRhoSubToNormKerLinearMap K L g)) := by
  letI : IsCyclic (Gal(L / K)) :=
    CyclicCohomology.isCyclic_of_generator g hg
  letI : CommGroup (Gal(L / K)) := IsCyclic.commGroup
  let T :=
    Rep.FiniteCyclicGroup.subCompNormHom (Rep.ofAlgebraAutOnUnits K L) g
  have hmap :
      T.moduleCatToCycles =
          unitsRhoSubToNormKerLinearMap K L g := by
    ext x
    change ((Rep.applyAsHom (Rep.ofAlgebraAutOnUnits K L) g - 𝟙 _).hom.toLinearMap x) = _
    rw [Rep.sub_hom, Rep.hom_id]
    simp [unitsRhoSubToNormKerLinearMap, Rep.applyAsHom]
    try rfl
  have e := T.moduleCatHomologyIso
  change
    T.homology ≅
      ModuleCat.of ℤ
        (LinearMap.ker (unitsNormLinearMap K L) ⧸
          LinearMap.range
            T.moduleCatToCycles) at e
  rw [hmap] at e
  exact TateCohomology.isoFiniteCyclicNegOne (Rep.ofAlgebraAutOnUnits K L) g hg ≪≫
    e

noncomputable def herbrandHminusOneEquivUnitsTateHminusOne
    [FiniteDimensional K L] (g : Gal(L / K))
    (hg : ∀ x : Gal(L / K), x ∈ Subgroup.zpowers g) :
    HerbrandHMinusOne (Gal(L / K)) Lˣ g ≃
      tateCohomology (Rep.ofAlgebraAutOnUnits K L) (-1) :=
  (herbrandHminusOneEquivUnitsBoundaryQuotient K L g).trans
    (unitsTateHminusOneIsoBoundaryQuotient K L g hg).symm.toLinearEquiv.toEquiv

theorem cardinalMk_herbrandHminusOne_fieldUnits_eq_unitsTateHminusOne
    [FiniteDimensional K L] (g : Gal(L / K))
    (hg : ∀ x : Gal(L / K), x ∈ Subgroup.zpowers g) :
    Cardinal.mk (HerbrandHMinusOne (Gal(L / K)) Lˣ g) =
      Cardinal.mk (tateCohomology (Rep.ofAlgebraAutOnUnits K L) (-1)) :=
  Cardinal.mk_congr (herbrandHminusOneEquivUnitsTateHminusOne K L g hg)

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ResidueAbsoluteDegree
section
namespace LocalClassFieldTheory

open ClassFormation

noncomputable section

universe u

open CategoryTheory Opposite
open FiniteGaloisIntermediateField ProfiniteGrp
open Polynomial

variable (k : Type u) [Field k] [Fintype k]

instance finiteFieldRingCharPrime : Fact (ringChar k).Prime :=
  ⟨CharP.char_is_prime k (ringChar k)⟩

noncomputable instance absoluteGaloisGroupT2 :
    T2Space (Field.absoluteGaloisGroup k) := by
  unfold Field.absoluteGaloisGroup
  exact krullTopology_t2

noncomputable def finiteResidueExtensionEmbedding (n : ℕ) [NeZero n] :
    FiniteField.Extension k (ringChar k) n →ₐ[k] AlgebraicClosure k :=
  IsAlgClosed.lift

noncomputable def finiteResidueIntermediateField (n : ℕ) [NeZero n] :
    IntermediateField k (AlgebraicClosure k) :=
  (⊤ : IntermediateField k (FiniteField.Extension k (ringChar k) n)).map
    (finiteResidueExtensionEmbedding k n)

noncomputable def finiteResidueExtensionEquivIntermediate (n : ℕ) [NeZero n] :
    FiniteField.Extension k (ringChar k) n ≃ₐ[k]
      finiteResidueIntermediateField k n :=
  IntermediateField.topEquiv.symm.trans
    (IntermediateField.equivMap ⊤ (finiteResidueExtensionEmbedding k n))

noncomputable def finiteResidueGaloisIntermediateField (n : ℕ) [NeZero n] :
    FiniteGaloisIntermediateField k (AlgebraicClosure k) where
  toIntermediateField := finiteResidueIntermediateField k n
  finiteDimensional := Module.Finite.equiv
    (finiteResidueExtensionEquivIntermediate k n).toLinearEquiv
  isGalois := IsGalois.of_algEquiv
    (finiteResidueExtensionEquivIntermediate k n)

@[simp]
theorem finrank_finiteResidueGaloisIntermediateField (n : ℕ) [NeZero n] :
    Module.finrank k (finiteResidueGaloisIntermediateField k n) = n := by
  calc
    Module.finrank k (finiteResidueGaloisIntermediateField k n) =
        Module.finrank k (FiniteField.Extension k (ringChar k) n) :=
      (finiteResidueExtensionEquivIntermediate k n).toLinearEquiv.finrank_eq.symm
    _ = n := FiniteField.finrank_extension k (ringChar k) n

theorem residueAbsoluteFrobenius_algebraicClosure_injective :
    Function.Injective
      (residueAbsoluteFrobenius k (AlgebraicClosure k)) := by
  intro z w hzw
  apply Multiplicative.ext
  apply ZHat.ext
  intro n hn
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let E := finiteResidueGaloisIntermediateField k n
  have hrestriction := congrArg (AlgEquiv.restrictNormalHom E) hzw
  rw [restrictNormalHom_residueAbsoluteFrobenius (z := z) (E := E),
    restrictNormalHom_residueAbsoluteFrobenius (z := w) (E := E)] at hrestriction
  let : Finite E := Module.finite_of_finite k
  change finiteResidueFrobeniusFromZHat k E z =
    finiteResidueFrobeniusFromZHat k E w at hrestriction
  rw [finiteResidueFrobeniusFromZHat_apply,
    finiteResidueFrobeniusFromZHat_apply] at hrestriction
  have hcoordinate := congrArg Multiplicative.toAdd
    (finiteResidueFrobeniusExponentHom_injective k E hrestriction)
  have hdegree : Module.finrank k E = n := by
    exact finrank_finiteResidueGaloisIntermediateField k n
  simp only [toAdd_ofAdd] at hcoordinate
  change zHatReduction (Module.finrank k E) Module.finrank_pos z.toAdd =
    zHatReduction (Module.finrank k E) Module.finrank_pos w.toAdd at hcoordinate
  have hdiv : n ∣ Module.finrank k E := by simp [hdegree]
  have hcast := congrArg (ZMod.castHom hdiv (ZMod n)) hcoordinate
  rw [zHatReduction_transition hn Module.finrank_pos hdiv z.toAdd,
    zHatReduction_transition hn Module.finrank_pos hdiv w.toAdd] at hcast
  exact hcast

theorem mem_range_algebraMap_iff_frobenius_fixed
    (x : AlgebraicClosure k) :
    x ∈ Set.range (algebraMap k (AlgebraicClosure k)) ↔
      FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k) x = x := by
  constructor
  · rintro ⟨a, rfl⟩
    simp only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
    rw [← map_pow, FiniteField.pow_card]
  · intro hx
    have hxpow : x ^ Fintype.card k = x := by
      simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic] using hx
    let p : k[X] := X ^ Fintype.card k - X
    have hpne : p ≠ 0 := by
      exact Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card
    have hxroot : x ∈ p.rootSet (AlgebraicClosure k) := by
      rw [Polynomial.mem_rootSet_of_ne hpne]
      simp [p, hxpow]
    have hsplits : (p.map (algebraMap k k)).Splits := by
      simpa only [p] using (FiniteField.isSplittingField_sub k k).splits
    have himage := hsplits.image_rootSet
      (Algebra.ofId k (AlgebraicClosure k))
    rw [← himage] at hxroot
    rcases hxroot with ⟨a, _ha, hax⟩
    exact ⟨a, hax⟩

noncomputable def residueAbsoluteFrobeniusRange :
    ClosedSubgroup (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) where
  toSubgroup :=
    (residueAbsoluteFrobenius k (AlgebraicClosure k)).toMonoidHom.range
  isClosed' := by
    change IsClosed
      (Set.range (residueAbsoluteFrobenius k (AlgebraicClosure k)))
    exact (isCompact_range
      (residueAbsoluteFrobenius k
        (AlgebraicClosure k)).continuous_toFun).isClosed

theorem fixedField_residueAbsoluteFrobeniusRange :
    IntermediateField.fixedField
        (residueAbsoluteFrobeniusRange k).toSubgroup = ⊥ := by
  apply le_antisymm
  · intro x hx
    have hfrobenius_mem :
        FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k) ∈
          residueAbsoluteFrobeniusRange k := by
      change FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k) ∈
        (residueAbsoluteFrobenius k
          (AlgebraicClosure k)).toMonoidHom.range
      exact ⟨Multiplicative.ofAdd (1 : ZHat),
        residueAbsoluteFrobenius_one k (AlgebraicClosure k)⟩
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hxFrobenius := hx
      (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))
      hfrobenius_mem
    rw [IntermediateField.mem_bot]
    exact (mem_range_algebraMap_iff_frobenius_fixed k x).mpr hxFrobenius
  · exact bot_le

theorem residueAbsoluteFrobeniusRange_eq_top :
    (residueAbsoluteFrobeniusRange k).toSubgroup = ⊤ := by
  have hfixed := InfiniteGalois.fixingSubgroup_fixedField
    (residueAbsoluteFrobeniusRange k)
  rw [fixedField_residueAbsoluteFrobeniusRange,
    IntermediateField.fixingSubgroup_bot] at hfixed
  exact hfixed.symm

theorem residueAbsoluteFrobenius_algebraicClosure_surjective :
    Function.Surjective
      (residueAbsoluteFrobenius k (AlgebraicClosure k)) := by
  intro sigma
  have hsigma : sigma ∈ (residueAbsoluteFrobeniusRange k).toSubgroup := by
    rw [residueAbsoluteFrobeniusRange_eq_top]
    exact Subgroup.mem_top sigma
  exact hsigma

theorem residueAbsoluteFrobenius_algebraicClosure_bijective :
    Function.Bijective
      (residueAbsoluteFrobenius k (AlgebraicClosure k)) :=
  ⟨residueAbsoluteFrobenius_algebraicClosure_injective k,
    residueAbsoluteFrobenius_algebraicClosure_surjective k⟩

noncomputable def residueAbsoluteFrobeniusMulEquiv :
    ZHatMul ≃* Field.absoluteGaloisGroup k :=
  MulEquiv.ofBijective
    (residueAbsoluteFrobenius k (AlgebraicClosure k)).toMonoidHom
    (residueAbsoluteFrobenius_algebraicClosure_bijective k)

noncomputable def residueAbsoluteFrobeniusEquiv :
    ZHatMul ≃ₜ* Field.absoluteGaloisGroup k where
  toMulEquiv := residueAbsoluteFrobeniusMulEquiv k
  continuous_toFun :=
    (residueAbsoluteFrobenius k
      (AlgebraicClosure k)).continuous_toFun
  continuous_invFun :=
    Continuous.continuous_symm_of_equiv_compact_to_t2
      (f := (residueAbsoluteFrobeniusMulEquiv k).toEquiv)
      (residueAbsoluteFrobenius k
        (AlgebraicClosure k)).continuous_toFun

noncomputable def residueAbsoluteDegree :
    Field.absoluteGaloisGroup k →ₜ* ZHatMul :=
  ContinuousMonoidHom.toContinuousMonoidHom
    (residueAbsoluteFrobeniusEquiv k).symm

@[simp]
theorem residueAbsoluteDegree_frobenius :
    residueAbsoluteDegree k
        (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)) =
      Multiplicative.ofAdd (1 : ZHat) := by
  apply (residueAbsoluteFrobeniusEquiv k).injective
  change (residueAbsoluteFrobeniusEquiv k)
      ((residueAbsoluteFrobeniusEquiv k).symm
        (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))) =
    (residueAbsoluteFrobeniusEquiv k)
      (Multiplicative.ofAdd (1 : ZHat))
  exact ((residueAbsoluteFrobeniusEquiv k).apply_symm_apply
    (show Field.absoluteGaloisGroup k from
      FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))).trans
    (residueAbsoluteFrobenius_one k (AlgebraicClosure k)).symm

theorem finiteResidueFrobeniusIntermediate_residueAbsoluteDegree
    (sigma : Field.absoluteGaloisGroup k)
    (E : FiniteGaloisIntermediateField k (AlgebraicClosure k)) :
    finiteResidueFrobeniusIntermediate k (AlgebraicClosure k) E
        (residueAbsoluteDegree k sigma) =
      AlgEquiv.restrictNormalHom E sigma := by
  calc
    finiteResidueFrobeniusIntermediate k (AlgebraicClosure k) E
        (residueAbsoluteDegree k sigma) =
        AlgEquiv.restrictNormalHom E
          (residueAbsoluteFrobenius k (AlgebraicClosure k)
            (residueAbsoluteDegree k sigma)) :=
      (restrictNormalHom_residueAbsoluteFrobenius
        (k := k) (Omega := AlgebraicClosure k)
        (z := residueAbsoluteDegree k sigma) E).symm
    _ = AlgEquiv.restrictNormalHom E sigma := by
      exact congrArg (AlgEquiv.restrictNormalHom E)
        ((residueAbsoluteFrobeniusEquiv k).apply_symm_apply sigma)

theorem finiteResidueFrobeniusExponentHom_degree_coordinate
    (sigma : Field.absoluteGaloisGroup k)
    (E : FiniteGaloisIntermediateField k (AlgebraicClosure k)) :
    letI : Finite E := Module.finite_of_finite k
    finiteResidueFrobeniusExponentHom k E
        (Multiplicative.ofAdd
          (zHatReduction (Module.finrank k E) Module.finrank_pos
            (residueAbsoluteDegree k sigma).toAdd)) =
      AlgEquiv.restrictNormalHom E sigma := by
  let : Finite E := Module.finite_of_finite k
  exact finiteResidueFrobeniusIntermediate_residueAbsoluteDegree k sigma E

theorem finiteResidueFrobeniusExponentEquiv_symm_restrict
    (sigma : Field.absoluteGaloisGroup k)
    (E : FiniteGaloisIntermediateField k (AlgebraicClosure k)) :
    letI : Finite E := Module.finite_of_finite k
    (finiteResidueFrobeniusExponentEquiv k E).symm
        (AlgEquiv.restrictNormalHom E sigma) =
      Multiplicative.ofAdd
        (zHatReduction (Module.finrank k E) Module.finrank_pos
          (residueAbsoluteDegree k sigma).toAdd) := by
  let : Finite E := Module.finite_of_finite k
  apply (finiteResidueFrobeniusExponentEquiv k E).injective
  rw [(finiteResidueFrobeniusExponentEquiv k E).apply_symm_apply]
  exact (finiteResidueFrobeniusExponentHom_degree_coordinate k sigma E).symm

end
end LocalClassFieldTheory
end


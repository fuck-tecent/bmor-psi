import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book052LocalField
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book054AbstractClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Support

-- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Main
section
namespace ClassFormation

open KummerTheory

open CyclicCohomology

noncomputable section

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

private theorem abstractReciprocity_galois_functionExact
    (K M L : ClosedSubgroup G)
    (hLM : L.toSubgroup ≤ M.toSubgroup)
    (hMK : M.toSubgroup ≤ K.toSubgroup)
    [hLnormal :
      (extensionSubgroup K L (hLM.trans hMK)).Normal]
    [hMnormal : (extensionSubgroup K M hMK).Normal] :
    letI : (extensionSubgroup M L hLM).Normal :=
      transferNormNaturality_intermediateExtension_normal K M L hLM hMK
    Function.Exact
      (MonoidHom.toAdditive (abstractReciprocityInclusion K M L hLM hMK))
      (MonoidHom.toAdditive (abstractReciprocityRestriction K M L hLM hMK)) := by
  let : (extensionSubgroup M L hLM).Normal :=
    transferNormNaturality_intermediateExtension_normal K M L hLM hMK
  intro q
  constructor
  · intro hq
    have hmul : abstractReciprocityRestriction K M L hLM hMK q.toMul = 1 := by
      exact Additive.ofMul.injective (by simpa using hq)
    have hmem : q.toMul ∈
        (abstractReciprocityRestriction K M L hLM hMK).ker := hmul
    rw [abstractReciprocity_galois_exact K M L hLM hMK] at hmem
    obtain ⟨x, hx⟩ := hmem
    refine ⟨Additive.ofMul x, ?_⟩
    exact Additive.toMul.injective hx
  · rintro ⟨x, rfl⟩
    have hmem : abstractReciprocityInclusion K M L hLM hMK x.toMul ∈
        (abstractReciprocityInclusion K M L hLM hMK).range :=
      ⟨x.toMul, rfl⟩
    rw [← abstractReciprocity_galois_exact K M L hLM hMK] at hmem
    exact Additive.ofMul.injective (by simpa using hmem)

private theorem abstractReciprocity_subgroup_card_lt_of_ne_top
    {Q : Type*} [Group Q] [Finite Q] (S : Subgroup Q) (hS : S ≠ ⊤) :
    Nat.card S < Nat.card Q := by
  by_contra hlt
  have hsurj : Function.Surjective S.subtype :=
    (S.subtype_injective.bijective_of_nat_card_le (Nat.le_of_not_gt hlt)).2
  apply hS
  rw [eq_top_iff]
  intro q _
  obtain ⟨s, hs⟩ := hsurj q
  rw [← hs]
  exact s.property

private theorem abstractReciprocity_quotient_card_lt_of_ne_bot
    {Q : Type*} [Group Q] [Finite Q] (S : Subgroup Q) [S.Normal]
    (hS : S ≠ ⊥) :
    Nat.card (Q ⧸ S) < Nat.card Q := by
  by_contra hlt
  have hinj : Function.Injective (QuotientGroup.mk' S) :=
    ((QuotientGroup.mk'_surjective S).bijective_of_nat_card_le
      (Nat.le_of_not_gt hlt)).1
  apply hS
  rw [← QuotientGroup.ker_mk' S]
  exact (MonoidHom.ker_eq_bot_iff (QuotientGroup.mk' S)).2 hinj

private theorem abstractReciprocity_subgroup_eq_top_of_sylow_le
    {B : Type*} [CommGroup B] [Finite B]
    (H : Subgroup B)
    (hSylow : ∀ {p : ℕ} [Fact p.Prime] (P : Sylow p B),
      (P : Subgroup B) ≤ H) :
    H = ⊤ := by
  classical
  apply (Subgroup.index_eq_one (H := H)).1
  apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
  intro p hp hpdvd
  let : Fact p.Prime := ⟨hp⟩
  let quotientMap : B →* B ⧸ H := QuotientGroup.mk' H
  have hquotientMap : Function.Surjective quotientMap :=
    QuotientGroup.mk'_surjective H
  let Q : Sylow p (B ⧸ H) := default
  obtain ⟨P, hP⟩ := Sylow.mapSurjective_surjective
    hquotientMap p Q
  have hmapBot : (P : Subgroup B).map quotientMap = ⊥ := by
    exact (Subgroup.map_eq_bot_iff (P : Subgroup B)).2 (by
      simpa [quotientMap, QuotientGroup.ker_mk'] using hSylow P)
  have hQBot : (Q : Subgroup (B ⧸ H)) = ⊥ := by
    have hco := congrArg (fun S : Sylow p (B ⧸ H) =>
      (S : Subgroup (B ⧸ H))) hP
    simpa [hmapBot] using hco.symm
  exact (Q.ne_bot_of_dvd_card hpdvd) hQBot

private theorem abstractReciprocity_addSubgroup_eq_top_of_exponent_and_sylow_le
    {B : Type*} [AddCommGroup B]
    (d : ℕ) (hd : 0 < d) (hexponent : ∀ b : B, d • b = 0)
    (H : AddSubgroup B)
    (hSylow : ∀ {p : ℕ} [Fact p.Prime]
      (P : Sylow p (Multiplicative B)),
      Subgroup.toAddSubgroup'
        (P : Subgroup (Multiplicative B)) ≤ H) :
    H = ⊤ := by
  apply AddSubgroup.toSubgroup.injective
  apply top_unique
  intro g _
  let b : B := g.toAdd
  have hgfinite : IsOfFinOrder g :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd, by
      apply Multiplicative.toAdd.injective
      simpa [b] using hexponent b⟩
  let C := Subgroup.zpowers g
  let : Fintype C :=
    Fintype.ofEquiv (Fin (orderOf g)) (finEquivZPowers hgfinite)
  let J : Subgroup C := H.toSubgroup.comap C.subtype
  have hJ : J = ⊤ := by
    apply abstractReciprocity_subgroup_eq_top_of_sylow_le J
    intro p _ Q x hx
    have hQp : IsPGroup p ((Q : Subgroup C).map C.subtype) :=
      Q.isPGroup'.map C.subtype
    obtain ⟨P, hQP⟩ := hQp.exists_le_sylow
    have hxmap : (x : Multiplicative B) ∈
        (Q : Subgroup C).map C.subtype :=
      ⟨x, hx, rfl⟩
    exact hSylow P (hQP hxmap)
  let x : C := ⟨g, Subgroup.mem_zpowers g⟩
  have hxJ : x ∈ J := by rw [hJ]; exact Subgroup.mem_top x
  exact hxJ

namespace ValuationData

variable {D : DegreeData G} {A : Rep ℤ G}

private theorem abstractReciprocity_finiteReciprocityHom_diagram
    (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    (K M : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLM : L.toSubgroup ≤ M.field.toSubgroup)
    (hMK : M.field.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L (hLM.trans hMK)).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L (hLM.trans hMK))]
    [hMnormal : (extensionSubgroup K.field M.field hMK).Normal]
    [hMfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field M.field hMK)]
    [hLMnormal : (extensionSubgroup M.field L hLM).Normal]
    [hLMfinite : Finite
      (M.field.toSubgroup ⧸ extensionSubgroup M.field L hLM)] :
    let r₀ := D.finiteReciprocityHom A v hAxiom M L hLM
    let r := D.finiteReciprocityHom A v hAxiom K L (hLM.trans hMK)
    let r₁ := D.finiteReciprocityHom A v hAxiom K M.field hMK
    let i := MonoidHom.toAdditive
      (abstractReciprocityInclusion K.field M.field L hLM hMK)
    let q := MonoidHom.toAdditive
      (abstractReciprocityRestriction K.field M.field L hLM hMK)
    let n := abstractReciprocityNormMap A K.field M.field L hLM hMK
    let p := abstractReciprocityNormProjection A K.field M.field L hLM hMK
    Function.Surjective q ∧
      (∀ x, r (i x) = n (r₀ x)) ∧
      (∀ x, p (r x) = r₁ (q x)) := by
  dsimp only
  let EMK : FiniteAbstractFieldExtension G :=
    { field := M
      base := K
      below := hMK
      finiteQuotient := hMfinite }
  let EKK : FiniteAbstractFieldExtension G :=
    { field := K
      base := K
      below := le_rfl
      finiteQuotient := (FiniteGaloisSubextension.refl K.field).finite }
  let r₀ := D.finiteReciprocityHom A v hAxiom M L hLM
  let r := D.finiteReciprocityHom A v hAxiom K L (hLM.trans hMK)
  let r₁ := D.finiteReciprocityHom A v hAxiom K M.field hMK
  let i := MonoidHom.toAdditive
    (abstractReciprocityInclusion K.field M.field L hLM hMK)
  let q := MonoidHom.toAdditive
    (abstractReciprocityRestriction K.field M.field L hLM hMK)
  let n := abstractReciprocityNormMap A K.field M.field L hLM hMK
  let p := abstractReciprocityNormProjection A K.field M.field L hLM hMK
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x, hx⟩ := abstractReciprocityRestriction_surjective
      K.field M.field L hLM hMK y.toMul
    refine ⟨Additive.ofMul x, ?_⟩
    exact Additive.toMul.injective hx
  have hleft : ∀ x, r (i x) = n (r₀ x) := by
    intro x
    have hcomm := D.finiteReciprocityNaturality_restriction_norm_commutes
      A v hAxiom EMK L L (hLM.trans hMK) hLM le_rfl
    simpa only [r, r₀, n, i, abstractReciprocityNormMap,
      abstractReciprocityInclusion, transferNormNaturalityIntermediateInclusion,
      AddMonoidHom.comp_apply] using
        (congrArg (fun f => f x) hcomm).symm
  have hright : ∀ x, p (r x) = r₁ (q x) := by
    intro x
    have hcomm := D.finiteReciprocityNaturality_restriction_norm_commutes
      A v hAxiom EKK M.field L hMK (hLM.trans hMK) hLM
    rw [finiteReciprocityNaturalityNormMap_sameBase_eq_normProjection,
      finiteReciprocityNaturalityRestriction_sameBase_eq_restriction] at hcomm
    simpa only [r, r₁, p, q, AddMonoidHom.comp_apply] using
      congrArg (fun f => f x) hcomm
  exact ⟨hq, hleft, hright⟩

theorem abstractReciprocity_cyclic_finiteReciprocityHom_bijective
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    (K : FiniteAbstractField G) (L : FiniteGaloisSubextension K.field)
    [hCyclic : IsCyclic L.extensionQuotient] :
    letI : Finite
        (K.field.toSubgroup ⧸
          extensionSubgroup K.field L.field L.below) := L.finite
    Function.Bijective
      (D.finiteReciprocityHom A v hAxiom K L.field L.below) := by
  let : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field L.below) := L.finite
  let S := L.inertiaImage D
  let M := L.maximalUnramifiedSubextension D
  let hLM : L.field.toSubgroup ≤ M.toSubgroup :=
    L.field_le_intermediateField S
  let hMK : M.toSubgroup ≤ K.field.toSubgroup :=
    L.intermediateField_le_base S
  let hLnormal :
      (extensionSubgroup K.field L.field (hLM.trans hMK)).Normal := by
    simpa only using L.normal
  let hLfinite : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field (hLM.trans hMK)) := by
    simpa only using L.finite
  let hMnormal : (extensionSubgroup K.field M hMK).Normal :=
    L.intermediateField_normal S inferInstance
  let hMfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field M hMK) :=
    L.intermediateField_finite S
  let hLMnormal : (extensionSubgroup M L.field hLM).Normal :=
    L.extensionSubgroup_over_intermediate_normal S
  let hLMfinite : Finite
      (M.toSubgroup ⧸ extensionSubgroup M L.field hLM) :=
    L.extension_over_intermediate_finite S
  let hMabsolute : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) M (le_baseField M)) :=
    FiniteGaloisSubextension.finite_extension_trans hMK (le_baseField K.field)
  let MF : FiniteAbstractField G := ⟨M, hMabsolute⟩
  let hLowerCyclic : IsCyclic
      (M.toSubgroup ⧸ extensionSubgroup M L.field hLM) :=
    L.lowerQuotient_isCyclic S
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator
    (α := M.toSubgroup ⧸ extensionSubgroup M L.field hLM)
  let Ecyc : FiniteCyclicSubextension MF :=
    { field := L.field
      below := hLM
      normal := hLMnormal
      finite := hLMfinite
      generator := g
      generates := hg }
  let r₀ := D.finiteReciprocityHom A v hAxiom MF L.field hLM
  let r := D.finiteReciprocityHom A v hAxiom K L.field (hLM.trans hMK)
  let r₁ := D.finiteReciprocityHom A v hAxiom K M hMK
  have hr₀ : Function.Bijective r₀ :=
    v.abstractReciprocity_cyclicTotallyRamified_finiteReciprocityHom_bijective
      hcf hAxiom MF Ecyc
        (L.maximalUnramifiedSubextension_isTotallyRamified D)
  have hr₁ : Function.Bijective r₁ :=
    (v.unramifiedReciprocityEquiv hAxiom K M hMK
      (L.maximalUnramifiedSubextension_isUnramified D)).bijective
  obtain ⟨hpQ, hleft, hright⟩ :=
    abstractReciprocity_finiteReciprocityHom_diagram
      v hAxiom K MF L.field hLM hMK
  exact abstractReciprocity_bijective_of_exact_diagram
    (MonoidHom.toAdditive
      (abstractReciprocityInclusion K.field M L.field hLM hMK))
    (MonoidHom.toAdditive
      (abstractReciprocityRestriction K.field M L.field hLM hMK))
    (abstractReciprocityNormMap A K.field M L.field hLM hMK)
    (abstractReciprocityNormProjection A K.field M L.field hLM hMK)
    r₀ r r₁
    (abstractReciprocity_galois_functionExact K.field M L.field hLM hMK)
    (abstractReciprocity_normQuotient_exact A K.field M L.field hLM hMK)
    hpQ (L.maximalUnramified_normMap_injective A hcf D)
    hleft hright hr₀ hr₁

private theorem abstractReciprocity_finiteReciprocityHom_surjective_of_intermediate
    (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    (K : FiniteAbstractField G) (L : FiniteGaloisSubextension K.field)
    (S : Subgroup L.extensionQuotient) [hSnormal : S.Normal] :
    let M := L.intermediateField S
    let hLM := L.field_le_intermediateField S
    let hMK := L.intermediateField_le_base S
    letI : (extensionSubgroup K.field M hMK).Normal :=
      L.intermediateField_normal S hSnormal
    letI : Finite
        (K.field.toSubgroup ⧸ extensionSubgroup K.field M hMK) :=
      L.intermediateField_finite S
    letI : (extensionSubgroup M L.field hLM).Normal :=
      L.extensionSubgroup_over_intermediate_normal S
    letI : Finite
        (M.toSubgroup ⧸ extensionSubgroup M L.field hLM) :=
      L.extension_over_intermediate_finite S
    letI : Finite ((baseField G).toSubgroup ⧸
        extensionSubgroup (baseField G) M (le_baseField M)) :=
      FiniteGaloisSubextension.finite_extension_trans hMK (le_baseField K.field)
    let MF : FiniteAbstractField G := ⟨M, inferInstance⟩
    Function.Surjective
        (D.finiteReciprocityHom A v hAxiom MF L.field hLM) →
      Function.Surjective
        (D.finiteReciprocityHom A v hAxiom K M hMK) →
      letI : Finite
          (K.field.toSubgroup ⧸
            extensionSubgroup K.field L.field L.below) := L.finite
      Function.Surjective
        (D.finiteReciprocityHom A v hAxiom K L.field L.below) := by
  dsimp only
  let : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field L.below) := L.finite
  let M := L.intermediateField S
  let hLM := L.field_le_intermediateField S
  let hMK := L.intermediateField_le_base S
  let hLnormal :
      (extensionSubgroup K.field L.field (hLM.trans hMK)).Normal := by
    simpa only using L.normal
  let hLfinite : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field (hLM.trans hMK)) := by
    simpa only using L.finite
  let hMnormal : (extensionSubgroup K.field M hMK).Normal :=
    L.intermediateField_normal S hSnormal
  let hMfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field M hMK) :=
    L.intermediateField_finite S
  let hLMnormal : (extensionSubgroup M L.field hLM).Normal :=
    L.extensionSubgroup_over_intermediate_normal S
  let hLMfinite : Finite
      (M.toSubgroup ⧸ extensionSubgroup M L.field hLM) :=
    L.extension_over_intermediate_finite S
  let hMabsolute : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) M (le_baseField M)) :=
    FiniteGaloisSubextension.finite_extension_trans hMK (le_baseField K.field)
  let MF : FiniteAbstractField G := ⟨M, hMabsolute⟩
  intro hr₀ hr₁
  let r₀ := D.finiteReciprocityHom A v hAxiom MF L.field hLM
  let r := D.finiteReciprocityHom A v hAxiom K L.field (hLM.trans hMK)
  let r₁ := D.finiteReciprocityHom A v hAxiom K M hMK
  obtain ⟨hpQ, hleft, hright⟩ :=
    abstractReciprocity_finiteReciprocityHom_diagram
      v hAxiom K MF L.field hLM hMK
  exact abstractReciprocity_surjective_of_exact_diagram
    (MonoidHom.toAdditive
      (abstractReciprocityInclusion K.field M L.field hLM hMK))
    (MonoidHom.toAdditive
      (abstractReciprocityRestriction K.field M L.field hLM hMK))
    (abstractReciprocityNormMap A K.field M L.field hLM hMK)
    (abstractReciprocityNormProjection A K.field M L.field hLM hMK)
    r₀ r r₁
    (abstractReciprocity_normQuotient_exact A K.field M L.field hLM hMK)
    hpQ hleft hright hr₀ hr₁

section SolvableReciprocity


private theorem abstractReciprocity_solvable_finiteReciprocityHom_surjective
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    (K : FiniteAbstractField G) (L : FiniteGaloisSubextension K.field)
    [hsolvable : (Group.IsSolvable) L.extensionQuotient] :
    letI : Finite
        (K.field.toSubgroup ⧸
          extensionSubgroup K.field L.field L.below) := L.finite
    Function.Surjective
      (D.finiteReciprocityHom A v hAxiom K L.field L.below) := by
  classical
  let : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field L.below) := L.finite
  let Q := L.extensionQuotient
  by_cases hcyclic : IsCyclic Q
  · let : IsCyclic Q := hcyclic
    exact (v.abstractReciprocity_cyclic_finiteReciprocityHom_bijective
      hcf hAxiom K L).2
  have hQnotSubsingleton : ¬ Subsingleton Q := by
    intro hQ
    let : Subsingleton Q := hQ
    exact hcyclic inferInstance
  let hQnontrivial : Nontrivial Q :=
    not_subsingleton_iff_nontrivial.mp hQnotSubsingleton
  by_cases hcommutative : IsMulCommutative Q
  · let : IsMulCommutative Q := hcommutative
    obtain ⟨I, hIfinite, _, _, f, _, hfaithful, hfactorCyclic,
        _⟩ := L.exists_cyclicIntermediateFields
    let : Fintype I := hIfinite
    obtain ⟨q, hq⟩ := exists_ne (1 : Q)
    have hnotAll : ¬ ∀ i, f i q = 1 := by
      intro hall
      have hmem : q ∈ ⨅ i, MonoidHom.ker (f i) := by
        rw [Subgroup.mem_iInf]
        intro i
        exact (MonoidHom.mem_ker).2 (hall i)
      rw [hfaithful, Subgroup.mem_bot] at hmem
      exact hq hmem
    push Not at hnotAll
    obtain ⟨i, hi⟩ := hnotAll
    let S := MonoidHom.ker (f i)
    let hSnormal : S.Normal := inferInstance
    have hSneTop : S ≠ ⊤ := by
      intro htop
      have hmem : q ∈ S := by rw [htop]; trivial
      exact hi ((MonoidHom.mem_ker).1 hmem)
    let M := L.intermediateField S
    let N := L.lowerFiniteGalois S
    let U := L.intermediateFiniteGalois S hSnormal
    let hMabsolute : Finite ((baseField G).toSubgroup ⧸
        extensionSubgroup (baseField G) M (le_baseField M)) :=
      FiniteGaloisSubextension.finite_extension_trans
        (L.intermediateField_le_base S) (le_baseField K.field)
    let MF : FiniteAbstractField G := ⟨M, hMabsolute⟩
    let hNsolvable : Group.IsSolvable N.extensionQuotient :=
      Group.isSolvable_of_isSolvable_injective
        (f := (L.lowerQuotientEquiv S).toMonoidHom)
        (L.lowerQuotientEquiv S).injective
    let hUcyclic : IsCyclic U.extensionQuotient := hfactorCyclic i
    let : Finite
        (MF.field.toSubgroup ⧸
          extensionSubgroup MF.field N.field N.below) := N.finite
    let : Finite
        (K.field.toSubgroup ⧸
          extensionSubgroup K.field U.field U.below) := U.finite
    have hNcard : Nat.card N.extensionQuotient < Nat.card Q := by
      calc
        Nat.card N.extensionQuotient = Nat.card S :=
          Nat.card_congr (L.lowerQuotientEquiv S).toEquiv
        _ < Nat.card Q :=
          abstractReciprocity_subgroup_card_lt_of_ne_top S hSneTop
    have hrN : Function.Surjective
        (D.finiteReciprocityHom A v hAxiom MF N.field N.below) :=
      abstractReciprocity_solvable_finiteReciprocityHom_surjective
        v hcf hAxiom MF N
    have hrU : Function.Surjective
        (D.finiteReciprocityHom A v hAxiom K U.field U.below) :=
      (v.abstractReciprocity_cyclic_finiteReciprocityHom_bijective
        hcf hAxiom K U).2
    exact abstractReciprocity_finiteReciprocityHom_surjective_of_intermediate
      v hAxiom K L S hrN hrU
  · let S := commutator Q
    let hSnormal : S.Normal := inferInstance
    have hSneBot : S ≠ ⊥ := by
      intro hbot
      apply hcommutative
      have hcenter : Subgroup.center Q = ⊤ :=
        (commutator_eq_bot_iff_center_eq_top Q).1 hbot
      let hcommGroup : CommGroup Q :=
        Group.commGroupOfCenterEqTop hcenter
      exact ⟨⟨fun x y => hcommGroup.mul_comm x y⟩⟩
    have hSlt : S < ⊤ :=
      Group.IsSolvable.commutator_lt_top_of_nontrivial Q
    let M := L.intermediateField S
    let N := L.lowerFiniteGalois S
    let U := L.intermediateFiniteGalois S hSnormal
    let hMfinite : Finite
        (K.field.toSubgroup ⧸ extensionSubgroup K.field M
          (L.intermediateField_le_base S)) :=
      L.intermediateField_finite S
    let hMabsolute : Finite ((baseField G).toSubgroup ⧸
        extensionSubgroup (baseField G) M (le_baseField M)) :=
      FiniteGaloisSubextension.finite_extension_trans
        (L.intermediateField_le_base S) (le_baseField K.field)
    let MF : FiniteAbstractField G := ⟨M, hMabsolute⟩
    let hNsolvable : Group.IsSolvable N.extensionQuotient :=
      Group.isSolvable_of_isSolvable_injective
        (f := (L.lowerQuotientEquiv S).toMonoidHom)
        (L.lowerQuotientEquiv S).injective
    let hUpperSolvable : Group.IsSolvable (L.upperQuotient S) := by
      change Group.IsSolvable (Q ⧸ S)
      infer_instance
    let hUsolvable : Group.IsSolvable U.extensionQuotient :=
      Group.isSolvable_of_isSolvable_injective
        (f := (L.upperQuotientEquiv S).symm.toMonoidHom)
        (L.upperQuotientEquiv S).symm.injective
    let : Finite
        (MF.field.toSubgroup ⧸
          extensionSubgroup MF.field N.field N.below) := N.finite
    let : Finite
        (K.field.toSubgroup ⧸
          extensionSubgroup K.field U.field U.below) := U.finite
    have hNcard : Nat.card N.extensionQuotient < Nat.card Q := by
      calc
        Nat.card N.extensionQuotient = Nat.card S :=
          Nat.card_congr (L.lowerQuotientEquiv S).toEquiv
        _ < Nat.card Q :=
          abstractReciprocity_subgroup_card_lt_of_ne_top S hSlt.ne
    have hUcard : Nat.card U.extensionQuotient < Nat.card Q := by
      calc
        Nat.card U.extensionQuotient = Nat.card (Q ⧸ S) :=
          Nat.card_congr (L.upperQuotientEquiv S).symm.toEquiv
        _ < Nat.card Q :=
          abstractReciprocity_quotient_card_lt_of_ne_bot S hSneBot
    have hrN : Function.Surjective
        (D.finiteReciprocityHom A v hAxiom MF N.field N.below) :=
      abstractReciprocity_solvable_finiteReciprocityHom_surjective
        v hcf hAxiom MF N
    have hrU : Function.Surjective
        (D.finiteReciprocityHom A v hAxiom K U.field U.below) :=
      abstractReciprocity_solvable_finiteReciprocityHom_surjective
        v hcf hAxiom K U
    exact abstractReciprocity_finiteReciprocityHom_surjective_of_intermediate
      v hAxiom K L S hrN hrU
termination_by Nat.card L.extensionQuotient
decreasing_by all_goals assumption

end SolvableReciprocity

theorem abstractReciprocity_finiteReciprocityHom_surjective
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    (K : FiniteAbstractField G) (L : FiniteGaloisSubextension K.field) :
    letI : Finite
        (K.field.toSubgroup ⧸
          extensionSubgroup K.field L.field L.below) := L.finite
    Function.Surjective
      (D.finiteReciprocityHom A v hAxiom K L.field L.below) := by
  classical
  let : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field L.below) := L.finite
  let r := D.finiteReciprocityHom A v hAxiom K L.field L.below
  apply (AddMonoidHom.range_eq_top (f := r)).1
  have hdegreePos : 0 < (L.toFiniteAbstractExtension.degree : ℕ) :=
    L.toFiniteAbstractExtension.degree.property
  apply abstractReciprocity_addSubgroup_eq_top_of_exponent_and_sylow_le
    (L.toFiniteAbstractExtension.degree : ℕ) hdegreePos
    (finiteNormQuotient_degree_nsmul_eq_zero
      A L.toFiniteAbstractExtension) r.range
  intro p _ Ptarget x hx
  let Psource : Sylow p L.extensionQuotient := default
  let S : Subgroup L.extensionQuotient :=
    (Psource : Subgroup L.extensionQuotient)
  let M := L.intermediateField S
  let hLM := L.field_le_intermediateField S
  let hMK := L.intermediateField_le_base S
  let N := L.lowerFiniteGalois S
  let hMfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field M hMK) :=
    L.intermediateField_finite S
  let hLMnormal : (extensionSubgroup M L.field hLM).Normal :=
    L.extensionSubgroup_over_intermediate_normal S
  let hLMfinite : Finite
      (M.toSubgroup ⧸ extensionSubgroup M L.field hLM) :=
    L.extension_over_intermediate_finite S
  let hMabsolute : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) M (le_baseField M)) :=
    FiniteGaloisSubextension.finite_extension_trans hMK (le_baseField K.field)
  let MF : FiniteAbstractField G := ⟨M, hMabsolute⟩
  let EMK : FiniteAbstractFieldExtension G :=
    { field := MF
      base := K
      below := hMK
      finiteQuotient := hMfinite }
  let hNsolvable : Group.IsSolvable N.extensionQuotient :=
    L.abstractReciprocity_sylow_lowerQuotient_isSolvable Psource
  let rLower := D.finiteReciprocityHom A v hAxiom MF L.field hLM
  have hrLower : Function.Surjective rLower :=
    abstractReciprocity_solvable_finiteReciprocityHom_surjective
      v hcf hAxiom MF N
  have hxNsmul :=
    L.abstractReciprocity_sylowAddSubgroup_le_intermediateDegree_nsmul_range
      Psource Ptarget hx
  obtain ⟨y, hy⟩ := hxNsmul
  obtain ⟨g, hg⟩ := hrLower
    (L.intermediateNormQuotientInclusion A S y)
  refine ⟨MonoidHom.toAdditive
    (finiteReciprocityNaturalityRestriction K.field M L.field L.field
      L.below hLM hMK le_rfl) g, ?_⟩
  have hcomm := D.finiteReciprocityNaturality_restriction_norm_commutes
    A v hAxiom EMK L.field L.field
      L.below hLM le_rfl
  have hrecip : r (MonoidHom.toAdditive
        (finiteReciprocityNaturalityRestriction K.field M L.field L.field
          L.below hLM hMK le_rfl) g) =
      L.intermediateNormMap A S (rLower g) := by
    change r (MonoidHom.toAdditive
        (finiteReciprocityNaturalityRestriction K.field M L.field L.field
          L.below hLM hMK le_rfl) g) =
      finiteReciprocityNaturalityNormMap A K.field M L.field L.field
        L.below hLM hMK le_rfl (rLower g)
    simpa only [r, rLower, AddMonoidHom.comp_apply] using
      (congrArg (fun f => f g) hcomm).symm
  exact hrecip.trans ((congrArg (L.intermediateNormMap A S) hg).trans
    ((L.intermediateNormMap_comp_inclusion A S y).trans hy))

theorem abstractReciprocity_abelian_finiteReciprocityHom_injective
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    (K : FiniteAbstractField G) (L : FiniteGaloisSubextension K.field)
    [hcommutative : IsMulCommutative L.extensionQuotient] :
    letI : Finite
        (K.field.toSubgroup ⧸
          extensionSubgroup K.field L.field L.below) := L.finite
    Function.Injective
      (D.finiteReciprocityHom A v hAxiom K L.field L.below) := by
  classical
  let : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field L.below) := L.finite
  let EKK : FiniteAbstractFieldExtension G :=
    { field := K
      base := K
      below := le_rfl
      finiteQuotient := (FiniteGaloisSubextension.refl K.field).finite }
  obtain ⟨I, hIfinite, _, _, f, _, hfaithful, hfactorCyclic,
      _⟩ := L.exists_cyclicIntermediateFields
  let : Fintype I := hIfinite
  rw [injective_iff_map_eq_zero]
  intro q hq
  have hrestriction (i : I) :
      L.upperRestrictionHom (MonoidHom.ker (f i)) q.toMul = 1 := by
    let S := MonoidHom.ker (f i)
    let hSnormal : S.Normal := inferInstance
    let M := L.intermediateField S
    let hLM := L.field_le_intermediateField S
    let hMK := L.intermediateField_le_base S
    let U := L.intermediateFiniteGalois S hSnormal
    let hMnormal : (extensionSubgroup K.field M hMK).Normal :=
      L.intermediateField_normal S hSnormal
    let hMfinite : Finite
        (K.field.toSubgroup ⧸ extensionSubgroup K.field M hMK) :=
      L.intermediateField_finite S
    let hUcyclic : IsCyclic U.extensionQuotient := hfactorCyclic i
    let rFactor := D.finiteReciprocityHom A v hAxiom K M hMK
    have hrFactor : Function.Injective rFactor :=
      (v.abstractReciprocity_cyclic_finiteReciprocityHom_bijective
        hcf hAxiom K U).1
    have hcomm := D.finiteReciprocityNaturality_restriction_norm_commutes
      A v hAxiom EKK M L.field hMK L.below hLM
    rw [finiteReciprocityNaturalityNormMap_sameBase_eq_normProjection,
      finiteReciprocityNaturalityRestriction_sameBase_eq_restriction] at hcomm
    have hzero : rFactor (MonoidHom.toAdditive
        (abstractReciprocityRestriction K.field M L.field hLM hMK) q) = 0 := by
      calc
        rFactor (MonoidHom.toAdditive
            (abstractReciprocityRestriction K.field M L.field hLM hMK) q) =
            abstractReciprocityNormProjection A K.field M L.field hLM hMK
              (D.finiteReciprocityHom A v hAxiom
                K L.field L.below q) := by
                  simpa only [rFactor, AddMonoidHom.comp_apply] using
                    (congrArg (fun h => h q) hcomm).symm
        _ = 0 := by rw [hq, map_zero]
    have hadd : MonoidHom.toAdditive
        (abstractReciprocityRestriction K.field M L.field hLM hMK) q = 0 := by
      apply hrFactor
      simpa only [map_zero] using hzero
    have hbridge (z : L.extensionQuotient) :
        L.upperRestrictionHom S z =
          abstractReciprocityRestriction K.field M L.field hLM hMK z := by
      refine QuotientGroup.induction_on z ?_
      intro k
      rw [L.upperRestrictionHom_mk,
        abstractReciprocityRestriction_mk]
    have hmul :
        abstractReciprocityRestriction K.field M L.field hLM hMK q.toMul = 1 :=
      congrArg Additive.toMul hadd
    exact (hbridge (show L.extensionQuotient from q.toMul)).trans hmul
  have hqone : q.toMul = 1 :=
    (L.upperRestrictionHom_jointlyFaithful f hfaithful q.toMul).1
      hrestriction
  exact Additive.toMul.injective (by simpa using hqone)

theorem abstractReciprocity_abelianizedReciprocity_bijective
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    (K : FiniteAbstractField G) (L : FiniteGaloisSubextension K.field) :
    letI : Finite
        (K.field.toSubgroup ⧸
          extensionSubgroup K.field L.field L.below) := L.finite
    Function.Bijective
      (D.transferNormNaturalityAbelianizedReciprocity
        A v hAxiom K L.field L.below) := by
  classical
  let : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field L.below) := L.finite
  let Q := L.extensionQuotient
  let S := commutator Q
  let hSnormal : S.Normal := inferInstance
  let M := L.intermediateField S
  let hLM := L.field_le_intermediateField S
  let hMK := L.intermediateField_le_base S
  let U := L.intermediateFiniteGalois S hSnormal
  let hMnormal : (extensionSubgroup K.field M hMK).Normal :=
    L.intermediateField_normal S hSnormal
  let hMfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field M hMK) :=
    L.intermediateField_finite S
  let EKK : FiniteAbstractFieldExtension G :=
    { field := K
      base := K
      below := le_rfl
      finiteQuotient := (FiniteGaloisSubextension.refl K.field).finite }
  let upperEquiv := L.upperQuotientEquiv S
  let hUpperCommutative : IsMulCommutative (Q ⧸ S) := by
    dsimp only [S]
    exact
      (Subgroup.Normal.quotient_commutative_iff_commutator_le).2 le_rfl
  let hUcommutative : IsMulCommutative U.extensionQuotient :=
    ⟨⟨fun x y => by
      obtain ⟨x', rfl⟩ := upperEquiv.surjective x
      obtain ⟨y', rfl⟩ := upperEquiv.surjective y
      calc
        upperEquiv x' * upperEquiv y' =
            upperEquiv (x' * y') := (map_mul upperEquiv x' y').symm
        _ = upperEquiv (y' * x') := congrArg upperEquiv
          (Std.Commutative.comm
            (op := fun a b : Q ⧸ S => a * b) x' y')
        _ = upperEquiv y' * upperEquiv x' := map_mul upperEquiv y' x'⟩⟩
  let factor := D.transferNormNaturalityAbelianizedReciprocity
    A v hAxiom K L.field L.below
  let r := D.finiteReciprocityHom A v hAxiom K L.field L.below
  let p := abstractReciprocityNormProjection A K.field M L.field hLM hMK
  let rAb := D.finiteReciprocityHom A v hAxiom K M hMK
  have hrAb : Function.Injective rAb :=
    v.abstractReciprocity_abelian_finiteReciprocityHom_injective
      hcf hAxiom K U
  have hrestrictionEq (q : Q) :
      abstractReciprocityRestriction K.field M L.field hLM hMK q =
        L.abelianRestrictionHom q := by
    refine QuotientGroup.induction_on q ?_
    intro k
    rw [abstractReciprocityRestriction_mk]
    rfl
  have hright (q : Q) :
      p (r (Additive.ofMul q)) =
        rAb (Additive.ofMul (L.abelianRestrictionHom q)) := by
    have hcomm := D.finiteReciprocityNaturality_restriction_norm_commutes
      A v hAxiom EKK M L.field hMK L.below hLM
    rw [finiteReciprocityNaturalityNormMap_sameBase_eq_normProjection,
      finiteReciprocityNaturalityRestriction_sameBase_eq_restriction] at hcomm
    have hq := congrArg (fun h => h (Additive.ofMul q)) hcomm
    calc
      p (r (Additive.ofMul q)) =
          rAb (Additive.ofMul
            (abstractReciprocityRestriction K.field M L.field hLM hMK q)) := by
        change
          p (r (Additive.ofMul q)) =
            rAb (Additive.ofMul
              (abstractReciprocityRestriction K.field M L.field hLM hMK q)) at hq
        exact hq
      _ = rAb (Additive.ofMul (L.abelianRestrictionHom q)) := by
        rw [hrestrictionEq]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    change factor (Additive.ofMul z.toMul) = 0 at hz
    change Additive.ofMul z.toMul = 0
    revert hz
    refine QuotientGroup.induction_on z.toMul ?_
    intro q hz
    have hrq : r (Additive.ofMul q) = 0 := by
      calc
        r (Additive.ofMul q) =
            factor (Additive.ofMul (Group.Abelianization.of q)) :=
          (D.transferNormNaturalityAbelianizedReciprocity_of
            A v hAxiom K L.field L.below q).symm
        _ = 0 := by
          change factor (Additive.ofMul (Group.Abelianization.of q)) = 0 at hz
          exact hz
    have hcommutator : q ∈ commutator Q :=
      (abstractReciprocity_abelianReduction_kernel
        L p r rAb hright hrAb q).1 hrq
    have hof : Group.Abelianization.of q = 1 :=
      (QuotientGroup.eq_one_iff q).2 hcommutator
    change Additive.ofMul (Group.Abelianization.of q) = Additive.ofMul 1
    exact congrArg Additive.ofMul hof
  · intro b
    obtain ⟨q, hq⟩ :=
      v.abstractReciprocity_finiteReciprocityHom_surjective
        hcf hAxiom K L b
    refine ⟨Additive.ofMul (Group.Abelianization.of q.toMul), ?_⟩
    calc
      factor (Additive.ofMul (Group.Abelianization.of q.toMul)) =
          r (Additive.ofMul q.toMul) :=
        D.transferNormNaturalityAbelianizedReciprocity_of
          A v hAxiom K L.field L.below q.toMul
      _ = r q := by rw [ofMul_toMul]
      _ = b := hq

end ValuationData

namespace DegreeData

noncomputable def abstractReciprocityEquiv
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) (L : FiniteGaloisSubextension K.field) :
    letI : Finite
        (K.field.toSubgroup ⧸
          extensionSubgroup K.field L.field L.below) := L.finite
    Additive (Group.Abelianization L.extensionQuotient) ≃+
      FiniteNormQuotient A K.field L.field L.below := by
  letI : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field L.below) := L.finite
  let hAxiom := v.classFieldAxiom_implies_unramifiedUnitCohomology hcf
  exact AddEquiv.ofBijective
    (D.transferNormNaturalityAbelianizedReciprocity
      A v hAxiom K L.field L.below)
    (v.abstractReciprocity_abelianizedReciprocity_bijective
      hcf hAxiom K L)

@[simp]
theorem abstractReciprocityEquiv_apply_of
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) (L : FiniteGaloisSubextension K.field)
    (q : L.extensionQuotient) :
    letI : Finite
        (K.field.toSubgroup ⧸
          extensionSubgroup K.field L.field L.below) := L.finite
    D.abstractReciprocityEquiv A v hcf K L
        (Additive.ofMul (Group.Abelianization.of q)) =
      D.finiteReciprocityHom A v (v.classFieldAxiom_implies_unramifiedUnitCohomology hcf)
        K L.field L.below
        (Additive.ofMul q) := by
  let : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field L.below) := L.finite
  exact D.transferNormNaturalityAbelianizedReciprocity_of
    A v (v.classFieldAxiom_implies_unramifiedUnitCohomology hcf) K L.field L.below
      q

noncomputable def normResidueSymbol
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) (L : FiniteGaloisSubextension K.field) :
    letI : Finite
        (K.field.toSubgroup ⧸
          extensionSubgroup K.field L.field L.below) := L.finite
    FiniteNormQuotient A K.field L.field L.below ≃+
      Additive (Group.Abelianization L.extensionQuotient) := by
  letI : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field L.below) := L.finite
  exact (D.abstractReciprocityEquiv A v hcf K L).symm

@[simp]
theorem normResidueSymbol_finiteReciprocityHom
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) (L : FiniteGaloisSubextension K.field)
    (q : L.extensionQuotient) :
    letI : Finite
        (K.field.toSubgroup ⧸
          extensionSubgroup K.field L.field L.below) := L.finite
    D.normResidueSymbol A v hcf K L
        (D.finiteReciprocityHom A v (v.classFieldAxiom_implies_unramifiedUnitCohomology hcf)
          K L.field L.below
          (Additive.ofMul q)) =
      Additive.ofMul (Group.Abelianization.of q) := by
  let : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field L.below) := L.finite
  rw [← D.abstractReciprocityEquiv_apply_of A v hcf K L q]
  exact (D.abstractReciprocityEquiv A v hcf K L).symm_apply_apply _

@[simp]
theorem abstractReciprocity_normResidueSymbol
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) (L : FiniteGaloisSubextension K.field) :
    letI : Finite
        (K.field.toSubgroup ⧸
          extensionSubgroup K.field L.field L.below) := L.finite
    ∀ a : FiniteNormQuotient A K.field L.field L.below,
    D.abstractReciprocityEquiv A v hcf K L
        (D.normResidueSymbol A v hcf K L a) = a := by
  let : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field L.below) := L.finite
  intro a
  exact (D.abstractReciprocityEquiv A v hcf K L).apply_symm_apply a

end DegreeData

noncomputable section

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

private theorem normResidueNaturality_symm_naturality
    {Q B Q' B' : Type*}
    [AddCommGroup Q] [AddCommGroup B]
    [AddCommGroup Q'] [AddCommGroup B']
    (r : Q ≃+ B) (r' : Q' ≃+ B')
    (q : Q →+ Q') (b : B →+ B')
    (h : b.comp r.toAddMonoidHom =
      r'.toAddMonoidHom.comp q) :
    q.comp r.symm.toAddMonoidHom =
      r'.symm.toAddMonoidHom.comp b := by
  apply AddMonoidHom.ext
  intro x
  apply r'.injective
  change r' (q (r.symm x)) = r' (r'.symm (b x))
  rw [r'.apply_symm_apply]
  have hx := DFunLike.congr_fun h (r.symm x)
  change b (r (r.symm x)) = r' (q (r.symm x)) at hx
  rw [r.apply_symm_apply] at hx
  exact hx.symm

def normResidueNaturalityAbelianizedRestriction
    {G : Type*} [Group G] [TopologicalSpace G]
    (K K' L L' : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hL'K' : L'.toSubgroup ≤ K'.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    (hL'L : L'.toSubgroup ≤ L.toSubgroup)
    [hLnormal : (extensionSubgroup K L hLK).Normal]
    [hL'normal : (extensionSubgroup K' L' hL'K').Normal] :
    Group.Abelianization
        (K'.toSubgroup ⧸ extensionSubgroup K' L' hL'K') →*
      Group.Abelianization (K.toSubgroup ⧸ extensionSubgroup K L hLK) :=
  Group.Abelianization.map
    (finiteReciprocityNaturalityRestriction K K' L L' hLK hL'K' hK'K hL'L)

@[simp]
theorem normResidueNaturalityAbelianizedRestriction_of_mk
    {G : Type*} [Group G] [TopologicalSpace G]
    (K K' L L' : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hL'K' : L'.toSubgroup ≤ K'.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    (hL'L : L'.toSubgroup ≤ L.toSubgroup)
    [hLnormal : (extensionSubgroup K L hLK).Normal]
    [hL'normal : (extensionSubgroup K' L' hL'K').Normal]
    (k' : K'.toSubgroup) :
    normResidueNaturalityAbelianizedRestriction K K' L L'
        hLK hL'K' hK'K hL'L
        (Group.Abelianization.of (QuotientGroup.mk k')) =
      Group.Abelianization.of
        (QuotientGroup.mk (Subgroup.inclusion hK'K k')) := by
  change
    (Group.Abelianization.lift
      (Group.Abelianization.of.comp
        (finiteReciprocityNaturalityRestriction K K' L L'
          hLK hL'K' hK'K hL'L)))
        (Group.Abelianization.of (QuotientGroup.mk k')) = _
  rw [Group.Abelianization.lift_apply_of]
  rfl

def normResidueNaturalityNormRestrictionPairMap
    (A : Rep ℤ G)
    (K K' L L' : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hL'K' : L'.toSubgroup ≤ K'.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    (hL'L : L'.toSubgroup ≤ L.toSubgroup)
    [hLnormal : (extensionSubgroup K L hLK).Normal]
    [hL'normal : (extensionSubgroup K' L' hL'K').Normal]
    [hLKfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    [hL'K'finite : Finite
      (K'.toSubgroup ⧸ extensionSubgroup K' L' hL'K')]
    [hK'Kfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K K' hK'K)] :
    Additive (Group.Abelianization
        (K'.toSubgroup ⧸ extensionSubgroup K' L' hL'K')) ×
        FiniteNormQuotient A K' L' hL'K' →+
      Additive (Group.Abelianization
        (K.toSubgroup ⧸ extensionSubgroup K L hLK)) ×
        FiniteNormQuotient A K L hLK :=
  AddMonoidHom.prodMap
    (MonoidHom.toAdditive
      (normResidueNaturalityAbelianizedRestriction K K' L L'
        hLK hL'K' hK'K hL'L))
    (finiteReciprocityNaturalityNormMap A K K' L L'
      hLK hL'K' hK'K hL'L)

@[simp]
theorem normResidueNaturalityNormRestrictionPairMap_on_representatives
    (A : Rep ℤ G)
    (K K' L L' : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hL'K' : L'.toSubgroup ≤ K'.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    (hL'L : L'.toSubgroup ≤ L.toSubgroup)
    [hLnormal : (extensionSubgroup K L hLK).Normal]
    [hL'normal : (extensionSubgroup K' L' hL'K').Normal]
    [hLKfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    [hL'K'finite : Finite
      (K'.toSubgroup ⧸ extensionSubgroup K' L' hL'K')]
    [hK'Kfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K K' hK'K)]
    (k' : K'.toSubgroup) (a : ambientFixedAddSubgroup A K') :
    normResidueNaturalityNormRestrictionPairMap A K K' L L'
        hLK hL'K' hK'K hL'L
        (Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk k')),
          finiteNormClass A K' L' hL'K' a) =
      (Additive.ofMul
          (Group.Abelianization.of
            (QuotientGroup.mk (Subgroup.inclusion hK'K k'))),
        finiteNormClass A K L hLK (relativeNorm A K K' hK'K a)) := by
  ext
  · exact normResidueNaturalityAbelianizedRestriction_of_mk
      K K' L L' hLK hL'K' hK'K hL'L k'
  · exact finiteReciprocityNaturalityNormMap_finiteNormClass A K K' L L'
      hLK hL'K' hK'K hL'L a

noncomputable def normResidueNaturalityAbelianizedConjugation
    {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup) (s : G)
    [hLnormal : (extensionSubgroup K L hLK).Normal] :
    Group.Abelianization (K.toSubgroup ⧸ extensionSubgroup K L hLK) ≃*
      Group.Abelianization
        ((conjugateClosedSubgroup K s).toSubgroup ⧸
          extensionSubgroup (conjugateClosedSubgroup K s)
            (conjugateClosedSubgroup L s)
            (conjugateClosedSubgroup_mono hLK s)) :=
  (finiteReciprocityNaturalityConjugation K L hLK s).abelianizationCongr

@[simp]
theorem normResidueNaturalityAbelianizedConjugation_of_mk
    {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup) (s : G)
    [hLnormal : (extensionSubgroup K L hLK).Normal]
    (k : K.toSubgroup) :
    normResidueNaturalityAbelianizedConjugation K L hLK s
        (Group.Abelianization.of (QuotientGroup.mk k)) =
      Group.Abelianization.of
        (QuotientGroup.mk (conjugateSubgroupEquiv K s k)) := by
  calc
    normResidueNaturalityAbelianizedConjugation K L hLK s
        (Group.Abelianization.of (QuotientGroup.mk k)) =
      Group.Abelianization.of
        (finiteReciprocityNaturalityConjugation K L hLK s (QuotientGroup.mk k)) :=
      abelianizationCongr_of (finiteReciprocityNaturalityConjugation K L hLK s)
        (QuotientGroup.mk k)
    _ = Group.Abelianization.of
        (QuotientGroup.mk (conjugateSubgroupEquiv K s k)) := by
      rw [finiteReciprocityNaturalityConjugation_mk]

def normResidueNaturalityConjugationPairMap
    [ContinuousMul G]
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup) (s : G)
    [hLnormal : (extensionSubgroup K L hLK).Normal]
    [hLfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    let hConjLK := conjugateClosedSubgroup_mono hLK s
    letI : Finite ((conjugateClosedSubgroup K s).toSubgroup ⧸
        extensionSubgroup (conjugateClosedSubgroup K s)
          (conjugateClosedSubgroup L s) hConjLK) :=
      finite_conjugateExtension K L hLK s
    Additive (Group.Abelianization
        (K.toSubgroup ⧸ extensionSubgroup K L hLK)) ×
        FiniteNormQuotient A K L hLK →+
      Additive (Group.Abelianization
        ((conjugateClosedSubgroup K s).toSubgroup ⧸
          extensionSubgroup (conjugateClosedSubgroup K s)
            (conjugateClosedSubgroup L s) hConjLK)) ×
        FiniteNormQuotient A (conjugateClosedSubgroup K s)
          (conjugateClosedSubgroup L s) hConjLK := by
  dsimp only
  letI : Finite ((conjugateClosedSubgroup K s).toSubgroup ⧸
      extensionSubgroup (conjugateClosedSubgroup K s)
        (conjugateClosedSubgroup L s)
        (conjugateClosedSubgroup_mono hLK s)) :=
    finite_conjugateExtension K L hLK s
  exact AddMonoidHom.prodMap
    (MonoidHom.toAdditive
      (normResidueNaturalityAbelianizedConjugation K L hLK s).toMonoidHom)
    (finiteReciprocityNaturalityConjugationNormMap A K L hLK s)

@[simp]
theorem normResidueNaturalityConjugationPairMap_on_representatives
    [ContinuousMul G]
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup) (s : G)
    [hLnormal : (extensionSubgroup K L hLK).Normal]
    [hLfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (k : K.toSubgroup) (a : ambientFixedAddSubgroup A K) :
    let hConjLK := conjugateClosedSubgroup_mono hLK s
    letI : Finite ((conjugateClosedSubgroup K s).toSubgroup ⧸
        extensionSubgroup (conjugateClosedSubgroup K s)
          (conjugateClosedSubgroup L s) hConjLK) :=
      finite_conjugateExtension K L hLK s
    normResidueNaturalityConjugationPairMap A K L hLK s
        (Additive.ofMul (Group.Abelianization.of (QuotientGroup.mk k)),
          finiteNormClass A K L hLK a) =
      (Additive.ofMul
          (Group.Abelianization.of
            (QuotientGroup.mk (conjugateSubgroupEquiv K s k))),
        finiteNormClass A (conjugateClosedSubgroup K s)
          (conjugateClosedSubgroup L s) hConjLK
          (conjugateFixedElement A K s a)) := by
  dsimp only
  let : Finite ((conjugateClosedSubgroup K s).toSubgroup ⧸
      extensionSubgroup (conjugateClosedSubgroup K s)
        (conjugateClosedSubgroup L s)
        (conjugateClosedSubgroup_mono hLK s)) :=
    finite_conjugateExtension K L hLK s
  ext
  · exact normResidueNaturalityAbelianizedConjugation_of_mk K L hLK s k
  · exact finiteReciprocityNaturalityConjugationNormMap_finiteNormClass
      A K L hLK s a

def normResidueNaturalityTransferInclusionPairMap
    (A : Rep ℤ G) (K K' L : ClosedSubgroup G)
    (hLK' : L.toSubgroup ≤ K'.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    [hLnormal :
      (extensionSubgroup K L (hLK'.trans hK'K)).Normal]
    [hLfinite : Finite
      (K.toSubgroup ⧸
        extensionSubgroup K L (hLK'.trans hK'K))] :
    letI : (extensionSubgroup K' L hLK').Normal :=
      transferNormNaturality_intermediateExtension_normal K K' L hLK' hK'K
    letI : Finite
        (K'.toSubgroup ⧸ extensionSubgroup K' L hLK') :=
      Finite.of_injective
        (transferNormNaturalityIntermediateInclusion K K' L hLK' hK'K)
        (transferNormNaturalityIntermediateInclusion_injective
          K K' L hLK' hK'K)
    Additive (Group.Abelianization
        (K.toSubgroup ⧸
          extensionSubgroup K L (hLK'.trans hK'K))) ×
        FiniteNormQuotient A K L (hLK'.trans hK'K) →+
      Additive (Group.Abelianization
        (K'.toSubgroup ⧸ extensionSubgroup K' L hLK')) ×
        FiniteNormQuotient A K' L hLK' := by
  letI : (extensionSubgroup K' L hLK').Normal :=
    transferNormNaturality_intermediateExtension_normal K K' L hLK' hK'K
  letI : Finite
      (K'.toSubgroup ⧸ extensionSubgroup K' L hLK') :=
    Finite.of_injective
      (transferNormNaturalityIntermediateInclusion K K' L hLK' hK'K)
      (transferNormNaturalityIntermediateInclusion_injective
        K K' L hLK' hK'K)
  exact AddMonoidHom.prodMap
    (MonoidHom.toAdditive
      (transferNormNaturalityTransfer K K' L hLK' hK'K))
    (transferNormNaturalityNormQuotientInclusion A K K' L hLK' hK'K)

@[simp]
theorem normResidueNaturalityTransferInclusionPairMap_on_representatives
    (A : Rep ℤ G) (K K' L : ClosedSubgroup G)
    (hLK' : L.toSubgroup ≤ K'.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    [hLnormal :
      (extensionSubgroup K L (hLK'.trans hK'K)).Normal]
    [hLfinite : Finite
      (K.toSubgroup ⧸
        extensionSubgroup K L (hLK'.trans hK'K))]
    (σ : K.toSubgroup ⧸
      extensionSubgroup K L (hLK'.trans hK'K))
    (a : ambientFixedAddSubgroup A K) :
    letI : (extensionSubgroup K' L hLK').Normal :=
      transferNormNaturality_intermediateExtension_normal K K' L hLK' hK'K
    letI : Finite
        (K'.toSubgroup ⧸ extensionSubgroup K' L hLK') :=
      Finite.of_injective
        (transferNormNaturalityIntermediateInclusion K K' L hLK' hK'K)
        (transferNormNaturalityIntermediateInclusion_injective
          K K' L hLK' hK'K)
    normResidueNaturalityTransferInclusionPairMap A K K' L hLK' hK'K
        (Additive.ofMul (Group.Abelianization.of σ),
          finiteNormClass A K L (hLK'.trans hK'K) a) =
      (Additive.ofMul
          (transferNormNaturalityTransfer K K' L hLK' hK'K
            (Group.Abelianization.of σ)),
        finiteNormClass A K' L hLK'
          (fixedFieldInclusion A K K' hK'K a)) := by
  let : (extensionSubgroup K' L hLK').Normal :=
    transferNormNaturality_intermediateExtension_normal K K' L hLK' hK'K
  let : Finite
      (K'.toSubgroup ⧸ extensionSubgroup K' L hLK') :=
    Finite.of_injective
      (transferNormNaturalityIntermediateInclusion K K' L hLK' hK'K)
      (transferNormNaturalityIntermediateInclusion_injective
        K K' L hLK' hK'K)
  ext
  · rfl
  · exact transferNormNaturality_normQuotientInclusion_finiteNormClass
      A K K' L hLK' hK'K a

namespace DegreeData

theorem normResidueNaturality_norm_restriction
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (T : FiniteAbstractFieldExtension G) (L L' : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ T.base.field.toSubgroup)
    (hL'K' : L'.toSubgroup ≤ T.field.field.toSubgroup)
    (hL'L : L'.toSubgroup ≤ L.toSubgroup)
    [hLnormal : (extensionSubgroup T.base.field L hLK).Normal]
    [hL'normal : (extensionSubgroup T.field.field L' hL'K').Normal]
    [hLKfinite : Finite
      (T.base.field.toSubgroup ⧸ extensionSubgroup T.base.field L hLK)]
    [hL'K'finite : Finite
      (T.field.field.toSubgroup ⧸
        extensionSubgroup T.field.field L' hL'K')] :
    let E : FiniteGaloisSubextension T.base.field :=
      ⟨L, hLK, hLnormal, hLKfinite⟩
    let E' : FiniteGaloisSubextension T.field.field :=
      ⟨L', hL'K', hL'normal, hL'K'finite⟩
    (MonoidHom.toAdditive
        (normResidueNaturalityAbelianizedRestriction
          T.base.field T.field.field L L'
          hLK hL'K' T.below hL'L)).comp
      (D.normResidueSymbol A v hcf T.field E').toAddMonoidHom =
      (D.normResidueSymbol A v hcf T.base E).toAddMonoidHom.comp
        (finiteReciprocityNaturalityNormMap A
          T.base.field T.field.field L L'
          hLK hL'K' T.below hL'L) := by
  dsimp only
  let E : FiniteGaloisSubextension T.base.field :=
    ⟨L, hLK, hLnormal, hLKfinite⟩
  let E' : FiniteGaloisSubextension T.field.field :=
    ⟨L', hL'K', hL'normal, hL'K'finite⟩
  let q := MonoidHom.toAdditive
    (normResidueNaturalityAbelianizedRestriction
      T.base.field T.field.field L L'
      hLK hL'K' T.below hL'L)
  let b := finiteReciprocityNaturalityNormMap A
    T.base.field T.field.field L L' hLK hL'K' T.below hL'L
  have hRec :
      b.comp (D.abstractReciprocityEquiv A v hcf T.field E').toAddMonoidHom =
        (D.abstractReciprocityEquiv A v hcf T.base E).toAddMonoidHom.comp q := by
    apply AddMonoidHom.ext
    intro x
    change b (D.abstractReciprocityEquiv A v hcf T.field E'
        (Additive.ofMul x.toMul)) =
      D.abstractReciprocityEquiv A v hcf T.base E
        (q (Additive.ofMul x.toMul))
    refine QuotientGroup.induction_on x.toMul ?_
    intro z
    change b (D.abstractReciprocityEquiv A v hcf T.field E'
        (Additive.ofMul (Group.Abelianization.of z))) =
      D.abstractReciprocityEquiv A v hcf T.base E
        (Additive.ofMul (Group.Abelianization.of
          (finiteReciprocityNaturalityRestriction
            T.base.field T.field.field L L'
            hLK hL'K' T.below hL'L z)))
    rw [D.abstractReciprocityEquiv_apply_of A v hcf T.field E' z]
    rw [D.abstractReciprocityEquiv_apply_of A v hcf T.base E
      (finiteReciprocityNaturalityRestriction
        T.base.field T.field.field L L'
        hLK hL'K' T.below hL'L z)]
    have h := D.finiteReciprocityNaturality_restriction_norm_commutes
      A v (v.classFieldAxiom_implies_unramifiedUnitCohomology hcf)
      T L L' hLK hL'K' hL'L
    exact DFunLike.congr_fun h (Additive.ofMul z)
  exact normResidueNaturality_symm_naturality
    (D.abstractReciprocityEquiv A v hcf T.field E')
    (D.abstractReciprocityEquiv A v hcf T.base E) q b hRec

theorem normResidueNaturality_conjugation
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup) (s : G)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)] :
    let Ks := K.conjugate s
    let Ls := conjugateClosedSubgroup L s
    let hLsKs := conjugateClosedSubgroup_mono hLK s
    letI : Finite (Ks.field.toSubgroup ⧸
        extensionSubgroup Ks.field Ls hLsKs) :=
      finite_conjugateExtension K.field L hLK s
    let E : FiniteGaloisSubextension K.field :=
      ⟨L, hLK, hLnormal, hLfinite⟩
    let Es : FiniteGaloisSubextension Ks.field :=
      ⟨Ls, hLsKs, inferInstance, inferInstance⟩
    (MonoidHom.toAdditive
        (normResidueNaturalityAbelianizedConjugation
          K.field L hLK s).toMonoidHom).comp
      (D.normResidueSymbol A v hcf K E).toAddMonoidHom =
      (D.normResidueSymbol A v hcf Ks Es).toAddMonoidHom.comp
        (finiteReciprocityNaturalityConjugationNormMap A K.field L hLK s) := by
  dsimp only
  let hLsfinite : Finite
      ((conjugateClosedSubgroup K.field s).toSubgroup ⧸
        extensionSubgroup (conjugateClosedSubgroup K.field s)
          (conjugateClosedSubgroup L s)
          (conjugateClosedSubgroup_mono hLK s)) :=
    finite_conjugateExtension K.field L hLK s
  let Ks := K.conjugate s
  let E : FiniteGaloisSubextension K.field :=
    ⟨L, hLK, hLnormal, hLfinite⟩
  let Es : FiniteGaloisSubextension Ks.field :=
    ⟨conjugateClosedSubgroup L s, conjugateClosedSubgroup_mono hLK s,
      inferInstance, hLsfinite⟩
  let q := MonoidHom.toAdditive
    (normResidueNaturalityAbelianizedConjugation K.field L hLK s).toMonoidHom
  let b := finiteReciprocityNaturalityConjugationNormMap A K.field L hLK s
  have hRec :
      b.comp (D.abstractReciprocityEquiv A v hcf K E).toAddMonoidHom =
        (D.abstractReciprocityEquiv A v hcf Ks Es).toAddMonoidHom.comp q := by
    apply AddMonoidHom.ext
    intro x
    change b (D.abstractReciprocityEquiv A v hcf K E
        (Additive.ofMul x.toMul)) =
      D.abstractReciprocityEquiv A v hcf Ks Es
        (q (Additive.ofMul x.toMul))
    refine QuotientGroup.induction_on x.toMul ?_
    intro z
    change b (D.abstractReciprocityEquiv A v hcf K E
        (Additive.ofMul (Group.Abelianization.of z))) =
      D.abstractReciprocityEquiv A v hcf Ks Es
        (Additive.ofMul (Group.Abelianization.of
          (finiteReciprocityNaturalityConjugation K.field L hLK s z)))
    rw [D.abstractReciprocityEquiv_apply_of A v hcf K E z]
    rw [D.abstractReciprocityEquiv_apply_of A v hcf
      Ks Es
      (finiteReciprocityNaturalityConjugation K.field L hLK s z)]
    have h := D.finiteReciprocityNaturality_conjugation_commutes
      A v (v.classFieldAxiom_implies_unramifiedUnitCohomology hcf) K L hLK s
    exact DFunLike.congr_fun h (Additive.ofMul z)
  exact normResidueNaturality_symm_naturality
    (D.abstractReciprocityEquiv A v hcf K E)
    (D.abstractReciprocityEquiv A v hcf Ks Es) q b hRec

theorem normResidueNaturality_transfer_inclusion
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (T : FiniteAbstractFieldExtension G) (L : ClosedSubgroup G)
    (hLK' : L.toSubgroup ≤ T.field.field.toSubgroup)
    [hLnormal :
      (extensionSubgroup T.base.field L (hLK'.trans T.below)).Normal]
    [hLfinite : Finite
      (T.base.field.toSubgroup ⧸
        extensionSubgroup T.base.field L (hLK'.trans T.below))] :
    letI : (extensionSubgroup T.field.field L hLK').Normal :=
      transferNormNaturality_intermediateExtension_normal
        T.base.field T.field.field L hLK' T.below
    letI : Finite
        (T.field.field.toSubgroup ⧸
          extensionSubgroup T.field.field L hLK') :=
      Finite.of_injective
        (transferNormNaturalityIntermediateInclusion
          T.base.field T.field.field L hLK' T.below)
        (transferNormNaturalityIntermediateInclusion_injective
          T.base.field T.field.field L hLK' T.below)
    let E : FiniteGaloisSubextension T.base.field :=
      ⟨L, hLK'.trans T.below, hLnormal, hLfinite⟩
    let E' : FiniteGaloisSubextension T.field.field :=
      ⟨L, hLK', inferInstance, inferInstance⟩
    (MonoidHom.toAdditive
        (transferNormNaturalityTransfer
          T.base.field T.field.field L hLK' T.below)).comp
      (D.normResidueSymbol A v hcf T.base E).toAddMonoidHom =
      (D.normResidueSymbol A v hcf T.field E').toAddMonoidHom.comp
        (transferNormNaturalityNormQuotientInclusion A
          T.base.field T.field.field L hLK' T.below) := by
  dsimp only
  let : (extensionSubgroup T.field.field L hLK').Normal :=
    transferNormNaturality_intermediateExtension_normal
      T.base.field T.field.field L hLK' T.below
  let : Finite
      (T.field.field.toSubgroup ⧸
        extensionSubgroup T.field.field L hLK') :=
    Finite.of_injective
      (transferNormNaturalityIntermediateInclusion
        T.base.field T.field.field L hLK' T.below)
      (transferNormNaturalityIntermediateInclusion_injective
        T.base.field T.field.field L hLK' T.below)
  let E : FiniteGaloisSubextension T.base.field :=
    ⟨L, hLK'.trans T.below, hLnormal, hLfinite⟩
  let E' : FiniteGaloisSubextension T.field.field :=
    ⟨L, hLK', inferInstance, inferInstance⟩
  let q := MonoidHom.toAdditive
    (transferNormNaturalityTransfer
      T.base.field T.field.field L hLK' T.below)
  let b := transferNormNaturalityNormQuotientInclusion A
    T.base.field T.field.field L hLK' T.below
  have hRec :
      b.comp (D.abstractReciprocityEquiv A v hcf T.base E).toAddMonoidHom =
        (D.abstractReciprocityEquiv A v hcf T.field E').toAddMonoidHom.comp q := by
    apply AddMonoidHom.ext
    intro x
    change
      b
          (D.transferNormNaturalityAbelianizedReciprocity
            A v (v.classFieldAxiom_implies_unramifiedUnitCohomology hcf)
            T.base L (hLK'.trans T.below) x) =
        D.transferNormNaturalityAbelianizedReciprocity
          A v (v.classFieldAxiom_implies_unramifiedUnitCohomology hcf)
          T.field L hLK' (q x)
    have h := congrArg (fun f => f x)
      (D.transferNormNaturality A v
        (v.classFieldAxiom_implies_unramifiedUnitCohomology hcf)
        T L hLK').symm
    exact h
  exact normResidueNaturality_symm_naturality
    (D.abstractReciprocityEquiv A v hcf T.base E)
    (D.abstractReciprocityEquiv A v hcf T.field E') q b hRec

end DegreeData

end
end
end ClassFormation
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ConcreteReciprocityTransport
section
namespace LocalClassFieldTheory
open RamificationTheory KummerTheory CyclicCohomology

open LocalFieldTheory

open ClassFormation

noncomputable section

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

abbrev concreteAbsoluteGaloisGroup (K : Type) [Field K] :=
  intrinsicAbsoluteGalois K

abbrev concreteAbsoluteUnitsRepresentation (K : Type) [Field K] : Rep ℤ (concreteAbsoluteGaloisGroup K) :=
  intrinsicAbsoluteUnits K

abbrev concreteAbstractBaseField (K : Type) [Field K] : ClosedSubgroup (concreteAbsoluteGaloisGroup K) :=
  intrinsicAbstractBase K

noncomputable instance intrinsicAbsoluteGaloisT2 : T2Space (concreteAbsoluteGaloisGroup K) :=
  krullTopology_t2

def finiteGaloisAbstractExtensionOfEmbedding
    (i : L →ₐ[K] SeparableClosure K) : FiniteGaloisSubextension (concreteAbstractBaseField K) where
  field := finiteGaloisClosedFixingSubgroupOfEmbedding K L i
  below := fixingSubgroupLeBase K (SeparableClosure K)
    (finiteGaloisFieldRangeOfEmbedding K L i)
  normal := inferInstance
  finite := baseFixingExtensionQuotient_finite K (SeparableClosure K)
    (finiteGaloisFieldRangeOfEmbedding K L i)

def finiteGaloisAbstractExtension : FiniteGaloisSubextension (concreteAbstractBaseField K) :=
  finiteGaloisAbstractExtensionOfEmbedding K L
    (AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L)

def concreteReciprocityAddEquivOfEmbedding
    (i : L →ₐ[K] SeparableClosure K)
    (D : DegreeData (concreteAbsoluteGaloisGroup K)) (v : ValuationData D (concreteAbsoluteUnitsRepresentation K))
    (hcf : SatisfiesClassFieldAxiom (concreteAbsoluteUnitsRepresentation K)) :
    Additive (Group.Abelianization Gal(L / K)) ≃+
      Additive (NormQuotient K L) :=
  (MulEquiv.toAdditive
      ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i).abelianizationCongr.symm)).trans
    ((D.abstractReciprocityEquiv (concreteAbsoluteUnitsRepresentation K) v hcf (intrinsicFiniteAbstractBase K)
      (finiteGaloisAbstractExtensionOfEmbedding K L i)).trans
        (finiteNormQuotientEquivEmbeddedNormQuotient
          K (SeparableClosure K) L i))

def concreteReciprocityEquivOfEmbedding
    (i : L →ₐ[K] SeparableClosure K)
    (D : DegreeData (concreteAbsoluteGaloisGroup K)) (v : ValuationData D (concreteAbsoluteUnitsRepresentation K))
    (hcf : SatisfiesClassFieldAxiom (concreteAbsoluteUnitsRepresentation K)) :
    Group.Abelianization Gal(L / K) ≃* NormQuotient K L := by
  let e : Additive (Group.Abelianization Gal(L / K)) ≃+
      Additive (NormQuotient K L) :=
    concreteReciprocityAddEquivOfEmbedding K L i D v hcf
  let em : Multiplicative (Additive (Group.Abelianization Gal(L / K))) ≃*
      Multiplicative (Additive (NormQuotient K L)) :=
    @AddEquiv.toMultiplicative
      (Additive (Group.Abelianization Gal(L / K)))
      (Additive (NormQuotient K L)) inferInstance inferInstance e
  exact (MulEquiv.multiplicativeAdditive
      (Group.Abelianization Gal(L / K))).symm.trans
    (em.trans
        (MulEquiv.multiplicativeAdditive (NormQuotient K L)))

def concreteNormResidueSymbolOfEmbedding
    (i : L →ₐ[K] SeparableClosure K)
    (D : DegreeData (concreteAbsoluteGaloisGroup K)) (v : ValuationData D (concreteAbsoluteUnitsRepresentation K))
    (hcf : SatisfiesClassFieldAxiom (concreteAbsoluteUnitsRepresentation K)) :
    Kˣ →* Group.Abelianization Gal(L / K) :=
  (concreteReciprocityEquivOfEmbedding K L i D v hcf).symm.toMonoidHom.comp
    (normClass K L)

def concreteReciprocityAddEquiv
    (D : DegreeData (concreteAbsoluteGaloisGroup K)) (v : ValuationData D (concreteAbsoluteUnitsRepresentation K))
    (hcf : SatisfiesClassFieldAxiom (concreteAbsoluteUnitsRepresentation K)) :
    Additive (Group.Abelianization Gal(L / K)) ≃+
      Additive (NormQuotient K L) :=
  concreteReciprocityAddEquivOfEmbedding K L
    (AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L) D v hcf

def concreteReciprocityEquiv
    (D : DegreeData (concreteAbsoluteGaloisGroup K)) (v : ValuationData D (concreteAbsoluteUnitsRepresentation K))
    (hcf : SatisfiesClassFieldAxiom (concreteAbsoluteUnitsRepresentation K)) :
    Group.Abelianization Gal(L / K) ≃* NormQuotient K L :=
  concreteReciprocityEquivOfEmbedding K L
    (AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L) D v hcf

def concreteNormResidueSymbol
    (D : DegreeData (concreteAbsoluteGaloisGroup K)) (v : ValuationData D (concreteAbsoluteUnitsRepresentation K))
    (hcf : SatisfiesClassFieldAxiom (concreteAbsoluteUnitsRepresentation K)) :
    Kˣ →* Group.Abelianization Gal(L / K) :=
  concreteNormResidueSymbolOfEmbedding K L
    (AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L) D v hcf

theorem concreteNormResidueSymbol_surjective
    (D : DegreeData (concreteAbsoluteGaloisGroup K)) (v : ValuationData D (concreteAbsoluteUnitsRepresentation K))
    (hcf : SatisfiesClassFieldAxiom (concreteAbsoluteUnitsRepresentation K)) :
    Function.Surjective (concreteNormResidueSymbol K L D v hcf) :=
  (concreteReciprocityEquiv K L D v hcf).symm.surjective.comp
    (QuotientGroup.mk'_surjective (localNormSubgroup K L))

theorem concreteNormResidueSymbol_ker
    (D : DegreeData (concreteAbsoluteGaloisGroup K)) (v : ValuationData D (concreteAbsoluteUnitsRepresentation K))
    (hcf : SatisfiesClassFieldAxiom (concreteAbsoluteUnitsRepresentation K)) :
    (concreteNormResidueSymbol K L D v hcf).ker = localNormSubgroup K L := by
  ext x
  rw [MonoidHom.mem_ker]
  change
    (concreteReciprocityEquiv K L D v hcf).symm
        (normClass K L x) = 1 ↔
      x ∈ localNormSubgroup K L
  constructor
  · intro hx
    have hx' := congrArg (concreteReciprocityEquiv K L D v hcf) hx
    rw [(concreteReciprocityEquiv K L D v hcf).apply_symm_apply,
      map_one] at hx'
    exact (normClass_eq_one_iff_mem K L x).1 hx'
  · intro hx
    have hq : normClass K L x = 1 :=
      (normClass_eq_one_iff_mem K L x).2 hx
    rw [hq, map_one]

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ConcreteReciprocityCanonical
section
namespace LocalClassFieldTheory
open RamificationTheory CyclicCohomology KummerTheory

open LocalFieldTheory

open ClassFormation

noncomputable section

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

abbrev canonicalAbsoluteGaloisGroup (K : Type) [Field K] :=
  intrinsicAbsoluteGalois K

abbrev canonicalAbsoluteUnitsRepresentation (K : Type) [Field K] : Rep ℤ (canonicalAbsoluteGaloisGroup K) :=
  intrinsicAbsoluteUnits K

abbrev canonicalAbstractBaseField (K : Type) [Field K] : ClosedSubgroup (canonicalAbsoluteGaloisGroup K) :=
  intrinsicAbstractBase K

def finiteGaloisEmbeddingConjugator
    (i j : L →ₐ[K] SeparableClosure K) : canonicalAbsoluteGaloisGroup K :=
  ((finiteGaloisFieldRangeEquivOfEmbedding K L i).symm.trans
    (finiteGaloisFieldRangeEquivOfEmbedding K L j)).liftNormal
      (SeparableClosure K)

omit [FiniteDimensional K L] [IsGalois K L] in

@[simp]
theorem finiteGaloisEmbeddingConjugator_apply
    (i j : L →ₐ[K] SeparableClosure K) (x : L) :
    finiteGaloisEmbeddingConjugator K L i j (i x) = j x := by
  let ei := finiteGaloisFieldRangeEquivOfEmbedding K L i
  let ej := finiteGaloisFieldRangeEquivOfEmbedding K L j
  let e := ei.symm.trans ej
  have hi :
      algebraMap (finiteGaloisFieldRangeOfEmbedding K L i) (SeparableClosure K)
          (ei x) = i x := by
    rfl
  have hj :
      algebraMap (finiteGaloisFieldRangeOfEmbedding K L j) (SeparableClosure K)
          (e (ei x)) = j x := by
    dsimp only [e]
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    rfl
  change e.liftNormal (SeparableClosure K) (i x) = j x
  rw [← hi, e.liftNormal_commutes, hj]

omit [FiniteDimensional K L] [IsGalois K L] in

theorem finiteGaloisEmbeddingConjugator_comp
    (i j : L →ₐ[K] SeparableClosure K) :
    (finiteGaloisEmbeddingConjugator K L i j).toAlgHom.comp i = j := by
  ext x
  exact congrArg Subtype.val
    (finiteGaloisEmbeddingConjugator_apply K L i j x)

omit [FiniteDimensional K L] [IsGalois K L] in

theorem finiteGaloisFieldRange_conjugator
    (i j : L →ₐ[K] SeparableClosure K) :
    finiteGaloisFieldRangeOfEmbedding K L j =
      (finiteGaloisFieldRangeOfEmbedding K L i).map
        (finiteGaloisEmbeddingConjugator K L i j).toAlgHom := by
  let σ := finiteGaloisEmbeddingConjugator K L i j
  calc
    finiteGaloisFieldRangeOfEmbedding K L j =
        AlgHom.fieldRange (σ.toAlgHom.comp i) := by
      exact congrArg AlgHom.fieldRange
        (finiteGaloisEmbeddingConjugator_comp K L i j).symm
    _ = (finiteGaloisFieldRangeOfEmbedding K L i).map σ.toAlgHom :=
      (AlgHom.map_fieldRange i σ.toAlgHom).symm

omit [FiniteDimensional K L] [IsGalois K L] in

theorem finiteGaloisClosedFixingSubgroup_conjugator
    (i j : L →ₐ[K] SeparableClosure K) :
    conjugateClosedSubgroup
        (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
        (finiteGaloisEmbeddingConjugator K L i j)⁻¹ =
      finiteGaloisClosedFixingSubgroupOfEmbedding K L j := by
  let σ := finiteGaloisEmbeddingConjugator K L i j
  apply ClosedSubgroup.ext
  have hs :
      (conjugateClosedSubgroup
        (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) σ⁻¹).toSubgroup =
        (finiteGaloisClosedFixingSubgroupOfEmbedding K L j).toSubgroup := by
    ext τ
    have hc : τ ∈ (conjugateClosedSubgroup
          (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) σ⁻¹).toSubgroup ↔
        σ⁻¹ * τ * (σ⁻¹)⁻¹ ∈
          (finiteGaloisClosedFixingSubgroupOfEmbedding K L i).toSubgroup :=
      conjugateClosedSubgroup_mem
        (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) σ⁻¹ τ
    rw [hc]
    change σ⁻¹ * τ * (σ⁻¹)⁻¹ ∈
        (finiteGaloisFieldRangeOfEmbedding K L i).fixingSubgroup ↔
      τ ∈ (finiteGaloisFieldRangeOfEmbedding K L j).fixingSubgroup
    rw [finiteGaloisFieldRange_conjugator K L i j]
    have hmap := IsGalois.map_fixingSubgroup
      (finiteGaloisFieldRangeOfEmbedding K L i)
      (finiteGaloisEmbeddingConjugator K L i j)
    have hmapmem := congrArg (fun H : Subgroup (canonicalAbsoluteGaloisGroup K) => τ ∈ H) hmap
    have hmem := Subgroup.mem_pointwise_smul_iff_inv_smul_mem
      (a := MulAut.conj (finiteGaloisEmbeddingConjugator K L i j))
      (S := (finiteGaloisFieldRangeOfEmbedding K L i).fixingSubgroup)
      (x := τ)
    refine Iff.trans ?_ (Iff.of_eq hmapmem.symm)
    refine Iff.trans ?_ hmem.symm
    simp [σ, mul_assoc]
  exact congrArg (fun H : Subgroup (canonicalAbsoluteGaloisGroup K) => H.carrier) hs

theorem finiteGaloisBase_conjugator
    (σ : canonicalAbsoluteGaloisGroup K) : conjugateClosedSubgroup (canonicalAbstractBaseField K) σ = canonicalAbstractBaseField K := by
  change conjugateClosedSubgroup
      (closedFixingSubgroup K (SeparableClosure K)
        (⊥ : IntermediateField K (SeparableClosure K))) σ =
    closedFixingSubgroup K (SeparableClosure K)
      (⊥ : IntermediateField K (SeparableClosure K))
  apply ClosedSubgroup.ext
  have hs :
      (conjugateClosedSubgroup
        (closedFixingSubgroup K (SeparableClosure K)
          (⊥ : IntermediateField K (SeparableClosure K))) σ).toSubgroup =
        (closedFixingSubgroup K (SeparableClosure K)
          (⊥ : IntermediateField K (SeparableClosure K))).toSubgroup := by
    ext τ
    have hc : τ ∈ (conjugateClosedSubgroup
          (closedFixingSubgroup K (SeparableClosure K)
            (⊥ : IntermediateField K (SeparableClosure K))) σ).toSubgroup ↔
        σ * τ * σ⁻¹ ∈
          (closedFixingSubgroup K (SeparableClosure K)
            (⊥ : IntermediateField K (SeparableClosure K))).toSubgroup :=
      conjugateClosedSubgroup_mem
        (closedFixingSubgroup K (SeparableClosure K)
          (⊥ : IntermediateField K (SeparableClosure K))) σ τ
    rw [hc]
    change σ * τ * σ⁻¹ ∈
        (⊥ : IntermediateField K (SeparableClosure K)).fixingSubgroup ↔
      τ ∈ (⊥ : IntermediateField K (SeparableClosure K)).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_bot]
    simp
  exact congrArg (fun H : Subgroup (canonicalAbsoluteGaloisGroup K) => H.carrier) hs

noncomputable instance
    finiteGaloisAbstractExtensionOfEmbedding_bundle_finite
    (i : L →ₐ[K] SeparableClosure K) :
    Finite ((canonicalAbstractBaseField K).toSubgroup ⧸
      extensionSubgroup (canonicalAbstractBaseField K)
        (finiteGaloisAbstractExtensionOfEmbedding K L i).field
        (finiteGaloisAbstractExtensionOfEmbedding K L i).below) :=
  (finiteGaloisAbstractExtensionOfEmbedding K L i).finite

noncomputable instance finiteGaloisExtensionQuotientOfEmbedding_finite
    (i : L →ₐ[K] SeparableClosure K) :
    Finite ((canonicalAbstractBaseField K).toSubgroup ⧸
      extensionSubgroup (canonicalAbstractBaseField K)
        (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
        (fixingSubgroupLeBase K (SeparableClosure K)
          (finiteGaloisFieldRangeOfEmbedding K L i))) :=
  baseFixingExtensionQuotient_finite K (SeparableClosure K)
    (finiteGaloisFieldRangeOfEmbedding K L i)

def finiteGaloisConjugateBaseElement
    (i j : L →ₐ[K] SeparableClosure K) (τ : (canonicalAbstractBaseField K).toSubgroup) :
    (canonicalAbstractBaseField K).toSubgroup :=
  ⟨finiteGaloisEmbeddingConjugator K L i j * τ.1 *
      (finiteGaloisEmbeddingConjugator K L i j)⁻¹, by
    change _ ∈ (⊥ : IntermediateField K (SeparableClosure K)).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_bot]
    exact Subgroup.mem_top _⟩

noncomputable def extensionQuotientCongr
    {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    {K L K' L' : ClosedSubgroup Γ}
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hL'K' : L'.toSubgroup ≤ K'.toSubgroup)
    [hN : (extensionSubgroup K L hLK).Normal]
    [hN' : (extensionSubgroup K' L' hL'K').Normal]
    (hK : K = K') (hL : L = L') :
    (K.toSubgroup ⧸ extensionSubgroup K L hLK) ≃*
      (K'.toSubgroup ⧸ extensionSubgroup K' L' hL'K') := by
  subst K'
  subst L'
  have hp : hLK = hL'K' := Subsingleton.elim _ _
  subst hL'K'
  exact MulEquiv.refl _

@[simp]
private theorem extensionQuotientCongr_mk
    {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    {K L K' L' : ClosedSubgroup Γ}
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hL'K' : L'.toSubgroup ≤ K'.toSubgroup)
    [hN : (extensionSubgroup K L hLK).Normal]
    [hN' : (extensionSubgroup K' L' hL'K').Normal]
    (hK : K = K') (hL : L = L') (x : K.toSubgroup) :
    extensionQuotientCongr hLK hL'K' hK hL (QuotientGroup.mk x) =
      QuotientGroup.mk
        (MulEquiv.subgroupCongr
          (congrArg (fun H : ClosedSubgroup Γ => H.toSubgroup) hK) x) := by
  subst K'
  subst L'
  have hp : hLK = hL'K' := Subsingleton.elim _ _
  subst hL'K'
  have hn : hN = hN' := Subsingleton.elim _ _
  subst hN'
  rfl

noncomputable def finiteNormQuotientCongr
    {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    (A : Rep ℤ Γ) {K L K' L' : ClosedSubgroup Γ}
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hL'K' : L'.toSubgroup ≤ K'.toSubgroup)
    [hFinite : Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    [hFinite' : Finite (K'.toSubgroup ⧸ extensionSubgroup K' L' hL'K')]
    (hK : K = K') (hL : L = L') :
    FiniteNormQuotient A K L hLK ≃+
      FiniteNormQuotient A K' L' hL'K' := by
  subst K'
  subst L'
  have hp : hLK = hL'K' := Subsingleton.elim _ _
  subst hL'K'
  exact AddEquiv.refl _

@[simp]
private theorem finiteNormQuotientCongr_finiteNormClass
    {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    (A : Rep ℤ Γ) {K L K' L' : ClosedSubgroup Γ}
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hL'K' : L'.toSubgroup ≤ K'.toSubgroup)
    [hFinite : Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    [hFinite' : Finite (K'.toSubgroup ⧸ extensionSubgroup K' L' hL'K')]
    (hK : K = K') (hL : L = L')
    (a : ambientFixedAddSubgroup A K) :
    finiteNormQuotientCongr A hLK hL'K' hK hL
        (finiteNormClass A K L hLK a) =
      finiteNormClass A K' L' hL'K'
        (AddEquiv.addSubgroupCongr
          (congrArg (ambientFixedAddSubgroup A) hK) a) := by
  subst K'
  subst L'
  have hp : hLK = hL'K' := Subsingleton.elim _ _
  subst hL'K'
  have hf : hFinite = hFinite' := Subsingleton.elim _ _
  subst hFinite'
  rfl

private theorem normResidueSymbol_congr
    {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    (D : DegreeData Γ) (A : Rep ℤ Γ) (v : ValuationData D A)
    (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
    [TotallyDisconnectedSpace Γ]
    (K L K' L' : ClosedSubgroup Γ)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hL'K' : L'.toSubgroup ≤ K'.toSubgroup)
    [hNormal : (extensionSubgroup K L hLK).Normal]
    [hNormal' : (extensionSubgroup K' L' hL'K').Normal]
    [hFinite : Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    [hFinite' : Finite (K'.toSubgroup ⧸ extensionSubgroup K' L' hL'K')]
    [hAbsolute : Finite ((baseField Γ).toSubgroup ⧸
      extensionSubgroup (baseField Γ) K (le_baseField K))]
    [hAbsolute' : Finite ((baseField Γ).toSubgroup ⧸
      extensionSubgroup (baseField Γ) K' (le_baseField K'))]
    (hK : K = K') (hL : L = L') :
    let E : FiniteGaloisSubextension K :=
      ⟨L, hLK, hNormal, hFinite⟩
    let E' : FiniteGaloisSubextension K' :=
      ⟨L', hL'K', hNormal', hFinite'⟩
    let KF : FiniteAbstractField Γ := ⟨K, hAbsolute⟩
    let K'F : FiniteAbstractField Γ := ⟨K', hAbsolute'⟩
    let q := MulEquiv.toAdditive
      ((extensionQuotientCongr hLK hL'K' hK hL).abelianizationCongr)
    let b := finiteNormQuotientCongr A
      (hFinite := hFinite) (hFinite' := hFinite')
      hLK hL'K' hK hL
    q.toAddMonoidHom.comp
        (D.normResidueSymbol A v hcf KF E).toAddMonoidHom =
      (D.normResidueSymbol A v hcf K'F E').toAddMonoidHom.comp
        b.toAddMonoidHom := by
  subst K'
  subst L'
  have hp : hLK = hL'K' := Subsingleton.elim _ _
  subst hL'K'
  have hn : hNormal = hNormal' := Subsingleton.elim _ _
  subst hNormal'
  have hf : hFinite = hFinite' := Subsingleton.elim _ _
  subst hFinite'
  have ha : hAbsolute = hAbsolute' := Subsingleton.elim _ _
  subst hAbsolute'
  simp [extensionQuotientCongr, finiteNormQuotientCongr]
  apply AddMonoidHom.ext
  intro x
  rfl

section EmbeddingConjugation

instance finiteGaloisEmbeddingConjugate_normal
    (i : L →ₐ[K] SeparableClosure K) (s : canonicalAbsoluteGaloisGroup K) :
    (extensionSubgroup (conjugateClosedSubgroup (canonicalAbstractBaseField K) s)
      (conjugateClosedSubgroup
        (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) s)
      (conjugateClosedSubgroup_mono
        (fixingSubgroupLeBase K (SeparableClosure K)
          (finiteGaloisFieldRangeOfEmbedding K L i)) s)).Normal :=
  conjugateExtension_normal (canonicalAbstractBaseField K)
    (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
    (fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L i)) s
    (hLnormal := (finiteGaloisAbstractExtensionOfEmbedding K L i).normal)

set_option synthInstance.maxHeartbeats 250000 in

def finiteGaloisConjugationOfEmbeddings
    (i j : L →ₐ[K] SeparableClosure K) :
    (finiteGaloisAbstractExtensionOfEmbedding K L i).extensionQuotient ≃*
      (finiteGaloisAbstractExtensionOfEmbedding K L j).extensionQuotient := by
  let hLK : (finiteGaloisClosedFixingSubgroupOfEmbedding K L i).toSubgroup ≤
      (canonicalAbstractBaseField K).toSubgroup :=
    fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L i)
  let s := (finiteGaloisEmbeddingConjugator K L i j)⁻¹
  have hB := finiteGaloisBase_conjugator K
    (finiteGaloisEmbeddingConjugator K L i j)⁻¹
  have hH := finiteGaloisClosedFixingSubgroup_conjugator K L i j
  let hL'K' := fixingSubgroupLeBase K (SeparableClosure K)
    (finiteGaloisFieldRangeOfEmbedding K L j)
  letI : (extensionSubgroup (canonicalAbstractBaseField K)
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L j) hL'K').Normal :=
    (finiteGaloisAbstractExtensionOfEmbedding K L j).normal
  let e := finiteReciprocityNaturalityConjugation (canonicalAbstractBaseField K)
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
      hLK s
  let c := extensionQuotientCongr
    (conjugateClosedSubgroup_mono hLK s)
    hL'K' hB hH
  letI : (extensionSubgroup (concreteAbstractBaseField K)
      (finiteGaloisAbstractExtensionOfEmbedding K L i).field
      (finiteGaloisAbstractExtensionOfEmbedding K L i).below).Normal :=
    (finiteGaloisAbstractExtensionOfEmbedding K L i).normal
  letI : (extensionSubgroup (concreteAbstractBaseField K)
      (finiteGaloisAbstractExtensionOfEmbedding K L j).field
      (finiteGaloisAbstractExtensionOfEmbedding K L j).below).Normal :=
    (finiteGaloisAbstractExtensionOfEmbedding K L j).normal
  exact
    ((finiteGaloisAbstractExtensionOfEmbedding K L i).extensionQuotientMulEquiv.trans
      (e.trans c)).trans
        (finiteGaloisAbstractExtensionOfEmbedding K L j).extensionQuotientMulEquiv.symm

@[simp]
theorem finiteGaloisConjugationOfEmbeddings_mk
    (i j : L →ₐ[K] SeparableClosure K) (τ : (canonicalAbstractBaseField K).toSubgroup) :
    finiteGaloisConjugationOfEmbeddings K L i j (QuotientGroup.mk τ) =
      QuotientGroup.mk (finiteGaloisConjugateBaseElement K L i j τ) := by
  let hLK := fixingSubgroupLeBase K (SeparableClosure K)
    (finiteGaloisFieldRangeOfEmbedding K L i)
  change (finiteGaloisClosedFixingSubgroupOfEmbedding K L i).toSubgroup ≤
      (canonicalAbstractBaseField K).toSubgroup at hLK
  let hLjK := fixingSubgroupLeBase K (SeparableClosure K)
    (finiteGaloisFieldRangeOfEmbedding K L j)
  change (finiteGaloisClosedFixingSubgroupOfEmbedding K L j).toSubgroup ≤
      (canonicalAbstractBaseField K).toSubgroup at hLjK
  let s := (finiteGaloisEmbeddingConjugator K L i j)⁻¹
  have hB := finiteGaloisBase_conjugator K s
  have hH : conjugateClosedSubgroup
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) s =
      finiteGaloisClosedFixingSubgroupOfEmbedding K L j :=
    finiteGaloisClosedFixingSubgroup_conjugator K L i j
  change extensionQuotientCongr
      (conjugateClosedSubgroup_mono hLK s)
      hLjK hB hH
      (finiteReciprocityNaturalityConjugation (canonicalAbstractBaseField K)
        (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) hLK s
        (QuotientGroup.mk τ)) = _
  rw [finiteReciprocityNaturalityConjugation_mk, extensionQuotientCongr_mk]
  apply congrArg QuotientGroup.mk
  apply Subtype.ext
  change s⁻¹ * τ.1 * s = _
  simp [finiteGaloisConjugateBaseElement, s, mul_assoc]

private theorem finiteGaloisConjugationOfEmbeddings_apply_factor
    (i j : L →ₐ[K] SeparableClosure K)
    (z : (finiteGaloisAbstractExtensionOfEmbedding K L i).extensionQuotient) :
    let hLK := fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L i)
    let s := (finiteGaloisEmbeddingConjugator K L i j)⁻¹
    let hB := finiteGaloisBase_conjugator K s
    let hH := finiteGaloisClosedFixingSubgroup_conjugator K L i j
    finiteGaloisConjugationOfEmbeddings K L i j z =
      extensionQuotientCongr
        (conjugateClosedSubgroup_mono hLK s)
        (fixingSubgroupLeBase K (SeparableClosure K)
          (finiteGaloisFieldRangeOfEmbedding K L j)) hB hH
        (finiteReciprocityNaturalityConjugation (canonicalAbstractBaseField K)
          (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) hLK s z) := by
  dsimp only
  unfold finiteGaloisConjugationOfEmbeddings
  rfl

private theorem finiteGaloisConjugationOfEmbeddings_abelianization_factor
    (i j : L →ₐ[K] SeparableClosure K)
    (z : Group.Abelianization
      (finiteGaloisAbstractExtensionOfEmbedding K L i).extensionQuotient) :
    let hLK := fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L i)
    let s := (finiteGaloisEmbeddingConjugator K L i j)⁻¹
    let hB := finiteGaloisBase_conjugator K s
    let hH := finiteGaloisClosedFixingSubgroup_conjugator K L i j
    (finiteGaloisConjugationOfEmbeddings K L i j).abelianizationCongr z =
      (extensionQuotientCongr
        (conjugateClosedSubgroup_mono hLK s)
        (fixingSubgroupLeBase K (SeparableClosure K)
          (finiteGaloisFieldRangeOfEmbedding K L j)) hB hH).abelianizationCongr
        ((finiteReciprocityNaturalityConjugation (canonicalAbstractBaseField K)
          (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
          hLK s).abelianizationCongr z) := by
  dsimp only
  let hLK : (finiteGaloisClosedFixingSubgroupOfEmbedding K L i).toSubgroup ≤
      (canonicalAbstractBaseField K).toSubgroup :=
    fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L i)
  let hLjK : (finiteGaloisClosedFixingSubgroupOfEmbedding K L j).toSubgroup ≤
      (canonicalAbstractBaseField K).toSubgroup :=
    fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L j)
  let s := (finiteGaloisEmbeddingConjugator K L i j)⁻¹
  let e := finiteReciprocityNaturalityConjugation (canonicalAbstractBaseField K)
    (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) hLK s
  let c := extensionQuotientCongr
    (K := conjugateClosedSubgroup (canonicalAbstractBaseField K) s)
    (L := conjugateClosedSubgroup
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) s)
    (K' := canonicalAbstractBaseField K) (L' := finiteGaloisClosedFixingSubgroupOfEmbedding K L j)
    (conjugateClosedSubgroup_mono hLK s) hLjK
    (finiteGaloisBase_conjugator K s)
    (finiteGaloisClosedFixingSubgroup_conjugator K L i j)
  refine QuotientGroup.induction_on z ?_
  intro x
  change
    (finiteGaloisConjugationOfEmbeddings K L i j).abelianizationCongr
        (Group.Abelianization.of x) =
      c.abelianizationCongr (e.abelianizationCongr (Group.Abelianization.of x))
  exact (abelianizationCongr_of
      (finiteGaloisConjugationOfEmbeddings K L i j) x).trans
    ((congrArg Group.Abelianization.of
      (finiteGaloisConjugationOfEmbeddings_apply_factor K L i j x)).trans
      ((abelianizationCongr_of c (e x)).symm.trans
        (congrArg c.abelianizationCongr (abelianizationCongr_of e x).symm)))

section EmbeddingNormConjugation

abbrev finiteGaloisEmbeddingNormAddZeroClass
    (i : L →ₐ[K] SeparableClosure K) :=
  letI : Finite ((canonicalAbstractBaseField K).toSubgroup ⧸
      extensionSubgroup (canonicalAbstractBaseField K)
        (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
        (fixingSubgroupLeBase K (SeparableClosure K)
          (finiteGaloisFieldRangeOfEmbedding K L i))) :=
    finiteGaloisExtensionQuotientOfEmbedding_finite K L i
  show AddZeroClass (FiniteNormQuotient (canonicalAbsoluteUnitsRepresentation K) (canonicalAbstractBaseField K)
    (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
    (fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L i))) from
    (finiteNormQuotientAddCommGroup (canonicalAbsoluteUnitsRepresentation K) (canonicalAbstractBaseField K)
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
      (fixingSubgroupLeBase K (SeparableClosure K)
        (finiteGaloisFieldRangeOfEmbedding K L i))).toAddZeroClass

noncomputable local instance instanceConcreteReciprocityCanonical1FiniteGaloisEmbeddingNormAddZeroClass :
    CatalanProofSupport.instanceType (@finiteGaloisEmbeddingNormAddZeroClass) := @finiteGaloisEmbeddingNormAddZeroClass


def finiteGaloisNormConjugationOfEmbeddings
    (i j : L →ₐ[K] SeparableClosure K) :
    FiniteNormQuotient (canonicalAbsoluteUnitsRepresentation K) (canonicalAbstractBaseField K)
        (finiteGaloisAbstractExtensionOfEmbedding K L i).field
        (finiteGaloisAbstractExtensionOfEmbedding K L i).below →+
      FiniteNormQuotient (canonicalAbsoluteUnitsRepresentation K) (canonicalAbstractBaseField K)
        (finiteGaloisAbstractExtensionOfEmbedding K L j).field
        (finiteGaloisAbstractExtensionOfEmbedding K L j).below := by
  let hLK : (finiteGaloisClosedFixingSubgroupOfEmbedding K L i).toSubgroup ≤
      (canonicalAbstractBaseField K).toSubgroup :=
    fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L i)
  let s := (finiteGaloisEmbeddingConjugator K L i j)⁻¹
  have hB := finiteGaloisBase_conjugator K
    (finiteGaloisEmbeddingConjugator K L i j)⁻¹
  have hH := finiteGaloisClosedFixingSubgroup_conjugator K L i j
  let e := finiteReciprocityNaturalityConjugationNormMap (canonicalAbsoluteUnitsRepresentation K) (canonicalAbstractBaseField K)
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
      hLK s
  letI := finite_conjugateExtension (canonicalAbstractBaseField K)
    (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) hLK s
  let c := finiteNormQuotientCongr (canonicalAbsoluteUnitsRepresentation K)
    (K := conjugateClosedSubgroup (canonicalAbstractBaseField K) s)
    (L := conjugateClosedSubgroup
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) s)
    (K' := canonicalAbstractBaseField K) (L' := finiteGaloisClosedFixingSubgroupOfEmbedding K L j)
    (hFinite := finite_conjugateExtension (canonicalAbstractBaseField K)
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) hLK s)
    (hFinite' := finiteGaloisExtensionQuotientOfEmbedding_finite K L j)
    (conjugateClosedSubgroup_mono hLK s)
    (fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L j)) hB hH
  have hi :
      (finiteGaloisAbstractExtensionOfEmbedding K L i).field =
        finiteGaloisClosedFixingSubgroupOfEmbedding K L i := rfl
  have hj :
      finiteGaloisClosedFixingSubgroupOfEmbedding K L j =
        (finiteGaloisAbstractExtensionOfEmbedding K L j).field := rfl
  let pre := finiteNormQuotientCongr (canonicalAbsoluteUnitsRepresentation K)
    (hFinite :=
      finiteGaloisAbstractExtensionOfEmbedding_bundle_finite K L i)
    (hFinite' := finiteGaloisExtensionQuotientOfEmbedding_finite K L i)
    (finiteGaloisAbstractExtensionOfEmbedding K L i).below hLK rfl hi
  let post := finiteNormQuotientCongr (canonicalAbsoluteUnitsRepresentation K)
    (hFinite := finiteGaloisExtensionQuotientOfEmbedding_finite K L j)
    (hFinite' :=
      finiteGaloisAbstractExtensionOfEmbedding_bundle_finite K L j)
    (fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L j))
    (finiteGaloisAbstractExtensionOfEmbedding K L j).below rfl hj
  exact post.toAddMonoidHom.comp
    (c.toAddMonoidHom.comp (e.comp pre.toAddMonoidHom))

end EmbeddingNormConjugation

private theorem finiteGaloisNormConjugationOfEmbeddings_apply_factor
    (i j : L →ₐ[K] SeparableClosure K)
    (a : FiniteNormQuotient (canonicalAbsoluteUnitsRepresentation K) (canonicalAbstractBaseField K)
      (finiteGaloisAbstractExtensionOfEmbedding K L i).field
      (finiteGaloisAbstractExtensionOfEmbedding K L i).below) :
    let hLK := fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L i)
    let s := (finiteGaloisEmbeddingConjugator K L i j)⁻¹
    let hB := finiteGaloisBase_conjugator K s
    let hH := finiteGaloisClosedFixingSubgroup_conjugator K L i j
    finiteGaloisNormConjugationOfEmbeddings K L i j a =
      finiteNormQuotientCongr (canonicalAbsoluteUnitsRepresentation K)
        (hFinite := finite_conjugateExtension (canonicalAbstractBaseField K)
          (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) hLK s)
        (hFinite' := finiteGaloisExtensionQuotientOfEmbedding_finite K L j)
        (conjugateClosedSubgroup_mono hLK s)
        (fixingSubgroupLeBase K (SeparableClosure K)
          (finiteGaloisFieldRangeOfEmbedding K L j)) hB hH
        (finiteReciprocityNaturalityConjugationNormMap (canonicalAbsoluteUnitsRepresentation K) (canonicalAbstractBaseField K)
          (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) hLK s a) := by
  dsimp only
  unfold finiteGaloisNormConjugationOfEmbeddings
  rfl

private theorem baseFixingExtensionQuotientEquivGaloisGroup_mk_apply
    (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
    (τ : (closedFixingSubgroup K Ω
      (⊥ : IntermediateField K Ω)).toSubgroup) (x : E) :
    E.val ((baseFixingExtensionQuotientEquivGaloisGroup K Ω E
      (QuotientGroup.mk τ)) x) = τ.1 (E.val x) := by
  have hq :
      baseFixingExtensionQuotientEquivAmbient K Ω E
          (QuotientGroup.mk τ) =
        QuotientGroup.mk' (closedFixingSubgroup K Ω E).toSubgroup τ.1 := by
    rfl
  have hn := InfiniteGalois.normalAutEquivQuotient_apply
    (closedFixingSubgroup K Ω E) τ.1
  change InfiniteGalois.normalAutEquivQuotient (closedFixingSubgroup K Ω E)
      (QuotientGroup.mk' _ τ.1) = _ at hn
  rw [baseFixingExtensionQuotientEquivGaloisGroup, MulEquiv.trans_apply, hq,
    MulEquiv.trans_apply, hn, AlgEquiv.autCongr_apply]
  simp only [AlgEquiv.trans_apply, IntermediateField.equivOfEq_symm,
    IntermediateField.equivOfEq_apply]
  change
    (((AlgEquiv.restrictNormalHom
      (IntermediateField.fixedField
        (closedFixingSubgroup K Ω E).toSubgroup) τ.1)
      ⟨E.val x, _⟩ : IntermediateField.fixedField
        (closedFixingSubgroup K Ω E).toSubgroup) : Ω) =
      τ.1 (E.val x)
  calc
    (((AlgEquiv.restrictNormalHom
      (IntermediateField.fixedField
        (closedFixingSubgroup K Ω E).toSubgroup) τ.1)
      ⟨E.val x, _⟩ : IntermediateField.fixedField
        (closedFixingSubgroup K Ω E).toSubgroup) : Ω) =
        τ.1 (E.val x) := by
      rw [AlgEquiv.restrictNormalHom_apply]

@[simp]
theorem finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding_mk_apply
    (i : L →ₐ[K] SeparableClosure K) (τ : (canonicalAbstractBaseField K).toSubgroup) (x : L) :
    i ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i
      (QuotientGroup.mk τ)) x) = τ.1 (i x) := by
  let E := finiteGaloisFieldRangeOfEmbedding K L i
  let e := finiteGaloisFieldRangeEquivOfEmbedding K L i
  let g := baseFixingExtensionQuotientEquivGaloisGroup
    K (SeparableClosure K) E (QuotientGroup.mk τ)
  have hb := baseFixingExtensionQuotientEquivGaloisGroup_mk_apply
    K (SeparableClosure K) E τ (e x)
  have he (y : E) : i (e.symm y) = E.val y := by
    exact congrArg Subtype.val (e.apply_symm_apply y)
  change i (((e.autCongr).symm g) x) = τ.1 (i x)
  calc
    i (((e.autCongr).symm g) x) = E.val (g (e x)) := by
      simpa only [AlgEquiv.autCongr_symm, AlgEquiv.autCongr_apply,
        AlgEquiv.trans_apply, AlgEquiv.symm_symm] using he (g (e x))
    _ = τ.1 (E.val (e x)) := hb
    _ = τ.1 (i x) := rfl

@[simp]
theorem finiteNormQuotientEquivEmbeddedNormQuotient_finiteNormClass_baseUnit
    (i : L →ₐ[K] SeparableClosure K) (x : Kˣ) :
    finiteNormQuotientEquivEmbeddedNormQuotient
        K (SeparableClosure K) L i
        (finiteNormClass (canonicalAbsoluteUnitsRepresentation K) (canonicalAbstractBaseField K)
          (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
          (fixingSubgroupLeBase K (SeparableClosure K)
            (finiteGaloisFieldRangeOfEmbedding K L i))
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
            (Additive.ofMul x))) =
      (MonoidHom.toAdditive (normClass K L))
        (Additive.ofMul x) := by
  calc
    finiteNormQuotientEquivEmbeddedNormQuotient
        K (SeparableClosure K) L i
        (finiteNormClass (canonicalAbsoluteUnitsRepresentation K) (canonicalAbstractBaseField K)
          (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
          (fixingSubgroupLeBase K (SeparableClosure K)
            (finiteGaloisFieldRangeOfEmbedding K L i))
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
            (Additive.ofMul x))) =
      (MulEquiv.toAdditive
        (normQuotientEquivOfNormSubgroupEq K (AlgHom.fieldRange i) L
          (localNormSubgroup_fieldRange_eq K (SeparableClosure K) L i)))
        ((MonoidHom.toAdditive (normClass K (AlgHom.fieldRange i)))
          (Additive.ofMul x)) := by
      simp [concreteAbsoluteUnitsRepresentation, concreteAbstractBaseField,
        finiteGaloisClosedFixingSubgroupOfEmbedding,
        finiteGaloisFieldRangeOfEmbedding]
    _ = (MonoidHom.toAdditive (normClass K L)) (Additive.ofMul x) := by
      change Additive.ofMul
          ((normQuotientEquivOfNormSubgroupEq K (AlgHom.fieldRange i) L
            (localNormSubgroup_fieldRange_eq K (SeparableClosure K) L i))
              (normClass K (AlgHom.fieldRange i) x)) =
        Additive.ofMul (normClass K L x)
      exact congrArg Additive.ofMul
        (normQuotientEquivOfNormSubgroupEq_normClass K (AlgHom.fieldRange i) L
          (localNormSubgroup_fieldRange_eq K (SeparableClosure K) L i) x)

@[simp]
theorem finiteGaloisNormConjugationOfEmbeddings_finiteNormClass_baseUnit
    (i j : L →ₐ[K] SeparableClosure K) (x : Kˣ) :
    finiteGaloisNormConjugationOfEmbeddings K L i j
        (finiteNormClass (canonicalAbsoluteUnitsRepresentation K) (canonicalAbstractBaseField K)
          (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
          (fixingSubgroupLeBase K (SeparableClosure K)
            (finiteGaloisFieldRangeOfEmbedding K L i))
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
            (Additive.ofMul x))) =
      finiteNormClass (canonicalAbsoluteUnitsRepresentation K) (canonicalAbstractBaseField K)
        (finiteGaloisClosedFixingSubgroupOfEmbedding K L j)
        (fixingSubgroupLeBase K (SeparableClosure K)
          (finiteGaloisFieldRangeOfEmbedding K L j))
        (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
          (Additive.ofMul x)) := by
  let hLK := fixingSubgroupLeBase K (SeparableClosure K)
    (finiteGaloisFieldRangeOfEmbedding K L i)
  let s := (finiteGaloisEmbeddingConjugator K L i j)⁻¹
  have hB := finiteGaloisBase_conjugator K s
  have hH : conjugateClosedSubgroup
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) s =
      finiteGaloisClosedFixingSubgroupOfEmbedding K L j :=
    finiteGaloisClosedFixingSubgroup_conjugator K L i j
  let hConjFinite := finite_conjugateExtension (canonicalAbstractBaseField K)
    (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) hLK s
  let a := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
    (Additive.ofMul x)
  have ha :
      AddEquiv.addSubgroupCongr
          (congrArg (ambientFixedAddSubgroup (canonicalAbsoluteUnitsRepresentation K)) hB)
          (conjugateFixedElement (canonicalAbsoluteUnitsRepresentation K) (canonicalAbstractBaseField K) s a) =
      baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
        (Additive.ofMul x) := by
    apply Subtype.ext
    rw [AddEquiv.addSubgroupCongr_apply,
      conjugateFixedElement_coe]
    apply Additive.ext
    apply Units.ext
    change finiteGaloisEmbeddingConjugator K L i j
        (algebraMap K (SeparableClosure K) (x : K)) =
      algebraMap K (SeparableClosure K) (x : K)
    exact (finiteGaloisEmbeddingConjugator K L i j).commutes (x : K)
  let hLjK : (finiteGaloisClosedFixingSubgroupOfEmbedding K L j).toSubgroup ≤
      (canonicalAbstractBaseField K).toSubgroup :=
    fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L j)
  let c := finiteNormQuotientCongr (canonicalAbsoluteUnitsRepresentation K)
    (K := conjugateClosedSubgroup (canonicalAbstractBaseField K) s)
    (L := conjugateClosedSubgroup
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) s)
    (K' := canonicalAbstractBaseField K) (L' := finiteGaloisClosedFixingSubgroupOfEmbedding K L j)
    (hFinite := hConjFinite)
    (hFinite' := finiteGaloisExtensionQuotientOfEmbedding_finite K L j)
    (conjugateClosedSubgroup_mono hLK s) hLjK hB hH
  have hfactor := finiteGaloisNormConjugationOfEmbeddings_apply_factor K L i j
    (finiteNormClass (canonicalAbsoluteUnitsRepresentation K) (canonicalAbstractBaseField K)
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) hLK a)
  have hnorm := finiteReciprocityNaturalityConjugationNormMap_finiteNormClass
    (canonicalAbsoluteUnitsRepresentation K) (canonicalAbstractBaseField K) (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) hLK s a
  have hclass := finiteNormQuotientCongr_finiteNormClass (canonicalAbsoluteUnitsRepresentation K)
    (K := conjugateClosedSubgroup (canonicalAbstractBaseField K) s)
    (L := conjugateClosedSubgroup
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) s)
    (K' := canonicalAbstractBaseField K) (L' := finiteGaloisClosedFixingSubgroupOfEmbedding K L j)
    (hFinite := hConjFinite)
    (hFinite' := finiteGaloisExtensionQuotientOfEmbedding_finite K L j)
    (conjugateClosedSubgroup_mono hLK s) hLjK hB hH
    (conjugateFixedElement (canonicalAbsoluteUnitsRepresentation K) (canonicalAbstractBaseField K) s a)
  exact hfactor.trans ((congrArg c hnorm).trans
    (hclass.trans (congrArg (finiteNormClass (canonicalAbsoluteUnitsRepresentation K) (canonicalAbstractBaseField K)
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L j) hLjK) ha)))

theorem finiteGaloisAbstractQuotientEquivGaloisGroup_conjugation
    (i j : L →ₐ[K] SeparableClosure K)
    (z : Group.Abelianization
      (finiteGaloisAbstractExtensionOfEmbedding K L i).extensionQuotient) :
    (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L j).abelianizationCongr
        ((finiteGaloisConjugationOfEmbeddings K L i j).abelianizationCongr z) =
      (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i).abelianizationCongr z := by
  refine QuotientGroup.induction_on z ?_
  intro q
  have hraw :
      finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L j
          (finiteGaloisConjugationOfEmbeddings K L i j q) =
        finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i q := by
    refine QuotientGroup.induction_on q ?_
    intro τ
    rw [finiteGaloisConjugationOfEmbeddings_mk]
    apply AlgEquiv.ext
    intro x
    apply j.injective
    let σ := finiteGaloisEmbeddingConjugator K L i j
    calc
      j ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L j
          (QuotientGroup.mk
            (finiteGaloisConjugateBaseElement K L i j τ))) x) =
          (finiteGaloisConjugateBaseElement K L i j τ).1 (j x) :=
        finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding_mk_apply
          K L j (finiteGaloisConjugateBaseElement K L i j τ) x
      _ = σ (τ.1 (i x)) := by
        have hinv : σ⁻¹ (j x) = i x := by
          apply σ.injective
          simp [σ]
        simp [finiteGaloisConjugateBaseElement, σ, hinv]
      _ = σ (i ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i
          (QuotientGroup.mk τ)) x)) := by
        exact congrArg σ
          (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding_mk_apply
            K L i τ x).symm
      _ = j ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i
          (QuotientGroup.mk τ)) x) :=
        finiteGaloisEmbeddingConjugator_apply K L i j _
  calc
    (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L j).abelianizationCongr
        ((finiteGaloisConjugationOfEmbeddings K L i j).abelianizationCongr
          (Group.Abelianization.of q)) =
      (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L j).abelianizationCongr
        (Group.Abelianization.of
          (finiteGaloisConjugationOfEmbeddings K L i j q)) :=
      congrArg
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L j).abelianizationCongr
        (abelianizationCongr_of
          (finiteGaloisConjugationOfEmbeddings K L i j) q)
    _ = Group.Abelianization.of
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L j
          (finiteGaloisConjugationOfEmbeddings K L i j q)) :=
      abelianizationCongr_of
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L j) _
    _ = Group.Abelianization.of
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i q) :=
      congrArg Group.Abelianization.of hraw
    _ = (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i).abelianizationCongr
        (Group.Abelianization.of q) :=
      (abelianizationCongr_of
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i) q).symm

theorem finiteGaloisAbstractQuotientEquivGaloisGroup_conjugation_additive
    (i j : L →ₐ[K] SeparableClosure K)
    (z : Additive (Group.Abelianization
      (finiteGaloisAbstractExtensionOfEmbedding K L i).extensionQuotient)) :
    MulEquiv.toAdditive
        ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L j).abelianizationCongr)
        (MulEquiv.toAdditive
          ((finiteGaloisConjugationOfEmbeddings K L i j).abelianizationCongr) z) =
      MulEquiv.toAdditive
        ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i).abelianizationCongr) z := by
  apply Additive.toMul.injective
  exact finiteGaloisAbstractQuotientEquivGaloisGroup_conjugation
    K L i j z.toMul

theorem finiteNormQuotientEquivEmbeddedNormQuotient_conjugation
    (i j : L →ₐ[K] SeparableClosure K)
    (a : FiniteNormQuotient (canonicalAbsoluteUnitsRepresentation K) (canonicalAbstractBaseField K)
      (finiteGaloisAbstractExtensionOfEmbedding K L i).field
      (finiteGaloisAbstractExtensionOfEmbedding K L i).below) :
    finiteNormQuotientEquivEmbeddedNormQuotient
        K (SeparableClosure K) L j
        (finiteGaloisNormConjugationOfEmbeddings K L i j a) =
      finiteNormQuotientEquivEmbeddedNormQuotient
        K (SeparableClosure K) L i a := by
  obtain ⟨a₀, rfl⟩ := finiteNormClass_surjective (canonicalAbsoluteUnitsRepresentation K) (canonicalAbstractBaseField K)
    (finiteGaloisAbstractExtensionOfEmbedding K L i).field
    (finiteGaloisAbstractExtensionOfEmbedding K L i).below a
  let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
  let x : Additive Kˣ := e.symm a₀
  have hx : e x = a₀ := e.apply_symm_apply a₀
  rw [← hx]
  cases x with
  | ofMul x =>
      change finiteNormQuotientEquivEmbeddedNormQuotient
          K (SeparableClosure K) L j
          (finiteGaloisNormConjugationOfEmbeddings K L i j
            (finiteNormClass (canonicalAbsoluteUnitsRepresentation K) (canonicalAbstractBaseField K)
              (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
              (fixingSubgroupLeBase K (SeparableClosure K)
                (finiteGaloisFieldRangeOfEmbedding K L i))
              (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
                (Additive.ofMul x)))) =
        finiteNormQuotientEquivEmbeddedNormQuotient
          K (SeparableClosure K) L i
          (finiteNormClass (canonicalAbsoluteUnitsRepresentation K) (canonicalAbstractBaseField K)
            (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
            (fixingSubgroupLeBase K (SeparableClosure K)
              (finiteGaloisFieldRangeOfEmbedding K L i))
            (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
              (Additive.ofMul x)))
      rw [finiteGaloisNormConjugationOfEmbeddings_finiteNormClass_baseUnit,
        finiteNormQuotientEquivEmbeddedNormQuotient_finiteNormClass_baseUnit,
        finiteNormQuotientEquivEmbeddedNormQuotient_finiteNormClass_baseUnit]

private theorem reciprocityTransport_pointwise
    {A B C D E F : Type}
    (q : A → B) (b : C → D)
    (ri : A ≃ C) (rj : B ≃ D)
    (ni : C → E) (nj : D → E)
    (si : A ≃ F) (sj : B ≃ F)
    (hsource : ∀ z, sj (q z) = si z)
    (hnorm : ∀ a, nj (b a) = ni a)
    (hforward : ∀ z, b (ri z) = rj (q z))
    (x : F) :
    ni (ri (si.symm x)) = nj (rj (sj.symm x)) := by
  have hq : q (si.symm x) = sj.symm x := by
    apply sj.injective
    calc
      sj (q (si.symm x)) = si (si.symm x) := hsource (si.symm x)
      _ = x := si.apply_symm_apply x
      _ = sj (sj.symm x) := (sj.apply_symm_apply x).symm
  calc
    ni (ri (si.symm x)) = nj (b (ri (si.symm x))) :=
      (hnorm (ri (si.symm x))).symm
    _ = nj (rj (q (si.symm x))) := congrArg nj (hforward (si.symm x))
    _ = nj (rj (sj.symm x)) := congrArg (fun z ↦ nj (rj z)) hq

theorem concreteReciprocityAddEquivOfEmbedding_eq
    (i j : L →ₐ[K] SeparableClosure K)
    (D : DegreeData (canonicalAbsoluteGaloisGroup K)) (v : ValuationData D (canonicalAbsoluteUnitsRepresentation K))
    (hcf : SatisfiesClassFieldAxiom (canonicalAbsoluteUnitsRepresentation K)) :
    concreteReciprocityAddEquivOfEmbedding K L i D v hcf =
      concreteReciprocityAddEquivOfEmbedding K L j D v hcf := by
  let Ei := finiteGaloisAbstractExtensionOfEmbedding K L i
  let Ej := finiteGaloisAbstractExtensionOfEmbedding K L j
  let hBAbsolute : Finite ((baseField (canonicalAbsoluteGaloisGroup K)).toSubgroup ⧸
      extensionSubgroup (baseField (canonicalAbsoluteGaloisGroup K)) (canonicalAbstractBaseField K) (le_baseField (canonicalAbstractBaseField K))) := by
    exact (intrinsicFiniteAbstractBase K).finite
  let hEiNormal :
      (extensionSubgroup
        (intrinsicFiniteAbstractBase K).field Ei.field Ei.below).Normal :=
    Ei.normal
  let hEjNormal :
      (extensionSubgroup
        (intrinsicFiniteAbstractBase K).field Ej.field Ej.below).Normal :=
    Ej.normal
  let q := MulEquiv.toAdditive
    ((finiteGaloisConjugationOfEmbeddings K L i j).abelianizationCongr)
  let b := finiteGaloisNormConjugationOfEmbeddings K L i j
  let ri := D.abstractReciprocityEquiv
    (canonicalAbsoluteUnitsRepresentation K) v hcf (intrinsicFiniteAbstractBase K) Ei
  let rj := D.abstractReciprocityEquiv
    (canonicalAbsoluteUnitsRepresentation K) v hcf (intrinsicFiniteAbstractBase K) Ej
  let ni := finiteNormQuotientEquivEmbeddedNormQuotient
    K (SeparableClosure K) L i
  let nj := finiteNormQuotientEquivEmbeddedNormQuotient
    K (SeparableClosure K) L j
  let si := MulEquiv.toAdditive
    ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i).abelianizationCongr)
  let sj := MulEquiv.toAdditive
    ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L j).abelianizationCongr)
  have hsource (z : Additive (Group.Abelianization Ei.extensionQuotient)) :
      sj (q z) = si z := by
    exact finiteGaloisAbstractQuotientEquivGaloisGroup_conjugation_additive
      K L i j z
  have hnorm (a : FiniteNormQuotient (canonicalAbsoluteUnitsRepresentation K) (canonicalAbstractBaseField K) Ei.field Ei.below) :
      nj (b a) = ni a := by
    exact finiteNormQuotientEquivEmbeddedNormQuotient_conjugation
      K L i j a
  have hinv :
      q.toAddMonoidHom.comp
          (D.normResidueSymbol (canonicalAbsoluteUnitsRepresentation K) v hcf
            (intrinsicFiniteAbstractBase K) Ei).toAddMonoidHom =
        (D.normResidueSymbol (canonicalAbsoluteUnitsRepresentation K) v hcf
          (intrinsicFiniteAbstractBase K) Ej).toAddMonoidHom.comp b := by
    let σ := finiteGaloisEmbeddingConjugator K L i j
    let Hi := finiteGaloisClosedFixingSubgroupOfEmbedding K L i
    let Hj := finiteGaloisClosedFixingSubgroupOfEmbedding K L j
    let hLK : Hi.toSubgroup ≤ (canonicalAbstractBaseField K).toSubgroup :=
      fixingSubgroupLeBase K (SeparableClosure K)
        (finiteGaloisFieldRangeOfEmbedding K L i)
    let hLjK : Hj.toSubgroup ≤ (canonicalAbstractBaseField K).toSubgroup :=
      fixingSubgroupLeBase K (SeparableClosure K)
        (finiteGaloisFieldRangeOfEmbedding K L j)
    let s := σ⁻¹
    have hB := finiteGaloisBase_conjugator K σ⁻¹
    have hH := finiteGaloisClosedFixingSubgroup_conjugator K L i j
    let hConj := conjugateClosedSubgroup_mono hLK s
    let hHiNormal :
        (extensionSubgroup
          (intrinsicFiniteAbstractBase K).field Hi hLK).Normal := by
      exact (finiteGaloisAbstractExtensionOfEmbedding K L i).normal
    let hHiFinite : Finite
        ((intrinsicFiniteAbstractBase K).field.toSubgroup ⧸
          extensionSubgroup (intrinsicFiniteAbstractBase K).field Hi hLK) := by
      exact finiteGaloisExtensionQuotientOfEmbedding_finite K L i
    let hConjNormal :
        (extensionSubgroup ((intrinsicFiniteAbstractBase K).conjugate s).field
          (conjugateClosedSubgroup Hi s) hConj).Normal := by
      exact finiteGaloisEmbeddingConjugate_normal K L i s
    let hConjFinite := finite_conjugateExtension (canonicalAbstractBaseField K) Hi hLK s
    let hConjAbsolute : Finite ((baseField (canonicalAbsoluteGaloisGroup K)).toSubgroup ⧸
        extensionSubgroup (baseField (canonicalAbsoluteGaloisGroup K))
          (conjugateClosedSubgroup (canonicalAbstractBaseField K) s)
          (le_baseField (conjugateClosedSubgroup (canonicalAbstractBaseField K) s))) :=
      Finite.of_equiv
        ((baseField (canonicalAbsoluteGaloisGroup K)).toSubgroup ⧸
          extensionSubgroup (baseField (canonicalAbsoluteGaloisGroup K)) (canonicalAbstractBaseField K) (le_baseField (canonicalAbstractBaseField K)))
        (by
          simpa [baseField] using
            (absoluteConjugateCosetEquiv (canonicalAbstractBaseField K) s).symm)
    let q₀ := MonoidHom.toAdditive
      (normResidueNaturalityAbelianizedConjugation (canonicalAbstractBaseField K) Hi hLK s).toMonoidHom
    let b₀ := finiteReciprocityNaturalityConjugationNormMap (canonicalAbsoluteUnitsRepresentation K) (canonicalAbstractBaseField K) Hi hLK s
    let qt := MulEquiv.toAdditive
      ((extensionQuotientCongr hConj hLjK hB hH).abelianizationCongr)
    let bt := finiteNormQuotientCongr (canonicalAbsoluteUnitsRepresentation K)
      (hFinite := hConjFinite)
      (hFinite' := finiteGaloisExtensionQuotientOfEmbedding_finite K L j)
      hConj hLjK hB hH
    have hraw := D.normResidueNaturality_conjugation (canonicalAbsoluteUnitsRepresentation K) v hcf
      (intrinsicFiniteAbstractBase K) Hi hLK s
    have htransport := normResidueSymbol_congr D (canonicalAbsoluteUnitsRepresentation K) v hcf
      (conjugateClosedSubgroup (canonicalAbstractBaseField K) s)
      (conjugateClosedSubgroup Hi s) (canonicalAbstractBaseField K) Hj hConj hLjK hB hH
    apply AddMonoidHom.ext
    intro a
    have hrawa := DFunLike.congr_fun hraw a
    have htransporta := DFunLike.congr_fun htransport (b₀ a)
    have hcombined :
        qt (q₀ (D.normResidueSymbol (canonicalAbsoluteUnitsRepresentation K) v hcf
          (intrinsicFiniteAbstractBase K) Ei a)) =
          D.normResidueSymbol (canonicalAbsoluteUnitsRepresentation K) v hcf
            (intrinsicFiniteAbstractBase K) Ej (bt (b₀ a)) := by
      exact (congrArg qt hrawa).trans htransporta
    have hqfactor :
        q (D.normResidueSymbol (canonicalAbsoluteUnitsRepresentation K) v hcf
          (intrinsicFiniteAbstractBase K) Ei a) =
          qt (q₀ (D.normResidueSymbol (canonicalAbsoluteUnitsRepresentation K) v hcf
            (intrinsicFiniteAbstractBase K) Ei a)) := by
      change Additive.ofMul
          ((finiteGaloisConjugationOfEmbeddings K L i j).abelianizationCongr
            (D.normResidueSymbol (canonicalAbsoluteUnitsRepresentation K) v hcf
              (intrinsicFiniteAbstractBase K) Ei a).toMul) =
        Additive.ofMul
          ((extensionQuotientCongr hConj hLjK hB hH).abelianizationCongr
            ((finiteReciprocityNaturalityConjugation (canonicalAbstractBaseField K) Hi hLK s).abelianizationCongr
              (D.normResidueSymbol (canonicalAbsoluteUnitsRepresentation K) v hcf
                (intrinsicFiniteAbstractBase K) Ei a).toMul))
      exact congrArg Additive.ofMul
        (finiteGaloisConjugationOfEmbeddings_abelianization_factor
          K L i j
          (D.normResidueSymbol (canonicalAbsoluteUnitsRepresentation K) v hcf
            (intrinsicFiniteAbstractBase K) Ei a).toMul)
    have hbfactor : b a = bt (b₀ a) := by
      exact finiteGaloisNormConjugationOfEmbeddings_apply_factor K L i j a
    change q (D.normResidueSymbol (canonicalAbsoluteUnitsRepresentation K) v hcf
      (intrinsicFiniteAbstractBase K) Ei a) =
      D.normResidueSymbol (canonicalAbsoluteUnitsRepresentation K) v hcf
        (intrinsicFiniteAbstractBase K) Ej (b a)
    exact hqfactor.trans (hcombined.trans
      (congrArg (D.normResidueSymbol (canonicalAbsoluteUnitsRepresentation K) v hcf
        (intrinsicFiniteAbstractBase K) Ej) hbfactor.symm))
  have hforward (z : Additive (Group.Abelianization Ei.extensionQuotient)) :
      b (ri z) = rj (q z) := by
    have hz := DFunLike.congr_fun hinv (ri z)
    change q (ri.symm (ri z)) = rj.symm (b (ri z)) at hz
    calc
      b (ri z) = rj (rj.symm (b (ri z))) :=
        (rj.apply_symm_apply (b (ri z))).symm
      _ = rj (q (ri.symm (ri z))) := congrArg rj hz.symm
      _ = rj (q z) := by rw [ri.symm_apply_apply]
  apply AddEquiv.ext
  intro x
  change ni (ri (si.symm x)) = nj (rj (sj.symm x))
  exact reciprocityTransport_pointwise q b ri.toEquiv rj.toEquiv ni nj
    si.toEquiv sj.toEquiv hsource hnorm hforward x

end EmbeddingConjugation

theorem concreteReciprocityEquivOfEmbedding_eq
    (i j : L →ₐ[K] SeparableClosure K)
    (D : DegreeData (canonicalAbsoluteGaloisGroup K)) (v : ValuationData D (canonicalAbsoluteUnitsRepresentation K))
    (hcf : SatisfiesClassFieldAxiom (canonicalAbsoluteUnitsRepresentation K)) :
    concreteReciprocityEquivOfEmbedding K L i D v hcf =
      concreteReciprocityEquivOfEmbedding K L j D v hcf := by
  apply MulEquiv.ext
  intro x
  have h := DFunLike.congr_fun
    (concreteReciprocityAddEquivOfEmbedding_eq K L i j D v hcf)
    (Additive.ofMul x)
  exact congrArg Additive.toMul h

theorem concreteNormResidueSymbolOfEmbedding_eq
    (i j : L →ₐ[K] SeparableClosure K)
    (D : DegreeData (canonicalAbsoluteGaloisGroup K)) (v : ValuationData D (canonicalAbsoluteUnitsRepresentation K))
    (hcf : SatisfiesClassFieldAxiom (canonicalAbsoluteUnitsRepresentation K)) :
    concreteNormResidueSymbolOfEmbedding K L i D v hcf =
      concreteNormResidueSymbolOfEmbedding K L j D v hcf := by
  rw [concreteNormResidueSymbolOfEmbedding,
    concreteNormResidueSymbolOfEmbedding,
    concreteReciprocityEquivOfEmbedding_eq K L i j D v hcf]

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.Main
section
namespace LocalClassFieldTheory

open LocalFieldTheory

noncomputable section

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FiniteDimensional K L] [IsGalois K L]

noncomputable def abelianizationEquivNormQuotient :
    Group.Abelianization (Gal(L / K)) ≃* NormQuotient K L :=
  concreteReciprocityEquiv K L
    (localResidueDatum K)
    (localHenselianValuation K)
    (separableClosureUnits_isClassFormation K)

private theorem abelianizationEquivNormQuotient_eq_of_embedding
    (i : L →ₐ[K] SeparableClosure K) :
    abelianizationEquivNormQuotient K L =
      concreteReciprocityEquivOfEmbedding K L i
        (localResidueDatum K)
        (localHenselianValuation K)
        (separableClosureUnits_isClassFormation K) := by
  simpa [abelianizationEquivNormQuotient, concreteReciprocityEquiv] using
    (concreteReciprocityEquivOfEmbedding_eq K L
      (AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L) i
      (localResidueDatum K)
      (localHenselianValuation K)
      (separableClosureUnits_isClassFormation K))

noncomputable def localArtinMonoidHom :
    Kˣ →* Group.Abelianization (Gal(L / K)) :=
  (abelianizationEquivNormQuotient K L).symm.toMonoidHom.comp
    (normClass K L)

theorem localArtinMonoidHom_eq_of_embedding
    (i : L →ₐ[K] SeparableClosure K) :
    localArtinMonoidHom K L =
      concreteNormResidueSymbolOfEmbedding K L i
        (localResidueDatum K)
        (localHenselianValuation K)
        (separableClosureUnits_isClassFormation K) := by
  apply MonoidHom.ext
  intro x
  change (abelianizationEquivNormQuotient K L).symm
      (normClass K L x) =
    (concreteReciprocityEquivOfEmbedding K L i
      (localResidueDatum K)
      (localHenselianValuation K)
      (separableClosureUnits_isClassFormation K)).symm
        (normClass K L x)
  rw [abelianizationEquivNormQuotient_eq_of_embedding K L i]

theorem localArtinMonoidHom_surjective :
    Function.Surjective (localArtinMonoidHom K L) :=
  (abelianizationEquivNormQuotient K L).symm.surjective.comp
    (QuotientGroup.mk'_surjective (localNormSubgroup K L))

theorem localArtinMonoidHom_ker :
    (localArtinMonoidHom K L).ker = localNormSubgroup K L := by
  ext x
  rw [MonoidHom.mem_ker]
  change
    (abelianizationEquivNormQuotient K L).symm
        (normClass K L x) = 1 ↔
      x ∈ localNormSubgroup K L
  constructor
  · intro hx
    have hx' := congrArg (abelianizationEquivNormQuotient K L) hx
    rw [(abelianizationEquivNormQuotient K L).apply_symm_apply, map_one] at hx'
    exact (normClass_eq_one_iff_mem K L x).mp hx'
  · intro hx
    have hq : normClass K L x = 1 :=
      (normClass_eq_one_iff_mem K L x).2 hx
    rw [hq, map_one]

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.LubinTate.FiniteLevel.ParameterCongruence
section
noncomputable section

open scoped Polynomial

universe u v w

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

theorem standardLubinTatePolynomial_map_eq_of_parameter_eq
    (F : LocalField.{u, v} K)
    {R : Type w} [CommRing R]
    (f : F.valuationSubring →+* R)
    {π ϖ : F.valuationSubring} (h : f π = f ϖ) :
    (standardLubinTatePolynomial F π).map f =
      (standardLubinTatePolynomial F ϖ).map f := by
  simp [standardLubinTatePolynomial, h]

theorem standardLubinTatePolynomialIterate_map_eq_of_parameter_eq
    (F : LocalField.{u, v} K)
    {R : Type w} [CommRing R]
    (f : F.valuationSubring →+* R)
    {π ϖ : F.valuationSubring} (h : f π = f ϖ) (n : ℕ) :
    (standardLubinTatePolynomialIterate F π n).map f =
      (standardLubinTatePolynomialIterate F ϖ n).map f := by
  induction n with
  | zero =>
      simp [standardLubinTatePolynomialIterate]
  | succ n ih =>
      rw [standardLubinTatePolynomialIterate_succ,
        standardLubinTatePolynomialIterate_succ,
        Polynomial.map_comp, Polynomial.map_comp,
        standardLubinTatePolynomial_map_eq_of_parameter_eq F f h, ih]

theorem standardLubinTatePrimitivePolynomial_map_eq_of_parameter_eq
    (F : LocalField.{u, v} K)
    {R : Type w} [CommRing R]
    (f : F.valuationSubring →+* R)
    {π ϖ : F.valuationSubring} (h : f π = f ϖ) (n : ℕ) :
    (standardLubinTatePrimitivePolynomial F π n).map f =
      (standardLubinTatePrimitivePolynomial F ϖ n).map f := by
  simp only [standardLubinTatePrimitivePolynomial,
    Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C,
    standardLubinTatePolynomialIterate_map_eq_of_parameter_eq F f h n, h]

theorem standardLubinTatePrimitivePolynomial_eval₂_eq_of_parameter_eq
    (F : LocalField.{u, v} K)
    {R : Type w} [CommRing R]
    (f : F.valuationSubring →+* R)
    {π ϖ : F.valuationSubring} (h : f π = f ϖ)
    (n : ℕ) (x : R) :
    Polynomial.eval₂ f x
        (standardLubinTatePrimitivePolynomial F π n) =
      Polynomial.eval₂ f x
        (standardLubinTatePrimitivePolynomial F ϖ n) := by
  have hpoly :=
    standardLubinTatePrimitivePolynomial_map_eq_of_parameter_eq
      F f h n
  simpa only [Polynomial.eval_map] using
    congrArg (fun p : Polynomial R ↦ p.eval x) hpoly

theorem standardLubinTatePrimitivePolynomial_eval₂_sub_mem_of_parameter_sub_mem
    (F : LocalField.{u, v} K)
    {R : Type w} [CommRing R]
    (f : F.valuationSubring →+* R) (I : Ideal R)
    {π ϖ : F.valuationSubring} (h : f π - f ϖ ∈ I)
    (n : ℕ) (x : R) :
    Polynomial.eval₂ f x
          (standardLubinTatePrimitivePolynomial F π n) -
        Polynomial.eval₂ f x
          (standardLubinTatePrimitivePolynomial F ϖ n) ∈ I := by
  let q : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hparameter : q (f π) = q (f ϖ) := by
    exact
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem
        (I := I) (f π) (f ϖ)).2 h
  have heval :
      Polynomial.eval₂ (q.comp f) (q x)
          (standardLubinTatePrimitivePolynomial F π n) =
        Polynomial.eval₂ (q.comp f) (q x)
          (standardLubinTatePrimitivePolynomial F ϖ n) :=
    standardLubinTatePrimitivePolynomial_eval₂_eq_of_parameter_eq
      F (q.comp f) hparameter n (q x)
  apply
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem
      (I := I)
      (Polynomial.eval₂ f x
        (standardLubinTatePrimitivePolynomial F π n))
      (Polynomial.eval₂ f x
        (standardLubinTatePrimitivePolynomial F ϖ n))).1
  calc
    q (Polynomial.eval₂ f x
        (standardLubinTatePrimitivePolynomial F π n)) =
        Polynomial.eval₂ (q.comp f) (q x)
          (standardLubinTatePrimitivePolynomial F π n) := by
      exact Polynomial.hom_eval₂ _ _ _ _
    _ = Polynomial.eval₂ (q.comp f) (q x)
          (standardLubinTatePrimitivePolynomial F ϖ n) :=
      heval
    _ = q (Polynomial.eval₂ f x
          (standardLubinTatePrimitivePolynomial F ϖ n)) := by
      exact (Polynomial.hom_eval₂ _ _ _ _).symm

end LubinTate

end
end


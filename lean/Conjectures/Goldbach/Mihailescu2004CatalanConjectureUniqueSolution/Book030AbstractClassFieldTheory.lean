import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book026AbstractClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Support

-- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.FiniteFieldUnitMaps
section
universe u v

namespace ClassFormation

open KummerTheory
open CyclicCohomology

noncomputable section

open CategoryTheory
open scoped BigOperators

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace FiniteAbstractField

instance toFiniteResidueAbstractField_extensionNormal
    (K : FiniteAbstractField G) (D : DegreeData G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hnormal : (extensionSubgroup K.field L hLK).Normal] :
    (extensionSubgroup (K.toFiniteResidueAbstractField D).field L hLK).Normal := by
  change (extensionSubgroup K.field L hLK).Normal
  exact hnormal

instance toFiniteResidueAbstractField_extensionFinite
    (K : FiniteAbstractField G) (D : DegreeData G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)] :
    Finite ((K.toFiniteResidueAbstractField D).field.toSubgroup ⧸
      extensionSubgroup (K.toFiniteResidueAbstractField D).field L hLK) := by
  change Finite
    (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)
  exact hfinite

end FiniteAbstractField

namespace ValuationData

variable {D : DegreeData G} {A : Rep ℤ G}

private theorem ambientFixedAddSubgroup_transport_coe
    (K L : FiniteAbstractField G) (h : K = L)
    (a : ambientFixedAddSubgroup A K.field) :
    (((h ▸ a : ambientFixedAddSubgroup A L.field) : A.V)) = a.1 := by
  cases h
  rfl

private theorem valuationAt_transport
    (v : ValuationData D A) (K L : FiniteAbstractField G) (h : K = L)
    (a : ambientFixedAddSubgroup A K.field) :
    v.valuationAt L (h ▸ a) = v.valuationAt K a := by
  cases h
  rfl

theorem valuationAt_frobeniusFixedFieldAction
    (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : DegreeData.FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK)
    (q : K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK)
    (hq : q * σ.1 = σ.1 * q)
    [Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G)
        (D.frobeniusFixedField K L hLK σ)
        (le_baseField (D.frobeniusFixedField K L hLK σ)))]
    (a : ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σ)) :
    v.valuationAt (D.frobeniusFixedAbstractField K L hLK σ)
        (D.frobeniusFixedFieldAction A K L hLK σ q hq a) =
      v.valuationAt (D.frobeniusFixedAbstractField K L hLK σ) a := by
  let TF := D.frobeniusFixedAbstractField K L hLK σ
  let k : K.field.toSubgroup := Quotient.out q
  let hstable : conjugateClosedSubgroup TF.field k.1⁻¹ = TF.field :=
    D.conjugate_frobeniusFixedField_eq_of_commutes K L hLK σ q hq
  let CF := TF.conjugate k.1⁻¹
  let C := CF.field
  have hconj := v.normalizedValuation_conjugate TF k.1⁻¹ a
  let bC : ambientFixedAddSubgroup A C :=
    conjugateFixedElement A TF.field k.1⁻¹ a
  have hCFTF : CF = TF := by
    exact FiniteAbstractField.eq_of_field_eq CF TF hstable
  let bT : ambientFixedAddSubgroup A TF.field := hCFTF ▸ bC
  have hbTcoe : bT.1 = bC.1 := by
    exact ambientFixedAddSubgroup_transport_coe CF TF hCFTF bC
  have hvaluationTransport : v.valuationAt TF bT = v.valuationAt CF bC := by
    exact v.valuationAt_transport CF TF hCFTF bC
  have hbT : bT = D.frobeniusFixedFieldAction
      A K L hLK σ q hq a := by
    apply Subtype.ext
    change bT.1 =
      (D.frobeniusFixedFieldAction A K L hLK σ q hq a).1
    calc
      bT.1 = bC.1 := hbTcoe
      _ = A.ρ k.1 a.1 :=
        (conjugateFixedElement_coe A TF.field k.1⁻¹ a).trans
          (congrArg (fun s : G => A.ρ s a.1) (inv_inv k.1))
      _ = (D.frobeniusFixedFieldAction A K L hLK σ q hq a).1 := by rfl
  calc
    v.valuationAt TF (D.frobeniusFixedFieldAction A K L hLK σ q hq a) =
        v.valuationAt TF bT := congrArg (v.valuationAt TF) hbT.symm
    _ = v.valuationAt CF bC := hvaluationTransport
    _ = v.valuationAt TF a := by simpa [CF, C, bC] using hconj

noncomputable def frobeniusFixedFieldUnitAction
    (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : DegreeData.FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK)
    (q : K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK)
    (hq : q * σ.1 = σ.1 * q)
    [Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G)
        (D.frobeniusFixedField K L hLK σ)
        (le_baseField (D.frobeniusFixedField K L hLK σ)))] :
    v.unitAddSubgroup (D.frobeniusFixedAbstractField K L hLK σ) →+
      v.unitAddSubgroup (D.frobeniusFixedAbstractField K L hLK σ) where
  toFun u := ⟨D.frobeniusFixedFieldAction A K L hLK σ q hq u.1, by
    exact (v.mem_unitAddSubgroup_iff
      (D.frobeniusFixedAbstractField K L hLK σ)
      (D.frobeniusFixedFieldAction A K L hLK σ q hq u.1)).2
        ((v.valuationAt_frobeniusFixedFieldAction K L hLK σ q hq u.1).trans u.2)⟩
  map_zero' := by apply Subtype.ext; exact map_zero _
  map_add' _ _ := by apply Subtype.ext; exact map_add _ _ _

theorem fixedFieldInclusion_mem_unitAddSubgroup
    (v : ValuationData D A) (E : FiniteAbstractFieldExtension G)
    (u : v.unitAddSubgroup E.base) :
    fixedFieldInclusion A E.base.field E.field.field E.below u.1 ∈
      v.unitAddSubgroup E.field := by
  rw [v.mem_unitAddSubgroup_iff]
  apply Subtype.ext
  let ER := E.toFiniteResidueAbstractExtension D
  apply zHatMulNat_injective ER.residueDegree.property
  change (ER.residueDegree : ℕ) •
      ((v.valuationAt E.field
        (fixedFieldInclusion A E.base.field E.field.field E.below u.1) :
        v.valueGroup) : ZHat) =
    (ER.residueDegree : ℕ) • ((0 : v.valueGroup) : ZHat)
  have htower :=
    v.normalizedValuation_tower E
      (fixedFieldInclusion A E.base.field E.field.field E.below u.1)
  have htower' :
      (ER.residueDegree : ℕ) •
          ((v.valuationAt E.field
            (fixedFieldInclusion A E.base.field E.field.field E.below u.1) :
            v.valueGroup) : ZHat) =
        ((v.valuationAt E.base
          (relativeNorm A E.base.field E.field.field E.below
            (fixedFieldInclusion A E.base.field E.field.field E.below u.1)) :
              v.valueGroup) : ZHat) := by
    simpa [ER] using htower
  rw [htower']
  rw [show relativeNorm A E.base.field E.field.field E.below
      (fixedFieldInclusion A E.base.field E.field.field E.below u.1) =
        (E.degree : ℕ) • u.1 by
    exact relativeNorm_fixedFieldInclusion A E.toFiniteAbstractExtension u.1]
  rw [map_nsmul]
  have hu : v.valuationAt E.base u.1 = 0 := u.2
  simp [hu]

def finiteUnitInclusion
    (v : ValuationData D A) (E : FiniteAbstractFieldExtension G) :
    v.unitAddSubgroup E.base →+ v.unitAddSubgroup E.field where
  toFun u := ⟨fixedFieldInclusion A E.base.field E.field.field E.below u.1,
    v.fixedFieldInclusion_mem_unitAddSubgroup E u⟩
  map_zero' := by apply Subtype.ext; rfl
  map_add' _ _ := by apply Subtype.ext; rfl

theorem finiteUnitInclusion_transport_coe
    (v : ValuationData D A) (E : FiniteAbstractFieldExtension G)
    (F : FiniteAbstractField G) (h : E.field = F)
    (u : v.unitAddSubgroup E.base) :
    (((h ▸ v.finiteUnitInclusion E u : v.unitAddSubgroup F).1 :
        ambientFixedAddSubgroup A F.field) : A.V) = u.1.1 := by
  cases h
  rfl

theorem relativeNorm_mem_unitAddSubgroup
    (v : ValuationData D A) (E : FiniteAbstractFieldExtension G)
    (u : v.unitAddSubgroup E.field) :
    relativeNorm A E.base.field E.field.field E.below u.1 ∈
      v.unitAddSubgroup E.base := by
  rw [v.mem_unitAddSubgroup_iff]
  apply Subtype.ext
  have h := v.normalizedValuation_tower E u.1
  let ER := E.toFiniteResidueAbstractExtension D
  change (ER.residueDegree : ℕ) •
      ((v.valuationAt E.field u.1 : v.valueGroup) : ZHat) =
    ((v.valuationAt E.base
      (relativeNorm A E.base.field E.field.field E.below u.1) :
        v.valueGroup) : ZHat) at h
  have hu : v.valuationAt E.field u.1 = 0 := u.2
  simpa [hu] using h.symm

def finiteUnitNorm
    (v : ValuationData D A) (E : FiniteAbstractFieldExtension G) :
    v.unitAddSubgroup E.field →+ v.unitAddSubgroup E.base where
  toFun u := ⟨relativeNorm A E.base.field E.field.field E.below u.1,
    v.relativeNorm_mem_unitAddSubgroup E u⟩
  map_zero' := by apply Subtype.ext; exact map_zero _
  map_add' _ _ := by apply Subtype.ext; exact map_add _ _ _

end ValuationData
end

end ClassFormation
end


-- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.FixedTowerUnitCorrection
section
universe u v

namespace ClassFormation

open KummerTheory
open CyclicCohomology

noncomputable section

open CategoryTheory
open scoped BigOperators

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace ValuationData

variable {D : DegreeData G} {A : Rep ℤ G}

noncomputable def fixedTowerCorrection
    (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : DegreeData.FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σn : D.FrobeniusElements K L hLK)
    [Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G)
        (D.frobeniusFixedField K L hLK σn)
        (le_baseField (D.frobeniusFixedField K L hLK σn)))]
    {ι : Type v} (s : Finset ι)
    (φ : K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK)
    (hφσn : φ * σn.1 = σn.1 * φ)
    (τ : ι → K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK)
    (hτσn : ∀ i, τ i * σn.1 = σn.1 * τ i)
    (uBar :
      v.unitAddSubgroup (D.frobeniusFixedAbstractField K L hLK σn))
    (uBarᵢ : ι →
      v.unitAddSubgroup (D.frobeniusFixedAbstractField K L hLK σn)) :
    v.unitAddSubgroup (D.frobeniusFixedAbstractField K L hLK σn) :=
  v.frobeniusFixedFieldUnitAction K L hLK σn φ hφσn uBar -
    uBar -
    ∑ i ∈ s,
      (v.frobeniusFixedFieldUnitAction K L hLK σn
          (τ i) (hτσn i) (uBarᵢ i) - uBarᵢ i)

theorem fixedTowerCorrection_coe
    (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : DegreeData.FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σn : D.FrobeniusElements K L hLK)
    [Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G)
        (D.frobeniusFixedField K L hLK σn)
        (le_baseField (D.frobeniusFixedField K L hLK σn)))]
    {ι : Type v} (s : Finset ι)
    (φ : K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK)
    (hφσn : φ * σn.1 = σn.1 * φ)
    (τ : ι → K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK)
    (hτσn : ∀ i, τ i * σn.1 = σn.1 * τ i)
    (uBar :
      v.unitAddSubgroup (D.frobeniusFixedAbstractField K L hLK σn))
    (uBarᵢ : ι →
      v.unitAddSubgroup (D.frobeniusFixedAbstractField K L hLK σn)) :
    (v.fixedTowerCorrection K L hLK σn s φ hφσn
      τ hτσn uBar uBarᵢ).1 =
        (v.frobeniusFixedFieldUnitAction K L hLK σn
            φ hφσn uBar).1 -
          uBar.1 -
          ∑ i ∈ s,
            ((v.frobeniusFixedFieldUnitAction K L hLK σn
                (τ i) (hτσn i) (uBarᵢ i)).1 - (uBarᵢ i).1) := by
  let inclusion :=
    (v.unitAddSubgroup (D.frobeniusFixedAbstractField K L hLK σn)).subtype
  change inclusion (v.fixedTowerCorrection K L hLK σn s φ hφσn
    τ hτσn uBar uBarᵢ) =
      inclusion (v.frobeniusFixedFieldUnitAction K L hLK σn φ hφσn uBar) -
        inclusion uBar - ∑ i ∈ s,
          (inclusion (v.frobeniusFixedFieldUnitAction K L hLK σn
            (τ i) (hτσn i) (uBarᵢ i)) - inclusion (uBarᵢ i))
  simp only [fixedTowerCorrection, map_sub, map_sum]

theorem fixedTowerCorrection_relativeNorm_eq_zero
    (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : DegreeData.FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ σn : D.FrobeniusElements K L hLK)
    (hTS : (D.frobeniusFixedField K L hLK σn).toSubgroup ≤
      (D.frobeniusFixedField K L hLK σ).toSubgroup)
    [Finite ((D.frobeniusFixedField K L hLK σ).toSubgroup ⧸
      extensionSubgroup (D.frobeniusFixedField K L hLK σ)
        (D.frobeniusFixedField K L hLK σn) hTS)]
    [Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G)
        (D.frobeniusFixedField K L hLK σ)
        (le_baseField (D.frobeniusFixedField K L hLK σ)))]
    [Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G)
        (D.frobeniusFixedField K L hLK σn)
        (le_baseField (D.frobeniusFixedField K L hLK σn)))]
    {ι : Type v} (s : Finset ι)
    (φ : K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK)
    (hφσ : φ * σ.1 = σ.1 * φ)
    (hφσn : φ * σn.1 = σn.1 * φ)
    (τ : ι → K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK)
    (hτσ : ∀ i, τ i * σ.1 = σ.1 * τ i)
    (hτσn : ∀ i, τ i * σn.1 = σn.1 * τ i)
    (u :
      v.unitAddSubgroup (D.frobeniusFixedAbstractField K L hLK σ))
    (uᵢ : ι →
      v.unitAddSubgroup (D.frobeniusFixedAbstractField K L hLK σ))
    (uBar :
      v.unitAddSubgroup (D.frobeniusFixedAbstractField K L hLK σn))
    (uBarᵢ : ι →
      v.unitAddSubgroup (D.frobeniusFixedAbstractField K L hLK σn))
    (huBar : relativeNorm A (D.frobeniusFixedField K L hLK σ)
      (D.frobeniusFixedField K L hLK σn) hTS uBar.1 = u.1)
    (huBarᵢ : ∀ i,
      relativeNorm A (D.frobeniusFixedField K L hLK σ)
        (D.frobeniusFixedField K L hLK σn) hTS
          (uBarᵢ i).1 = (uᵢ i).1)
    (hstar :
      A.ρ (Quotient.out φ).1 u.1.1 - u.1.1 =
        ∑ i ∈ s,
          (A.ρ (Quotient.out (τ i)).1 (uᵢ i).1.1 - (uᵢ i).1.1)) :
    relativeNorm A (D.frobeniusFixedField K L hLK σ)
      (D.frobeniusFixedField K L hLK σn) hTS
        (v.fixedTowerCorrection K L hLK σn s φ hφσn
          τ hτσn uBar uBarᵢ).1 = 0 := by
  dsimp only [DegreeData.frobeniusFixedAbstractField] at *
  let u' : ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σ) :=
    ⟨u.1.1, u.1.2⟩
  let uᵢ' (i : ι) : ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σ) :=
    ⟨(uᵢ i).1.1, (uᵢ i).1.2⟩
  let uBar' : ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σn) :=
    ⟨uBar.1.1, uBar.1.2⟩
  let uBarᵢ' (i : ι) : ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σn) :=
    ⟨(uBarᵢ i).1.1, (uBarᵢ i).1.2⟩
  have hsumBar (f : ι →
      v.unitAddSubgroup (D.frobeniusFixedAbstractField K L hLK σn)) :
      ((∑ i ∈ s, f i).1.1 : A.V) = ∑ i ∈ s, (f i).1.1 := by
    calc
      ((∑ i ∈ s, f i).1.1 : A.V) =
          (ambientFixedAddSubgroup A
            (D.frobeniusFixedField K L hLK σn)).subtype
              (∑ i ∈ s, (v.unitAddSubgroup
                (D.frobeniusFixedAbstractField K L hLK σn)).subtype (f i)) := by
        exact congrArg (ambientFixedAddSubgroup A
          (D.frobeniusFixedField K L hLK σn)).subtype
          (map_sum (v.unitAddSubgroup
            (D.frobeniusFixedAbstractField K L hLK σn)).subtype f s)
      _ = _ := map_sum
        (ambientFixedAddSubgroup A
          (D.frobeniusFixedField K L hLK σn)).subtype
        (fun i => (v.unitAddSubgroup
          (D.frobeniusFixedAbstractField K L hLK σn)).subtype (f i)) s
  have hsumBar' (f : ι → ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σn)) :
      ((∑ i ∈ s, f i).1 : A.V) = ∑ i ∈ s, (f i).1 :=
    map_sum (ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σn)).subtype f s
  have hφVal :
      ((D.frobeniusFixedFieldAction A K L hLK σn φ hφσn uBar').1 : A.V) =
        A.ρ (Quotient.out φ).1 uBar.1.1 := by
    simp [uBar']
  have hτVal (i : ι) :
      ((D.frobeniusFixedFieldAction A K L hLK σn
        (τ i) (hτσn i) (uBarᵢ' i)).1 : A.V) =
        A.ρ (Quotient.out (τ i)).1 (uBarᵢ i).1.1 := by
    simp [uBarᵢ']
  have hunitφVal :
      ((v.frobeniusFixedFieldUnitAction K L hLK σn
        φ hφσn uBar).1.1 : A.V) =
        A.ρ (Quotient.out φ).1 uBar.1.1 := by
    change ((D.frobeniusFixedFieldAction A K L hLK σn
      φ hφσn uBar.1).1 : A.V) = _
    exact hφVal
  have hunitτVal (i : ι) :
      ((v.frobeniusFixedFieldUnitAction K L hLK σn
        (τ i) (hτσn i) (uBarᵢ i)).1.1 : A.V) =
        A.ρ (Quotient.out (τ i)).1 (uBarᵢ i).1.1 := by
    change ((D.frobeniusFixedFieldAction A K L hLK σn
      (τ i) (hτσn i) (uBarᵢ i).1).1 : A.V) = _
    exact hτVal i
  have hsubAmbient (x y : ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σn)) :
      ((x - y).1 : A.V) = x.1 - y.1 :=
    map_sub (ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σn)).subtype x y
  have hsumAmbient (f : ι → ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σn)) :
      ((∑ i ∈ s, f i).1 : A.V) = ∑ i ∈ s, (f i).1 :=
    map_sum (ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σn)).subtype f s
  have hcorrection :
      (v.fixedTowerCorrection K L hLK σn s φ hφσn
          τ hτσn uBar uBarᵢ).1 =
        D.frobeniusFixedFieldAction A K L hLK σn
            φ hφσn uBar' -
          uBar' -
          ∑ i ∈ s,
            (D.frobeniusFixedFieldAction A K L hLK σn
                (τ i) (hτσn i) (uBarᵢ' i) - uBarᵢ' i) := by
    rw [v.fixedTowerCorrection_coe
      K L hLK σn s φ hφσn τ hτσn uBar uBarᵢ]
    rfl
  rw [hcorrection]
  simp only [map_sub, map_sum]
  have hφEquiv :
      relativeNorm A (D.frobeniusFixedField K L hLK σ)
          (D.frobeniusFixedField K L hLK σn) hTS
          (D.frobeniusFixedFieldAction A K L hLK σn
            φ hφσn uBar') =
        D.frobeniusFixedFieldAction A K L hLK σ
          φ hφσ
            (relativeNorm A (D.frobeniusFixedField K L hLK σ)
              (D.frobeniusFixedField K L hLK σn) hTS uBar') := by
    exact D.relativeNorm_frobeniusFixedFieldAction
      A K L hLK σ σn hTS φ hφσ hφσn uBar'
  rw [hφEquiv]
  have hτEquiv (i : ι) :
      relativeNorm A (D.frobeniusFixedField K L hLK σ)
          (D.frobeniusFixedField K L hLK σn) hTS
          (D.frobeniusFixedFieldAction A K L hLK σn
            (τ i) (hτσn i) (uBarᵢ' i)) =
        D.frobeniusFixedFieldAction A K L hLK σ
          (τ i) (hτσ i)
            (relativeNorm A (D.frobeniusFixedField K L hLK σ)
              (D.frobeniusFixedField K L hLK σn) hTS (uBarᵢ' i)) := by
    exact D.relativeNorm_frobeniusFixedFieldAction
      A K L hLK σ σn hTS (τ i) (hτσ i) (hτσn i) (uBarᵢ' i)
  simp_rw [hτEquiv]
  have huBar' :
      relativeNorm A (D.frobeniusFixedField K L hLK σ)
        (D.frobeniusFixedField K L hLK σn) hTS uBar' = u' := by
    exact huBar
  have huBarᵢ' (i : ι) :
      relativeNorm A (D.frobeniusFixedField K L hLK σ)
        (D.frobeniusFixedField K L hLK σn) hTS (uBarᵢ' i) = uᵢ' i := by
    exact huBarᵢ i
  rw [huBar']
  simp_rw [huBarᵢ']
  apply Subtype.ext
  have hsum : ((∑ i ∈ s, uᵢ i).1.1 : A.V) =
      ∑ i ∈ s, (uᵢ i).1.1 := by
    calc
      ((∑ i ∈ s, uᵢ i).1.1 : A.V) =
          (ambientFixedAddSubgroup A
            (D.frobeniusFixedField K L hLK σ)).subtype
              (∑ i ∈ s, (v.unitAddSubgroup
                (D.frobeniusFixedAbstractField K L hLK σ)).subtype (uᵢ i)) := by
        exact congrArg (ambientFixedAddSubgroup A
          (D.frobeniusFixedField K L hLK σ)).subtype
          (map_sum (v.unitAddSubgroup
            (D.frobeniusFixedAbstractField K L hLK σ)).subtype uᵢ s)
      _ = _ := map_sum
        (ambientFixedAddSubgroup A
          (D.frobeniusFixedField K L hLK σ)).subtype
        (fun i => (v.unitAddSubgroup
          (D.frobeniusFixedAbstractField K L hLK σ)).subtype (uᵢ i)) s
  have hsum' (f : ι → ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σ)) :
      ((∑ i ∈ s, f i).1 : A.V) = ∑ i ∈ s, (f i).1 :=
    map_sum (ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σ)).subtype f s
  simpa [u', uᵢ', D.frobeniusFixedFieldAction_coe,
    hsum, hsum', Finset.sum_sub_distrib] using
    sub_eq_zero.mpr hstar

end ValuationData
end

end ClassFormation
end


-- ValuedFieldTheory.Ramification.GaloisValuation.Ramification
section
namespace RamificationTheory

open LocalFieldTheory

noncomputable section

universe u v

namespace DiscreteValuationField

namespace AntitoneNormalSubgroupFiltration

variable {G : Type u} [Group G] (F : AntitoneNormalSubgroupFiltration G)

noncomputable def herbrandStep (i : Nat) : Rat :=
  (Nat.card (F.lower i) : Rat) / (Nat.card (F.lower 0) : Rat)

noncomputable def herbrandFunctionNat (n : Nat) : Rat :=
  Finset.sum (Finset.range n) fun i => F.herbrandStep i

@[simp] theorem herbrandFunctionNat_zero :
    F.herbrandFunctionNat 0 = 0 := by
  simp [herbrandFunctionNat]

theorem herbrandFunctionNat_succ (n : Nat) :
    F.herbrandFunctionNat (n + 1) =
      F.herbrandFunctionNat n + F.herbrandStep n := by
  simp [herbrandFunctionNat, Finset.sum_range_succ]

theorem herbrandStep_nonneg (i : Nat) :
    0 <= F.herbrandStep i := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem herbrandStep_pos (i : Nat)
    [Finite (F.lower i)] [Finite (F.lower 0)] :
    0 < F.herbrandStep i := by
  have hi : 0 < Nat.card (F.lower i) := Finite.card_pos
  have h0 : 0 < Nat.card (F.lower 0) := Finite.card_pos
  exact
    div_pos
      (Nat.cast_pos.mpr hi)
      (Nat.cast_pos.mpr h0)

theorem herbrandFunctionNat_mono :
    Monotone F.herbrandFunctionNat := by
  intro m n hmn
  refine Nat.le_induction (m := m) ?base ?step n hmn
  · exact le_rfl
  · intro k _hmk ih
    exact le_trans ih (by
      rw [F.herbrandFunctionNat_succ k]
      exact le_add_of_nonneg_right (F.herbrandStep_nonneg k))

theorem gradedPieceMk_eq_iff_inv_mul_mem (n : ℕ) (σ τ : F.lower n) :
    F.gradedPieceMk n σ = F.gradedPieceMk n τ ↔
      ((τ⁻¹ * σ : F.lower n) : G) ∈ F.lower (n + 1) := by
  rw [F.gradedPieceMk_eq_iff n σ τ]
  simpa [div_eq_mul_inv, Subgroup.mem_subgroupOf] using
    ((inferInstance :
      ((F.lower (n + 1)).subgroupOf (F.lower n)).Normal).mem_comm_iff
        (a := σ) (b := τ⁻¹))

theorem tameQuotientMk_eq_iff_inv_mul_mem (σ τ : F.inertiaSubgroup) :
    F.tameQuotientMk σ = F.tameQuotientMk τ ↔
      ((τ⁻¹ * σ : F.inertiaSubgroup) : G) ∈ F.wildInertiaSubgroup := by
  rw [F.tameQuotientMk_eq_iff σ τ]
  simpa [div_eq_mul_inv, Subgroup.mem_subgroupOf] using
    ((inferInstance :
      ((F.wildInertiaSubgroup).subgroupOf F.inertiaSubgroup).Normal).mem_comm_iff
        (a := σ) (b := τ⁻¹))

def quotientMapOfLe {m n : ℕ} (hmn : m ≤ n) :
    F.quotient n →* F.quotient m :=
  F.quotientMap F n m (MonoidHom.id G) (by
    intro σ hσ
    simpa using F.antitone hmn hσ)

@[simp] theorem quotientMapOfLe_apply_mk {m n : ℕ} (hmn : m ≤ n)
    (σ : G) :
    F.quotientMapOfLe hmn (F.quotientMk n σ) =
      F.quotientMk m σ :=
  rfl

theorem quotientMapOfLe_comp {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) :
    (F.quotientMapOfLe hlm).comp (F.quotientMapOfLe hmn) =
      F.quotientMapOfLe (le_trans hlm hmn) := by
  apply MonoidHom.ext
  intro q
  refine F.quotient_inductionOn n
    (motive := fun q =>
      ((F.quotientMapOfLe hlm).comp (F.quotientMapOfLe hmn)) q =
        F.quotientMapOfLe (le_trans hlm hmn) q) q ?_
  intro σ
  change F.quotientMapOfLe hlm
      (F.quotientMapOfLe hmn (F.quotientMk n σ)) =
    F.quotientMapOfLe (le_trans hlm hmn) (F.quotientMk n σ)
  rw [F.quotientMapOfLe_apply_mk, F.quotientMapOfLe_apply_mk,
    F.quotientMapOfLe_apply_mk]

theorem quotientMapOfLe_refl (n : ℕ) :
    F.quotientMapOfLe (le_rfl : n ≤ n) = MonoidHom.id (F.quotient n) := by
  apply MonoidHom.ext
  intro q
  refine F.quotient_inductionOn n
    (motive := fun q =>
      F.quotientMapOfLe (le_rfl : n ≤ n) q =
        MonoidHom.id (F.quotient n) q) q ?_
  intro σ
  change F.quotientMapOfLe (le_rfl : n ≤ n) (F.quotientMk n σ) =
    F.quotientMk n σ
  exact F.quotientMapOfLe_apply_mk (le_rfl : n ≤ n) σ

def quotientKernelOfLe {m n : ℕ} (_hmn : m ≤ n) :
    Subgroup (F.quotient n) :=
  (F.quotientMapOfLe _hmn).ker

def levelSubgroupToQuotient {m n : ℕ} (_hmn : m ≤ n) :
    F.lower m →* F.quotient n :=
  (F.quotientMk n).comp (F.lower m).subtype

@[simp] theorem levelSubgroupToQuotient_apply {m n : ℕ} (hmn : m ≤ n)
    (σ : F.lower m) :
    F.levelSubgroupToQuotient hmn σ =
      F.quotientMk n (σ : G) :=
  rfl

theorem levelSubgroupToQuotient_ker_eq {m n : ℕ} (hmn : m ≤ n) :
    (F.levelSubgroupToQuotient hmn).ker =
      (F.lower n).subgroupOf (F.lower m) := by
  ext σ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  exact F.quotientMk_eq_one_iff n (σ : G)

theorem levelSubgroupToQuotient_range_eq_quotientKernelOfLe {m n : ℕ}
    (hmn : m ≤ n) :
    (F.levelSubgroupToQuotient hmn).range = F.quotientKernelOfLe hmn := by
  ext q
  constructor
  · rintro ⟨σ, rfl⟩
    rw [quotientKernelOfLe, MonoidHom.mem_ker,
      F.levelSubgroupToQuotient_apply, F.quotientMapOfLe_apply_mk,
      F.quotientMk_eq_one_iff]
    exact σ.property
  · intro hq
    revert hq
    refine F.quotient_inductionOn n
      (motive := fun q =>
        q ∈ F.quotientKernelOfLe hmn →
          q ∈ (F.levelSubgroupToQuotient hmn).range) q ?_
    intro σ hq
    rw [quotientKernelOfLe, MonoidHom.mem_ker,
      F.quotientMapOfLe_apply_mk, F.quotientMk_eq_one_iff] at hq
    exact ⟨⟨σ, hq⟩, rfl⟩

theorem quotientMapOfLe_ker_eq_quotientKernelOfLe {m n : ℕ}
    (hmn : m ≤ n) :
    (F.quotientMapOfLe hmn).ker = F.quotientKernelOfLe hmn :=
  rfl

instance quotientKernelOfLe_normal {m n : ℕ} (hmn : m ≤ n) :
    (F.quotientKernelOfLe hmn).Normal := by
  rw [← F.quotientMapOfLe_ker_eq_quotientKernelOfLe hmn]
  infer_instance

theorem quotientMapOfLe_mk_eq_one_iff {m n : ℕ} (hmn : m ≤ n)
    (σ : G) :
    F.quotientMapOfLe hmn (F.quotientMk n σ) = 1 ↔
      σ ∈ F.lower m := by
  rw [F.quotientMapOfLe_apply_mk, F.quotientMk_eq_one_iff]

theorem quotientMapOfLe_mk_mem_ker_iff {m n : ℕ} (hmn : m ≤ n)
    (σ : G) :
    F.quotientMk n σ ∈ (F.quotientMapOfLe hmn).ker ↔
      σ ∈ F.lower m := by
  rw [MonoidHom.mem_ker, F.quotientMapOfLe_mk_eq_one_iff hmn σ]

theorem quotientMapOfLe_mk_eq_iff_div_mem {m n : ℕ} (hmn : m ≤ n)
    (σ τ : G) :
    F.quotientMapOfLe hmn (F.quotientMk n σ) =
        F.quotientMapOfLe hmn (F.quotientMk n τ) ↔
      σ / τ ∈ F.lower m := by
  rw [F.quotientMapOfLe_apply_mk, F.quotientMapOfLe_apply_mk,
    F.quotientMk_eq_iff]

theorem quotientMapOfLe_mk_eq_iff_inv_mul_mem {m n : ℕ} (hmn : m ≤ n)
    (σ τ : G) :
    F.quotientMapOfLe hmn (F.quotientMk n σ) =
        F.quotientMapOfLe hmn (F.quotientMk n τ) ↔
      τ⁻¹ * σ ∈ F.lower m := by
  rw [F.quotientMapOfLe_mk_eq_iff_div_mem hmn σ τ]
  simpa [div_eq_mul_inv] using
    ((inferInstance : (F.lower m).Normal).mem_comm_iff
      (a := σ) (b := τ⁻¹))

theorem quotientMapOfLe_eq_one_iff_exists_mem_repr {m n : ℕ}
    (hmn : m ≤ n) (q : F.quotient n) :
    F.quotientMapOfLe hmn q = 1 ↔
      ∃ σ : G, σ ∈ F.lower m ∧
        F.quotientMk n σ = q := by
  rw [← MonoidHom.mem_ker,
    F.quotientMapOfLe_ker_eq_quotientKernelOfLe hmn]
  rw [← F.levelSubgroupToQuotient_range_eq_quotientKernelOfLe hmn]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨(σ : G), σ.property, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨⟨σ, hσ⟩, rfl⟩

theorem quotientMapOfLe_mem_ker_iff_exists_mem_repr {m n : ℕ}
    (hmn : m ≤ n) (q : F.quotient n) :
    q ∈ (F.quotientMapOfLe hmn).ker ↔
      ∃ σ : G, σ ∈ F.lower m ∧
        F.quotientMk n σ = q := by
  rw [MonoidHom.mem_ker]
  exact F.quotientMapOfLe_eq_one_iff_exists_mem_repr hmn q

theorem mem_quotientKernelOfLe_iff_exists_mem_repr {m n : ℕ}
    (hmn : m ≤ n) (q : F.quotient n) :
    q ∈ F.quotientKernelOfLe hmn ↔
      ∃ σ : G, σ ∈ F.lower m ∧
        F.quotientMk n σ = q := by
  rw [← F.quotientMapOfLe_ker_eq_quotientKernelOfLe hmn]
  exact F.quotientMapOfLe_mem_ker_iff_exists_mem_repr hmn q

theorem mem_quotientKernelOfLe_iff_quotientMap_eq_one {m n : ℕ}
    (hmn : m ≤ n) (q : F.quotient n) :
    q ∈ F.quotientKernelOfLe hmn ↔
      F.quotientMapOfLe hmn q = 1 := by
  rw [← F.quotientMapOfLe_ker_eq_quotientKernelOfLe hmn,
    MonoidHom.mem_ker]

theorem quotientKernelOfLe_le {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) :
    F.quotientKernelOfLe hmn ≤
      F.quotientKernelOfLe (le_trans hlm hmn) := by
  intro q hq
  rw [F.mem_quotientKernelOfLe_iff_exists_mem_repr hmn] at hq
  rcases hq with ⟨σ, hσ, hqσ⟩
  rw [F.mem_quotientKernelOfLe_iff_exists_mem_repr (le_trans hlm hmn)]
  exact ⟨σ, F.antitone hlm hσ, hqσ⟩

theorem quotientMapOfLe_mem_quotientKernelOfLe_iff {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) (q : F.quotient n) :
    F.quotientMapOfLe hmn q ∈ F.quotientKernelOfLe hlm ↔
      q ∈ F.quotientKernelOfLe (le_trans hlm hmn) := by
  rw [F.mem_quotientKernelOfLe_iff_quotientMap_eq_one hlm,
    F.mem_quotientKernelOfLe_iff_quotientMap_eq_one (le_trans hlm hmn)]
  change ((F.quotientMapOfLe hlm).comp (F.quotientMapOfLe hmn)) q = 1 ↔
    F.quotientMapOfLe (le_trans hlm hmn) q = 1
  rw [F.quotientMapOfLe_comp hlm hmn]

theorem quotientMapOfLe_comap_quotientKernelOfLe_eq {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) :
    Subgroup.comap (F.quotientMapOfLe hmn) (F.quotientKernelOfLe hlm) =
      F.quotientKernelOfLe (le_trans hlm hmn) := by
  ext q
  exact F.quotientMapOfLe_mem_quotientKernelOfLe_iff hlm hmn q

theorem quotientMapOfLe_mk_mem_quotientKernelOfLe_iff {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) (σ : G) :
    F.quotientMapOfLe hmn (F.quotientMk n σ) ∈
        F.quotientKernelOfLe hlm ↔
      σ ∈ F.lower l := by
  rw [F.quotientMapOfLe_mem_quotientKernelOfLe_iff hlm hmn,
    F.mem_quotientKernelOfLe_iff_quotientMap_eq_one (le_trans hlm hmn),
    F.quotientMapOfLe_apply_mk, F.quotientMk_eq_one_iff]

theorem quotientMapOfLe_eq_iff_div_mem_ker {m n : ℕ} (hmn : m ≤ n)
    (q r : F.quotient n) :
    F.quotientMapOfLe hmn q = F.quotientMapOfLe hmn r ↔
      q / r ∈ (F.quotientMapOfLe hmn).ker := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    rw [MonoidHom.map_div, h]
    exact div_self' ((F.quotientMapOfLe hmn) r)
  · intro h
    rwa [MonoidHom.map_div, div_eq_one] at h

theorem quotientMapOfLe_eq_iff_div_mem_quotientKernelOfLe {m n : ℕ}
    (hmn : m ≤ n) (q r : F.quotient n) :
    F.quotientMapOfLe hmn q = F.quotientMapOfLe hmn r ↔
      q / r ∈ F.quotientKernelOfLe hmn := by
  rw [F.quotientMapOfLe_eq_iff_div_mem_ker hmn q r,
    F.quotientMapOfLe_ker_eq_quotientKernelOfLe hmn]

theorem quotientMapOfLe_map_quotientKernelOfLe_eq {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) :
    Subgroup.map (F.quotientMapOfLe hmn)
        (F.quotientKernelOfLe (le_trans hlm hmn)) =
      F.quotientKernelOfLe hlm := by
  ext q
  constructor
  · rintro ⟨x, hx, hxq⟩
    rcases
      (F.mem_quotientKernelOfLe_iff_exists_mem_repr
        (le_trans hlm hmn) x).1 hx with
      ⟨σ, hσ, hxσ⟩
    rw [← hxq, ← hxσ, F.quotientMapOfLe_apply_mk]
    exact (F.mem_quotientKernelOfLe_iff_exists_mem_repr hlm _).2
      ⟨σ, hσ, rfl⟩
  · intro hq
    rcases
      (F.mem_quotientKernelOfLe_iff_exists_mem_repr hlm q).1 hq with
      ⟨σ, hσ, hqσ⟩
    refine ⟨F.quotientMk n σ, ?_, ?_⟩
    · exact
        (F.mem_quotientKernelOfLe_iff_exists_mem_repr
          (le_trans hlm hmn) _).2 ⟨σ, hσ, rfl⟩
    · rw [F.quotientMapOfLe_apply_mk]
      exact hqσ

theorem quotientMapOfLe_map_quotientKernelOfLe_eq_bot {m n : ℕ}
    (hmn : m ≤ n) :
    Subgroup.map (F.quotientMapOfLe hmn) (F.quotientKernelOfLe hmn) = ⊥ := by
  ext q
  constructor
  · rintro ⟨x, hx, hxq⟩
    have hx' : F.quotientMapOfLe hmn x = 1 :=
      (F.mem_quotientKernelOfLe_iff_quotientMap_eq_one hmn x).1 hx
    rw [← hxq, hx']
    simp
  · intro hq
    have hq' : q = 1 := by
      simpa using hq
    subst q
    exact ⟨1, (F.quotientKernelOfLe hmn).one_mem, by simp⟩

def quotientKernelMapOfLe {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) :
    F.quotientKernelOfLe (le_trans hlm hmn) →*
      F.quotientKernelOfLe hlm :=
  ((F.quotientMapOfLe hmn).domRestrict
      (F.quotientKernelOfLe (le_trans hlm hmn))).codRestrict
    (F.quotientKernelOfLe hlm)
    (by
      intro q
      exact
        (F.quotientMapOfLe_mem_quotientKernelOfLe_iff hlm hmn q).2 q.property)

@[simp] theorem quotientKernelMapOfLe_apply {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n)
    (q : F.quotientKernelOfLe (le_trans hlm hmn)) :
    ((F.quotientKernelMapOfLe hlm hmn q :
      F.quotientKernelOfLe hlm) : F.quotient m) =
      F.quotientMapOfLe hmn (q : F.quotient n) :=
  rfl

theorem quotientKernelMapOfLe_refl {l m : ℕ} (hlm : l ≤ m) :
    F.quotientKernelMapOfLe hlm (le_rfl : m ≤ m) =
      MonoidHom.id (F.quotientKernelOfLe hlm) := by
  apply MonoidHom.ext
  intro q
  apply Subtype.ext
  change F.quotientMapOfLe (le_rfl : m ≤ m) (q : F.quotient m) =
    (q : F.quotient m)
  rw [F.quotientMapOfLe_refl m]
  rfl

theorem quotientKernelMapOfLe_comp {k l m n : ℕ}
    (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n) :
    (F.quotientKernelMapOfLe hkl hlm).comp
        (F.quotientKernelMapOfLe (le_trans hkl hlm) hmn) =
      F.quotientKernelMapOfLe hkl (le_trans hlm hmn) := by
  apply MonoidHom.ext
  intro q
  apply Subtype.ext
  change F.quotientMapOfLe hlm
      (F.quotientMapOfLe hmn (q : F.quotient n)) =
    F.quotientMapOfLe (le_trans hlm hmn) (q : F.quotient n)
  change ((F.quotientMapOfLe hlm).comp (F.quotientMapOfLe hmn))
      (q : F.quotient n) =
    F.quotientMapOfLe (le_trans hlm hmn) (q : F.quotient n)
  rw [F.quotientMapOfLe_comp hlm hmn]

theorem quotientKernelMapOfLe_ker_eq {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) :
    (F.quotientKernelMapOfLe hlm hmn).ker =
      (F.quotientKernelOfLe hmn).subgroupOf
        (F.quotientKernelOfLe (le_trans hlm hmn)) := by
  ext q
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro hq
    have hq' := congrArg Subtype.val hq
    change F.quotientMapOfLe hmn (q : F.quotient n) = 1 at hq'
    exact (F.mem_quotientKernelOfLe_iff_quotientMap_eq_one hmn
      (q : F.quotient n)).2 hq'
  · intro hq
    apply Subtype.ext
    change F.quotientMapOfLe hmn (q : F.quotient n) = 1
    exact (F.mem_quotientKernelOfLe_iff_quotientMap_eq_one hmn
      (q : F.quotient n)).1 hq

theorem quotientKernelMapOfLe_surjective {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) :
    Function.Surjective (F.quotientKernelMapOfLe hlm hmn) := by
  intro q
  rcases q with ⟨q, hq⟩
  have hq' :
      q ∈ Subgroup.map (F.quotientMapOfLe hmn)
        (F.quotientKernelOfLe (le_trans hlm hmn)) := by
    rw [F.quotientMapOfLe_map_quotientKernelOfLe_eq hlm hmn]
    exact hq
  rcases hq' with ⟨r, hr, hrq⟩
  refine ⟨⟨r, hr⟩, ?_⟩
  apply Subtype.ext
  exact hrq

def quotientKernelQuotientKerEquivQuotientKernelOfLe {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) :
    F.quotientKernelOfLe (le_trans hlm hmn) ⧸
        (F.quotientKernelMapOfLe hlm hmn).ker ≃*
      F.quotientKernelOfLe hlm :=
  QuotientGroup.quotientKerEquivOfSurjective
    (F.quotientKernelMapOfLe hlm hmn)
    (F.quotientKernelMapOfLe_surjective hlm hmn)

@[simp] theorem quotientKernelQuotientKerEquivQuotientKernelOfLe_mk'
    {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n)
    (q : F.quotientKernelOfLe (le_trans hlm hmn)) :
    F.quotientKernelQuotientKerEquivQuotientKernelOfLe hlm hmn
        (QuotientGroup.mk'
          (F.quotientKernelMapOfLe hlm hmn).ker q) =
      F.quotientKernelMapOfLe hlm hmn q := by
  exact QuotientGroup.kerLift_mk (F.quotientKernelMapOfLe hlm hmn) q

def quotientKernelQuotientSubgroupOfEquivQuotientKernelOfLe {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) :
    F.quotientKernelOfLe (le_trans hlm hmn) ⧸
        (F.quotientKernelOfLe hmn).subgroupOf
          (F.quotientKernelOfLe (le_trans hlm hmn)) ≃*
      F.quotientKernelOfLe hlm :=
  (QuotientGroup.quotientMulEquivOfEq
    (F.quotientKernelMapOfLe_ker_eq hlm hmn).symm).trans
      (F.quotientKernelQuotientKerEquivQuotientKernelOfLe hlm hmn)

@[simp] theorem quotientKernelQuotientSubgroupOfEquivQuotientKernelOfLe_mk'
    {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n)
    (q : F.quotientKernelOfLe (le_trans hlm hmn)) :
    F.quotientKernelQuotientSubgroupOfEquivQuotientKernelOfLe hlm hmn
        (QuotientGroup.mk'
          ((F.quotientKernelOfLe hmn).subgroupOf
            (F.quotientKernelOfLe (le_trans hlm hmn))) q) =
      F.quotientKernelMapOfLe hlm hmn q := by
  simpa [quotientKernelQuotientSubgroupOfEquivQuotientKernelOfLe] using
    F.quotientKernelQuotientKerEquivQuotientKernelOfLe_mk' hlm hmn q

theorem card_quotientKernelQuotientSubgroupOfLe {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) [Finite G] :
    Nat.card
        (F.quotientKernelOfLe (le_trans hlm hmn) ⧸
          (F.quotientKernelOfLe hmn).subgroupOf
            (F.quotientKernelOfLe (le_trans hlm hmn))) =
      Nat.card (F.quotientKernelOfLe hlm) :=
  Nat.card_congr
    (F.quotientKernelQuotientSubgroupOfEquivQuotientKernelOfLe hlm hmn).toEquiv

theorem quotientMapOfLe_eq_iff_exists_mem_div_repr {m n : ℕ}
    (hmn : m ≤ n) (q r : F.quotient n) :
    F.quotientMapOfLe hmn q = F.quotientMapOfLe hmn r ↔
      ∃ σ : G, σ ∈ F.lower m ∧
        F.quotientMk n σ = q / r := by
  rw [F.quotientMapOfLe_eq_iff_div_mem_quotientKernelOfLe hmn q r,
    F.mem_quotientKernelOfLe_iff_exists_mem_repr hmn]

def subquotientEquivQuotientKernelOfLe {m n : ℕ} (hmn : m ≤ n) :
    F.subquotient m n ≃*
      F.quotientKernelOfLe hmn :=
  (F.subquotientConcreteMulEquiv m n).trans
    ((QuotientGroup.quotientMulEquivOfEq
        (F.levelSubgroupToQuotient_ker_eq hmn).symm).trans
      ((QuotientGroup.quotientKerEquivRange
        (F.levelSubgroupToQuotient hmn)).trans
          (MulEquiv.subgroupCongr
            (F.levelSubgroupToQuotient_range_eq_quotientKernelOfLe hmn))))

@[simp] theorem coe_subquotientEquivQuotientKernelOfLe_mk
    {m n : ℕ} (hmn : m ≤ n) (σ : F.lower m) :
    ((F.subquotientEquivQuotientKernelOfLe hmn
        (F.subquotientMk m n σ) :
      F.quotientKernelOfLe hmn) : F.quotient n) =
      F.quotientMk n (σ : G) := by
  simp [subquotientEquivQuotientKernelOfLe]
  rfl

def gradedPieceEquivQuotientKernel (n : ℕ) :
    F.gradedPiece n ≃*
      F.quotientKernelOfLe (Nat.le_succ n) :=
  (F.gradedPieceEquivSubquotient n).trans
    (F.subquotientEquivQuotientKernelOfLe (Nat.le_succ n))

@[simp] theorem coe_gradedPieceEquivQuotientKernel_mk
    (n : ℕ) (σ : F.lower n) :
    ((F.gradedPieceEquivQuotientKernel n
        (F.gradedPieceMk n σ) :
      F.quotientKernelOfLe (Nat.le_succ n)) : F.quotient (n + 1)) =
      F.quotientMk (n + 1) (σ : G) := by
  exact F.coe_subquotientEquivQuotientKernelOfLe_mk (Nat.le_succ n) σ

def quotientKernelByNextKernelEquivGradedPiece {n N : ℕ} (hN : n + 1 ≤ N) :
    F.quotientKernelOfLe (le_trans (Nat.le_succ n) hN) ⧸
        (F.quotientKernelOfLe hN).subgroupOf
          (F.quotientKernelOfLe (le_trans (Nat.le_succ n) hN)) ≃*
      F.gradedPiece n :=
  (F.quotientKernelQuotientSubgroupOfEquivQuotientKernelOfLe
      (Nat.le_succ n) hN).trans (F.gradedPieceEquivQuotientKernel n).symm

@[simp] theorem gradedPieceEquivQuotientKernel_quotientKernelByNextKernel_mk'
    {n N : ℕ} (hN : n + 1 ≤ N)
    (q : F.quotientKernelOfLe (le_trans (Nat.le_succ n) hN)) :
    F.gradedPieceEquivQuotientKernel n
        (F.quotientKernelByNextKernelEquivGradedPiece hN
          (QuotientGroup.mk'
            ((F.quotientKernelOfLe hN).subgroupOf
              (F.quotientKernelOfLe (le_trans (Nat.le_succ n) hN))) q)) =
      F.quotientKernelMapOfLe (Nat.le_succ n) hN q := by
  simpa [quotientKernelByNextKernelEquivGradedPiece] using
    F.quotientKernelQuotientSubgroupOfEquivQuotientKernelOfLe_mk'
      (Nat.le_succ n) hN q

theorem card_quotientKernelByNextKernel_eq_gradedPiece {n N : ℕ}
    (hN : n + 1 ≤ N) [Finite G] :
    Nat.card
        (F.quotientKernelOfLe (le_trans (Nat.le_succ n) hN) ⧸
          (F.quotientKernelOfLe hN).subgroupOf
            (F.quotientKernelOfLe (le_trans (Nat.le_succ n) hN))) =
      Nat.card (F.gradedPiece n) :=
  Nat.card_congr (F.quotientKernelByNextKernelEquivGradedPiece hN).toEquiv

theorem quotientMapOfLe_surjective {m n : ℕ} (hmn : m ≤ n) :
    Function.Surjective (F.quotientMapOfLe hmn) := by
  intro q
  refine F.quotient_inductionOn m
    (motive := fun q => ∃ r, F.quotientMapOfLe hmn r = q) q ?_
  intro σ
  exact ⟨F.quotientMk n σ, F.quotientMapOfLe_apply_mk hmn σ⟩

theorem quotientMapOfLe_range_eq_top {m n : ℕ} (hmn : m ≤ n) :
    (F.quotientMapOfLe hmn).range = ⊤ :=
  MonoidHom.range_eq_top.2 (F.quotientMapOfLe_surjective hmn)

def tameQuotientEquivQuotientKernel :
    F.tameQuotient ≃* F.quotientKernelOfLe (Nat.zero_le 1) :=
  F.tameQuotientEquivGradedPiece.trans
    (F.gradedPieceEquivQuotientKernel 0)

@[simp] theorem coe_tameQuotientEquivQuotientKernel_mk
    (σ : F.inertiaSubgroup) :
    ((F.tameQuotientEquivQuotientKernel
        (F.tameQuotientMk σ) :
      F.quotientKernelOfLe (Nat.zero_le 1)) : F.quotient 1) =
      F.quotientMk 1 (σ : G) := by
  exact F.coe_gradedPieceEquivQuotientKernel_mk 0 σ

def quotientInertiaByWildKernelEquivTameQuotient {n : ℕ} (hn : 1 ≤ n) :
    F.quotientKernelOfLe (le_trans (Nat.zero_le 1) hn) ⧸
        (F.quotientKernelOfLe hn).subgroupOf
          (F.quotientKernelOfLe (le_trans (Nat.zero_le 1) hn)) ≃*
      F.tameQuotient :=
  (F.quotientKernelQuotientSubgroupOfEquivQuotientKernelOfLe
      (Nat.zero_le 1) hn).trans F.tameQuotientEquivQuotientKernel.symm

@[simp] theorem tameQuotientEquivQuotientKernel_quotientInertiaByWildKernel_mk'
    {n : ℕ} (hn : 1 ≤ n)
    (q : F.quotientKernelOfLe (le_trans (Nat.zero_le 1) hn)) :
    F.tameQuotientEquivQuotientKernel
        (F.quotientInertiaByWildKernelEquivTameQuotient hn
          (QuotientGroup.mk'
            ((F.quotientKernelOfLe hn).subgroupOf
              (F.quotientKernelOfLe (le_trans (Nat.zero_le 1) hn))) q)) =
      F.quotientKernelMapOfLe (Nat.zero_le 1) hn q := by
  simpa [quotientInertiaByWildKernelEquivTameQuotient] using
    F.quotientKernelQuotientSubgroupOfEquivQuotientKernelOfLe_mk'
      (Nat.zero_le 1) hn q

theorem card_quotientInertiaByWildKernel_eq_tameQuotient {n : ℕ}
    (hn : 1 ≤ n) [Finite G] :
    Nat.card
        (F.quotientKernelOfLe (le_trans (Nat.zero_le 1) hn) ⧸
          (F.quotientKernelOfLe hn).subgroupOf
            (F.quotientKernelOfLe (le_trans (Nat.zero_le 1) hn))) =
      Nat.card F.tameQuotient :=
  Nat.card_congr (F.quotientInertiaByWildKernelEquivTameQuotient hn).toEquiv

theorem mem_tameQuotientKernel_iff_exists_inertia_repr
    (q : F.quotient 1) :
    q ∈ F.quotientKernelOfLe (Nat.zero_le 1) ↔
      ∃ σ : F.inertiaSubgroup,
        F.quotientMk 1 (σ : G) = q := by
  rw [F.mem_quotientKernelOfLe_iff_exists_mem_repr (Nat.zero_le 1)]
  constructor
  · rintro ⟨σ, hσ, hq⟩
    exact ⟨⟨σ, hσ⟩, hq⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨(σ : G), σ.property, hσ⟩

def quotientQuotientKernelOfLeEquivQuotient {m n : ℕ} (hmn : m ≤ n) :
    F.quotient n ⧸ F.quotientKernelOfLe hmn ≃* F.quotient m :=
  (QuotientGroup.quotientMulEquivOfEq
      (F.quotientMapOfLe_ker_eq_quotientKernelOfLe hmn).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (F.quotientMapOfLe hmn) (F.quotientMapOfLe_surjective hmn))

@[simp] theorem quotientQuotientKernelOfLeEquivQuotient_mk'
    {m n : ℕ} (hmn : m ≤ n) (q : F.quotient n) :
    F.quotientQuotientKernelOfLeEquivQuotient hmn
        (QuotientGroup.mk' (F.quotientKernelOfLe hmn) q) =
      F.quotientMapOfLe hmn q := by
  exact QuotientGroup.kerLift_mk (F.quotientMapOfLe hmn) q

@[simp] theorem quotientQuotientKernelOfLeEquivQuotient_mk'_mk'
    {m n : ℕ} (hmn : m ≤ n) (σ : G) :
    F.quotientQuotientKernelOfLeEquivQuotient hmn
        (QuotientGroup.mk' (F.quotientKernelOfLe hmn)
          (F.quotientMk n σ)) =
      F.quotientMk m σ := by
  rw [F.quotientQuotientKernelOfLeEquivQuotient_mk',
    F.quotientMapOfLe_apply_mk]

theorem quotientKernelOfLe_refl_eq_bot (n : ℕ) :
    F.quotientKernelOfLe (le_rfl : n ≤ n) = ⊥ := by
  rw [← F.quotientMapOfLe_ker_eq_quotientKernelOfLe (le_rfl : n ≤ n),
    F.quotientMapOfLe_refl n]
  simp

end AntitoneNormalSubgroupFiltration

structure LowerRamificationDepth (G : Type u) [Group G] where

  depth : G → WithTop ℕ

  depth_one : depth 1 = ⊤

  depth_mul_mem :
    ∀ {n : ℕ} {σ τ : G},
      (n : WithTop ℕ) ≤ depth σ →
      (n : WithTop ℕ) ≤ depth τ →
      (n : WithTop ℕ) ≤ depth (σ * τ)

  depth_inv_mem :
    ∀ {n : ℕ} {σ : G},
      (n : WithTop ℕ) ≤ depth σ →
      (n : WithTop ℕ) ≤ depth σ⁻¹

  depth_conj_mem :
    ∀ {n : ℕ} {γ σ : G},
      (n : WithTop ℕ) ≤ depth σ →
      (n : WithTop ℕ) ≤ depth (γ * σ * γ⁻¹)

namespace LowerRamificationDepth

variable {G : Type u} [Group G] (D : LowerRamificationDepth G)

def lowerRamificationGroup (n : ℕ) : Subgroup G where
  carrier := {σ | (n : WithTop ℕ) ≤ D.depth σ}
  one_mem' := by
    change (n : WithTop ℕ) ≤ D.depth 1
    rw [D.depth_one]
    exact le_top
  mul_mem' := by
    intro σ τ hσ hτ
    exact D.depth_mul_mem hσ hτ
  inv_mem' := by
    intro σ hσ
    exact D.depth_inv_mem hσ

@[simp] theorem mem_lowerRamificationGroup_iff (n : ℕ) (σ : G) :
    σ ∈ D.lowerRamificationGroup n ↔ (n : WithTop ℕ) ≤ D.depth σ :=
  Iff.rfl

theorem lowerRamificationGroup_normal (n : ℕ) :
    (D.lowerRamificationGroup n).Normal where
  conj_mem := by
    intro σ hσ γ
    exact D.depth_conj_mem (γ := γ) hσ

instance lowerRamificationGroup_normal_instance (n : ℕ) :
    (D.lowerRamificationGroup n).Normal :=
  D.lowerRamificationGroup_normal n

theorem lowerRamificationGroup_antitone {m n : ℕ} (hmn : m ≤ n) :
    D.lowerRamificationGroup n ≤ D.lowerRamificationGroup m := by
  intro σ hσ
  change (m : WithTop ℕ) ≤ D.depth σ
  have hmn' : (m : WithTop ℕ) ≤ (n : WithTop ℕ) := by
    exact_mod_cast hmn
  exact le_trans hmn' hσ

theorem mem_lowerRamificationGroup_of_le {m n : ℕ} (hmn : m ≤ n) {σ : G}
    (hσ : σ ∈ D.lowerRamificationGroup n) :
    σ ∈ D.lowerRamificationGroup m :=
  D.lowerRamificationGroup_antitone hmn hσ

def toLowerRamificationFiltration : AntitoneNormalSubgroupFiltration G where
  lower := D.lowerRamificationGroup
  lower_normal := D.lowerRamificationGroup_normal
  antitone := by
    intro m n hmn
    exact D.lowerRamificationGroup_antitone hmn

@[simp] theorem toLowerRamificationFiltration_apply (n : ℕ) :
    D.toLowerRamificationFiltration.lower n = D.lowerRamificationGroup n :=
  rfl

noncomputable def herbrandStep (i : Nat) : Rat :=
  D.toLowerRamificationFiltration.herbrandStep i

noncomputable def herbrandFunctionNat (n : Nat) : Rat :=
  D.toLowerRamificationFiltration.herbrandFunctionNat n

theorem herbrandStep_pos (i : Nat)
    [Finite (D.lowerRamificationGroup i)]
    [Finite (D.lowerRamificationGroup 0)] :
    0 < D.herbrandStep i := by
  let : Finite (D.toLowerRamificationFiltration.lower i) := by
    simpa [toLowerRamificationFiltration_apply] using
      (inferInstance : Finite (D.lowerRamificationGroup i))
  let : Finite (D.toLowerRamificationFiltration.lower 0) := by
    simpa [toLowerRamificationFiltration_apply] using
      (inferInstance : Finite (D.lowerRamificationGroup 0))
  simpa [herbrandStep, toLowerRamificationFiltration_apply] using
    D.toLowerRamificationFiltration.herbrandStep_pos i

theorem herbrandFunctionNat_mono :
    Monotone D.herbrandFunctionNat := by
  change Monotone D.toLowerRamificationFiltration.herbrandFunctionNat
  exact D.toLowerRamificationFiltration.herbrandFunctionNat_mono

end LowerRamificationDepth

structure ValuationActionRamification (G : Type u) [Group G]
    (K : Type v) [Group K] where

  principalUnits : LocalFieldTheory.DiscreteValuationField.AntitoneSubgroupFiltration K

  action : G →* MulAut K

  probe : K

  quotient_mul_mem :
    ∀ {n : ℕ} {σ τ : G},
      ((action σ) probe / probe) ∈ principalUnits.subgroup n →
      ((action τ) probe / probe) ∈ principalUnits.subgroup n →
      ((action (σ * τ)) probe / probe) ∈ principalUnits.subgroup n

  quotient_inv_mem :
    ∀ {n : ℕ} {σ : G},
      ((action σ) probe / probe) ∈ principalUnits.subgroup n →
      ((action σ⁻¹) probe / probe) ∈ principalUnits.subgroup n

  quotient_conj_mem :
    ∀ {n : ℕ} {γ σ : G},
      ((action σ) probe / probe) ∈ principalUnits.subgroup n →
      ((action (γ * σ * γ⁻¹)) probe / probe) ∈ principalUnits.subgroup n

namespace ValuationActionRamification

variable {G : Type u} [Group G] {K : Type v} [Group K]
variable (A : ValuationActionRamification G K)

def actionQuotient (σ : G) : K :=
  (A.action σ) A.probe / A.probe

@[simp] theorem actionQuotient_one :
    A.actionQuotient 1 = 1 := by
  simp [actionQuotient]

def actionDepthAtLeast (n : ℕ) (σ : G) : Prop :=
  A.actionQuotient σ ∈ A.principalUnits.subgroup n

@[simp] theorem actionDepthAtLeast_iff (n : ℕ) (σ : G) :
    A.actionDepthAtLeast n σ ↔
      A.actionQuotient σ ∈ A.principalUnits.subgroup n :=
  Iff.rfl

theorem actionDepthAtLeast_one (n : ℕ) :
    A.actionDepthAtLeast n 1 := by
  rw [A.actionDepthAtLeast_iff, A.actionQuotient_one]
  exact (A.principalUnits.subgroup n).one_mem

theorem actionDepthAtLeast_mul {n : ℕ} {σ τ : G}
    (hσ : A.actionDepthAtLeast n σ) (hτ : A.actionDepthAtLeast n τ) :
    A.actionDepthAtLeast n (σ * τ) :=
  A.quotient_mul_mem hσ hτ

theorem actionDepthAtLeast_inv {n : ℕ} {σ : G}
    (hσ : A.actionDepthAtLeast n σ) :
    A.actionDepthAtLeast n σ⁻¹ :=
  A.quotient_inv_mem hσ

theorem actionDepthAtLeast_conj {n : ℕ} {γ σ : G}
    (hσ : A.actionDepthAtLeast n σ) :
    A.actionDepthAtLeast n (γ * σ * γ⁻¹) :=
  A.quotient_conj_mem hσ

def lowerRamificationGroup (n : ℕ) : Subgroup G where
  carrier := {σ | A.actionDepthAtLeast n σ}
  one_mem' := A.actionDepthAtLeast_one n
  mul_mem' := by
    intro σ τ hσ hτ
    exact A.actionDepthAtLeast_mul hσ hτ
  inv_mem' := by
    intro σ hσ
    exact A.actionDepthAtLeast_inv hσ

@[simp] theorem mem_lowerRamificationGroup_iff (n : ℕ) (σ : G) :
    σ ∈ A.lowerRamificationGroup n ↔ A.actionDepthAtLeast n σ :=
  Iff.rfl

theorem mem_lowerRamificationGroup_iff_actionQuotient (n : ℕ) (σ : G) :
    σ ∈ A.lowerRamificationGroup n ↔
      A.actionQuotient σ ∈ A.principalUnits.subgroup n :=
  (A.mem_lowerRamificationGroup_iff n σ).trans
    (A.actionDepthAtLeast_iff n σ)

theorem lowerRamificationGroup_normal (n : ℕ) :
    (A.lowerRamificationGroup n).Normal where
  conj_mem := by
    intro σ hσ γ
    exact A.actionDepthAtLeast_conj (γ := γ) hσ

instance lowerRamificationGroup_normal_instance (n : ℕ) :
    (A.lowerRamificationGroup n).Normal :=
  A.lowerRamificationGroup_normal n

theorem lowerRamificationGroup_antitone {m n : ℕ} (hmn : m ≤ n) :
    A.lowerRamificationGroup n ≤ A.lowerRamificationGroup m := by
  intro σ hσ
  exact A.principalUnits.antitone hmn hσ

def toLowerRamificationFiltration : AntitoneNormalSubgroupFiltration G where
  lower := A.lowerRamificationGroup
  lower_normal := A.lowerRamificationGroup_normal
  antitone := by
    intro m n hmn
    exact A.lowerRamificationGroup_antitone hmn

@[simp] theorem toLowerRamificationFiltration_apply (n : ℕ) :
    A.toLowerRamificationFiltration.lower n = A.lowerRamificationGroup n :=
  rfl

noncomputable def herbrandStep (i : Nat) : Rat :=
  A.toLowerRamificationFiltration.herbrandStep i

noncomputable def herbrandFunctionNat (n : Nat) : Rat :=
  A.toLowerRamificationFiltration.herbrandFunctionNat n

theorem herbrandStep_pos (i : Nat)
    [Finite (A.lowerRamificationGroup i)]
    [Finite (A.lowerRamificationGroup 0)] :
    0 < A.herbrandStep i := by
  let : Finite (A.toLowerRamificationFiltration.lower i) := by
    simpa [toLowerRamificationFiltration_apply] using
      (inferInstance : Finite (A.lowerRamificationGroup i))
  let : Finite (A.toLowerRamificationFiltration.lower 0) := by
    simpa [toLowerRamificationFiltration_apply] using
      (inferInstance : Finite (A.lowerRamificationGroup 0))
  simpa [herbrandStep, toLowerRamificationFiltration_apply] using
    A.toLowerRamificationFiltration.herbrandStep_pos i

theorem herbrandFunctionNat_mono :
    Monotone A.herbrandFunctionNat := by
  change Monotone A.toLowerRamificationFiltration.herbrandFunctionNat
  exact A.toLowerRamificationFiltration.herbrandFunctionNat_mono

abbrev inertiaSubgroup : Subgroup G :=
  A.lowerRamificationGroup 0

theorem lowerRamificationGroup_zero_eq_inertiaSubgroup :
    A.lowerRamificationGroup 0 = A.inertiaSubgroup :=
  rfl

abbrev wildInertiaSubgroup : Subgroup G :=
  A.lowerRamificationGroup 1

def tameQuotient : Type u :=
  A.toLowerRamificationFiltration.tameQuotient

instance tameQuotientGroup : Group A.tameQuotient := by
  change Group A.toLowerRamificationFiltration.tameQuotient
  infer_instance

def tameQuotientEquivLowerFiltration :
    A.tameQuotient ≃*
      A.toLowerRamificationFiltration.tameQuotient :=
  MulEquiv.refl _

instance tameQuotientFinite [Finite G] : Finite A.tameQuotient :=
  Finite.of_equiv A.toLowerRamificationFiltration.tameQuotient
    A.tameQuotientEquivLowerFiltration.symm.toEquiv

def tameQuotientMk : A.inertiaSubgroup →* A.tameQuotient :=
  A.tameQuotientEquivLowerFiltration.symm.toMonoidHom.comp
    A.toLowerRamificationFiltration.tameQuotientMk

@[simp]
theorem tameQuotientEquivLowerFiltration_apply_mk
    (σ : A.inertiaSubgroup) :
    A.tameQuotientEquivLowerFiltration (A.tameQuotientMk σ) =
      A.toLowerRamificationFiltration.tameQuotientMk σ :=
  rfl

theorem tameQuotientMk_surjective :
    Function.Surjective A.tameQuotientMk := by
  intro q
  let q' := A.tameQuotientEquivLowerFiltration q
  obtain ⟨σ, hσ⟩ :=
    A.toLowerRamificationFiltration.tameQuotient_inductionOn
      (motive := fun q' => ∃ σ,
        A.toLowerRamificationFiltration.tameQuotientMk σ = q')
      q' (fun σ => ⟨σ, rfl⟩)
  refine ⟨σ, A.tameQuotientEquivLowerFiltration.injective ?_⟩
  exact (A.tameQuotientEquivLowerFiltration_apply_mk
    (show A.inertiaSubgroup from σ)).trans hσ

@[simp]
theorem tameQuotientMk_eq_one_iff (σ : A.inertiaSubgroup) :
    A.tameQuotientMk σ = 1 ↔ (σ : G) ∈ A.wildInertiaSubgroup := by
  constructor
  · intro h
    have h' := congrArg A.tameQuotientEquivLowerFiltration h
    rw [A.tameQuotientEquivLowerFiltration_apply_mk, map_one] at h'
    simpa only [toLowerRamificationFiltration_apply] using
      (A.toLowerRamificationFiltration.tameQuotientMk_eq_one_iff σ).1 h'
  · intro h
    apply A.tameQuotientEquivLowerFiltration.injective
    rw [A.tameQuotientEquivLowerFiltration_apply_mk, map_one]
    apply
      (A.toLowerRamificationFiltration.tameQuotientMk_eq_one_iff σ).2
    simpa only [toLowerRamificationFiltration_apply] using h

@[simp]
theorem tameQuotientMk_eq_iff (σ τ : A.inertiaSubgroup) :
    A.tameQuotientMk σ = A.tameQuotientMk τ ↔
      ((σ / τ : A.inertiaSubgroup) : G) ∈ A.wildInertiaSubgroup := by
  constructor
  · intro h
    have h' := congrArg A.tameQuotientEquivLowerFiltration h
    rw [A.tameQuotientEquivLowerFiltration_apply_mk,
      A.tameQuotientEquivLowerFiltration_apply_mk] at h'
    change ((σ / τ : A.inertiaSubgroup) : G) ∈
      A.lowerRamificationGroup 1
    exact
      (A.toLowerRamificationFiltration.tameQuotientMk_eq_iff σ τ).1 h'
  · intro h
    apply A.tameQuotientEquivLowerFiltration.injective
    rw [A.tameQuotientEquivLowerFiltration_apply_mk,
      A.tameQuotientEquivLowerFiltration_apply_mk]
    apply
      (A.toLowerRamificationFiltration.tameQuotientMk_eq_iff σ τ).2
    change ((σ / τ : A.inertiaSubgroup) : G) ∈
      A.lowerRamificationGroup 1 at h
    exact h

protected theorem tameQuotient_inductionOn
    {motive : A.tameQuotient → Prop} (q : A.tameQuotient)
    (h : ∀ σ : A.inertiaSubgroup, motive (A.tameQuotientMk σ)) :
    motive q := by
  obtain ⟨σ, rfl⟩ := A.tameQuotientMk_surjective q
  exact h σ

def tameCharacterOfUniformizer : A.inertiaSubgroup →* A.tameQuotient :=
  A.tameQuotientMk

@[simp] theorem tameCharacterOfUniformizer_apply (σ : A.inertiaSubgroup) :
    A.tameCharacterOfUniformizer σ =
      A.tameQuotientMk σ :=
  rfl

theorem tameCharacter_ker_eq_wildInertia :
    MonoidHom.ker A.tameCharacterOfUniformizer =
      (A.wildInertiaSubgroup).subgroupOf A.inertiaSubgroup := by
  ext σ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf,
    A.tameCharacterOfUniformizer_apply, A.tameQuotientMk_eq_one_iff]

theorem mem_inertiaSubgroup_iff_actionDepthAtLeast (σ : G) :
    σ ∈ A.inertiaSubgroup ↔ A.actionDepthAtLeast 0 σ :=
  A.mem_lowerRamificationGroup_iff 0 σ

theorem mem_wildInertiaSubgroup_iff_actionDepthAtLeast (σ : G) :
    σ ∈ A.wildInertiaSubgroup ↔ A.actionDepthAtLeast 1 σ :=
  A.mem_lowerRamificationGroup_iff 1 σ

theorem mem_inertiaSubgroup_iff_actionQuotient (σ : G) :
    σ ∈ A.inertiaSubgroup ↔
      A.actionQuotient σ ∈ A.principalUnits.subgroup 0 :=
  A.mem_lowerRamificationGroup_iff_actionQuotient 0 σ

theorem mem_wildInertiaSubgroup_iff_actionQuotient (σ : G) :
    σ ∈ A.wildInertiaSubgroup ↔
      A.actionQuotient σ ∈ A.principalUnits.subgroup 1 :=
  A.mem_lowerRamificationGroup_iff_actionQuotient 1 σ

theorem wildInertiaSubgroup_le_inertiaSubgroup :
    A.wildInertiaSubgroup ≤ A.inertiaSubgroup :=
  A.lowerRamificationGroup_antitone (Nat.zero_le 1)

def tameQuotientEquivQuotientKernel :
    A.tameQuotient ≃*
      A.toLowerRamificationFiltration.quotientKernelOfLe (Nat.zero_le 1) :=
  A.tameQuotientEquivLowerFiltration.trans
    A.toLowerRamificationFiltration.tameQuotientEquivQuotientKernel

@[simp] theorem coe_tameQuotientEquivQuotientKernel_mk
    (σ : A.inertiaSubgroup) :
    ((A.tameQuotientEquivQuotientKernel
        (A.tameQuotientMk σ) :
      A.toLowerRamificationFiltration.quotientKernelOfLe (Nat.zero_le 1)) :
      A.toLowerRamificationFiltration.quotient 1) =
      A.toLowerRamificationFiltration.quotientMk 1 (σ : G) := by
  exact
    A.toLowerRamificationFiltration.coe_tameQuotientEquivQuotientKernel_mk σ

def quotientInertiaByWildKernelEquivTameQuotient {n : ℕ} (hn : 1 ≤ n) :
    A.toLowerRamificationFiltration.quotientKernelOfLe
        (le_trans (Nat.zero_le 1) hn) ⧸
        (A.toLowerRamificationFiltration.quotientKernelOfLe hn).subgroupOf
          (A.toLowerRamificationFiltration.quotientKernelOfLe
            (le_trans (Nat.zero_le 1) hn)) ≃*
      A.tameQuotient :=
  (AntitoneNormalSubgroupFiltration.quotientInertiaByWildKernelEquivTameQuotient
    A.toLowerRamificationFiltration hn).trans
      A.tameQuotientEquivLowerFiltration.symm

@[simp] theorem tameQuotientEquivQuotientKernel_quotientInertiaByWildKernel_mk'
    {n : ℕ} (hn : 1 ≤ n)
    (q :
      A.toLowerRamificationFiltration.quotientKernelOfLe
        (le_trans (Nat.zero_le 1) hn)) :
    A.tameQuotientEquivQuotientKernel
        (A.quotientInertiaByWildKernelEquivTameQuotient hn
          (QuotientGroup.mk'
            ((A.toLowerRamificationFiltration.quotientKernelOfLe hn).subgroupOf
              (A.toLowerRamificationFiltration.quotientKernelOfLe
                (le_trans (Nat.zero_le 1) hn))) q)) =
      A.toLowerRamificationFiltration.quotientKernelMapOfLe
        (Nat.zero_le 1) hn q :=
  AntitoneNormalSubgroupFiltration.tameQuotientEquivQuotientKernel_quotientInertiaByWildKernel_mk'
    A.toLowerRamificationFiltration hn q

theorem card_quotientInertiaByWildKernel_eq_tameQuotient {n : ℕ}
    (hn : 1 ≤ n) [Finite G] :
    Nat.card
        (A.toLowerRamificationFiltration.quotientKernelOfLe
            (le_trans (Nat.zero_le 1) hn) ⧸
          (A.toLowerRamificationFiltration.quotientKernelOfLe hn).subgroupOf
            (A.toLowerRamificationFiltration.quotientKernelOfLe
              (le_trans (Nat.zero_le 1) hn))) =
      Nat.card A.tameQuotient := by
  calc
    _ = Nat.card
        A.toLowerRamificationFiltration.tameQuotient :=
      AntitoneNormalSubgroupFiltration.card_quotientInertiaByWildKernel_eq_tameQuotient
        A.toLowerRamificationFiltration hn
    _ = Nat.card A.tameQuotient :=
      Nat.card_congr A.tameQuotientEquivLowerFiltration.symm.toEquiv

theorem mem_tameQuotientKernel_iff_exists_inertia_repr
    (q : A.toLowerRamificationFiltration.quotient 1) :
    q ∈ A.toLowerRamificationFiltration.quotientKernelOfLe (Nat.zero_le 1) ↔
      ∃ σ : A.inertiaSubgroup,
        A.toLowerRamificationFiltration.quotientMk 1 (σ : G) = q := by
  simpa only [toLowerRamificationFiltration_apply] using
    A.toLowerRamificationFiltration.mem_tameQuotientKernel_iff_exists_inertia_repr q

theorem mem_tameQuotientKernel_iff_exists_actionQuotient_mem_repr
    (q : A.toLowerRamificationFiltration.quotient 1) :
    q ∈ A.toLowerRamificationFiltration.quotientKernelOfLe (Nat.zero_le 1) ↔
      ∃ σ : G, A.actionQuotient σ ∈ A.principalUnits.subgroup 0 ∧
        A.toLowerRamificationFiltration.quotientMk 1 σ = q := by
  rw [A.mem_tameQuotientKernel_iff_exists_inertia_repr]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨(σ : G), (A.mem_inertiaSubgroup_iff_actionQuotient (σ : G)).1
      σ.property, hσ⟩
  · rintro ⟨σ, hσ, hq⟩
    exact ⟨⟨σ, (A.mem_inertiaSubgroup_iff_actionQuotient σ).2 hσ⟩, hq⟩

instance lowerRamificationGroup_subgroupOf_normal_instance (n : ℕ) :
    ((A.lowerRamificationGroup (n + 1)).subgroupOf
      (A.lowerRamificationGroup n)).Normal := by
  change ((A.toLowerRamificationFiltration.lower (n + 1)).subgroupOf
    (A.toLowerRamificationFiltration.lower n)).Normal
  infer_instance

theorem tameQuotientMk_eq_one_iff_actionDepthAtLeast
    (σ : A.inertiaSubgroup) :
    A.tameQuotientMk σ = 1 ↔
      A.actionDepthAtLeast 1 (σ : G) := by
  exact (A.tameQuotientMk_eq_one_iff σ).trans
    (A.mem_wildInertiaSubgroup_iff_actionDepthAtLeast (σ : G))

theorem tameQuotientMk_eq_one_iff_actionQuotient_mem
    (σ : A.inertiaSubgroup) :
    A.tameQuotientMk σ = 1 ↔
      A.actionQuotient (σ : G) ∈ A.principalUnits.subgroup 1 :=
  (A.tameQuotientMk_eq_one_iff_actionDepthAtLeast σ).trans
    (A.actionDepthAtLeast_iff 1 (σ : G))

theorem tameQuotientMk_eq_iff_actionDepthAtLeast_div
    (σ τ : A.inertiaSubgroup) :
    A.tameQuotientMk σ = A.tameQuotientMk τ ↔
      A.actionDepthAtLeast 1 ((σ / τ : A.inertiaSubgroup) : G) := by
  exact (A.tameQuotientMk_eq_iff σ τ).trans
    (A.mem_wildInertiaSubgroup_iff_actionDepthAtLeast
      ((σ / τ : A.inertiaSubgroup) : G))

theorem tameQuotientMk_eq_iff_actionQuotient_div_mem
    (σ τ : A.inertiaSubgroup) :
    A.tameQuotientMk σ = A.tameQuotientMk τ ↔
      A.actionQuotient (((σ / τ : A.inertiaSubgroup) : G)) ∈
        A.principalUnits.subgroup 1 :=
  (A.tameQuotientMk_eq_iff_actionDepthAtLeast_div σ τ).trans
    (A.actionDepthAtLeast_iff 1 (((σ / τ : A.inertiaSubgroup) : G)))

theorem tameQuotientMk_eq_iff_actionDepthAtLeast_inv_mul
    (σ τ : A.inertiaSubgroup) :
    A.tameQuotientMk σ = A.tameQuotientMk τ ↔
      A.actionDepthAtLeast 1 ((τ⁻¹ * σ : A.inertiaSubgroup) : G) := by
  have hcomm :
      (((σ / τ : A.inertiaSubgroup) : G) ∈ A.wildInertiaSubgroup ↔
        ((τ⁻¹ * σ : A.inertiaSubgroup) : G) ∈ A.wildInertiaSubgroup) := by
    simpa [div_eq_mul_inv, Subgroup.mem_subgroupOf] using
      ((inferInstance :
        ((A.wildInertiaSubgroup).subgroupOf A.inertiaSubgroup).Normal).mem_comm_iff
          (a := σ) (b := τ⁻¹))
  exact (A.tameQuotientMk_eq_iff σ τ).trans
    (hcomm.trans (A.mem_wildInertiaSubgroup_iff_actionDepthAtLeast
      ((τ⁻¹ * σ : A.inertiaSubgroup) : G)))

theorem tameQuotientMk_eq_iff_actionQuotient_inv_mul_mem
    (σ τ : A.inertiaSubgroup) :
    A.tameQuotientMk σ = A.tameQuotientMk τ ↔
      A.actionQuotient (((τ⁻¹ * σ : A.inertiaSubgroup) : G)) ∈
        A.principalUnits.subgroup 1 :=
  (A.tameQuotientMk_eq_iff_actionDepthAtLeast_inv_mul σ τ).trans
    (A.actionDepthAtLeast_iff 1 (((τ⁻¹ * σ : A.inertiaSubgroup) : G)))

theorem quotientMapOfLe_mk_eq_one_iff_actionDepthAtLeast {m n : ℕ}
    (hmn : m ≤ n) (σ : G) :
    A.toLowerRamificationFiltration.quotientMapOfLe hmn
        (A.toLowerRamificationFiltration.quotientMk n σ) = 1 ↔
      A.actionDepthAtLeast m σ := by
  exact
    (A.toLowerRamificationFiltration.quotientMapOfLe_mk_eq_one_iff hmn σ).trans
      (A.mem_lowerRamificationGroup_iff m σ)

theorem quotientMapOfLe_mk_eq_one_iff_actionQuotient_mem {m n : ℕ}
    (hmn : m ≤ n) (σ : G) :
    A.toLowerRamificationFiltration.quotientMapOfLe hmn
        (A.toLowerRamificationFiltration.quotientMk n σ) = 1 ↔
      A.actionQuotient σ ∈ A.principalUnits.subgroup m :=
  (A.quotientMapOfLe_mk_eq_one_iff_actionDepthAtLeast hmn σ).trans
    (A.actionDepthAtLeast_iff m σ)

theorem quotientMapOfLe_mk_mem_ker_iff_actionQuotient_mem {m n : ℕ}
    (hmn : m ≤ n) (σ : G) :
    A.toLowerRamificationFiltration.quotientMk n σ ∈
        (A.toLowerRamificationFiltration.quotientMapOfLe hmn).ker ↔
      A.actionQuotient σ ∈ A.principalUnits.subgroup m := by
  exact
    (A.toLowerRamificationFiltration.quotientMapOfLe_mk_mem_ker_iff hmn σ).trans
      (A.mem_lowerRamificationGroup_iff_actionQuotient m σ)

theorem quotientMapOfLe_mk_eq_iff_actionDepthAtLeast_div {m n : ℕ}
    (hmn : m ≤ n) (σ τ : G) :
    A.toLowerRamificationFiltration.quotientMapOfLe hmn
        (A.toLowerRamificationFiltration.quotientMk n σ) =
      A.toLowerRamificationFiltration.quotientMapOfLe hmn
        (A.toLowerRamificationFiltration.quotientMk n τ) ↔
      A.actionDepthAtLeast m (σ / τ) := by
  exact
    (A.toLowerRamificationFiltration.quotientMapOfLe_mk_eq_iff_div_mem
      hmn σ τ).trans (A.mem_lowerRamificationGroup_iff m (σ / τ))

theorem quotientMapOfLe_mk_eq_iff_actionQuotient_div_mem {m n : ℕ}
    (hmn : m ≤ n) (σ τ : G) :
    A.toLowerRamificationFiltration.quotientMapOfLe hmn
        (A.toLowerRamificationFiltration.quotientMk n σ) =
      A.toLowerRamificationFiltration.quotientMapOfLe hmn
        (A.toLowerRamificationFiltration.quotientMk n τ) ↔
      A.actionQuotient (σ / τ) ∈ A.principalUnits.subgroup m :=
  (A.quotientMapOfLe_mk_eq_iff_actionDepthAtLeast_div hmn σ τ).trans
    (A.actionDepthAtLeast_iff m (σ / τ))

theorem quotientMapOfLe_mk_eq_iff_actionDepthAtLeast_inv_mul {m n : ℕ}
    (hmn : m ≤ n) (σ τ : G) :
    A.toLowerRamificationFiltration.quotientMapOfLe hmn
        (A.toLowerRamificationFiltration.quotientMk n σ) =
      A.toLowerRamificationFiltration.quotientMapOfLe hmn
        (A.toLowerRamificationFiltration.quotientMk n τ) ↔
      A.actionDepthAtLeast m (τ⁻¹ * σ) := by
  simpa [toLowerRamificationFiltration_apply,
    mem_lowerRamificationGroup_iff] using
    A.toLowerRamificationFiltration.quotientMapOfLe_mk_eq_iff_inv_mul_mem
      hmn σ τ

theorem quotientMapOfLe_mk_eq_iff_actionQuotient_inv_mul_mem {m n : ℕ}
    (hmn : m ≤ n) (σ τ : G) :
    A.toLowerRamificationFiltration.quotientMapOfLe hmn
        (A.toLowerRamificationFiltration.quotientMk n σ) =
      A.toLowerRamificationFiltration.quotientMapOfLe hmn
        (A.toLowerRamificationFiltration.quotientMk n τ) ↔
      A.actionQuotient (τ⁻¹ * σ) ∈ A.principalUnits.subgroup m :=
  (A.quotientMapOfLe_mk_eq_iff_actionDepthAtLeast_inv_mul hmn σ τ).trans
    (A.actionDepthAtLeast_iff m (τ⁻¹ * σ))

theorem quotientMapOfLe_eq_one_iff_exists_actionQuotient_mem_repr
    {m n : ℕ} (hmn : m ≤ n)
    (q : A.toLowerRamificationFiltration.quotient n) :
    A.toLowerRamificationFiltration.quotientMapOfLe hmn q = 1 ↔
      ∃ σ : G, A.actionQuotient σ ∈ A.principalUnits.subgroup m ∧
        A.toLowerRamificationFiltration.quotientMk n σ = q := by
  simpa [toLowerRamificationFiltration_apply,
    mem_lowerRamificationGroup_iff_actionQuotient] using
    A.toLowerRamificationFiltration.quotientMapOfLe_eq_one_iff_exists_mem_repr
      hmn q

theorem quotientMapOfLe_mem_ker_iff_exists_actionQuotient_mem_repr
    {m n : ℕ} (hmn : m ≤ n)
    (q : A.toLowerRamificationFiltration.quotient n) :
    q ∈ (A.toLowerRamificationFiltration.quotientMapOfLe hmn).ker ↔
      ∃ σ : G, A.actionQuotient σ ∈ A.principalUnits.subgroup m ∧
        A.toLowerRamificationFiltration.quotientMk n σ = q := by
  simpa [toLowerRamificationFiltration_apply,
    mem_lowerRamificationGroup_iff_actionQuotient] using
    A.toLowerRamificationFiltration.quotientMapOfLe_mem_ker_iff_exists_mem_repr
      hmn q

theorem mem_quotientKernelOfLe_iff_exists_actionQuotient_mem_repr
    {m n : ℕ} (hmn : m ≤ n)
    (q : A.toLowerRamificationFiltration.quotient n) :
    q ∈ A.toLowerRamificationFiltration.quotientKernelOfLe hmn ↔
      ∃ σ : G, A.actionQuotient σ ∈ A.principalUnits.subgroup m ∧
        A.toLowerRamificationFiltration.quotientMk n σ = q := by
  simpa [toLowerRamificationFiltration_apply,
    mem_lowerRamificationGroup_iff_actionQuotient] using
    A.toLowerRamificationFiltration.mem_quotientKernelOfLe_iff_exists_mem_repr
      hmn q

def quotientKernelQuotientKerEquivQuotientKernelOfLe {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) :
      A.toLowerRamificationFiltration.quotientKernelOfLe
        (le_trans hlm hmn) ⧸
        (A.toLowerRamificationFiltration.quotientKernelMapOfLe hlm hmn).ker ≃*
      A.toLowerRamificationFiltration.quotientKernelOfLe hlm :=
  AntitoneNormalSubgroupFiltration.quotientKernelQuotientKerEquivQuotientKernelOfLe
    A.toLowerRamificationFiltration hlm hmn

@[simp] theorem quotientKernelQuotientKerEquivQuotientKernelOfLe_mk'
    {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n)
    (q :
      A.toLowerRamificationFiltration.quotientKernelOfLe
        (le_trans hlm hmn)) :
    A.quotientKernelQuotientKerEquivQuotientKernelOfLe hlm hmn
        (QuotientGroup.mk'
          (A.toLowerRamificationFiltration.quotientKernelMapOfLe hlm hmn).ker q) =
      A.toLowerRamificationFiltration.quotientKernelMapOfLe hlm hmn q :=
  AntitoneNormalSubgroupFiltration.quotientKernelQuotientKerEquivQuotientKernelOfLe_mk'
    A.toLowerRamificationFiltration hlm hmn q

def quotientKernelQuotientSubgroupOfEquivQuotientKernelOfLe {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) :
      A.toLowerRamificationFiltration.quotientKernelOfLe
        (le_trans hlm hmn) ⧸
        (A.toLowerRamificationFiltration.quotientKernelOfLe hmn).subgroupOf
          (A.toLowerRamificationFiltration.quotientKernelOfLe
            (le_trans hlm hmn)) ≃*
      A.toLowerRamificationFiltration.quotientKernelOfLe hlm :=
  AntitoneNormalSubgroupFiltration.quotientKernelQuotientSubgroupOfEquivQuotientKernelOfLe
    A.toLowerRamificationFiltration hlm hmn

@[simp] theorem quotientKernelQuotientSubgroupOfEquivQuotientKernelOfLe_mk'
    {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n)
    (q :
      A.toLowerRamificationFiltration.quotientKernelOfLe
        (le_trans hlm hmn)) :
    A.quotientKernelQuotientSubgroupOfEquivQuotientKernelOfLe hlm hmn
        (QuotientGroup.mk'
          ((A.toLowerRamificationFiltration.quotientKernelOfLe hmn).subgroupOf
            (A.toLowerRamificationFiltration.quotientKernelOfLe
              (le_trans hlm hmn))) q) =
      A.toLowerRamificationFiltration.quotientKernelMapOfLe hlm hmn q :=
  AntitoneNormalSubgroupFiltration.quotientKernelQuotientSubgroupOfEquivQuotientKernelOfLe_mk'
    A.toLowerRamificationFiltration hlm hmn q

theorem card_quotientKernelQuotientSubgroupOfLe {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) [Finite G] :
    Nat.card
        (A.toLowerRamificationFiltration.quotientKernelOfLe
            (le_trans hlm hmn) ⧸
          (A.toLowerRamificationFiltration.quotientKernelOfLe hmn).subgroupOf
            (A.toLowerRamificationFiltration.quotientKernelOfLe
              (le_trans hlm hmn))) =
      Nat.card (A.toLowerRamificationFiltration.quotientKernelOfLe hlm) :=
  AntitoneNormalSubgroupFiltration.card_quotientKernelQuotientSubgroupOfLe
    A.toLowerRamificationFiltration hlm hmn

def quotientQuotientKernelOfLeEquivQuotient
    {m n : ℕ} (hmn : m ≤ n) :
    A.toLowerRamificationFiltration.quotient n ⧸
        A.toLowerRamificationFiltration.quotientKernelOfLe hmn ≃*
      A.toLowerRamificationFiltration.quotient m :=
  A.toLowerRamificationFiltration.quotientQuotientKernelOfLeEquivQuotient hmn

@[simp] theorem quotientQuotientKernelOfLeEquivQuotient_mk'
    {m n : ℕ} (hmn : m ≤ n)
    (q : A.toLowerRamificationFiltration.quotient n) :
    A.quotientQuotientKernelOfLeEquivQuotient hmn
        (QuotientGroup.mk'
          (A.toLowerRamificationFiltration.quotientKernelOfLe hmn) q) =
      A.toLowerRamificationFiltration.quotientMapOfLe hmn q :=
  A.toLowerRamificationFiltration.quotientQuotientKernelOfLeEquivQuotient_mk'
    hmn q

@[simp] theorem quotientQuotientKernelOfLeEquivQuotient_mk'_mk'
    {m n : ℕ} (hmn : m ≤ n) (σ : G) :
    A.quotientQuotientKernelOfLeEquivQuotient hmn
        (QuotientGroup.mk'
          (A.toLowerRamificationFiltration.quotientKernelOfLe hmn)
          (A.toLowerRamificationFiltration.quotientMk n σ)) =
      A.toLowerRamificationFiltration.quotientMk m σ :=
  A.toLowerRamificationFiltration.quotientQuotientKernelOfLeEquivQuotient_mk'_mk'
    hmn σ

theorem quotientKernelOfLe_refl_eq_bot (n : ℕ) :
    A.toLowerRamificationFiltration.quotientKernelOfLe
      (le_rfl : n ≤ n) = ⊥ :=
  A.toLowerRamificationFiltration.quotientKernelOfLe_refl_eq_bot n

theorem quotientMapOfLe_mk_mem_quotientKernelOfLe_iff_actionQuotient_mem
    {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) (σ : G) :
    A.toLowerRamificationFiltration.quotientMapOfLe hmn
        (A.toLowerRamificationFiltration.quotientMk n σ) ∈
      A.toLowerRamificationFiltration.quotientKernelOfLe hlm ↔
      A.actionQuotient σ ∈ A.principalUnits.subgroup l := by
  simpa [toLowerRamificationFiltration_apply,
    mem_lowerRamificationGroup_iff_actionQuotient] using
    A.toLowerRamificationFiltration.quotientMapOfLe_mk_mem_quotientKernelOfLe_iff
      hlm hmn σ

theorem quotientMapOfLe_mem_quotientKernelOfLe_iff_exists_actionQuotient_mem_repr
    {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n)
    (q : A.toLowerRamificationFiltration.quotient n) :
    A.toLowerRamificationFiltration.quotientMapOfLe hmn q ∈
        A.toLowerRamificationFiltration.quotientKernelOfLe hlm ↔
      ∃ σ : G, A.actionQuotient σ ∈ A.principalUnits.subgroup l ∧
        A.toLowerRamificationFiltration.quotientMk n σ = q := by
  rw [A.toLowerRamificationFiltration.quotientMapOfLe_mem_quotientKernelOfLe_iff
    hlm hmn q]
  exact
    A.mem_quotientKernelOfLe_iff_exists_actionQuotient_mem_repr
      (le_trans hlm hmn) q

theorem quotientMapOfLe_eq_iff_exists_actionQuotient_mem_div_repr
    {m n : ℕ} (hmn : m ≤ n)
    (q r : A.toLowerRamificationFiltration.quotient n) :
    A.toLowerRamificationFiltration.quotientMapOfLe hmn q =
        A.toLowerRamificationFiltration.quotientMapOfLe hmn r ↔
      ∃ σ : G, A.actionQuotient σ ∈ A.principalUnits.subgroup m ∧
        A.toLowerRamificationFiltration.quotientMk n σ = q / r := by
  simpa [toLowerRamificationFiltration_apply,
    mem_lowerRamificationGroup_iff_actionQuotient] using
    A.toLowerRamificationFiltration.quotientMapOfLe_eq_iff_exists_mem_div_repr
      hmn q r

def quotientKernelByNextKernelEquivGradedPiece {n N : ℕ} (hN : n + 1 ≤ N) :
    A.toLowerRamificationFiltration.quotientKernelOfLe
        (le_trans (Nat.le_succ n) hN) ⧸
        (A.toLowerRamificationFiltration.quotientKernelOfLe hN).subgroupOf
          (A.toLowerRamificationFiltration.quotientKernelOfLe
            (le_trans (Nat.le_succ n) hN)) ≃*
      A.toLowerRamificationFiltration.gradedPiece n :=
  A.toLowerRamificationFiltration.quotientKernelByNextKernelEquivGradedPiece hN

@[simp] theorem gradedPieceEquivQuotientKernel_quotientKernelByNextKernel_mk'
    {n N : ℕ} (hN : n + 1 ≤ N)
    (q :
      A.toLowerRamificationFiltration.quotientKernelOfLe
        (le_trans (Nat.le_succ n) hN)) :
    A.toLowerRamificationFiltration.gradedPieceEquivQuotientKernel n
        (A.quotientKernelByNextKernelEquivGradedPiece hN
          (QuotientGroup.mk'
            ((A.toLowerRamificationFiltration.quotientKernelOfLe hN).subgroupOf
              (A.toLowerRamificationFiltration.quotientKernelOfLe
                (le_trans (Nat.le_succ n) hN))) q)) =
      A.toLowerRamificationFiltration.quotientKernelMapOfLe (Nat.le_succ n) hN q :=
  AntitoneNormalSubgroupFiltration.gradedPieceEquivQuotientKernel_quotientKernelByNextKernel_mk'
    A.toLowerRamificationFiltration hN q

theorem card_quotientKernelByNextKernel_eq_gradedPiece {n N : ℕ}
    (hN : n + 1 ≤ N) [Finite G] :
    Nat.card
        (A.toLowerRamificationFiltration.quotientKernelOfLe
            (le_trans (Nat.le_succ n) hN) ⧸
          (A.toLowerRamificationFiltration.quotientKernelOfLe hN).subgroupOf
            (A.toLowerRamificationFiltration.quotientKernelOfLe
              (le_trans (Nat.le_succ n) hN))) =
      Nat.card (A.toLowerRamificationFiltration.gradedPiece n) :=
  AntitoneNormalSubgroupFiltration.card_quotientKernelByNextKernel_eq_gradedPiece
    A.toLowerRamificationFiltration hN

theorem gradedPieceMk_eq_one_iff_actionDepthAtLeast
    (n : ℕ) (σ : A.lowerRamificationGroup n) :
    A.toLowerRamificationFiltration.gradedPieceMk n σ = 1 ↔
      A.actionDepthAtLeast (n + 1) (σ : G) := by
  simpa [toLowerRamificationFiltration_apply,
    mem_lowerRamificationGroup_iff] using
    A.toLowerRamificationFiltration.gradedPieceMk_eq_one_iff n σ

theorem gradedPieceMk_eq_one_iff_actionQuotient_mem
    (n : ℕ) (σ : A.lowerRamificationGroup n) :
    A.toLowerRamificationFiltration.gradedPieceMk n σ = 1 ↔
      A.actionQuotient (σ : G) ∈ A.principalUnits.subgroup (n + 1) :=
  (A.gradedPieceMk_eq_one_iff_actionDepthAtLeast n σ).trans
    (A.actionDepthAtLeast_iff (n + 1) (σ : G))

theorem gradedPieceMk_eq_iff_actionDepthAtLeast_div
    (n : ℕ) (σ τ : A.lowerRamificationGroup n) :
    A.toLowerRamificationFiltration.gradedPieceMk n σ =
      A.toLowerRamificationFiltration.gradedPieceMk n τ ↔
      A.actionDepthAtLeast (n + 1)
        ((σ / τ : A.lowerRamificationGroup n) : G) := by
  exact
    (A.toLowerRamificationFiltration.gradedPieceMk_eq_iff n σ τ).trans
      (A.mem_lowerRamificationGroup_iff (n + 1)
        ((σ / τ : A.lowerRamificationGroup n) : G))

theorem gradedPieceMk_eq_iff_actionQuotient_div_mem
    (n : ℕ) (σ τ : A.lowerRamificationGroup n) :
    A.toLowerRamificationFiltration.gradedPieceMk n σ =
      A.toLowerRamificationFiltration.gradedPieceMk n τ ↔
      A.actionQuotient
          (((σ / τ : A.lowerRamificationGroup n) : G)) ∈
        A.principalUnits.subgroup (n + 1) :=
  (A.gradedPieceMk_eq_iff_actionDepthAtLeast_div n σ τ).trans
    (A.actionDepthAtLeast_iff (n + 1)
      (((σ / τ : A.lowerRamificationGroup n) : G)))

theorem gradedPieceMk_eq_iff_actionDepthAtLeast_inv_mul
    (n : ℕ) (σ τ : A.lowerRamificationGroup n) :
    A.toLowerRamificationFiltration.gradedPieceMk n σ =
      A.toLowerRamificationFiltration.gradedPieceMk n τ ↔
      A.actionDepthAtLeast (n + 1)
        ((τ⁻¹ * σ : A.lowerRamificationGroup n) : G) := by
  exact
    (A.toLowerRamificationFiltration.gradedPieceMk_eq_iff_inv_mul_mem
      n σ τ).trans
      (A.mem_lowerRamificationGroup_iff (n + 1)
        ((τ⁻¹ * σ : A.lowerRamificationGroup n) : G))

theorem gradedPieceMk_eq_iff_actionQuotient_inv_mul_mem
    (n : ℕ) (σ τ : A.lowerRamificationGroup n) :
    A.toLowerRamificationFiltration.gradedPieceMk n σ =
      A.toLowerRamificationFiltration.gradedPieceMk n τ ↔
      A.actionQuotient
          (((τ⁻¹ * σ : A.lowerRamificationGroup n) : G)) ∈
        A.principalUnits.subgroup (n + 1) :=
  (A.gradedPieceMk_eq_iff_actionDepthAtLeast_inv_mul n σ τ).trans
    (A.actionDepthAtLeast_iff (n + 1)
      (((τ⁻¹ * σ : A.lowerRamificationGroup n) : G)))

end ValuationActionRamification

end DiscreteValuationField

end

end RamificationTheory
end


-- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.IntermediateExtension
section
namespace ClassFormation

open KummerTheory

open CyclicCohomology

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace FiniteGaloisSubextension

variable {K : ClosedSubgroup G}

def intermediateSubgroup (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient) : Subgroup K.toSubgroup := by
  exact S.comap L.extensionQuotientMk

omit [IsTopologicalGroup G] in

@[simp]
theorem mem_intermediateSubgroup_iff
    (L : FiniteGaloisSubextension K) (S : Subgroup L.extensionQuotient)
    (k : K.toSubgroup) :
    k ∈ L.intermediateSubgroup S ↔ L.extensionQuotientMk k ∈ S :=
  Iff.rfl

omit [IsTopologicalGroup G] in

theorem extensionSubgroup_le_intermediateSubgroup
    (L : FiniteGaloisSubextension K) (S : Subgroup L.extensionQuotient) :
    extensionSubgroup K L.field L.below ≤ L.intermediateSubgroup S := by
  intro x hx
  apply (L.mem_intermediateSubgroup_iff S x).2
  have hmk : L.extensionQuotientMk x = 1 :=
    (L.extensionQuotientMk_eq_one_iff x).2 hx
  rw [hmk]
  exact S.one_mem

def intermediateCoset (L : FiniteGaloisSubextension K)
    (q : L.extensionQuotient) : Set K.toSubgroup :=
  {x | L.extensionQuotientMk x = q}

private def representativeIntermediateCoset (L : FiniteGaloisSubextension K)
    (q : L.extensionQuotient) : Set K.toSubgroup :=
  (fun x : K.toSubgroup =>
      x * Quotient.out (L.extensionQuotientMulEquiv q)) ''
    (extensionSubgroup K L.field L.below : Set K.toSubgroup)

omit [IsTopologicalGroup G] in

theorem mem_intermediateCoset_iff (L : FiniteGaloisSubextension K)
    (q : L.extensionQuotient) (x : K.toSubgroup) :
    x ∈ L.intermediateCoset q ↔
      L.extensionQuotientMk x = q :=
  Iff.rfl

omit [IsTopologicalGroup G] in
private theorem mem_representativeIntermediateCoset_iff
    (L : FiniteGaloisSubextension K)
    (q : L.extensionQuotient) (x : K.toSubgroup) :
    x ∈ representativeIntermediateCoset L q ↔
      L.extensionQuotientMk x = q := by
  let : (extensionSubgroup K L.field L.below).Normal := L.normal
  constructor
  · rintro ⟨h, hh, rfl⟩
    apply L.extensionQuotientMulEquiv.injective
    rw [L.extensionQuotientMk_apply]
    rw [← Quotient.out_eq' (L.extensionQuotientMulEquiv q)]
    apply QuotientGroup.eq_iff_div_mem.mpr
    simpa [div_eq_mul_inv, mul_assoc] using hh
  · intro hx
    have hxout :
        (QuotientGroup.mk' (extensionSubgroup K L.field L.below)) x =
          (QuotientGroup.mk'
            (extensionSubgroup K L.field L.below))
              (Quotient.out (L.extensionQuotientMulEquiv q)) := by
      calc
        (QuotientGroup.mk'
            (extensionSubgroup K L.field L.below)) x =
              L.extensionQuotientMulEquiv (L.extensionQuotientMk x) :=
          (L.extensionQuotientMk_apply x).symm
        _ = L.extensionQuotientMulEquiv q :=
          congrArg L.extensionQuotientMulEquiv hx
        _ = (QuotientGroup.mk'
            (extensionSubgroup K L.field L.below))
              (Quotient.out (L.extensionQuotientMulEquiv q)) :=
          (Quotient.out_eq' (L.extensionQuotientMulEquiv q)).symm
    have hdiv : x / Quotient.out (L.extensionQuotientMulEquiv q) ∈
        extensionSubgroup K L.field L.below :=
      QuotientGroup.eq_iff_div_mem.mp hxout
    refine ⟨x / Quotient.out (L.extensionQuotientMulEquiv q), hdiv, ?_⟩
    simp [div_eq_mul_inv, mul_assoc]

omit [IsTopologicalGroup G] in
private theorem intermediateCoset_eq_representativeIntermediateCoset
    (L : FiniteGaloisSubextension K) (q : L.extensionQuotient) :
    L.intermediateCoset q = representativeIntermediateCoset L q := by
  ext x
  exact (mem_representativeIntermediateCoset_iff L q x).symm

omit [IsTopologicalGroup G] in

theorem intermediateSubgroup_eq_iUnion_cosets
    (L : FiniteGaloisSubextension K) (S : Subgroup L.extensionQuotient) :
    (L.intermediateSubgroup S : Set K.toSubgroup) =
      ⋃ q ∈ (S : Set L.extensionQuotient), L.intermediateCoset q := by
  ext x
  constructor
  · intro hx
    have hxS := (L.mem_intermediateSubgroup_iff S x).1 hx
    refine Set.mem_iUnion₂.mpr ⟨
      L.extensionQuotientMk x, hxS, ?_⟩
    exact (mem_intermediateCoset_iff L _ x).2 rfl
  · intro hx
    rcases Set.mem_iUnion₂.mp hx with ⟨q, hqS, hxq⟩
    apply (L.mem_intermediateSubgroup_iff S x).2
    rw [(mem_intermediateCoset_iff L q x).1 hxq]
    exact hqS

private theorem representativeIntermediateCoset_isClosed
    (L : FiniteGaloisSubextension K) (q : L.extensionQuotient) :
    IsClosed (representativeIntermediateCoset L q) := by
  exact isClosedMap_mul_right
    (Quotient.out (L.extensionQuotientMulEquiv q)) _
    (extensionSubgroup_isClosed K L.field L.below)

theorem intermediateCoset_isClosed (L : FiniteGaloisSubextension K)
    (q : L.extensionQuotient) : IsClosed (L.intermediateCoset q) := by
  rw [intermediateCoset_eq_representativeIntermediateCoset]
  exact representativeIntermediateCoset_isClosed L q

theorem intermediateSubgroup_isClosed (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient) :
    IsClosed (L.intermediateSubgroup S : Set K.toSubgroup) := by
  let : Finite L.extensionQuotient := L.finite
  rw [intermediateSubgroup_eq_iUnion_cosets]
  have hfinite : (S : Set L.extensionQuotient).Finite := Set.toFinite _
  exact hfinite.isClosed_biUnion fun q _ => intermediateCoset_isClosed L q

def intermediateField (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient) : ClosedSubgroup G where
  toSubgroup := (L.intermediateSubgroup S).map K.toSubgroup.subtype
  isClosed' := by
    change IsClosed
      ((fun x : K.toSubgroup => (x : G)) ''
        (L.intermediateSubgroup S : Set K.toSubgroup))
    exact K.isClosed'.isClosedMap_subtype_val _
      (intermediateSubgroup_isClosed L S)

theorem intermediateField_le_base (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient) :
    (L.intermediateField S).toSubgroup ≤ K.toSubgroup := by
  rintro _ ⟨m, hm, rfl⟩
  exact m.property

theorem extensionSubgroup_intermediateField_eq
    (L : FiniteGaloisSubextension K) (S : Subgroup L.extensionQuotient) :
    extensionSubgroup K (L.intermediateField S)
        (L.intermediateField_le_base S) =
      L.intermediateSubgroup S := by
  ext x
  simp [extensionSubgroup, intermediateField]
  rw [Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hyx : y = x := Subtype.ext hxy
    simpa [hyx] using hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem field_le_intermediateField (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient) :
    L.field.toSubgroup ≤ (L.intermediateField S).toSubgroup := by
  intro x hx
  let xK : K.toSubgroup := ⟨x, L.below hx⟩
  have hxH : xK ∈ extensionSubgroup K L.field L.below :=
    (mem_extensionSubgroup_iff K L.field L.below xK).2 hx
  have hxP : xK ∈ L.intermediateSubgroup S :=
    L.extensionSubgroup_le_intermediateSubgroup S hxH
  exact ⟨xK, hxP, rfl⟩

theorem extensionSubgroup_over_intermediate_eq_comap
    (L : FiniteGaloisSubextension K) (S : Subgroup L.extensionQuotient) :
    extensionSubgroup (L.intermediateField S) L.field
        (L.field_le_intermediateField S) =
      (extensionSubgroup K L.field L.below).comap
        (Subgroup.inclusion (L.intermediateField_le_base S)) := by
  ext x
  rw [mem_extensionSubgroup_iff, Subgroup.mem_comap,
    mem_extensionSubgroup_iff]
  rfl

theorem extensionSubgroup_over_intermediate_normal
    (L : FiniteGaloisSubextension K) (S : Subgroup L.extensionQuotient) :
    (extensionSubgroup (L.intermediateField S) L.field
      (L.field_le_intermediateField S)).Normal := by
  rw [extensionSubgroup_over_intermediate_eq_comap]
  infer_instance

instance extensionSubgroup_over_intermediate_normalInstance
    (L : FiniteGaloisSubextension K) (S : Subgroup L.extensionQuotient) :
    (extensionSubgroup (L.intermediateField S) L.field
      (L.field_le_intermediateField S)).Normal :=
  L.extensionSubgroup_over_intermediate_normal S

theorem extension_over_intermediate_finite
    (L : FiniteGaloisSubextension K) (S : Subgroup L.extensionQuotient) :
    Finite ((L.intermediateField S).toSubgroup ⧸
      extensionSubgroup (L.intermediateField S) L.field
        (L.field_le_intermediateField S)) := by
  let : Finite (K.toSubgroup ⧸
      extensionSubgroup K L.field L.below) := L.finite
  exact FiniteGaloisSubextension.finite_extension_over_intermediate
    L.below (L.intermediateField_le_base S)
      (L.field_le_intermediateField S)

theorem intermediateField_finite
    (L : FiniteGaloisSubextension K) (S : Subgroup L.extensionQuotient) :
    Finite (K.toSubgroup ⧸ extensionSubgroup K (L.intermediateField S)
      (L.intermediateField_le_base S)) := by
  rw [extensionSubgroup_intermediateField_eq]
  let : (extensionSubgroup K L.field L.below).FiniteIndex :=
    @Subgroup.finiteIndex_of_finite_quotient K.toSubgroup _
      (extensionSubgroup K L.field L.below) L.finite
  let : (L.intermediateSubgroup S).FiniteIndex :=
    Subgroup.finiteIndex_of_le (L.extensionSubgroup_le_intermediateSubgroup S)
  exact Subgroup.finite_quotient_of_finiteIndex

def intermediateFiniteAbstractExtension
    (L : FiniteGaloisSubextension K) (S : Subgroup L.extensionQuotient) :
    DegreeData.FiniteAbstractExtension G where
  field := L.intermediateField S
  base := K
  below := L.intermediateField_le_base S
  finiteQuotient := L.intermediateField_finite S

omit [IsTopologicalGroup G] in

theorem intermediateSubgroup_normal
    (L : FiniteGaloisSubextension K) (S : Subgroup L.extensionQuotient)
    (hS : S.Normal) : (L.intermediateSubgroup S).Normal := by
  let : S.Normal := hS
  exact hS.comap L.extensionQuotientMk

theorem intermediateField_normal
    (L : FiniteGaloisSubextension K) (S : Subgroup L.extensionQuotient)
    (hS : S.Normal) :
    (extensionSubgroup K (L.intermediateField S)
      (L.intermediateField_le_base S)).Normal := by
  rw [extensionSubgroup_intermediateField_eq]
  exact L.intermediateSubgroup_normal S hS

def lowerFiniteGalois (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient) :
    FiniteGaloisSubextension (L.intermediateField S) where
  field := L.field
  below := L.field_le_intermediateField S
  normal := L.extensionSubgroup_over_intermediate_normal S
  finite := L.extension_over_intermediate_finite S

def intermediateFiniteGalois (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient) (hS : S.Normal) :
    FiniteGaloisSubextension K where
  field := L.intermediateField S
  below := L.intermediateField_le_base S
  normal := L.intermediateField_normal S hS
  finite := L.intermediateField_finite S

def lowerRestrictionHom (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient) :
    (L.intermediateField S).toSubgroup →* S :=
  (L.extensionQuotientMk.comp
      (Subgroup.inclusion (L.intermediateField_le_base S))).codRestrict S
    (by
      intro m
      apply (L.mem_intermediateSubgroup_iff S _).1
      rw [← extensionSubgroup_intermediateField_eq L S]
      exact
        (mem_extensionSubgroup_iff K (L.intermediateField S)
          (L.intermediateField_le_base S)
          (Subgroup.inclusion (L.intermediateField_le_base S) m)).2
          m.property)

@[simp]
theorem lowerRestrictionHom_apply_coe (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient)
    (m : (L.intermediateField S).toSubgroup) :
    ((L.lowerRestrictionHom S m : S) : L.extensionQuotient) =
      L.extensionQuotientMk
        (Subgroup.inclusion (L.intermediateField_le_base S) m) :=
  rfl

theorem lowerRestrictionHom_surjective (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient) :
    Function.Surjective (L.lowerRestrictionHom S) := by
  intro s
  rcases L.extensionQuotientMk_surjective s.1 with ⟨k, hk⟩
  have hkP : k ∈ L.intermediateSubgroup S := by
    apply (L.mem_intermediateSubgroup_iff S k).2
    rw [hk]
    exact s.property
  let m : (L.intermediateField S).toSubgroup :=
    ⟨k.1, ⟨k, hkP, rfl⟩⟩
  refine ⟨m, ?_⟩
  apply Subtype.ext
  rw [lowerRestrictionHom_apply_coe]
  change L.extensionQuotientMk k = s
  exact hk

theorem lowerRestrictionHom_ker (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient) :
    MonoidHom.ker (L.lowerRestrictionHom S) =
      extensionSubgroup (L.intermediateField S) L.field
        (L.field_le_intermediateField S) := by
  ext m
  rw [MonoidHom.mem_ker, mem_extensionSubgroup_iff]
  constructor
  · intro hm
    let mK : K.toSubgroup :=
      ⟨m.1, L.intermediateField_le_base S m.property⟩
    have hq :
        ((L.lowerRestrictionHom S m : S) : L.extensionQuotient) = 1 :=
      congrArg Subtype.val hm
    rw [lowerRestrictionHom_apply_coe] at hq
    have hH : mK ∈ extensionSubgroup K L.field L.below :=
      (L.extensionQuotientMk_eq_one_iff mK).1 hq
    exact (mem_extensionSubgroup_iff K L.field L.below
      mK).1 hH
  · intro hm
    let mK : K.toSubgroup :=
      ⟨m.1, L.intermediateField_le_base S m.property⟩
    have hH : mK ∈ extensionSubgroup K L.field L.below :=
      (mem_extensionSubgroup_iff K L.field L.below mK).2 hm
    have hq : L.extensionQuotientMk mK = 1 :=
      (L.extensionQuotientMk_eq_one_iff mK).2 hH
    apply Subtype.ext
    rw [lowerRestrictionHom_apply_coe]
    exact hq

noncomputable def lowerQuotientEquiv (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient) :
    (L.lowerFiniteGalois S).extensionQuotient ≃* S := by
  letI : (extensionSubgroup (L.intermediateField S) L.field
      (L.field_le_intermediateField S)).Normal :=
    L.extensionSubgroup_over_intermediate_normal S
  exact (L.lowerFiniteGalois S).extensionQuotientMulEquiv.trans
    ((QuotientGroup.quotientMulEquivOfEq
        (L.lowerRestrictionHom_ker S).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective
        (L.lowerRestrictionHom S) (L.lowerRestrictionHom_surjective S)))

@[simp]
theorem lowerQuotientEquiv_mk (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient)
    (m : (L.intermediateField S).toSubgroup) :
    L.lowerQuotientEquiv S
        ((L.lowerFiniteGalois S).extensionQuotientMk m) =
      L.lowerRestrictionHom S m := by
  let : (extensionSubgroup (L.intermediateField S) L.field
      (L.field_le_intermediateField S)).Normal :=
    L.extensionSubgroup_over_intermediate_normal S
  change
    ((QuotientGroup.quotientMulEquivOfEq
        (L.lowerRestrictionHom_ker S).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective
        (L.lowerRestrictionHom S) (L.lowerRestrictionHom_surjective S)))
      (QuotientGroup.mk m) = L.lowerRestrictionHom S m
  rfl

@[simp]
theorem lowerQuotientEquiv_mk_coe (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient)
    (m : (L.intermediateField S).toSubgroup) :
    ((L.lowerQuotientEquiv S
        ((L.lowerFiniteGalois S).extensionQuotientMk m) : S) :
          L.extensionQuotient) =
      L.extensionQuotientMk
        ⟨m.1, L.intermediateField_le_base S m.property⟩ := by
  rw [lowerQuotientEquiv_mk, lowerRestrictionHom_apply_coe]
  apply congrArg L.extensionQuotientMk
  exact Subtype.ext (by rfl)

omit [IsTopologicalGroup G] in

theorem intermediateSubgroup_map_quotient_eq
    (L : FiniteGaloisSubextension K) (S : Subgroup L.extensionQuotient) :
    (L.intermediateSubgroup S).map L.extensionQuotientMk = S := by
  exact Subgroup.map_comap_eq_self_of_surjective
    L.extensionQuotientMk_surjective S

instance intermediateSubgroup_normalInstance
    (L : FiniteGaloisSubextension K) (S : Subgroup L.extensionQuotient)
    [hS : S.Normal] : (L.intermediateSubgroup S).Normal :=
  L.intermediateSubgroup_normal S hS

instance intermediateField_normalInstance
    (L : FiniteGaloisSubextension K) (S : Subgroup L.extensionQuotient)
    [hS : S.Normal] :
    (extensionSubgroup K (L.intermediateField S)
      (L.intermediateField_le_base S)).Normal :=
  L.intermediateField_normal S hS

def upperQuotient (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient) : Type _ :=
  L.extensionQuotient ⧸ S

instance upperQuotient_groupInstance (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient) [S.Normal] :
    Group (L.upperQuotient S) := by
  change Group (L.extensionQuotient ⧸ S)
  infer_instance

def upperQuotientMulEquiv (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient) [S.Normal] :
    L.upperQuotient S ≃* (L.extensionQuotient ⧸ S) :=
  MulEquiv.refl _

def upperQuotientMk (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient) [S.Normal] :
    L.extensionQuotient →* L.upperQuotient S :=
  QuotientGroup.mk' S

omit [IsTopologicalGroup G] in

@[simp]
theorem upperQuotientMk_apply (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient) [S.Normal]
    (q : L.extensionQuotient) :
    L.upperQuotientMulEquiv S (L.upperQuotientMk S q) =
      (QuotientGroup.mk q : L.extensionQuotient ⧸ S) :=
  rfl

noncomputable def upperQuotientEquiv (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient) [S.Normal] :
    L.upperQuotient S ≃*
      (L.intermediateFiniteGalois S inferInstance).extensionQuotient := by
  let H := extensionSubgroup K L.field L.below
  let P := L.intermediateSubgroup S
  let π : K.toSubgroup →* L.extensionQuotient := L.extensionQuotientMk
  have hHP : H ≤ P := L.extensionSubgroup_le_intermediateSubgroup S
  have hmap : P.map π = S := L.intermediateSubgroup_map_quotient_eq S
  have hupper : extensionSubgroup K (L.intermediateField S)
      (L.intermediateField_le_base S) = P :=
    L.extensionSubgroup_intermediateField_eq S
  letI : H.Normal := L.normal
  letI : P.Normal := L.intermediateSubgroup_normal S inferInstance
  letI : (P.map π).Normal := by rw [hmap]; infer_instance
  exact (L.upperQuotientMulEquiv S).trans
    ((QuotientGroup.quotientMulEquivOfEq hmap.symm).trans
      ((QuotientGroup.quotientQuotientEquivQuotient H P hHP).trans
        ((QuotientGroup.quotientMulEquivOfEq hupper.symm).trans
          (L.intermediateFiniteGalois S inferInstance).extensionQuotientMulEquiv.symm)))

@[simp]
theorem upperQuotientEquiv_mk_mk (L : FiniteGaloisSubextension K)
    (S : Subgroup L.extensionQuotient) [S.Normal] (k : K.toSubgroup) :
    L.upperQuotientEquiv S
        (L.upperQuotientMk S (L.extensionQuotientMk k)) =
      (L.intermediateFiniteGalois S inferInstance).extensionQuotientMk k := by
  let H := extensionSubgroup K L.field L.below
  let P := L.intermediateSubgroup S
  let π : K.toSubgroup →* L.extensionQuotient := L.extensionQuotientMk
  have hHP : H ≤ P := L.extensionSubgroup_le_intermediateSubgroup S
  have hmap : P.map π = S := L.intermediateSubgroup_map_quotient_eq S
  have hupper : extensionSubgroup K (L.intermediateField S)
      (L.intermediateField_le_base S) = P :=
    L.extensionSubgroup_intermediateField_eq S
  let : H.Normal := L.normal
  let : P.Normal := L.intermediateSubgroup_normal S inferInstance
  let : (P.map π).Normal := by rw [hmap]; infer_instance
  change
    (L.intermediateFiniteGalois S
        inferInstance).extensionQuotientMulEquiv.symm
      ((QuotientGroup.quotientMulEquivOfEq hupper.symm)
        ((QuotientGroup.quotientQuotientEquivQuotient H P hHP)
          ((QuotientGroup.quotientMulEquivOfEq hmap.symm)
            (QuotientGroup.mk (L.extensionQuotientMk k))))) =
      (L.intermediateFiniteGalois S inferInstance).extensionQuotientMk k
  apply
    (L.intermediateFiniteGalois S inferInstance).extensionQuotientMulEquiv.injective
  refine ((L.intermediateFiniteGalois S
    inferInstance).extensionQuotientMulEquiv.apply_symm_apply _).trans ?_
  refine Eq.trans ?_
    ((L.intermediateFiniteGalois S inferInstance).extensionQuotientMk_apply k).symm
  have hmk :
      L.extensionQuotientMk k =
        (QuotientGroup.mk k : K.toSubgroup ⧸ H) := by
    change L.extensionQuotientMulEquiv (L.extensionQuotientMk k) =
      (QuotientGroup.mk k : K.toSubgroup ⧸ H)
    exact L.extensionQuotientMk_apply k
  have hthird :
      (QuotientGroup.quotientQuotientEquivQuotient H P hHP)
          ((QuotientGroup.mk
            (QuotientGroup.mk k : K.toSubgroup ⧸ H)) :
              (K.toSubgroup ⧸ H) ⧸
                P.map (QuotientGroup.mk' H)) =
        (QuotientGroup.mk k : K.toSubgroup ⧸ P) := by
    exact
      QuotientGroup.quotientQuotientEquivQuotientAux_mk_mk H P hHP k
  calc
    _ =
        (QuotientGroup.quotientMulEquivOfEq hupper.symm)
          ((QuotientGroup.quotientQuotientEquivQuotient H P hHP)
            (QuotientGroup.mk (L.extensionQuotientMk k))) :=
      congrArg
        (fun q => (QuotientGroup.quotientMulEquivOfEq hupper.symm)
          ((QuotientGroup.quotientQuotientEquivQuotient H P hHP) q))
        (QuotientGroup.quotientMulEquivOfEq_mk hmap.symm (L.extensionQuotientMk k))
    _ =
        (QuotientGroup.quotientMulEquivOfEq hupper.symm)
          ((QuotientGroup.quotientQuotientEquivQuotient H P hHP)
            (QuotientGroup.mk (QuotientGroup.mk k : K.toSubgroup ⧸ H))) :=
      congrArg
        (fun q : K.toSubgroup ⧸ H =>
          (QuotientGroup.quotientMulEquivOfEq hupper.symm)
            ((QuotientGroup.quotientQuotientEquivQuotient H P hHP)
              (QuotientGroup.mk q))) hmk
    _ =
        (QuotientGroup.quotientMulEquivOfEq hupper.symm)
          (QuotientGroup.mk k : K.toSubgroup ⧸ P) :=
      congrArg (QuotientGroup.quotientMulEquivOfEq hupper.symm) hthird
    _ = _ := QuotientGroup.quotientMulEquivOfEq_mk hupper.symm k

end FiniteGaloisSubextension

end
end ClassFormation
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.Basic
section
universe u v w x

namespace LocalFieldTheory.DiscreteValuationField

open ValuationTheory.DiscreteValuationField

structure LocalField (K : Type u) [Field K] extends CompleteDVF.{u, v} K where

  [residueFinite : Finite toCompleteDVF.residueField]

noncomputable instance instanceBasic1ResidueFinite :
    CatalanProofSupport.instanceType (@LocalField.residueFinite) := @LocalField.residueFinite


namespace LocalField

variable {K : Type u} [Field K]

abbrev residueField (F : LocalField.{u, v} K) : Type u :=
  F.toCompleteDVF.residueField

abbrev valuationSubring (F : LocalField.{u, v} K) : Type u :=
  F.toCompleteDVF.valuationSubring

noncomputable abbrev maximalIdeal (F : LocalField.{u, v} K) : Ideal F.valuationSubring :=
  F.toCompleteDVF.maximalIdeal

noncomputable abbrev residueMap (F : LocalField.{u, v} K) :
    RingHom F.valuationSubring F.residueField :=
  F.toCompleteDVF.residueMap

theorem valuationSubring_isDiscreteValuationRing
    (F : LocalField.{u, v} K) :
    IsDiscreteValuationRing F.valuationSubring := by
  change IsDiscreteValuationRing F.toCompleteDVF.valuationSubring
  exact F.toCompleteDVF.valuationSubring_isDiscreteValuationRing

theorem henselianRing (F : LocalField.{u, v} K) :
    HenselianRing F.valuationSubring F.maximalIdeal :=
  F.toCompleteDVF.henselianRing

theorem exists_uniformizer (F : LocalField.{u, v} K) :
    ∃ pi : F.valuationSubring, F.toCompleteDVF.valuation.IsUniformizer (pi : K) :=
  F.toCompleteDVF.exists_uniformizer

noncomputable abbrev residueCharacteristic (F : LocalField.{u, v} K) : ℕ :=
  ringChar F.residueField

theorem residueCharacteristic_ne_zero (F : LocalField.{u, v} K) :
    F.residueCharacteristic ≠ 0 :=
  CharP.ringChar_ne_zero_of_finite F.residueField

theorem residueCharacteristic_prime (F : LocalField.{u, v} K) :
    Nat.Prime F.residueCharacteristic := by
  change Nat.Prime (ringChar F.toCompleteDVF.residueField)
  let : NoZeroDivisors F.toCompleteDVF.residueField :=
    GroupWithZero.noZeroDivisors
  exact CharP.prime_ringChar F.toCompleteDVF.residueField

instance residueField_charP_residueCharacteristic (F : LocalField.{u, v} K) :
    CharP F.residueField F.residueCharacteristic :=
  ringChar.charP (R := F.residueField)

instance residueCharacteristic.fact_prime (F : LocalField.{u, v} K) :
    Fact F.residueCharacteristic.Prime :=
  ⟨F.residueCharacteristic_prime⟩

theorem residueCharacteristic_natCast_residue_eq_zero
    (F : LocalField.{u, v} K) :
    F.residueMap (F.residueCharacteristic : F.valuationSubring) = 0 := by
  calc
    F.residueMap (F.residueCharacteristic : F.valuationSubring)
        = (F.residueCharacteristic : F.residueField) := by
          exact map_natCast F.residueMap F.residueCharacteristic
    _ = 0 := by
      exact ringChar.Nat.cast_ringChar (R := F.residueField)

theorem residueCharacteristic_natCast_mem_maximalIdeal
    (F : LocalField.{u, v} K) :
    (F.residueCharacteristic : F.valuationSubring) ∈ F.maximalIdeal :=
  (F.toCompleteDVF.residue_eq_zero_iff
    (F.residueCharacteristic : F.valuationSubring)).1
    F.residueCharacteristic_natCast_residue_eq_zero

theorem valuation_residueCharacteristic_natCast_lt_one
    (F : LocalField.{u, v} K) :
    F.toCompleteDVF.valuation
      ((F.residueCharacteristic : F.valuationSubring) : K) < 1 :=
  (F.toCompleteDVF.mem_maximalIdeal_iff
    (F.residueCharacteristic : F.valuationSubring)).1
    F.residueCharacteristic_natCast_mem_maximalIdeal

theorem valuation_natCast_residueCharacteristic_lt_one
    (F : LocalField.{u, v} K) :
    F.toCompleteDVF.valuation (F.residueCharacteristic : K) < 1 := by
  have hcast :
      ((F.residueCharacteristic : F.valuationSubring) : K) =
        (F.residueCharacteristic : K) := by
    exact map_natCast F.toCompleteDVF.valuation.valuationSubring.subtype
      F.residueCharacteristic
  rw [← hcast]
  exact F.valuation_residueCharacteristic_natCast_lt_one

theorem natCast_residueCharacteristic_ne_zero_of_charZero
    (F : LocalField.{u, v} K) [CharZero K] :
    (F.residueCharacteristic : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr F.residueCharacteristic_ne_zero

theorem intCast_mem_maximalIdeal_iff_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) (z : ℤ) :
    (z : F.valuationSubring) ∈ F.maximalIdeal ↔
      (F.residueCharacteristic : ℤ) ∣ z := by
  rw [← F.toCompleteDVF.residue_eq_zero_iff (z : F.valuationSubring)]
  rw [map_intCast]
  exact
    CharP.intCast_eq_zero_iff
      (R := F.residueField) F.residueCharacteristic z

theorem natCast_mem_maximalIdeal_iff_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) (n : ℕ) :
    (n : F.valuationSubring) ∈ F.maximalIdeal ↔
      F.residueCharacteristic ∣ n := by
  rw [← F.toCompleteDVF.residue_eq_zero_iff (n : F.valuationSubring)]
  rw [map_natCast]
  exact ringChar.spec (R := F.residueField) n

theorem valuationSubring_intCast_lt_one_iff_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) (z : ℤ) :
    F.toCompleteDVF.valuation ((z : F.valuationSubring) : K) < 1 ↔
      (F.residueCharacteristic : ℤ) ∣ z :=
  (F.toCompleteDVF.mem_maximalIdeal_iff
    (z : F.valuationSubring)).symm.trans
    (F.intCast_mem_maximalIdeal_iff_residueCharacteristic_dvd z)

theorem valuationSubring_natCast_lt_one_iff_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) (n : ℕ) :
    F.toCompleteDVF.valuation ((n : F.valuationSubring) : K) < 1 ↔
      F.residueCharacteristic ∣ n :=
  (F.toCompleteDVF.mem_maximalIdeal_iff
    (n : F.valuationSubring)).symm.trans
    (F.natCast_mem_maximalIdeal_iff_residueCharacteristic_dvd n)

theorem isUnit_intCast_iff_not_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) (z : ℤ) :
    IsUnit (z : F.valuationSubring) ↔
      ¬ (F.residueCharacteristic : ℤ) ∣ z := by
  rw [← F.toCompleteDVF.residue_ne_zero_iff_isUnit (z : F.valuationSubring)]
  rw [map_intCast]
  exact
    not_congr
      (CharP.intCast_eq_zero_iff
        (R := F.residueField) F.residueCharacteristic z)

theorem isUnit_natCast_iff_not_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsUnit (n : F.valuationSubring) ↔
      ¬ F.residueCharacteristic ∣ n := by
  rw [← F.toCompleteDVF.residue_ne_zero_iff_isUnit (n : F.valuationSubring)]
  rw [map_natCast]
  exact not_congr (ringChar.spec (R := F.residueField) n)

theorem valuationSubring_intCast_eq_one_of_not_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) {z : ℤ}
    (hz : ¬ (F.residueCharacteristic : ℤ) ∣ z) :
    F.toCompleteDVF.valuation ((z : F.valuationSubring) : K) = 1 := by
  have hle :
      F.toCompleteDVF.valuation ((z : F.valuationSubring) : K) ≤ 1 :=
    (F.toCompleteDVF.mem_valuationSubring_iff
      ((z : F.valuationSubring) : K)).1
      (z : F.valuationSubring).property
  have hnlt :
      ¬ F.toCompleteDVF.valuation ((z : F.valuationSubring) : K) < 1 := by
    intro hlt
    exact hz
      ((F.valuationSubring_intCast_lt_one_iff_residueCharacteristic_dvd z).1 hlt)
  exact le_antisymm hle (le_of_not_gt hnlt)

theorem valuationSubring_natCast_eq_one_of_not_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) {n : ℕ}
    (hn : ¬ F.residueCharacteristic ∣ n) :
    F.toCompleteDVF.valuation ((n : F.valuationSubring) : K) = 1 := by
  have hle :
      F.toCompleteDVF.valuation ((n : F.valuationSubring) : K) ≤ 1 :=
    (F.toCompleteDVF.mem_valuationSubring_iff
      ((n : F.valuationSubring) : K)).1
      (n : F.valuationSubring).property
  have hnlt :
      ¬ F.toCompleteDVF.valuation ((n : F.valuationSubring) : K) < 1 := by
    intro hlt
    exact hn
      ((F.valuationSubring_natCast_lt_one_iff_residueCharacteristic_dvd n).1 hlt)
  exact le_antisymm hle (le_of_not_gt hnlt)

theorem valuation_intCast_lt_one_iff_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) (z : ℤ) :
    F.toCompleteDVF.valuation (z : K) < 1 ↔
      (F.residueCharacteristic : ℤ) ∣ z := by
  have hcast :
      ((z : F.valuationSubring) : K) = (z : K) := by
    exact map_intCast F.toCompleteDVF.valuation.valuationSubring.subtype z
  rw [← hcast]
  exact F.valuationSubring_intCast_lt_one_iff_residueCharacteristic_dvd z

theorem valuation_natCast_lt_one_iff_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) (n : ℕ) :
    F.toCompleteDVF.valuation (n : K) < 1 ↔
      F.residueCharacteristic ∣ n := by
  have hcast :
      ((n : F.valuationSubring) : K) = (n : K) := by
    exact map_natCast F.toCompleteDVF.valuation.valuationSubring.subtype n
  rw [← hcast]
  exact F.valuationSubring_natCast_lt_one_iff_residueCharacteristic_dvd n

theorem valuation_intCast_eq_one_of_not_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) {z : ℤ}
    (hz : ¬ (F.residueCharacteristic : ℤ) ∣ z) :
    F.toCompleteDVF.valuation (z : K) = 1 := by
  have hcast :
      ((z : F.valuationSubring) : K) = (z : K) := by
    exact map_intCast F.toCompleteDVF.valuation.valuationSubring.subtype z
  rw [← hcast]
  exact F.valuationSubring_intCast_eq_one_of_not_residueCharacteristic_dvd hz

theorem valuation_natCast_eq_one_of_not_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) {n : ℕ}
    (hn : ¬ F.residueCharacteristic ∣ n) :
    F.toCompleteDVF.valuation (n : K) = 1 := by
  have hcast :
      ((n : F.valuationSubring) : K) = (n : K) := by
    exact map_natCast F.toCompleteDVF.valuation.valuationSubring.subtype n
  rw [← hcast]
  exact F.valuationSubring_natCast_eq_one_of_not_residueCharacteristic_dvd hn

theorem valuation_intCast_le_one (F : LocalField.{u, v} K) (z : ℤ) :
    F.toCompleteDVF.valuation (z : K) ≤ 1 := by
  have hmem :
      ((z : F.valuationSubring) : K) ∈
        F.toCompleteDVF.valuation.valuationSubring :=
    (z : F.valuationSubring).property
  have hcast :
      ((z : F.valuationSubring) : K) = (z : K) := by
    exact map_intCast F.toCompleteDVF.valuation.valuationSubring.subtype z
  rw [← hcast]
  exact
    (F.toCompleteDVF.mem_valuationSubring_iff
      ((z : F.valuationSubring) : K)).1 hmem

theorem valuation_natCast_le_one (F : LocalField.{u, v} K) (n : ℕ) :
    F.toCompleteDVF.valuation (n : K) ≤ 1 := by
  simpa using F.valuation_intCast_le_one (n : ℤ)

theorem valuation_ratCast_eq_intCast_of_not_residueCharacteristic_dvd_den
    (F : LocalField.{u, v} K) (q : ℚ)
    (hden : ¬ F.residueCharacteristic ∣ q.den) :
    F.toCompleteDVF.valuation (q : K) =
      F.toCompleteDVF.valuation (q.num : K) := by
  calc
    F.toCompleteDVF.valuation (q : K)
        = F.toCompleteDVF.valuation ((q.num : K) / (q.den : K)) := by
          rw [Rat.cast_def]
    _ = F.toCompleteDVF.valuation (q.num : K) /
        F.toCompleteDVF.valuation (q.den : K) := by
          exact F.toCompleteDVF.valuation.map_div (q.num : K) (q.den : K)
    _ = F.toCompleteDVF.valuation (q.num : K) / 1 := by
          rw [F.valuation_natCast_eq_one_of_not_residueCharacteristic_dvd hden]
    _ = F.toCompleteDVF.valuation (q.num : K) := by
          simp

theorem valuation_ratCast_le_one_of_not_residueCharacteristic_dvd_den
    (F : LocalField.{u, v} K) (q : ℚ)
    (hden : ¬ F.residueCharacteristic ∣ q.den) :
    F.toCompleteDVF.valuation (q : K) ≤ 1 := by
  rw [F.valuation_ratCast_eq_intCast_of_not_residueCharacteristic_dvd_den q hden]
  exact F.valuation_intCast_le_one q.num

theorem ratCast_mem_valuationSubring_of_not_residueCharacteristic_dvd_den
    (F : LocalField.{u, v} K) (q : ℚ)
    (hden : ¬ F.residueCharacteristic ∣ q.den) :
    (q : K) ∈ F.toCompleteDVF.valuation.valuationSubring :=
  (F.toCompleteDVF.mem_valuationSubring_iff (q : K)).2
    (F.valuation_ratCast_le_one_of_not_residueCharacteristic_dvd_den q hden)

theorem not_residueCharacteristic_dvd_rat_num_of_dvd_den
    (F : LocalField.{u, v} K) (q : ℚ)
    (hden : F.residueCharacteristic ∣ q.den) :
    ¬ (F.residueCharacteristic : ℤ) ∣ q.num := by
  intro hnum
  have hnumNat : F.residueCharacteristic ∣ q.num.natAbs :=
    (Int.natCast_dvd.mp hnum)
  have hp_one : F.residueCharacteristic = 1 :=
    Nat.eq_one_of_dvd_coprimes q.reduced hnumNat hden
  exact F.residueCharacteristic_prime.ne_one hp_one

theorem valuation_ratCast_le_one_iff_not_residueCharacteristic_dvd_den
    (F : LocalField.{u, v} K) [CharZero K] (q : ℚ) :
    F.toCompleteDVF.valuation (q : K) ≤ 1 ↔
      ¬ F.residueCharacteristic ∣ q.den := by
  constructor
  · intro hle hden
    have hnumNot :
        ¬ (F.residueCharacteristic : ℤ) ∣ q.num :=
      F.not_residueCharacteristic_dvd_rat_num_of_dvd_den q hden
    have hnumVal :
        F.toCompleteDVF.valuation (q.num : K) = 1 :=
      F.valuation_intCast_eq_one_of_not_residueCharacteristic_dvd hnumNot
    have hdenValLt :
        F.toCompleteDVF.valuation (q.den : K) < 1 :=
      (F.valuation_natCast_lt_one_iff_residueCharacteristic_dvd q.den).2 hden
    have hdenNe : (q.den : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr q.den_ne_zero
    have hdenValPos :
        0 < F.toCompleteDVF.valuation (q.den : K) :=
      F.toCompleteDVF.valuation.pos_iff.2 hdenNe
    have hqVal :
        F.toCompleteDVF.valuation (q : K) =
          F.toCompleteDVF.valuation (q.num : K) /
            F.toCompleteDVF.valuation (q.den : K) := by
      calc
        F.toCompleteDVF.valuation (q : K)
            = F.toCompleteDVF.valuation ((q.num : K) / (q.den : K)) := by
              rw [Rat.cast_def]
        _ = F.toCompleteDVF.valuation (q.num : K) /
            F.toCompleteDVF.valuation (q.den : K) := by
              exact F.toCompleteDVF.valuation.map_div (q.num : K) (q.den : K)
    have hgt : 1 < F.toCompleteDVF.valuation (q : K) := by
      rw [hqVal, hnumVal]
      simpa [one_div] using (one_lt_inv₀ hdenValPos).2 hdenValLt
    exact (not_lt_of_ge hle) hgt
  · exact F.valuation_ratCast_le_one_of_not_residueCharacteristic_dvd_den q

theorem ratCast_mem_valuationSubring_iff_not_residueCharacteristic_dvd_den
    (F : LocalField.{u, v} K) [CharZero K] (q : ℚ) :
    (q : K) ∈ F.toCompleteDVF.valuation.valuationSubring ↔
      ¬ F.residueCharacteristic ∣ q.den :=
  (F.toCompleteDVF.mem_valuationSubring_iff (q : K)).trans
    (F.valuation_ratCast_le_one_iff_not_residueCharacteristic_dvd_den q)

theorem valuation_ratCast_le_one_iff_padicValuation_le_one
    (F : LocalField.{u, v} K) [CharZero K] (q : ℚ) :
    F.toCompleteDVF.valuation (q : K) ≤ 1 ↔
      Rat.padicValuation F.residueCharacteristic q ≤ 1 :=
  (F.valuation_ratCast_le_one_iff_not_residueCharacteristic_dvd_den q).trans
    (Rat.padicValuation_le_one_iff
      (p := F.residueCharacteristic) (x := q)).symm

theorem ratCast_mem_valuationSubring_iff_padicValuation_le_one
    (F : LocalField.{u, v} K) [CharZero K] (q : ℚ) :
    (q : K) ∈ F.toCompleteDVF.valuation.valuationSubring ↔
      Rat.padicValuation F.residueCharacteristic q ≤ 1 :=
  (F.toCompleteDVF.mem_valuationSubring_iff (q : K)).trans
    (F.valuation_ratCast_le_one_iff_padicValuation_le_one q)

theorem ratCast_preimage_valuationSubring_eq_padicValuationSubring
    (F : LocalField.{u, v} K) [CharZero K] :
    F.toCompleteDVF.valuation.valuationSubring.comap (Rat.castHom K) =
      (Rat.padicValuation F.residueCharacteristic).valuationSubring := by
  ext q
  rw [ValuationSubring.mem_comap]
  simpa using F.ratCast_mem_valuationSubring_iff_padicValuation_le_one q

theorem ratCast_valuation_isEquiv_padicValuation
    (F : LocalField.{u, v} K) [CharZero K] :
    (F.toCompleteDVF.valuation.comap (Rat.castHom K)).IsEquiv
      (Rat.padicValuation F.residueCharacteristic) := by
  refine (Valuation.isEquiv_iff_valuationSubring
    (v₁ := F.toCompleteDVF.valuation.comap (Rat.castHom K))
    (v₂ := Rat.padicValuation F.residueCharacteristic)).2 ?_
  ext q
  change F.toCompleteDVF.valuation ((Rat.castHom K) q) ≤ 1 ↔
    Rat.padicValuation F.residueCharacteristic q ≤ 1
  simpa using F.valuation_ratCast_le_one_iff_padicValuation_le_one q

theorem residueField_charP_of_charP
    (F : LocalField.{u, v} K) (p : ℕ) [CharP K p] (hp : p ≠ 0) :
    CharP F.residueField p := by
  exact CharP.of_ringHom_of_ne_zero F.residueMap p hp

theorem residueCharacteristic_eq_of_charP
    (F : LocalField.{u, v} K) (p : ℕ) [CharP K p] (hp : p ≠ 0) :
    F.residueCharacteristic = p := by
  have : CharP F.residueField p :=
    F.residueField_charP_of_charP p hp
  exact ringChar.eq F.residueField p

theorem residueExtension_isAlgebraic_of_finite
    (F : LocalField.{u, v} K) {k : Type w} [Field k]
    [Algebra F.residueField k] [Finite k] :
    Algebra.IsAlgebraic F.residueField k := by
  let : Module.Finite F.residueField k :=
    Module.Finite.of_finite
  exact Algebra.IsAlgebraic.of_finite F.residueField k

theorem residueExtension_isSeparable_of_finite
    (F : LocalField.{u, v} K) {k : Type w} [Field k]
    [Algebra F.residueField k] [Finite k] :
    Algebra.IsSeparable F.residueField k := by
  let : Module.Finite F.residueField k :=
    Module.Finite.of_finite
  let : Algebra.IsAlgebraic F.residueField k :=
    Algebra.IsAlgebraic.of_finite F.residueField k
  infer_instance

theorem residueExtension_isSeparable
    (F : LocalField.{u, v} K) {L : Type w} [Field L]
    (E : LocalField.{w, x} L) [Algebra F.residueField E.residueField] :
    Algebra.IsSeparable F.residueField E.residueField :=
  F.residueExtension_isSeparable_of_finite (k := E.residueField)

end LocalField
end LocalFieldTheory.DiscreteValuationField
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.AbsoluteUnitsFixedField
section
namespace LocalClassFieldTheory

open RamificationTheory KummerTheory CyclicCohomology

noncomputable section

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]

abbrev galoisAmbientUnitsRep : Rep ℤ (Gal(Ω / K)) :=
  Rep.ofAlgebraAutOnUnits K Ω

def intermediateFieldUnitsToGaloisAmbient
    (E : IntermediateField K Ω) :
    Additive Eˣ →+ Additive Ωˣ :=
  MonoidHom.toAdditive (Units.map E.val.toRingHom)

@[simp]
theorem intermediateFieldUnitsToGaloisAmbient_apply
    (E : IntermediateField K Ω) (x : Eˣ) :
    intermediateFieldUnitsToGaloisAmbient K Ω E (Additive.ofMul x) =
      Additive.ofMul (Units.map E.val.toRingHom x) :=
  rfl

variable [IsGalois K Ω]

theorem mem_galoisAmbientUnits_fixed_iff
    (E : IntermediateField K Ω)
    (x : Additive Ωˣ) :
    x ∈ ambientFixedAddSubgroup (galoisAmbientUnitsRep K Ω)
        (closedFixingSubgroup K Ω E) ↔
      ((Additive.toMul x : Ωˣ) : Ω) ∈ E := by
  change
    (show galoisAmbientUnitsRep K Ω from x) ∈
        ambientFixedAddSubgroup (galoisAmbientUnitsRep K Ω)
          (closedFixingSubgroup K Ω E) ↔
      ((Additive.toMul x : Ωˣ) : Ω) ∈ E
  rw [mem_ambientFixedAddSubgroup_iff]
  constructor
  · intro hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup E,
      IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have hσclosed :
        σ ∈ (closedFixingSubgroup K Ω E).toSubgroup := by
      simpa only [closedFixingSubgroup] using hσ
    have hfixed := hx ⟨σ, hσclosed⟩
    have hρ :
        (Rep.ofAlgebraAutOnUnits K Ω).ρ σ x =
          Additive.ofMul
            (Units.mapEquiv σ.toMulEquiv (Additive.toMul x)) :=
      rfl
    rw [hρ] at hfixed
    have hval := congrArg
      (fun z : Additive Ωˣ ↦ ((Additive.toMul z : Ωˣ) : Ω)) hfixed
    convert hval using 1
    rfl
  · intro hx σ
    have hσE : σ.1 ∈ E.fixingSubgroup := by
      simpa only [closedFixingSubgroup] using σ.2
    have hρ :
        (Rep.ofAlgebraAutOnUnits K Ω).ρ
            (σ : Gal(Ω / K)) x =
          Additive.ofMul
            (Units.mapEquiv
              (σ : Gal(Ω / K)).toMulEquiv (Additive.toMul x)) :=
      rfl
    rw [hρ]
    apply Additive.ext
    rw [toMul_ofMul]
    apply Units.ext
    convert (IntermediateField.mem_fixingSubgroup_iff E σ.1).1 hσE _ hx using 1
    rfl

theorem intermediateFieldUnitsToGaloisAmbient_range
    (E : IntermediateField K Ω) :
    (intermediateFieldUnitsToGaloisAmbient K Ω E).range =
      ambientFixedAddSubgroup (galoisAmbientUnitsRep K Ω)
        (closedFixingSubgroup K Ω E) := by
  apply AddSubgroup.ext
  intro x
  constructor
  · rintro ⟨y, rfl⟩
    change
      (show galoisAmbientUnitsRep K Ω from
        intermediateFieldUnitsToGaloisAmbient K Ω E y) ∈
        ambientFixedAddSubgroup (galoisAmbientUnitsRep K Ω)
          (closedFixingSubgroup K Ω E)
    apply (mem_galoisAmbientUnits_fixed_iff K Ω E _).2
    rw [← ofMul_toMul y, intermediateFieldUnitsToGaloisAmbient_apply,
      toMul_ofMul, Units.coe_map]
    exact (Additive.toMul y : Eˣ).1.property
  · intro hx
    have hxE :
        ((Additive.toMul x : Ωˣ) : Ω) ∈ E :=
      (mem_galoisAmbientUnits_fixed_iff K Ω E x).1 hx
    let y₀ : E :=
      ⟨((Additive.toMul x : Ωˣ) : Ω), hxE⟩
    have hy₀ : y₀ ≠ 0 := by
      intro h
      have h' :
          ((Additive.toMul x : Ωˣ) : Ω) = 0 :=
        congrArg E.val h
      exact (Additive.toMul x : Ωˣ).ne_zero h'
    let y : Eˣ := Units.mk0 y₀ hy₀
    refine ⟨Additive.ofMul y, ?_⟩
    rw [intermediateFieldUnitsToGaloisAmbient_apply]
    apply Additive.ext
    rw [toMul_ofMul]
    apply Units.ext
    rw [Units.coe_map]
    rfl

def intermediateFieldUnitsEquivGaloisFixed
    (E : IntermediateField K Ω) :
    Additive Eˣ ≃+ ambientFixedAddSubgroup (galoisAmbientUnitsRep K Ω)
      (closedFixingSubgroup K Ω E) := by
  let eRange : Additive Eˣ ≃+
      (intermediateFieldUnitsToGaloisAmbient K Ω E).range :=
    AddMonoidHom.ofInjective (by
      intro x y hxy
      apply Additive.toMul.injective
      exact (Units.map_injective E.val.injective) (congrArg Additive.toMul hxy))
  exact eRange.trans
    (AddEquiv.addSubgroupCongr
      (intermediateFieldUnitsToGaloisAmbient_range K Ω E))

@[simp]
theorem intermediateFieldUnitsEquivGaloisFixed_coe
    (E : IntermediateField K Ω) (x : Additive Eˣ) :
    (intermediateFieldUnitsEquivGaloisFixed K Ω E x).1 =
        intermediateFieldUnitsToGaloisAmbient K Ω E x :=
  rfl

def embeddedFieldUnitsEquivGaloisFixed
    (L : Type) [Field L] [Algebra K L]
    (i : L →ₐ[K] Ω) :
    Additive Lˣ ≃+ ambientFixedAddSubgroup (galoisAmbientUnitsRep K Ω)
      (closedFixingSubgroup K Ω (AlgHom.fieldRange i)) :=
  (MulEquiv.toAdditive
    (Units.mapEquiv (AlgEquiv.ofInjectiveField i).toMulEquiv)).trans
      (intermediateFieldUnitsEquivGaloisFixed K Ω (AlgHom.fieldRange i))

@[simp]
theorem embeddedFieldUnitsEquivGaloisFixed_coe
    (L : Type) [Field L] [Algebra K L]
    (i : L →ₐ[K] Ω) (x : Lˣ) :
    (embeddedFieldUnitsEquivGaloisFixed K Ω L i (Additive.ofMul x)).1 =
      Additive.ofMul (Units.map i.toRingHom.toMonoidHom x) :=
  rfl

end
end LocalClassFieldTheory
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.ValuationSubringUnits.ValuationSubringUnitMap
section
noncomputable section

universe u v

namespace LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField

namespace CompleteDVF

variable {K : Type u} [Field K]

noncomputable def valuationSubringUnitsToFieldUnits
    (F : CompleteDVF.{u, v} K) : F.valuationSubringˣ →* Kˣ :=
  F.valuation.valuationSubring.unitGroup.subtype.comp
    F.valuation.valuationSubring.unitGroupMulEquiv.symm.toMonoidHom

@[simp] theorem coe_valuationSubringUnitsToFieldUnits_apply
    (F : CompleteDVF.{u, v} K) (a : F.valuationSubringˣ) :
    (((LocalFieldTheory.DiscreteValuationField.CompleteDVF.valuationSubringUnitsToFieldUnits F) a : Kˣ) : K) =
      (a : F.valuationSubring) := by
  change
    ((F.valuation.valuationSubring.unitGroupMulEquiv.symm a : Kˣ) : K) =
      (a : K)
  exact ValuationSubring.coe_unitGroupMulEquiv_symm_apply
    (A := F.valuation.valuationSubring) (K := K) a

theorem valuationSubringUnitsToFieldUnits_mem_unitGroup
    (F : CompleteDVF.{u, v} K) (a : F.valuationSubringˣ) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.valuationSubringUnitsToFieldUnits F) a ∈
      F.valuation.valuationSubring.unitGroup := by
  change
    ((F.valuation.valuationSubring.unitGroupMulEquiv.symm a :
      F.valuation.valuationSubring.unitGroup) : Kˣ) ∈
      F.valuation.valuationSubring.unitGroup
  exact (F.valuation.valuationSubring.unitGroupMulEquiv.symm a).2

end CompleteDVF
end LocalFieldTheory.DiscreteValuationField

end
end


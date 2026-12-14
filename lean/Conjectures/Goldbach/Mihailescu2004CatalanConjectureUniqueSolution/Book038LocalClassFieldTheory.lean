import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book034AbstractClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book035LocalField
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book036LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book037LocalClassFieldTheory

-- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.MainMultiplicativity.FiniteStageCorrections
section
universe u

namespace ClassFormation

open KummerTheory
open CyclicCohomology

noncomputable section

open CategoryTheory

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace DegreeData

theorem frobeniusPowerSum_alternating_mem_infiniteUnitAddSubgroup
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (φ σ₁ σ₂ : D.FrobeniusElements
      (K.toFiniteResidueAbstractField D) L hLK)
    (π₁ : ambientFixedAddSubgroup A
      (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK σ₁))
    (π₃ : ambientFixedAddSubgroup A
      (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK
        (σ₁ * σ₂)))
    (π₄ : ambientFixedAddSubgroup A
      (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK
        (D.frobeniusActionConjugate (K.toFiniteResidueAbstractField D)
          L hLK φ σ₂
          (D.frobeniusExponent (K.toFiniteResidueAbstractField D)
            L hLK σ₁))))
    (hπ₁ :
      let KR := K.toFiniteResidueAbstractField D
      let Sigma1 : FiniteAbstractField G :=
        ⟨D.frobeniusFixedField KR L hLK σ₁,
          D.frobeniusFixedField_absoluteFinite K L hLK σ₁⟩
      v.IsPrimeElement Sigma1 π₁)
    (hπ₃ :
      let KR := K.toFiniteResidueAbstractField D
      let Sigma3 : FiniteAbstractField G :=
        ⟨D.frobeniusFixedField KR L hLK (σ₁ * σ₂),
          D.frobeniusFixedField_absoluteFinite K L hLK (σ₁ * σ₂)⟩
      v.IsPrimeElement Sigma3 π₃)
    (hπ₄ :
      let KR := K.toFiniteResidueAbstractField D
      let σ₄ := D.frobeniusActionConjugate KR L hLK φ σ₂
        (D.frobeniusExponent KR L hLK σ₁)
      let Sigma4 : FiniteAbstractField G :=
        ⟨D.frobeniusFixedField KR L hLK σ₄,
          D.frobeniusFixedField_absoluteFinite K L hLK σ₄⟩
      v.IsPrimeElement Sigma4 π₄) :
    let KR := K.toFiniteResidueAbstractField D
    let σ₃ := σ₁ * σ₂
    let σ₄ := D.frobeniusActionConjugate KR L hLK φ σ₂
      (D.frobeniusExponent KR L hLK σ₁)
    let p₁ := fixedFieldInclusion A
      (D.frobeniusFixedField KR L hLK σ₁)
      (D.maximalUnramifiedField L)
      (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₁) π₁
    let p₃ := fixedFieldInclusion A
      (D.frobeniusFixedField KR L hLK σ₃)
      (D.maximalUnramifiedField L)
      (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₃) π₃
    let p₄ := fixedFieldInclusion A
      (D.frobeniusFixedField KR L hLK σ₄)
      (D.maximalUnramifiedField L)
      (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₄) π₄
    let u := D.frobeniusPowerSum A KR.field L hLK φ.1
        (D.frobeniusExponent KR L hLK σ₄) p₄ +
      D.frobeniusPowerSum A KR.field L hLK φ.1
        (D.frobeniusExponent KR L hLK σ₁) p₁ -
      D.frobeniusPowerSum A KR.field L hLK φ.1
        (D.frobeniusExponent KR L hLK σ₃) p₃
    u ∈ v.infiniteUnitAddSubgroup (D.maximalUnramifiedField L) K
      (D.maximalUnramifiedField_le_of_le hLK) := by
  dsimp only
  let KR := K.toFiniteResidueAbstractField D
  let hLnormalKR : (extensionSubgroup KR.field L hLK).Normal := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLnormal
  let hLfiniteKR : Finite
      (KR.field.toSubgroup ⧸ extensionSubgroup KR.field L hLK) := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLfinite
  let σ₃ := σ₁ * σ₂
  let σ₄ := D.frobeniusActionConjugate KR L hLK φ σ₂
    (D.frobeniusExponent KR L hLK σ₁)
  let p₁ := fixedFieldInclusion A
    (D.frobeniusFixedField KR L hLK σ₁)
    (D.maximalUnramifiedField L)
    (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₁) π₁
  let p₃ := fixedFieldInclusion A
    (D.frobeniusFixedField KR L hLK σ₃)
    (D.maximalUnramifiedField L)
    (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₃) π₃
  let p₄ := fixedFieldInclusion A
    (D.frobeniusFixedField KR L hLK σ₄)
    (D.maximalUnramifiedField L)
    (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₄) π₄
  let n₁ := D.frobeniusExponent KR L hLK σ₁
  let n₃ := D.frobeniusExponent KR L hLK σ₃
  let n₄ := D.frobeniusExponent KR L hLK σ₄
  let U := v.infiniteUnitAddSubgroup (D.maximalUnramifiedField L) K
    (D.maximalUnramifiedField_le_of_le hLK)
  have h₄₃ : p₄ - p₃ ∈ U := by
    exact D.frobeniusPrimeDifference_mem_infiniteUnitAddSubgroup
      A v K L hLK σ₄ σ₃ π₄ π₃ hπ₄ hπ₃
  have h₁₃ : p₁ - p₃ ∈ U := by
    exact D.frobeniusPrimeDifference_mem_infiniteUnitAddSubgroup
      A v K L hLK σ₁ σ₃ π₁ π₃ hπ₁ hπ₃
  have h₃action : p₃ - D.frobeniusQuotientAction A KR.field L hLK
      (φ.1 ^ n₄) p₃ ∈ U := by
    exact D.frobeniusPrime_actionDifference_mem_infiniteUnitAddSubgroup
      A v K L hLK σ₃ π₃ hπ₃ (φ.1 ^ n₄)
  have h₁shift : p₁ - D.frobeniusQuotientAction A KR.field L hLK
      (φ.1 ^ n₄) p₃ ∈ U := by
    have heq : p₁ - D.frobeniusQuotientAction A KR.field L hLK
        (φ.1 ^ n₄) p₃ = (p₁ - p₃) +
          (p₃ - D.frobeniusQuotientAction A KR.field L hLK
            (φ.1 ^ n₄) p₃) := by
      abel
    rw [heq]
    exact U.add_mem h₁₃ h₃action
  have hn₃ : n₃ = n₄ + n₁ := by
    simp [n₁, n₃, n₄, σ₃, σ₄, Nat.add_comm]
  let u := D.frobeniusPowerSum A KR.field L hLK φ.1 n₄ p₄ +
    D.frobeniusPowerSum A KR.field L hLK φ.1 n₁ p₁ -
    D.frobeniusPowerSum A KR.field L hLK φ.1 n₃ p₃
  have huEq : u =
      D.frobeniusPowerSum A KR.field L hLK φ.1 n₄ (p₄ - p₃) +
      D.frobeniusPowerSum A KR.field L hLK φ.1 n₁
        (p₁ - D.frobeniusQuotientAction A KR.field L hLK
          (φ.1 ^ n₄) p₃) := by
    dsimp [u]
    rw [D.frobeniusPowerSum_sub_universalNormDescent,
      D.frobeniusPowerSum_sub_universalNormDescent, hn₃,
      D.frobeniusPowerSum_add]
    abel
  have hsum₄₃ : D.frobeniusPowerSum A KR.field L hLK φ.1 n₄
      (p₄ - p₃) ∈ U :=
    v.frobeniusPowerSum_mem_infiniteUnit_universalNormDescent
      K L hLK φ.1 n₄ (p₄ - p₃) h₄₃
  have hsum₁ : D.frobeniusPowerSum A KR.field L hLK φ.1 n₁
      (p₁ - D.frobeniusQuotientAction A KR.field L hLK
        (φ.1 ^ n₄) p₃) ∈ U :=
    v.frobeniusPowerSum_mem_infiniteUnit_universalNormDescent
      K L hLK φ.1 n₁ _ h₁shift
  rw [show D.frobeniusPowerSum A KR.field L hLK φ.1 n₄ p₄ +
      D.frobeniusPowerSum A KR.field L hLK φ.1 n₁ p₁ -
      D.frobeniusPowerSum A KR.field L hLK φ.1 n₃ p₃ = u from rfl,
    huEq]
  exact U.add_mem hsum₄₃ hsum₁

theorem frobeniusCorrectionTerms_mem_infiniteUnitAddSubgroup
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (φ σ₁ σ₂ : D.FrobeniusElements
      (K.toFiniteResidueAbstractField D) L hLK)
    (π₁ : ambientFixedAddSubgroup A
      (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK σ₁))
    (π₃ : ambientFixedAddSubgroup A
      (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK
        (σ₁ * σ₂)))
    (π₄ : ambientFixedAddSubgroup A
      (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK
        (D.frobeniusActionConjugate (K.toFiniteResidueAbstractField D)
          L hLK φ σ₂
          (D.frobeniusExponent (K.toFiniteResidueAbstractField D)
            L hLK σ₁))))
    (hπ₁ :
      let KR := K.toFiniteResidueAbstractField D
      let Sigma1 : FiniteAbstractField G :=
        ⟨D.frobeniusFixedField KR L hLK σ₁,
          D.frobeniusFixedField_absoluteFinite K L hLK σ₁⟩
      v.IsPrimeElement Sigma1 π₁)
    (hπ₃ :
      let KR := K.toFiniteResidueAbstractField D
      let Sigma3 : FiniteAbstractField G :=
        ⟨D.frobeniusFixedField KR L hLK (σ₁ * σ₂),
          D.frobeniusFixedField_absoluteFinite K L hLK (σ₁ * σ₂)⟩
      v.IsPrimeElement Sigma3 π₃)
    (hπ₄ :
      let KR := K.toFiniteResidueAbstractField D
      let σ₄ := D.frobeniusActionConjugate KR L hLK φ σ₂
        (D.frobeniusExponent KR L hLK σ₁)
      let Sigma4 : FiniteAbstractField G :=
        ⟨D.frobeniusFixedField KR L hLK σ₄,
          D.frobeniusFixedField_absoluteFinite K L hLK σ₄⟩
      v.IsPrimeElement Sigma4 π₄) :
    let KR := K.toFiniteResidueAbstractField D
    let σ₃ := σ₁ * σ₂
    let σ₄ := D.frobeniusActionConjugate KR L hLK φ σ₂
      (D.frobeniusExponent KR L hLK σ₁)
    let p₁ := fixedFieldInclusion A
      (D.frobeniusFixedField KR L hLK σ₁)
      (D.maximalUnramifiedField L)
      (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₁) π₁
    let p₃ := fixedFieldInclusion A
      (D.frobeniusFixedField KR L hLK σ₃)
      (D.maximalUnramifiedField L)
      (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₃) π₃
    let p₄ := fixedFieldInclusion A
      (D.frobeniusFixedField KR L hLK σ₄)
      (D.maximalUnramifiedField L)
      (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₄) π₄
    let τ₁ := D.frobeniusActionRemainder KR L hLK φ σ₁
    ∀ i : Fin 3,
      (![p₄ - p₃, p₁ - p₃,
          p₃ - D.frobeniusQuotientAction A KR.field L hLK τ₁ p₃] :
        Fin 3 → ambientFixedAddSubgroup A
          (D.maximalUnramifiedField L)) i ∈
        v.infiniteUnitAddSubgroup (D.maximalUnramifiedField L) K
      (D.maximalUnramifiedField_le_of_le hLK) := by
  dsimp only
  let KR := K.toFiniteResidueAbstractField D
  let hLnormalKR : (extensionSubgroup KR.field L hLK).Normal := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLnormal
  let hLfiniteKR : Finite
      (KR.field.toSubgroup ⧸ extensionSubgroup KR.field L hLK) := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLfinite
  let σ₃ := σ₁ * σ₂
  let σ₄ := D.frobeniusActionConjugate KR L hLK φ σ₂
    (D.frobeniusExponent KR L hLK σ₁)
  let p₁ := fixedFieldInclusion A
    (D.frobeniusFixedField KR L hLK σ₁)
    (D.maximalUnramifiedField L)
    (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₁) π₁
  let p₃ := fixedFieldInclusion A
    (D.frobeniusFixedField KR L hLK σ₃)
    (D.maximalUnramifiedField L)
    (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₃) π₃
  let p₄ := fixedFieldInclusion A
    (D.frobeniusFixedField KR L hLK σ₄)
    (D.maximalUnramifiedField L)
    (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₄) π₄
  let τ₁ := D.frobeniusActionRemainder KR L hLK φ σ₁
  have h₄₃ := D.frobeniusPrimeDifference_mem_infiniteUnitAddSubgroup
    A v K L hLK σ₄ σ₃ π₄ π₃ hπ₄ hπ₃
  have h₁₃ := D.frobeniusPrimeDifference_mem_infiniteUnitAddSubgroup
    A v K L hLK σ₁ σ₃ π₁ π₃ hπ₁ hπ₃
  have h₃action :=
    D.frobeniusPrime_actionDifference_mem_infiniteUnitAddSubgroup
      A v K L hLK σ₃ π₃ hπ₃ τ₁
  intro i
  fin_cases i
  · change p₄ - p₃ ∈ _
    exact h₄₃
  · change p₁ - p₃ ∈ _
    exact h₁₃
  · change p₃ - D.frobeniusQuotientAction A KR.field L hLK τ₁ p₃ ∈ _
    exact h₃action

end DegreeData

end

end ClassFormation
end


-- ValuedFieldTheory.Ramification.GaloisValuation.AbsoluteGalois.InfiniteGaloisCorrespondence
section
namespace RamificationTheory

open ValuationTheory

noncomputable section

universe u v w z

namespace Field
namespace absoluteGaloisGroup

open scoped Topology Pointwise
open CategoryTheory

private theorem quotientAction_ker_eq_normalCore
    {G : Type*} [Group G] (H : Subgroup G) :
    (MulAction.toPermHom G (G ⧸ H)).ker = H.normalCore := by
  ext g
  constructor
  · intro hg b
    have hq : g • (QuotientGroup.mk (b⁻¹) : G ⧸ H) =
        QuotientGroup.mk (b⁻¹) := by
      have := congrArg
        (fun e : Equiv.Perm (G ⧸ H) => e (QuotientGroup.mk (b⁻¹))) hg
      simpa using this
    have hmem : (g * b⁻¹)⁻¹ * b⁻¹ ∈ H := QuotientGroup.eq.1 hq
    have hinv := H.inv_mem hmem
    simpa [mul_assoc] using hinv
  · intro hg
    ext q
    refine Quotient.inductionOn q ?_
    intro b
    apply QuotientGroup.eq.2
    have hmem := hg (b⁻¹)
    have hinv := H.inv_mem hmem
    simpa [mul_assoc] using hinv

private theorem normalCore_finiteIndex_of_finite_quotient
    {G : Type*} [Group G] (H : Subgroup G) [Finite (G ⧸ H)] :
    H.normalCore.FiniteIndex := by
  rw [← quotientAction_ker_eq_normalCore H, Subgroup.finiteIndex_iff,
    Subgroup.index_ker]
  exact ne_of_gt Nat.card_pos

private theorem finiteDimensional_comap_algEquiv
    {F : Type u} {A : Type v} {B : Type w} [Field F] [Field A] [Field B]
    [Algebra F A] [Algebra F B]
    (e : A ≃ₐ[F] B) (E : IntermediateField F B)
    [FiniteDimensional F E] :
    FiniteDimensional F (E.comap e.toAlgHom) := by
  let Ecomap : IntermediateField F A := E.comap e.toAlgHom
  let eLin : Ecomap ≃ₗ[F] E :=
    { toFun := fun x => ⟨e x.1, x.2⟩
      invFun := fun x => ⟨e.symm x.1, by
        change e (e.symm x.1) ∈ E
        rw [e.apply_symm_apply]
        exact x.2⟩
      left_inv := by
        intro x
        ext
        exact e.symm_apply_apply x.1
      right_inv := by
        intro x
        ext
        exact e.apply_symm_apply x.1
      map_add' := by
        intro x y
        ext
        simp
      map_smul' := by
        intro a x
        ext
        simp }
  exact Module.Finite.equiv eLin.symm

theorem finiteDimensional_map_algEquiv
    {F : Type u} {A : Type v} {B : Type w} [Field F] [Field A] [Field B]
    [Algebra F A] [Algebra F B]
    (e : A ≃ₐ[F] B) (E : IntermediateField F A)
    [FiniteDimensional F E] :
    FiniteDimensional F (E.map e.toAlgHom) := by
  let Emap : IntermediateField F B := E.map e.toAlgHom
  let eLin : E ≃ₗ[F] Emap :=
    { toFun := fun x => ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun x => ⟨e.symm x.1, by
        rcases x.2 with ⟨y, hy, hxy⟩
        rw [← hxy]
        simpa using hy⟩
      left_inv := by
        intro x
        ext
        exact e.symm_apply_apply x.1
      right_inv := by
        intro x
        ext
        exact e.apply_symm_apply x.1
      map_add' := by
        intro x y
        ext
        simp
      map_smul' := by
        intro a x
        ext
        exact e.toLinearEquiv.map_smul a x.1 }
  exact Module.Finite.equiv eLin

def semilinearRingEquivPreimageIntermediateField
    {F : Type u} {F' : Type w} {Ω : Type v} {Ω' : Type z}
    [Field F] [Field F'] [Field Ω] [Field Ω']
    [Algebra F Ω] [Algebra F' Ω']
    (τ : F ≃+* F') (e : Ω ≃+* Ω')
    (he : ∀ x : F,
      e (algebraMap F Ω x) = algebraMap F' Ω' (τ x))
    (E : IntermediateField F' Ω') : IntermediateField F Ω := by
  refine
    { carrier := {x : Ω | e x ∈ E}
      zero_mem' := ?zeroClosure, one_mem' := ?oneClosure, add_mem' := ?addClosure, mul_mem' := ?mulClosure, inv_mem' := ?invClosure, algebraMap_mem' := ?algebraMapClosure }
  case zeroClosure =>
    simp
  case oneClosure =>
    simp
  case addClosure =>
    intro x y hx hy
    simpa using E.add_mem hx hy
  case mulClosure =>
    intro x y hx hy
    simpa using E.mul_mem hx hy
  case invClosure =>
    intro x hx
    simpa using E.inv_mem hx
  case algebraMapClosure =>
    intro x
    change e (algebraMap F Ω x) ∈ E
    rw [he x]
    exact E.algebraMap_mem (τ x)

@[simp]
theorem mem_semilinearRingEquivPreimageIntermediateField_iff
    {F : Type u} {F' : Type w} {Ω : Type v} {Ω' : Type z}
    [Field F] [Field F'] [Field Ω] [Field Ω']
    [Algebra F Ω] [Algebra F' Ω']
    (τ : F ≃+* F') (e : Ω ≃+* Ω')
    (he : ∀ x : F,
      e (algebraMap F Ω x) = algebraMap F' Ω' (τ x))
    (E : IntermediateField F' Ω') (x : Ω) :
    x ∈ semilinearRingEquivPreimageIntermediateField τ e he E ↔ e x ∈ E :=
  Iff.rfl

theorem semilinearRingEquivPreimageIntermediateField_symm_mem
    {F : Type u} {F' : Type w} {Ω : Type v} {Ω' : Type z}
    [Field F] [Field F'] [Field Ω] [Field Ω']
    [Algebra F Ω] [Algebra F' Ω']
    (τ : F ≃+* F') (e : Ω ≃+* Ω')
    (he : ∀ x : F,
      e (algebraMap F Ω x) = algebraMap F' Ω' (τ x))
    (E : IntermediateField F' Ω') {x : Ω'} (hx : x ∈ E) :
    e.symm x ∈ semilinearRingEquivPreimageIntermediateField τ e he E := by
  change e (e.symm x) ∈ E
  simpa using hx

theorem finiteDimensional_semilinearRingEquivPreimageIntermediateField
    {F : Type u} {F' : Type w} {Ω : Type v} {Ω' : Type z}
    [Field F] [Field F'] [Field Ω] [Field Ω']
    [Algebra F Ω] [Algebra F' Ω']
    (τ : F ≃+* F') (e : Ω ≃+* Ω')
    (he : ∀ x : F,
      e (algebraMap F Ω x) = algebraMap F' Ω' (τ x))
    (E : IntermediateField F' Ω') [FiniteDimensional F' E] :
    FiniteDimensional F
      (semilinearRingEquivPreimageIntermediateField τ e he E) := by
  let T := semilinearRingEquivPreimageIntermediateField τ e he E
  let f : E →ₛₗ[(τ.symm : F' →+* F)] T :=
    { toFun := fun x =>
        ⟨e.symm x.1,
          semilinearRingEquivPreimageIntermediateField_symm_mem
            τ e he E x.2⟩
      map_add' := by
        intro x y
        ext
        simp
      map_smul' := by
        intro a x
        ext
        simp only [Algebra.smul_def]
        change e.symm (algebraMap F' Ω' a * x.1) =
          algebraMap F Ω (τ.symm a) * e.symm x.1
        have hbase :
            e (algebraMap F Ω (τ.symm a)) =
              algebraMap F' Ω' a := by
          simpa using he (τ.symm a)
        apply e.injective
        calc
          e (e.symm (algebraMap F' Ω' a * x.1)) =
              algebraMap F' Ω' a * x.1 := by
                rw [e.apply_symm_apply]
          _ = e (algebraMap F Ω (τ.symm a)) * x.1 := by
                rw [hbase]
          _ = e (algebraMap F Ω (τ.symm a)) * e (e.symm x.1) := by
                rw [e.apply_symm_apply]
          _ = e (algebraMap F Ω (τ.symm a) * e.symm x.1) := by
                rw [map_mul] }
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨⟨e y.1, y.2⟩, ?_⟩
    ext
    exact e.symm_apply_apply y.1
  have hfgImage : Submodule.FG ((⊤ : Submodule F' E).map f) :=
    (Module.Finite.fg_top (R := F') (M := E)).map f
  have hmaptop : (⊤ : Submodule F' E).map f =
      (⊤ : Submodule F T) := by
    rw [Submodule.map_top, LinearMap.range_eq_top_of_surjective f hsurj]
  change Module.Finite F T
  exact Module.Finite.of_fg_top (by simpa [hmaptop] using hfgImage)

theorem semilinear_conjugation_continuous
    {F : Type u} {F' : Type w} {Ω : Type v} {Ω' : Type z}
    [Field F] [Field F'] [Field Ω] [Field Ω']
    [Algebra F Ω] [Algebra F' Ω']
    (τ : F ≃+* F') (e : Ω ≃+* Ω')
    (he : ∀ x : F,
      e (algebraMap F Ω x) = algebraMap F' Ω' (τ x))
    (φ : Gal(Ω / F) →* Gal(Ω' / F'))
    (hφ : ∀ g : Gal(Ω / F),
      (φ g).toRingEquiv =
        e.symm.trans (g.toRingEquiv.trans e)) :
    Continuous φ := by
  refine continuous_of_continuousAt_one φ ?_
  rw [ContinuousAt, MonoidHom.map_one, Filter.Tendsto]
  intro s hs
  rw [Filter.mem_map]
  rcases (krullTopology_mem_nhds_one_iff F' Ω' s).1 hs with
    ⟨E, hE, hEs⟩
  let Epre : IntermediateField F Ω :=
    semilinearRingEquivPreimageIntermediateField τ e he E
  have : FiniteDimensional F' E := hE
  have : FiniteDimensional F Epre :=
    finiteDimensional_semilinearRingEquivPreimageIntermediateField
      τ e he E
  refine (krullTopology_mem_nhds_one_iff F Ω (φ ⁻¹' s)).2 ?_
  refine ⟨Epre, inferInstance, ?_⟩
  intro σ hσ
  apply hEs
  change φ σ ∈ E.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hxpre : e.symm x ∈ Epre :=
    semilinearRingEquivPreimageIntermediateField_symm_mem
      τ e he E hx
  have hfix :=
    (IntermediateField.mem_fixingSubgroup_iff Epre σ).1 hσ
      (e.symm x) hxpre
  change (φ σ).toRingEquiv x = x
  rw [hφ σ]
  change e (σ (e.symm x)) = x
  rw [hfix, e.apply_symm_apply]

theorem algEquiv_autCongr_continuous
    {F : Type u} {A : Type v} {B : Type w} [Field F] [Field A] [Field B]
    [Algebra F A] [Algebra F B]
    (e : A ≃ₐ[F] B) :
    Continuous (AlgEquiv.autCongr e : Gal(A / F) → Gal(B / F)) := by
  refine continuous_of_continuousAt_one (AlgEquiv.autCongr e).toMonoidHom ?_
  rw [ContinuousAt, MonoidHom.map_one, Filter.Tendsto]
  intro s hs
  rw [Filter.mem_map]
  rcases (krullTopology_mem_nhds_one_iff F B s).1 hs with
    ⟨E, hE, hEs⟩
  let Ecomap : IntermediateField F A := E.comap e.toAlgHom
  have : FiniteDimensional F E := hE
  have : FiniteDimensional F Ecomap :=
    finiteDimensional_comap_algEquiv e E
  refine (krullTopology_mem_nhds_one_iff F A
    ((AlgEquiv.autCongr e) ⁻¹' s)).2 ?_
  refine ⟨Ecomap, inferInstance, ?_⟩
  intro σ hσ
  apply hEs
  change AlgEquiv.autCongr e σ ∈ E.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  change e (σ (e.symm x)) = x
  have hxEcomap : e.symm x ∈ Ecomap := by
    change e (e.symm x) ∈ E
    rw [e.apply_symm_apply]
    exact hx
  have hfix := (IntermediateField.mem_fixingSubgroup_iff Ecomap σ).1 hσ
    (e.symm x) hxEcomap
  rw [hfix]
  exact e.apply_symm_apply x

theorem algEquiv_autCongr_symm_continuous
    {F : Type u} {A : Type v} {B : Type w} [Field F] [Field A] [Field B]
    [Algebra F A] [Algebra F B]
    (e : A ≃ₐ[F] B) :
    Continuous ((AlgEquiv.autCongr e).symm : Gal(B / F) → Gal(A / F)) := by
  rw [AlgEquiv.autCongr_symm]
  exact algEquiv_autCongr_continuous e.symm

noncomputable def separableClosureExtensionAlgEquiv
    (K : Type u) [Field K]
    (τ : Gal(SeparableClosure K / K)) :
    Gal(AlgebraicClosure K / K) := by
  letI : Algebra (SeparableClosure K) (AlgebraicClosure K) :=
    (separableClosure K (AlgebraicClosure K)).val.toRingHom.toAlgebra
  haveI : IsScalarTower K (SeparableClosure K) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun _ => by
      rfl
  haveI : Algebra.IsAlgebraic (SeparableClosure K) (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.tower_top (K := K) (L := SeparableClosure K)
      (A := AlgebraicClosure K)
  haveI : IsAlgClosure (SeparableClosure K) (AlgebraicClosure K) :=
    { isAlgClosed := inferInstance
      isAlgebraic := inferInstance }
  let eRing : SeparableClosure K ≃+* SeparableClosure K := τ.toRingEquiv
  let e0 : AlgebraicClosure K ≃+* AlgebraicClosure K :=
    IsAlgClosure.equivOfEquiv (AlgebraicClosure K) (AlgebraicClosure K) eRing
  refine
    { e0 with
      commutes' := ?_ }
  intro x
  calc
    e0 (algebraMap K (AlgebraicClosure K) x) =
        algebraMap (SeparableClosure K) (AlgebraicClosure K)
          (eRing (algebraMap K (SeparableClosure K) x)) := by
      change
        IsAlgClosure.equivOfEquiv (AlgebraicClosure K) (AlgebraicClosure K)
            eRing (algebraMap K (AlgebraicClosure K) x) =
          algebraMap (SeparableClosure K) (AlgebraicClosure K)
            (eRing (algebraMap K (SeparableClosure K) x))
      have hmap :
          algebraMap K (AlgebraicClosure K) x =
            algebraMap (SeparableClosure K) (AlgebraicClosure K)
              (algebraMap K (SeparableClosure K) x) :=
        (IsScalarTower.algebraMap_apply K (SeparableClosure K)
          (AlgebraicClosure K) x).symm
      rw [hmap]
      exact
        IsAlgClosure.equivOfEquiv_algebraMap
          (AlgebraicClosure K) (AlgebraicClosure K) eRing
          (algebraMap K (SeparableClosure K) x)
    _ = algebraMap (SeparableClosure K) (AlgebraicClosure K)
          (algebraMap K (SeparableClosure K) x) := by
      rw [show eRing (algebraMap K (SeparableClosure K) x) =
          algebraMap K (SeparableClosure K) x from τ.commutes x]
    _ = algebraMap K (AlgebraicClosure K) x := rfl

def restrictToSeparableClosure
    (K : Type u) [Field K] :
    Gal(AlgebraicClosure K / K) →* Gal(SeparableClosure K / K) where
  toFun σ := AlgEquiv.separableClosure σ
  map_one' := by
    ext x
    rfl
  map_mul' σ τ := by
    ext x
    rfl

@[simp]
theorem separableClosureExtensionAlgEquiv_restricts
    (K : Type u) [Field K]
    (τ : Gal(SeparableClosure K / K)) (x : SeparableClosure K) :
    separableClosureExtensionAlgEquiv K τ x = τ x := by
  dsimp [separableClosureExtensionAlgEquiv]
  let : Algebra (SeparableClosure K) (AlgebraicClosure K) :=
    (separableClosure K (AlgebraicClosure K)).val.toRingHom.toAlgebra
  have : IsScalarTower K (SeparableClosure K) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun _ => by
      rfl
  have : Algebra.IsAlgebraic (SeparableClosure K) (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.tower_top (K := K) (L := SeparableClosure K)
      (A := AlgebraicClosure K)
  have : IsAlgClosure (SeparableClosure K) (AlgebraicClosure K) :=
    { isAlgClosed := inferInstance
      isAlgebraic := inferInstance }
  change
    IsAlgClosure.equivOfEquiv (AlgebraicClosure K) (AlgebraicClosure K)
      τ.toRingEquiv (algebraMap (SeparableClosure K) (AlgebraicClosure K) x) =
        algebraMap (SeparableClosure K) (AlgebraicClosure K) (τ x)
  exact
    IsAlgClosure.equivOfEquiv_algebraMap
      (AlgebraicClosure K) (AlgebraicClosure K) τ.toRingEquiv x

@[simp]
theorem restrictToSeparableClosure_extension
    (K : Type u) [Field K] (τ : Gal(SeparableClosure K / K)) :
    AlgEquiv.separableClosure (separableClosureExtensionAlgEquiv K τ) = τ := by
  ext x
  exact separableClosureExtensionAlgEquiv_restricts K τ x

@[simp]
theorem extension_restrictToSeparableClosure
    (K : Type u) [Field K] (σ : Gal(AlgebraicClosure K / K)) :
    separableClosureExtensionAlgEquiv K (AlgEquiv.separableClosure σ) = σ := by
  let : Algebra (SeparableClosure K) (AlgebraicClosure K) :=
    (separableClosure K (AlgebraicClosure K)).val.toRingHom.toAlgebra
  have : IsScalarTower K (SeparableClosure K) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun _ => by
      rfl
  have : Algebra.IsAlgebraic (SeparableClosure K) (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.tower_top (K := K) (L := SeparableClosure K)
      (A := AlgebraicClosure K)
  have : IsPurelyInseparable (SeparableClosure K) (AlgebraicClosure K) :=
    separableClosure.isPurelyInseparable K (AlgebraicClosure K)
  have hAlg :
      (separableClosureExtensionAlgEquiv K
        (AlgEquiv.separableClosure σ)).toAlgHom = σ.toAlgHom := by
    apply IsPurelyInseparable.injective_restrictDomain
        (F := SeparableClosure K) (E := AlgebraicClosure K)
        (R := K) (L := AlgebraicClosure K)
    ext x
    change
      separableClosureExtensionAlgEquiv K (AlgEquiv.separableClosure σ) x =
        σ x
    exact separableClosureExtensionAlgEquiv_restricts K
      (AlgEquiv.separableClosure σ) x
  ext x
  exact congrArg (fun f : AlgebraicClosure K →ₐ[K] AlgebraicClosure K => f x) hAlg

noncomputable def separableClosureMulEquiv
    (K : Type u) [Field K] :
    Gal(AlgebraicClosure K / K) ≃* Gal(SeparableClosure K / K) where
  toFun σ := AlgEquiv.separableClosure σ
  invFun τ := separableClosureExtensionAlgEquiv K τ
  left_inv σ := extension_restrictToSeparableClosure K σ
  right_inv τ := restrictToSeparableClosure_extension K τ
  map_mul' σ τ := by
    ext x
    rfl

theorem separableClosureMulEquiv_continuous
    (K : Type u) [Field K] :
    Continuous (separableClosureMulEquiv K :
      Gal(AlgebraicClosure K / K) → Gal(SeparableClosure K / K)) := by
  refine continuous_of_continuousAt_one (restrictToSeparableClosure K) ?_
  rw [ContinuousAt, MonoidHom.map_one, Filter.Tendsto]
  intro s hs
  rw [Filter.mem_map]
  rcases (krullTopology_mem_nhds_one_iff K (SeparableClosure K) s).1 hs with
    ⟨E, hE, hEs⟩
  let Elift : IntermediateField K (AlgebraicClosure K) := IntermediateField.lift E
  have : FiniteDimensional K E := hE
  have : FiniteDimensional K Elift := by
    let eLin : E ≃ₗ[K] Elift := (IntermediateField.liftAlgEquiv E).toLinearEquiv
    exact Module.Finite.equiv eLin
  refine (krullTopology_mem_nhds_one_iff K (AlgebraicClosure K)
    ((separableClosureMulEquiv K) ⁻¹' s)).2 ?_
  refine ⟨Elift, inferInstance, ?_⟩
  intro σ hσ
  apply hEs
  change AlgEquiv.separableClosure σ ∈ E.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  apply Subtype.ext
  change σ x = x
  have hxElift : (x : AlgebraicClosure K) ∈ Elift := by
    exact (IntermediateField.mem_lift x).2 hx
  exact (IntermediateField.mem_fixingSubgroup_iff Elift σ).1 hσ x hxElift

theorem lift_separableClosure_le_absoluteSeparableClosure
    (K : Type u) [Field K]
    (E : IntermediateField K (AlgebraicClosure K)) :
    IntermediateField.lift (separableClosure K E) ≤
      (separableClosure K (AlgebraicClosure K)) := by
  intro x hx
  rcases hx with ⟨y, hy, rfl⟩
  exact (mem_separableClosure_iff.1 hy).map E.val E.val.injective

def separablePartInAbsoluteSeparableClosure
    (K : Type u) [Field K]
    (E : IntermediateField K (AlgebraicClosure K)) :
    IntermediateField K (SeparableClosure K) :=
  IntermediateField.restrict
    (lift_separableClosure_le_absoluteSeparableClosure K E)

theorem finiteDimensional_separablePartInAbsoluteSeparableClosure
    (K : Type u) [Field K]
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    FiniteDimensional K (separablePartInAbsoluteSeparableClosure K E) := by
  let Esep : IntermediateField K E := separableClosure K E
  have : FiniteDimensional K Esep := inferInstance
  let EsepLift : IntermediateField K (AlgebraicClosure K) :=
    IntermediateField.lift Esep
  have : FiniteDimensional K EsepLift := by
    let eLin : Esep ≃ₗ[K] EsepLift :=
      (IntermediateField.liftAlgEquiv Esep).toLinearEquiv
    exact Module.Finite.equiv eLin
  let hle := lift_separableClosure_le_absoluteSeparableClosure K E
  let eAlg :
      EsepLift ≃ₐ[K] separablePartInAbsoluteSeparableClosure K E :=
    IntermediateField.restrictAlgEquiv hle
  exact Module.Finite.equiv eAlg.toLinearEquiv

theorem separableClosureExtension_mem_fixingSubgroup_of_mem_separablePart
    (K : Type u) [Field K]
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    (τ : Gal(SeparableClosure K / K))
    (hτ : τ ∈ (separablePartInAbsoluteSeparableClosure K E).fixingSubgroup) :
    separableClosureExtensionAlgEquiv K τ ∈ E.fixingSubgroup := by
  let Esep : IntermediateField K E := separableClosure K E
  let EsepLift : IntermediateField K (AlgebraicClosure K) :=
    IntermediateField.lift Esep
  let hle := lift_separableClosure_le_absoluteSeparableClosure K E
  have hfixSepLift :
      ∀ y ∈ EsepLift, separableClosureExtensionAlgEquiv K τ y = y := by
    intro y hy
    have hyS : y ∈ separableClosure K (AlgebraicClosure K) := hle hy
    let ys : SeparableClosure K := ⟨y, hyS⟩
    have hyF : ys ∈ separablePartInAbsoluteSeparableClosure K E := by
      exact (IntermediateField.mem_restrict hle ys).2 hy
    have hτfix :
        τ ys = ys :=
      (IntermediateField.mem_fixingSubgroup_iff
        (separablePartInAbsoluteSeparableClosure K E) τ).1 hτ ys hyF
    calc
      separableClosureExtensionAlgEquiv K τ y =
          separableClosureExtensionAlgEquiv K τ (ys : AlgebraicClosure K) := rfl
      _ = τ ys := separableClosureExtensionAlgEquiv_restricts K τ ys
      _ = ys := congrArg Subtype.val hτfix
      _ = y := rfl
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  let : Algebra E (AlgebraicClosure K) := E.val.toRingHom.toAlgebra
  have : IsScalarTower K E (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun _ => by
      rfl
  have : IsPurelyInseparable Esep E :=
    separableClosure.isPurelyInseparable K E
  let : Algebra Esep (AlgebraicClosure K) :=
    ((algebraMap E (AlgebraicClosure K)).comp
      (algebraMap Esep E)).toAlgebra
  let incl : E →ₐ[Esep] AlgebraicClosure K :=
    { algebraMap E (AlgebraicClosure K) with
      commutes' := by
        intro y
        rfl }
  let moved : E →ₐ[Esep] AlgebraicClosure K :=
    { ((separableClosureExtensionAlgEquiv K τ).toRingHom.comp
        (algebraMap E (AlgebraicClosure K))) with
      commutes' := by
        intro y
        change separableClosureExtensionAlgEquiv K τ
            (algebraMap E (AlgebraicClosure K) (algebraMap Esep E y)) =
          algebraMap E (AlgebraicClosure K) (algebraMap Esep E y)
        have hyLift : (algebraMap E (AlgebraicClosure K)
            (algebraMap Esep E y)) ∈ EsepLift := by
          exact (IntermediateField.mem_lift (algebraMap Esep E y)).2 y.2
        exact hfixSepLift
          (algebraMap E (AlgebraicClosure K) (algebraMap Esep E y)) hyLift }
  have hmoved : moved = incl := Subsingleton.elim _ _
  have hpoint :=
    congrArg (fun f : E →ₐ[Esep] AlgebraicClosure K => f ⟨x, hx⟩) hmoved
  dsimp [moved, incl] at hpoint
  exact hpoint

theorem separableClosureMulEquiv_symm_continuous
    (K : Type u) [Field K] :
    Continuous ((separableClosureMulEquiv K).symm :
      Gal(SeparableClosure K / K) → Gal(AlgebraicClosure K / K)) := by
  refine continuous_of_continuousAt_one (separableClosureMulEquiv K).symm.toMonoidHom ?_
  rw [ContinuousAt, MonoidHom.map_one, Filter.Tendsto]
  intro s hs
  rw [Filter.mem_map]
  rcases (krullTopology_mem_nhds_one_iff K (AlgebraicClosure K) s).1 hs with
    ⟨E, hE, hEs⟩
  let F : IntermediateField K (SeparableClosure K) :=
    separablePartInAbsoluteSeparableClosure K E
  have : FiniteDimensional K E := hE
  have : FiniteDimensional K F :=
    finiteDimensional_separablePartInAbsoluteSeparableClosure K E
  refine (krullTopology_mem_nhds_one_iff K (SeparableClosure K)
    (((separableClosureMulEquiv K).symm) ⁻¹' s)).2 ?_
  refine ⟨F, inferInstance, ?_⟩
  intro τ hτ
  apply hEs
  change separableClosureExtensionAlgEquiv K τ ∈ E.fixingSubgroup
  exact
    separableClosureExtension_mem_fixingSubgroup_of_mem_separablePart
      K E τ hτ

noncomputable def separableClosureContinuousMulEquiv
    (K : Type u) [Field K] :
    Gal(AlgebraicClosure K / K) ≃ₜ* Gal(SeparableClosure K / K) where
  toMulEquiv := separableClosureMulEquiv K
  continuous_toFun := separableClosureMulEquiv_continuous K
  continuous_invFun := separableClosureMulEquiv_symm_continuous K

def ofIntermediateFieldInExtension
    {K : Type u} {M : Type v} [Field K] [Field M] [Algebra K M]
    (E : IntermediateField K M) :
    Gal(M / E) →* Gal(M / K) where
  toFun σ := σ.restrictScalars K
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem ofIntermediateFieldInExtension_apply
    {K : Type u} {M : Type v} [Field K] [Field M] [Algebra K M]
    (E : IntermediateField K M) (σ : Gal(M / E)) :
    ofIntermediateFieldInExtension E σ = σ.restrictScalars K :=
  rfl

theorem range_ofIntermediateFieldInExtension
    {K : Type u} {M : Type v} [Field K] [Field M] [Algebra K M]
    (E : IntermediateField K M) :
    MonoidHom.range (ofIntermediateFieldInExtension E) = E.fixingSubgroup := by
  ext σ
  constructor
  · rintro ⟨τ, rfl⟩
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    change τ x = x
    simpa using τ.commutes ⟨x, hx⟩
  · intro hσ
    refine ⟨IntermediateField.fixingSubgroupEquiv E ⟨σ, hσ⟩, ?_⟩
    apply AlgEquiv.ext
    intro x
    rfl

theorem restrictNormalHom_ker_eq_range_ofIntermediateFieldInExtension
    {K : Type u} {M : Type v} [Field K] [Field M] [Algebra K M]
    (E : IntermediateField K M) [Normal K E] :
    (AlgEquiv.restrictNormalHom E : Gal(M / K) →* Gal(E / K)).ker =
      MonoidHom.range (ofIntermediateFieldInExtension E) := by
  rw [IntermediateField.restrictNormalHom_ker E,
    range_ofIntermediateFieldInExtension]

variable (K : Type u) [Field K]

def ofIntermediateField (E : IntermediateField K (AlgebraicClosure K)) :
    Gal(AlgebraicClosure K / E) →* Gal(AlgebraicClosure K / K) where
  toFun σ := σ.restrictScalars K
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem ofIntermediateField_apply
    (E : IntermediateField K (AlgebraicClosure K))
    (σ : Gal(AlgebraicClosure K / E)) :
    ofIntermediateField K E σ = σ.restrictScalars K :=
  rfl

theorem range_ofIntermediateField
    (E : IntermediateField K (AlgebraicClosure K)) :
    MonoidHom.range (ofIntermediateField K E) = E.fixingSubgroup := by
  ext σ
  constructor
  · rintro ⟨τ, rfl⟩
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    change τ x = x
    simpa using τ.commutes ⟨x, hx⟩
  · intro hσ
    refine ⟨IntermediateField.fixingSubgroupEquiv E ⟨σ, hσ⟩, ?_⟩
    apply AlgEquiv.ext
    intro x
    rfl

theorem ofIntermediateField_injective
    (E : IntermediateField K (AlgebraicClosure K)) :
    Function.Injective (ofIntermediateField K E) := by
  intro σ τ hστ
  apply AlgEquiv.ext
  intro x
  exact congrArg
    (fun ρ : Gal(AlgebraicClosure K / K) => ρ x) hστ

theorem ofIntermediateField_eq_iff
    (E : IntermediateField K (AlgebraicClosure K))
    (σ τ : Gal(AlgebraicClosure K / E)) :
    ofIntermediateField K E σ = ofIntermediateField K E τ ↔ σ = τ :=
  ⟨fun h => ofIntermediateField_injective K E h, fun h => by rw [h]⟩

theorem finiteDimensional_extendScalars_sup
    (k : Type u) (M : Type v) [Field k] [Field M] [Algebra k M]
    (E F : IntermediateField k M)
    [FiniteDimensional k E] [FiniteDimensional k F] :
    FiniteDimensional E
      (IntermediateField.extendScalars (F := E) (E := E ⊔ F) le_sup_left) := by
  let EF : IntermediateField k M := E ⊔ F
  let EEF : IntermediateField E M :=
    IntermediateField.extendScalars (F := E) (E := EF) le_sup_left
  have : FiniteDimensional k EF := E.finiteDimensional_sup F
  let : Algebra E EF := (IntermediateField.inclusion le_sup_left).toAlgebra
  have : IsScalarTower k E EF := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    apply Subtype.ext
    change (algebraMap k M) x =
      ((IntermediateField.inclusion le_sup_left) ((algebraMap k E) x) :
        M)
    rfl
  have : Module.Finite E EF := FiniteDimensional.right k E EF
  let eLin : EEF ≃ₗ[E] EF :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := by
        intro x
        ext
        rfl
      right_inv := by
        intro x
        ext
        rfl
      map_add' := by
        intro x y
        ext
        rfl
      map_smul' := by
        intro a x
        ext
        rfl }
  exact Module.Finite.equiv eLin.symm

theorem ofIntermediateFieldInExtension_continuous
    {k : Type u} {M : Type v} [Field k] [Field M] [Algebra k M]
    [IsGalois k M]
    (E : IntermediateField k M) [FiniteDimensional k E] :
    Continuous (ofIntermediateFieldInExtension E) := by
  refine continuous_of_continuousAt_one
    (ofIntermediateFieldInExtension E) ?_
  rw [ContinuousAt, MonoidHom.map_one, Filter.Tendsto]
  intro s hs
  rcases (krullTopology_mem_nhds_one_iff k M s).1 hs with
    ⟨F, hF, hFs⟩
  let EF : IntermediateField k M := E ⊔ F
  let EEF : IntermediateField E M :=
    IntermediateField.extendScalars (F := E) (E := EF) le_sup_left
  have : FiniteDimensional k F := hF
  have : FiniteDimensional E EEF :=
    finiteDimensional_extendScalars_sup k M E F
  refine (krullTopology_mem_nhds_one_iff E M
    ((ofIntermediateFieldInExtension E) ⁻¹' s)).2 ?_
  refine ⟨EEF, inferInstance, ?_⟩
  intro σ hσ
  apply hFs
  change ofIntermediateFieldInExtension E σ ∈ F.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  change σ x = x
  have hxEF : x ∈ EF := (show F ≤ EF from le_sup_right) hx
  have hxEEF : x ∈ EEF := by
    change x ∈ EF
    exact hxEF
  exact (IntermediateField.mem_fixingSubgroup_iff EEF σ).1 hσ x hxEEF

private theorem finiteDimensional_restrictScalars
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    (F : IntermediateField E (AlgebraicClosure K)) [FiniteDimensional E F] :
    FiniteDimensional K (F.restrictScalars K) := by
  have : FiniteDimensional K F := FiniteDimensional.trans K E F
  let FK : IntermediateField K (AlgebraicClosure K) := F.restrictScalars K
  let eLin : FK ≃ₗ[K] F :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := by
        intro x
        ext
        rfl
      right_inv := by
        intro x
        ext
        rfl
      map_add' := by
        intro x y
        ext
        rfl
      map_smul' := by
        intro a x
        ext
        rfl }
  exact Module.Finite.equiv eLin.symm

theorem ofIntermediateField_continuous
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    Continuous (ofIntermediateField K E) := by
  refine continuous_of_continuousAt_one (ofIntermediateField K E) ?_
  rw [ContinuousAt, MonoidHom.map_one, Filter.Tendsto]
  intro s hs
  rcases (krullTopology_mem_nhds_one_iff K (AlgebraicClosure K) s).1 hs with
    ⟨F, hF, hFs⟩
  let EF : IntermediateField K (AlgebraicClosure K) := E ⊔ F
  let EEF : IntermediateField E (AlgebraicClosure K) :=
    IntermediateField.extendScalars (F := E) (E := EF) le_sup_left
  have : FiniteDimensional K F := hF
  have : FiniteDimensional E EEF :=
    finiteDimensional_extendScalars_sup K (AlgebraicClosure K) E F
  refine (krullTopology_mem_nhds_one_iff E (AlgebraicClosure K)
    ((ofIntermediateField K E) ⁻¹' s)).2 ?_
  refine ⟨EEF, inferInstance, ?_⟩
  intro σ hσ
  apply hFs
  change ofIntermediateField K E σ ∈ F.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  change σ x = x
  have hxEF : x ∈ EF := (show F ≤ EF from le_sup_right) hx
  have hxEEF : x ∈ EEF := by
    change x ∈ EF
    exact hxEF
  exact (IntermediateField.mem_fixingSubgroup_iff EEF σ).1 hσ x hxEEF

def openSubgroupOfFiniteIntermediateField
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    OpenSubgroup (Gal(AlgebraicClosure K / K)) :=
  ⟨E.fixingSubgroup, IntermediateField.fixingSubgroup_isOpen E⟩

@[simp]
theorem openSubgroupOfFiniteIntermediateField_toSubgroup
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    (openSubgroupOfFiniteIntermediateField K E :
      Subgroup (Gal(AlgebraicClosure K / K))) =
      E.fixingSubgroup :=
  rfl

@[simp]
theorem mem_openSubgroupOfFiniteIntermediateField
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    (σ : Gal(AlgebraicClosure K / K)) :
    σ ∈ openSubgroupOfFiniteIntermediateField K E ↔
      ∀ x ∈ E, σ x = x := by
  rw [← IntermediateField.mem_fixingSubgroup_iff E σ]
  rfl

theorem openSubgroupOfFiniteIntermediateField_le
    (E F : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K E] [FiniteDimensional K F] (hEF : E ≤ F) :
    (openSubgroupOfFiniteIntermediateField K F :
      Subgroup (Gal(AlgebraicClosure K / K))) ≤
      openSubgroupOfFiniteIntermediateField K E := by
  change F.fixingSubgroup ≤ E.fixingSubgroup
  exact E.fixingSubgroup_le hEF

def openSubgroupOfFiniteIntermediateFieldSup
    (E F : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K E] [FiniteDimensional K F] :
    OpenSubgroup (Gal(AlgebraicClosure K / K)) := by
  let EF : IntermediateField K (AlgebraicClosure K) := E ⊔ F
  haveI : FiniteDimensional K EF := E.finiteDimensional_sup F
  exact openSubgroupOfFiniteIntermediateField K EF

@[simp]
theorem openSubgroupOfFiniteIntermediateFieldSup_toSubgroup
    (E F : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K E] [FiniteDimensional K F] :
    (openSubgroupOfFiniteIntermediateFieldSup K E F :
      Subgroup (Gal(AlgebraicClosure K / K))) =
      (openSubgroupOfFiniteIntermediateField K E :
        Subgroup (Gal(AlgebraicClosure K / K))) ⊓
        openSubgroupOfFiniteIntermediateField K F := by
  change (E ⊔ F).fixingSubgroup = E.fixingSubgroup ⊓ F.fixingSubgroup
  exact IntermediateField.fixingSubgroup_sup

theorem mem_openSubgroupOfFiniteIntermediateFieldSup
    (E F : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K E] [FiniteDimensional K F]
    (σ : Gal(AlgebraicClosure K / K)) :
    σ ∈ openSubgroupOfFiniteIntermediateFieldSup K E F ↔
      σ ∈ openSubgroupOfFiniteIntermediateField K E ∧
        σ ∈ openSubgroupOfFiniteIntermediateField K F := by
  change
    σ ∈ (openSubgroupOfFiniteIntermediateFieldSup K E F :
      Subgroup (Gal(AlgebraicClosure K / K))) ↔
      σ ∈ (openSubgroupOfFiniteIntermediateField K E :
        Subgroup (Gal(AlgebraicClosure K / K))) ∧
        σ ∈ (openSubgroupOfFiniteIntermediateField K F :
          Subgroup (Gal(AlgebraicClosure K / K)))
  rw [openSubgroupOfFiniteIntermediateFieldSup_toSubgroup]
  simp

theorem range_ofIntermediateField_sup
    (E F : IntermediateField K (AlgebraicClosure K)) :
    MonoidHom.range (ofIntermediateField K (E ⊔ F)) =
      E.fixingSubgroup ⊓ F.fixingSubgroup := by
  rw [range_ofIntermediateField, IntermediateField.fixingSubgroup_sup]

theorem mem_range_ofIntermediateField_sup_iff
    (E F : IntermediateField K (AlgebraicClosure K))
    (σ : Gal(AlgebraicClosure K / K)) :
    σ ∈ MonoidHom.range (ofIntermediateField K (E ⊔ F)) ↔
      σ ∈ E.fixingSubgroup ∧ σ ∈ F.fixingSubgroup := by
  rw [range_ofIntermediateField_sup, Subgroup.mem_inf]

def openSubgroupOfNormalClosureFiniteIntermediateField
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    OpenSubgroup (Gal(AlgebraicClosure K / K)) :=
  openSubgroupOfFiniteIntermediateField K
    (IntermediateField.normalClosure K E (AlgebraicClosure K))

@[simp]
theorem openSubgroupOfNormalClosureFiniteIntermediateField_toSubgroup
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    (openSubgroupOfNormalClosureFiniteIntermediateField K E :
      Subgroup (Gal(AlgebraicClosure K / K))) =
      (IntermediateField.normalClosure K E
        (AlgebraicClosure K)).fixingSubgroup :=
  rfl

theorem openSubgroupOfNormalClosureFiniteIntermediateField_le
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    (openSubgroupOfNormalClosureFiniteIntermediateField K E :
      Subgroup (Gal(AlgebraicClosure K / K))) ≤
      openSubgroupOfFiniteIntermediateField K E := by
  change (IntermediateField.normalClosure K E
      (AlgebraicClosure K)).fixingSubgroup ≤ E.fixingSubgroup
  exact E.fixingSubgroup_le (IntermediateField.le_normalClosure E)

def openSubgroupOfFiniteIntermediateFieldEquiv
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    openSubgroupOfFiniteIntermediateField K E ≃* Gal(AlgebraicClosure K / E) :=
  IntermediateField.fixingSubgroupEquiv E

@[simp]
theorem openSubgroupOfFiniteIntermediateFieldEquiv_apply
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    (σ : openSubgroupOfFiniteIntermediateField K E) :
    openSubgroupOfFiniteIntermediateFieldEquiv K E σ =
      { AlgEquiv.toRingEquiv (σ : Gal(AlgebraicClosure K / K)) with
        commutes' := σ.2 } :=
  rfl

@[simp]
theorem coe_openSubgroupOfFiniteIntermediateFieldEquiv_symm_apply
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    (σ : Gal(AlgebraicClosure K / E)) :
    ((openSubgroupOfFiniteIntermediateFieldEquiv K E).symm σ :
      Gal(AlgebraicClosure K / K)) =
      ofIntermediateField K E σ :=
  rfl

theorem openSubgroupOfFiniteIntermediateFieldEquiv_continuous
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    Continuous (openSubgroupOfFiniteIntermediateFieldEquiv K E :
      openSubgroupOfFiniteIntermediateField K E → Gal(AlgebraicClosure K / E)) := by
  let H : Subgroup (Gal(AlgebraicClosure K / K)) :=
    openSubgroupOfFiniteIntermediateField K E
  let e : H ≃* Gal(AlgebraicClosure K / E) :=
    openSubgroupOfFiniteIntermediateFieldEquiv K E
  change Continuous (e : H → Gal(AlgebraicClosure K / E))
  refine continuous_of_continuousAt_one e.toMonoidHom ?_
  rw [ContinuousAt, MonoidHom.map_one, Filter.Tendsto]
  intro s hs
  rw [Filter.mem_map]
  rcases (krullTopology_mem_nhds_one_iff E (AlgebraicClosure K) s).1 hs with
    ⟨F, hF, hFs⟩
  let FK : IntermediateField K (AlgebraicClosure K) := F.restrictScalars K
  have : FiniteDimensional E F := hF
  have : FiniteDimensional K FK :=
    finiteDimensional_restrictScalars K E F
  have hOpen :
      IsOpen {τ : openSubgroupOfFiniteIntermediateField K E |
        (τ : Gal(AlgebraicClosure K / K)) ∈ FK.fixingSubgroup} :=
    (IntermediateField.fixingSubgroup_isOpen FK).preimage continuous_subtype_val
  have hMem :
      {τ : openSubgroupOfFiniteIntermediateField K E |
        (τ : Gal(AlgebraicClosure K / K)) ∈ FK.fixingSubgroup} ∈
          𝓝 (1 : openSubgroupOfFiniteIntermediateField K E) := by
    apply hOpen.mem_nhds
    change (1 : Gal(AlgebraicClosure K / K)) ∈ FK.fixingSubgroup
    exact FK.fixingSubgroup.one_mem
  refine Filter.mem_of_superset hMem ?_
  intro τ hτ
  apply hFs
  change e τ ∈ F.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  change (τ : Gal(AlgebraicClosure K / K)) x = x
  have hxFK : x ∈ FK := by
    change x ∈ F
    exact hx
  exact (IntermediateField.mem_fixingSubgroup_iff FK
    (τ : Gal(AlgebraicClosure K / K))).1 hτ x hxFK

theorem openSubgroupOfFiniteIntermediateFieldEquiv_symm_continuous
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    Continuous ((openSubgroupOfFiniteIntermediateFieldEquiv K E).symm :
      Gal(AlgebraicClosure K / E) → openSubgroupOfFiniteIntermediateField K E) := by
  have hcomp :
      Continuous
        (fun σ : Gal(AlgebraicClosure K / E) =>
          (((openSubgroupOfFiniteIntermediateFieldEquiv K E).symm σ :
            openSubgroupOfFiniteIntermediateField K E) :
            Gal(AlgebraicClosure K / K))) := by
    simpa only [coe_openSubgroupOfFiniteIntermediateFieldEquiv_symm_apply,
      ofIntermediateField] using ofIntermediateField_continuous K E
  exact Continuous.subtype_mk hcomp fun σ =>
    ((openSubgroupOfFiniteIntermediateFieldEquiv K E).symm σ).property

def openSubgroupOfFiniteIntermediateFieldContinuousMulEquiv
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    openSubgroupOfFiniteIntermediateField K E ≃ₜ*
      Gal(AlgebraicClosure K / E) :=
  { toMulEquiv := openSubgroupOfFiniteIntermediateFieldEquiv K E
    continuous_toFun := openSubgroupOfFiniteIntermediateFieldEquiv_continuous K E
    continuous_invFun := openSubgroupOfFiniteIntermediateFieldEquiv_symm_continuous K E }

theorem range_ofIntermediateField_eq_openSubgroup
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    MonoidHom.range (ofIntermediateField K E) =
      (openSubgroupOfFiniteIntermediateField K E :
        Subgroup (Gal(AlgebraicClosure K / K))) := by
  rw [range_ofIntermediateField]
  rfl

theorem isOpen_range_ofIntermediateField
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    IsOpen (MonoidHom.range (ofIntermediateField K E) :
      Set (Gal(AlgebraicClosure K / K))) := by
  rw [range_ofIntermediateField_eq_openSubgroup]
  exact (openSubgroupOfFiniteIntermediateField K E).isOpen'

theorem mem_range_ofIntermediateField_iff
    (E : IntermediateField K (AlgebraicClosure K))
    (σ : Gal(AlgebraicClosure K / K)) :
    σ ∈ MonoidHom.range (ofIntermediateField K E) ↔
      σ ∈ E.fixingSubgroup := by
  rw [range_ofIntermediateField]

instance fixingSubgroup_normal_of_normal
    (E : IntermediateField K (AlgebraicClosure K)) [Normal K E] :
    E.fixingSubgroup.Normal := by
  rw [← IntermediateField.restrictNormalHom_ker E]
  infer_instance

theorem openSubgroupOfFiniteIntermediateField_normal
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    [Normal K E] :
    ((openSubgroupOfFiniteIntermediateField K E :
      Subgroup (Gal(AlgebraicClosure K / K)))).Normal := by
  change E.fixingSubgroup.Normal
  infer_instance

theorem openSubgroupOfNormalClosureFiniteIntermediateField_normal
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    ((openSubgroupOfNormalClosureFiniteIntermediateField K E :
      Subgroup (Gal(AlgebraicClosure K / K)))).Normal := by
  change (IntermediateField.normalClosure K E
    (AlgebraicClosure K)).fixingSubgroup.Normal
  have : Normal K (IntermediateField.normalClosure K E (AlgebraicClosure K)) := by
    have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
    exact (Algebra.IsAlgebraic.isNormalClosure_normalClosure
      (F := K) (K := E) (L := AlgebraicClosure K)
      (fun _ => IsAlgClosed.splits _)).normal
  infer_instance

instance openSubgroupOfNormalClosureFiniteIntermediateField.instNormal
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    (openSubgroupOfNormalClosureFiniteIntermediateField K E).toSubgroup.Normal :=
  openSubgroupOfNormalClosureFiniteIntermediateField_normal K E

def quotientEquivGalOfNormalIntermediateField
    (E : IntermediateField K (AlgebraicClosure K)) [Normal K E] :
    Gal(AlgebraicClosure K / K) ⧸ E.fixingSubgroup ≃* Gal(E / K) :=
  (QuotientGroup.quotientMulEquivOfEq
      ((IntermediateField.restrictNormalHom_ker E).symm)).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (AlgEquiv.restrictNormalHom E : Gal(AlgebraicClosure K / K) →* Gal(E / K))
      (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K)))

@[simp]
theorem quotientEquivGalOfNormalIntermediateField_mk'
    (E : IntermediateField K (AlgebraicClosure K)) [Normal K E]
    (σ : Gal(AlgebraicClosure K / K)) :
    quotientEquivGalOfNormalIntermediateField K E
        (QuotientGroup.mk' E.fixingSubgroup σ) =
      AlgEquiv.restrictNormalHom E σ := by
  exact QuotientGroup.kerLift_mk
    (AlgEquiv.restrictNormalHom E : Gal(AlgebraicClosure K / K) →* Gal(E / K)) σ

def quotientNormalClosureOpenSubgroupEquivGal
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    Gal(AlgebraicClosure K / K) ⧸
        (openSubgroupOfNormalClosureFiniteIntermediateField K E :
          Subgroup (Gal(AlgebraicClosure K / K))) ≃*
      Gal(IntermediateField.normalClosure K E (AlgebraicClosure K) / K) :=
  quotientEquivGalOfNormalIntermediateField K
    (IntermediateField.normalClosure K E (AlgebraicClosure K))

@[simp]
theorem quotientNormalClosureOpenSubgroupEquivGal_mk'
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    (σ : Gal(AlgebraicClosure K / K)) :
    quotientNormalClosureOpenSubgroupEquivGal K E
        (QuotientGroup.mk'
          (openSubgroupOfNormalClosureFiniteIntermediateField K E :
            Subgroup (Gal(AlgebraicClosure K / K))) σ) =
      AlgEquiv.restrictNormalHom
        (IntermediateField.normalClosure K E (AlgebraicClosure K)) σ :=
  quotientEquivGalOfNormalIntermediateField_mk' K
    (IntermediateField.normalClosure K E (AlgebraicClosure K)) σ

theorem openSubgroupOfNormalClosureFiniteIntermediateField_index_eq_natCard_gal
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    (openSubgroupOfNormalClosureFiniteIntermediateField K E :
      Subgroup (Gal(AlgebraicClosure K / K))).index =
      Nat.card (Gal(IntermediateField.normalClosure K E (AlgebraicClosure K) / K)) := by
  rw [Subgroup.index_eq_card]
  exact Nat.card_congr (quotientNormalClosureOpenSubgroupEquivGal K E).toEquiv

instance openSubgroupOfNormalClosureFiniteIntermediateField.instFiniteIndex
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    ((openSubgroupOfNormalClosureFiniteIntermediateField K E :
      Subgroup (Gal(AlgebraicClosure K / K)))).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff,
    openSubgroupOfNormalClosureFiniteIntermediateField_index_eq_natCard_gal]
  exact Nat.card_pos.ne'

instance openSubgroupOfFiniteIntermediateField.instFiniteIndex
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    ((openSubgroupOfFiniteIntermediateField K E :
      Subgroup (Gal(AlgebraicClosure K / K)))).FiniteIndex :=
  Subgroup.finiteIndex_of_le
    (openSubgroupOfNormalClosureFiniteIntermediateField_le K E)

theorem openSubgroupOfFiniteIntermediateField_index_eq_finrank
    [IsGalois K (AlgebraicClosure K)]
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    (openSubgroupOfFiniteIntermediateField K E :
      Subgroup (Gal(AlgebraicClosure K / K))).index = Module.finrank K E := by
  change E.fixingSubgroup.index = Module.finrank K E
  exact (IntermediateField.finrank_eq_fixingSubgroup_index
    (F := K) (AlgebraicClosure K) E).symm

theorem range_ofIntermediateField_finiteIndex
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    (MonoidHom.range (ofIntermediateField K E)).FiniteIndex := by
  rw [range_ofIntermediateField_eq_openSubgroup]
  infer_instance

theorem range_ofIntermediateField_index_eq_finrank
    [IsGalois K (AlgebraicClosure K)]
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    (MonoidHom.range (ofIntermediateField K E)).index = Module.finrank K E := by
  rw [range_ofIntermediateField_eq_openSubgroup]
  exact openSubgroupOfFiniteIntermediateField_index_eq_finrank K E

def closedSubgroupOfOpenSubgroup
    (H : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    ClosedSubgroup (Gal(AlgebraicClosure K / K)) :=
  ⟨H.toSubgroup, by
    change IsClosed (H : Set (Gal(AlgebraicClosure K / K)))
    exact H.isClosed⟩

@[simp]
theorem closedSubgroupOfOpenSubgroup_toSubgroup
    (H : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    (closedSubgroupOfOpenSubgroup K H :
      Subgroup (Gal(AlgebraicClosure K / K))) = H.toSubgroup :=
  rfl

def fixedFieldOfOpenSubgroup
    (H : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.fixedField H.toSubgroup

@[simp]
theorem fixedFieldOfOpenSubgroup_def
    (H : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    fixedFieldOfOpenSubgroup K H =
      IntermediateField.fixedField H.toSubgroup :=
  rfl

theorem fixingSubgroup_fixedFieldOfOpenSubgroup
    [IsGalois K (AlgebraicClosure K)]
    (H : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    (fixedFieldOfOpenSubgroup K H).fixingSubgroup = H.toSubgroup := by
  exact InfiniteGalois.fixingSubgroup_fixedField
    (closedSubgroupOfOpenSubgroup K H)

theorem finiteDimensional_fixedFieldOfOpenSubgroup
    [IsGalois K (AlgebraicClosure K)]
    (H : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    FiniteDimensional K (fixedFieldOfOpenSubgroup K H) := by
  refine (InfiniteGalois.isOpen_iff_finite
    (K := AlgebraicClosure K) (fixedFieldOfOpenSubgroup K H)).1 ?_
  rw [fixingSubgroup_fixedFieldOfOpenSubgroup K H]
  exact H.isOpen'

instance fixedFieldOfOpenSubgroup.instFiniteDimensional
    [IsGalois K (AlgebraicClosure K)]
    (H : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    FiniteDimensional K (fixedFieldOfOpenSubgroup K H) :=
  finiteDimensional_fixedFieldOfOpenSubgroup K H

@[simp]
theorem fixedFieldOfOpenSubgroup_openSubgroupOfFiniteIntermediateField
    [IsGalois K (AlgebraicClosure K)]
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    fixedFieldOfOpenSubgroup K
        (openSubgroupOfFiniteIntermediateField K E) = E := by
  change IntermediateField.fixedField E.fixingSubgroup = E
  exact InfiniteGalois.fixedField_fixingSubgroup E

@[simp]
theorem openSubgroupOfFiniteIntermediateField_fixedFieldOfOpenSubgroup
    [IsGalois K (AlgebraicClosure K)]
    (H : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    openSubgroupOfFiniteIntermediateField K
        (fixedFieldOfOpenSubgroup K H) = H := by
  apply OpenSubgroup.toSubgroup_injective
  exact fixingSubgroup_fixedFieldOfOpenSubgroup K H

private theorem intermediateField_eq_of_fixingSubgroup_eq
    [IsGalois K (AlgebraicClosure K)]
    {E F : IntermediateField K (AlgebraicClosure K)}
    (h : E.fixingSubgroup = F.fixingSubgroup) :
    E = F := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup E,
    ← InfiniteGalois.fixedField_fixingSubgroup F, h]

theorem fixedFieldOfOpenSubgroup_le_of_le
    (H J : OpenSubgroup (Gal(AlgebraicClosure K / K))) (hHJ : H ≤ J) :
    fixedFieldOfOpenSubgroup K J ≤ fixedFieldOfOpenSubgroup K H := by
  exact IntermediateField.fixedField_le hHJ

theorem fixedFieldOfOpenSubgroup_le_iff
    [IsGalois K (AlgebraicClosure K)]
    (H J : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    fixedFieldOfOpenSubgroup K H ≤ fixedFieldOfOpenSubgroup K J ↔ J ≤ H := by
  constructor
  · intro h
    have hfix :
        (fixedFieldOfOpenSubgroup K J).fixingSubgroup ≤
          (fixedFieldOfOpenSubgroup K H).fixingSubgroup :=
      IntermediateField.fixingSubgroup_le h
    rw [fixingSubgroup_fixedFieldOfOpenSubgroup K J,
      fixingSubgroup_fixedFieldOfOpenSubgroup K H] at hfix
    exact hfix
  · intro h
    exact fixedFieldOfOpenSubgroup_le_of_le K J H h

theorem fixedFieldOfOpenSubgroup_inf
    [IsGalois K (AlgebraicClosure K)]
    (H J : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    fixedFieldOfOpenSubgroup K (H ⊓ J) =
      fixedFieldOfOpenSubgroup K H ⊔ fixedFieldOfOpenSubgroup K J := by
  apply intermediateField_eq_of_fixingSubgroup_eq K
  rw [fixingSubgroup_fixedFieldOfOpenSubgroup K (H ⊓ J),
    IntermediateField.fixingSubgroup_sup,
    fixingSubgroup_fixedFieldOfOpenSubgroup K H,
    fixingSubgroup_fixedFieldOfOpenSubgroup K J,
    OpenSubgroup.toSubgroup_inf]

theorem fixedFieldOfOpenSubgroup_sup
    (H J : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    fixedFieldOfOpenSubgroup K (H ⊔ J) =
      fixedFieldOfOpenSubgroup K H ⊓ fixedFieldOfOpenSubgroup K J := by
  ext x
  rw [IntermediateField.mem_inf]
  constructor
  · intro hx
    constructor
    · exact (fixedFieldOfOpenSubgroup_le_of_le K H (H ⊔ J) le_sup_left) hx
    · exact (fixedFieldOfOpenSubgroup_le_of_le K J (H ⊔ J) le_sup_right) hx
  · rintro ⟨hxH, hxJ⟩
    rw [fixedFieldOfOpenSubgroup_def, IntermediateField.mem_fixedField_iff] at hxH hxJ ⊢
    intro σ hσ
    change σ ∈ (H.toSubgroup ⊔ J.toSubgroup :
      Subgroup (Gal(AlgebraicClosure K / K))) at hσ
    rw [Subgroup.sup_eq_closure] at hσ
    refine Subgroup.closure_induction (p := fun τ _ =>
      (show Gal(AlgebraicClosure K / K) from τ) x = x) ?mem ?one ?mul ?inv hσ
    · intro τ hτ
      rcases hτ with hτ | hτ
      · exact hxH τ hτ
      · exact hxJ τ hτ
    · rfl
    · intro τ η _ _ hτ hη
      change (show Gal(AlgebraicClosure K / K) from τ)
        ((show Gal(AlgebraicClosure K / K) from η) x) = x
      rw [hη, hτ]
    · intro τ _ hτ
      have h :=
        congrArg (fun y =>
          ((show Gal(AlgebraicClosure K / K) from τ)⁻¹) y) hτ
      simpa using h.symm

def conjugateOpenSubgroupOfOpenSubgroup
    [IsGalois K (AlgebraicClosure K)]
    (σ : Gal(AlgebraicClosure K / K))
    (H : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    OpenSubgroup (Gal(AlgebraicClosure K / K)) := by
  let E : IntermediateField K (AlgebraicClosure K) :=
    fixedFieldOfOpenSubgroup K H
  haveI : FiniteDimensional K E :=
    fixedFieldOfOpenSubgroup.instFiniteDimensional K H
  let σ' : Gal(AlgebraicClosure K / K) := σ
  haveI : FiniteDimensional K (E.map σ'.toAlgHom) :=
    finiteDimensional_map_algEquiv σ' E
  exact openSubgroupOfFiniteIntermediateField K (E.map σ'.toAlgHom)

@[simp]
theorem conjugateOpenSubgroupOfOpenSubgroup_toSubgroup
    [IsGalois K (AlgebraicClosure K)]
    (σ : Gal(AlgebraicClosure K / K))
    (H : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    (conjugateOpenSubgroupOfOpenSubgroup K σ H :
      Subgroup (Gal(AlgebraicClosure K / K))) =
      Subgroup.map (MulAut.conj σ).toMonoidHom H.toSubgroup := by
  let E : IntermediateField K (AlgebraicClosure K) :=
    fixedFieldOfOpenSubgroup K H
  let σ' : Gal(AlgebraicClosure K / K) := σ
  change (E.map σ'.toAlgHom).fixingSubgroup =
    Subgroup.map (MulAut.conj σ').toMonoidHom H.toSubgroup
  calc
    (E.map σ'.toAlgHom).fixingSubgroup =
        (MulAut.conj σ') • E.fixingSubgroup :=
      IsGalois.map_fixingSubgroup E σ'
    _ = Subgroup.map (MulAut.conj σ').toMonoidHom E.fixingSubgroup := by
      ext τ
      rw [Subgroup.pointwise_smul_def]
      constructor <;> rintro ⟨η, hη, rfl⟩ <;> exact ⟨η, hη, rfl⟩
    _ = Subgroup.map (MulAut.conj σ').toMonoidHom H.toSubgroup := by
      rw [fixingSubgroup_fixedFieldOfOpenSubgroup K H]

theorem mem_conjugateOpenSubgroupOfOpenSubgroup_iff
    [IsGalois K (AlgebraicClosure K)]
    (σ τ : Gal(AlgebraicClosure K / K))
    (H : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    τ ∈ conjugateOpenSubgroupOfOpenSubgroup K σ H ↔
      σ⁻¹ * τ * σ ∈ H := by
  change τ ∈ (conjugateOpenSubgroupOfOpenSubgroup K σ H :
      Subgroup (Gal(AlgebraicClosure K / K))) ↔
    σ⁻¹ * τ * σ ∈ H
  rw [conjugateOpenSubgroupOfOpenSubgroup_toSubgroup]
  constructor
  · rintro ⟨η, hη, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hη
  · intro hτ
    refine ⟨σ⁻¹ * τ * σ, hτ, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]

@[simp]
theorem fixedFieldOfConjugateOpenSubgroupOfOpenSubgroup
    [IsGalois K (AlgebraicClosure K)]
    (σ : Gal(AlgebraicClosure K / K))
    (H : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    fixedFieldOfOpenSubgroup K
        (conjugateOpenSubgroupOfOpenSubgroup K σ H) =
      (fixedFieldOfOpenSubgroup K H).map
        (show Gal(AlgebraicClosure K / K) from σ).toAlgHom := by
  let E : IntermediateField K (AlgebraicClosure K) :=
    fixedFieldOfOpenSubgroup K H
  change fixedFieldOfOpenSubgroup K
      (openSubgroupOfFiniteIntermediateField K
        (E.map (show Gal(AlgebraicClosure K / K) from σ).toAlgHom)) =
    E.map (show Gal(AlgebraicClosure K / K) from σ).toAlgHom
  exact fixedFieldOfOpenSubgroup_openSubgroupOfFiniteIntermediateField K
    (E.map (show Gal(AlgebraicClosure K / K) from σ).toAlgHom)

@[simp]
theorem fixedFieldOfConjugateOpenSubgroupOfOpenSubgroup_inf
    [IsGalois K (AlgebraicClosure K)]
    (σ : Gal(AlgebraicClosure K / K))
    (H J : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    fixedFieldOfOpenSubgroup K
        (conjugateOpenSubgroupOfOpenSubgroup K σ (H ⊓ J)) =
      (fixedFieldOfOpenSubgroup K H ⊔ fixedFieldOfOpenSubgroup K J).map
        (show Gal(AlgebraicClosure K / K) from σ).toAlgHom := by
  rw [fixedFieldOfConjugateOpenSubgroupOfOpenSubgroup,
    fixedFieldOfOpenSubgroup_inf]

@[simp]
theorem fixedFieldOfConjugateOpenSubgroupOfOpenSubgroup_sup
    [IsGalois K (AlgebraicClosure K)]
    (σ : Gal(AlgebraicClosure K / K))
    (H J : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    fixedFieldOfOpenSubgroup K
        (conjugateOpenSubgroupOfOpenSubgroup K σ (H ⊔ J)) =
      (fixedFieldOfOpenSubgroup K H ⊓ fixedFieldOfOpenSubgroup K J).map
        (show Gal(AlgebraicClosure K / K) from σ).toAlgHom := by
  rw [fixedFieldOfConjugateOpenSubgroupOfOpenSubgroup,
    fixedFieldOfOpenSubgroup_sup]

@[simp]
theorem conjugateOpenSubgroupOfOpenSubgroup_one
    [IsGalois K (AlgebraicClosure K)]
    (H : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    conjugateOpenSubgroupOfOpenSubgroup K 1 H = H := by
  apply OpenSubgroup.toSubgroup_injective
  rw [conjugateOpenSubgroupOfOpenSubgroup_toSubgroup]
  ext τ
  simp

@[simp]
theorem conjugateOpenSubgroupOfOpenSubgroup_inf
    [IsGalois K (AlgebraicClosure K)]
    (σ : Gal(AlgebraicClosure K / K))
    (H J : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    conjugateOpenSubgroupOfOpenSubgroup K σ (H ⊓ J) =
      conjugateOpenSubgroupOfOpenSubgroup K σ H ⊓
        conjugateOpenSubgroupOfOpenSubgroup K σ J := by
  apply OpenSubgroup.toSubgroup_injective
  rw [conjugateOpenSubgroupOfOpenSubgroup_toSubgroup]
  rw [OpenSubgroup.toSubgroup_inf, OpenSubgroup.toSubgroup_inf,
    conjugateOpenSubgroupOfOpenSubgroup_toSubgroup,
    conjugateOpenSubgroupOfOpenSubgroup_toSubgroup,
    Subgroup.map_inf]
  exact (MulAut.conj σ).injective

@[simp]
theorem conjugateOpenSubgroupOfOpenSubgroup_sup
    [IsGalois K (AlgebraicClosure K)]
    (σ : Gal(AlgebraicClosure K / K))
    (H J : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    conjugateOpenSubgroupOfOpenSubgroup K σ (H ⊔ J) =
      conjugateOpenSubgroupOfOpenSubgroup K σ H ⊔
        conjugateOpenSubgroupOfOpenSubgroup K σ J := by
  apply OpenSubgroup.toSubgroup_injective
  rw [conjugateOpenSubgroupOfOpenSubgroup_toSubgroup]
  rw [OpenSubgroup.toSubgroup_sup, OpenSubgroup.toSubgroup_sup,
    conjugateOpenSubgroupOfOpenSubgroup_toSubgroup,
    conjugateOpenSubgroupOfOpenSubgroup_toSubgroup,
    Subgroup.map_sup]

def openNormalCoreOfOpenSubgroup
    [IsGalois K (AlgebraicClosure K)]
    (H : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    OpenNormalSubgroup (Gal(AlgebraicClosure K / K)) where
  toOpenSubgroup :=
    ⟨H.toSubgroup.normalCore, by
      have : Finite (Gal(AlgebraicClosure K / K) ⧸ H.toSubgroup) :=
        Subgroup.quotient_finite_of_isOpen H.toSubgroup H.isOpen
      have : H.toSubgroup.normalCore.FiniteIndex :=
        normalCore_finiteIndex_of_finite_quotient H.toSubgroup
      exact Subgroup.isOpen_of_isClosed_of_finiteIndex H.toSubgroup.normalCore
        (Subgroup.normalCore_isClosed H.toSubgroup (by simpa using H.isClosed))⟩
  isNormal' := Subgroup.normalCore_normal H.toSubgroup

@[simp]
theorem openNormalCoreOfOpenSubgroup_toSubgroup
    [IsGalois K (AlgebraicClosure K)]
    (H : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    (openNormalCoreOfOpenSubgroup K H :
      Subgroup (Gal(AlgebraicClosure K / K))) = H.toSubgroup.normalCore :=
  rfl

theorem openNormalCoreOfOpenSubgroup_le
    [IsGalois K (AlgebraicClosure K)]
    (H : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    (openNormalCoreOfOpenSubgroup K H :
      Subgroup (Gal(AlgebraicClosure K / K))) ≤ H.toSubgroup := by
  rw [openNormalCoreOfOpenSubgroup_toSubgroup]
  exact Subgroup.normalCore_le H.toSubgroup

def fixedFieldOfOpenNormalSubgroup
    (H : OpenNormalSubgroup (Gal(AlgebraicClosure K / K))) :
    IntermediateField K (AlgebraicClosure K) :=
  fixedFieldOfOpenSubgroup K H.toOpenSubgroup

@[simp]
theorem fixedFieldOfOpenNormalSubgroup_def
    (H : OpenNormalSubgroup (Gal(AlgebraicClosure K / K))) :
    fixedFieldOfOpenNormalSubgroup K H =
      IntermediateField.fixedField H.toSubgroup :=
  rfl

instance fixedFieldOfOpenNormalSubgroup.instFiniteDimensional
    [IsGalois K (AlgebraicClosure K)]
    (H : OpenNormalSubgroup (Gal(AlgebraicClosure K / K))) :
    FiniteDimensional K (fixedFieldOfOpenNormalSubgroup K H) :=
  fixedFieldOfOpenSubgroup.instFiniteDimensional K H.toOpenSubgroup

theorem isGalois_fixedFieldOfOpenNormalSubgroup
    [IsGalois K (AlgebraicClosure K)]
    (H : OpenNormalSubgroup (Gal(AlgebraicClosure K / K))) :
    IsGalois K (fixedFieldOfOpenNormalSubgroup K H) := by
  refine (InfiniteGalois.normal_iff_isGalois
    (K := AlgebraicClosure K) (fixedFieldOfOpenNormalSubgroup K H)).1 ?_
  change (fixedFieldOfOpenSubgroup K H.toOpenSubgroup).fixingSubgroup.Normal
  rw [fixingSubgroup_fixedFieldOfOpenSubgroup K H.toOpenSubgroup]
  infer_instance

instance fixedFieldOfOpenNormalSubgroup.instNormal
    [IsGalois K (AlgebraicClosure K)]
    (H : OpenNormalSubgroup (Gal(AlgebraicClosure K / K))) :
    Normal K (fixedFieldOfOpenNormalSubgroup K H) := by
  have : IsGalois K (fixedFieldOfOpenNormalSubgroup K H) :=
    isGalois_fixedFieldOfOpenNormalSubgroup K H
  infer_instance

def quotientOpenNormalSubgroupEquivGalFixedField
    [IsGalois K (AlgebraicClosure K)]
    (H : OpenNormalSubgroup (Gal(AlgebraicClosure K / K))) :
    Gal(AlgebraicClosure K / K) ⧸ H.toSubgroup ≃*
      Gal(fixedFieldOfOpenNormalSubgroup K H / K) := by
  let Hc : ClosedSubgroup (Gal(AlgebraicClosure K / K)) :=
    closedSubgroupOfOpenSubgroup K H.toOpenSubgroup
  haveI : Hc.Normal := by
    change H.toSubgroup.Normal
    infer_instance
  exact InfiniteGalois.normalAutEquivQuotient Hc

@[simp]
theorem quotientOpenNormalSubgroupEquivGalFixedField_mk'
    [IsGalois K (AlgebraicClosure K)]
    (H : OpenNormalSubgroup (Gal(AlgebraicClosure K / K)))
    (σ : Gal(AlgebraicClosure K / K)) :
    quotientOpenNormalSubgroupEquivGalFixedField K H
        (QuotientGroup.mk' H.toSubgroup σ) =
      AlgEquiv.restrictNormalHom
        (fixedFieldOfOpenNormalSubgroup K H) σ := by
  let Hc : ClosedSubgroup (Gal(AlgebraicClosure K / K)) :=
    closedSubgroupOfOpenSubgroup K H.toOpenSubgroup
  have : Hc.Normal := by
    change H.toSubgroup.Normal
    infer_instance
  change InfiniteGalois.normalAutEquivQuotient Hc
      (QuotientGroup.mk' Hc.toSubgroup σ) =
    AlgEquiv.restrictNormalHom (IntermediateField.fixedField Hc.toSubgroup) σ
  exact InfiniteGalois.normalAutEquivQuotient_apply Hc σ

theorem fixedFieldOfOpenNormalCoreOfOpenSubgroup
    [IsGalois K (AlgebraicClosure K)]
    (H : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    fixedFieldOfOpenNormalSubgroup K
        (openNormalCoreOfOpenSubgroup K H) =
      IntermediateField.normalClosure K (fixedFieldOfOpenSubgroup K H)
        (AlgebraicClosure K) := by
  let E : IntermediateField K (AlgebraicClosure K) :=
    fixedFieldOfOpenSubgroup K H
  let C : OpenNormalSubgroup (Gal(AlgebraicClosure K / K)) :=
    openNormalCoreOfOpenSubgroup K H
  apply intermediateField_eq_of_fixingSubgroup_eq K
  change (fixedFieldOfOpenSubgroup K C.toOpenSubgroup).fixingSubgroup =
    (IntermediateField.normalClosure K E (AlgebraicClosure K)).fixingSubgroup
  rw [fixingSubgroup_fixedFieldOfOpenSubgroup K C.toOpenSubgroup]
  change H.toSubgroup.normalCore =
    (IntermediateField.normalClosure K E (AlgebraicClosure K)).fixingSubgroup
  apply le_antisymm
  · have hE_le_core :
        E ≤ fixedFieldOfOpenNormalSubgroup K C := by
      change fixedFieldOfOpenSubgroup K H ≤
        fixedFieldOfOpenSubgroup K C.toOpenSubgroup
      exact fixedFieldOfOpenSubgroup_le_of_le K C.toOpenSubgroup H
        (openNormalCoreOfOpenSubgroup_le K H)
    have : Normal K (fixedFieldOfOpenNormalSubgroup K C) := by
      infer_instance
    have hcl :
        IntermediateField.normalClosure K E (AlgebraicClosure K) ≤
          fixedFieldOfOpenNormalSubgroup K C := by
      exact (IntermediateField.normalClosure_le_iff_of_normal
        (K₁ := E) (K₂ := fixedFieldOfOpenNormalSubgroup K C)).2 hE_le_core
    have hfix :
        (fixedFieldOfOpenNormalSubgroup K C).fixingSubgroup ≤
          (IntermediateField.normalClosure K E
            (AlgebraicClosure K)).fixingSubgroup :=
      IntermediateField.fixingSubgroup_le hcl
    change H.toSubgroup.normalCore ≤
      (IntermediateField.normalClosure K E
        (AlgebraicClosure K)).fixingSubgroup
    rw [← openNormalCoreOfOpenSubgroup_toSubgroup K H,
      ← fixingSubgroup_fixedFieldOfOpenSubgroup K C.toOpenSubgroup]
    exact hfix
  · have hNleH :
        (IntermediateField.normalClosure K E
          (AlgebraicClosure K)).fixingSubgroup ≤ H.toSubgroup := by
      rw [← fixingSubgroup_fixedFieldOfOpenSubgroup K H]
      exact IntermediateField.fixingSubgroup_le
        (IntermediateField.le_normalClosure E)
    have : IsGalois K
        (IntermediateField.normalClosure K E (AlgebraicClosure K)) := by
      infer_instance
    have :
        ((IntermediateField.normalClosure K E
          (AlgebraicClosure K)).fixingSubgroup).Normal := by
      infer_instance
    exact (Subgroup.normal_le_normalCore
      (H := H.toSubgroup)
      (N := (IntermediateField.normalClosure K E
        (AlgebraicClosure K)).fixingSubgroup)).2 hNleH

@[simp]
theorem fixedFieldOfOpenNormalCoreOfConjugateOpenSubgroupOfOpenSubgroup
    [IsGalois K (AlgebraicClosure K)]
    (σ : Gal(AlgebraicClosure K / K))
    (H : OpenSubgroup (Gal(AlgebraicClosure K / K))) :
    fixedFieldOfOpenNormalSubgroup K
        (openNormalCoreOfOpenSubgroup K
          (conjugateOpenSubgroupOfOpenSubgroup K σ H)) =
      fixedFieldOfOpenNormalSubgroup K
        (openNormalCoreOfOpenSubgroup K H) := by
  rw [fixedFieldOfOpenNormalCoreOfOpenSubgroup,
    fixedFieldOfConjugateOpenSubgroupOfOpenSubgroup,
    IntermediateField.normalClosure_map_eq,
    fixedFieldOfOpenNormalCoreOfOpenSubgroup]

end absoluteGaloisGroup
end Field

end

end RamificationTheory
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ResidueAlgebraicClosureDegree
section
namespace LocalClassFieldTheory

open ClassFormation

noncomputable section

universe u v

open CategoryTheory Opposite
open FiniteGaloisIntermediateField ProfiniteGrp
open RamificationTheory.Field.absoluteGaloisGroup
open Polynomial

variable (k : Type u) [Field k] [Fintype k]
variable (Omega : Type v) [Field Omega] [Algebra k Omega]
  [Algebra.IsAlgebraic k Omega] [IsAlgClosed Omega]

instance finiteResidueBaseRingCharPrime : Fact (ringChar k).Prime :=
  ⟨CharP.char_is_prime k (ringChar k)⟩

instance residueAlgebraicClosureIsAlgClosure : IsAlgClosure k Omega :=
  ⟨inferInstance, inferInstance⟩

instance residueAlgebraicClosureIsGalois : IsGalois k Omega := by
  infer_instance

instance residueAlgebraicClosureGaloisT2 :
    T2Space (Omega ≃ₐ[k] Omega) := by
  infer_instance

noncomputable def finiteResidueExtensionEmbeddingInto
    (n : ℕ) [NeZero n] :
    FiniteField.Extension k (ringChar k) n →ₐ[k] Omega := by
  letI : Module.IsTorsionFree k Omega :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (algebraMap k Omega).injective
  exact IsAlgClosed.lift (R := k)
    (S := FiniteField.Extension k (ringChar k) n) (M := Omega)

noncomputable def finiteResidueIntermediateFieldIn
    (n : ℕ) [NeZero n] : IntermediateField k Omega :=
  (⊤ : IntermediateField k
      (FiniteField.Extension k (ringChar k) n)).map
    (finiteResidueExtensionEmbeddingInto k Omega n)

noncomputable def finiteResidueExtensionEquivIntermediateIn
    (n : ℕ) [NeZero n] :
    FiniteField.Extension k (ringChar k) n ≃ₐ[k]
      finiteResidueIntermediateFieldIn k Omega n :=
  IntermediateField.topEquiv.symm.trans
    (IntermediateField.equivMap ⊤
      (finiteResidueExtensionEmbeddingInto k Omega n))

noncomputable def finiteResidueGaloisIntermediateFieldIn
    (n : ℕ) [NeZero n] : FiniteGaloisIntermediateField k Omega where
  toIntermediateField := finiteResidueIntermediateFieldIn k Omega n
  finiteDimensional := Module.Finite.equiv
    (finiteResidueExtensionEquivIntermediateIn k Omega n).toLinearEquiv
  isGalois := IsGalois.of_algEquiv
    (finiteResidueExtensionEquivIntermediateIn k Omega n)

omit [Algebra.IsAlgebraic k Omega] in

@[simp]
theorem finrank_finiteResidueGaloisIntermediateFieldIn
    (n : ℕ) [NeZero n] :
    Module.finrank k
        (finiteResidueGaloisIntermediateFieldIn k Omega n) = n := by
  calc
    Module.finrank k
        (finiteResidueGaloisIntermediateFieldIn k Omega n) =
        Module.finrank k
          (FiniteField.Extension k (ringChar k) n) :=
      (finiteResidueExtensionEquivIntermediateIn k Omega n).toLinearEquiv.finrank_eq.symm
    _ = n := FiniteField.finrank_extension k (ringChar k) n

theorem residueAbsoluteFrobenius_isAlgClosure_injective :
    Function.Injective (residueAbsoluteFrobenius k Omega) := by
  intro z w hzw
  apply Multiplicative.ext
  apply ZHat.ext
  intro n hn
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let E := finiteResidueGaloisIntermediateFieldIn k Omega n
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
    exact finrank_finiteResidueGaloisIntermediateFieldIn
      k Omega n
  simp only [toAdd_ofAdd] at hcoordinate
  change zHatReduction (Module.finrank k E) Module.finrank_pos z.toAdd =
    zHatReduction (Module.finrank k E) Module.finrank_pos w.toAdd at hcoordinate
  have hdiv : n ∣ Module.finrank k E := by simp [hdegree]
  have hcast := congrArg (ZMod.castHom hdiv (ZMod n)) hcoordinate
  rw [zHatReduction_transition hn Module.finrank_pos hdiv z.toAdd,
    zHatReduction_transition hn Module.finrank_pos hdiv w.toAdd] at hcast
  exact hcast

omit [IsAlgClosed Omega] in

theorem mem_range_algebraMap_iff_frobenius_fixed_in
    (x : Omega) :
    x ∈ Set.range (algebraMap k Omega) ↔
      FiniteField.frobeniusAlgEquivOfAlgebraic k Omega x = x := by
  constructor
  · rintro ⟨a, rfl⟩
    simp only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
    rw [← map_pow, FiniteField.pow_card]
  · intro hx
    have hxpow : x ^ Fintype.card k = x := by
      simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic] using hx
    let p : k[X] := X ^ Fintype.card k - X
    have hpne : p ≠ 0 :=
      Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card
    have hxroot : x ∈ p.rootSet Omega := by
      rw [Polynomial.mem_rootSet_of_ne hpne]
      simp [p, hxpow]
    have hsplits : (p.map (algebraMap k k)).Splits := by
      simpa only [p] using (FiniteField.isSplittingField_sub k k).splits
    have himage := hsplits.image_rootSet (Algebra.ofId k Omega)
    rw [← himage] at hxroot
    rcases hxroot with ⟨a, _ha, hax⟩
    exact ⟨a, hax⟩

noncomputable def residueAbsoluteFrobeniusRangeIn :
    ClosedSubgroup (Omega ≃ₐ[k] Omega) where
  toSubgroup := (residueAbsoluteFrobenius k Omega).toMonoidHom.range
  isClosed' := by
    change IsClosed (Set.range (residueAbsoluteFrobenius k Omega))
    exact (isCompact_range
      (residueAbsoluteFrobenius k Omega).continuous_toFun).isClosed

theorem fixedField_residueAbsoluteFrobeniusRangeIn :
    IntermediateField.fixedField
        (residueAbsoluteFrobeniusRangeIn k Omega).toSubgroup = ⊥ := by
  apply le_antisymm
  · intro x hx
    have hfrobenius_mem :
        FiniteField.frobeniusAlgEquivOfAlgebraic k Omega ∈
          residueAbsoluteFrobeniusRangeIn k Omega := by
      change FiniteField.frobeniusAlgEquivOfAlgebraic k Omega ∈
        (residueAbsoluteFrobenius k Omega).toMonoidHom.range
      exact ⟨Multiplicative.ofAdd (1 : ZHat),
        residueAbsoluteFrobenius_one k Omega⟩
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hxFrobenius := hx
      (FiniteField.frobeniusAlgEquivOfAlgebraic k Omega)
      hfrobenius_mem
    rw [IntermediateField.mem_bot]
    exact (mem_range_algebraMap_iff_frobenius_fixed_in k Omega x).mpr
      hxFrobenius
  · exact bot_le

theorem residueAbsoluteFrobeniusRangeIn_eq_top :
    (residueAbsoluteFrobeniusRangeIn k Omega).toSubgroup = ⊤ := by
  have hfixed := InfiniteGalois.fixingSubgroup_fixedField
    (residueAbsoluteFrobeniusRangeIn k Omega)
  rw [fixedField_residueAbsoluteFrobeniusRangeIn,
    IntermediateField.fixingSubgroup_bot] at hfixed
  exact hfixed.symm

theorem residueAbsoluteFrobenius_isAlgClosure_surjective :
    Function.Surjective (residueAbsoluteFrobenius k Omega) := by
  intro sigma
  have hsigma : sigma ∈
      (residueAbsoluteFrobeniusRangeIn k Omega).toSubgroup := by
    rw [residueAbsoluteFrobeniusRangeIn_eq_top]
    exact Subgroup.mem_top sigma
  exact hsigma

noncomputable def residueAbsoluteFrobeniusEquivIn :
    ZHatMul ≃ₜ* (Omega ≃ₐ[k] Omega) where
  toMulEquiv := MulEquiv.ofBijective
    (residueAbsoluteFrobenius k Omega).toMonoidHom
    ⟨residueAbsoluteFrobenius_isAlgClosure_injective k Omega,
      residueAbsoluteFrobenius_isAlgClosure_surjective k Omega⟩
  continuous_toFun := (residueAbsoluteFrobenius k Omega).continuous_toFun
  continuous_invFun :=
    Continuous.continuous_symm_of_equiv_compact_to_t2
      (f := (MulEquiv.ofBijective
        (residueAbsoluteFrobenius k Omega).toMonoidHom
        ⟨residueAbsoluteFrobenius_isAlgClosure_injective k Omega,
          residueAbsoluteFrobenius_isAlgClosure_surjective k Omega⟩).toEquiv)
      (residueAbsoluteFrobenius k Omega).continuous_toFun

noncomputable def residueAbsoluteDegreeIn :
    (Omega ≃ₐ[k] Omega) →ₜ* ZHatMul :=
  ContinuousMonoidHom.toContinuousMonoidHom
    (residueAbsoluteFrobeniusEquivIn k Omega).symm

theorem residueAbsoluteDegreeIn_semilinear_conjugation
    {k' : Type u} {Omega' : Type v}
    [Field k'] [Fintype k']
    [Field Omega'] [Algebra k' Omega']
    [Algebra.IsAlgebraic k' Omega'] [IsAlgClosed Omega']
    (tau : k ≃+* k') (e : Omega ≃+* Omega')
    (he : ∀ x : k,
      e (algebraMap k Omega x) = algebraMap k' Omega' (tau x))
    (sigma : Omega ≃ₐ[k] Omega) :
    let sigma' : Omega' ≃ₐ[k'] Omega' :=
      { e.symm.trans (sigma.toRingEquiv.trans e) with
        commutes' := fun x => by
          change e (sigma (e.symm (algebraMap k' Omega' x))) =
            algebraMap k' Omega' x
          have hpre :
              e.symm (algebraMap k' Omega' x) =
                algebraMap k Omega (tau.symm x) := by
            apply e.injective
            rw [e.apply_symm_apply, he, tau.apply_symm_apply]
          rw [hpre, sigma.commutes, he, tau.apply_symm_apply] }
    residueAbsoluteDegreeIn k' Omega' sigma' =
      residueAbsoluteDegreeIn k Omega sigma := by
  let conjugate (g : Omega ≃ₐ[k] Omega) :
      Omega' ≃ₐ[k'] Omega' :=
    AlgEquiv.ofRingEquiv
      (f := e.symm.trans (g.toRingEquiv.trans e)) (fun x => by
        change e (g (e.symm (algebraMap k' Omega' x))) =
          algebraMap k' Omega' x
        have hpre :
            e.symm (algebraMap k' Omega' x) =
              algebraMap k Omega (tau.symm x) := by
          apply e.injective
          rw [e.apply_symm_apply, he, tau.apply_symm_apply]
        rw [hpre, g.commutes, he, tau.apply_symm_apply])
  have conjugate_one : conjugate 1 = 1 := by
    apply AlgEquiv.ext
    intro x
    simp [conjugate]
  have conjugate_mul (g h : Omega ≃ₐ[k] Omega) :
      conjugate (g * h) = conjugate g * conjugate h := by
    apply AlgEquiv.ext
    intro x
    simp [conjugate, AlgEquiv.mul_apply]
  let conjugation :
      (Omega ≃ₐ[k] Omega) →* (Omega' ≃ₐ[k'] Omega') :=
    { toFun := conjugate
      map_one' := conjugate_one
      map_mul' := conjugate_mul }
  let conjugationContinuous :
      (Omega ≃ₐ[k] Omega) →ₜ* (Omega' ≃ₐ[k'] Omega') :=
    { toMonoidHom := conjugation
      continuous_toFun :=
        RamificationTheory.Field.absoluteGaloisGroup.semilinear_conjugation_continuous
          tau e he conjugation (fun _ => rfl) }
  let lhs : ZHatMul →ₜ* (Omega' ≃ₐ[k'] Omega') :=
    conjugationContinuous.comp (residueAbsoluteFrobenius k Omega)
  let rhs : ZHatMul →ₜ* (Omega' ≃ₐ[k'] Omega') :=
    residueAbsoluteFrobenius k' Omega'
  have hgenerator :
      lhs (Multiplicative.ofAdd (1 : ZHat)) =
        rhs (Multiplicative.ofAdd (1 : ZHat)) := by
    change conjugation
        (residueAbsoluteFrobenius k Omega
          (Multiplicative.ofAdd (1 : ZHat))) =
      residueAbsoluteFrobenius k' Omega'
        (Multiplicative.ofAdd (1 : ZHat))
    rw [residueAbsoluteFrobenius_one, residueAbsoluteFrobenius_one]
    apply AlgEquiv.ext
    intro x
    change e ((e.symm x) ^ Fintype.card k) =
      x ^ Fintype.card k'
    rw [map_pow, e.apply_symm_apply,
      Fintype.card_congr tau.toEquiv]
  let iota : Multiplicative ℤ →* ZHatMul :=
    AddMonoidHom.toMultiplicative
      (Int.castRingHom ZHat).toAddMonoidHom
  have hiota : DenseRange iota := by
    have hOfAdd :
        DenseRange (Multiplicative.ofAdd : ZHat → ZHatMul) :=
      (show Function.Surjective
          (Multiplicative.ofAdd : ZHat → ZHatMul) from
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
    simpa [iota, Function.comp_def] using
      hCast.comp hToAdd continuous_of_discreteTopology
  have hcomp :
      lhs.toMonoidHom.comp iota = rhs.toMonoidHom.comp iota := by
    apply MonoidHom.ext_mint
    simpa [iota] using hgenerator
  have heq (w : ZHatMul) : lhs w = rhs w := by
    have hfun :=
      hiota.equalizer lhs.continuous_toFun rhs.continuous_toFun <| by
        funext n
        exact DFunLike.congr_fun hcomp n
    exact congrFun hfun w
  let z := residueAbsoluteDegreeIn k Omega sigma
  have hz :
      conjugation (residueAbsoluteFrobenius k Omega z) =
        residueAbsoluteFrobenius k' Omega' z := by
    exact heq z
  apply (residueAbsoluteFrobeniusEquivIn k' Omega').injective
  change
    (residueAbsoluteFrobeniusEquivIn k' Omega')
        ((residueAbsoluteFrobeniusEquivIn k' Omega').symm
          (conjugation sigma)) =
      (residueAbsoluteFrobeniusEquivIn k' Omega')
        ((residueAbsoluteFrobeniusEquivIn k Omega).symm sigma)
  rw [(residueAbsoluteFrobeniusEquivIn k' Omega').apply_symm_apply]
  change conjugation sigma =
    residueAbsoluteFrobenius k' Omega' z
  have hsigma :
      sigma = residueAbsoluteFrobenius k Omega z := by
    change sigma =
      (residueAbsoluteFrobeniusEquivIn k Omega)
        ((residueAbsoluteFrobeniusEquivIn k Omega).symm sigma)
    exact
      ((residueAbsoluteFrobeniusEquivIn k Omega).apply_symm_apply sigma).symm
  exact (congrArg conjugation hsigma).trans hz

theorem residueAbsoluteFrobenius_restrictScalars
    (E : IntermediateField k Omega) [FiniteDimensional k E]
    (z : ZHatMul) :
    letI : Finite E := Module.finite_of_finite k
    letI : Fintype E := Fintype.ofFinite E
    (residueAbsoluteFrobenius E Omega z).restrictScalars k =
      residueAbsoluteFrobenius k Omega
        (Multiplicative.ofAdd
          ((Module.finrank k E) • z.toAdd)) := by
  let : Finite E := Module.finite_of_finite k
  let : Fintype E := Fintype.ofFinite E
  let scaleHom : ZHatMul →* ZHatMul :=
    AddMonoidHom.toMultiplicative
      (zHatMulNat (Module.finrank k E)).toAddMonoidHom
  let scale : ZHatMul →ₜ* ZHatMul :=
    { toMonoidHom := scaleHom
      continuous_toFun :=
        continuous_ofAdd.comp
          ((zHatMulNat (Module.finrank k E)).continuous_toFun.comp
            continuous_toAdd) }
  let inclusion : (Omega ≃ₐ[E] Omega) →ₜ* (Omega ≃ₐ[k] Omega) :=
    { toMonoidHom := ofIntermediateFieldInExtension E
      continuous_toFun := ofIntermediateFieldInExtension_continuous E }
  let lhs : ZHatMul →ₜ* (Omega ≃ₐ[k] Omega) :=
    inclusion.comp (residueAbsoluteFrobenius E Omega)
  let rhs : ZHatMul →ₜ* (Omega ≃ₐ[k] Omega) :=
    (residueAbsoluteFrobenius k Omega).comp scale
  have hgenerator :
      lhs (Multiplicative.ofAdd (1 : ZHat)) =
        rhs (Multiplicative.ofAdd (1 : ZHat)) := by
    change
      (residueAbsoluteFrobenius E Omega
          (Multiplicative.ofAdd (1 : ZHat))).restrictScalars k =
        residueAbsoluteFrobenius k Omega
          (Multiplicative.ofAdd
            ((Module.finrank k E) • (1 : ZHat)))
    rw [residueAbsoluteFrobenius_one]
    have hscale :
        Multiplicative.ofAdd
            ((Module.finrank k E) • (1 : ZHat)) =
          (Multiplicative.ofAdd (1 : ZHat)) ^ Module.finrank k E := by
      apply Multiplicative.ext
      simp
    rw [hscale, map_pow, residueAbsoluteFrobenius_one]
    apply AlgEquiv.ext
    intro x
    change
      FiniteField.frobeniusAlgEquivOfAlgebraic E Omega x =
        (FiniteField.frobeniusAlgEquivOfAlgebraic k Omega ^
          Module.finrank k E) x
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
      AlgEquiv.coe_pow,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      Module.card_eq_pow_finrank (K := k) (V := E)]
  let iota : Multiplicative ℤ →* ZHatMul :=
    AddMonoidHom.toMultiplicative
      (Int.castRingHom ZHat).toAddMonoidHom
  have hiota : DenseRange iota := by
    have hOfAdd :
        DenseRange (Multiplicative.ofAdd : ZHat → ZHatMul) :=
      (show Function.Surjective
          (Multiplicative.ofAdd : ZHat → ZHatMul) from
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
    simpa [iota, Function.comp_def] using
      hCast.comp hToAdd continuous_of_discreteTopology
  have hcomp :
      lhs.toMonoidHom.comp iota = rhs.toMonoidHom.comp iota := by
    apply MonoidHom.ext_mint
    simpa [iota] using hgenerator
  have heq (w : ZHatMul) : lhs w = rhs w := by
    have hfun :=
      hiota.equalizer lhs.continuous_toFun rhs.continuous_toFun <| by
        funext n
        exact DFunLike.congr_fun hcomp n
    exact congrFun hfun w
  exact heq z

theorem residueAbsoluteDegreeIn_restrictScalars
    (E : IntermediateField k Omega) [FiniteDimensional k E]
    (sigma : Omega ≃ₐ[E] Omega) :
    letI : Finite E := Module.finite_of_finite k
    letI : Fintype E := Fintype.ofFinite E
    residueAbsoluteDegreeIn k Omega (sigma.restrictScalars k) =
      Multiplicative.ofAdd
        ((Module.finrank k E) •
          (residueAbsoluteDegreeIn E Omega sigma).toAdd) := by
  let : Finite E := Module.finite_of_finite k
  let : Fintype E := Fintype.ofFinite E
  apply (residueAbsoluteFrobeniusEquivIn k Omega).injective
  change
    (residueAbsoluteFrobeniusEquivIn k Omega)
        ((residueAbsoluteFrobeniusEquivIn k Omega).symm
          (sigma.restrictScalars k)) =
      (residueAbsoluteFrobeniusEquivIn k Omega)
        (Multiplicative.ofAdd
          ((Module.finrank k E) •
            ((residueAbsoluteFrobeniusEquivIn E Omega).symm sigma).toAdd))
  rw [(residueAbsoluteFrobeniusEquivIn k Omega).apply_symm_apply]
  change sigma.restrictScalars k =
    residueAbsoluteFrobenius k Omega
      (Multiplicative.ofAdd
        ((Module.finrank k E) •
          ((residueAbsoluteFrobeniusEquivIn E Omega).symm sigma).toAdd))
  rw [← residueAbsoluteFrobenius_restrictScalars]
  exact congrArg (fun g : Omega ≃ₐ[E] Omega => g.restrictScalars k)
    ((residueAbsoluteFrobeniusEquivIn E Omega).apply_symm_apply sigma).symm

@[simp]
theorem residueAbsoluteDegreeIn_frobenius :
    residueAbsoluteDegreeIn k Omega
        (FiniteField.frobeniusAlgEquivOfAlgebraic k Omega) =
      Multiplicative.ofAdd (1 : ZHat) := by
  apply (residueAbsoluteFrobeniusEquivIn k Omega).injective
  change (residueAbsoluteFrobeniusEquivIn k Omega)
      ((residueAbsoluteFrobeniusEquivIn k Omega).symm
        (FiniteField.frobeniusAlgEquivOfAlgebraic k Omega)) =
    (residueAbsoluteFrobeniusEquivIn k Omega)
      (Multiplicative.ofAdd (1 : ZHat))
  rw [(residueAbsoluteFrobeniusEquivIn k Omega).apply_symm_apply]
  exact (residueAbsoluteFrobenius_one k Omega).symm

theorem finiteResidueFrobeniusExponentEquiv_symm_restrict_in
    (sigma : Omega ≃ₐ[k] Omega)
    (E : FiniteGaloisIntermediateField k Omega) :
    letI : Finite E := Module.finite_of_finite k
    (finiteResidueFrobeniusExponentEquiv k E).symm
        (AlgEquiv.restrictNormalHom E sigma) =
      Multiplicative.ofAdd
        (zHatReduction (Module.finrank k E) Module.finrank_pos
          (residueAbsoluteDegreeIn k Omega sigma).toAdd) := by
  let : Finite E := Module.finite_of_finite k
  apply (finiteResidueFrobeniusExponentEquiv k E).injective
  rw [(finiteResidueFrobeniusExponentEquiv k E).apply_symm_apply]
  change AlgEquiv.restrictNormalHom E sigma =
    finiteResidueFrobeniusIntermediate k Omega E
      (residueAbsoluteDegreeIn k Omega sigma)
  rw [← restrictNormalHom_residueAbsoluteFrobenius]
  congr 1
  exact ((residueAbsoluteFrobeniusEquivIn k Omega).apply_symm_apply sigma).symm

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ResidueAlgebraicallyClosed
section
namespace LocalClassFieldTheory

noncomputable section

universe u

variable {Omega : Type u} [Field Omega] [IsAlgClosed Omega]

theorem valuationSubring_residueField_isAlgClosed
    (A : ValuationSubring Omega) :
    IsAlgClosed (IsLocalRing.ResidueField A) := by
  apply IsAlgClosed.of_exists_root
  intro p hpmonic hpirreducible
  have hlifts : p ∈ Polynomial.lifts (IsLocalRing.residue A) := by
    rw [Polynomial.mem_lifts]
    exact (Polynomial.map_surjective
      (IsLocalRing.residue A) IsLocalRing.residue_surjective) p
  obtain ⟨q, hqmap, hqdegree, hqmonic⟩ :=
    Polynomial.lifts_and_degree_eq_and_monic hlifts hpmonic
  have hqmapSubtypeDegree :
      (q.map A.subtype).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective A.subtype_injective q]
    rw [hqdegree]
    exact ne_of_gt (Polynomial.degree_pos_of_irreducible hpirreducible)
  obtain ⟨x, hxroot⟩ :=
    IsAlgClosed.exists_root (q.map A.subtype) hqmapSubtypeDegree
  have hxIntegral : IsIntegral A x := by
    refine ⟨q, hqmonic, ?_⟩
    change Polynomial.eval₂ A.subtype x q = 0
    simpa [Polynomial.eval_map] using hxroot
  have hxA : x ∈ A := by
    let hAIntegers : A.valuation.Integers A :=
      { hom_inj := A.subtype_injective
        map_le_one := fun a =>
          (A.valuation_le_one_iff (a : Omega)).mpr a.property
        exists_of_le_one := fun {r} hr =>
          ⟨⟨r, (A.valuation_le_one_iff r).mp hr⟩, rfl⟩ }
    have hxValuation : A.valuation x ≤ 1 :=
      (hAIntegers.isIntegral_iff_v_le_one).mp hxIntegral
    exact (A.valuation_le_one_iff x).mp hxValuation
  let xA : A := ⟨x, hxA⟩
  have hxrootEval₂ : Polynomial.eval₂ A.subtype x q = 0 := by
    rw [← Polynomial.eval_map]
    exact hxroot
  have hxrootA : q.eval xA = 0 := by
    apply A.subtype_injective
    rw [← Polynomial.eval₂_at_apply A.subtype xA]
    simpa [xA] using hxrootEval₂
  refine ⟨IsLocalRing.residue A xA, ?_⟩
  rw [← hqmap]
  simp [Polynomial.eval_map, hxrootA]

section PurelyInseparableComap

variable {F Omega : Type u} [Field F] [Field Omega] [Algebra F Omega]

def valuationSubringComapMap (A : ValuationSubring Omega) :
    A.comap (algebraMap F Omega) →+* A where
  toFun x := ⟨algebraMap F Omega x, x.property⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem valuationSubringComapMap_isLocalHom (A : ValuationSubring Omega) :
    IsLocalHom (valuationSubringComapMap (F := F) A) := by
  constructor
  intro x hx
  obtain ⟨u, hu⟩ := hx
  have hx0 : (x : F) ≠ 0 := by
    intro hzero
    have hmapZero : valuationSubringComapMap (F := F) A x = 0 := by
      apply Subtype.ext
      simp [valuationSubringComapMap, hzero]
    exact Units.ne_zero u (hu.trans hmapZero)
  let xinv : A.comap (algebraMap F Omega) :=
    ⟨(x : F)⁻¹, by
      change algebraMap F Omega ((x : F)⁻¹) ∈ A
      rw [map_inv₀]
      have hu' : algebraMap F Omega (x : F) = ((u : A) : Omega) := by
        have h := congrArg Subtype.val hu
        exact h.symm
      rw [hu']
      have hinv : (((u : A) : Omega))⁻¹ = (((u⁻¹ : Aˣ) : A) : Omega) := by
        have hprod :
            ((u : A) : Omega) * (((u⁻¹ : Aˣ) : A) : Omega) = 1 := by
          have hprodA : (u : A) * ((u⁻¹ : Aˣ) : A) = 1 := u.val_inv
          exact congrArg A.subtype hprodA
        exact (eq_inv_of_mul_eq_one_right hprod).symm
      rw [hinv]
      exact (u⁻¹ : Aˣ).val.property⟩
  let xu : (A.comap (algebraMap F Omega))ˣ :=
    { val := x
      inv := xinv
      val_inv := by apply Subtype.ext; simp [xinv, hx0]
      inv_val := by apply Subtype.ext; simp [xinv, hx0] }
  exact ⟨xu, rfl⟩

noncomputable def valuationSubringComapResidueMap
    (A : ValuationSubring Omega) :
    IsLocalRing.ResidueField (A.comap (algebraMap F Omega)) →+*
      IsLocalRing.ResidueField A := by
  letI : IsLocalHom (valuationSubringComapMap (F := F) A) :=
    valuationSubringComapMap_isLocalHom (F := F) A
  exact IsLocalRing.ResidueField.map (valuationSubringComapMap (F := F) A)

@[simp] theorem valuationSubringComapResidueMap_residue
    (A : ValuationSubring Omega)
    (x : A.comap (algebraMap F Omega)) :
    valuationSubringComapResidueMap (F := F) A
        (IsLocalRing.residue (A.comap (algebraMap F Omega)) x) =
      IsLocalRing.residue A (valuationSubringComapMap (F := F) A x) :=
  rfl

theorem valuationSubring_comap_residueField_isPurelyInseparable
    [IsPurelyInseparable F Omega] (A : ValuationSubring Omega) :
    letI : Algebra
        (IsLocalRing.ResidueField (A.comap (algebraMap F Omega)))
        (IsLocalRing.ResidueField A) :=
      (valuationSubringComapResidueMap (F := F) A).toAlgebra
    IsPurelyInseparable
      (IsLocalRing.ResidueField (A.comap (algebraMap F Omega)))
      (IsLocalRing.ResidueField A) := by
  let B := A.comap (algebraMap F Omega)
  let barI := valuationSubringComapResidueMap (F := F) A
  let : Algebra (IsLocalRing.ResidueField B)
      (IsLocalRing.ResidueField A) := barI.toAlgebra
  obtain ⟨q, hqF⟩ := ExpChar.exists F
  let : ExpChar F q := hqF
  cases hqF with
  | zero =>
      let : Algebra.IsSeparable F Omega := inferInstance
      rw [isPurelyInseparable_iff_pow_mem
        (IsLocalRing.ResidueField B)
        (ringExpChar (IsLocalRing.ResidueField B))]
      intro y
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
      obtain ⟨z, hz⟩ :=
        IsPurelyInseparable.surjective_algebraMap_of_isSeparable F Omega
          (a : Omega)
      let zB : B := ⟨z, by
        change algebraMap F Omega z ∈ A
        rw [hz]
        exact a.property⟩
      refine ⟨0, IsLocalRing.residue B zB, ?_⟩
      simp only [pow_zero, pow_one]
      change barI (IsLocalRing.residue B zB) = IsLocalRing.residue A a
      dsimp only [barI, B]
      rw [valuationSubringComapResidueMap_residue]
      apply congrArg (IsLocalRing.residue A)
      apply Subtype.ext
      exact hz
  | prime hq =>
      let : CharP Omega q :=
        charP_of_injective_algebraMap (algebraMap F Omega).injective q
      let : CharP A q := A.subtype.charP A.subtype_injective q
      let : CharP (IsLocalRing.ResidueField A) q :=
        CharP.of_ringHom_of_ne_zero (IsLocalRing.residue A) q hq.ne_zero
      let : CharP (IsLocalRing.ResidueField B) q :=
        barI.charP barI.injective q
      let : ExpChar (IsLocalRing.ResidueField B) q := ExpChar.prime hq
      rw [isPurelyInseparable_iff_pow_mem
        (IsLocalRing.ResidueField B) q]
      intro y
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
      obtain ⟨n, z, hz⟩ := IsPurelyInseparable.pow_mem F q (a : Omega)
      let zB : B := ⟨z, by
        change algebraMap F Omega z ∈ A
        rw [hz]
        exact pow_mem a.property _⟩
      refine ⟨n, IsLocalRing.residue B zB, ?_⟩
      change barI (IsLocalRing.residue B zB) =
        (IsLocalRing.residue A a) ^ q ^ n
      dsimp only [barI, B]
      rw [valuationSubringComapResidueMap_residue]
      rw [← map_pow]
      apply congrArg (IsLocalRing.residue A)
      apply Subtype.ext
      exact hz

end PurelyInseparableComap

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ResidueDatum
section
namespace LocalClassFieldTheory
open RamificationTheory

open ClassFormation

noncomputable section

variable (k Omega : Type)
  [Field k] [Fintype k] [Field Omega] [Algebra k Omega]
  [Algebra.IsAlgebraic k Omega] [IsAlgClosed Omega]

noncomputable def residueDatumIn : DegreeData (Omega ≃ₐ[k] Omega) where
  degree := residueAbsoluteDegreeIn k Omega
  degree_surjective := (residueAbsoluteFrobeniusEquivIn k Omega).symm.surjective

omit [Fintype k] [Algebra.IsAlgebraic k Omega] [IsAlgClosed Omega] in
private theorem mem_fixingSubgroup_iff_restrictNormalHom_eq_one
    (E : FiniteGaloisIntermediateField k Omega)
    (sigma : Omega ≃ₐ[k] Omega) :
    sigma ∈ E.toIntermediateField.fixingSubgroup ↔
      AlgEquiv.restrictNormalHom E sigma = 1 := by
  constructor
  · intro hsigma
    rw [IntermediateField.mem_fixingSubgroup_iff] at hsigma
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    change ((AlgEquiv.restrictNormalHom E sigma x : E) : Omega) = (x : Omega)
    rw [AlgEquiv.restrictNormalHom_apply]
    exact hsigma x x.property
  · intro hsigma
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    let y : E := ⟨x, hx⟩
    have hy := congrArg (fun tau : E ≃ₐ[k] E => tau y) hsigma
    have hyval := congrArg Subtype.val hy
    rw [AlgEquiv.restrictNormalHom_apply] at hyval
    simpa [y] using hyval

theorem residueDatumIn_fieldImage_closedFixingSubgroup
    (E : FiniteGaloisIntermediateField k Omega) :
    (residueDatumIn k Omega).fieldImage
        (closedFixingSubgroup k Omega E) =
      (zHatMulNat (Module.finrank k E)).toAddMonoidHom.range.toSubgroup := by
  ext z
  let : Finite E := Module.finite_of_finite k
  constructor
  · rintro ⟨sigma, rfl⟩
    change (residueAbsoluteDegreeIn k Omega sigma.1).toAdd ∈
      (zHatMulNat (Module.finrank k E)).toAddMonoidHom.range
    rw [zHatMulNat_range_eq_ker_reduction
      (Module.finrank k E) Module.finrank_pos]
    change zHatReduction (Module.finrank k E) Module.finrank_pos
      (residueAbsoluteDegreeIn k Omega sigma.1).toAdd = 0
    have hrestrict : AlgEquiv.restrictNormalHom E sigma.1 = 1 :=
      (mem_fixingSubgroup_iff_restrictNormalHom_eq_one
        k Omega E sigma.1).1 sigma.2
    have hcoordinate :=
      finiteResidueFrobeniusExponentEquiv_symm_restrict_in
        k Omega sigma.1 E
    rw [hrestrict, map_one] at hcoordinate
    exact congrArg Multiplicative.toAdd hcoordinate |>.symm
  · intro hz
    change z.toAdd ∈
      (zHatMulNat (Module.finrank k E)).toAddMonoidHom.range at hz
    rw [zHatMulNat_range_eq_ker_reduction
      (Module.finrank k E) Module.finrank_pos] at hz
    refine ⟨⟨residueAbsoluteFrobenius k Omega z, ?_⟩, ?_⟩
    · apply (mem_fixingSubgroup_iff_restrictNormalHom_eq_one
        k Omega E (residueAbsoluteFrobenius k Omega z)).2
      rw [restrictNormalHom_residueAbsoluteFrobenius]
      change finiteResidueFrobeniusFromZHat k E z = 1
      rw [finiteResidueFrobeniusFromZHat_apply]
      change finiteResidueFrobeniusExponentHom k E
        (Multiplicative.ofAdd
          (zHatReduction (Module.finrank k E) Module.finrank_pos z.toAdd)) = 1
      rw [show zHatReduction (Module.finrank k E) Module.finrank_pos z.toAdd = 0
        from hz]
      simp
    · exact (residueAbsoluteFrobeniusEquivIn k Omega).symm_apply_apply z

theorem Internal.residueDatumIn_fieldImage_index_closedFixingSubgroup
    (E : FiniteGaloisIntermediateField k Omega) :
    ((residueDatumIn k Omega).fieldImage
        (closedFixingSubgroup k Omega E)).index = Module.finrank k E := by
  rw [residueDatumIn_fieldImage_closedFixingSubgroup k Omega E,
    AddSubgroup.index_toSubgroup]
  exact zHatMulNat_range_index (Module.finrank k E) Module.finrank_pos

end
end LocalClassFieldTheory
end


-- ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionCompleteDVF
section
noncomputable section

namespace LocalFieldTheory

open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension
open scoped ValuativeRel

universe u v y

noncomputable def localCompleteDVF
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    CompleteDVF.{u, u} K := by
  letI : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  letI : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  let v : Valuation K (ValuativeRel.ValueGroupWithZero K) := Valued.v
  let e :=
    (OrderMonoidIso.unitsCongr
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)).trans
      OrderMonoidIso.unitsWithZero
  letI : IsCyclic (ValuativeRel.ValueGroupWithZero K)ˣ :=
    e.toMulEquiv.isCyclic.mpr inferInstance
  letI : v.IsNontrivial :=
    (ValuativeRel.isNontrivial_iff_isNontrivial v).mp inferInstance
  letI : IsCyclic (MonoidWithZeroHom.valueGroup v.toMonoidWithZeroHom) :=
    Subgroup.isCyclic_of_le
      (show MonoidWithZeroHom.valueGroup v.toMonoidWithZeroHom ≤ ⊤ from le_top)
  letI : v.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' v
  exact ValuationTheory.Valuations.completeDVFOfCompleteValuedField

theorem localCompleteDVFValuation_hasExtension
    (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)] :
    (localCompleteDVF K).valuation.HasExtension
      (localCompleteDVF L).valuation := by
  apply Valuation.HasExtension.ofComapInteger
  ext x
  change
    ValuativeRel.valuation L (algebraMap K L x) ≤ 1 ↔
      ValuativeRel.valuation K x ≤ 1
  exact
    Valuation.HasExtension.val_map_le_one_iff
      (ValuativeRel.valuation K) (ValuativeRel.valuation L) x

theorem localCompleteDVF_integerRing_isIntegralClosure
    (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)] :
    IsIntegralClosure 𝒪[L] 𝒪[K] L := by
  let : (localCompleteDVF K).valuation.HasExtension
      (localCompleteDVF L).valuation :=
    localCompleteDVFValuation_hasExtension K L
  let : IsScalarTower
      (localCompleteDVF K).valuationSubring
      (localCompleteDVF L).valuationSubring L :=
    Valuation.valuationSubring_isScalarTower_of_hasExtension
      (localCompleteDVF K).valuation (localCompleteDVF L).valuation
  exact
    target_valuationSubring_isIntegralClosure_of_finite_separable
      (K := K) (L := L) (localCompleteDVF K) (localCompleteDVF L)

theorem localCompleteDVF_integerRing_moduleFinite
    (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)] :
    Module.Finite 𝒪[K] 𝒪[L] := by
  let : IsIntegralClosure 𝒪[L] 𝒪[K] L :=
    localCompleteDVF_integerRing_isIntegralClosure K L
  exact IsIntegralClosure.finite 𝒪[K] K L 𝒪[L]

theorem chosenLocalExtensionCompleteDVF_exists
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ∃ target : CompleteDVF.{0, 0} L,
      ∃ hExt : (localCompleteDVF K).valuation.HasExtension target.valuation,
        letI : (localCompleteDVF K).valuation.HasExtension target.valuation :=
          hExt
        IsIntegralClosure target.valuationSubring
          (localCompleteDVF K).valuationSubring L := by
  obtain ⟨target, hExt, hIntegralClosure, _hDefectless⟩ :=
    exists_integralClosure_standard_fundamental_identity
      (K := K) (L := L) (localCompleteDVF K)
  exact ⟨target, hExt, hIntegralClosure⟩

noncomputable def chosenLocalExtensionCompleteDVF
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    CompleteDVF.{0, 0} L :=
  Classical.choose (chosenLocalExtensionCompleteDVF_exists K L)

theorem chosenLocalExtensionCompleteDVF_hasExtension
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    (localCompleteDVF K).valuation.HasExtension
      (chosenLocalExtensionCompleteDVF K L).valuation :=
  Classical.choose
    (Classical.choose_spec (chosenLocalExtensionCompleteDVF_exists K L))

noncomputable instance chosenLocalExtensionCompleteDVF.instHasExtension
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    (localCompleteDVF K).valuation.HasExtension
      (chosenLocalExtensionCompleteDVF K L).valuation :=
  chosenLocalExtensionCompleteDVF_hasExtension K L

theorem chosenLocalExtensionCompleteDVF_isIntegralClosure
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    IsIntegralClosure
      (chosenLocalExtensionCompleteDVF K L).valuationSubring
      (localCompleteDVF K).valuationSubring L :=
  Classical.choose_spec
    (Classical.choose_spec (chosenLocalExtensionCompleteDVF_exists K L))

theorem chosenLocalExtensionCompleteDVF_valuationSubring_moduleFinite
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    Module.Finite
      (localCompleteDVF K).valuationSubring
      (chosenLocalExtensionCompleteDVF K L).valuationSubring := by
  let : IsIntegralClosure
      (chosenLocalExtensionCompleteDVF K L).valuationSubring
      (localCompleteDVF K).valuationSubring L :=
    chosenLocalExtensionCompleteDVF_isIntegralClosure K L
  exact IsIntegralClosure.finite
    (localCompleteDVF K).valuationSubring K L
    (chosenLocalExtensionCompleteDVF K L).valuationSubring

theorem chosenLocalExtensionCompleteDVF_hasUniqueValuationExtension
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ValuedExtension.HasUniqueValuationExtension.{0, 0, 0, 0, y}
      (base := localCompleteDVF K)
      (target := chosenLocalExtensionCompleteDVF K L) :=
  hasUniqueValuationExtension_of_finite_separable
    (localCompleteDVF K) (chosenLocalExtensionCompleteDVF K L)

end LocalFieldTheory
end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ResidueActionIndex
section
namespace LocalClassFieldTheory

open RamificationTheory

open ClassFormation

noncomputable section

universe u v

open HilbertRamification.ValuationSubring

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
  [IsGalois K L]

noncomputable def toDecompositionGroupOfEqTop
    (A : ValuationSubring L)
    (hA : decompositionGroup K A = ⊤) :
    (L ≃ₐ[K] L) →* decompositionGroup K A where
  toFun sigma := ⟨sigma, by rw [hA]; exact Subgroup.mem_top sigma⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

omit [IsGalois K L] in

@[simp] theorem toDecompositionGroupOfEqTop_coe
    (A : ValuationSubring L)
    (hA : decompositionGroup K A = ⊤)
    (sigma : L ≃ₐ[K] L) :
    (toDecompositionGroupOfEqTop K A hA sigma : L ≃ₐ[K] L) = sigma :=
  rfl

noncomputable def residueAlgActionOfEqTop
    (A : ValuationSubring L)
    (hA : decompositionGroup K A = ⊤) :
    (L ≃ₐ[K] L) →*
      (selectedResidueField A ≃ₐ[decompositionResidueField K A]
        selectedResidueField A) :=
  (decompositionGroupResidueAction (K := K) A).comp
    (toDecompositionGroupOfEqTop K A hA)

theorem residueAlgActionOfEqTop_surjective
    (A : ValuationSubring L)
    (hA : decompositionGroup K A = ⊤) :
    Function.Surjective (residueAlgActionOfEqTop K A hA) := by
  intro tau
  obtain ⟨sigma, hsigma⟩ :=
    decompositionGroupResidueAction_surjective (K := K) A tau
  refine ⟨(sigma : L ≃ₐ[K] L), ?_⟩
  have heq :
      toDecompositionGroupOfEqTop K A hA (sigma : L ≃ₐ[K] L) = sigma := by
    ext
    rfl
  simpa [residueAlgActionOfEqTop, heq] using hsigma

section FiniteImageIndex

variable (k Omega : Type)
  [Field k] [Fintype k] [Field Omega] [Algebra k Omega]
  [Algebra.IsAlgebraic k Omega] [IsAlgClosed Omega]

theorem residueDegreeImage_index_eq_finrank_of_map_eq_fixingSubgroup
    {G : Type*} [Group G]
    (rho : G →* (Omega ≃ₐ[k] Omega))
    (H : Subgroup G)
    (E : FiniteGaloisIntermediateField k Omega)
    (himage : H.map rho = E.toIntermediateField.fixingSubgroup) :
    (H.map ((residueAbsoluteDegreeIn k Omega).toMonoidHom.comp rho)).index =
      Module.finrank k E := by
  rw [← Subgroup.map_map, himage]
  have h :=
    Internal.residueDatumIn_fieldImage_index_closedFixingSubgroup k Omega E
  rw [(residueDatumIn k Omega).fieldImage_eq_map] at h
  simpa [residueDatumIn, closedFixingSubgroup] using h

end FiniteImageIndex

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.TateTransport
section
namespace LocalClassFieldTheory

open ClassFormation

noncomputable section

open CategoryTheory

section CyclicGenerator

variable {Q P : Type} [Group Q] [Group P]

theorem map_cyclicGenerator (e : Q ≃* P) (g : Q)
    (hg : ∀ q : Q, q ∈ Subgroup.zpowers g) :
    ∀ p : P, p ∈ Subgroup.zpowers (e g) := by
  intro p
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg (e.symm p))
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨n, ?_⟩
  rw [← map_zpow e, hn, e.apply_symm_apply]

end CyclicGenerator

section GroupEquiv

variable {R Q P : Type} [CommRing R]
  [CommGroup Q] [CommGroup P] [Fintype Q] [Fintype P]

theorem res_norm_eq (e : Q ≃* P) (A : Rep R P) :
    let Ares : Rep R Q :=
      Rep.res e.toMonoidHom A
    ModuleCat.ofHom Ares.norm.asHom.hom.toLinearMap =
      ModuleCat.ofHom A.norm.asHom.hom.toLinearMap := by
  let Ares : Rep R Q :=
    Rep.res e.toMonoidHom A
  apply congrArg ModuleCat.ofHom
  change Representation.norm Ares.ρ = Representation.norm A.ρ
  simp only [Representation.norm]
  exact Fintype.sum_equiv e.toEquiv
    (fun q : Q => Ares.ρ q)
    (fun p : P => A.ρ p) (fun _ => rfl)

def normHomCompSubResEquivIso
    (e : Q ≃* P) (A : Rep R P) (g : Q) :
    Rep.FiniteCyclicGroup.normHomCompSub
        (Rep.res e.toMonoidHom A) g ≅
      Rep.FiniteCyclicGroup.normHomCompSub A (e g) := by
  let Ares : Rep R Q :=
    Rep.res e.toMonoidHom A
  let i : ModuleCat.of R Ares.V ≅ ModuleCat.of R A.V := Iso.refl _
  refine ShortComplex.isoMk i i i ?_ ?_
  · simpa [Ares, i] using (res_norm_eq e A).symm
  · rfl

def subCompNormHomResEquivIso
    (e : Q ≃* P) (A : Rep R P) (g : Q) :
    Rep.FiniteCyclicGroup.subCompNormHom
        (Rep.res e.toMonoidHom A) g ≅
      Rep.FiniteCyclicGroup.subCompNormHom A (e g) := by
  let Ares : Rep R Q :=
    Rep.res e.toMonoidHom A
  let i : ModuleCat.of R Ares.V ≅ ModuleCat.of R A.V := Iso.refl _
  refine ShortComplex.isoMk i i i ?_ ?_
  · rfl
  · simpa [Ares, i] using (res_norm_eq e A).symm

def normHomCompSubHomologyResEquivIso
    (e : Q ≃* P) (A : Rep R P) (g : Q) :
    (Rep.FiniteCyclicGroup.normHomCompSub
        (Rep.res e.toMonoidHom A) g).homology ≅
      (Rep.FiniteCyclicGroup.normHomCompSub A (e g)).homology :=
  ShortComplex.homologyMapIso (normHomCompSubResEquivIso e A g)

def subCompNormHomHomologyResEquivIso
    (e : Q ≃* P) (A : Rep R P) (g : Q) :
    (Rep.FiniteCyclicGroup.subCompNormHom
        (Rep.res e.toMonoidHom A) g).homology ≅
      (Rep.FiniteCyclicGroup.subCompNormHom A (e g)).homology :=
  ShortComplex.homologyMapIso (subCompNormHomResEquivIso e A g)

end GroupEquiv

section RepresentationIso

variable {R Q : Type} [CommRing R] [CommGroup Q] [Fintype Q]

def normHomCompSubIsoOfRepIso
    {M N : Rep R Q} (e : M ≅ N) (g : Q) :
    Rep.FiniteCyclicGroup.normHomCompSub M g ≅
      Rep.FiniteCyclicGroup.normHomCompSub N g := by
  let i : ModuleCat.of R M.V ≅ ModuleCat.of R N.V :=
    (forget₂ (Rep R Q) (ModuleCat R)).mapIso e
  refine ShortComplex.isoMk i i i ?_ ?_
  · have h := congrArg
      (fun f : M ⟶ N => ModuleCat.ofHom f.hom.toLinearMap)
      (Rep.norm_comm e.hom)
    simpa [i, Rep.norm] using h
  · have hrep :
        e.hom ≫ (Rep.applyAsHom N g - 𝟙 N) =
          (Rep.applyAsHom M g - 𝟙 M) ≫ e.hom := by
      rw [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id,
        Category.id_comp, Rep.applyAsHom_comm]
    let F := forget₂ (Rep R Q) (ModuleCat R)
    change F.map e.hom ≫ F.map (Rep.applyAsHom N g - 𝟙 N) =
      F.map (Rep.applyAsHom M g - 𝟙 M) ≫ F.map e.hom
    rw [← F.map_comp, ← F.map_comp, hrep]

def subCompNormHomIsoOfRepIso
    {M N : Rep R Q} (e : M ≅ N) (g : Q) :
    Rep.FiniteCyclicGroup.subCompNormHom M g ≅
      Rep.FiniteCyclicGroup.subCompNormHom N g := by
  let i : ModuleCat.of R M.V ≅ ModuleCat.of R N.V :=
    (forget₂ (Rep R Q) (ModuleCat R)).mapIso e
  refine ShortComplex.isoMk i i i ?_ ?_
  · have hrep :
        e.hom ≫ (Rep.applyAsHom N g - 𝟙 N) =
          (Rep.applyAsHom M g - 𝟙 M) ≫ e.hom := by
      rw [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id,
        Category.id_comp, Rep.applyAsHom_comm]
    let F := forget₂ (Rep R Q) (ModuleCat R)
    change F.map e.hom ≫ F.map (Rep.applyAsHom N g - 𝟙 N) =
      F.map (Rep.applyAsHom M g - 𝟙 M) ≫ F.map e.hom
    rw [← F.map_comp, ← F.map_comp, hrep]
  · have h := congrArg
      (fun f : M ⟶ N => ModuleCat.ofHom f.hom.toLinearMap)
      (Rep.norm_comm e.hom)
    simpa [i, Rep.norm] using h

def normHomCompSubHomologyIsoOfRepIso
    {M N : Rep R Q} (e : M ≅ N) (g : Q) :
    (Rep.FiniteCyclicGroup.normHomCompSub M g).homology ≅
      (Rep.FiniteCyclicGroup.normHomCompSub N g).homology :=
  ShortComplex.homologyMapIso (normHomCompSubIsoOfRepIso e g)

def subCompNormHomHomologyIsoOfRepIso
    {M N : Rep R Q} (e : M ≅ N) (g : Q) :
    (Rep.FiniteCyclicGroup.subCompNormHom M g).homology ≅
      (Rep.FiniteCyclicGroup.subCompNormHom N g).homology :=
  ShortComplex.homologyMapIso (subCompNormHomIsoOfRepIso e g)

end RepresentationIso

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.IntrinsicAbsoluteData
section
noncomputable section

namespace LocalClassFieldTheory

open RamificationTheory CyclicCohomology KummerTheory
open ClassFormation

abbrev intrinsicAbsoluteGalois
    (F : Type) [Field F] :=
  Gal(SeparableClosure F / F)

abbrev intrinsicAbsoluteUnits
    (F : Type) [Field F] :
    Rep ℤ (intrinsicAbsoluteGalois F) :=
  galoisAmbientUnitsRep F (SeparableClosure F)

abbrev intrinsicAbstractBase
    (F : Type) [Field F] :
    ClosedSubgroup (intrinsicAbsoluteGalois F) :=
  closedFixingSubgroup F (SeparableClosure F)
    (⊥ : IntermediateField F (SeparableClosure F))

noncomputable def intrinsicAbstractBaseEquivAbsolute
    (F : Type) [Field F] :
    (intrinsicAbstractBase F).toSubgroup ≃*
      intrinsicAbsoluteGalois F :=
  (MulEquiv.subgroupCongr (by
    rw [intrinsicAbstractBase,
      closedFixingSubgroup_bot_eq_baseField,
      baseField_toSubgroup])).trans Subgroup.topEquiv

@[simp]
theorem intrinsicAbstractBaseEquivAbsolute_symm_apply_val
    (F : Type) [Field F] (σ : intrinsicAbsoluteGalois F) :
    ((intrinsicAbstractBaseEquivAbsolute F).symm σ).1 = σ := by
  simp [intrinsicAbstractBaseEquivAbsolute]

noncomputable abbrev intrinsicFiniteAbstractBase
    (F : Type) [Field F] :
    FiniteAbstractField (intrinsicAbsoluteGalois F) where
  field := intrinsicAbstractBase F
  finite := by
    rw [intrinsicAbstractBase, closedFixingSubgroup_bot_eq_baseField]
    exact (FiniteAbstractField.base (intrinsicAbsoluteGalois F)).finite

@[simp]
theorem intrinsicFiniteAbstractBase_eq_base
    (F : Type) [Field F] :
    intrinsicFiniteAbstractBase F =
      FiniteAbstractField.base (intrinsicAbsoluteGalois F) := by
  have h := closedFixingSubgroup_bot_eq_baseField F (SeparableClosure F)
  change intrinsicAbstractBase F =
    baseField (intrinsicAbsoluteGalois F) at h
  exact FiniteAbstractField.eq_of_field_eq _ _ h
end LocalClassFieldTheory
end
end


-- ClassFieldTheory.LubinTate.FormalModule.CoefficientEquation
section
noncomputable section

universe u v

namespace LubinTate
namespace SameUniformizer

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]
variable {F : LocalField.{u, v} K} {π : F.valuationSubring}

theorem residueMap_uniformizer_eq_zero
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    F.residueMap π = 0 :=
  (F.toCompleteDVF.residue_eq_zero_iff π).2
    (F.toCompleteDVF.uniformizer_mem_maximalIdeal hπ)

theorem uniformizer_dvd_of_residueMap_eq_zero
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    {a : F.valuationSubring} (ha : F.residueMap a = 0) :
    π ∣ a := by
  have hmem : a ∈ F.maximalIdeal :=
    (F.toCompleteDVF.residue_eq_zero_iff a).1 ha
  have hspan :
      a ∈ Ideal.span ({π} : Set F.valuationSubring) := by
    simpa [F.toCompleteDVF.maximalIdeal_eq_span_uniformizer hπ] using hmem
  exact Ideal.mem_span_singleton.mp hspan

theorem residueMap_uniformizer_pow_eq_zero
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    {r : ℕ} (hr : r ≠ 0) :
    F.residueMap (π ^ r) = 0 := by
  simp [map_pow, residueMap_uniformizer_eq_zero hπ, hr]

theorem isUnit_one_sub_uniformizer_pow
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    {r : ℕ} (hr : r ≠ 0) :
    IsUnit (1 - π ^ r) := by
  apply IsLocalRing.isUnit_one_sub_self_of_mem_nonunits
  intro hunit
  have hresidue_ne : F.residueMap (π ^ r) ≠ 0 :=
    (F.toCompleteDVF.residue_ne_zero_iff_isUnit (π ^ r)).2 hunit
  exact hresidue_ne (residueMap_uniformizer_pow_eq_zero hπ hr)

theorem existsUnique_mul_eq_of_isUnit
    {R : Type*} [CommRing R] {a : R} (ha : IsUnit a) (b : R) :
    ∃! x : R, a * x = b := by
  rcases ha with ⟨u, rfl⟩
  refine ⟨(↑(u⁻¹) : R) * b, by simp, ?_⟩
  intro y hy
  calc
    y = ((↑(u⁻¹) : R) * (u : R)) * y := by simp
    _ = (↑(u⁻¹) : R) * ((u : R) * y) := by rw [mul_assoc]
    _ = (↑(u⁻¹) : R) * b := by rw [hy]

theorem existsUnique_one_sub_uniformizer_pow_mul_eq
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    {r : ℕ} (hr : r ≠ 0) (b : F.valuationSubring) :
    ∃! x : F.valuationSubring, (1 - π ^ r) * x = b :=
  existsUnique_mul_eq_of_isUnit
    (isUnit_one_sub_uniformizer_pow hπ hr) b

end SameUniformizer
end LubinTate

end
end


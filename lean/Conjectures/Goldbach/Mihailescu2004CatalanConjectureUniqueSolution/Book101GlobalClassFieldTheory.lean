import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book094GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book095GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book096LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book097GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Support

-- ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.SupportedPrincipalQuotient
section
open scoped NumberField Classical NNReal ValuativeRel TensorProduct
open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations
open KummerTheory
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type} [Field K] [NumberField K]

def supportedPrincipalIdeleSubgroup
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup
      (IdeleGroup.supportedAt
        (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K)))) :=
  (IdeleGroup.principalSubgroup K).comap
    (IdeleGroup.supportedAt
      (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K)))).subtype

noncomputable def sUnitEquivSupportedPrincipalIdeleSubgroup
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    SUnitGroup (K := K) (S ∪ T) ≃*
      supportedPrincipalIdeleSubgroup (K := K) S T := by
  let f :
      SUnitGroup (K := K) (S ∪ T) →*
        supportedPrincipalIdeleSubgroup (K := K) S T :=
    { toFun := fun x => by
        have hsupp :
            IdeleGroup.principalIdele K (x : Kˣ) ∈
              IdeleGroup.supportedAt
                (K := K)
                (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) := by
          simpa only [Finset.coe_union] using
            (principalIdele_mem_supportedAt_iff_sUnit
              (L := K) (S ∪ T) (x : Kˣ)).2 x.property
        refine ⟨⟨IdeleGroup.principalIdele K (x : Kˣ), hsupp⟩, ?_⟩
        exact ⟨(x : Kˣ), rfl⟩
      map_one' := by
        apply Subtype.ext
        apply Subtype.ext
        simp
      map_mul' := by
        intro x y
        apply Subtype.ext
        apply Subtype.ext
        simp }
  apply MulEquiv.ofBijective f
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply IdeleGroup.principalIdele_injective K
    have h :=
      congrArg
        (fun z :
          supportedPrincipalIdeleSubgroup (K := K) S T =>
            ((z :
                IdeleGroup.supportedAt
                  (K := K)
                  (S ∪ T :
                    Set (HeightOneSpectrum (𝓞 K)))) :
              IdeleGroup K))
        hxy
    exact h
  · intro y
    obtain ⟨x, hx⟩ := y.property
    have hsupp :
        IdeleGroup.principalIdele K x ∈
          IdeleGroup.supportedAt
            (K := K)
            (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) := by
      rw [hx]
      exact y.1.property
    have hxS : x ∈ SUnitGroup (K := K) (S ∪ T) := by
      apply
        (principalIdele_mem_supportedAt_iff_sUnit
          (L := K) (S ∪ T) x).1
      simpa only [Finset.coe_union] using hsupp
    refine ⟨⟨x, hxS⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hx

@[simp]
theorem sUnitEquivSupportedPrincipalIdeleSubgroup_coe
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (x : SUnitGroup (K := K) (S ∪ T)) :
    (((sUnitEquivSupportedPrincipalIdeleSubgroup
          (K := K) S T x :
        supportedPrincipalIdeleSubgroup (K := K) S T) :
      IdeleGroup.supportedAt
        (K := K)
        (S ∪ T : Set (HeightOneSpectrum (𝓞 K)))) :
      IdeleGroup K) =
        IdeleGroup.principalIdele K (x : Kˣ) :=
  rfl

def sUnitPrincipalIdelePowerSubgroup
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (SUnitGroup (K := K) (S ∪ T)) :=
  (principalIdelePowerLocalUnitSubgroup (K := K) n S T).comap
    (SUnitGroup (K := K) (S ∪ T)).subtype

theorem sUnitPrincipalIdelePowerSubgroup_map
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    (sUnitPrincipalIdelePowerSubgroup (K := K) n S T).map
        (sUnitEquivSupportedPrincipalIdeleSubgroup
          (K := K) S T).toMonoidHom =
      (supportedIdelePowerLocalUnitSubgroup
        (K := K) n S T).subgroupOf
          (supportedPrincipalIdeleSubgroup (K := K) S T) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' :
      IdeleGroup.principalIdele K (y : Kˣ) ∈
        idelePowerLocalUnitSubgroup (K := K) n S T := by
      exact hy
    show
      (((sUnitEquivSupportedPrincipalIdeleSubgroup
            (K := K) S T y :
          supportedPrincipalIdeleSubgroup (K := K) S T) :
        IdeleGroup.supportedAt
          (K := K)
          (S ∪ T : Set (HeightOneSpectrum (𝓞 K)))) :
        IdeleGroup K) ∈
          idelePowerLocalUnitSubgroup (K := K) n S T
    rw [sUnitEquivSupportedPrincipalIdeleSubgroup_coe]
    exact hy'
  · intro hx
    let e :=
      sUnitEquivSupportedPrincipalIdeleSubgroup
        (K := K) S T
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    have hx' :
        e (e.symm x) ∈
          (supportedIdelePowerLocalUnitSubgroup
            (K := K) n S T).subgroupOf
              (supportedPrincipalIdeleSubgroup (K := K) S T) := by
      rw [e.apply_symm_apply]
      exact hx
    change
      IdeleGroup.principalIdele K ((e.symm x : _) : Kˣ) ∈
        idelePowerLocalUnitSubgroup (K := K) n S T
    have hxIdele :
        (((e (e.symm x) :
              supportedPrincipalIdeleSubgroup (K := K) S T) :
            IdeleGroup.supportedAt
              (K := K)
              (S ∪ T : Set (HeightOneSpectrum (𝓞 K)))) :
          IdeleGroup K) ∈
            idelePowerLocalUnitSubgroup (K := K) n S T := by
      exact hx'
    rw [sUnitEquivSupportedPrincipalIdeleSubgroup_coe] at hxIdele
    exact hxIdele

noncomputable def
    sUnitPrincipalIdelePowerQuotientEquivSupportedPrincipalQuotient
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    SUnitGroup (K := K) (S ∪ T) ⧸
        sUnitPrincipalIdelePowerSubgroup (K := K) n S T ≃*
      supportedPrincipalIdeleSubgroup (K := K) S T ⧸
        (supportedIdelePowerLocalUnitSubgroup
          (K := K) n S T).subgroupOf
            (supportedPrincipalIdeleSubgroup (K := K) S T) :=
  QuotientGroup.congr
    (sUnitPrincipalIdelePowerSubgroup (K := K) n S T)
    ((supportedIdelePowerLocalUnitSubgroup
      (K := K) n S T).subgroupOf
        (supportedPrincipalIdeleSubgroup (K := K) S T))
    (sUnitEquivSupportedPrincipalIdeleSubgroup
      (K := K) S T)
    (sUnitPrincipalIdelePowerSubgroup_map
      (K := K) n S T)

theorem card_supportedPrincipalQuotient_eq_sUnitPrincipalQuotient
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Nat.card
        (supportedPrincipalIdeleSubgroup (K := K) S T ⧸
          (supportedIdelePowerLocalUnitSubgroup
            (K := K) n S T).subgroupOf
              (supportedPrincipalIdeleSubgroup (K := K) S T)) =
      Nat.card
        (SUnitGroup (K := K) (S ∪ T) ⧸
          sUnitPrincipalIdelePowerSubgroup (K := K) n S T) :=
  Nat.card_congr
    (sUnitPrincipalIdelePowerQuotientEquivSupportedPrincipalQuotient
      (K := K) n S T).symm.toEquiv

def supportedIdeleClassPowerDenominator
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup
      (IdeleGroup.supportedAt
        (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K)))) :=
  supportedIdelePowerLocalUnitSubgroup (K := K) n S T ⊔
    supportedPrincipalIdeleSubgroup (K := K) S T

section SupportedClassQuotient

local instance supportedClassQuotient_isMulCommutative :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

def supportedIdeleToClassPowerQuotient
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    IdeleGroup.supportedAt
          (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) →*
      IdeleClassPowerLocalUnitQuotient (K := K) n S T :=
  (QuotientGroup.mk'
      (ideleClassPowerLocalUnitSubgroup (K := K) n S T)).comp
    ((QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)).comp
      (IdeleGroup.supportedAt
        (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K)))).subtype)

theorem supportedIdeleToClassPowerQuotient_ker
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    (supportedIdeleToClassPowerQuotient
      (K := K) n S T).ker =
      supportedIdeleClassPowerDenominator (K := K) n S T := by
  let U :=
    IdeleGroup.supportedAt
      (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K)))
  let H :=
    supportedIdelePowerLocalUnitSubgroup (K := K) n S T
  let P := supportedPrincipalIdeleSubgroup (K := K) S T
  ext x
  rw [MonoidHom.mem_ker]
  change
    QuotientGroup.mk'
        (ideleClassPowerLocalUnitSubgroup (K := K) n S T)
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) (x : IdeleGroup K)) = 1 ↔
      x ∈ H ⊔ P
  constructor
  · intro hx
    have hxClass :
        QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            (x : IdeleGroup K) ∈
          ideleClassPowerLocalUnitSubgroup (K := K) n S T :=
      (QuotientGroup.eq_one_iff _).mp hx
    rcases hxClass with ⟨h, hh, heq⟩
    have hhU :
        h ∈ U :=
      idelePowerLocalUnitSubgroup_le_supportedAt
        (K := K) n S T hh
    let hU : U := ⟨h, hhU⟩
    have hpDiv :
        (x : IdeleGroup K) / h ∈
          IdeleGroup.principalSubgroup K := by
      have hpInv :
          h / (x : IdeleGroup K) ∈
            IdeleGroup.principalSubgroup K :=
        (QuotientGroup.eq_iff_div_mem).mp heq
      simpa [div_eq_mul_inv, mul_comm] using
        (IdeleGroup.principalSubgroup K).inv_mem hpInv
    let pU : U := x / hU
    have hpU : pU ∈ P := by
      exact hpDiv
    apply Subgroup.mem_sup.mpr
    refine ⟨hU, hh, pU, hpU, ?_⟩
    simp [pU]
  · intro hx
    apply (QuotientGroup.eq_one_iff _).mpr
    rcases Subgroup.mem_sup.mp hx with
      ⟨h, hh, p, hp, rfl⟩
    have hhClass :
        QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            (h : IdeleGroup K) ∈
          ideleClassPowerLocalUnitSubgroup (K := K) n S T := by
      exact ⟨(h : IdeleGroup K), hh, rfl⟩
    have hpOne :
        QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            (p : IdeleGroup K) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hp
    have hmul :
        QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            ((h * p : U) : IdeleGroup K) =
          QuotientGroup.mk'
              (IdeleGroup.principalSubgroup K)
              (h : IdeleGroup K) *
            QuotientGroup.mk'
              (IdeleGroup.principalSubgroup K)
              (p : IdeleGroup K) := by
      simp
    rw [hmul, hpOne]
    exact
      (ideleClassPowerLocalUnitSubgroup (K := K) n S T).mul_mem
        hhClass
        (ideleClassPowerLocalUnitSubgroup (K := K) n S T).one_mem

theorem supportedIdeleToClassPowerQuotient_surjective
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hLarge :
      IdeleGroup.supportedAt
            (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤) :
    Function.Surjective
      (supportedIdeleToClassPowerQuotient
        (K := K) n S T) := by
  intro q
  refine q.inductionOn' ?_
  intro c
  refine c.inductionOn' ?_
  intro a
  have ha :
      a ∈
        IdeleGroup.supportedAt
              (K := K) (S ∪ T :
                Set (HeightOneSpectrum (𝓞 K))) ⊔
            IdeleGroup.principalSubgroup K := by
    rw [hLarge]
    exact Subgroup.mem_top a
  rcases Subgroup.mem_sup.mp ha with
    ⟨u, hu, p, hp, hup⟩
  refine ⟨⟨u, hu⟩, ?_⟩
  change
    QuotientGroup.mk'
        (ideleClassPowerLocalUnitSubgroup (K := K) n S T)
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) u) =
      QuotientGroup.mk'
        (ideleClassPowerLocalUnitSubgroup (K := K) n S T)
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a)
  rw [← hup, map_mul]
  have hpOne :
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) p = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hp
  rw [hpOne]
  simp

noncomputable def
    supportedIdeleClassPowerQuotientEquiv
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hLarge :
      IdeleGroup.supportedAt
            (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤) :
    IdeleGroup.supportedAt
          (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) ⧸
        supportedIdeleClassPowerDenominator (K := K) n S T ≃*
      IdeleClassPowerLocalUnitQuotient (K := K) n S T :=
  (QuotientGroup.quotientMulEquivOfEq
      (supportedIdeleToClassPowerQuotient_ker
        (K := K) n S T).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (supportedIdeleToClassPowerQuotient
        (K := K) n S T)
      (supportedIdeleToClassPowerQuotient_surjective
        (K := K) n S T hLarge))

theorem card_ideleClassPowerLocalUnitQuotient_eq_supported
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hLarge :
      IdeleGroup.supportedAt
            (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤) :
    Nat.card
        (IdeleClassPowerLocalUnitQuotient (K := K) n S T) =
      Nat.card
        (IdeleGroup.supportedAt
              (K := K) (S ∪ T :
                Set (HeightOneSpectrum (𝓞 K))) ⧸
          supportedIdeleClassPowerDenominator (K := K) n S T) :=
  Nat.card_congr
    (supportedIdeleClassPowerQuotientEquiv
      (K := K) n S T hLarge).symm.toEquiv

end SupportedClassQuotient

theorem card_supportedPrincipalQuotient_mul_card_supportedClassQuotient
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Nat.card
          (supportedPrincipalIdeleSubgroup (K := K) S T ⧸
            (supportedIdelePowerLocalUnitSubgroup (K := K) n S T).subgroupOf
              (supportedPrincipalIdeleSubgroup (K := K) S T)) *
        Nat.card
          (IdeleGroup.supportedAt
                (K := K) (S ∪ T :
                  Set (HeightOneSpectrum (𝓞 K))) ⧸
            supportedIdeleClassPowerDenominator (K := K) n S T) =
      Nat.card
        (IdeleGroup.supportedAt
              (K := K) (S ∪ T :
                Set (HeightOneSpectrum (𝓞 K))) ⧸
          supportedIdelePowerLocalUnitSubgroup (K := K) n S T) := by
  let U :=
    IdeleGroup.supportedAt
      (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K)))
  let H :=
    supportedIdelePowerLocalUnitSubgroup (K := K) n S T
  let P := supportedPrincipalIdeleSubgroup (K := K) S T
  change
    (H.subgroupOf P).index * (H ⊔ P).index = H.index
  have h :=
    Subgroup.relIndex_mul_index
      (H := H) (K := H ⊔ P) le_sup_left
  rw [Subgroup.relIndex_sup_left P H] at h
  exact h

theorem card_supportedPrincipalQuotient_mul_card_ideleClassQuotient
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hLarge :
      IdeleGroup.supportedAt
            (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤) :
    Nat.card
          (supportedPrincipalIdeleSubgroup (K := K) S T ⧸
            (supportedIdelePowerLocalUnitSubgroup (K := K) n S T).subgroupOf
              (supportedPrincipalIdeleSubgroup (K := K) S T)) *
        Nat.card
          (IdeleClassPowerLocalUnitQuotient (K := K) n S T) =
      Nat.card
        (IdeleGroup.supportedAt
              (K := K) (S ∪ T :
                Set (HeightOneSpectrum (𝓞 K))) ⧸
          supportedIdelePowerLocalUnitSubgroup (K := K) n S T) := by
  rw [
    card_ideleClassPowerLocalUnitQuotient_eq_supported
      (K := K) n S T hLarge]
  exact
    card_supportedPrincipalQuotient_mul_card_supportedClassQuotient
      (K := K) n S T

theorem card_sUnitPrincipalQuotient_mul_card_ideleClassQuotient
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hLarge :
      IdeleGroup.supportedAt
            (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤) :
    Nat.card
          (SUnitGroup (K := K) (S ∪ T) ⧸
            sUnitPrincipalIdelePowerSubgroup (K := K) n S T) *
        Nat.card
          (IdeleClassPowerLocalUnitQuotient (K := K) n S T) =
      Nat.card
        (IdeleGroup.supportedAt
              (K := K) (S ∪ T :
                Set (HeightOneSpectrum (𝓞 K))) ⧸
          supportedIdelePowerLocalUnitSubgroup (K := K) n S T) := by
  rw [
    ← card_supportedPrincipalQuotient_eq_sUnitPrincipalQuotient
      (K := K) n S T]
  exact
    card_supportedPrincipalQuotient_mul_card_ideleClassQuotient
      (K := K) n S T hLarge

end GlobalClassFieldTheory.ClassFieldAxiom
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FiniteGaloisRealizationCore
section
open scoped NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open AlgebraicNumberTheory
open LocalClassFieldTheory
open RamificationTheory

variable
    (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

noncomputable def numberFieldTowerLowerEmbedding :
    K →ₐ[ℚ] SeparableClosure ℚ :=
  (numberFieldSeparableClosureEmbedding L).comp
    (IsScalarTower.toAlgHom ℚ K L)

def numberFieldTowerBaseField :
    IntermediateField ℚ (SeparableClosure ℚ) :=
  (numberFieldTowerLowerEmbedding K L).fieldRange

omit [FiniteDimensional K L] [IsGalois K L] in

theorem numberFieldTowerBaseField_le_topField :
    numberFieldTowerBaseField K L ≤
      numberFieldInRationalSeparableClosure L := by
  intro x hx
  rcases hx with ⟨y, rfl⟩
  exact ⟨algebraMap K L y, rfl⟩

noncomputable instance numberFieldTowerBaseFieldAlgebra :
    Algebra (numberFieldTowerBaseField K L)
      (numberFieldInRationalSeparableClosure L) :=
  (IntermediateField.inclusion
    (numberFieldTowerBaseField_le_topField K L)).toRingHom.toAlgebra

instance numberFieldTowerBaseFieldScalarTower :
    IsScalarTower ℚ (numberFieldTowerBaseField K L)
      (numberFieldInRationalSeparableClosure L) :=
  IsScalarTower.of_algebraMap_eq' rfl

noncomputable instance numberFieldTowerBaseField_finiteDimensional :
    FiniteDimensional ℚ (numberFieldTowerBaseField K L) :=
  (numberFieldTowerLowerEmbedding K L).equivFieldRange.toLinearEquiv.finiteDimensional

noncomputable instance numberFieldTowerBaseField_numberField :
    NumberField (numberFieldTowerBaseField K L) :=
  NumberField.of_module_finite ℚ (numberFieldTowerBaseField K L)

noncomputable instance numberFieldTowerTopField_finiteDimensional :
    FiniteDimensional (numberFieldTowerBaseField K L)
      (numberFieldInRationalSeparableClosure L) :=
  FiniteDimensional.right ℚ
    (numberFieldTowerBaseField K L)
    (numberFieldInRationalSeparableClosure L)

omit [FiniteDimensional K L] [IsGalois K L] in

@[simp]
theorem numberFieldTowerFieldRangeEquiv_algebraMap (x : K) :
    (numberFieldSeparableClosureEmbedding L).equivFieldRange
        (algebraMap K L x) =
      algebraMap (numberFieldTowerBaseField K L)
        (numberFieldInRationalSeparableClosure L)
        ((numberFieldTowerLowerEmbedding K L).equivFieldRange x) := by
  rfl

noncomputable instance numberFieldTowerTopField_isGalois :
    IsGalois (numberFieldTowerBaseField K L)
      (numberFieldInRationalSeparableClosure L) := by
  let _ : Algebra
      (numberFieldTowerLowerEmbedding K L).fieldRange
      (numberFieldSeparableClosureEmbedding L).fieldRange :=
    numberFieldTowerBaseFieldAlgebra K L
  exact
    IsGalois.of_equiv_equiv
      (F := K) (E := L)
      (M := (numberFieldTowerLowerEmbedding K L).fieldRange)
      (N := (numberFieldSeparableClosureEmbedding L).fieldRange)
      (f :=
        (numberFieldTowerLowerEmbedding K L).equivFieldRange.toRingEquiv)
      (g :=
        (numberFieldSeparableClosureEmbedding L).equivFieldRange.toRingEquiv)
      (by
        apply RingHom.ext
        intro x
        exact
          (numberFieldTowerFieldRangeEquiv_algebraMap K L x).symm)

def numberFieldTowerBaseSubgroup :
    ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
  closedFixingSubgroup ℚ (SeparableClosure ℚ)
    (numberFieldTowerBaseField K L)

def numberFieldTowerTopSubgroup :
    ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
  closedFixingSubgroup ℚ (SeparableClosure ℚ)
    (numberFieldInRationalSeparableClosure L)

omit [FiniteDimensional K L] [IsGalois K L] in

theorem numberFieldTowerTopSubgroup_le_baseSubgroup :
    (numberFieldTowerTopSubgroup L).toSubgroup ≤
      (numberFieldTowerBaseSubgroup K L).toSubgroup := by
  change
    (numberFieldInRationalSeparableClosure L).fixingSubgroup ≤
      (numberFieldTowerBaseField K L).fixingSubgroup
  exact
    (numberFieldTowerBaseField K L).fixingSubgroup_le
      (numberFieldTowerBaseField_le_topField K L)

noncomputable def numberFieldTowerSeparableClosureEquiv :
    let i := numberFieldTowerLowerEmbedding K L
    letI : Algebra K (SeparableClosure ℚ) :=
      i.toRingHom.toAlgebra
    SeparableClosure K ≃ₐ[K] SeparableClosure ℚ := by
  dsimp only
  let i := numberFieldTowerLowerEmbedding K L
  let _ : Algebra K (SeparableClosure ℚ) :=
    i.toRingHom.toAlgebra
  letI : IsScalarTower ℚ K (SeparableClosure ℚ) :=
    IsScalarTower.of_algebraMap_eq' i.comp_algebraMap.symm
  letI : Algebra.IsSeparable K (SeparableClosure ℚ) :=
    Algebra.isSeparable_tower_top_of_isSeparable
      ℚ K (SeparableClosure ℚ)
  letI : IsSepClosure K (SeparableClosure ℚ) :=
    ⟨inferInstance, inferInstance⟩
  exact
    IsSepClosure.equiv K
      (SeparableClosure K) (SeparableClosure ℚ)

noncomputable abbrev numberFieldTowerSeparableClosureBaseAlgebra :
    Algebra K (SeparableClosure ℚ) :=
  (numberFieldTowerLowerEmbedding K L).toRingHom.toAlgebra

noncomputable abbrev numberFieldTowerSeparableClosureTopAlgebra :
    Algebra L (SeparableClosure ℚ) :=
  (numberFieldSeparableClosureEmbedding L).toRingHom.toAlgebra

omit [FiniteDimensional K L] [IsGalois K L] in

theorem numberFieldTowerSeparableClosureBaseScalarTower :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    IsScalarTower ℚ K (SeparableClosure ℚ) := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  exact
    IsScalarTower.of_algebraMap_eq'
      (numberFieldTowerLowerEmbedding K L).comp_algebraMap.symm

theorem numberFieldTowerSeparableClosureTopScalarTower :
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    IsScalarTower ℚ L (SeparableClosure ℚ) := by
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  exact
    IsScalarTower.of_algebraMap_eq'
      (numberFieldSeparableClosureEmbedding L).comp_algebraMap.symm

theorem numberFieldSeparableClosureTop_isGalois :
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    IsGalois L (SeparableClosure ℚ) := by
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let : IsScalarTower ℚ L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopScalarTower L
  let : Algebra.IsSeparable L (SeparableClosure ℚ) :=
    Algebra.isSeparable_tower_top_of_isSeparable
      ℚ L (SeparableClosure ℚ)
  let : IsSepClosure L (SeparableClosure ℚ) :=
    ⟨inferInstance, inferInstance⟩
  exact
    IsGalois.of_algEquiv
      (IsSepClosure.equiv L
        (SeparableClosure L) (SeparableClosure ℚ))

theorem
    numberFieldCyclotomicZHatCompositumSeparableClosureScalarTower :
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    IsScalarTower L
      (numberFieldCyclotomicZHatCompositum L)
      (SeparableClosure ℚ) := by
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  exact IsScalarTower.of_algebraMap_eq' rfl

omit [FiniteDimensional K L] [IsGalois K L] in

theorem numberFieldTowerSeparableClosureScalarTower :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    IsScalarTower K L (SeparableClosure ℚ) := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  exact IsScalarTower.of_algebraMap_eq' rfl

omit [FiniteDimensional K L] [IsGalois K L] in

theorem numberFieldTowerSeparableClosure_isGalois :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    IsGalois K (SeparableClosure ℚ) := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  exact
    IsGalois.of_algEquiv
      (numberFieldTowerSeparableClosureEquiv K L)

noncomputable def numberFieldTowerSeparableClosureRestriction :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    Gal(SeparableClosure ℚ / K) →ₜ*
      Gal(L / K) := by
  letI : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let _ : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let _ : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  let eL : L →ₐ[K] SeparableClosure ℚ :=
    IsScalarTower.toAlgHom K L (SeparableClosure ℚ)
  let E : IntermediateField K (SeparableClosure ℚ) :=
    eL.fieldRange
  letI : FiniteDimensional K E :=
    eL.equivFieldRange.toLinearEquiv.finiteDimensional
  letI : IsGalois K E :=
    IsGalois.of_algEquiv eL.equivFieldRange
  let c :
      Gal(L / K) ≃*
        Gal(E / K) :=
    AlgEquiv.autCongr eL.equivFieldRange
  let rE :
      Gal(SeparableClosure ℚ / K) →*
        Gal(E / K) :=
    AlgEquiv.restrictNormalHom E
  refine
    { toMonoidHom :=
        AlgEquiv.restrictNormalHom L
      continuous_toFun := ?_ }
  have hrE : Continuous rE :=
    InfiniteGalois.restrictNormalHom_continuous E
  have hc : Continuous c.symm :=
    continuous_of_discreteTopology
  apply (hc.comp hrE).congr
  intro σ
  apply AlgEquiv.ext
  intro x
  apply eL.injective
  change
    eL
        (((AlgEquiv.autCongr eL.equivFieldRange).symm
          (AlgEquiv.restrictNormalHom E σ)) x) =
      eL ((AlgEquiv.restrictNormalHom L σ) x)
  have he (y : E) :
      eL (eL.equivFieldRange.symm y) = E.val y := by
    exact
      congrArg Subtype.val
        (eL.equivFieldRange.apply_symm_apply y)
  calc
    eL
          (((AlgEquiv.autCongr eL.equivFieldRange).symm
            (AlgEquiv.restrictNormalHom E σ)) x) =
        E.val
          ((AlgEquiv.restrictNormalHom E σ)
            (eL.equivFieldRange x)) := by
      simpa only [AlgEquiv.autCongr_symm,
        AlgEquiv.autCongr_apply, AlgEquiv.trans_apply,
        AlgEquiv.symm_symm] using
        he
          ((AlgEquiv.restrictNormalHom E σ)
            (eL.equivFieldRange x))
    _ = σ (eL x) := by
      exact
        AlgEquiv.restrictNormal_commutes σ E
          (eL.equivFieldRange x)
    _ = eL ((AlgEquiv.restrictNormalHom L σ) x) := by
      exact
        (AlgEquiv.restrictNormal_commutes σ L x).symm

@[simp]
theorem numberFieldTowerSeparableClosureRestriction_apply
    (σ :
      letI : Algebra K (SeparableClosure ℚ) :=
        numberFieldTowerSeparableClosureBaseAlgebra K L
      letI : Algebra L (SeparableClosure ℚ) :=
        numberFieldTowerSeparableClosureTopAlgebra L
      letI : IsScalarTower K L (SeparableClosure ℚ) :=
        numberFieldTowerSeparableClosureScalarTower K L
      Gal(SeparableClosure ℚ / K)) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    numberFieldTowerSeparableClosureRestriction K L σ =
      AlgEquiv.restrictNormalHom L σ := by
  let _ : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let _ : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let _ : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  change
    (numberFieldTowerSeparableClosureRestriction K L).toMonoidHom σ =
      AlgEquiv.restrictNormalHom L σ
  rfl

theorem numberFieldTowerSeparableClosureRestriction_surjective :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    Function.Surjective
      (numberFieldTowerSeparableClosureRestriction K L) := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  let _ : IsGalois K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosure_isGalois K L
  intro τ
  obtain ⟨σ, hσ⟩ :=
    AlgEquiv.restrictNormalHom_surjective
      (F := K) (K₁ := L) (E := SeparableClosure ℚ) τ
  refine ⟨σ, ?_⟩
  rw [numberFieldTowerSeparableClosureRestriction_apply]
  exact hσ

noncomputable def numberFieldTowerSeparableClosureToBaseSubgroup :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    Gal(SeparableClosure ℚ / K) →*
      (numberFieldTowerBaseSubgroup K L).toSubgroup := by
  letI : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let res : Gal(SeparableClosure ℚ / K) →*
      Gal(SeparableClosure ℚ / ℚ) :=
    AlgEquiv.restrictScalarsHom (R := ℚ)
  refine res.codRestrict
    (numberFieldTowerBaseSubgroup K L).toSubgroup ?_
  intro σ
  change
    AlgEquiv.restrictScalars ℚ σ ∈
      (numberFieldTowerBaseField K L).fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := hx
  exact σ.commutes y

noncomputable def numberFieldTowerSeparableClosureEquivBaseSubgroup :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    Gal(SeparableClosure ℚ / K) ≃*
      (numberFieldTowerBaseSubgroup K L).toSubgroup := by
  letI : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  refine
    { toFun := numberFieldTowerSeparableClosureToBaseSubgroup K L
      invFun := fun τ =>
        { τ.1 with
          commutes' := fun x => ?_ }
      left_inv := ?_
      right_inv := ?_
      map_mul' := map_mul
        (numberFieldTowerSeparableClosureToBaseSubgroup K L) }
  · have hτ :
        ∀ z ∈ numberFieldTowerBaseField K L,
          τ.1 z = z := by
      exact
        (IntermediateField.mem_fixingSubgroup_iff
          (numberFieldTowerBaseField K L) τ.1).1 τ.2
    exact
      hτ
        (numberFieldTowerLowerEmbedding K L x)
        ⟨x, rfl⟩
  · intro σ
    apply AlgEquiv.ext
    intro x
    simp [numberFieldTowerSeparableClosureToBaseSubgroup,
      AlgEquiv.restrictScalars]
  · intro τ
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    simp [numberFieldTowerSeparableClosureToBaseSubgroup,
      AlgEquiv.restrictScalars]

omit [FiniteDimensional K L] [IsGalois K L] in

@[simp]
theorem numberFieldTowerSeparableClosureEquivBaseSubgroup_apply_coe
    (σ :
      letI : Algebra K (SeparableClosure ℚ) :=
        numberFieldTowerSeparableClosureBaseAlgebra K L
      Gal(SeparableClosure ℚ / K)) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    ((numberFieldTowerSeparableClosureEquivBaseSubgroup K L σ :
        (numberFieldTowerBaseSubgroup K L).toSubgroup) :
      Gal(SeparableClosure ℚ / ℚ)) =
      AlgEquiv.restrictScalars ℚ σ := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  change
    (numberFieldTowerSeparableClosureToBaseSubgroup K L σ).1 =
      AlgEquiv.restrictScalars ℚ σ
  apply AlgEquiv.ext
  intro x
  simp [numberFieldTowerSeparableClosureToBaseSubgroup, AlgEquiv.restrictScalars]

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FiniteGaloisRealizationSubextension
section
open scoped NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open CyclicCohomology
open AlgebraicNumberTheory
open LocalClassFieldTheory
open RamificationTheory

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

theorem numberFieldTowerExtensionSubgroup_normal :
    (extensionSubgroup
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)).Normal := by
  let j := numberFieldSeparableClosureEmbedding L
  let i :=
    j.comp (IsScalarTower.toAlgHom ℚ K L)
  let : Algebra K (SeparableClosure ℚ) :=
    i.toRingHom.toAlgebra
  let e := numberFieldTowerSeparableClosureEquiv K L
  change
    (extensionSubgroup
      (closedFixingSubgroup ℚ (SeparableClosure ℚ)
        (AlgHom.fieldRange i))
      (closedFixingSubgroup ℚ (SeparableClosure ℚ)
        (AlgHom.fieldRange j))
      _).Normal
  exact
    ambientEmbeddedExtensionSubgroup_normal
      ℚ K L j e

theorem numberFieldTowerExtensionQuotient_finite :
    letI :=
      numberFieldTowerExtensionSubgroup_normal K L
    Finite
      ((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
        extensionSubgroup
          (numberFieldTowerBaseSubgroup K L)
          (numberFieldTowerTopSubgroup L)
          (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) := by
  let j := numberFieldSeparableClosureEmbedding L
  let i :=
    j.comp (IsScalarTower.toAlgHom ℚ K L)
  let : Algebra K (SeparableClosure ℚ) :=
    i.toRingHom.toAlgebra
  let e := numberFieldTowerSeparableClosureEquiv K L
  change
    Finite
      ((closedFixingSubgroup ℚ (SeparableClosure ℚ)
          (AlgHom.fieldRange i)).toSubgroup ⧸
        extensionSubgroup
          (closedFixingSubgroup ℚ (SeparableClosure ℚ)
            (AlgHom.fieldRange i))
          (closedFixingSubgroup ℚ (SeparableClosure ℚ)
            (AlgHom.fieldRange j))
          _)
  exact
    ambientEmbeddedExtensionQuotient_finite
      ℚ K L j e

noncomputable def numberFieldTowerFiniteGaloisSubextension :
    FiniteGaloisSubextension
      (numberFieldTowerBaseSubgroup K L) where
  field := numberFieldTowerTopSubgroup L
  below := numberFieldTowerTopSubgroup_le_baseSubgroup K L
  normal := numberFieldTowerExtensionSubgroup_normal K L
  finite := by
    let :=
      numberFieldTowerExtensionSubgroup_normal K L
    exact numberFieldTowerExtensionQuotient_finite K L

noncomputable abbrev numberFieldTowerFiniteAbstractField :
    FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) where
  field := numberFieldTowerBaseSubgroup K L
  finite := by
    simpa only [numberFieldTowerBaseSubgroup,
      numberFieldTowerBaseField] using
      (ambientEmbeddedAbsoluteQuotientFinite
        ℚ K (numberFieldTowerLowerEmbedding K L))

omit [FiniteDimensional K L] [IsGalois K L] in

theorem numberFieldTowerBaseSubgroup_isOpen :
    IsOpen
      ((numberFieldTowerBaseSubgroup K L :
          ClosedSubgroup
            (Gal(SeparableClosure ℚ / ℚ))) :
        Set (Gal(SeparableClosure ℚ / ℚ))) :=
  abstractFiniteClosedSubgroup_isOpen
    ℚ (SeparableClosure ℚ)
    (numberFieldTowerBaseSubgroup K L)
    (numberFieldTowerFiniteAbstractField K L).finite

noncomputable def
    numberFieldTowerExtensionQuotientEquivGaloisGroup :
    (numberFieldTowerFiniteGaloisSubextension K L).extensionQuotient ≃*
      Gal(L / K) := by
  let j := numberFieldSeparableClosureEmbedding L
  let i :=
    j.comp (IsScalarTower.toAlgHom ℚ K L)
  letI : Algebra K (SeparableClosure ℚ) :=
    i.toRingHom.toAlgebra
  let e := numberFieldTowerSeparableClosureEquiv K L
  let H₀ :=
    closedFixingSubgroup ℚ (SeparableClosure ℚ)
      (AlgHom.fieldRange i)
  let J₀ :=
    closedFixingSubgroup ℚ (SeparableClosure ℚ)
      (AlgHom.fieldRange j)
  let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
    change j.fieldRange.fixingSubgroup ≤ i.fieldRange.fixingSubgroup
    apply i.fieldRange.fixingSubgroup_le
    intro x hx
    rcases hx with ⟨y, rfl⟩
    exact ⟨algebraMap K L y, rfl⟩
  letI : (extensionSubgroup H₀ J₀ hJH).Normal :=
    ambientEmbeddedExtensionSubgroup_normal
      ℚ K L j e
  change
    (H₀.toSubgroup ⧸ extensionSubgroup H₀ J₀ hJH) ≃*
      Gal(L / K)
  exact
    ambientEmbeddedExtensionQuotientEquivGaloisGroup
      ℚ K L j e

theorem
    numberFieldTowerExtensionQuotientEquivGaloisGroup_mk_baseSubgroupEquiv
    (σ :
      letI : Algebra K (SeparableClosure ℚ) :=
        numberFieldTowerSeparableClosureBaseAlgebra K L
      Gal(SeparableClosure ℚ / K)) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    letI :=
      numberFieldTowerExtensionSubgroup_normal K L
    numberFieldTowerExtensionQuotientEquivGaloisGroup K L
        (QuotientGroup.mk
          (numberFieldTowerSeparableClosureEquivBaseSubgroup
            K L σ)) =
      AlgEquiv.restrictNormalHom L σ := by
  let j :=
    numberFieldSeparableClosureEmbedding L
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  let e :=
    numberFieldTowerSeparableClosureEquiv K L
  let :=
    numberFieldTowerExtensionSubgroup_normal K L
  apply AlgEquiv.ext
  intro x
  apply j.injective
  calc
    j
        (numberFieldTowerExtensionQuotientEquivGaloisGroup K L
          (QuotientGroup.mk
            (numberFieldTowerSeparableClosureEquivBaseSubgroup
              K L σ)) x) =
        (numberFieldTowerSeparableClosureEquivBaseSubgroup
          K L σ).1.1 (j x) := by
      convert
        (ambientEmbeddedExtensionQuotientEquivGaloisGroup_mk_apply
          ℚ K L j e
          (numberFieldTowerSeparableClosureEquivBaseSubgroup
            K L σ) x) using 1; rfl
    _ = σ (j x) := rfl
    _ =
        j
          ((AlgEquiv.restrictNormalHom L σ) x) := by
      exact
        (AlgEquiv.restrictNormal_commutes σ L x).symm

end Reciprocity
end GlobalClassFieldTheory

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

noncomputable def numberFieldTowerFiniteAbelianSubextension
    [hAbelian : IsAbelianGalois K L] :
    FiniteAbelianSubextension
      (numberFieldTowerBaseSubgroup K L) := by
  letI : IsGalois K L := hAbelian.toIsGalois
  exact
    { toFiniteGaloisExtension :=
        numberFieldTowerFiniteGaloisSubextension K L
      commutative := by
        let e :=
          numberFieldTowerExtensionQuotientEquivGaloisGroup K L
        exact
          { is_comm :=
              ⟨fun x y => by
                apply e.injective
                rw [map_mul, map_mul]
                exact
                  hAbelian.toIsMulCommutative.is_comm.comm
                    (e x) (e y)⟩ } }

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FiniteGaloisRealizationNormQuotient
section
open scoped NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open CyclicCohomology
open AlgebraicNumberTheory
open LocalClassFieldTheory
open RamificationTheory

public noncomputable abbrev towerNormIdeleClassCommGroup
    (F : Type) [Field F] [NumberField F] :
    CommGroup (IdeleClassGroup F) :=
  QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup F)

noncomputable local instance instanceFiniteGaloisRealizationNormQuotient1TowerNormIdeleClassCommGroup :
    CatalanProofSupport.instanceType (@towerNormIdeleClassCommGroup) := @towerNormIdeleClassCommGroup


noncomputable local instance towerNormIdeleClassIsMulCommutative
    (F : Type) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance towerNormIdeleClassSubgroupNormal
    (F : Type) [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) : N.Normal :=
  N.normal_of_isMulCommutative

noncomputable local instance towerNormIdeleClassNormQuotientCommGroup
    (F E : Type) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [FiniteDimensional F E] :
    CommGroup
      (IdeleClassGroup F ⧸ (OrdinaryIdeleClass.normToBase F E).range) :=
  QuotientGroup.Quotient.commGroup (OrdinaryIdeleClass.normToBase F E).range

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

omit [FiniteDimensional K L] [IsGalois K L] in

theorem numberFieldTowerAbstractBaseField_eq :
    abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L) =
      numberFieldTowerBaseField K L :=
  InfiniteGalois.fixedField_fixingSubgroup
    (numberFieldTowerBaseField K L)

noncomputable def numberFieldTowerAbstractBaseFieldEquiv :
    K ≃ₐ[ℚ]
      abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L) :=
  (numberFieldTowerLowerEmbedding K L).equivFieldRange.trans
    (IntermediateField.equivOfEq
      (numberFieldTowerAbstractBaseField_eq K L).symm)

noncomputable local instance towerNormAbstractBaseFixedFieldFiniteDimensional :
    FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L)) :=
  (numberFieldTowerAbstractBaseFieldEquiv K L).toLinearEquiv.finiteDimensional

noncomputable local instance towerNormAbstractBaseFixedFieldNumberField :
    NumberField
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L)) :=
  NumberField.of_module_finite ℚ _

omit [FiniteDimensional K L] [IsGalois K L] in

theorem numberFieldTowerAbstractTopField_restrictScalars_eq :
    (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)).restrictScalars ℚ =
      numberFieldInRationalSeparableClosure L :=
  InfiniteGalois.fixedField_fixingSubgroup
    (numberFieldInRationalSeparableClosure L)

noncomputable def numberFieldTowerAbstractTopFieldEquiv :
    L ≃ₐ[ℚ]
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)).restrictScalars ℚ :=
  (numberFieldSeparableClosureEmbedding L).equivFieldRange.trans
    (IntermediateField.equivOfEq
      (numberFieldTowerAbstractTopField_restrictScalars_eq K L).symm)

noncomputable local instance towerNormAbstractRelativeFixedFieldFiniteDimensional :
    FiniteDimensional ℚ
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :=
  (numberFieldTowerAbstractTopFieldEquiv K L).toLinearEquiv.finiteDimensional

noncomputable local instance towerNormAbstractRelativeFixedFieldNumberField :
    NumberField
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :=
  NumberField.of_module_finite ℚ _

omit [FiniteDimensional K L] [IsGalois K L] in

@[simp]
theorem numberFieldTowerAbstractFieldEquiv_algebraMap
    (x : K) :
    numberFieldTowerAbstractTopFieldEquiv K L
        (algebraMap K L x) =
      algebraMap
        (abstractFixedField ℚ (SeparableClosure ℚ)
          (numberFieldTowerBaseSubgroup K L))
        (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
          (numberFieldTowerTopSubgroup_le_baseSubgroup K L))
        (numberFieldTowerAbstractBaseFieldEquiv K L x) := by
  apply Subtype.ext
  calc
    (numberFieldTowerAbstractTopFieldEquiv K L
        (algebraMap K L x)).1 =
        ((numberFieldSeparableClosureEmbedding L).equivFieldRange
          (algebraMap K L x)).1 := by
      rfl
    _ =
        (algebraMap
          (numberFieldTowerBaseField K L)
          (numberFieldInRationalSeparableClosure L)
          ((numberFieldTowerLowerEmbedding K L).equivFieldRange x)).1 :=
      congrArg Subtype.val
        (numberFieldTowerFieldRangeEquiv_algebraMap K L x)
    _ =
        (algebraMap
          (abstractFixedField ℚ (SeparableClosure ℚ)
            (numberFieldTowerBaseSubgroup K L))
          (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
            (numberFieldTowerTopSubgroup_le_baseSubgroup K L))
          (numberFieldTowerAbstractBaseFieldEquiv K L x)).1 := by
      rfl

omit [FiniteDimensional K L] [IsGalois K L] in

theorem numberFieldTowerBaseSubgroup_absoluteQuotient_finite :
    Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          (numberFieldTowerBaseSubgroup K L)
          (le_baseField (numberFieldTowerBaseSubgroup K L))) := by
  simpa only [numberFieldTowerFiniteAbstractField] using
    (numberFieldTowerFiniteAbstractField K L).finite

noncomputable instance
    numberFieldTowerBaseSubgroupAbsoluteQuotientFinite :
    Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          (numberFieldTowerBaseSubgroup K L)
          (le_baseField (numberFieldTowerBaseSubgroup K L))) :=
  numberFieldTowerBaseSubgroup_absoluteQuotient_finite K L

noncomputable instance
    numberFieldTowerExtensionSubgroupNormal :
    (extensionSubgroup
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)).Normal :=
  numberFieldTowerExtensionSubgroup_normal K L

noncomputable instance
    numberFieldTowerExtensionQuotientFinite :
    Finite
      ((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
        extensionSubgroup
          (numberFieldTowerBaseSubgroup K L)
          (numberFieldTowerTopSubgroup L)
          (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :=
  numberFieldTowerExtensionQuotient_finite K L

omit [FiniteDimensional K L] [IsGalois K L] in
private theorem towerNormAbstractBaseNumberField :
    NumberField
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L)) :=
  NumberField.of_ringEquiv K
    (abstractFixedField ℚ (SeparableClosure ℚ)
      (numberFieldTowerBaseSubgroup K L))
    (numberFieldTowerAbstractBaseFieldEquiv K L).toRingEquiv

noncomputable local instance instanceFiniteGaloisRealizationNormQuotient2TowerNormAbstractBaseNumberField :
    CatalanProofSupport.instanceType (@towerNormAbstractBaseNumberField) := @towerNormAbstractBaseNumberField


omit [FiniteDimensional K L] [IsGalois K L] in
private theorem towerNormAbstractTopNumberField :
    NumberField
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :=
  NumberField.of_ringEquiv L
    (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L))
    (numberFieldTowerAbstractTopFieldEquiv K L).toRingEquiv

noncomputable local instance instanceFiniteGaloisRealizationNormQuotient3TowerNormAbstractTopNumberField :
    CatalanProofSupport.instanceType (@towerNormAbstractTopNumberField) := @towerNormAbstractTopNumberField


public noncomputable abbrev towerNormAbstractNormQuotientCommGroup :
    CommGroup
      (IdeleClassGroup
          (abstractFixedField ℚ (SeparableClosure ℚ)
            (numberFieldTowerBaseSubgroup K L)) ⧸
        (OrdinaryIdeleClass.normToBase
          (abstractFixedField ℚ (SeparableClosure ℚ)
            (numberFieldTowerBaseSubgroup K L))
          (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
            (numberFieldTowerTopSubgroup_le_baseSubgroup K L))).range) :=
  QuotientGroup.Quotient.commGroup
    (OrdinaryIdeleClass.normToBase
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L))
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L))).range

noncomputable local instance instanceFiniteGaloisRealizationNormQuotient4TowerNormAbstractNormQuotientCommGroup :
    CatalanProofSupport.instanceType (@towerNormAbstractNormQuotientCommGroup) := @towerNormAbstractNormQuotientCommGroup


noncomputable def numberFieldTowerIdeleClassEquivAmbientFixed :
    Additive (IdeleClassGroup K) ≃+
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L) := by
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ)
      (numberFieldTowerBaseSubgroup K L)
  letI : FiniteDimensional ℚ F :=
    (numberFieldTowerAbstractBaseFieldEquiv K L).toLinearEquiv.finiteDimensional
  letI : NumberField F := NumberField.of_module_finite ℚ F
  exact
    (MulEquiv.toAdditive
      (ideleClassCongr
        (numberFieldTowerAbstractBaseFieldEquiv K L))).trans
      (rationalAbstractFixedFieldIdeleClassEquivFixed
        (hfinite := numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L)
        (numberFieldTowerBaseSubgroup K L))

public noncomputable def numberFieldTowerFixedFieldNormQuotient : Type :=
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ)
      (numberFieldTowerBaseSubgroup K L)
  let E :=
    abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
  Additive
    (IdeleClassGroup F ⧸
      (OrdinaryIdeleClass.normToBase F E).range)

public noncomputable instance
    numberFieldTowerFixedFieldNormQuotientAddCommGroup :
    AddCommGroup (numberFieldTowerFixedFieldNormQuotient K L) := by
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ)
      (numberFieldTowerBaseSubgroup K L)
  let E :=
    abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
  change AddCommGroup
    (Additive (IdeleClassGroup F ⧸ (OrdinaryIdeleClass.normToBase F E).range))
  exact Additive.addCommGroup

public noncomputable def
    numberFieldTowerFiniteNormQuotientEquivFixedFieldNormQuotient :
    FiniteNormQuotient rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L) ≃+
      numberFieldTowerFixedFieldNormQuotient K L := by
  let H := numberFieldTowerBaseSubgroup K L
  let J := numberFieldTowerTopSubgroup L
  let hJH : J.toSubgroup ≤ H.toSubgroup :=
    numberFieldTowerTopSubgroup_le_baseSubgroup K L
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H
  let E :=
    abstractRelativeFixedField ℚ (SeparableClosure ℚ) hJH
  change
    FiniteNormQuotient rationalIdeleClassRepresentation
        H J hJH ≃+
      Additive
        (IdeleClassGroup F ⧸
          (OrdinaryIdeleClass.normToBase F E).range)
  exact
    rationalFiniteNormQuotientEquivIdeleClassNormQuotient
      (hKfinite := numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L)
      (hfinite := numberFieldTowerExtensionQuotientFinite K L)
      H J hJH (numberFieldTowerExtensionSubgroupNormal K L)

public noncomputable def
    numberFieldTowerFixedFieldNormQuotientEquivActualNormQuotient :
    numberFieldTowerFixedFieldNormQuotient K L ≃+
      Additive
        (IdeleClassGroup K ⧸
          (OrdinaryIdeleClass.normToBase K L).range) := by
  let H := numberFieldTowerBaseSubgroup K L
  let J := numberFieldTowerTopSubgroup L
  let hJH : J.toSubgroup ≤ H.toSubgroup :=
    numberFieldTowerTopSubgroup_le_baseSubgroup K L
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H
  let E :=
    abstractRelativeFixedField ℚ (SeparableClosure ℚ) hJH
  letI : CommGroup (IdeleClassGroup K) :=
    towerNormIdeleClassCommGroup K
  letI : IsMulCommutative (IdeleClassGroup K) :=
    ⟨⟨fun a b => mul_comm a b⟩⟩
  letI : (OrdinaryIdeleClass.normToBase K L).range.Normal :=
    (OrdinaryIdeleClass.normToBase K L).range.normal_of_isMulCommutative
  letI : CommGroup
      (IdeleClassGroup K ⧸ (OrdinaryIdeleClass.normToBase K L).range) :=
    QuotientGroup.Quotient.commGroup (OrdinaryIdeleClass.normToBase K L).range
  change
    Additive
        (IdeleClassGroup F ⧸
          (OrdinaryIdeleClass.normToBase F E).range) ≃+
      Additive
        (IdeleClassGroup K ⧸
          (OrdinaryIdeleClass.normToBase K L).range)
  let eBase : K ≃ₐ[ℚ] F :=
    numberFieldTowerAbstractBaseFieldEquiv K L
  let eTop : L ≃ₐ[ℚ] E :=
    numberFieldTowerAbstractTopFieldEquiv K L
  have hcompat : ∀ x : K,
      eTop (algebraMap K L x) = algebraMap F E (eBase x) :=
    numberFieldTowerAbstractFieldEquiv_algebraMap K L
  let eQuotient :
      (IdeleClassGroup K ⧸ (OrdinaryIdeleClass.normToBase K L).range) ≃*
        (IdeleClassGroup F ⧸ (OrdinaryIdeleClass.normToBase F E).range) :=
    ordinaryIdeleClassNormQuotientCongrOfAlgEquiv
      (K := K) (L := L) (K' := F) (L' := E) eBase eTop hcompat
  exact MulEquiv.toAdditive eQuotient.symm

noncomputable def
    numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient :
    FiniteNormQuotient rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L) ≃+
      Additive
        (IdeleClassGroup K ⧸
          (OrdinaryIdeleClass.normToBase K L).range) := by
  exact
    (numberFieldTowerFiniteNormQuotientEquivFixedFieldNormQuotient K L).trans
      (numberFieldTowerFixedFieldNormQuotientEquivActualNormQuotient K L)

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FiniteGaloisRealizationFinitePlace
section
open scoped NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open AlgebraicNumberTheory
open AlgebraicNumberTheory.Valuations
open IsDedekindDomain
open LocalClassFieldTheory
open RamificationTheory

variable
    (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

noncomputable def
    numberFieldTowerFinitePlaceExtensionToSeparableClosure
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (SeparableClosure ℚ) := by
  letI : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  letI : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  letI : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  letI : IsScalarTower ℚ L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopScalarTower L
  letI : Algebra.IsAlgebraic L (SeparableClosure ℚ) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) L
  exact
    w.extendToAlgebraicallyClosed
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (RayClass.adicAbv_isNontrivial v)

omit [FiniteDimensional K L] [IsGalois K L] in

@[simp]
theorem
    numberFieldTowerFinitePlaceExtensionToSeparableClosure_algebraMap
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (x : L) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    (numberFieldTowerFinitePlaceExtensionToSeparableClosure
      K L v w).1
        (algebraMap L (SeparableClosure ℚ) x) =
      w.1 x := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  let : IsScalarTower ℚ L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopScalarTower L
  let : Algebra.IsAlgebraic L (SeparableClosure ℚ) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) L
  exact
    AbsoluteValueExtension.extendToAlgebraicallyClosed_algebraMap
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (RayClass.adicAbv_isNontrivial v) w x

omit [FiniteDimensional K L] [IsGalois K L] in

theorem
    numberFieldTowerFinitePlaceExtensionToSeparableClosure_restrict
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    (numberFieldTowerFinitePlaceExtensionToSeparableClosure
        K L v w).1.comp
        (f := algebraMap L (SeparableClosure ℚ))
        (algebraMap L (SeparableClosure ℚ)).injective =
      w.1 := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  ext x
  exact
    numberFieldTowerFinitePlaceExtensionToSeparableClosure_algebraMap
      K L v w x

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FiniteGaloisRealization
section
open scoped NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open AlgebraicNumberTheory
open LocalClassFieldTheory
open RamificationTheory

noncomputable local instance realizedTowerIdeleClassCommGroup
    (F : Type) [Field F] [NumberField F] :
    CommGroup (IdeleClassGroup F) :=
  QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup F)

noncomputable local instance realizedTowerIdeleClassIsMulCommutative
    (F : Type) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance realizedTowerIdeleClassSubgroupNormal
    (F : Type) [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) : N.Normal :=
  N.normal_of_isMulCommutative

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

omit [FiniteDimensional K L] [IsGalois K L] in
private theorem numberFieldTowerAbstractBaseFiniteDimensional :
    FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L)) :=
  abstractFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ)
    (numberFieldTowerBaseSubgroup K L)
    (numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L)

private theorem numberFieldTowerAbstractRelativeFiniteDimensional :
    FiniteDimensional
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L))
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :=
  abstractRelativeFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ)
    (numberFieldTowerBaseSubgroup K L)
    (numberFieldTowerTopSubgroup L)
    (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
    (numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L)
    (numberFieldTowerExtensionQuotientFinite K L)

omit [FiniteDimensional K L] [IsGalois K L] in
private theorem numberFieldTowerAbstractScalarTower :
    IsScalarTower ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L))
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :=
  IsScalarTower.of_algebraMap_eq' rfl

private theorem numberFieldTowerAbstractTopFiniteDimensional :
    FiniteDimensional ℚ
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) := by
  let := numberFieldTowerAbstractBaseFiniteDimensional K L
  let := numberFieldTowerAbstractRelativeFiniteDimensional K L
  let := numberFieldTowerAbstractScalarTower K L
  exact FiniteDimensional.trans ℚ
    (abstractFixedField ℚ (SeparableClosure ℚ)
      (numberFieldTowerBaseSubgroup K L))
    (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L))

omit [FiniteDimensional K L] [IsGalois K L] in
private theorem numberFieldTowerAbstractBaseNumberField :
    NumberField
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L)) := by
  let := numberFieldTowerAbstractBaseFiniteDimensional K L
  exact NumberField.of_module_finite ℚ _

private theorem numberFieldTowerAbstractTopNumberField :
    NumberField
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) := by
  let := numberFieldTowerAbstractTopFiniteDimensional K L
  exact NumberField.of_module_finite ℚ _

private theorem numberFieldTowerRestrictedTopFiniteDimensional :
    FiniteDimensional ℚ
      ((abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)).restrictScalars ℚ) := by
  let := numberFieldTowerAbstractTopFiniteDimensional K L
  change FiniteDimensional ℚ
    (abstractFixedField ℚ (SeparableClosure ℚ)
      (numberFieldTowerTopSubgroup L))
  change FiniteDimensional ℚ
    (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L))
  exact numberFieldTowerAbstractTopFiniteDimensional K L

private theorem numberFieldTowerRestrictedTopNumberField :
    NumberField
      ((abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)).restrictScalars ℚ) := by
  let := numberFieldTowerRestrictedTopFiniteDimensional K L
  exact NumberField.of_module_finite ℚ _

private noncomputable abbrev numberFieldTowerRestrictedTopAlgebra :
    Algebra
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L))
      ((abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)).restrictScalars ℚ) :=
  (IntermediateField.inclusion
    (abstractFixedField_le ℚ (SeparableClosure ℚ)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L))).toRingHom.toAlgebra

private theorem numberFieldTowerAbstractRelativeIsGalois :
    IsGalois
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L))
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :=
  abstractRelativeFixedField_isGalois
    ℚ (SeparableClosure ℚ)
    (numberFieldTowerBaseSubgroup K L)
    (numberFieldTowerTopSubgroup L)
    (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
    (numberFieldTowerExtensionSubgroupNormal K L)

private theorem ordinaryIdeleClassNormQuotientCongrOfAlgEquiv_symm_mk
    {K₀ L₀ K₁ L₁ : Type}
    [Field K₀] [NumberField K₀]
    [Field L₀] [NumberField L₀] [Algebra K₀ L₀]
    [Field K₁] [NumberField K₁]
    [Field L₁] [NumberField L₁] [Algebra K₁ L₁]
    (eK : K₀ ≃ₐ[ℚ] K₁)
    (eL : L₀ ≃ₐ[ℚ] L₁)
    (h : ∀ x : K₀,
      eL (algebraMap K₀ L₀ x) =
        algebraMap K₁ L₁ (eK x))
    (c : IdeleClassGroup K₁) :
    (ordinaryIdeleClassNormQuotientCongrOfAlgEquiv eK eL h).symm
        (QuotientGroup.mk'
          (OrdinaryIdeleClass.normToBase K₁ L₁).range c) =
      QuotientGroup.mk'
        (OrdinaryIdeleClass.normToBase K₀ L₀).range
        ((ideleClassCongr eK).symm c) := by
  let e := ordinaryIdeleClassNormQuotientCongrOfAlgEquiv eK eL h
  apply e.injective
  rw [e.apply_symm_apply,
    ordinaryIdeleClassNormQuotientCongrOfAlgEquiv_mk,
    MulEquiv.apply_symm_apply]

private noncomputable def numberFieldTowerFiniteNormClassPublicValue
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)) :
    Additive
      (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) :=
  numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient K L
    (finiteNormClass rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L) a)

private noncomputable def numberFieldTowerFiniteNormClassExpectedValue
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)) :
    Additive
      (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) :=
  Additive.ofMul
    (QuotientGroup.mk'
      (OrdinaryIdeleClass.normToBase K L).range
      (Additive.toMul
        ((numberFieldTowerIdeleClassEquivAmbientFixed K L).symm a)))

private noncomputable def numberFieldTowerFiniteNormClassDirectComparisonValue
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)) :
    Additive
      (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) := by
  let H := numberFieldTowerBaseSubgroup K L
  let J := numberFieldTowerTopSubgroup L
  let hJH : J.toSubgroup ≤ H.toSubgroup :=
    numberFieldTowerTopSubgroup_le_baseSubgroup K L
  let hnormal := numberFieldTowerExtensionSubgroupNormal K L
  let F := abstractFixedField ℚ (SeparableClosure ℚ) H
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hJH
  letI : NumberField F := numberFieldTowerAbstractBaseNumberField K L
  letI : NumberField E := numberFieldTowerAbstractTopNumberField K L
  let eBase : K ≃ₐ[ℚ] F := numberFieldTowerAbstractBaseFieldEquiv K L
  let eTop : L ≃ₐ[ℚ] E := numberFieldTowerAbstractTopFieldEquiv K L
  have hcompat : ∀ x : K,
      eTop (algebraMap K L x) = algebraMap F E (eBase x) :=
    numberFieldTowerAbstractFieldEquiv_algebraMap K L
  let actualFieldEquiv :
      (IdeleClassGroup K ⧸ (OrdinaryIdeleClass.normToBase K L).range) ≃*
        (IdeleClassGroup F ⧸ (OrdinaryIdeleClass.normToBase F E).range) :=
    ordinaryIdeleClassNormQuotientCongrOfAlgEquiv
      (K := K) (L := L) (K' := F) (L' := E) eBase eTop hcompat
  exact
    MulEquiv.toAdditive
      actualFieldEquiv.symm
      (rationalFiniteNormQuotientEquivIdeleClassNormQuotient
        (hKfinite := numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L)
        (hfinite := numberFieldTowerExtensionQuotientFinite K L)
        H J hJH hnormal
        (finiteNormClass rationalIdeleClassRepresentation H J hJH a))

private theorem numberFieldTowerFiniteNormClassPublicValue_eq_directComparison
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)) :
    numberFieldTowerFiniteNormClassPublicValue K L a =
      numberFieldTowerFiniteNormClassDirectComparisonValue K L a := by
  unfold numberFieldTowerFiniteNormClassPublicValue
  unfold numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
  unfold numberFieldTowerFiniteNormClassDirectComparisonValue
  rfl

private noncomputable def numberFieldTowerActualNormClassRepresentativeValue
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)) :
    Additive
      (IdeleClassGroup K ⧸
        (OrdinaryIdeleClass.normToBase K L).range) := by
  let H := numberFieldTowerBaseSubgroup K L
  let J := numberFieldTowerTopSubgroup L
  let hJH : J.toSubgroup ≤ H.toSubgroup :=
    numberFieldTowerTopSubgroup_le_baseSubgroup K L
  let F := abstractFixedField ℚ (SeparableClosure ℚ) H
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hJH
  letI : NumberField F := numberFieldTowerAbstractBaseNumberField K L
  letI : NumberField E := numberFieldTowerAbstractTopNumberField K L
  let eBase : K ≃ₐ[ℚ] F := numberFieldTowerAbstractBaseFieldEquiv K L
  let eTop : L ≃ₐ[ℚ] E := numberFieldTowerAbstractTopFieldEquiv K L
  have hcompat : ∀ x : K,
      eTop (algebraMap K L x) = algebraMap F E (eBase x) :=
    numberFieldTowerAbstractFieldEquiv_algebraMap K L
  let actualFieldEquiv :
      (IdeleClassGroup K ⧸ (OrdinaryIdeleClass.normToBase K L).range) ≃*
        (IdeleClassGroup F ⧸ (OrdinaryIdeleClass.normToBase F E).range) :=
    ordinaryIdeleClassNormQuotientCongrOfAlgEquiv
      (K := K) (L := L) (K' := F) (L' := E) eBase eTop hcompat
  exact
    Additive.ofMul
      (actualFieldEquiv.symm
          (QuotientGroup.mk'
            (OrdinaryIdeleClass.normToBase F E).range
            (Additive.toMul
              ((rationalAbstractFixedFieldIdeleClassEquivFixed H).symm a))))

private theorem numberFieldTowerFiniteNormClassDirectComparison_eq_actualValue
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)) :
    numberFieldTowerFiniteNormClassDirectComparisonValue K L a =
      numberFieldTowerActualNormClassRepresentativeValue K L a := by
  let H := numberFieldTowerBaseSubgroup K L
  let J := numberFieldTowerTopSubgroup L
  let hJH : J.toSubgroup ≤ H.toSubgroup :=
    numberFieldTowerTopSubgroup_le_baseSubgroup K L
  let hnormal := numberFieldTowerExtensionSubgroupNormal K L
  let F := abstractFixedField ℚ (SeparableClosure ℚ) H
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hJH
  let : NumberField F := numberFieldTowerAbstractBaseNumberField K L
  let : NumberField E := numberFieldTowerAbstractTopNumberField K L
  let eBase : K ≃ₐ[ℚ] F := numberFieldTowerAbstractBaseFieldEquiv K L
  let eTop : L ≃ₐ[ℚ] E := numberFieldTowerAbstractTopFieldEquiv K L
  have hcompat : ∀ x : K,
      eTop (algebraMap K L x) = algebraMap F E (eBase x) :=
    numberFieldTowerAbstractFieldEquiv_algebraMap K L
  let actualFieldEquiv :
      (IdeleClassGroup K ⧸ (OrdinaryIdeleClass.normToBase K L).range) ≃*
        (IdeleClassGroup F ⧸ (OrdinaryIdeleClass.normToBase F E).range) :=
    ordinaryIdeleClassNormQuotientCongrOfAlgEquiv
      (K := K) (L := L) (K' := F) (L' := E) eBase eTop hcompat
  let q : FiniteNormQuotient rationalIdeleClassRepresentation H J hJH ≃+
      Additive (IdeleClassGroup F ⧸ (OrdinaryIdeleClass.normToBase F E).range) :=
    rationalFiniteNormQuotientEquivIdeleClassNormQuotient
      (hKfinite := numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L)
      (hfinite := numberFieldTowerExtensionQuotientFinite K L)
      H J hJH hnormal
  let c : Additive (IdeleClassGroup F ⧸ (OrdinaryIdeleClass.normToBase F E).range) :=
    Additive.ofMul
      (QuotientGroup.mk' (OrdinaryIdeleClass.normToBase F E).range
        (Additive.toMul
          ((rationalAbstractFixedFieldIdeleClassEquivFixed H).symm a)))
  have hfixed :
      q (finiteNormClass rationalIdeleClassRepresentation H J hJH a) = c :=
    rationalFiniteNormQuotientEquivIdeleClassNormQuotient_finiteNormClass
      (hKfinite := numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L)
      (hfinite := numberFieldTowerExtensionQuotientFinite K L)
      H J hJH hnormal a
  change
    (MulEquiv.toAdditive actualFieldEquiv.symm)
        (q (finiteNormClass rationalIdeleClassRepresentation H J hJH a)) =
      (MulEquiv.toAdditive actualFieldEquiv.symm) c
  exact congrArg
    (fun x : Additive (IdeleClassGroup F ⧸ (OrdinaryIdeleClass.normToBase F E).range) =>
      (MulEquiv.toAdditive actualFieldEquiv.symm) x) hfixed

private theorem numberFieldTowerActualNormClassRepresentativeValue_eq_expected
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)) :
    numberFieldTowerActualNormClassRepresentativeValue K L a =
      numberFieldTowerFiniteNormClassExpectedValue K L a := by
  let H := numberFieldTowerBaseSubgroup K L
  let J := numberFieldTowerTopSubgroup L
  let hJH : J.toSubgroup ≤ H.toSubgroup :=
    numberFieldTowerTopSubgroup_le_baseSubgroup K L
  let F := abstractFixedField ℚ (SeparableClosure ℚ) H
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hJH
  let : NumberField F := numberFieldTowerAbstractBaseNumberField K L
  let : NumberField E := numberFieldTowerAbstractTopNumberField K L
  let eBase : K ≃ₐ[ℚ] F := numberFieldTowerAbstractBaseFieldEquiv K L
  let eTop : L ≃ₐ[ℚ] E := numberFieldTowerAbstractTopFieldEquiv K L
  have hcompat : ∀ x : K,
      eTop (algebraMap K L x) = algebraMap F E (eBase x) :=
    numberFieldTowerAbstractFieldEquiv_algebraMap K L
  let actualFieldEquiv :
      (IdeleClassGroup K ⧸ (OrdinaryIdeleClass.normToBase K L).range) ≃*
        (IdeleClassGroup F ⧸ (OrdinaryIdeleClass.normToBase F E).range) :=
    ordinaryIdeleClassNormQuotientCongrOfAlgEquiv
      (K := K) (L := L) (K' := F) (L' := E) eBase eTop hcompat
  let c : IdeleClassGroup F :=
    Additive.toMul
      ((rationalAbstractFixedFieldIdeleClassEquivFixed H).symm a)
  change
    Additive.ofMul
        (actualFieldEquiv.symm
          (QuotientGroup.mk'
            (OrdinaryIdeleClass.normToBase F E).range c)) =
      Additive.ofMul
        (QuotientGroup.mk'
          (OrdinaryIdeleClass.normToBase K L).range
          ((ideleClassCongr
            (numberFieldTowerAbstractBaseFieldEquiv K L)).symm c))
  exact
    congrArg Additive.ofMul
      (ordinaryIdeleClassNormQuotientCongrOfAlgEquiv_symm_mk
        (K₀ := K) (L₀ := L) (K₁ := F) (L₁ := E) eBase eTop hcompat c)

@[simp]
theorem
    numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient_finiteNormClass
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)) :
    numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient K L
        (finiteNormClass rationalIdeleClassRepresentation
          (numberFieldTowerBaseSubgroup K L)
          (numberFieldTowerTopSubgroup L)
          (numberFieldTowerTopSubgroup_le_baseSubgroup K L) a) =
      Additive.ofMul
        (QuotientGroup.mk'
          (OrdinaryIdeleClass.normToBase K L).range
          (Additive.toMul
            ((numberFieldTowerIdeleClassEquivAmbientFixed K L).symm
              a))) := by
  change
    numberFieldTowerFiniteNormClassPublicValue K L a =
      numberFieldTowerFiniteNormClassExpectedValue K L a
  exact
    (numberFieldTowerFiniteNormClassPublicValue_eq_directComparison K L a).trans
      ((numberFieldTowerFiniteNormClassDirectComparison_eq_actualValue
        K L a).trans
        (numberFieldTowerActualNormClassRepresentativeValue_eq_expected
          K L a))

@[simp]
theorem
    numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient_ideleClass
    (c : IdeleClassGroup K) :
    numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient K L
        (finiteNormClass rationalIdeleClassRepresentation
          (numberFieldTowerBaseSubgroup K L)
          (numberFieldTowerTopSubgroup L)
          (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
          (numberFieldTowerIdeleClassEquivAmbientFixed K L
            (Additive.ofMul c))) =
      Additive.ofMul
        (QuotientGroup.mk'
          (OrdinaryIdeleClass.normToBase K L).range c) := by
  simpa only [
    AddEquiv.symm_apply_apply, toMul_ofMul] using
    (numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient_finiteNormClass
      K L
      (numberFieldTowerIdeleClassEquivAmbientFixed K L
        (Additive.ofMul c)))

theorem
    map_numberFieldTowerFiniteNormSubgroup_eq_ordinaryIdeleClassNormRange :
    letI := (numberFieldTowerFiniteAbstractField K L).finite
    letI := numberFieldTowerExtensionSubgroup_normal K L
    letI := numberFieldTowerExtensionQuotient_finite K L
    (finiteNormSubgroup rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)).map
        (numberFieldTowerIdeleClassEquivAmbientFixed
          K L).symm.toAddMonoidHom =
      (OrdinaryIdeleClass.normToBase K L).range.toAddSubgroup := by
  let E :=
    numberFieldTowerIdeleClassEquivAmbientFixed K L
  let Q :=
    numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
      K L
  ext c
  constructor
  · rintro ⟨a, ha, rfl⟩
    have haZero :
        finiteNormClass rationalIdeleClassRepresentation
            (numberFieldTowerBaseSubgroup K L)
            (numberFieldTowerTopSubgroup L)
            (numberFieldTowerTopSubgroup_le_baseSubgroup K L) a =
          0 :=
      (finiteNormClass_eq_zero_iff
        rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L) a).2 ha
    have hclass :=
      numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient_ideleClass
        K L (Additive.toMul (E.symm a))
    have hmk :
        QuotientGroup.mk'
            (OrdinaryIdeleClass.normToBase K L).range
            (Additive.toMul (E.symm a)) =
          1 := by
      have hzero :
          (0 : Additive
            (IdeleClassGroup K ⧸
              (OrdinaryIdeleClass.normToBase K L).range)) =
            Additive.ofMul
              (QuotientGroup.mk'
                (OrdinaryIdeleClass.normToBase K L).range
                (Additive.toMul (E.symm a))) := by
        simpa only [E, ofMul_toMul,
          AddEquiv.apply_symm_apply, haZero, map_zero] using hclass
      exact congrArg Additive.toMul hzero.symm
    exact
      (QuotientGroup.eq_one_iff
        (Additive.toMul (E.symm a))).1 hmk
  · intro hc
    refine ⟨E c, ?_, E.symm_apply_apply c⟩
    apply
      (finiteNormClass_eq_zero_iff
        rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
        (E c)).1
    apply Q.injective
    have hmk :
        QuotientGroup.mk'
            (OrdinaryIdeleClass.normToBase K L).range
            (Additive.toMul c) =
          1 :=
      (QuotientGroup.eq_one_iff
        (Additive.toMul c)).2 hc
    have hclass :=
      numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient_ideleClass
        K L (Additive.toMul c)
    simpa only [E, ofMul_toMul,
      hmk, ofMul_one, map_zero] using hclass

theorem numberFieldTowerTransport_isNormOpen_of_normRange_le
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (OrdinaryIdeleClass.normToBase K L).range ≤ H) :
    letI := (numberFieldTowerFiniteAbstractField K L).finite
    IsNormOpen rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      ((H.toAddSubgroup).map
        (numberFieldTowerIdeleClassEquivAmbientFixed
          K L).toAddMonoidHom :
        AddSubgroup
          (KummerTheory.ambientFixedAddSubgroup
            rationalIdeleClassRepresentation
            (numberFieldTowerBaseSubgroup K L))) := by
  let E :=
    numberFieldTowerIdeleClassEquivAmbientFixed K L
  rw [normTopology_addSubgroup_isOpen_iff]
  refine
    ⟨numberFieldTowerFiniteGaloisSubextension K L, ?_⟩
  intro a ha
  have hback :
      E.symm a ∈
        (finiteNormSubgroup rationalIdeleClassRepresentation
          (numberFieldTowerBaseSubgroup K L)
          (numberFieldTowerTopSubgroup L)
          (numberFieldTowerTopSubgroup_le_baseSubgroup K L)).map
            E.symm.toAddMonoidHom :=
    ⟨a, ha, rfl⟩
  have hnorm :
      Additive.toMul (E.symm a) ∈
        (OrdinaryIdeleClass.normToBase K L).range := by
    rw [
      map_numberFieldTowerFiniteNormSubgroup_eq_ordinaryIdeleClassNormRange
        K L] at hback
    exact hback
  exact
    ⟨E.symm a, hLH hnorm, E.apply_symm_apply a⟩

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.ClassFieldCandidate
section
noncomputable section

namespace ClassFormation

open CyclicCohomology KummerTheory
open scoped commutatorElement

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in

theorem normOpenAddSubgroup_contains_finiteNormSubgroup
    (A : Rep ℤ G) (K : ClosedSubgroup G)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (hH : IsNormOpen A K H) :
    ∃ E : FiniteGaloisSubextension K, ClassFormation.FiniteGaloisSubextension.normSubgroup A E ≤ H :=
  (normTopology_addSubgroup_isOpen_iff A K H).1 hH

namespace FiniteGaloisSubextension

variable {K : ClosedSubgroup G}

local instance normQuotient_extensionQuotient_finite
    (E : FiniteGaloisSubextension K) :
    Finite (K.toSubgroup ⧸ extensionSubgroup K E.field E.below) :=
  E.finite

def normQuotientSubgroup
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (H : AddSubgroup (ambientFixedAddSubgroup A K)) :
    AddSubgroup (FiniteNormQuotient A K E.field E.below) := by
  letI : Finite (K.toSubgroup ⧸
      extensionSubgroup K E.field E.below) := E.finite
  exact H.map (finiteNormClassHom A K E.field E.below)

omit [IsTopologicalGroup G] in

theorem finiteNormClass_mem_normQuotientSubgroup_iff
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (hEH : ClassFormation.FiniteGaloisSubextension.normSubgroup A E ≤ H)
    (a : ambientFixedAddSubgroup A K) :
    letI : Finite (K.toSubgroup ⧸
        extensionSubgroup K E.field E.below) := E.finite
    finiteNormClass A K E.field E.below a ∈
        normQuotientSubgroup A E H ↔
      a ∈ H := by
  let : Finite (K.toSubgroup ⧸
      extensionSubgroup K E.field E.below) := E.finite
  constructor
  · rintro ⟨b, hb, hba⟩
    have hba' : finiteNormClass A K E.field E.below b =
        finiteNormClass A K E.field E.below a := by
      simpa [finiteNormClass] using hba
    have hzero : finiteNormClass A K E.field E.below (b - a) = 0 := by
      rw [finiteNormClass_sub, hba', sub_self]
    have hsub : b - a ∈ ClassFormation.FiniteGaloisSubextension.normSubgroup A E :=
      (finiteNormClass_eq_zero_iff A K E.field E.below (b - a)).1 hzero
    have hsubH : b - a ∈ H := hEH hsub
    have ha : a = b - (b - a) := by abel
    rw [ha]
    exact H.sub_mem hb hsubH
  · intro ha
    exact ⟨a, ha, rfl⟩

def reciprocityAbelianizedSubgroup
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient)) :
    Subgroup (Group.Abelianization E.extensionQuotient) := by
  letI : Finite (K.toSubgroup ⧸
      extensionSubgroup K E.field E.below) := E.finite
  exact AddSubgroup.toSubgroup'
    ((normQuotientSubgroup A E H).map rE.toAddMonoidHom)

omit [IsTopologicalGroup G] in

theorem mem_reciprocityAbelianizedSubgroup_iff
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient))
    (q : Group.Abelianization E.extensionQuotient) :
    q ∈ reciprocityAbelianizedSubgroup A E H rE ↔
      ∃ z ∈ normQuotientSubgroup A E H,
        rE z = Additive.ofMul q := by
  let : Finite (K.toSubgroup ⧸
      extensionSubgroup K E.field E.below) := E.finite
  rfl

def reciprocityAbelianizedClassHom
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient)) :
    ambientFixedAddSubgroup A K →+
      Additive (Group.Abelianization E.extensionQuotient) :=
  rE.toAddMonoidHom.comp (finiteNormClassHom A K E.field E.below)

omit [IsTopologicalGroup G] in

theorem reciprocityClass_mem_abelianizedSubgroup_iff
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (hEH : ClassFormation.FiniteGaloisSubextension.normSubgroup A E ≤ H)
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient))
    (a : ambientFixedAddSubgroup A K) :
    Additive.toMul (reciprocityAbelianizedClassHom A E rE a) ∈
        reciprocityAbelianizedSubgroup A E H rE ↔
      a ∈ H := by
  change rE (finiteNormClass A K E.field E.below a) ∈
      (normQuotientSubgroup A E H).map rE.toAddMonoidHom ↔
    a ∈ H
  constructor
  · rintro ⟨z, hz, hza⟩
    have hzEq : z = finiteNormClass A K E.field E.below a :=
      rE.injective hza
    rw [hzEq] at hz
    exact (finiteNormClass_mem_normQuotientSubgroup_iff A E H hEH a).1 hz
  · intro ha
    refine ⟨finiteNormClass A K E.field E.below a, ?_, rfl⟩
    exact (finiteNormClass_mem_normQuotientSubgroup_iff A E H hEH a).2 ha

end FiniteGaloisSubextension

def abelianizationPreimageSubgroup
    {Q : Type*} [Group Q] (T : Subgroup (Group.Abelianization Q)) :
    Subgroup Q :=
  T.comap (Group.Abelianization.of : Q →* Group.Abelianization Q)

theorem commutator_le_abelianizationPreimageSubgroup
    {Q : Type*} [Group Q] (T : Subgroup (Group.Abelianization Q)) :
    commutator Q ≤ abelianizationPreimageSubgroup T := by
  intro q hq
  change Group.Abelianization.of q ∈ T
  have hk : q ∈
      MonoidHom.ker (Group.Abelianization.of : Q →* Group.Abelianization Q) :=
    Group.Abelianization.commutator_le_ker
      (Group.Abelianization.of : Q →* Group.Abelianization Q) hq
  rw [MonoidHom.mem_ker.mp hk]
  exact T.one_mem

namespace FiniteGaloisSubextension

variable {K : ClosedSubgroup G}

local instance candidate_extensionQuotient_finite
    {G : Type*} [Group G] [TopologicalSpace G]
    {K : ClosedSubgroup G} (E : FiniteGaloisSubextension K) :
    Finite (K.toSubgroup ⧸ extensionSubgroup K E.field E.below) :=
  E.finite

def intermediateFiniteAbelianOfCommutatorLe
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : ClosedSubgroup G}
    (E : FiniteGaloisSubextension K)
    (S : Subgroup E.extensionQuotient)
    (hS : commutator E.extensionQuotient ≤ S) :
    FiniteAbelianSubextension K := by
  let hnormal : S.Normal :=
    Subgroup.Normal.of_commutator_le E.extensionQuotient hS
  letI : S.Normal := hnormal
  let M := E.intermediateFiniteGalois S hnormal
  refine
    { toFiniteGaloisExtension := M
      commutative := ?_ }
  let e := E.upperQuotientEquiv S
  let : IsMulCommutative (E.extensionQuotient ⧸ S) :=
    (Subgroup.Normal.quotient_commutative_iff_commutator_le).2 hS
  refine ⟨⟨?_⟩⟩
  intro x y
  obtain ⟨x', rfl⟩ := e.surjective x
  obtain ⟨y', rfl⟩ := e.surjective y
  calc
    e x' * e y' = e (x' * y') := (map_mul e x' y').symm
    _ = e (y' * x') := congrArg e
      (Std.Commutative.comm
        (op := fun a b : E.extensionQuotient ⧸ S => a * b) x' y')
    _ = e y' * e x' := map_mul e y' x'

@[simp]
theorem intermediateFiniteAbelianOfCommutatorLe_field
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : ClosedSubgroup G}
    (E : FiniteGaloisSubextension K)
    (S : Subgroup E.extensionQuotient)
    (hS : commutator E.extensionQuotient ≤ S) :
    (intermediateFiniteAbelianOfCommutatorLe E S hS).field =
      E.intermediateField S :=
  rfl

def reciprocityPreimageSubgroup
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient)) :
    Subgroup E.extensionQuotient :=
  abelianizationPreimageSubgroup
    (reciprocityAbelianizedSubgroup A E H rE)

omit [IsTopologicalGroup G] in

theorem commutator_le_reciprocityPreimageSubgroup
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient)) :
    commutator E.extensionQuotient ≤
      reciprocityPreimageSubgroup A E H rE :=
  commutator_le_abelianizationPreimageSubgroup _

omit [IsTopologicalGroup G] in

theorem reciprocityClass_mem_preimageSubgroup_iff
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (hEH : ClassFormation.FiniteGaloisSubextension.normSubgroup A E ≤ H)
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient))
    (a : ambientFixedAddSubgroup A K) :
    Quotient.out (Additive.toMul
        (reciprocityAbelianizedClassHom A E rE a)) ∈
        reciprocityPreimageSubgroup A E H rE ↔
      a ∈ H := by
  change Group.Abelianization.of (Quotient.out (Additive.toMul
      (reciprocityAbelianizedClassHom A E rE a))) ∈
        reciprocityAbelianizedSubgroup A E H rE ↔ a ∈ H
  rw [show Group.Abelianization.of (Quotient.out (Additive.toMul
      (reciprocityAbelianizedClassHom A E rE a))) =
        Additive.toMul (reciprocityAbelianizedClassHom A E rE a) by
      exact Quotient.out_eq' _]
  exact reciprocityClass_mem_abelianizedSubgroup_iff A E H hEH rE a

omit [IsTopologicalGroup G] in

theorem candidateQuotient_eq_one_iff
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (hEH : ClassFormation.FiniteGaloisSubextension.normSubgroup A E ≤ H)
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient))
    (a : ambientFixedAddSubgroup A K) :
    let S := reciprocityPreimageSubgroup A E H rE
    letI : S.Normal := Subgroup.Normal.of_commutator_le E.extensionQuotient
      (commutator_le_reciprocityPreimageSubgroup A E H rE)
    QuotientGroup.mk' S
        (Quotient.out (Additive.toMul
          (reciprocityAbelianizedClassHom A E rE a))) = 1 ↔
      a ∈ H := by
  dsimp only
  let : (reciprocityPreimageSubgroup A E H rE).Normal :=
    Subgroup.Normal.of_commutator_le E.extensionQuotient
      (commutator_le_reciprocityPreimageSubgroup A E H rE)
  constructor
  · intro h
    apply (reciprocityClass_mem_preimageSubgroup_iff
      A E H hEH rE a).1
    exact (QuotientGroup.eq_one_iff _).1 h
  · intro ha
    apply (QuotientGroup.eq_one_iff _).2
    exact (reciprocityClass_mem_preimageSubgroup_iff
      A E H hEH rE a).2 ha

def classFieldCandidate
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient)) :
    FiniteAbelianSubextension K :=
  intermediateFiniteAbelianOfCommutatorLe E
    (reciprocityPreimageSubgroup A E H rE)
    (commutator_le_reciprocityPreimageSubgroup A E H rE)

@[simp]
theorem classFieldCandidate_field
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient)) :
    (classFieldCandidate A E H rE).field =
      E.intermediateField
        (reciprocityPreimageSubgroup A E H rE) :=
  by
    exact intermediateFiniteAbelianOfCommutatorLe_field E
      (reciprocityPreimageSubgroup A E H rE)
      (commutator_le_reciprocityPreimageSubgroup A E H rE)

end FiniteGaloisSubextension

end ClassFormation
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.InfiniteOnePlaceBaseNorm
section
open scoped BigOperators NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace IdeleGroup

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

noncomputable def infinitePlaceBaseUnitExtension
    (W : InfinitePlace L) :
    ((infinitePlaceBelow (K := K) W).Completion)ˣ →*
      W.Completionˣ := by
  letI : W.1.LiesOver
      (infinitePlaceBelow (K := K) W).1 :=
    ⟨rfl⟩
  exact
    Units.map
      (AbsoluteValue.Completion.map (infinitePlaceBelow (K := K) W).1 W.1).toMonoidHom

@[simp]
theorem infinitePlaceBaseUnitExtension_neg_one
    (W : InfinitePlace L) :
    infinitePlaceBaseUnitExtension
        (K := K) (L := L) W
        (-1 :
          ((infinitePlaceBelow (K := K) W).Completion)ˣ) =
      (-1 : W.Completionˣ) := by
  let : W.1.LiesOver
      (infinitePlaceBelow (K := K) W).1 :=
    ⟨rfl⟩
  apply Units.ext
  simp [infinitePlaceBaseUnitExtension]

noncomputable def infinitePlaceCompletionDegree
    (W : InfinitePlace L) : ℕ := by
  let v := infinitePlaceBelow (K := K) W
  letI : W.1.LiesOver v.1 := ⟨rfl⟩
  letI : Algebra v.Completion W.Completion :=
    NumberField.LiesOver.instAlgebraCompletion v W
  exact Module.finrank v.Completion W.Completion

theorem norm_infinitePlaceIdele_infinitePlaceBaseUnitExtension
    (W : InfinitePlace L)
    (x :
      ((infinitePlaceBelow (K := K) W).Completion)ˣ) :
    norm K L
        (infinitePlaceIdele W
          (infinitePlaceBaseUnitExtension
            (K := K) (L := L) W x)) =
      infinitePlaceIdele
        (infinitePlaceBelow (K := K) W)
        (x ^ infinitePlaceCompletionDegree
          (K := K) (L := L) W) := by
  classical
  let v := infinitePlaceBelow (K := K) W
  let W₀ :
      {U : InfinitePlace L //
        infinitePlaceBelow (K := K) U = v} :=
    ⟨W, rfl⟩
  apply Prod.ext
  · apply ContinuousMulEquiv.piUnits.injective
    funext r
    change
      infiniteComponent r
          (norm K L
            (infinitePlaceIdele W
              (infinitePlaceBaseUnitExtension
                (K := K) (L := L) W x))) =
        infiniteComponent r
          (infinitePlaceIdele v
            (x ^ infinitePlaceCompletionDegree
              (K := K) (L := L) W))
    by_cases hr : r = v
    · subst r
      rw [infiniteComponent_norm_eq_prod,
        infinitePlaceIdele_infiniteComponent_same]
      rw [Finset.prod_eq_single W₀]
      · rw [infinitePlaceIdele_infiniteComponent_same]
        let : W.1.LiesOver v.1 := ⟨rfl⟩
        let : Algebra v.Completion W.Completion :=
          NumberField.LiesOver.instAlgebraCompletion v W
        have hmap :
            algebraMap v.Completion W.Completion =
              AbsoluteValue.Completion.map v.1 W.1 :=
          AbsoluteValue.Completion.algebraMap_eq_of_liesOver v.1 W.1
        change
          LocalFieldTheory.normUnits v.Completion W.Completion
              (Units.map
                (AbsoluteValue.Completion.map v.1 W.1).toMonoidHom
                x) =
            x ^ Module.finrank v.Completion W.Completion
        rw [← hmap]
        simpa [
          LocalFieldTheory.IsNonarchimedeanLocalField.mapBaseUnitsToExtensionUnits,
          MonoidHom.id_apply] using
          (LocalFieldTheory.IsNonarchimedeanLocalField.normUnits_algebraMap_base
            (K := v.Completion) (L := W.Completion) x)
      · intro U _ hU
        have hUW : U.1 ≠ W := by
          intro h
          apply hU
          exact Subtype.ext h
        rw [
          infinitePlaceIdele_infiniteComponent_of_ne
            W U.1
            (infinitePlaceBaseUnitExtension
              (K := K) (L := L) W x)
            hUW,
          map_one]
      · simp
    · rw [
        infiniteComponent_norm_eq_prod,
        infinitePlaceIdele_infiniteComponent_of_ne
          v r
          (x ^ infinitePlaceCompletionDegree
            (K := K) (L := L) W)
          hr]
      apply Finset.prod_eq_one
      intro U _
      have hUW : U.1 ≠ W := by
        intro h
        apply hr
        calc
          r = infinitePlaceBelow (K := K) U.1 :=
            U.2.symm
          _ = v := by rw [h]
      rw [
        infinitePlaceIdele_infiniteComponent_of_ne
          W U.1
          (infinitePlaceBaseUnitExtension
            (K := K) (L := L) W x)
          hUW,
        map_one]
  · apply RestrictedProduct.ext
    intro q
    change
      finiteComponent q
          (norm K L
            (infinitePlaceIdele W
              (infinitePlaceBaseUnitExtension
                (K := K) (L := L) W x))) =
        finiteComponent q
          (infinitePlaceIdele v
            (x ^ infinitePlaceCompletionDegree
              (K := K) (L := L) W))
    rw [finiteComponent_norm_eq_prod,
      infinitePlaceIdele_finiteComponent]
    apply Finset.prod_eq_one
    intro U _
    rw [infinitePlaceIdele_finiteComponent, map_one]

theorem norm_infinitePlaceIdele_infinitePlaceBaseUnitExtension_of_isUnramified
    (W : InfinitePlace L)
    (hW : W.IsUnramified K)
    (x :
      ((infinitePlaceBelow (K := K) W).Completion)ˣ) :
    norm K L
        (infinitePlaceIdele W
          (infinitePlaceBaseUnitExtension
            (K := K) (L := L) W x)) =
      infinitePlaceIdele
        (infinitePlaceBelow (K := K) W) x := by
  let v := infinitePlaceBelow (K := K) W
  let : W.1.LiesOver v.1 := ⟨rfl⟩
  let : Algebra v.Completion W.Completion :=
    NumberField.LiesOver.instAlgebraCompletion v W
  have hDegree :
      Module.finrank v.Completion W.Completion = 1 :=
    InfinitePlace.IsUnramified.finrank_eq_one
      v hW
  rw [
    norm_infinitePlaceIdele_infinitePlaceBaseUnitExtension,
    show infinitePlaceCompletionDegree
        (K := K) (L := L) W = 1 by
      simpa only [infinitePlaceCompletionDegree, v] using hDegree,
    pow_one]

theorem norm_infinitePlaceIdele_infinitePlaceBaseUnitExtension_of_isReal
    (W : InfinitePlace L)
    (hWReal : W.IsReal)
    (x :
      ((infinitePlaceBelow (K := K) W).Completion)ˣ) :
    norm K L
        (infinitePlaceIdele W
          (infinitePlaceBaseUnitExtension
            (K := K) (L := L) W x)) =
      infinitePlaceIdele
        (infinitePlaceBelow (K := K) W) x := by
  apply
    norm_infinitePlaceIdele_infinitePlaceBaseUnitExtension_of_isUnramified
      (K := K) (L := L) W
  exact InfinitePlace.isUnramified_iff.mpr (Or.inl hWReal)

theorem ideleClassNorm_infinitePlaceIdeleClass_infinitePlaceBaseUnitExtension_of_isUnramified
    (W : InfinitePlace L)
    (hW : W.IsUnramified K)
    (x :
      ((infinitePlaceBelow (K := K) W).Completion)ˣ) :
    OrdinaryIdeleClass.normToBase K L
        (infinitePlaceIdeleClass W
          (infinitePlaceBaseUnitExtension
            (K := K) (L := L) W x)) =
      infinitePlaceIdeleClass
        (infinitePlaceBelow (K := K) W) x := by
  change
    OrdinaryIdeleClass.normToBase K L
        (QuotientGroup.mk'
          (principalSubgroup L)
          (infinitePlaceIdele W
            (infinitePlaceBaseUnitExtension
              (K := K) (L := L) W x))) =
      QuotientGroup.mk'
        (principalSubgroup K)
        (infinitePlaceIdele
          (infinitePlaceBelow (K := K) W) x)
  rw [
    ideleClassNorm_mk,
    norm_infinitePlaceIdele_infinitePlaceBaseUnitExtension_of_isUnramified
      (K := K) (L := L) W hW x]

theorem ideleClassNorm_infinitePlaceIdeleClass_infinitePlaceBaseUnitExtension_of_isReal
    (W : InfinitePlace L)
    (hWReal : W.IsReal)
    (x :
      ((infinitePlaceBelow (K := K) W).Completion)ˣ) :
    OrdinaryIdeleClass.normToBase K L
        (infinitePlaceIdeleClass W
          (infinitePlaceBaseUnitExtension
            (K := K) (L := L) W x)) =
      infinitePlaceIdeleClass
        (infinitePlaceBelow (K := K) W) x := by
  apply
    ideleClassNorm_infinitePlaceIdeleClass_infinitePlaceBaseUnitExtension_of_isUnramified
      (K := K) (L := L) W
  exact InfinitePlace.isUnramified_iff.mpr (Or.inl hWReal)

theorem ideleClassNorm_infinitePlaceIdeleClass_neg_one_of_isReal
    (W : InfinitePlace L)
    (hWReal : W.IsReal) :
    OrdinaryIdeleClass.normToBase K L
        (infinitePlaceIdeleClass W (-1 : W.Completionˣ)) =
      infinitePlaceIdeleClass
        (infinitePlaceBelow (K := K) W)
        (-1 :
          ((infinitePlaceBelow (K := K) W).Completion)ˣ) := by
  rw [← infinitePlaceBaseUnitExtension_neg_one
    (K := K) (L := L) W]
  exact
    ideleClassNorm_infinitePlaceIdeleClass_infinitePlaceBaseUnitExtension_of_isReal
      (K := K) (L := L) W hWReal
      (-1 :
        ((infinitePlaceBelow (K := K) W).Completion)ˣ)

end IdeleGroup
end
end


-- ClassFieldTheory.AbstractClassFieldTheory.Degree.PadicCyclicClosure
section
open scoped Topology

namespace ClassFormation

noncomputable section

universe u

variable
    {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]

def padicCyclicClosure (τ : G) : ClosedSubgroup G :=
  closedSubgroupGenerated (Set.range (fun _ : Unit => τ))

def padicCyclicClosureGenerator (τ : G) :
    padicCyclicClosure τ :=
  closedSubgroupGeneratedMap (fun _ : Unit => τ) ()

theorem padicCyclicClosure_isOpen_of_degree_ne_one
    (p : ℕ) [Fact p.Prime]
    (degree : G →ₜ* Multiplicative ℤ_[p])
    [Finite degree.toMonoidHom.ker]
    (τ : G)
    (hτ : degree τ ≠ 1) :
    IsOpen ((padicCyclicClosure τ : Subgroup G) : Set G) := by
  let Γ : ClosedSubgroup G :=
    padicCyclicClosure τ
  let inclusion : Γ →ₜ* G :=
    { toMonoidHom := Γ.toSubgroup.subtype
      continuous_toFun := continuous_subtype_val }
  let restrictedDegree : Γ →ₜ* Multiplicative ℤ_[p] :=
    degree.comp inclusion
  let R : Subgroup (Multiplicative ℤ_[p]) :=
    restrictedDegree.toMonoidHom.range
  let H : AddSubgroup ℤ_[p] :=
    R.toAddSubgroup'
  have hRclosed :
      IsClosed (R : Set (Multiplicative ℤ_[p])) := by
    change
      IsClosed (Set.range restrictedDegree)
    exact
      (isCompact_range
        restrictedDegree.continuous_toFun).isClosed
  have hHclosed :
      IsClosed (H : Set ℤ_[p]) := by
    change
      IsClosed
        ((fun z : ℤ_[p] => Multiplicative.ofAdd z) ⁻¹'
          (R : Set (Multiplicative ℤ_[p])))
    exact hRclosed.preimage continuous_ofAdd
  have hHne : H ≠ ⊥ := by
    intro hbot
    let γ : Γ :=
      padicCyclicClosureGenerator τ
    have hdegreeMem :
        degree τ ∈ R := by
      exact ⟨γ, rfl⟩
    have hdegreeAddMem :
        Multiplicative.toAdd (degree τ) ∈ H := by
      rw [Subgroup.mem_toAddSubgroup']
      exact hdegreeMem
    rw [hbot] at hdegreeAddMem
    have hdegreeAddZero :
        Multiplicative.toAdd (degree τ) = 0 := by
      simpa only [AddSubgroup.mem_bot] using hdegreeAddMem
    apply hτ
    apply Multiplicative.ext
    change Multiplicative.toAdd (degree τ) = 0
    exact hdegreeAddZero
  have hHopen :
      IsOpen (H : Set ℤ_[p]) :=
    PadicInt.addSubgroup_isOpen_of_isClosed_of_ne_bot
      p H hHclosed hHne
  have hRopen :
      IsOpen (R : Set (Multiplicative ℤ_[p])) := by
    change
      IsOpen
        ((fun z : Multiplicative ℤ_[p] =>
          Multiplicative.toAdd z) ⁻¹' (H : Set ℤ_[p]))
    exact hHopen.preimage continuous_toAdd
  have hRle :
      R ≤ degree.toMonoidHom.range := by
    rintro y ⟨γ, rfl⟩
    exact ⟨γ.1, rfl⟩
  have hDegreeRangeOpen :
      IsOpen
        (degree.toMonoidHom.range :
          Set (Multiplicative ℤ_[p])) :=
    Subgroup.isOpen_mono hRle hRopen
  have hRsubgroupOpen :
      IsOpen
        (R.subgroupOf degree.toMonoidHom.range :
          Set degree.toMonoidHom.range) :=
    Subgroup.subgroupOf_isOpen
      degree.toMonoidHom.range R hRopen
  let :
      Finite
        (degree.toMonoidHom.range ⧸
          R.subgroupOf degree.toMonoidHom.range) :=
    Subgroup.quotient_finite_of_isOpen'
      degree.toMonoidHom.range
      (R.subgroupOf degree.toMonoidHom.range)
      hDegreeRangeOpen hRsubgroupOpen
  have hΓmap :
      Γ.toSubgroup.map degree.toMonoidHom = R := by
    ext z
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact ⟨⟨γ, hγ⟩, rfl⟩
    · rintro ⟨γ, rfl⟩
      exact ⟨γ.1, γ.2, rfl⟩
  have htopmap :
      (⊤ : Subgroup G).map degree.toMonoidHom =
        degree.toMonoidHom.range := by
    ext z
    constructor
    · rintro ⟨g, _, rfl⟩
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g, Subgroup.mem_top g, rfl⟩
  have himage :
      (Γ.toSubgroup.map degree.toMonoidHom).relIndex
          ((⊤ : Subgroup G).map degree.toMonoidHom) ≠ 0 := by
    rw [hΓmap, htopmap, Subgroup.relIndex]
    exact Subgroup.index_ne_zero_of_finite
  let T : Subgroup G :=
    (⊤ : Subgroup G) ⊓ degree.toMonoidHom.ker
  let toKernel : T → degree.toMonoidHom.ker :=
    fun x => ⟨x.1, x.2.2⟩
  let : Finite T :=
    Finite.of_injective toKernel (by
      intro x y hxy
      apply Subtype.ext
      simpa [toKernel] using
        congrArg (fun z : degree.toMonoidHom.ker => (z : G)) hxy)
  have hkernel :
      (Γ.toSubgroup ⊓ degree.toMonoidHom.ker).relIndex
          ((⊤ : Subgroup G) ⊓ degree.toMonoidHom.ker) ≠ 0 := by
    rw [Subgroup.relIndex]
    change
      ((Γ.toSubgroup ⊓ degree.toMonoidHom.ker).subgroupOf T).index ≠ 0
    exact Subgroup.index_ne_zero_of_finite
  have hrel :
      Γ.toSubgroup.relIndex (⊤ : Subgroup G) ≠ 0 := by
    rw [
      relIndex_eq_map_relIndex_mul_inf_ker_relIndex
        degree.toMonoidHom le_top]
    exact Nat.mul_ne_zero himage hkernel
  have hindex : Γ.toSubgroup.index ≠ 0 := by
    simpa only [Subgroup.relIndex_top_right] using hrel
  let : Γ.toSubgroup.FiniteIndex :=
    ⟨hindex⟩
  exact
    Γ.toSubgroup.isOpen_of_isClosed_of_finiteIndex
      Γ.isClosed'

omit [CompactSpace G] in

theorem padicCyclicClosure_degree_injective_of_primePower_finiteCoordinate
    {Q : Type*} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (p : ℕ) [Fact p.Prime]
    (finiteCoordinate : G →ₜ* Q)
    (degree : G →ₜ* Multiplicative ℤ_[p])
    (hjoint :
      Function.Injective
        (fun g : G => (finiteCoordinate g, degree g)))
    (γ : G)
    (m n : ℕ)
    (hn : 0 < n)
    (hfinite : (finiteCoordinate γ) ^ (p ^ m) = 1)
    (hdegree :
      degree γ =
        (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n) :
    Function.Injective
      ((degree.toMonoidHom.comp
        (padicCyclicClosure γ).toSubgroup.subtype) :
        padicCyclicClosure γ →
          Multiplicative ℤ_[p]) := by
  let Γ : ClosedSubgroup G :=
    padicCyclicClosure γ
  let inclusion : Γ.toSubgroup →ₜ* G :=
    { toMonoidHom := Γ.toSubgroup.subtype
      continuous_toFun := continuous_subtype_val }
  let restrictedDegree :
      Γ.toSubgroup →ₜ* Multiplicative ℤ_[p] :=
    degree.comp inclusion
  have hkernel :
      ∀ z : Γ.toSubgroup,
        restrictedDegree z = 1 →
          z = 1 := by
    intro z hzdegree
    let c : ℕ :=
      n * p ^ m
    let J : AddSubgroup ℤ_[p] :=
      (Ideal.span ({(c : ℤ_[p])} : Set ℤ_[p])).toAddSubgroup
    have hcne : c ≠ 0 := by
      exact
        Nat.mul_ne_zero (Nat.ne_of_gt hn)
          (pow_ne_zero m (Fact.out : p.Prime).ne_zero)
    have hJrange :
        (J : Set ℤ_[p]) =
          Set.range (fun a : ℤ_[p] => a * (c : ℤ_[p])) := by
      ext x
      constructor
      · intro hx
        change
          x ∈ Ideal.span
            ({(c : ℤ_[p])} : Set ℤ_[p]) at hx
        rw [Ideal.mem_span_singleton] at hx
        obtain ⟨a, rfl⟩ := hx
        exact ⟨a, mul_comm _ _⟩
      · rintro ⟨a, rfl⟩
        change
          a * (c : ℤ_[p]) ∈
            Ideal.span ({(c : ℤ_[p])} : Set ℤ_[p])
        rw [Ideal.mem_span_singleton]
        exact ⟨a, mul_comm _ _⟩
    have hJclosed : IsClosed (J : Set ℤ_[p]) := by
      rw [hJrange]
      exact
        (isCompact_range
          (continuous_id.mul continuous_const)).isClosed
    have hJne : J ≠ ⊥ := by
      intro hbot
      have hcMem : (c : ℤ_[p]) ∈ J := by
        change
          (c : ℤ_[p]) ∈
            Ideal.span ({(c : ℤ_[p])} : Set ℤ_[p])
        exact Ideal.subset_span (by simp)
      rw [hbot] at hcMem
      have hc0 : (c : ℤ_[p]) = 0 := by
        simpa only [AddSubgroup.mem_bot] using hcMem
      have hc0' : c = 0 := by
        exact_mod_cast hc0
      exact hcne hc0'
    have hJopen : IsOpen (J : Set ℤ_[p]) :=
      PadicInt.addSubgroup_isOpen_of_isClosed_of_ne_bot
        p J hJclosed hJne
    let O : Set G :=
      finiteCoordinate ⁻¹' {finiteCoordinate z.1} ∩
        (fun g : G =>
          Multiplicative.toAdd (degree g)) ⁻¹'
            (J : Set ℤ_[p])
    have hOopen : IsOpen O := by
      exact
        ((isOpen_discrete
          ({finiteCoordinate z.1} : Set Q)).preimage
            finiteCoordinate.continuous_toFun).inter
          (hJopen.preimage
            (continuous_toAdd.comp
              degree.continuous_toFun))
    have hzO : z.1 ∈ O := by
      refine ⟨rfl, ?_⟩
      change
        Multiplicative.toAdd (restrictedDegree z) ∈ J
      rw [hzdegree]
      exact J.zero_mem
    have hzclosure :
        z.1 ∈
          closure
            (((Subgroup.closure
              (Set.range (fun _ : Unit => γ))) :
                Subgroup G) :
              Set G) := by
      exact z.2
    obtain ⟨y, hyO, hyGenerated⟩ :=
      mem_closure_iff.mp hzclosure O hOopen hzO
    have hrange :
        Set.range (fun _ : Unit => γ) =
          ({γ} : Set G) := by
      ext x
      constructor
      · rintro ⟨u, rfl⟩
        simp
      · intro hx
        rw [Set.mem_singleton_iff] at hx
        exact ⟨(), hx.symm⟩
    have hyZPowers :
        y ∈ Subgroup.zpowers γ := by
      rw [Subgroup.zpowers_eq_closure, ← hrange]
      exact hyGenerated
    obtain ⟨k, hk⟩ :=
      Subgroup.mem_zpowers_iff.mp hyZPowers
    have hyJ :
        Multiplicative.toAdd (degree y) ∈ J :=
      hyO.2
    have hyJ' :
        (k : ℤ_[p]) * (n : ℤ_[p]) ∈ J := by
      rw [← hk, map_zpow, hdegree] at hyJ
      simpa using hyJ
    change
      (k : ℤ_[p]) * (n : ℤ_[p]) ∈
        Ideal.span ({(c : ℤ_[p])} : Set ℤ_[p]) at hyJ'
    rw [Ideal.mem_span_singleton] at hyJ'
    obtain ⟨a, ha⟩ := hyJ'
    have hnZ : (n : ℤ_[p]) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hn
    have hcancel :
        a * (p : ℤ_[p]) ^ m =
          (k : ℤ_[p]) := by
      apply mul_left_cancel₀ hnZ
      calc
        (n : ℤ_[p]) *
            (a * (p : ℤ_[p]) ^ m) =
            a * (c : ℤ_[p]) := by
              simp only [c, Nat.cast_mul, Nat.cast_pow]
              ring
        _ = (k : ℤ_[p]) * (n : ℤ_[p]) := by
          simpa [mul_comm] using ha.symm
        _ = (n : ℤ_[p]) * (k : ℤ_[p]) := mul_comm _ _
    have hkSpan :
        (k : ℤ_[p]) ∈
          Ideal.span
            ({(p : ℤ_[p]) ^ m} : Set ℤ_[p]) := by
      rw [Ideal.mem_span_singleton]
      exact ⟨a, by simpa [mul_comm] using hcancel.symm⟩
    have hkMod :
        PadicInt.toZModPow m (k : ℤ_[p]) = 0 := by
      rw [← PadicInt.ker_toZModPow m,
        RingHom.mem_ker] at hkSpan
      exact hkSpan
    have hkMod' :
        (k : ZMod (p ^ m)) = 0 := by
      simpa only [map_intCast] using hkMod
    have hkdiv :
        ((p ^ m : ℕ) : ℤ) ∣ k :=
      (CharP.intCast_eq_zero_iff
        (ZMod (p ^ m)) (p ^ m) k).1 hkMod'
    obtain ⟨l, hl⟩ := hkdiv
    have hfinitePower :
        finiteCoordinate y = 1 := by
      rw [← hk, map_zpow, hl]
      calc
        finiteCoordinate γ ^
              (((p ^ m : ℕ) : ℤ) * l) =
            (finiteCoordinate γ ^
              ((p ^ m : ℕ) : ℤ)) ^ l := by
                rw [zpow_mul]
        _ = 1 := by
          rw [zpow_natCast, hfinite, one_zpow]
    have hzfinite :
        finiteCoordinate z.1 = 1 := by
      exact hyO.1.symm.trans hfinitePower
    have hzG : z.1 = (1 : G) := by
      apply hjoint
      apply Prod.ext
      · simpa only [map_one] using hzfinite
      · have hzdegree' : degree z.1 = 1 := by
          dsimp [restrictedDegree, inclusion] at hzdegree
          exact hzdegree
        simpa only [map_one] using hzdegree'
    exact Subtype.ext hzG
  intro x y hxy
  have hxy' : restrictedDegree x = restrictedDegree y := by
    change degree (x : G) = degree (y : G)
    change degree (x : G) = degree (y : G) at hxy
    exact hxy
  have hquotient :
      restrictedDegree (x * y⁻¹) = 1 := by
    rw [map_mul, map_inv, hxy', mul_inv_cancel]
  have hunit :
      x * y⁻¹ = 1 :=
    hkernel (x * y⁻¹) hquotient
  exact mul_inv_eq_one.mp hunit

end

end ClassFormation
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.FinitePrime
section
open scoped NumberField

noncomputable section

namespace IdeleGroup

open NumberField IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

def finitePrimeIdele
    (v : HeightOneSpectrum (𝓞 K)) :
    IdeleGroup K :=
  finitePlaceIdele v (FiniteIdeleGroup.chosenLocalOrderSection v 1)

@[simp]
theorem fractionalIdeal_finitePrimeIdele
    (v : HeightOneSpectrum (𝓞 K)) :
    fractionalIdeal (finitePrimeIdele v) =
      FractionalIdealGroup.prime v := by
  apply FractionalIdealGroup.ext_count
  intro w
  change
    FractionalIdeal.count K w
        ((FiniteIdeleGroup.fractionalIdeal
          (finitePrimeIdele v).2 :
            FractionalIdealGroup K) :
          FractionalIdeal
            (nonZeroDivisors (𝓞 K)) K) =
      FractionalIdeal.count K w
        ((FractionalIdealGroup.prime v :
            FractionalIdealGroup K) :
          FractionalIdeal
            (nonZeroDivisors (𝓞 K)) K)
  rw [FiniteIdeleGroup.fractionalIdeal]
  change
    FractionalIdeal.count K w
        (((FractionalIdealGroup.factorization
          (FiniteIdeleGroup.valuationVector
            (finitePrimeIdele v).2) :
              FractionalIdealGroup K) :
            FractionalIdeal
              (nonZeroDivisors (𝓞 K)) K)) =
      FractionalIdeal.count K w
        (v.asIdeal :
          FractionalIdeal
            (nonZeroDivisors (𝓞 K)) K)
  rw [FractionalIdealGroup.count_factorization,
    FiniteIdeleGroup.valuationVector_apply]
  by_cases hw : w = v
  · subst w
    rw [← finiteComponent_apply, finitePrimeIdele,
      finitePlaceIdele_finiteComponent_same,
      FiniteIdeleGroup.localOrder_chosenLocalOrderSection,
      FractionalIdeal.count_self]
  · rw [← finiteComponent_apply, finitePrimeIdele,
      finitePlaceIdele_finiteComponent_of_ne
        v w (FiniteIdeleGroup.chosenLocalOrderSection v 1) hw,
      map_one]
    change
      0 =
        FractionalIdeal.count K w
          (v.asIdeal :
            FractionalIdeal
              (nonZeroDivisors (𝓞 K)) K)
    rw [FractionalIdeal.count_maximal_coprime K w (Ne.symm hw)]

@[simp]
theorem idealClass_finitePrimeIdele
    (v : HeightOneSpectrum (𝓞 K)) :
    idealClass (finitePrimeIdele v) =
      ClassGroup.mk K (FractionalIdealGroup.prime v) := by
  change
    ClassGroup.mk K (fractionalIdeal (finitePrimeIdele v)) =
      ClassGroup.mk K (FractionalIdealGroup.prime v)
  rw [fractionalIdeal_finitePrimeIdele]

end IdeleGroup
end
end


-- ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.UnramifiedPrimeArtin
section
open scoped NumberField Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain IdeleGroup

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

def finitePlacePrimeArtin
    (v : HeightOneSpectrum (𝓞 K)) :
    L ≃ₐ[K] L :=
  Reciprocity.globalArtinMonoidHom
    (K := K) (L := L) (finitePrimeIdele v)

@[simp]
theorem finitePlacePrimeArtin_eq_chosenFinitePlaceArtin
    (v : HeightOneSpectrum (𝓞 K)) :
    finitePlacePrimeArtin (K := K) (L := L) v =
      Reciprocity.chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v
        (FiniteIdeleGroup.chosenLocalOrderSection v 1) := by
  rw [finitePlacePrimeArtin, finitePrimeIdele,
    Reciprocity.globalArtinMonoidHom_finitePlaceIdele]

theorem
    chosenFinitePlaceArtin_eq_of_localOrder_eq_of_chosenUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v)
    {x y : (v.adicCompletion K)ˣ}
    (hxy :
      FiniteIdeleGroup.localOrder v x =
        FiniteIdeleGroup.localOrder v y) :
    Reciprocity.chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v x =
      Reciprocity.chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v y := by
  have hunit :
      x * y⁻¹ ∈
        (v.adicCompletionIntegers K).units := by
    apply
      (FiniteIdeleGroup.localOrder_eq_zero_iff
        v (x * y⁻¹)).1
    rw [map_mul, map_inv, hxy]
    simp
  have hker :
      x * y⁻¹ ∈
        (Reciprocity.chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v).ker := by
    rw [
      Reciprocity.chosenFinitePlaceArtinMonoidHom_ker
        (K := K) (L := L) v]
    exact
      adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v hunram hunit
  exact
    mul_inv_eq_one.mp
      (by
        simpa only [map_mul, map_inv] using
          MonoidHom.mem_ker.mp hker)

theorem
    chosenFinitePlaceArtin_eq_primeArtin_zpow_of_chosenUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v)
    (x : (v.adicCompletion K)ˣ) :
    Reciprocity.chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v x =
      finitePlacePrimeArtin (K := K) (L := L) v ^
        (FiniteIdeleGroup.localOrder v x).toAdd := by
  rw [finitePlacePrimeArtin_eq_chosenFinitePlaceArtin]
  let n := (FiniteIdeleGroup.localOrder v x).toAdd
  calc
    Reciprocity.chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v x =
        Reciprocity.chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          ((FiniteIdeleGroup.chosenLocalOrderSection v 1) ^ n) := by
      apply
        chosenFinitePlaceArtin_eq_of_localOrder_eq_of_chosenUnramified
          (K := K) (L := L) v hunram
      apply Multiplicative.ext
      rw [map_zpow, Int.toAdd_zpow,
        FiniteIdeleGroup.localOrder_chosenLocalOrderSection]
      simp only [n, one_mul]
    _ =
        Reciprocity.chosenFinitePlaceArtinMonoidHom
            (K := K) (L := L) v
            (FiniteIdeleGroup.chosenLocalOrderSection v 1) ^ n := by
      exact map_zpow
        (Reciprocity.chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v)
        (FiniteIdeleGroup.chosenLocalOrderSection v 1) n

theorem
    finitePlaceDecompositionGroup_eq_zpowers_finitePlacePrimeArtin_of_chosenUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    finitePlaceDecompositionGroup
        (K := K) (L := L) v =
      Subgroup.zpowers
        (finitePlacePrimeArtin
          (K := K) (L := L) v) := by
  rw [
    ← Reciprocity.chosenFinitePlaceArtinMonoidHom_range
      (K := K) (L := L) v]
  apply le_antisymm
  · rintro σ ⟨x, rfl⟩
    rw [
      chosenFinitePlaceArtin_eq_primeArtin_zpow_of_chosenUnramified
        (K := K) (L := L) v hunram x]
    exact
      Subgroup.zpow_mem_zpowers
        (finitePlacePrimeArtin
          (K := K) (L := L) v)
        (FiniteIdeleGroup.localOrder v x).toAdd
  · intro σ hσ
    obtain ⟨n, rfl⟩ :=
      (Subgroup.mem_zpowers_iff.mp hσ)
    refine
      ⟨(FiniteIdeleGroup.chosenLocalOrderSection v 1) ^ n, ?_⟩
    rw [map_zpow,
      ← finitePlacePrimeArtin_eq_chosenFinitePlaceArtin
        (K := K) (L := L) v]

theorem
    orderOf_finitePlacePrimeArtin_eq_finitePlaceLocalDegree_of_chosenUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    orderOf
        (finitePlacePrimeArtin
          (K := K) (L := L) v) =
      finitePlaceLocalDegree
        (K := K) (L := L) v := by
  calc
    orderOf
        (finitePlacePrimeArtin
          (K := K) (L := L) v) =
        Nat.card
          (Subgroup.zpowers
            (finitePlacePrimeArtin
              (K := K) (L := L) v)) :=
      (Nat.card_zpowers
        (finitePlacePrimeArtin
          (K := K) (L := L) v)).symm
    _ =
        Nat.card
          (finitePlaceDecompositionGroup
            (K := K) (L := L) v) := by
      rw [
        finitePlaceDecompositionGroup_eq_zpowers_finitePlacePrimeArtin_of_chosenUnramified
          (K := K) (L := L) v hunram]
    _ =
        finitePlaceLocalDegree
          (K := K) (L := L) v :=
      finitePlaceDecompositionGroup_card_eq_localDegree
        (K := K) (L := L) v

theorem
    finitePlacePrimeArtin_eq_one_iff_splitsCompletely_of_chosenUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    finitePlacePrimeArtin
          (K := K) (L := L) v =
        1 ↔
      FinitePlaceSplitsCompletely
        (K := K) (L := L) v := by
  rw [
    finitePlaceSplitsCompletely_iff_localDegree_eq_one,
    ←
      orderOf_finitePlacePrimeArtin_eq_finitePlaceLocalDegree_of_chosenUnramified
        (K := K) (L := L) v hunram]
  exact orderOf_eq_one_iff.symm

end GlobalClassFields
end GlobalClassFieldTheory
end
end


-- Catalan.Density.CyclicKummerCentralizer
section
open NumberField
noncomputable section
namespace Catalan.A3

lemma exists_cyclic_kummer_centralizer_element (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp7 : 7 ≤ p) (hq2 : q ≠ 2) (hdegree : ¬ q ∣ (p - 1) / 2) :
    ∃ (γ : G p (F p)) (τ : Msub p q ≃ₐ[Bsub p q] Msub p q),
      (∀ σ : G p (F p), σ ∈ Subgroup.zpowers γ) ∧
      τ ≠ 1 ∧ τ ^ q = 1 ∧
      Function.Surjective
        (LinearMap.toSpanSingleton (Polynomial (ZMod q))
          (Module.AEval' ((UnitModule.unitRepresentation p (F p) q).dual γ))
          (Module.AEval'.of ((UnitModule.unitRepresentation p (F p) q).dual γ)
            (kummerFunctional p q τ))) ∧
      ∀ σ : Msub p q ≃ₐ[ℚ] Msub p q,
        σ * τ.restrictScalars ℚ = τ.restrictScalars ℚ * σ →
          (∀ b : Bsub p q, σ (algebraMap (Bsub p q) (Msub p q) b) =
            algebraMap (Bsub p q) (Msub p q) b) ∧ σ ^ q = 1 := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hp2 : p ≠ 2 := by omega
  have instCyclicF : IsCyclic (G p (F p)) := gal_F_cyclic p Fact.out
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := G p (F p))
  have horder : orderOf γ = (p - 1) / 2 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, card_gal_F p Fact.out hp2]
  obtain ⟨f, hf0, hfcyc, hrig⟩ := F_unit_dual_projective_generator p q hp7 hq2 hdegree γ hγ
  obtain ⟨τ, hτ⟩ := exists_kummer_aut_of_functional p q f
  refine ⟨γ, τ, hγ, ?_, kummerGal_pow_eq_one p q τ, ?_, ?_⟩
  · intro heq
    rw [heq, kummerFunctional_one] at hτ
    exact hf0 hτ.symm
  · rw [hτ]
    exact hfcyc
  · intro σ hcomm
    obtain ⟨k, hk, hkpow⟩ := Finset.mem_image.mp
      ((mem_zpowers_iff_mem_range_orderOf).mp (hγ (restrictToF p q hp σ)))
    have hkn : k < (p - 1) / 2 := by
      rw [Finset.mem_range, horder] at hk
      exact hk
    have heigen := commuting_kummerFunctional_eigen p q hp σ τ hcomm
    rw [hτ, ← hkpow, map_pow] at heigen
    obtain ⟨hk0, hscalar⟩ := hrig k hkn (cyclotomicScalar p q σ)⁻¹ heigen
    have hF : restrictToF p q hp σ = 1 := by rw [← hkpow, hk0, pow_zero]
    have hχ : cyclotomicScalar p q σ = 1 := inv_eq_one.mp hscalar
    exact ⟨fixes_B_of_restrictToF_eq_one_of_zeta_fixed p q hp σ hF
      ((cyclotomicScalar_eq_one_iff p q σ).mp hχ),
      abs_pow_eq_one_of_restrictToF_eq_one_of_scalar_eq_one p q hp σ hF hχ⟩

end Catalan.A3
end
end


-- Catalan.Density.ResiduePowerMap
section
noncomputable section
namespace Catalan.Kummer

lemma residue_power_map_tower
    (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (q : ℕ) (P : Ideal T) (u : Rˣ)
    (hres : ∃ v : (R ⧸ P.under R)ˣ,
      v ^ q = Units.map (Ideal.Quotient.mk (P.under R)).toMonoidHom u) :
    ∃ v : (S ⧸ P.under S)ˣ,
      v ^ q = Units.map (Ideal.Quotient.mk (P.under S)).toMonoidHom
        (Units.map (algebraMap R S).toMonoidHom u) := by
  let instLiesOver : (P.under S).LiesOver (P.under R) := by
    exact Ideal.LiesOver.tower_bot P (P.under S) (P.under R)
  obtain ⟨v, hv⟩ := hres
  have hsq :
      (algebraMap (R ⧸ P.under R) (S ⧸ P.under S)).toMonoidHom.comp
          (Ideal.Quotient.mk (P.under R)).toMonoidHom =
        (Ideal.Quotient.mk (P.under S)).toMonoidHom.comp
          (algebraMap R S).toMonoidHom := by
    ext r
    exact Ideal.Quotient.algebraMap_mk_of_liesOver (P.under S) (P.under R) r
  let vS : (S ⧸ P.under S)ˣ :=
    Units.map (algebraMap (R ⧸ P.under R) (S ⧸ P.under S)).toMonoidHom v
  refine ⟨vS, ?_⟩
  rw [show vS ^ q = Units.map
      (algebraMap (R ⧸ P.under R) (S ⧸ P.under S)).toMonoidHom (v ^ q) by
        rw [map_pow]]
  rw [hv]
  calc
    Units.map (algebraMap (R ⧸ P.under R) (S ⧸ P.under S)).toMonoidHom
        (Units.map (Ideal.Quotient.mk (P.under R)).toMonoidHom u) =
      Units.map ((algebraMap (R ⧸ P.under R) (S ⧸ P.under S)).toMonoidHom.comp
        (Ideal.Quotient.mk (P.under R)).toMonoidHom) u := by
          simp only [Units.map_comp, MonoidHom.comp_apply]
    _ = Units.map ((Ideal.Quotient.mk (P.under S)).toMonoidHom.comp
        (algebraMap R S).toMonoidHom) u := by rw [hsq]
    _ = Units.map (Ideal.Quotient.mk (P.under S)).toMonoidHom
        (Units.map (algebraMap R S).toMonoidHom u) := by
          simp only [Units.map_comp, MonoidHom.comp_apply]

end Catalan.Kummer
end
end


import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book088GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book089AlgebraicNumberTheory

-- ClassFieldTheory.LubinTate.Padic.CompletedChangedStandardUnramified
section
noncomputable section

namespace LubinTate

open scoped ValuativeRel

open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

theorem
    padicCompletedChangedUniformizerPrimeElement_isUniformizer_in_changedField_and_compositum
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let D := padicCompletedChangedUniformizerFixedField p u n
    let M := padicCompletedStandardChangedCompositum p u n
    letI : NontriviallyNormedField D :=
      finiteExtensionSpectralNormedField ℚ_[p] D
    letI : ValuativeRel D :=
      finiteExtensionSpectralValuativeRel ℚ_[p] D
    let : IsNonarchimedeanLocalField D :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
    letI : NontriviallyNormedField M :=
      finiteExtensionSpectralNormedField ℚ_[p] M
    letI : ValuativeRel M :=
      finiteExtensionSpectralValuativeRel ℚ_[p] M
    let : IsNonarchimedeanLocalField M :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
    (localCompleteDVF D).valuation.IsUniformizer
        (padicCompletedChangedUniformizerPrimeElement p u n : D) ∧
      (localCompleteDVF M).valuation.IsUniformizer
        (algebraMap D M
          (padicCompletedChangedUniformizerPrimeElement p u n)) := by
  let D := padicCompletedChangedUniformizerFixedField p u n
  let M := padicCompletedStandardChangedCompositum p u n
  let A := padicCompletedUnramifiedField p
  let E := padicCompletedLevelField p n
  let padicBase := (padicLocalField p).toCompleteDVF
  let canonicalBase := localCompleteDVF ℚ_[p]
  let coefficient := padicCompletedUnramifiedCompleteDVF p
  let ambient := padicCompletedLevelCompleteDVF p n
  let : NontriviallyNormedField D :=
    finiteExtensionSpectralNormedField ℚ_[p] D
  let : ValuativeRel D :=
    finiteExtensionSpectralValuativeRel ℚ_[p] D
  let : IsNonarchimedeanLocalField D :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
  let : NontriviallyNormedField M :=
    finiteExtensionSpectralNormedField ℚ_[p] M
  let : ValuativeRel M :=
    finiteExtensionSpectralValuativeRel ℚ_[p] M
  let : IsNonarchimedeanLocalField M :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
  let :
      Valuation.HasExtension (ValuativeRel.valuation ℚ_[p])
        (ValuativeRel.valuation D) :=
    finiteExtensionSpectralValuation_hasExtension ℚ_[p] D
  let :
      Valuation.HasExtension (ValuativeRel.valuation ℚ_[p])
        (ValuativeRel.valuation M) :=
    finiteExtensionSpectralValuation_hasExtension ℚ_[p] M
  let :
      canonicalBase.valuation.HasExtension
        (localCompleteDVF D).valuation :=
    localCompleteDVFValuation_hasExtension ℚ_[p] D
  let :
      canonicalBase.valuation.HasExtension
        (localCompleteDVF M).valuation :=
    localCompleteDVFValuation_hasExtension ℚ_[p] M
  let : padicBase.valuation.HasExtension coefficient.valuation :=
    padicCompletedUnramifiedValuation_hasExtension p
  let : coefficient.valuation.HasExtension ambient.valuation :=
    padicCompletedLevelCompleteDVF_hasExtension p n
  let : padicBase.valuation.HasExtension ambient.valuation :=
    ValuationTheory.DiscreteValuationField.Valuation.hasExtension_trans
      padicBase.valuation coefficient.valuation
      ambient.valuation
  let : canonicalBase.valuation.HasExtension ambient.valuation :=
    localCompleteDVFValuation_hasExtension_of_padicLocalField
      p ambient.valuation
  let inclusionD : D →+* E := D.val.toRingHom
  have inclusionD_comp :
      inclusionD.comp (algebraMap ℚ_[p] D) =
        algebraMap ℚ_[p] E := by
    ext x
    exact D.val.commutes x
  let :
      canonicalBase.valuation.HasExtension
        (ambient.valuation.comap inclusionD) :=
    hasExtension_comap_of_algebraMap_compatible
      inclusionD inclusionD_comp
  let inclusionM : M →+* E := M.val.toRingHom
  have inclusionM_comp :
      inclusionM.comp (algebraMap ℚ_[p] M) =
        algebraMap ℚ_[p] E := by
    ext x
    exact M.val.commutes x
  let :
      canonicalBase.valuation.HasExtension
        (ambient.valuation.comap inclusionM) :=
    hasExtension_comap_of_algebraMap_compatible
      inclusionM inclusionM_comp
  have hthetaAmbient :
      ambient.valuation.IsUniformizer
        (((padicChangedUniformizerThetaValue p u n :
          ambient.valuationSubring) : E)) :=
    padicChangedUniformizerThetaValue_isUniformizer p u n
  have hthetaD :
      (localCompleteDVF D).valuation.IsUniformizer
        (padicCompletedChangedUniformizerPrimeElement p u n : D) := by
    apply
      isUniformizer_of_ambient_image_isUniformizer
        canonicalBase (localCompleteDVF D) ambient inclusionD
    change
      ambient.valuation.IsUniformizer
        (((padicChangedUniformizerThetaValue p u n :
          ambient.valuationSubring) : E))
    exact hthetaAmbient
  have hthetaM :
      (localCompleteDVF M).valuation.IsUniformizer
        (algebraMap D M
          (padicCompletedChangedUniformizerPrimeElement p u n)) := by
    apply
      isUniformizer_of_ambient_image_isUniformizer
        canonicalBase (localCompleteDVF M) ambient inclusionM
    change
      ambient.valuation.IsUniformizer
        (((padicChangedUniformizerThetaValue p u n :
          ambient.valuationSubring) : E))
    exact hthetaAmbient
  exact ⟨hthetaD, hthetaM⟩

theorem
    padicCompletedStandardChangedCompositum_ramificationIndex_eq_one
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let D := padicCompletedChangedUniformizerFixedField p u n
    let M := padicCompletedStandardChangedCompositum p u n
    letI : NontriviallyNormedField D :=
      finiteExtensionSpectralNormedField ℚ_[p] D
    letI : ValuativeRel D :=
      finiteExtensionSpectralValuativeRel ℚ_[p] D
    let : IsNonarchimedeanLocalField D :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
    letI : NontriviallyNormedField M :=
      finiteExtensionSpectralNormedField ℚ_[p] M
    letI : ValuativeRel M :=
      finiteExtensionSpectralValuativeRel ℚ_[p] M
    let : IsNonarchimedeanLocalField M :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
    let :
        Valuation.HasExtension (ValuativeRel.valuation D)
          (ValuativeRel.valuation M) :=
      finiteExtensionSpectralValuation_hasExtension_of_tower ℚ_[p] D M
    let :
        (localCompleteDVF D).valuation.HasExtension
          (localCompleteDVF M).valuation :=
      localCompleteDVFValuation_hasExtension D M
    ramificationIndex (localCompleteDVF D).toDVF
      (localCompleteDVF M).toDVF = 1 := by
  let D := padicCompletedChangedUniformizerFixedField p u n
  let M := padicCompletedStandardChangedCompositum p u n
  let : NontriviallyNormedField D :=
    finiteExtensionSpectralNormedField ℚ_[p] D
  let : ValuativeRel D :=
    finiteExtensionSpectralValuativeRel ℚ_[p] D
  let : IsNonarchimedeanLocalField D :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
  let : NontriviallyNormedField M :=
    finiteExtensionSpectralNormedField ℚ_[p] M
  let : ValuativeRel M :=
    finiteExtensionSpectralValuativeRel ℚ_[p] M
  let : IsNonarchimedeanLocalField M :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
  let :
      Valuation.HasExtension (ValuativeRel.valuation D)
        (ValuativeRel.valuation M) :=
    finiteExtensionSpectralValuation_hasExtension_of_tower ℚ_[p] D M
  let :
      (localCompleteDVF D).valuation.HasExtension
        (localCompleteDVF M).valuation :=
    localCompleteDVFValuation_hasExtension D M
  let base := localCompleteDVF D
  let target := localCompleteDVF M
  obtain ⟨hthetaD, hthetaM⟩ :=
    padicCompletedChangedUniformizerPrimeElement_isUniformizer_in_changedField_and_compositum
      p u n
  let thetaInteger : base.valuationSubring :=
    ⟨padicCompletedChangedUniformizerPrimeElement p u n,
      hthetaD.val_lt_one.le⟩
  have hthetaMap :
      target.valuation.IsUniformizer
        (((integerMap base.toDVF target.toDVF thetaInteger :
          target.valuationSubring) : M)) := by
    rw [integerMap_apply]
    exact hthetaM
  exact
    LocalFieldTheory.DiscreteValuationField.ValuedExtension.ramificationIndex_eq_one_of_integerMap_uniformizer
      base target thetaInteger
      (by simpa only [thetaInteger] using hthetaD)
      hthetaMap

theorem
    padicCompletedStandardChangedCompositum_isUnramifiedValuedExtension
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let D := padicCompletedChangedUniformizerFixedField p u n
    let M := padicCompletedStandardChangedCompositum p u n
    let : FiniteDimensional D M :=
      FiniteDimensional.right ℚ_[p] D M
    let : Algebra.IsSeparable D M :=
      Algebra.isSeparable_tower_top_of_isSeparable
        (F := ℚ_[p]) (L := D) (E := M)
    letI : NontriviallyNormedField D :=
      finiteExtensionSpectralNormedField ℚ_[p] D
    letI : ValuativeRel D :=
      finiteExtensionSpectralValuativeRel ℚ_[p] D
    let : IsNonarchimedeanLocalField D :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
    letI : NontriviallyNormedField M :=
      finiteExtensionSpectralNormedField ℚ_[p] M
    letI : ValuativeRel M :=
      finiteExtensionSpectralValuativeRel ℚ_[p] M
    let : IsNonarchimedeanLocalField M :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
    let :
        Valuation.HasExtension (ValuativeRel.valuation D)
          (ValuativeRel.valuation M) :=
      finiteExtensionSpectralValuation_hasExtension_of_tower ℚ_[p] D M
    let :
        (localCompleteDVF D).valuation.HasExtension
          (localCompleteDVF M).valuation :=
      localCompleteDVFValuation_hasExtension D M
    let :
        IsScalarTower (localCompleteDVF D).valuationSubring
          (localCompleteDVF M).valuationSubring M :=
      IsScalarTower.of_algebraMap_eq' rfl
    let :
        Module.Finite (ValuativeRel.valuation D).integer
          (ValuativeRel.valuation M).integer := by
      change
        Module.Finite (localCompleteDVF D).valuationSubring
          (localCompleteDVF M).valuationSubring
      exact
        ValuationTheory.DiscreteValuationField.ValuedExtension.moduleFinite_target_valuationSubring_of_finite_separable
          (localCompleteDVF D) (localCompleteDVF M)
    LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
      D M := by
  let D := padicCompletedChangedUniformizerFixedField p u n
  let M := padicCompletedStandardChangedCompositum p u n
  let : FiniteDimensional D M :=
    FiniteDimensional.right ℚ_[p] D M
  let : Algebra.IsSeparable D M :=
    Algebra.isSeparable_tower_top_of_isSeparable
      (F := ℚ_[p]) (L := D) (E := M)
  let : NontriviallyNormedField D :=
    finiteExtensionSpectralNormedField ℚ_[p] D
  let : ValuativeRel D :=
    finiteExtensionSpectralValuativeRel ℚ_[p] D
  let : IsNonarchimedeanLocalField D :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
  let : NontriviallyNormedField M :=
    finiteExtensionSpectralNormedField ℚ_[p] M
  let : ValuativeRel M :=
    finiteExtensionSpectralValuativeRel ℚ_[p] M
  let : IsNonarchimedeanLocalField M :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
  let :
      Valuation.HasExtension (ValuativeRel.valuation D)
        (ValuativeRel.valuation M) :=
    finiteExtensionSpectralValuation_hasExtension_of_tower ℚ_[p] D M
  let :
      (localCompleteDVF D).valuation.HasExtension
        (localCompleteDVF M).valuation :=
    localCompleteDVFValuation_hasExtension D M
  let :
      IsScalarTower (localCompleteDVF D).valuationSubring
        (localCompleteDVF M).valuationSubring M :=
    IsScalarTower.of_algebraMap_eq' rfl
  let :
      Module.Finite (ValuativeRel.valuation D).integer
        (ValuativeRel.valuation M).integer := by
    change
      Module.Finite (localCompleteDVF D).valuationSubring
        (localCompleteDVF M).valuationSubring
    exact
      ValuationTheory.DiscreteValuationField.ValuedExtension.moduleFinite_target_valuationSubring_of_finite_separable
        (localCompleteDVF D) (localCompleteDVF M)
  let base := localCompleteDVF D
  let target := localCompleteDVF M
  let :
      Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.moduleIsTorsionFree_target_valuationSubring_of_finite_separable
      base target
  have hramification :
      ramificationIndex base.toDVF target.toDVF = 1 :=
    padicCompletedStandardChangedCompositum_ramificationIndex_eq_one
      p u n
  exact {
    maximalIdeal_ramificationIdx_eq_one := by
      change target.maximalIdeal.ramificationIdx base.valuationSubring = 1
      have hbaseMaximal_ne :
          (base.maximalIdeal : Ideal base.valuationSubring) ≠ ⊥ :=
        Ring.ne_bot_of_isMaximal_of_not_isField
          (IsLocalRing.maximalIdeal.isMaximal base.valuationSubring)
          (IsDiscreteValuationRing.not_isField base.valuationSubring)
      rw [← Ideal.ramificationIdx'_eq_ramificationIdx
        base.maximalIdeal target.maximalIdeal hbaseMaximal_ne]
      exact hramification
  }

end LubinTate

end
end


-- ClassFieldTheory.AlgebraicNumberTheory.RayClass.Rational
section
open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section

namespace RayClass

local instance rationalRingOfIntegersIsPrincipalIdealRing :
    IsPrincipalIdealRing (𝓞 ℚ) :=
  IsPrincipalIdealRing.of_surjective
    Rat.ringOfIntegersEquiv.symm
    Rat.ringOfIntegersEquiv.symm.surjective

local instance rationalNatGeneratorPrimeFact
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    Fact (Nat.Prime (Rat.HeightOneSpectrum.natGenerator v)) :=
  ⟨Rat.HeightOneSpectrum.prime_natGenerator v⟩

local instance rationalPrimesEquivPrimeFact
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    Fact
      (Nat.Prime
        ((Rat.HeightOneSpectrum.primesEquiv
          (R := 𝓞 ℚ) v : Nat.Primes) : ℕ)) :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv
    (R := 𝓞 ℚ) v).property⟩

noncomputable abbrev rationalPrime (p : Nat.Primes) :
    HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p

@[simp]
theorem natGenerator_rationalPrime (p : Nat.Primes) :
    Rat.HeightOneSpectrum.natGenerator (rationalPrime p) = p := by
  exact congrArg Subtype.val
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply p)

theorem rational_natGenerator_injective :
    Function.Injective
      (Rat.HeightOneSpectrum.natGenerator :
        HeightOneSpectrum (𝓞 ℚ) → ℕ) := by
  intro v w hvw
  apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
  exact Subtype.ext hvw

noncomputable def rationalFiniteModulus (m : ℕ) : FiniteModulus ℚ :=
  Finsupp.comapDomain
    Rat.HeightOneSpectrum.natGenerator
    m.factorization
    rational_natGenerator_injective.injOn

@[simp]
theorem rationalFiniteModulus_apply
    (m : ℕ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    rationalFiniteModulus m v =
      m.factorization (Rat.HeightOneSpectrum.natGenerator v) := by
  rw [rationalFiniteModulus, Finsupp.comapDomain_apply]

noncomputable def rationalModulus (m : ℕ) : Modulus ℚ :=
  Modulus.narrowOfFinite (rationalFiniteModulus m)

@[simp]
theorem rationalModulus_finitePart_apply
    (m : ℕ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    (rationalModulus m).finitePart v =
      m.factorization (Rat.HeightOneSpectrum.natGenerator v) := by
  rw [rationalModulus, Modulus.finitePart_narrowOfFinite,
    rationalFiniteModulus_apply]

theorem mem_rationalFiniteModulus_support_iff
    {m : ℕ} (hm : m ≠ 0) (v : HeightOneSpectrum (𝓞 ℚ)) :
    v ∈ (rationalFiniteModulus m).support ↔
      Rat.HeightOneSpectrum.natGenerator v ∣ m := by
  rw [Finsupp.mem_support_iff, rationalFiniteModulus_apply]
  constructor
  · exact Nat.dvd_of_factorization_pos
  · intro hdiv
    exact (Rat.HeightOneSpectrum.prime_natGenerator v).factorization_pos_of_dvd hm hdiv |>.ne'

abbrev rationalFractionalIdeal (I : FractionalIdealGroup ℚ) :
    FractionalIdeal (nonZeroDivisors (𝓞 ℚ)) ℚ :=
  I

noncomputable def rawRationalIdealGenerator
    (I : FractionalIdealGroup ℚ) : ℚ :=
  Submodule.IsPrincipal.generator
    ((rationalFractionalIdeal I : FractionalIdeal
      (nonZeroDivisors (𝓞 ℚ)) ℚ) : Submodule (𝓞 ℚ) ℚ)

theorem rawRationalIdealGenerator_ne_zero
    (I : FractionalIdealGroup ℚ) :
    rawRationalIdealGenerator I ≠ 0 := by
  apply mt
    (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero
      ((rationalFractionalIdeal I : FractionalIdeal
        (nonZeroDivisors (𝓞 ℚ)) ℚ) : Submodule (𝓞 ℚ) ℚ)).2
  exact FractionalIdeal.coeToSubmodule_ne_bot.mpr (Units.ne_zero I)

noncomputable def positiveRationalIdealGenerator
    (I : FractionalIdealGroup ℚ) : ℚ :=
  if 0 < rawRationalIdealGenerator I then
    rawRationalIdealGenerator I
  else
    -rawRationalIdealGenerator I

theorem positiveRationalIdealGenerator_pos
    (I : FractionalIdealGroup ℚ) :
    0 < positiveRationalIdealGenerator I := by
  rw [positiveRationalIdealGenerator]
  split_ifs with h
  · exact h
  · exact neg_pos.mpr
      (lt_of_le_of_ne (not_lt.mp h)
        (rawRationalIdealGenerator_ne_zero I))

theorem rationalFractionalIdeal_eq_span_positiveGenerator
    (I : FractionalIdealGroup ℚ) :
    rationalFractionalIdeal I =
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 ℚ))
        (positiveRationalIdealGenerator I) := by
  calc
    rationalFractionalIdeal I =
        FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 ℚ))
          (rawRationalIdealGenerator I) :=
      FractionalIdeal.eq_spanSingleton_of_principal _
    _ = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 ℚ))
          (positiveRationalIdealGenerator I) := by
      rw [positiveRationalIdealGenerator]
      split_ifs with h
      · rfl
      · apply
          (FractionalIdeal.spanSingleton_eq_spanSingleton
            (S := nonZeroDivisors (𝓞 ℚ))).2
        refine ⟨-1, ?_⟩
        simp

theorem eq_of_spanSingleton_eq_of_pos
    {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    (h :
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 ℚ)) x =
        FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 ℚ)) y) :
    x = y := by
  obtain ⟨u, hu⟩ :=
    (FractionalIdeal.spanSingleton_eq_spanSingleton
      (S := nonZeroDivisors (𝓞 ℚ))).1 h
  rcases Rat.RingOfIntegers.isUnit_iff.mp u.isUnit with hu1 | hu1
  · simpa [Units.smul_def, Algebra.smul_def, hu1] using hu
  · have hxy : -x = y := by
      simpa [Units.smul_def, Algebra.smul_def, hu1] using hu
    linarith

@[simp]
theorem positiveRationalIdealGenerator_one :
    positiveRationalIdealGenerator (1 : FractionalIdealGroup ℚ) = 1 := by
  apply eq_of_spanSingleton_eq_of_pos
    (positiveRationalIdealGenerator_pos 1) zero_lt_one
  rw [← rationalFractionalIdeal_eq_span_positiveGenerator]
  exact FractionalIdeal.spanSingleton_one.symm

theorem positiveRationalIdealGenerator_mul
    (I J : FractionalIdealGroup ℚ) :
    positiveRationalIdealGenerator (I * J) =
      positiveRationalIdealGenerator I *
        positiveRationalIdealGenerator J := by
  apply eq_of_spanSingleton_eq_of_pos
    (positiveRationalIdealGenerator_pos (I * J))
    (mul_pos (positiveRationalIdealGenerator_pos I)
      (positiveRationalIdealGenerator_pos J))
  rw [← rationalFractionalIdeal_eq_span_positiveGenerator,
    ← FractionalIdeal.spanSingleton_mul_spanSingleton,
    ← rationalFractionalIdeal_eq_span_positiveGenerator,
    ← rationalFractionalIdeal_eq_span_positiveGenerator]
  rfl

noncomputable def positiveRationalIdealGeneratorUnit
    (I : FractionalIdealGroup ℚ) : ℚˣ :=
  Units.mk0 (positiveRationalIdealGenerator I)
    (ne_of_gt (positiveRationalIdealGenerator_pos I))

@[simp]
theorem positiveRationalIdealGeneratorUnit_val
    (I : FractionalIdealGroup ℚ) :
    (positiveRationalIdealGeneratorUnit I : ℚ) =
      positiveRationalIdealGenerator I :=
  rfl

theorem toPrincipalIdeal_positiveRationalIdealGeneratorUnit
    (I : FractionalIdealGroup ℚ) :
    toPrincipalIdeal (𝓞 ℚ) ℚ
        (positiveRationalIdealGeneratorUnit I) = I := by
  apply Units.ext
  rw [coe_toPrincipalIdeal]
  change
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 ℚ))
        (positiveRationalIdealGenerator I) =
      rationalFractionalIdeal I
  exact (rationalFractionalIdeal_eq_span_positiveGenerator I).symm

@[simp]
theorem positiveRationalIdealGeneratorUnit_one :
    positiveRationalIdealGeneratorUnit
      (1 : FractionalIdealGroup ℚ) = 1 := by
  apply Units.ext
  exact positiveRationalIdealGenerator_one

theorem positiveRationalIdealGeneratorUnit_mul
    (I J : FractionalIdealGroup ℚ) :
    positiveRationalIdealGeneratorUnit (I * J) =
      positiveRationalIdealGeneratorUnit I *
        positiveRationalIdealGeneratorUnit J := by
  apply Units.ext
  exact positiveRationalIdealGenerator_mul I J

theorem withZero_eq_one_of_log_eq_zero
    {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0)
    (hlog : WithZero.log x = 0) :
    x = 1 := by
  calc
    x = WithZero.exp (WithZero.log x) :=
      (WithZero.exp_log hx).symm
    _ = WithZero.exp 0 := congrArg WithZero.exp hlog
    _ = 1 := rfl

theorem valuation_eq_one_of_principal_count_eq_zero
    (x : ℚˣ) (v : HeightOneSpectrum (𝓞 ℚ))
    (hcount :
      FractionalIdeal.count ℚ v
        (toPrincipalIdeal (𝓞 ℚ) ℚ x :
          FractionalIdeal (nonZeroDivisors (𝓞 ℚ)) ℚ) = 0) :
    v.valuation ℚ (x : ℚ) = 1 := by
  rw [IdeleGroup.count_toPrincipalIdeal] at hcount
  have hlog :
      WithZero.log (v.valuation ℚ (x : ℚ)) = 0 :=
    neg_eq_zero.mp hcount
  have hvne : v.valuation ℚ (x : ℚ) ≠ 0 :=
    (v.valuation ℚ).ne_zero_of_unit x
  exact withZero_eq_one_of_log_eq_zero hvne hlog

theorem not_dvd_den_of_principal_count_eq_zero
    (x : ℚˣ) (v : HeightOneSpectrum (𝓞 ℚ))
    (hcount :
      FractionalIdeal.count ℚ v
        (toPrincipalIdeal (𝓞 ℚ) ℚ x :
          FractionalIdeal (nonZeroDivisors (𝓞 ℚ)) ℚ) = 0) :
    ¬ Rat.HeightOneSpectrum.natGenerator v ∣ (x : ℚ).den := by
  let p := Rat.HeightOneSpectrum.natGenerator v
  let : Fact p.Prime :=
    ⟨Rat.HeightOneSpectrum.prime_natGenerator v⟩
  have hequiv :=
    Rat.HeightOneSpectrum.valuation_equiv_padicValuation v
  have hpval : Rat.padicValuation p (x : ℚ) = 1 :=
    hequiv.eq_one_iff_eq_one.mp
      (valuation_eq_one_of_principal_count_eq_zero x v hcount)
  apply Rat.padicValuation_le_one_iff.mp
  exact le_of_eq hpval

theorem not_dvd_num_of_principal_count_eq_zero
    (x : ℚˣ) (v : HeightOneSpectrum (𝓞 ℚ))
    (hcount :
      FractionalIdeal.count ℚ v
        (toPrincipalIdeal (𝓞 ℚ) ℚ x :
          FractionalIdeal (nonZeroDivisors (𝓞 ℚ)) ℚ) = 0) :
    ¬ Rat.HeightOneSpectrum.natGenerator v ∣ (x : ℚ).num.natAbs := by
  let p := Rat.HeightOneSpectrum.natGenerator v
  let : Fact p.Prime :=
    ⟨Rat.HeightOneSpectrum.prime_natGenerator v⟩
  have hpval :
      Rat.padicValuation p (x : ℚ) = 1 :=
    (Rat.HeightOneSpectrum.valuation_equiv_padicValuation v).eq_one_iff_eq_one.mp
      (valuation_eq_one_of_principal_count_eq_zero x v hcount)
  have hden : ¬ p ∣ (x : ℚ).den :=
    not_dvd_den_of_principal_count_eq_zero x v hcount
  have hdenval :
      Int.padicValuation p ((x : ℚ).den : ℤ) = 1 :=
    Int.padicValuation_eq_one_iff.mpr
      (by simpa only [Int.natCast_dvd_natCast] using hden)
  rw [← (x : ℚ).num_div_den, map_div₀,
    Rat.padicValuation_cast, ← Int.cast_natCast,
    Rat.padicValuation_cast, hdenval, div_one] at hpval
  exact fun hpdiv =>
    (Int.padicValuation_eq_one_iff.mp hpval)
      (Int.natCast_dvd.mpr hpdiv)

theorem positiveGenerator_den_coprime
    {m : ℕ} (hm : m ≠ 0)
    (I : primeToModulusIdeals (rationalModulus m)) :
    Nat.Coprime
      (positiveRationalIdealGenerator (I : FractionalIdealGroup ℚ)).den m := by
  rw [Nat.coprime_comm]
  by_contra hcop
  obtain ⟨p, hp, hpm, hpden⟩ :=
    Nat.Prime.not_coprime_iff_dvd.mp hcop
  let v := rationalPrime ⟨p, hp⟩
  have hvgen : Rat.HeightOneSpectrum.natGenerator v = p :=
    natGenerator_rationalPrime ⟨p, hp⟩
  have hv : v ∈ (rationalModulus m).finitePart.support := by
    rw [rationalModulus, Modulus.finitePart_narrowOfFinite]
    rw [mem_rationalFiniteModulus_support_iff hm]
    rw [hvgen]
    exact hpm
  have hcount := I.property v hv
  rw [← toPrincipalIdeal_positiveRationalIdealGeneratorUnit
    (I : FractionalIdealGroup ℚ)] at hcount
  exact
    (not_dvd_den_of_principal_count_eq_zero
      (positiveRationalIdealGeneratorUnit
        (I : FractionalIdealGroup ℚ)) v hcount)
      (by
        rw [hvgen]
        exact hpden)

theorem positiveGenerator_num_coprime
    {m : ℕ} (hm : m ≠ 0)
    (I : primeToModulusIdeals (rationalModulus m)) :
    Nat.Coprime
      (positiveRationalIdealGenerator
        (I : FractionalIdealGroup ℚ)).num.natAbs m := by
  rw [Nat.coprime_comm]
  by_contra hcop
  obtain ⟨p, hp, hpm, hpnum⟩ :=
    Nat.Prime.not_coprime_iff_dvd.mp hcop
  let v := rationalPrime ⟨p, hp⟩
  have hvgen : Rat.HeightOneSpectrum.natGenerator v = p :=
    natGenerator_rationalPrime ⟨p, hp⟩
  have hv : v ∈ (rationalModulus m).finitePart.support := by
    rw [rationalModulus, Modulus.finitePart_narrowOfFinite]
    rw [mem_rationalFiniteModulus_support_iff hm]
    rw [hvgen]
    exact hpm
  have hcount := I.property v hv
  rw [← toPrincipalIdeal_positiveRationalIdealGeneratorUnit
    (I : FractionalIdealGroup ℚ)] at hcount
  exact
    (not_dvd_num_of_principal_count_eq_zero
      (positiveRationalIdealGeneratorUnit
        (I : FractionalIdealGroup ℚ)) v hcount)
      (by
        rw [hvgen]
        exact hpnum)

def rationalNumeratorResidueUnit
    (m : ℕ) (q : ℚ) (hq : Nat.Coprime q.num.natAbs m) :
    (ZMod m)ˣ :=
  ZMod.unitOfIsCoprime q.num <| by
    simpa [Int.isCoprime_iff_nat_coprime] using hq

def rationalDenominatorResidueUnit
    (m : ℕ) (q : ℚ) (hq : Nat.Coprime q.den m) :
    (ZMod m)ˣ :=
  ZMod.unitOfIsCoprime (q.den : ℤ) <| by
    simpa [Int.isCoprime_iff_nat_coprime] using hq

def rationalResidueUnit
    (m : ℕ) (q : ℚ)
    (hnum : Nat.Coprime q.num.natAbs m)
    (hden : Nat.Coprime q.den m) :
    (ZMod m)ˣ :=
  rationalNumeratorResidueUnit m q hnum *
    (rationalDenominatorResidueUnit m q hden)⁻¹

theorem rationalResidueUnit_congr
    (m : ℕ) {q r : ℚ} (hqr : q = r)
    (hqnum : Nat.Coprime q.num.natAbs m)
    (hqden : Nat.Coprime q.den m)
    (hrnum : Nat.Coprime r.num.natAbs m)
    (hrden : Nat.Coprime r.den m) :
    rationalResidueUnit m q hqnum hqden =
      rationalResidueUnit m r hrnum hrden := by
  subst r
  rfl

theorem rationalResidueUnit_mul
    (m : ℕ) (q r : ℚ)
    (hqnum : Nat.Coprime q.num.natAbs m)
    (hqden : Nat.Coprime q.den m)
    (hrnum : Nat.Coprime r.num.natAbs m)
    (hrden : Nat.Coprime r.den m)
    (hqrnum : Nat.Coprime (q * r).num.natAbs m)
    (hqrden : Nat.Coprime (q * r).den m) :
    rationalResidueUnit m (q * r) hqrnum hqrden =
      rationalResidueUnit m q hqnum hqden *
        rationalResidueUnit m r hrnum hrden := by
  let Nq := rationalNumeratorResidueUnit m q hqnum
  let Dq := rationalDenominatorResidueUnit m q hqden
  let Nr := rationalNumeratorResidueUnit m r hrnum
  let Dr := rationalDenominatorResidueUnit m r hrden
  let Nqr := rationalNumeratorResidueUnit m (q * r) hqrnum
  let Dqr := rationalDenominatorResidueUnit m (q * r) hqrden
  have hcross : Nqr * Dq * Dr = Nq * Nr * Dqr := by
    apply Units.ext
    have h :=
      congrArg (Int.castRingHom (ZMod m)) (Rat.mul_num_den' q r)
    simpa [Nq, Dq, Nr, Dr, Nqr, Dqr,
      rationalNumeratorResidueUnit,
      rationalDenominatorResidueUnit, map_mul] using h
  change Nqr * Dqr⁻¹ = (Nq * Dq⁻¹) * (Nr * Dr⁻¹)
  calc
    Nqr * Dqr⁻¹ =
        (Nqr * Dq * Dr) * (Dq⁻¹ * Dr⁻¹ * Dqr⁻¹) := by
      simp [mul_comm, mul_left_comm, mul_assoc]
    _ = (Nq * Nr * Dqr) * (Dq⁻¹ * Dr⁻¹ * Dqr⁻¹) := by
      rw [hcross]
    _ = (Nq * Dq⁻¹) * (Nr * Dr⁻¹) := by
      simp [mul_comm, mul_left_comm, mul_assoc]

theorem rationalResidueUnit_one (m : ℕ) :
    rationalResidueUnit m 1 (by simp) (by simp) = 1 := by
  apply Units.ext
  simp [rationalResidueUnit, rationalNumeratorResidueUnit,
    rationalDenominatorResidueUnit]

theorem rationalResidueUnit_eq_one_iff_modEq
    (m : ℕ) (q : ℚ)
    (hnum : Nat.Coprime q.num.natAbs m)
    (hden : Nat.Coprime q.den m) :
    rationalResidueUnit m q hnum hden = 1 ↔
      q.num ≡ (q.den : ℤ) [ZMOD m] := by
  let N := rationalNumeratorResidueUnit m q hnum
  let D := rationalDenominatorResidueUnit m q hden
  rw [← ZMod.intCast_eq_intCast_iff]
  constructor
  · intro h
    have hND : N = D := by
      calc
        N = (N * D⁻¹) * D := by simp
        _ = (1 : (ZMod m)ˣ) * D := by
          rw [show N * D⁻¹ = 1 by
            simpa only [N, D, rationalResidueUnit] using h]
        _ = D := one_mul D
    exact congrArg Units.val hND
  · intro hND
    have hND' : N = D := by
      apply Units.ext
      exact hND
    change N * D⁻¹ = 1
    rw [hND']
    exact mul_inv_cancel D

noncomputable def primeToIdealResidueHom
    (m : ℕ) (hm : m ≠ 0) :
    primeToModulusIdeals (rationalModulus m) →* (ZMod m)ˣ where
  toFun I :=
    rationalResidueUnit m
      (positiveRationalIdealGenerator (I : FractionalIdealGroup ℚ))
      (positiveGenerator_num_coprime hm I)
      (positiveGenerator_den_coprime hm I)
  map_one' := by
    change rationalResidueUnit m
      (positiveRationalIdealGenerator
        (1 : FractionalIdealGroup ℚ)) _ _ = 1
    calc
      rationalResidueUnit m
          (positiveRationalIdealGenerator
            (1 : FractionalIdealGroup ℚ)) _ _ =
        rationalResidueUnit m 1 (by simp) (by simp) :=
          rationalResidueUnit_congr m
            positiveRationalIdealGenerator_one _ _ _ _
      _ = 1 := rationalResidueUnit_one m
  map_mul' I J := by
    let q :=
      positiveRationalIdealGenerator (I : FractionalIdealGroup ℚ)
    let r :=
      positiveRationalIdealGenerator (J : FractionalIdealGroup ℚ)
    have hprodnum : Nat.Coprime (q * r).num.natAbs m := by
      rw [← positiveRationalIdealGenerator_mul]
      exact positiveGenerator_num_coprime hm (I * J)
    have hprodden : Nat.Coprime (q * r).den m := by
      rw [← positiveRationalIdealGenerator_mul]
      exact positiveGenerator_den_coprime hm (I * J)
    change rationalResidueUnit m
        (positiveRationalIdealGenerator
          ((I : FractionalIdealGroup ℚ) *
            (J : FractionalIdealGroup ℚ))) _ _ =
      rationalResidueUnit m q _ _ * rationalResidueUnit m r _ _
    calc
      rationalResidueUnit m
          (positiveRationalIdealGenerator
            ((I : FractionalIdealGroup ℚ) *
              (J : FractionalIdealGroup ℚ))) _ _ =
        rationalResidueUnit m (q * r) hprodnum hprodden :=
          rationalResidueUnit_congr m
            (positiveRationalIdealGenerator_mul I J) _ _ _ _
      _ = rationalResidueUnit m q
              (positiveGenerator_num_coprime hm I)
              (positiveGenerator_den_coprime hm I) *
            rationalResidueUnit m r
              (positiveGenerator_num_coprime hm J)
              (positiveGenerator_den_coprime hm J) :=
        rationalResidueUnit_mul m q r
          (positiveGenerator_num_coprime hm I)
          (positiveGenerator_den_coprime hm I)
          (positiveGenerator_num_coprime hm J)
          (positiveGenerator_den_coprime hm J)
          hprodnum hprodden

@[simp]
theorem primeToIdealResidueHom_apply
    (m : ℕ) (hm : m ≠ 0)
    (I : primeToModulusIdeals (rationalModulus m)) :
    primeToIdealResidueHom m hm I =
      rationalResidueUnit m
        (positiveRationalIdealGenerator
          (I : FractionalIdealGroup ℚ))
        (positiveGenerator_num_coprime hm I)
        (positiveGenerator_den_coprime hm I) :=
  rfl

theorem principalNat_mem_primeToModulusIdeals
    {m a : ℕ} (hm : m ≠ 0) (ha : a ≠ 0)
    (hcop : Nat.Coprime a m) :
    toPrincipalIdeal (𝓞 ℚ) ℚ
        (Units.mk0 (a : ℚ) (by exact_mod_cast ha)) ∈
      primeToModulusIdeals (rationalModulus m) := by
  intro v hv
  let p := Rat.HeightOneSpectrum.natGenerator v
  have hp : p.Prime :=
    Rat.HeightOneSpectrum.prime_natGenerator v
  have hpm : p ∣ m :=
    (by
      rw [rationalModulus, Modulus.finitePart_narrowOfFinite] at hv
      exact (mem_rationalFiniteModulus_support_iff hm v).mp hv)
  have hpa : ¬ p ∣ a :=
    hp.coprime_iff_not_dvd.mp
      (hcop.coprime_dvd_right hpm).symm
  let : Fact p.Prime := ⟨hp⟩
  have hpval : Rat.padicValuation p (a : ℚ) = 1 := by
    rw [← Int.cast_natCast, Rat.padicValuation_cast]
    exact Int.padicValuation_eq_one_iff.mpr
      (by simpa only [Int.natCast_dvd_natCast] using hpa)
  have hequiv :=
    Rat.HeightOneSpectrum.valuation_equiv_padicValuation v
  have hvval : v.valuation ℚ (a : ℚ) = 1 :=
    hequiv.eq_one_iff_eq_one.mpr hpval
  rw [IdeleGroup.count_toPrincipalIdeal]
  change -WithZero.log (v.valuation ℚ (a : ℚ)) = 0
  rw [hvval]
  rfl

theorem positiveGenerator_toPrincipalIdeal_nat
    {a : ℕ} (ha : 0 < a) :
    positiveRationalIdealGenerator
        (toPrincipalIdeal (𝓞 ℚ) ℚ
          (Units.mk0 (a : ℚ) (by exact_mod_cast ha.ne'))) =
      (a : ℚ) := by
  let x : ℚˣ :=
    Units.mk0 (a : ℚ) (by exact_mod_cast ha.ne')
  apply eq_of_spanSingleton_eq_of_pos
    (positiveRationalIdealGenerator_pos _)
    (by exact_mod_cast ha)
  rw [← rationalFractionalIdeal_eq_span_positiveGenerator]
  calc
    rationalFractionalIdeal
        (toPrincipalIdeal (𝓞 ℚ) ℚ x) =
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 ℚ))
        (x : ℚ) := by
          simpa only [rationalFractionalIdeal] using
            (coe_toPrincipalIdeal (R := 𝓞 ℚ) (K := ℚ) x)
    _ = FractionalIdeal.spanSingleton
        (nonZeroDivisors (𝓞 ℚ)) (a : ℚ) := rfl

theorem rationalNumeratorResidueUnit_natCast
    (m a : ℕ) (hcop : Nat.Coprime a m) :
    (rationalNumeratorResidueUnit m (a : ℚ)
        (by simpa using hcop) : ZMod m) =
      (a : ZMod m) := by
  simp [rationalNumeratorResidueUnit]

theorem rationalDenominatorResidueUnit_natCast
    (m a : ℕ) (hden : Nat.Coprime ((a : ℚ).den) m) :
    rationalDenominatorResidueUnit m (a : ℚ) hden = 1 := by
  apply Units.ext
  simp [rationalDenominatorResidueUnit]

theorem rationalResidueUnit_natCast
    (m a : ℕ) (hcop : Nat.Coprime a m) :
    (rationalResidueUnit m (a : ℚ)
        (by simpa using hcop) (by simp) : ZMod m) =
      (a : ZMod m) := by
  have hden :
      rationalDenominatorResidueUnit m (a : ℚ) (by simp) = 1 :=
    rationalDenominatorResidueUnit_natCast m a (by simp)
  change
    (rationalNumeratorResidueUnit m (a : ℚ) _ *
      (rationalDenominatorResidueUnit m (a : ℚ) _)⁻¹ :
        (ZMod m)ˣ) =
      (a : ZMod m)
  rw [hden, inv_one, mul_one]
  exact rationalNumeratorResidueUnit_natCast m a hcop

theorem primeToIdealResidueHom_surjective
    (m : ℕ) (hm : m ≠ 0) :
    Function.Surjective (primeToIdealResidueHom m hm) := by
  intro u
  let a : ℕ := (u : ZMod m).val + m
  have ha : 0 < a :=
    Nat.add_pos_right _ (Nat.pos_of_ne_zero hm)
  have hcop : Nat.Coprime a m := by
    change Nat.Coprime ((u : ZMod m).val + m) m
    rw [Nat.coprime_add_self_left]
    exact ZMod.val_coe_unit_coprime u
  let x : ℚˣ :=
    Units.mk0 (a : ℚ) (by exact_mod_cast ha.ne')
  let I : primeToModulusIdeals (rationalModulus m) :=
    ⟨toPrincipalIdeal (𝓞 ℚ) ℚ x,
      principalNat_mem_primeToModulusIdeals hm ha.ne' hcop⟩
  refine ⟨I, ?_⟩
  have hgen :
      positiveRationalIdealGenerator
          (I : FractionalIdealGroup ℚ) = (a : ℚ) := by
    exact positiveGenerator_toPrincipalIdeal_nat ha
  have hanum :
      Nat.Coprime ((a : ℚ).num.natAbs) m := by
    simpa using hcop
  have haden : Nat.Coprime ((a : ℚ).den) m := by
    simp
  apply Units.ext
  change
    (rationalResidueUnit m
      (positiveRationalIdealGenerator
        (I : FractionalIdealGroup ℚ)) _ _ : ZMod m) =
      (u : ZMod m)
  calc
    (rationalResidueUnit m
        (positiveRationalIdealGenerator
          (I : FractionalIdealGroup ℚ)) _ _ : ZMod m) =
      (rationalResidueUnit m (a : ℚ) hanum haden : ZMod m) :=
        congrArg Units.val
          (rationalResidueUnit_congr m hgen _ _ hanum haden)
    _ = (a : ZMod m) := rationalResidueUnit_natCast m a hcop
    _ = (u : ZMod m) := by
      let : NeZero m := ⟨hm⟩
      change (((u : ZMod m).val + m : ℕ) : ZMod m) =
        (u : ZMod m)
      rw [Nat.cast_add, ZMod.natCast_self, add_zero,
        ZMod.natCast_zmod_val]

def principalLocalIntegralUnit
    (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚˣ)
    (hx : v.valuation ℚ (x : ℚ) = 1) :
    (v.adicCompletionIntegers ℚ).units :=
  ⟨(IdeleGroup.principalIdele ℚ x).2 v, by
    rw [HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
    have hcomp :=
      IdeleGroup.finiteComponent_principalIdele x v
    rw [IdeleGroup.finiteComponent_apply] at hcomp
    rw [hcomp]
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hx]⟩

def rationalLocalIntegralValue
    (v : HeightOneSpectrum (𝓞 ℚ))
    (y : (v.adicCompletionIntegers ℚ).units) :
    v.adicCompletionIntegers ℚ :=
  ((v.adicCompletionIntegers ℚ).toSubmonoid.unitsEquivUnitsType y :
    (v.adicCompletionIntegers ℚ)ˣ).1

theorem rationalLocalHigherUnitMap_eq_one_iff
    (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ)
    (y : (v.adicCompletionIntegers ℚ).units) :
    localHigherUnitMap v n y = 1 ↔
      rationalLocalIntegralValue v y - 1 ∈
        (IsLocalRing.maximalIdeal
          (v.adicCompletionIntegers ℚ)) ^ n := by
  let M :=
    (IsLocalRing.maximalIdeal
      (v.adicCompletionIntegers ℚ)) ^ n
  change
    Units.map (Ideal.Quotient.mk M).toMonoidHom
        ((v.adicCompletionIntegers ℚ).toSubmonoid.unitsEquivUnitsType y) =
      1 ↔ _
  rw [Units.ext_iff]
  change
    Ideal.Quotient.mk M (rationalLocalIntegralValue v y) =
      Ideal.Quotient.mk M 1 ↔ _
  exact Ideal.Quotient.mk_eq_mk_iff_sub_mem
    (I := M) (rationalLocalIntegralValue v y) 1

theorem principalLocalIntegralValue_coe
    (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚˣ)
    (hx : v.valuation ℚ (x : ℚ) = 1) :
    (rationalLocalIntegralValue v
      (principalLocalIntegralUnit v x hx) :
        v.adicCompletion ℚ) =
      NumberField.FinitePlace.embedding v (x : ℚ) := by
  change
    ((((IdeleGroup.principalIdele ℚ x).2 v :
      (v.adicCompletion ℚ)ˣ) : v.adicCompletion ℚ)) =
      NumberField.FinitePlace.embedding v (x : ℚ)
  have hcomp :=
    IdeleGroup.finiteComponent_principalIdele x v
  rw [IdeleGroup.finiteComponent_apply] at hcomp
  exact hcomp

theorem map_maximalIdeal_pow_padicIntEquiv
    (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) :
    ((IsLocalRing.maximalIdeal
        (v.adicCompletionIntegers ℚ)) ^ n).map
        (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv =
      Ideal.span
        {(((Rat.HeightOneSpectrum.primesEquiv
          (R := 𝓞 ℚ) v : Nat.Primes) : ℕ) :
          ℤ_[((Rat.HeightOneSpectrum.primesEquiv
            (R := 𝓞 ℚ) v : Nat.Primes) : ℕ)]) ^ n} := by
  rw [Ideal.map_pow, IsLocalRing.map_ringEquiv_maximalIdeal,
    PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow]

theorem rationalLocalIntegralValue_sub_mem_iff
    (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ)
    (z : v.adicCompletionIntegers ℚ) :
    z - 1 ∈
        (IsLocalRing.maximalIdeal
          (v.adicCompletionIntegers ℚ)) ^ n ↔
      PadicInt.toZModPow n
          (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v z) =
        1 := by
  let e :=
    Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  let M :=
    (IsLocalRing.maximalIdeal
      (v.adicCompletionIntegers ℚ)) ^ n
  constructor
  · intro hz
    have hez : e (z - 1) ∈ M.map e.toRingEquiv :=
      (Ideal.apply_mem_of_equiv_iff
        (I := M) (f := e.toRingEquiv) (x := z - 1)).2 hz
    rw [map_maximalIdeal_pow_padicIntEquiv,
      ← PadicInt.ker_toZModPow n] at hez
    have hzero :
        PadicInt.toZModPow n (e (z - 1)) = 0 :=
      (RingHom.mem_ker).1 hez
    simpa only [map_sub, map_one, sub_eq_zero] using hzero
  · intro hz
    have hzero :
        PadicInt.toZModPow n (e (z - 1)) = 0 := by
      simpa only [map_sub, map_one, sub_eq_zero] using hz
    have hez :
        e (z - 1) ∈ RingHom.ker (PadicInt.toZModPow n) :=
      (RingHom.mem_ker).2 hzero
    rw [PadicInt.ker_toZModPow,
      ← map_maximalIdeal_pow_padicIntEquiv] at hez
    exact
      (Ideal.apply_mem_of_equiv_iff
        (I := M) (f := e.toRingEquiv) (x := z - 1)).1 hez

@[simp]
theorem primesEquiv_val_eq_natGenerator
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    ((Rat.HeightOneSpectrum.primesEquiv
      (R := 𝓞 ℚ) v : Nat.Primes) : ℕ) =
      Rat.HeightOneSpectrum.natGenerator v :=
  rfl

theorem principalFiniteComponent_mem_localHigherUnitGroup_iff
    (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) (x : ℚˣ)
    (hx : v.valuation ℚ (x : ℚ) = 1) :
    (IdeleGroup.principalIdele ℚ x).2 v ∈
        localHigherUnitGroup v n ↔
      localHigherUnitMap v n
        (principalLocalIntegralUnit v x hx) = 1 := by
  rw [mem_localHigherUnitGroup_iff]
  constructor
  · rintro ⟨y, hy, hymap⟩
    have hy' :
        y = principalLocalIntegralUnit v x hx := by
      apply Subtype.ext
      exact hy
    simpa only [hy'] using hymap
  · intro hmap
    exact ⟨principalLocalIntegralUnit v x hx, rfl, hmap⟩

theorem rational_den_mul_self_eq_num (q : ℚ) :
    (q.den : ℚ) * q = q.num := by
  have hden : (q.den : ℚ) ≠ 0 := by
    exact_mod_cast q.den_ne_zero
  have h := (div_eq_iff hden).mp q.num_div_den
  simpa only [mul_comm] using h.symm

theorem principalLocalIntegralValue_den_mul
    (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚˣ)
    (hx : v.valuation ℚ (x : ℚ) = 1) :
    algebraMap ℤ (v.adicCompletionIntegers ℚ) (x : ℚ).den *
        rationalLocalIntegralValue v
          (principalLocalIntegralUnit v x hx) =
      algebraMap ℤ (v.adicCompletionIntegers ℚ) (x : ℚ).num := by
  apply Subtype.ext
  simp only [algebraMap_int_eq, map_natCast, MulMemClass.coe_mul,
    SubringClass.coe_natCast, principalLocalIntegralValue_coe,
    eq_ratCast, eq_intCast, SubringClass.coe_intCast]
  simpa only [map_mul, map_natCast, map_intCast,
    NumberField.FinitePlace.embedding_apply, eq_ratCast] using
    congrArg (NumberField.FinitePlace.embedding v)
      (rational_den_mul_self_eq_num (x : ℚ))

abbrev rationalPadicPrime
    (v : HeightOneSpectrum (𝓞 ℚ)) : ℕ :=
  ((Rat.HeightOneSpectrum.primesEquiv
    (R := 𝓞 ℚ) v : Nat.Primes) : ℕ)

theorem principalLocalResidue_den_mul
    (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) (x : ℚˣ)
    (hx : v.valuation ℚ (x : ℚ) = 1) :
    ((x : ℚ).den : ZMod (rationalPadicPrime v ^ n)) *
        PadicInt.toZModPow n
          (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
            (rationalLocalIntegralValue v
              (principalLocalIntegralUnit v x hx))) =
      ((x : ℚ).num : ZMod (rationalPadicPrime v ^ n)) := by
  let e :=
    Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  have he :=
    congrArg e
      (principalLocalIntegralValue_den_mul v x hx)
  have hden :
      e (algebraMap ℤ (v.adicCompletionIntegers ℚ)
          ((x : ℚ).den : ℤ)) =
        algebraMap ℤ _ ((x : ℚ).den : ℤ) := by
    change e.toAlgEquiv
        (algebraMap ℤ (v.adicCompletionIntegers ℚ)
          ((x : ℚ).den : ℤ)) =
      algebraMap ℤ _ ((x : ℚ).den : ℤ)
    exact e.commutes ((x : ℚ).den : ℤ)
  have hnum :
      e (algebraMap ℤ (v.adicCompletionIntegers ℚ)
          (x : ℚ).num) =
        algebraMap ℤ _ (x : ℚ).num := by
    change e.toAlgEquiv
        (algebraMap ℤ (v.adicCompletionIntegers ℚ)
          (x : ℚ).num) =
      algebraMap ℤ _ (x : ℚ).num
    exact e.commutes (x : ℚ).num
  have he' := he
  rw [map_mul, hden, hnum] at he'
  have hz :=
    congrArg (PadicInt.toZModPow n) he'
  have hnumZ :
      PadicInt.toZModPow n
          (algebraMap ℤ ℤ_[rationalPadicPrime v] (x : ℚ).num) =
        ((x : ℚ).num : ZMod (rationalPadicPrime v ^ n)) := by
    have hcomp :
        (PadicInt.toZModPow n).comp
            (algebraMap ℤ ℤ_[rationalPadicPrime v]) =
          algebraMap ℤ (ZMod (rationalPadicPrime v ^ n)) :=
      RingHom.ext_int _ _
    exact DFunLike.congr_fun hcomp (x : ℚ).num
  rw [hnumZ] at hz
  dsimp only [e] at hz
  simpa only [algebraMap_int_eq, map_mul, map_natCast, map_intCast,
    Int.cast_natCast] using hz

theorem not_dvd_den_of_valuation_eq_one
    (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚˣ)
    (hx : v.valuation ℚ (x : ℚ) = 1) :
    ¬ Rat.HeightOneSpectrum.natGenerator v ∣ (x : ℚ).den := by
  let p := Rat.HeightOneSpectrum.natGenerator v
  let : Fact p.Prime :=
    ⟨Rat.HeightOneSpectrum.prime_natGenerator v⟩
  have hpval : Rat.padicValuation p (x : ℚ) = 1 :=
    (Rat.HeightOneSpectrum.valuation_equiv_padicValuation v).eq_one_iff_eq_one.mp hx
  exact Rat.padicValuation_le_one_iff.mp (le_of_eq hpval)

theorem principalLocalHigherUnit_iff_modEq
    (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) (x : ℚˣ)
    (hx : v.valuation ℚ (x : ℚ) = 1) :
    (IdeleGroup.principalIdele ℚ x).2 v ∈
        localHigherUnitGroup v n ↔
      (x : ℚ).num ≡ ((x : ℚ).den : ℤ)
        [ZMOD (Rat.HeightOneSpectrum.natGenerator v) ^ n] := by
  rw [principalFiniteComponent_mem_localHigherUnitGroup_iff v n x hx,
    rationalLocalHigherUnitMap_eq_one_iff,
    rationalLocalIntegralValue_sub_mem_iff]
  have hp : Nat.Prime (rationalPadicPrime v) :=
    (Rat.HeightOneSpectrum.primesEquiv
      (R := 𝓞 ℚ) v).property
  have hnot :
      ¬ rationalPadicPrime v ∣ (x : ℚ).den := by
    simpa only [primesEquiv_val_eq_natGenerator] using
      not_dvd_den_of_valuation_eq_one v x hx
  have hcop :
      Nat.Coprime (x : ℚ).den (rationalPadicPrime v ^ n) :=
    Nat.Coprime.pow_right n
      (hp.coprime_iff_not_dvd.mpr hnot).symm
  have hunit :
      IsUnit
        ((x : ℚ).den :
          ZMod (rationalPadicPrime v ^ n)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop
  have hrel :=
    principalLocalResidue_den_mul v n x hx
  rw [← primesEquiv_val_eq_natGenerator v,
    ← Int.natCast_pow, ← ZMod.intCast_eq_intCast_iff]
  constructor
  · intro hw
    calc
      ((x : ℚ).num :
          ZMod (rationalPadicPrime v ^ n)) =
          ((x : ℚ).den :
            ZMod (rationalPadicPrime v ^ n)) := by
        rw [← hrel, hw, mul_one]
      _ = (((x : ℚ).den : ℤ) :
          ZMod (rationalPadicPrime v ^ n)) := by
        simp only [Int.cast_natCast]
  · intro hnd
    apply hunit.mul_left_cancel
    rw [hrel, mul_one]
    simpa only [Int.cast_natCast] using hnd

theorem intModEq_finset_prod_of_pairwise_coprime
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ)
    (hpair :
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        Nat.Coprime (f i) (f j))
    {a b : ℤ}
    (hmod : ∀ i ∈ s, a ≡ b [ZMOD f i]) :
    a ≡ b [ZMOD ∏ i ∈ s, f i] := by
  induction s using Finset.induction_on with
  | empty =>
      exact Int.modEq_of_dvd (one_dvd (b - a))
  | @insert i s hi ih =>
      have hcop :
          Nat.Coprime (f i) (∏ j ∈ s, f j) := by
        apply Nat.Coprime.prod_right
        intro j hj
        exact hpair i (Finset.mem_insert_self i s) j
          (Finset.mem_insert_of_mem hj)
          (fun hij => hi (hij ▸ hj))
      have hcopInt :
          ((f i : ℤ).natAbs).Coprime
            ((∏ j ∈ s, (f j : ℤ)).natAbs) := by
        rw [show (∏ j ∈ s, (f j : ℤ)) =
          ((∏ j ∈ s, f j : ℕ) : ℤ) by norm_cast]
        simpa only [Int.natAbs_natCast] using hcop
      rw [Finset.prod_insert hi]
      apply
        (Int.modEq_and_modEq_iff_modEq_mul hcopInt).mp
      constructor
      · exact hmod i (Finset.mem_insert_self i s)
      · apply ih
        · intro j hj k hk hjk
          exact hpair j (Finset.mem_insert_of_mem hj) k
            (Finset.mem_insert_of_mem hk) hjk
        · intro j hj
          exact hmod j (Finset.mem_insert_of_mem hj)

theorem intModEq_of_primePower_modEq
    {m : ℕ} (hm : m ≠ 0) {a b : ℤ}
    (h :
      ∀ p : m.primeFactors,
        a ≡ b [ZMOD (p : ℕ) ^ m.factorization p]) :
    a ≡ b [ZMOD m] := by
  let f : m.primeFactors → ℕ :=
    fun p => (p : ℕ) ^ m.factorization p
  have hprod :
      a ≡ b [ZMOD ∏ p : m.primeFactors, f p] := by
    apply intModEq_finset_prod_of_pairwise_coprime
      (Finset.univ : Finset m.primeFactors) f
    · intro p _ q _ hpq
      exact
        Nat.pairwise_coprime_pow_primeFactors_factorization hpq
    · intro p _
      exact h p
  have hmprod :
      (m : ℤ) = ∏ p : m.primeFactors, (f p : ℤ) := by
    exact_mod_cast
      Nat.prod_primeFactors_coe_pow_factorization hm
  rw [hmprod]
  exact hprod

theorem primePower_factorization_dvd
    {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    p ^ m.factorization p ∣ m :=
  (hp.pow_dvd_iff_le_factorization hm).2 le_rfl

theorem principalIdele_infinite_mem_iff_pos
    (x : ℚˣ) :
    (IdeleGroup.principalIdele ℚ x).1 ∈
        narrowInfiniteCongruenceSubgroup (K := ℚ) ↔
      0 < (x : ℚ) := by
  rw [mem_narrowInfiniteCongruenceSubgroup_iff]
  constructor
  · intro hx
    have hpos :=
      (mem_infinitePositiveSubgroup_iff
        Rat.infinitePlace
        (ContinuousMulEquiv.piUnits
          (IdeleGroup.principalIdele ℚ x).1
          Rat.infinitePlace)).1
        (hx Rat.infinitePlace)
        Rat.isReal_infinitePlace
    have hid := IdeleGroup.infiniteComponent_principalIdele (K := ℚ) x Rat.infinitePlace
    rw [show (ContinuousMulEquiv.piUnits ((IdeleGroup.principalIdele ℚ) x).1 Rat.infinitePlace : Rat.infinitePlace.Completion) = _ from hid] at hpos
    change
      0 <
        NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal
          Rat.isReal_infinitePlace
          ((WithAbs.toAbs Rat.infinitePlace.1 (x : ℚ) :
            WithAbs Rat.infinitePlace.1) :
              Rat.infinitePlace.Completion) at hpos
    rw [NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe]
      at hpos
    have hpos' : (0 : ℝ) < ((x : ℚ) : ℝ) := by
      simpa only [WithAbs.equiv_apply, WithAbs.ofAbs_toAbs,
        eq_ratCast] using hpos
    exact_mod_cast hpos'
  · intro hx v
    rw [mem_infinitePositiveSubgroup_iff]
    intro hv
    have hid := IdeleGroup.infiniteComponent_principalIdele (K := ℚ) x v
    rw [show (ContinuousMulEquiv.piUnits ((IdeleGroup.principalIdele ℚ) x).1 v : v.Completion) = _ from hid]
    change
      0 <
        NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal
          hv
          ((WithAbs.toAbs v.1 (x : ℚ) : WithAbs v.1) :
            v.Completion)
    rw [NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe]
    simpa only [WithAbs.equiv_apply, WithAbs.ofAbs_toAbs,
      eq_ratCast] using (show
      (0 : ℝ) < ((x : ℚ) : ℝ) by exact_mod_cast hx)

theorem principalIdele_positiveGenerator_mem_primeTo_iff_modEq
    {m : ℕ} (hm : m ≠ 0)
    (I : primeToModulusIdeals (rationalModulus m)) :
    IdeleGroup.principalIdele ℚ
        (positiveRationalIdealGeneratorUnit
          (I : FractionalIdealGroup ℚ)) ∈
        idelePrimeToModulusSubgroup (rationalModulus m) ↔
      (positiveRationalIdealGenerator
          (I : FractionalIdealGroup ℚ)).num ≡
        (positiveRationalIdealGenerator
          (I : FractionalIdealGroup ℚ)).den
        [ZMOD m] := by
  let x :=
    positiveRationalIdealGeneratorUnit
      (I : FractionalIdealGroup ℚ)
  constructor
  · intro hx
    apply intModEq_of_primePower_modEq hm
    intro p
    let v : HeightOneSpectrum (𝓞 ℚ) :=
      rationalPrime
        ⟨p, (Nat.mem_primeFactors.mp p.2).1⟩
    have hvgen : Rat.HeightOneSpectrum.natGenerator v = (p : ℕ) :=
      natGenerator_rationalPrime
        ⟨p, (Nat.mem_primeFactors.mp p.2).1⟩
    have hv : v ∈ (rationalModulus m).finitePart.support := by
      rw [rationalModulus, Modulus.finitePart_narrowOfFinite]
      rw [mem_rationalFiniteModulus_support_iff hm]
      rw [hvgen]
      exact (Nat.mem_primeFactors.mp p.2).2.1
    have hcount := I.property v hv
    rw [← toPrincipalIdeal_positiveRationalIdealGeneratorUnit
      (I : FractionalIdealGroup ℚ)] at hcount
    have hxval : v.valuation ℚ (x : ℚ) = 1 :=
      valuation_eq_one_of_principal_count_eq_zero x v hcount
    have hlocal :=
      (principalLocalHigherUnit_iff_modEq v
        ((rationalModulus m).finitePart v) x hxval).1
        (hx.2 v hv)
    rw [rationalModulus_finitePart_apply, hvgen] at hlocal
    simpa only [x, positiveRationalIdealGeneratorUnit_val] using hlocal
  · intro hmod
    constructor
    · change
        (IdeleGroup.principalIdele ℚ x).1 ∈
          (Modulus.narrowOfFinite
            (rationalFiniteModulus m)).infiniteCongruenceSubgroup
      rw [Modulus.infiniteCongruenceSubgroup_narrowOfFinite]
      exact
        (principalIdele_infinite_mem_iff_pos x).2
          (positiveRationalIdealGenerator_pos
            (I : FractionalIdealGroup ℚ))
    · intro v hv
      have hcount := I.property v hv
      rw [← toPrincipalIdeal_positiveRationalIdealGeneratorUnit
        (I : FractionalIdealGroup ℚ)] at hcount
      have hxval : v.valuation ℚ (x : ℚ) = 1 :=
        valuation_eq_one_of_principal_count_eq_zero x v hcount
      apply
        (principalLocalHigherUnit_iff_modEq v
          ((rationalModulus m).finitePart v) x hxval).2
      rw [rationalModulus_finitePart_apply]
      have hpow :
          Rat.HeightOneSpectrum.natGenerator v ^
              m.factorization
                (Rat.HeightOneSpectrum.natGenerator v) ∣
            m :=
        primePower_factorization_dvd hm
          (Rat.HeightOneSpectrum.prime_natGenerator v)
      simpa only [x, positiveRationalIdealGeneratorUnit_val,
        Int.natCast_pow] using
        hmod.of_dvd (Int.natCast_dvd_natCast.mpr hpow)

theorem mem_principalRayIdealSubgroup_iff_modEq
    {m : ℕ} (hm : m ≠ 0)
    (I : primeToModulusIdeals (rationalModulus m)) :
    I ∈ principalRayIdealSubgroup (rationalModulus m) ↔
      (positiveRationalIdealGenerator
          (I : FractionalIdealGroup ℚ)).num ≡
        (positiveRationalIdealGenerator
          (I : FractionalIdealGroup ℚ)).den
        [ZMOD m] := by
  constructor
  · intro hI
    obtain ⟨x, hx, hideal⟩ :=
      (mem_principalRayIdealSubgroup_iff
        (rationalModulus m) I).1 hI
    have hxinf :
        (IdeleGroup.principalIdele ℚ x).1 ∈
          narrowInfiniteCongruenceSubgroup (K := ℚ) := by
      have hxinf' := hx.1
      change
        (IdeleGroup.principalIdele ℚ x).1 ∈
          (Modulus.narrowOfFinite
            (rationalFiniteModulus m)).infiniteCongruenceSubgroup at hxinf'
      rw [Modulus.infiniteCongruenceSubgroup_narrowOfFinite] at hxinf'
      exact hxinf'
    have hxpos : 0 < (x : ℚ) :=
      (principalIdele_infinite_mem_iff_pos x).1 hxinf
    have hxgen :
        (x : ℚ) =
          positiveRationalIdealGenerator
            (I : FractionalIdealGroup ℚ) := by
      apply eq_of_spanSingleton_eq_of_pos hxpos
        (positiveRationalIdealGenerator_pos
          (I : FractionalIdealGroup ℚ))
      calc
        FractionalIdeal.spanSingleton
            (nonZeroDivisors (𝓞 ℚ)) (x : ℚ) =
          rationalFractionalIdeal
            (toPrincipalIdeal (𝓞 ℚ) ℚ x) := by
              exact
                (coe_toPrincipalIdeal
                  (R := 𝓞 ℚ) (K := ℚ) x).symm
        _ = rationalFractionalIdeal
            (I : FractionalIdealGroup ℚ) :=
          congrArg rationalFractionalIdeal hideal
        _ = FractionalIdeal.spanSingleton
            (nonZeroDivisors (𝓞 ℚ))
            (positiveRationalIdealGenerator
              (I : FractionalIdealGroup ℚ)) :=
          rationalFractionalIdeal_eq_span_positiveGenerator
            (I : FractionalIdealGroup ℚ)
    have hxu :
        x = positiveRationalIdealGeneratorUnit
          (I : FractionalIdealGroup ℚ) := by
      apply Units.ext
      exact hxgen
    apply
      (principalIdele_positiveGenerator_mem_primeTo_iff_modEq
        hm I).1
    simpa only [← hxu] using hx
  · intro hmod
    apply
      (mem_principalRayIdealSubgroup_iff
        (rationalModulus m) I).2
    exact
      ⟨positiveRationalIdealGeneratorUnit
          (I : FractionalIdealGroup ℚ),
        (principalIdele_positiveGenerator_mem_primeTo_iff_modEq
          hm I).2 hmod,
        toPrincipalIdeal_positiveRationalIdealGeneratorUnit
          (I : FractionalIdealGroup ℚ)⟩

theorem primeToIdealResidueHom_ker
    (m : ℕ) (hm : m ≠ 0) :
    (primeToIdealResidueHom m hm).ker =
      principalRayIdealSubgroup (rationalModulus m) := by
  ext I
  rw [MonoidHom.mem_ker,
    mem_principalRayIdealSubgroup_iff_modEq hm I,
    primeToIdealResidueHom_apply]
  exact
    rationalResidueUnit_eq_one_iff_modEq m
      (positiveRationalIdealGenerator
        (I : FractionalIdealGroup ℚ))
      (positiveGenerator_num_coprime hm I)
      (positiveGenerator_den_coprime hm I)

noncomputable def idealRayClassGroupEquivZModUnits
    (m : ℕ) (hm : m ≠ 0) :
    IdealRayClassGroup (rationalModulus m) ≃*
      (ZMod m)ˣ := by
  exact
    (QuotientGroup.quotientMulEquivOfEq
      (primeToIdealResidueHom_ker m hm).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective
        (primeToIdealResidueHom m hm)
        (primeToIdealResidueHom_surjective m hm))

noncomputable def rationalRayClassGroupEquivZModUnits
    (m : ℕ) (hm : m ≠ 0) :
    RayClassGroup (rationalModulus m) ≃*
      (ZMod m)ˣ :=
  (rayClassGroupEquivIdealRayClassGroup
      (rationalModulus m)).trans
    (idealRayClassGroupEquivZModUnits m hm)

end RayClass
end
end


-- ClassFieldTheory.LubinTate.Padic.CompletedChangedStandardResidue
section
noncomputable section

namespace LubinTate

open scoped ValuativeRel

open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

theorem padicChangedUniformizerLevelResidueField_card
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let hπ :=
      standardLubinTateChangedUniformizer_isUniformizer
        (padicMultiplicativeLubinTateSeries_isUniformizer p) u
    Nat.card
        (standardLubinTateLevelCompleteDVF hπ n).residueField =
      p := by
  let F := padicLocalField p
  have h₀ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let hπ :=
    standardLubinTateChangedUniformizer_isUniformizer
      h₀ u
  let base := F.toCompleteDVF
  let target := standardLubinTateLevelCompleteDVF hπ n
  let d := degree base.toDVF target.toDVF
  let f := residueDegree base.toDVF target.toDVF
  have hbaseCard : Nat.card base.residueField = p := by
    change Nat.card (padicCompleteDVF p).residueField = p
    exact padicCompleteDVF_residueField_card p
  have hd : 0 < d := by
    rw [show d =
        Module.finrank ℚ_[p]
          (standardLubinTateLevelField hπ n) by
      rfl,
      standardLubinTateLevelField_finrank hπ n,
      hbaseCard]
    exact Nat.mul_pos
      (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
      (Nat.pow_pos (Fact.out : p.Prime).pos)
  have hf : f = 1 := by
    have hfund :=
      standardLubinTateLevelCompleteDVF_fundamentalIdentity hπ n
    rw [standardLubinTateLevel_ramificationIndex_eq_degree hπ n]
      at hfund
    apply Nat.eq_of_mul_eq_mul_left hd
    simpa only [mul_one, d, f] using hfund.symm
  let : FiniteDimensional base.residueField target.residueField :=
    residueField_finiteDimensional_of_moduleFinite base target
  have hfinrank :
      f = Module.finrank base.residueField target.residueField := by
    exact residueDegree_eq_finrank_quotient base target
  calc
    Nat.card target.residueField =
        Nat.card base.residueField ^
          Module.finrank base.residueField target.residueField :=
      Module.natCard_eq_pow_finrank
    _ = Nat.card base.residueField ^ f := by
      rw [← hfinrank]
    _ = p := by rw [hf, pow_one, hbaseCard]

theorem padicCompletedChangedUniformizerFixedField_residueField_card
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let D := padicCompletedChangedUniformizerFixedField p u n
    letI : NontriviallyNormedField D :=
      finiteExtensionSpectralNormedField ℚ_[p] D
    letI : ValuativeRel D :=
      finiteExtensionSpectralValuativeRel ℚ_[p] D
    letI : IsNonarchimedeanLocalField D :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
    Nat.card (localCompleteDVF D).residueField = p := by
  let F := padicLocalField p
  let hπ :=
    standardLubinTateChangedUniformizer_isUniformizer
      (padicMultiplicativeLubinTateSeries_isUniformizer p) u
  let L := standardLubinTateLevelField hπ n
  let D := padicCompletedChangedUniformizerFixedField p u n
  let padicBase := F.toCompleteDVF
  let targetL := standardLubinTateLevelCompleteDVF hπ n
  let e : L ≃ₐ[ℚ_[p]] D :=
    padicChangedUniformizerLevelEquivCompletedFixedField p u n
  let : FiniteDimensional ℚ_[p] L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois ℚ_[p] L :=
    standardLubinTateLevelField_isAbelianGalois F hπ n
  let : NontriviallyNormedField D :=
    finiteExtensionSpectralNormedField ℚ_[p] D
  let : ValuativeRel D :=
    finiteExtensionSpectralValuativeRel ℚ_[p] D
  let : IsNonarchimedeanLocalField D :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
  let targetD := localCompleteDVF D
  let :
      Valuation.HasExtension (ValuativeRel.valuation ℚ_[p])
        (ValuativeRel.valuation D) :=
    finiteExtensionSpectralValuation_hasExtension ℚ_[p] D
  let :
      (localCompleteDVF ℚ_[p]).valuation.HasExtension
        targetD.valuation :=
    localCompleteDVFValuation_hasExtension ℚ_[p] D
  let : padicBase.valuation.HasExtension targetD.valuation :=
    padicLocalFieldValuation_hasExtension_of_localCompleteDVF
      p targetD.valuation
  let inclusionLD : L →+* D := e.toRingHom
  have inclusionLD_comp :
      inclusionLD.comp (algebraMap ℚ_[p] L) =
        algebraMap ℚ_[p] D := by
    apply RingHom.ext
    intro x
    exact e.commutes x
  let :
      padicBase.valuation.HasExtension
        (targetD.valuation.comap inclusionLD) :=
    hasExtension_comap_of_algebraMap_compatible
      inclusionLD inclusionLD_comp
  have hEquivLD :
      targetL.valuation.IsEquiv
        (targetD.valuation.comap inclusionLD) :=
    valuation_isEquiv_of_finite_separable
      padicBase targetL (targetD.valuation.comap inclusionLD)
  let residueLD : targetL.residueField →+* targetD.residueField :=
    residueFieldMapOfIsEquivComap
      targetL.valuation targetD.valuation inclusionLD hEquivLD
  let inclusionDL : D →+* L := e.symm.toRingHom
  have inclusionDL_comp :
      inclusionDL.comp (algebraMap ℚ_[p] D) =
        algebraMap ℚ_[p] L := by
    apply RingHom.ext
    intro x
    exact e.symm.commutes x
  let :
      padicBase.valuation.HasExtension
        (targetL.valuation.comap inclusionDL) :=
    hasExtension_comap_of_algebraMap_compatible
      inclusionDL inclusionDL_comp
  have hEquivDL :
      targetD.valuation.IsEquiv
        (targetL.valuation.comap inclusionDL) :=
    valuation_isEquiv_of_finite_separable
      padicBase targetD (targetL.valuation.comap inclusionDL)
  let residueDL : targetD.residueField →+* targetL.residueField :=
    residueFieldMapOfIsEquivComap
      targetD.valuation targetL.valuation inclusionDL hEquivDL
  let : FiniteDimensional padicBase.residueField targetL.residueField :=
    residueField_finiteDimensional_of_moduleFinite
      padicBase targetL
  let : Finite padicBase.residueField := by
    change Finite (padicCompleteDVF p).residueField
    exact padicCompleteDVF_residueField_finite p
  let : Finite targetL.residueField :=
    Module.finite_of_finite padicBase.residueField
  let : Finite targetD.residueField := by
    change Finite 𝓀[D]
    infer_instance
  have hLD :
      Nat.card targetL.residueField ≤ Nat.card targetD.residueField :=
    Nat.card_le_card_of_injective residueLD residueLD.injective
  have hDL :
      Nat.card targetD.residueField ≤ Nat.card targetL.residueField :=
    Nat.card_le_card_of_injective residueDL residueDL.injective
  calc
    Nat.card targetD.residueField =
        Nat.card targetL.residueField :=
      le_antisymm hDL hLD
    _ = p :=
      padicChangedUniformizerLevelResidueField_card p u n

theorem
    padicCompletedStandardChangedCompositum_residueArithmeticFrobenius_apply
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let D := padicCompletedChangedUniformizerFixedField p u n
    let M := padicCompletedStandardChangedCompositum p u n
    letI : NontriviallyNormedField D :=
      finiteExtensionSpectralNormedField ℚ_[p] D
    letI : ValuativeRel D :=
      finiteExtensionSpectralValuativeRel ℚ_[p] D
    letI : IsNonarchimedeanLocalField D :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
    letI : NontriviallyNormedField M :=
      finiteExtensionSpectralNormedField ℚ_[p] M
    letI : ValuativeRel M :=
      finiteExtensionSpectralValuativeRel ℚ_[p] M
    let : IsNonarchimedeanLocalField M :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
    let :
        Valuation.HasExtension (ValuativeRel.valuation D)
          (ValuativeRel.valuation M) :=
      finiteExtensionSpectralValuation_hasExtension_of_tower
        ℚ_[p] D M
    ∀ x : IsLocalRing.ResidueField
        (localCompleteDVF M).valuation.valuationSubring,
      residueExtensionArithmeticFrobeniusOfValuationExtension
          D M x =
        x ^ p := by
  dsimp only
  let D := padicCompletedChangedUniformizerFixedField p u n
  let M := padicCompletedStandardChangedCompositum p u n
  let : NontriviallyNormedField D :=
    finiteExtensionSpectralNormedField ℚ_[p] D
  let : ValuativeRel D :=
    finiteExtensionSpectralValuativeRel ℚ_[p] D
  let : IsNonarchimedeanLocalField D :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
  let : NontriviallyNormedField M :=
    finiteExtensionSpectralNormedField ℚ_[p] M
  let : ValuativeRel M :=
    finiteExtensionSpectralValuativeRel ℚ_[p] M
  let : IsNonarchimedeanLocalField M :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
  let :
      Valuation.HasExtension (ValuativeRel.valuation D)
        (ValuativeRel.valuation M) :=
    finiteExtensionSpectralValuation_hasExtension_of_tower
      ℚ_[p] D M
  have hD :
      IsLocalRing.ResidueField
          (localCompleteDVF D).valuation.valuationSubring =
        𝓀[D] := by
    rw [localCompleteDVF_valuation_eq D]
    rfl
  have hcard :=
    padicCompletedChangedUniformizerFixedField_residueField_card p u n
  dsimp only at hcard
  have hcardRaw : Nat.card 𝓀[D] = p := by
    rw [← hD]
    exact hcard
  intro x
  exact
    (residueExtensionArithmeticFrobeniusOfValuationExtension_apply D M
      (show 𝓀[M] from x)).trans
      (congrArg (fun k : ℕ => (show 𝓀[M] from x) ^ k) hcardRaw)

noncomputable def padicCompletedChangedFieldResidueEmbedding
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let D := padicCompletedChangedUniformizerFixedField p u n
    letI : NontriviallyNormedField D :=
      finiteExtensionSpectralNormedField ℚ_[p] D
    letI : ValuativeRel D :=
      finiteExtensionSpectralValuativeRel ℚ_[p] D
    letI : IsNonarchimedeanLocalField D :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
    IsLocalRing.ResidueField
        (localCompleteDVF D).valuationSubring →+*
      IsLocalRing.ResidueField
        (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let D := padicCompletedChangedUniformizerFixedField p u n
  let E := padicCompletedLevelField p n
  let padicBase := (padicLocalField p).toCompleteDVF
  let canonicalBase := localCompleteDVF ℚ_[p]
  let coefficient := padicCompletedUnramifiedCompleteDVF p
  let ambient := padicCompletedLevelCompleteDVF p n
  letI : NontriviallyNormedField D :=
    finiteExtensionSpectralNormedField ℚ_[p] D
  letI : ValuativeRel D :=
    finiteExtensionSpectralValuativeRel ℚ_[p] D
  let : IsNonarchimedeanLocalField D :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
  let :
      Valuation.HasExtension (ValuativeRel.valuation ℚ_[p])
        (ValuativeRel.valuation D) :=
    finiteExtensionSpectralValuation_hasExtension ℚ_[p] D
  let :
      canonicalBase.valuation.HasExtension
        (localCompleteDVF D).valuation :=
    localCompleteDVFValuation_hasExtension ℚ_[p] D
  let : padicBase.valuation.HasExtension coefficient.valuation :=
    padicCompletedUnramifiedValuation_hasExtension p
  let : coefficient.valuation.HasExtension ambient.valuation :=
    padicCompletedLevelCompleteDVF_hasExtension p n
  let : padicBase.valuation.HasExtension ambient.valuation :=
    ValuationTheory.DiscreteValuationField.Valuation.hasExtension_trans
      padicBase.valuation coefficient.valuation
      ambient.valuation
  let :
      canonicalBase.valuation.HasExtension ambient.valuation :=
    localCompleteDVFValuation_hasExtension_of_padicLocalField
      p ambient.valuation
  let inclusion : D →+* E := D.val.toRingHom
  have inclusion_comp :
      inclusion.comp (algebraMap ℚ_[p] D) =
        algebraMap ℚ_[p] E := by
    ext x
    exact D.val.commutes x
  let :
      canonicalBase.valuation.HasExtension
        (ambient.valuation.comap inclusion) :=
    hasExtension_comap_of_algebraMap_compatible
      inclusion inclusion_comp
  have hEquiv :
      (localCompleteDVF D).valuation.IsEquiv
        (ambient.valuation.comap inclusion) :=
    valuation_isEquiv_of_finite_separable
      canonicalBase (localCompleteDVF D)
        (ambient.valuation.comap inclusion)
  exact
    residueFieldMapOfIsEquivComap
      (localCompleteDVF D).valuation ambient.valuation
      inclusion hEquiv

noncomputable def
    padicCompletedStandardChangedCompositumResidueEmbedding
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let M := padicCompletedStandardChangedCompositum p u n
    letI : NontriviallyNormedField M :=
      finiteExtensionSpectralNormedField ℚ_[p] M
    letI : ValuativeRel M :=
      finiteExtensionSpectralValuativeRel ℚ_[p] M
    let : IsNonarchimedeanLocalField M :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
    IsLocalRing.ResidueField
        (localCompleteDVF M).valuationSubring →+*
      IsLocalRing.ResidueField
        (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let M := padicCompletedStandardChangedCompositum p u n
  let E := padicCompletedLevelField p n
  let padicBase := (padicLocalField p).toCompleteDVF
  let canonicalBase := localCompleteDVF ℚ_[p]
  let coefficient := padicCompletedUnramifiedCompleteDVF p
  let ambient := padicCompletedLevelCompleteDVF p n
  letI : NontriviallyNormedField M :=
    finiteExtensionSpectralNormedField ℚ_[p] M
  letI : ValuativeRel M :=
    finiteExtensionSpectralValuativeRel ℚ_[p] M
  let : IsNonarchimedeanLocalField M :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
  let :
      Valuation.HasExtension (ValuativeRel.valuation ℚ_[p])
        (ValuativeRel.valuation M) :=
    finiteExtensionSpectralValuation_hasExtension ℚ_[p] M
  let :
      canonicalBase.valuation.HasExtension
        (localCompleteDVF M).valuation :=
    localCompleteDVFValuation_hasExtension ℚ_[p] M
  let : padicBase.valuation.HasExtension coefficient.valuation :=
    padicCompletedUnramifiedValuation_hasExtension p
  let : coefficient.valuation.HasExtension ambient.valuation :=
    padicCompletedLevelCompleteDVF_hasExtension p n
  let : padicBase.valuation.HasExtension ambient.valuation :=
    ValuationTheory.DiscreteValuationField.Valuation.hasExtension_trans
      padicBase.valuation coefficient.valuation
      ambient.valuation
  let :
      canonicalBase.valuation.HasExtension ambient.valuation :=
    localCompleteDVFValuation_hasExtension_of_padicLocalField
      p ambient.valuation
  let inclusion : M →+* E := M.val.toRingHom
  have inclusion_comp :
      inclusion.comp (algebraMap ℚ_[p] M) =
        algebraMap ℚ_[p] E := by
    ext x
    exact M.val.commutes x
  let :
      canonicalBase.valuation.HasExtension
        (ambient.valuation.comap inclusion) :=
    hasExtension_comap_of_algebraMap_compatible
      inclusion inclusion_comp
  have hEquiv :
      (localCompleteDVF M).valuation.IsEquiv
        (ambient.valuation.comap inclusion) :=
    valuation_isEquiv_of_finite_separable
      canonicalBase (localCompleteDVF M)
        (ambient.valuation.comap inclusion)
  exact
    residueFieldMapOfIsEquivComap
      (localCompleteDVF M).valuation ambient.valuation
      inclusion hEquiv

theorem
    padicCompletedStandardChangedCompositumResidueEmbedding_injective
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Function.Injective
      (padicCompletedStandardChangedCompositumResidueEmbedding
        p u n) :=
  (padicCompletedStandardChangedCompositumResidueEmbedding
    p u n).injective

noncomputable instance
    padicCompletedStandardChangedCompositum_finiteDimensional_over_changedField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    FiniteDimensional
      (padicCompletedChangedUniformizerFixedField p u n)
      (padicCompletedStandardChangedCompositum p u n) :=
  FiniteDimensional.right ℚ_[p]
    (padicCompletedChangedUniformizerFixedField p u n)
    (padicCompletedStandardChangedCompositum p u n)

noncomputable instance
    padicCompletedStandardChangedCompositum_isGalois_over_changedField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsGalois
      (padicCompletedChangedUniformizerFixedField p u n)
      (padicCompletedStandardChangedCompositum p u n) :=
  IsGalois.tower_top_of_isGalois ℚ_[p]
    (padicCompletedChangedUniformizerFixedField p u n)
    (padicCompletedStandardChangedCompositum p u n)

noncomputable instance
    padicCompletedChangedUniformizerFixedField_nontriviallyNormedField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    NontriviallyNormedField
      (padicCompletedChangedUniformizerFixedField p u n) :=
  finiteExtensionSpectralNormedField ℚ_[p]
    (padicCompletedChangedUniformizerFixedField p u n)

noncomputable instance
    padicCompletedStandardChangedCompositum_nontriviallyNormedField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    NontriviallyNormedField
      (padicCompletedStandardChangedCompositum p u n) :=
  finiteExtensionSpectralNormedField ℚ_[p]
    (padicCompletedStandardChangedCompositum p u n)

noncomputable instance
    padicCompletedChangedUniformizerFixedField_valuativeRel
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    ValuativeRel
      (padicCompletedChangedUniformizerFixedField p u n) :=
  finiteExtensionSpectralValuativeRel ℚ_[p]
    (padicCompletedChangedUniformizerFixedField p u n)

noncomputable instance
    padicCompletedStandardChangedCompositum_valuativeRel
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    ValuativeRel
      (padicCompletedStandardChangedCompositum p u n) :=
  finiteExtensionSpectralValuativeRel ℚ_[p]
    (padicCompletedStandardChangedCompositum p u n)

noncomputable instance
    padicCompletedChangedUniformizerFixedField_isNonarchimedeanLocalField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsNonarchimedeanLocalField
      (padicCompletedChangedUniformizerFixedField p u n) :=
  finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p]
    (padicCompletedChangedUniformizerFixedField p u n)

noncomputable instance
    padicCompletedStandardChangedCompositum_isNonarchimedeanLocalField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsNonarchimedeanLocalField
      (padicCompletedStandardChangedCompositum p u n) :=
  finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p]
    (padicCompletedStandardChangedCompositum p u n)

noncomputable instance
    padicCompletedStandardChangedCompositum_valuation_hasExtension
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Valuation.HasExtension
      (ValuativeRel.valuation
        (padicCompletedChangedUniformizerFixedField p u n))
      (ValuativeRel.valuation
        (padicCompletedStandardChangedCompositum p u n)) :=
  finiteExtensionSpectralValuation_hasExtension_of_tower ℚ_[p]
    (padicCompletedChangedUniformizerFixedField p u n)
    (padicCompletedStandardChangedCompositum p u n)

noncomputable instance
    padicCompletedStandardChangedCompositum_localCompleteDVFValuation_hasExtension
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (localCompleteDVF
      (padicCompletedChangedUniformizerFixedField p u n)).valuation.HasExtension
      (localCompleteDVF
        (padicCompletedStandardChangedCompositum p u n)).valuation :=
  localCompleteDVFValuation_hasExtension
    (padicCompletedChangedUniformizerFixedField p u n)
    (padicCompletedStandardChangedCompositum p u n)

noncomputable instance
    padicCompletedStandardChangedCompositum_valuationSubring_isIntegralClosure
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsIntegralClosure
      (localCompleteDVF
        (padicCompletedStandardChangedCompositum p u n)).valuationSubring
      (localCompleteDVF
        (padicCompletedChangedUniformizerFixedField p u n)).valuationSubring
      (padicCompletedStandardChangedCompositum p u n) :=
  target_valuationSubring_isIntegralClosure_of_finite_separable
    (localCompleteDVF
      (padicCompletedChangedUniformizerFixedField p u n))
    (localCompleteDVF
      (padicCompletedStandardChangedCompositum p u n))

noncomputable instance
    padicCompletedStandardChangedCompositum_integerRing_isIntegralClosure
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsIntegralClosure
      𝒪[padicCompletedStandardChangedCompositum p u n]
      𝒪[padicCompletedChangedUniformizerFixedField p u n]
      (padicCompletedStandardChangedCompositum p u n) := by
  have h :=
    padicCompletedStandardChangedCompositum_valuationSubring_isIntegralClosure
      p u n
  change IsIntegralClosure
    (localCompleteDVF
      (padicCompletedStandardChangedCompositum p u n)).valuation.valuationSubring
    (localCompleteDVF
      (padicCompletedChangedUniformizerFixedField p u n)).valuation.valuationSubring
    (padicCompletedStandardChangedCompositum p u n) at h
  rw [localCompleteDVF_valuation_eq,
    localCompleteDVF_valuation_eq] at h
  exact h

theorem
    padicCompletedStandardChangedCompositumResidueEmbedding_artinCandidate
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    (a : IsLocalRing.ResidueField
      (localCompleteDVF
        (padicCompletedStandardChangedCompositum p u n)).valuationSubring) :
    padicCompletedStandardChangedCompositumResidueEmbedding p u n
        (galoisGroupResidueFieldEquivOfIsIntegralClosure
          (padicCompletedChangedUniformizerFixedField p u n)
          (padicCompletedStandardChangedCompositum p u n)
          (padicCompletedChangedUniformizerRelativeArtinCandidate
            p u n) a) =
      IsLocalRing.ResidueField.mapEquiv
          (padicCompletedUnitFrobeniusIntegerEquiv p n u⁻¹).symm
        (padicCompletedStandardChangedCompositumResidueEmbedding
          p u n a) := by
  dsimp only [padicCompletedStandardChangedCompositumResidueEmbedding,
    galoisGroupResidueFieldEquivOfIsIntegralClosure]
  apply residueFieldMapOfIsEquivComap_mapEquiv
  intro b
  apply Subtype.ext
  rfl

end LubinTate

end
end


-- ClassFieldTheory.LubinTate.FiniteLevel.ChangedPrimitiveEvaluation
section
noncomputable section

open scoped Polynomial

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.ValuedExtension
open RamificationTheory.HilbertRamification.Higher
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

variable {K : Type u} [Field K]

theorem standardLubinTateChangedUniformizer_sub_mem_maximalIdeal_pow
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (hu : u ∈
      CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)) :
    standardLubinTateChangedUniformizer F π u - π ∈
      F.maximalIdeal ^ (n + 2) := by
  have hu' :
      (u : F.valuationSubring) - 1 ∈
        F.maximalIdeal ^ (n + 1) :=
    (CompleteDVF.higherPrincipalUnitGroup.mem_iff
      F.toCompleteDVF (n + 1) u).1 hu
  have hπmem : π ∈ F.maximalIdeal :=
    F.toCompleteDVF.uniformizer_mem_maximalIdeal hπ
  have hmul :
      ((u : F.valuationSubring) - 1) * π ∈
        (F.maximalIdeal ^ (n + 1)) * F.maximalIdeal :=
    Ideal.mul_mem_mul hu' hπmem
  have heq :
      standardLubinTateChangedUniformizer F π u - π =
        ((u : F.valuationSubring) - 1) * π := by
    simp only [standardLubinTateChangedUniformizer]
    ring
  rw [heq]
  simpa [pow_succ, Nat.add_assoc] using hmul

theorem
    standardLubinTateChangedUniformizer_map_sub_mem_levelMaximalIdeal_pow
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (hu : u ∈
      CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)) :
    standardLubinTateLevelCoefficientHom hπ n
          (standardLubinTateChangedUniformizer F π u) -
        standardLubinTateLevelCoefficientHom hπ n π ∈
      (standardLubinTateLevelCompleteDVF hπ n).maximalIdeal ^
        (((Nat.card F.residueField - 1) *
          Nat.card F.residueField ^ n) * (n + 2)) := by
  let base := F.toCompleteDVF
  let target := standardLubinTateLevelCompleteDVF hπ n
  have hbase :
      standardLubinTateChangedUniformizer F π u - π ∈
        base.maximalIdeal ^ (n + 2) :=
    standardLubinTateChangedUniformizer_sub_mem_maximalIdeal_pow
      hπ u n hu
  have hmapped :
      integerMap base.toDVF target.toDVF
          (standardLubinTateChangedUniformizer F π u - π) ∈
        target.maximalIdeal ^
          (ramificationIndex base.toDVF target.toDVF * (n + 2)) :=
    integerMap_mem_target_maximalIdeal_pow_mul_ramificationIndex
      base target hbase
  have he :
      ramificationIndex base.toDVF target.toDVF =
        (Nat.card F.residueField - 1) *
          Nat.card F.residueField ^ n := by
    rw [standardLubinTateLevel_ramificationIndex_eq_degree hπ n,
      degree_eq_finrank,
      standardLubinTateLevelField_finrank hπ n]
  rw [he] at hmapped
  simpa [base, target, standardLubinTateLevelCoefficientHom] using hmapped

theorem standardLubinTateChangedPrimitivePolynomial_eval_mem_maximalIdeal_pow
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (hu : u ∈
      CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)) :
    Polynomial.eval₂
        (standardLubinTateLevelCoefficientHom hπ n)
        (standardLubinTatePrimitivePointInteger hπ n)
        (standardLubinTatePrimitivePolynomial F
          (standardLubinTateChangedUniformizer F π u) n) ∈
      (standardLubinTateLevelCompleteDVF hπ n).maximalIdeal ^
        (((Nat.card F.residueField - 1) *
          Nat.card F.residueField ^ n) * (n + 2)) := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  let I :=
    target.maximalIdeal ^
      (((Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n) * (n + 2))
  have hparameter :
      standardLubinTateLevelCoefficientHom hπ n
            (standardLubinTateChangedUniformizer F π u) -
          standardLubinTateLevelCoefficientHom hπ n π ∈ I := by
    simpa [target, I] using
      standardLubinTateChangedUniformizer_map_sub_mem_levelMaximalIdeal_pow
        hπ u n hu
  have hcongr :=
    standardLubinTatePrimitivePolynomial_eval₂_sub_mem_of_parameter_sub_mem
      F (standardLubinTateLevelCoefficientHom hπ n) I
      hparameter n (standardLubinTatePrimitivePointInteger hπ n)
  have horiginal :
      Polynomial.eval₂
          (standardLubinTateLevelCoefficientHom hπ n)
          (standardLubinTatePrimitivePointInteger hπ n)
          (standardLubinTatePrimitivePolynomial F π n) = 0 := by
    simpa [Polynomial.aeval_def, standardLubinTateLevelCoefficientHom,
      integerMap] using
      standardLubinTatePrimitivePointInteger_aeval hπ n
  simpa [I, horiginal] using hcongr

theorem standardLubinTateChangedPrimitivePolynomial_eval_addVal_ge
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (hu : u ∈
      CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)) :
    ((((Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n) * (n + 2) : ℕ) : ℕ∞) ≤
      IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (Polynomial.eval₂
          (standardLubinTateLevelCoefficientHom hπ n)
          (standardLubinTatePrimitivePointInteger hπ n)
          (standardLubinTatePrimitivePolynomial F
            (standardLubinTateChangedUniformizer F π u) n)) := by
  exact
    (IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_addVal_ge
      (Polynomial.eval₂
        (standardLubinTateLevelCoefficientHom hπ n)
        (standardLubinTatePrimitivePointInteger hπ n)
        (standardLubinTatePrimitivePolynomial F
          (standardLubinTateChangedUniformizer F π u) n))
      (((Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n) * (n + 2))).1
      (standardLubinTateChangedPrimitivePolynomial_eval_mem_maximalIdeal_pow
        hπ u n hu)

end LubinTate

end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalPrimeFactorization
section
open scoped BigOperators Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

local instance (p : Nat.Primes) : Fact p.1.Prime :=
  ⟨p.2⟩

def rationalPrimeFactorizationSupport
    (x : ℚˣ) (p : Nat.Primes) : Finset ℕ :=
  (Finset.range
    (max (max (x : ℚ).num.natAbs (x : ℚ).den) p.1 + 1)).filter
      Nat.Prime

theorem mem_rationalPrimeFactorizationSupport
    (x : ℚˣ) (p : Nat.Primes) :
    p.1 ∈ rationalPrimeFactorizationSupport x p := by
  rw [rationalPrimeFactorizationSupport, Finset.mem_filter,
    Finset.mem_range]
  exact
    ⟨Nat.lt_succ_of_le
        (le_max_right
          (max (x : ℚ).num.natAbs (x : ℚ).den) p.1),
      p.2⟩

def rationalPrimeUnit (x : ℚˣ) (p : Nat.Primes) : ℚˣ :=
  (Units.mk0 (p.1 : ℚ) (by exact_mod_cast p.2.ne_zero)) ^
      (-padicValRat p.1 (x : ℚ)) * x

@[simp]
theorem rationalPrimeUnit_val (x : ℚˣ) (p : Nat.Primes) :
    (rationalPrimeUnit x p : ℚ) =
      (p.1 : ℚ) ^ (-padicValRat p.1 (x : ℚ)) * (x : ℚ) := by
  simp [rationalPrimeUnit]

@[simp]
theorem padicValRat_rationalPrimeUnit
    (x : ℚˣ) (p : Nat.Primes) :
    padicValRat p.1 (rationalPrimeUnit x p : ℚ) = 0 := by
  have hp0 : (p.1 : ℚ) ≠ 0 := by
    exact_mod_cast p.2.ne_zero
  have hpow0 :
      (p.1 : ℚ) ^ (-padicValRat p.1 (x : ℚ)) ≠ 0 :=
    zpow_ne_zero _ hp0
  rw [rationalPrimeUnit_val,
    padicValRat.mul hpow0 x.ne_zero,
    padicValRat.zpow,
    padicValRat.self p.2.one_lt]
  ring

theorem rational_factorization_over_support
    (x : ℚˣ) (p : Nat.Primes) :
    (x : ℚ) =
      (((x : ℚ).num.sign : ℤ) : ℚ) *
        ∏ q ∈ rationalPrimeFactorizationSupport x p,
          (q : ℚ) ^ padicValRat q (x : ℚ) := by
  let r : ℚ := x
  let B : ℕ := max (max r.num.natAbs r.den) p.1 + 1
  let s : Finset ℕ := (Finset.range B).filter Nat.Prime
  have hsupport :
      rationalPrimeFactorizationSupport x p = s := by
    rfl
  have hnum0 : r.num.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr
      (Rat.num_ne_zero.mpr x.ne_zero)
  have hden0 : r.den ≠ 0 :=
    r.den_ne_zero
  have hnum_lt : r.num.natAbs < B := by
    exact
      Nat.lt_succ_of_le
        (le_trans
          (le_max_left r.num.natAbs r.den)
          (le_max_left (max r.num.natAbs r.den) p.1))
  have hden_lt : r.den < B := by
    exact
      Nat.lt_succ_of_le
        (le_trans
          (le_max_right r.num.natAbs r.den)
          (le_max_left (max r.num.natAbs r.den) p.1))
  have hnumNat :=
    Nat.prod_pow_prime_padicValNat
      r.num.natAbs hnum0 B hnum_lt
  have hdenNat :=
    Nat.prod_pow_prime_padicValNat
      r.den hden0 B hden_lt
  have hnum :
      (∏ q ∈ s,
        (q : ℚ) ^ padicValNat q r.num.natAbs) =
          (r.num.natAbs : ℚ) := by
    norm_cast
    simpa only [Nat.padicValNat_def] using hnumNat
  have hden :
      (∏ q ∈ s,
        (q : ℚ) ^ padicValNat q r.den) =
          (r.den : ℚ) := by
    norm_cast
    simpa only [Nat.padicValNat_def] using hdenNat
  have hsign :
      (r.num : ℚ) =
        (((r.num.sign : ℤ) : ℚ)) * (r.num.natAbs : ℚ) := by
    have hsignInt :
        r.num.sign * (r.num.natAbs : ℤ) = r.num :=
      Int.sign_mul_natAbs r.num
    calc
      (r.num : ℚ) =
          ((r.num.sign * (r.num.natAbs : ℤ) : ℤ) : ℚ) :=
        congrArg (fun z : ℤ => (z : ℚ)) hsignInt.symm
      _ =
          (((r.num.sign : ℤ) : ℚ)) * (r.num.natAbs : ℚ) := by
        norm_num
  have hprod :
      (∏ q ∈ s, (q : ℚ) ^ padicValRat q r) =
        (r.num.natAbs : ℚ) / (r.den : ℚ) := by
    calc
      (∏ q ∈ s, (q : ℚ) ^ padicValRat q r) =
          ∏ q ∈ s,
            (q : ℚ) ^ padicValNat q r.num.natAbs /
              (q : ℚ) ^ padicValNat q r.den := by
        apply Finset.prod_congr rfl
        intro q hq
        have hqprime : q.Prime :=
          (Finset.mem_filter.mp hq).2
        rw [padicValRat_def, padicValInt,
          zpow_sub₀ (by exact_mod_cast hqprime.ne_zero),
          zpow_natCast, zpow_natCast]
        simp only [Nat.padicValNat_def]
      _ =
          (∏ q ∈ s,
              (q : ℚ) ^ padicValNat q r.num.natAbs) /
            ∏ q ∈ s,
              (q : ℚ) ^ padicValNat q r.den := by
        rw [Finset.prod_div_distrib]
      _ = (r.num.natAbs : ℚ) / (r.den : ℚ) := by
        rw [hnum, hden]
  rw [hsupport]
  calc
    (x : ℚ) = (r.num : ℚ) / (r.den : ℚ) := by
      simpa only [r] using r.num_div_den.symm
    _ =
        (((r.num.sign : ℤ) : ℚ)) *
          ((r.num.natAbs : ℚ) / (r.den : ℚ)) := by
      rw [hsign, mul_div_assoc]
    _ =
        (((r.num.sign : ℤ) : ℚ)) *
          ∏ q ∈ s, (q : ℚ) ^ padicValRat q r := by
      rw [hprod]
    _ =
        ((((x : ℚ).num.sign : ℤ) : ℚ)) *
          ∏ q ∈ s, (q : ℚ) ^ padicValRat q (x : ℚ) := by
      rfl

theorem rationalPrimeUnit_factorization
    (x : ℚˣ) (p : Nat.Primes) :
    (rationalPrimeUnit x p : ℚ) =
      (((x : ℚ).num.sign : ℤ) : ℚ) *
        ∏ q ∈ (rationalPrimeFactorizationSupport x p).erase p.1,
          (q : ℚ) ^ padicValRat q (x : ℚ) := by
  let s := rationalPrimeFactorizationSupport x p
  let f : ℕ → ℚ :=
    fun q => (q : ℚ) ^ padicValRat q (x : ℚ)
  have hp_mem : p.1 ∈ s :=
    mem_rationalPrimeFactorizationSupport x p
  have hsplit :
      f p.1 * ∏ q ∈ s.erase p.1, f q =
        ∏ q ∈ s, f q :=
    Finset.mul_prod_erase s f hp_mem
  have hfactor :
      (x : ℚ) =
        (((x : ℚ).num.sign : ℤ) : ℚ) *
          ∏ q ∈ s, f q := by
    simpa only [s, f] using
      rational_factorization_over_support x p
  have hp0 : (p.1 : ℚ) ≠ 0 := by
    exact_mod_cast p.2.ne_zero
  rw [rationalPrimeUnit_val]
  calc
    (p.1 : ℚ) ^ (-padicValRat p.1 (x : ℚ)) * (x : ℚ) =
        (p.1 : ℚ) ^ (-padicValRat p.1 (x : ℚ)) *
          ((((x : ℚ).num.sign : ℤ) : ℚ) *
            ∏ q ∈ s, f q) :=
      congrArg
        (fun y : ℚ =>
          (p.1 : ℚ) ^ (-padicValRat p.1 (x : ℚ)) * y)
        hfactor
    _ =
        (p.1 : ℚ) ^ (-padicValRat p.1 (x : ℚ)) *
          ((((x : ℚ).num.sign : ℤ) : ℚ) *
            (f p.1 * ∏ q ∈ s.erase p.1, f q)) := by
      rw [hsplit]
    _ =
        (((x : ℚ).num.sign : ℤ) : ℚ) *
          (((p.1 : ℚ) ^ (-padicValRat p.1 (x : ℚ)) *
              (p.1 : ℚ) ^ padicValRat p.1 (x : ℚ)) *
            ∏ q ∈ s.erase p.1, f q) := by
      dsimp only [f]
      ring
    _ =
        (((x : ℚ).num.sign : ℤ) : ℚ) *
          ∏ q ∈ s.erase p.1, f q := by
      rw [← zpow_add₀ hp0, neg_add_cancel, zpow_zero, one_mul]
    _ =
        (((x : ℚ).num.sign : ℤ) : ℚ) *
          ∏ q ∈
              (rationalPrimeFactorizationSupport x p).erase p.1,
            (q : ℚ) ^ padicValRat q (x : ℚ) := by
      rfl

def padicIntUnitOfRat
    (p : Nat.Primes) (y : ℚ)
    (hy : y ≠ 0) (hval : padicValRat p.1 y = 0) :
    ℤ_[p.1]ˣ :=
  PadicInt.mkUnits (u := (y : ℚ_[p.1])) (by
    rw [Padic.eq_padicNorm,
      padicNorm.eq_zpow_of_nonzero hy, hval]
    simp)

@[simp]
theorem padicIntUnitOfRat_coe
    (p : Nat.Primes) (y : ℚ)
    (hy : y ≠ 0) (hval : padicValRat p.1 y = 0) :
    (((padicIntUnitOfRat p y hy hval : ℤ_[p.1]) : ℚ_[p.1])) =
      (y : ℚ_[p.1]) := by
  exact PadicInt.mkUnits_eq _

theorem padicValRat_rational_num_sign
    (x : ℚˣ) (p : Nat.Primes) :
    padicValRat p.1 ((((x : ℚ).num.sign : ℤ) : ℚ)) = 0 := by
  have hnum : (x : ℚ).num ≠ 0 :=
    Rat.num_ne_zero.mpr x.ne_zero
  rcases lt_or_gt_of_ne hnum with hneg | hpos
  · have hsign : (x : ℚ).num.sign = -1 := by
      rw [Int.sign_eq_sign, sign_neg hneg]
      rfl
    rw [hsign]
    simp
  · have hsign : (x : ℚ).num.sign = 1 := by
      rw [Int.sign_eq_sign, sign_pos hpos]
      rfl
    rw [hsign]
    simp

def rationalSignPadicUnit
    (x : ℚˣ) (p : Nat.Primes) : ℤ_[p.1]ˣ :=
  padicIntUnitOfRat p ((((x : ℚ).num.sign : ℤ) : ℚ))
    (by
      exact_mod_cast
        (Int.sign_eq_zero_iff_zero.not.mpr
          (Rat.num_ne_zero.mpr x.ne_zero)))
    (padicValRat_rational_num_sign x p)

@[simp]
theorem rationalSignPadicUnit_coe
    (x : ℚˣ) (p : Nat.Primes) :
    (((rationalSignPadicUnit x p : ℤ_[p.1]) : ℚ_[p.1])) =
      (((((x : ℚ).num.sign : ℤ) : ℚ) : ℚ_[p.1])) := by
  exact padicIntUnitOfRat_coe _ _ _ _

@[simp]
theorem rationalSignPadicUnit_val
    (x : ℚˣ) (p : Nat.Primes) :
    (rationalSignPadicUnit x p : ℤ_[p.1]) =
      ((x : ℚ).num.sign : ℤ) := by
  apply Subtype.ext
  simp only [rationalSignPadicUnit_coe, PadicInt.coe_intCast,
    Rat.cast_intCast]

@[simp]
theorem rationalSignPadicUnit_sq
    (x : ℚˣ) (p : Nat.Primes) :
    rationalSignPadicUnit x p ^ 2 = 1 := by
  apply Units.ext
  change (rationalSignPadicUnit x p : ℤ_[p.1]) ^ 2 = 1
  rw [rationalSignPadicUnit_val]
  have hnum : (x : ℚ).num ≠ 0 :=
    Rat.num_ne_zero.mpr x.ne_zero
  rcases lt_or_gt_of_ne hnum with hneg | hpos
  · have hsign : (x : ℚ).num.sign = -1 := by
      rw [Int.sign_eq_sign, sign_neg hneg]
      rfl
    rw [hsign]
    simp
  · have hsign : (x : ℚ).num.sign = 1 := by
      rw [Int.sign_eq_sign, sign_pos hpos]
      rfl
    rw [hsign]
    simp

@[simp]
theorem rationalSignPadicUnit_toZModPow_val
    (x : ℚˣ) (p : Nat.Primes) (k : ℕ) :
    ((Units.map (PadicInt.toZModPow k).toMonoidHom
        (rationalSignPadicUnit x p) :
          (ZMod (p.1 ^ k))ˣ) : ZMod (p.1 ^ k)) =
      ((x : ℚ).num.sign : ℤ) := by
  change
    PadicInt.toZModPow k
        (rationalSignPadicUnit x p : ℤ_[p.1]) =
      ((x : ℚ).num.sign : ℤ)
  rw [rationalSignPadicUnit_val]
  simp

@[simp]
theorem rationalSignPadicUnit_toZModPow_sq
    (x : ℚˣ) (p : Nat.Primes) (k : ℕ) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
          (rationalSignPadicUnit x p) ^ 2 =
      1 := by
  rw [← map_pow, rationalSignPadicUnit_sq, map_one]

def padicNatUnit
    (p : Nat.Primes) (q : ℕ) (h : p.1.Coprime q) :
    ℤ_[p.1]ˣ :=
  PadicInt.mkUnits
    (u := (((q : ℤ_[p.1]) : ℚ_[p.1])))
    (by
      simpa using
        (PadicInt.norm_natCast_eq_one_iff (p := p.1)).2 h)

@[simp]
theorem padicNatUnit_val
    (p : Nat.Primes) (q : ℕ) (h : p.1.Coprime q) :
    (padicNatUnit p q h : ℤ_[p.1]) = q := by
  apply Subtype.ext
  rfl

@[simp]
theorem padicNatUnit_toZModPow
    (p : Nat.Primes) (q k : ℕ) (h : p.1.Coprime q) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
        (padicNatUnit p q h) =
      ZMod.unitOfCoprime q (h.symm.pow_right k) := by
  apply Units.ext
  simp

theorem padicValRat_rationalPrime_succ
    (p : Nat.Primes) :
    padicValRat p.1 (((p.1 + 1 : ℕ) : ℚ)) = 0 := by
  have hnot :
      ¬ p.1 ∣ p.1 + 1 :=
    p.2.coprime_iff_not_dvd.mp
      (Nat.coprime_self_add_right.mpr
        (Nat.coprime_one_right p.1))
  rw [padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd hnot]
  norm_num

theorem padicNatUnit_not_isOfFinOrder_of_one_lt
    (p : Nat.Primes) (n : ℕ)
    (hcoprime : p.1.Coprime n)
    (hn : 1 < n) :
    ¬ IsOfFinOrder (padicNatUnit p n hcoprime) := by
  intro hfinite
  obtain ⟨k, hk, hpow⟩ :=
    isOfFinOrder_iff_pow_eq_one.mp hfinite
  have hval :=
    congrArg
      (fun z : ℤ_[p.1]ˣ => (z : ℤ_[p.1]))
      hpow
  have hnat : n ^ k = 1 := by
    rw [Units.val_pow_eq_pow_val,
      padicNatUnit_val] at hval
    simp at hval
    apply Nat.cast_injective (R := ℤ_[p.1])
    simpa only [Nat.cast_pow, Nat.cast_one] using hval
  exact
    (Nat.ne_of_gt
      (Nat.one_lt_pow hk.ne' hn)) hnat

theorem prime_of_mem_rationalPrimeFactorizationSupport
    (x : ℚˣ) (p : Nat.Primes) {q : ℕ}
    (hq : q ∈ rationalPrimeFactorizationSupport x p) :
    q.Prime :=
  (Finset.mem_filter.mp hq).2

def rationalPrimeFactorizationSupportEmbedding
    (x : ℚˣ) (p : Nat.Primes) :
    ↥(rationalPrimeFactorizationSupport x p) ↪ Nat.Primes where
  toFun q :=
    ⟨q.1,
      prime_of_mem_rationalPrimeFactorizationSupport
        x p q.2⟩
  inj' q r h := by
    apply Subtype.ext
    exact
      congrArg (fun z : Nat.Primes => (z : ℕ)) h

def rationalPrimeFactorizationPrimeSupport
    (x : ℚˣ) (p : Nat.Primes) : Finset Nat.Primes :=
  Finset.univ.map
    (rationalPrimeFactorizationSupportEmbedding x p)

@[simp]
theorem mem_rationalPrimeFactorizationPrimeSupport_iff
    (x : ℚˣ) (p : Nat.Primes) (q : Nat.Primes) :
    q ∈ rationalPrimeFactorizationPrimeSupport x p ↔
      q.1 ∈ rationalPrimeFactorizationSupport x p := by
  constructor
  · intro hq
    obtain ⟨r, -, hr⟩ :=
      Finset.mem_map.mp hq
    rw [← hr]
    exact r.2
  · intro hq
    apply Finset.mem_map.mpr
    refine
      ⟨⟨q.1, hq⟩,
        Finset.mem_univ _,
        ?_⟩
    apply Subtype.ext
    rfl

@[simp]
theorem mem_rationalPrimeFactorizationPrimeSupport
    (x : ℚˣ) (p : Nat.Primes) :
    p ∈ rationalPrimeFactorizationPrimeSupport x p :=
  (mem_rationalPrimeFactorizationPrimeSupport_iff x p p).2
    (mem_rationalPrimeFactorizationSupport x p)

@[simp]
theorem mem_rationalPrimeFactorizationPrimeSupport_erase_iff
    (x : ℚˣ) (p q : Nat.Primes) :
    q ∈ (rationalPrimeFactorizationPrimeSupport x p).erase p ↔
      q.1 ∈ (rationalPrimeFactorizationSupport x p).erase p.1 := by
  rw [Finset.mem_erase, Finset.mem_erase]
  constructor
  · rintro ⟨hqp, hq⟩
    exact
      ⟨fun hval => hqp (Subtype.ext hval),
        (mem_rationalPrimeFactorizationPrimeSupport_iff
          x p q).1 hq⟩
  · rintro ⟨hval, hq⟩
    exact
      ⟨fun hqp => hval (congrArg Subtype.val hqp),
        (mem_rationalPrimeFactorizationPrimeSupport_iff
          x p q).2 hq⟩

def rationalPrimeOfMemFactorizationSupportErase
    (x : ℚˣ) (p : Nat.Primes)
    (q : ↥((rationalPrimeFactorizationSupport x p).erase p.1)) :
    Nat.Primes :=
  ⟨q.1,
    prime_of_mem_rationalPrimeFactorizationSupport
      x p (Finset.mem_of_mem_erase q.2)⟩

def rationalPrimeFactorizationSupportEraseEquiv
    (x : ℚˣ) (p : Nat.Primes) :
    ↥((rationalPrimeFactorizationSupport x p).erase p.1) ≃
      ↥((rationalPrimeFactorizationPrimeSupport x p).erase p) where
  toFun q :=
    ⟨rationalPrimeOfMemFactorizationSupportErase x p q,
      (mem_rationalPrimeFactorizationPrimeSupport_erase_iff
        x p _).2 q.2⟩
  invFun q :=
    ⟨q.1.1,
      (mem_rationalPrimeFactorizationPrimeSupport_erase_iff
        x p q.1).1 q.2⟩
  left_inv q := by
    apply Subtype.ext
    rfl
  right_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

theorem coprime_of_mem_rationalPrimeFactorizationSupport_erase
    (x : ℚˣ) (p : Nat.Primes) {q : ℕ}
    (hq :
      q ∈ (rationalPrimeFactorizationSupport x p).erase p.1) :
    p.1.Coprime q := by
  have hqprime :
      q.Prime :=
    prime_of_mem_rationalPrimeFactorizationSupport x p
      (Finset.mem_of_mem_erase hq)
  exact
    (Nat.coprime_primes p.2 hqprime).2
      (Finset.ne_of_mem_erase hq).symm

theorem padicIntUnitOfRat_rationalPrimeUnit_factorization
    (x : ℚˣ) (p : Nat.Primes) :
    padicIntUnitOfRat p (rationalPrimeUnit x p : ℚ)
        (rationalPrimeUnit x p).ne_zero
        (padicValRat_rationalPrimeUnit x p) =
      rationalSignPadicUnit x p *
        ∏ q :
            ↥((rationalPrimeFactorizationSupport x p).erase p.1),
          (padicNatUnit p q.1
              (coprime_of_mem_rationalPrimeFactorizationSupport_erase
                x p q.2)) ^
            padicValRat q.1 (x : ℚ) := by
  let : Fact p.1.Prime := ⟨p.2⟩
  have hQ :=
    congrArg (algebraMap ℚ ℚ_[p.1])
      (rationalPrimeUnit_factorization x p)
  let ι := PadicInt.Coe.ringHom (p := p.1)
  have hι_apply (z : ℤ_[p.1]) :
      ι z = (z : ℚ_[p.1]) := rfl
  have hι : Function.Injective ι :=
    fun _ _ h => PadicInt.ext h
  have hprod :
      (∏ q :
          ↥((rationalPrimeFactorizationSupport x p).erase p.1),
        ι
          (((padicNatUnit p q.1
                (coprime_of_mem_rationalPrimeFactorizationSupport_erase
                  x p q.2)) ^
              padicValRat q.1 (x : ℚ) : ℤ_[p.1]ˣ) : ℤ_[p.1])) =
        ∏ q ∈ (rationalPrimeFactorizationSupport x p).erase p.1,
          (q : ℚ_[p.1]) ^ padicValRat q (x : ℚ) := by
    calc
      _ =
          ∏ q :
              ↥((rationalPrimeFactorizationSupport x p).erase p.1),
            (q.1 : ℚ_[p.1]) ^ padicValRat q.1 (x : ℚ) := by
        apply Finset.prod_congr rfl
        intro q _
        let u : ℤ_[p.1]ˣ :=
          padicNatUnit p q.1
            (coprime_of_mem_rationalPrimeFactorizationSupport_erase
              x p q.2)
        let n : ℤ := padicValRat q.1 (x : ℚ)
        have hu : (u : ℤ_[p.1]) = q.1 := by
          dsimp only [u]
          exact
            padicNatUnit_val p q.1
              (coprime_of_mem_rationalPrimeFactorizationSupport_erase
                x p q.2)
        have huQ : ((u : ℤ_[p.1]) : ℚ_[p.1]) = (q.1 : ℚ_[p.1]) := by
          simpa only [PadicInt.coe_natCast] using
            congrArg (fun z : ℤ_[p.1] => (z : ℚ_[p.1])) hu
        let U : ℤ_[p.1]ˣ →* ℚ_[p.1]ˣ :=
          Units.map ι.toMonoidHom
        have hUQ : ((U u : ℚ_[p.1]ˣ) : ℚ_[p.1]) =
            (q.1 : ℚ_[p.1]) := by
          change ι (u : ℤ_[p.1]) = (q.1 : ℚ_[p.1])
          simpa only [hι_apply] using huQ
        change
          ((((u ^ n : ℤ_[p.1]ˣ) : ℤ_[p.1]) : ℚ_[p.1])) =
            (q.1 : ℚ_[p.1]) ^ n
        calc
          _ = ((U (u ^ n) : ℚ_[p.1]ˣ) : ℚ_[p.1]) := rfl
          _ = (((U u) ^ n : ℚ_[p.1]ˣ) : ℚ_[p.1]) :=
            congrArg (fun v : ℚ_[p.1]ˣ => (v : ℚ_[p.1]))
              (map_zpow U u n)
          _ = ((U u : ℚ_[p.1]ˣ) : ℚ_[p.1]) ^ n :=
            Units.val_zpow_eq_zpow_val (U u) n
          _ = _ := congrArg (fun z : ℚ_[p.1] => z ^ n) hUQ
      _ = _ :=
        Finset.prod_coe_sort
          ((rationalPrimeFactorizationSupport x p).erase p.1)
          (fun q : ℕ =>
            (q : ℚ_[p.1]) ^ padicValRat q (x : ℚ))
  apply Units.ext
  apply hι
  rw [Units.val_mul, Units.coe_prod]
  change
    ι
        (padicIntUnitOfRat p (rationalPrimeUnit x p : ℚ)
          (rationalPrimeUnit x p).ne_zero
          (padicValRat_rationalPrimeUnit x p) : ℤ_[p.1]) =
      ι
        ((rationalSignPadicUnit x p : ℤ_[p.1]) *
          ∏ q :
              ↥((rationalPrimeFactorizationSupport x p).erase p.1),
            (((padicNatUnit p q.1
                (coprime_of_mem_rationalPrimeFactorizationSupport_erase
                  x p q.2)) ^
              padicValRat q.1 (x : ℚ) : ℤ_[p.1]ˣ) : ℤ_[p.1]))
  rw [map_mul, map_prod]
  rw [hprod]
  simp only [hι_apply, padicIntUnitOfRat_coe,
    rationalSignPadicUnit_coe]
  change
    (algebraMap ℚ ℚ_[p.1]) (rationalPrimeUnit x p : ℚ) =
      (algebraMap ℚ ℚ_[p.1])
          (((x : ℚ).num.sign : ℤ) : ℚ) *
        ∏ q ∈ (rationalPrimeFactorizationSupport x p).erase p.1,
          (q : ℚ_[p.1]) ^ padicValRat q (x : ℚ)
  simpa only [map_mul, map_prod, map_zpow₀,
    map_natCast] using hQ

theorem padicIntUnitOfRat_rationalPrimeUnit_toZModPow
    (x : ℚˣ) (p : Nat.Primes) (k : ℕ) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
        (padicIntUnitOfRat p (rationalPrimeUnit x p : ℚ)
          (rationalPrimeUnit x p).ne_zero
          (padicValRat_rationalPrimeUnit x p)) =
      Units.map (PadicInt.toZModPow k).toMonoidHom
          (rationalSignPadicUnit x p) *
        ∏ q :
            ↥((rationalPrimeFactorizationSupport x p).erase p.1),
          (ZMod.unitOfCoprime q.1
              ((coprime_of_mem_rationalPrimeFactorizationSupport_erase
                x p q.2).symm.pow_right k)) ^
            padicValRat q.1 (x : ℚ) := by
  have h :=
    congrArg
      (Units.map (PadicInt.toZModPow k).toMonoidHom)
      (padicIntUnitOfRat_rationalPrimeUnit_factorization x p)
  simpa only [map_mul, map_prod, map_zpow,
    padicNatUnit_toZModPow] using h

theorem padicIntUnitOfRat_rationalPrimeUnit_mul_inverseFactors_toZModPow
    (x : ℚˣ) (p : Nat.Primes) (k : ℕ) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
          (padicIntUnitOfRat p (rationalPrimeUnit x p : ℚ)
            (rationalPrimeUnit x p).ne_zero
            (padicValRat_rationalPrimeUnit x p)) *
        ∏ q :
            ↥((rationalPrimeFactorizationSupport x p).erase p.1),
          (ZMod.unitOfCoprime q.1
              ((coprime_of_mem_rationalPrimeFactorizationSupport_erase
                x p q.2).symm.pow_right k)) ^
            (-padicValRat q.1 (x : ℚ)) =
      Units.map (PadicInt.toZModPow k).toMonoidHom
        (rationalSignPadicUnit x p) := by
  rw [padicIntUnitOfRat_rationalPrimeUnit_toZModPow]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  simp

theorem
    padicIntUnitOfRat_rationalPrimeUnit_mul_primeSupportInverseFactors_toZModPow
    (x : ℚˣ) (p : Nat.Primes) (k : ℕ) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
          (padicIntUnitOfRat p (rationalPrimeUnit x p : ℚ)
            (rationalPrimeUnit x p).ne_zero
            (padicValRat_rationalPrimeUnit x p)) *
        ∏ q :
            ↥((rationalPrimeFactorizationPrimeSupport x p).erase p),
          (ZMod.unitOfCoprime q.1.1
              ((coprime_of_mem_rationalPrimeFactorizationSupport_erase
                x p
                ((mem_rationalPrimeFactorizationPrimeSupport_erase_iff
                  x p q.1).1 q.2)).symm.pow_right k)) ^
            (-padicValRat q.1.1 (x : ℚ)) =
      Units.map (PadicInt.toZModPow k).toMonoidHom
        (rationalSignPadicUnit x p) := by
  have hprod :
      (∏ q :
          ↥((rationalPrimeFactorizationPrimeSupport x p).erase p),
        (ZMod.unitOfCoprime q.1.1
            ((coprime_of_mem_rationalPrimeFactorizationSupport_erase
              x p
              ((mem_rationalPrimeFactorizationPrimeSupport_erase_iff
                x p q.1).1 q.2)).symm.pow_right k)) ^
          (-padicValRat q.1.1 (x : ℚ))) =
        ∏ q :
            ↥((rationalPrimeFactorizationSupport x p).erase p.1),
          (ZMod.unitOfCoprime q.1
              ((coprime_of_mem_rationalPrimeFactorizationSupport_erase
                x p q.2).symm.pow_right k)) ^
            (-padicValRat q.1 (x : ℚ)) := by
    refine
      Fintype.prod_equiv
        (rationalPrimeFactorizationSupportEraseEquiv x p).symm
        _ _ ?_
    intro q
    rfl
  rw [hprod]
  exact
    padicIntUnitOfRat_rationalPrimeUnit_mul_inverseFactors_toZModPow
      x p k

theorem rationalSignPadicUnit_mul_primeUnit_toZModPow
    (x : ℚˣ) (p : Nat.Primes) (k : ℕ) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
          (rationalSignPadicUnit x p) *
        Units.map (PadicInt.toZModPow k).toMonoidHom
          (padicIntUnitOfRat p (rationalPrimeUnit x p : ℚ)
            (rationalPrimeUnit x p).ne_zero
            (padicValRat_rationalPrimeUnit x p)) =
      ∏ q :
          ↥((rationalPrimeFactorizationSupport x p).erase p.1),
        (ZMod.unitOfCoprime q.1
            ((coprime_of_mem_rationalPrimeFactorizationSupport_erase
              x p q.2).symm.pow_right k)) ^
          padicValRat q.1 (x : ℚ) := by
  rw [padicIntUnitOfRat_rationalPrimeUnit_toZModPow]
  rw [← mul_assoc, ← pow_two,
    rationalSignPadicUnit_toZModPow_sq, one_mul]

theorem padicIntUnitOfRat_rationalPrimeUnit_toZModPow_inv_mul
    (x : ℚˣ) (p : Nat.Primes) (k : ℕ) :
    (Units.map (PadicInt.toZModPow k).toMonoidHom
        (padicIntUnitOfRat p (rationalPrimeUnit x p : ℚ)
          (rationalPrimeUnit x p).ne_zero
          (padicValRat_rationalPrimeUnit x p)))⁻¹ *
      (Units.map (PadicInt.toZModPow k).toMonoidHom
          (rationalSignPadicUnit x p) *
        ∏ q :
            ↥((rationalPrimeFactorizationSupport x p).erase p.1),
          (ZMod.unitOfCoprime q.1
              ((coprime_of_mem_rationalPrimeFactorizationSupport_erase
                x p q.2).symm.pow_right k)) ^
            padicValRat q.1 (x : ℚ)) =
      1 := by
  rw [← padicIntUnitOfRat_rationalPrimeUnit_toZModPow]
  simp

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.LubinTate.Padic.CompletedChangedStandardFrobenius
section
noncomputable section

namespace LubinTate

open scoped ValuativeRel

open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

private theorem inverseResidueActionOnEmbedding
    {F L : Type*} [Field F] [Field L] (j : F →+* L)
    (s : L ≃+* L) (φ ψ : F ≃+* F) (p : ℕ)
    (hφ : ∀ x, j (φ x) = s.symm (j x))
    (hs : ∀ y, s y = y ^ p) (hψ : ∀ x, ψ x = x ^ p) (a : F) :
    φ a = ψ.symm a := by
  apply j.injective
  rw [hφ]
  apply s.symm_apply_eq.2
  rw [hs, ← map_pow, ← hψ, ψ.apply_symm_apply]

private theorem inverseActionDeterminedByResidue
    {G k F L : Type*} [Group G] [Field k] [Field F] [Algebra k F] [Field L]
    (res : G →* (F ≃ₐ[k] F)) (hi : Function.Injective res)
    (a b : G) (ψ : F ≃ₐ[k] F) (hb : res b = ψ)
    (j : F →+* L) (s : L ≃+* L) (p : ℕ)
    (ha : ∀ x, j (res a x) = s.symm (j x))
    (hs : ∀ x, s x = x ^ p) (hf : ∀ x, ψ x = x ^ p) : a = b⁻¹ := by
  apply hi
  rw [map_inv, hb]
  apply AlgEquiv.ext
  intro x
  exact inverseResidueActionOnEmbedding j s (res a).toRingEquiv ψ.toRingEquiv p ha hs hf x

theorem
    padicCompletedChangedUniformizerRelativeArtinCandidate_eq_inverseArithmeticFrobenius
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let D := padicCompletedChangedUniformizerFixedField p u n
    let M := padicCompletedStandardChangedCompositum p u n
    ∀ [_hunram : IsNonarchimedeanLocalField.IsUnramifiedValuedExtension D M],
    padicCompletedChangedUniformizerRelativeArtinCandidate p u n =
      (arithmeticFrobeniusOfUnramifiedValuation D M)⁻¹ := by
  intro D M hunram
  apply inverseActionDeterminedByResidue
    (galoisGroupResidueAlgEquivHomOfIsIntegralClosure D M)
    (galoisGroupResidueAlgEquivHomOfIsIntegralClosure_injective_of_unramifiedValuation D M)
    _ _ (residueExtensionArithmeticFrobeniusOfValuationExtension D M)
    _ (padicCompletedStandardChangedCompositumResidueEmbedding p u n)
    (IsLocalRing.ResidueField.mapEquiv
      (padicCompletedUnitFrobeniusIntegerEquiv p n u⁻¹)) p
  · exact padicCompletedStandardChangedCompositumResidueEmbedding_artinCandidate p u n
  · exact padicCompletedUnitFrobeniusIntegerEquiv_residue_apply_eq_pow p n u⁻¹
  · exact padicCompletedStandardChangedCompositum_residueArithmeticFrobenius_apply p u n
  · exact galoisGroupResidueAlgEquivOfIsIntegralClosure_arithmeticFrobenius D M

end LubinTate

end
end


-- ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdelePowerLocalUnitSubgroup
section
open scoped NumberField Classical NNReal IsMulCommutative
open NumberField IsDedekindDomain
open KummerTheory

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type*} [Field K] [NumberField K]

def idelePowerLocalUnitSubgroup
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (IdeleGroup K) :=
  (⨅ w : InfinitePlace K,
      ((powMonoidHom (n : ℕ) :
        w.Completionˣ →* w.Completionˣ).range).comap
        (IdeleGroup.infiniteComponent w)) ⊓
    (⨅ v : HeightOneSpectrum (𝓞 K),
      ⨅ (_ : v ∈ S),
        (powMonoidHom (n : ℕ) :
          (v.adicCompletion K)ˣ →*
            (v.adicCompletion K)ˣ).range.comap
          (IdeleGroup.finiteComponent v)) ⊓
    (⨅ v : HeightOneSpectrum (𝓞 K),
      ⨅ (_ : v ∉ S ∪ T),
        (v.adicCompletionIntegers K).units.comap
          (IdeleGroup.finiteComponent v))

theorem mem_idelePowerLocalUnitSubgroup_iff
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (a : IdeleGroup K) :
    a ∈ idelePowerLocalUnitSubgroup (K := K) n S T ↔
      (∀ w : InfinitePlace K,
        IdeleGroup.infiniteComponent w a ∈
          (powMonoidHom (n : ℕ) :
            w.Completionˣ →* w.Completionˣ).range) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), v ∈ S →
        IdeleGroup.finiteComponent v a ∈
          (powMonoidHom (n : ℕ) :
            (v.adicCompletion K)ˣ →*
              (v.adicCompletion K)ˣ).range) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), v ∉ S ∪ T →
        IdeleGroup.finiteComponent v a ∈
          (v.adicCompletionIntegers K).units) := by
  simp only [idelePowerLocalUnitSubgroup, Subgroup.mem_inf,
    Subgroup.mem_iInf, Subgroup.mem_comap, and_assoc]

def principalIdelePowerLocalUnitSubgroup
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup Kˣ :=
  (idelePowerLocalUnitSubgroup (K := K) n S T).comap
    (IdeleGroup.principalIdele K)

def sUnitNthPowersInField
    (n : ℕ+)
    (U : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup Kˣ :=
  ((powMonoidHom (n : ℕ) :
      SUnitGroup (K := K) U →*
        SUnitGroup (K := K) U).range).map
    (SUnitGroup (K := K) U).subtype

theorem mem_sUnitNthPowersInField_iff
    (n : ℕ+)
    (U : Finset (HeightOneSpectrum (𝓞 K)))
    (x : Kˣ) :
    x ∈ sUnitNthPowersInField (K := K) n U ↔
      x ∈ SUnitGroup (K := K) U ∧
        x ∈ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.property, ?_⟩
    obtain ⟨z, hz⟩ :=
      (MonoidHom.mem_range
        (G := SUnitGroup (K := K) U)).mp hy
    rw [powMonoidHom_apply] at hz
    subst y
    exact
      (MonoidHom.mem_range
        (G := Kˣ)).mpr ⟨(z : Kˣ), by
          rw [powMonoidHom_apply]
          rfl⟩
  · rintro ⟨hxU, hxPow⟩
    obtain ⟨z, hz⟩ :=
      (MonoidHom.mem_range
        (G := Kˣ)).mp hxPow
    rw [powMonoidHom_apply] at hz
    subst x
    have hzU : z ∈ SUnitGroup (K := K) U :=
      mem_sUnitGroup_of_pow_mem (K := K) U n z hxU
    let zU : SUnitGroup (K := K) U := ⟨z, hzU⟩
    refine ⟨zU ^ (n : ℕ), ?_, ?_⟩
    · exact
        (MonoidHom.mem_range
          (G := SUnitGroup (K := K) U)).mpr
          ⟨zU, by rw [powMonoidHom_apply]⟩
    · simp [zU]

theorem sUnitNthPowersInField_le_principalIdelePowerLocalUnitSubgroup
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    sUnitNthPowersInField (K := K) n (S ∪ T) ≤
      principalIdelePowerLocalUnitSubgroup (K := K) n S T := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨x, hx⟩ :=
    (MonoidHom.mem_range
      (G := SUnitGroup (K := K) (S ∪ T))).mp hz
  rw [powMonoidHom_apply] at hx
  subst z
  rw [principalIdelePowerLocalUnitSubgroup,
    Subgroup.mem_comap,
    mem_idelePowerLocalUnitSubgroup_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro w
    apply
      (MonoidHom.mem_range
        (G := w.Completionˣ)).mpr
    refine
      ⟨IdeleGroup.infiniteComponent w
        (IdeleGroup.principalIdele K (x : Kˣ)), ?_⟩
    simp only [powMonoidHom_apply, map_pow]
    have hxcoe :
        (SUnitGroup (K := K) (S ∪ T)).subtype x = (x : Kˣ) :=
      rfl
    rw [hxcoe]
  · intro v _
    apply
      (MonoidHom.mem_range
        (G := (v.adicCompletion K)ˣ)).mpr
    refine
      ⟨IdeleGroup.finiteComponent v
        (IdeleGroup.principalIdele K (x : Kˣ)), ?_⟩
    simp only [powMonoidHom_apply, map_pow]
    have hxcoe :
        (SUnitGroup (K := K) (S ∪ T)).subtype x = (x : Kˣ) :=
      rfl
    rw [hxcoe]
  · intro v hv
    have hxUnit :
        v.valuation K ((x : Kˣ) : K) = 1 :=
      (mem_SUnitGroup_iff (K := K) (S ∪ T) x).mp x.2 v hv
    rw [HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
    rw [IdeleGroup.finiteComponent_principalIdele,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    have hxcoe :
        (SUnitGroup (K := K) (S ∪ T)).subtype x = (x : Kˣ) :=
      rfl
    rw [map_pow, hxcoe]
    change
      v.valuation K (((x : Kˣ) : K) ^ (n : ℕ)) = 1
    rw [map_pow, hxUnit, one_pow]

theorem principalIdelePowerLocalUnitSubgroup_le_sUnitGroup
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    principalIdelePowerLocalUnitSubgroup (K := K) n S T ≤
      SUnitGroup (K := K) (S ∪ T) := by
  intro y hy
  rw [mem_SUnitGroup_iff]
  intro v hv
  have hAway :=
    ((mem_idelePowerLocalUnitSubgroup_iff
      (K := K) n S T
      (IdeleGroup.principalIdele K y)).mp hy).2.2 v hv
  rw [HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
    at hAway
  rw [IdeleGroup.finiteComponent_principalIdele,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hAway
  exact hAway

end GlobalClassFieldTheory.ClassFieldAxiom
end
end


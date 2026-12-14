import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book066LocalField
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book067LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book068AlgebraicNumberTheory

-- ValuedFieldTheory.LocalField.Analytic.PrincipalUnitExpLogEquiv
section
noncomputable section

universe u

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

variable {K : Type u} [Field K]

noncomputable def chosenExpLogContinuousMulEquiv
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    (n : ℕ)
    (hlevel :
      (LocalField.ramificationIndexOfWithZeroValuation v : ℚ) /
          (((LocalField.ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Multiplicative
      ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (completeDVFOfWithZeroValuation v).valuationSubring) ≃ₜ*
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v) n := by
  let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  let LF : LocalField.{u, 0} K := LocalField.ofWithZeroValuation v
  let hnormalized :=
    WithZeroValuation.exists_valuationSubring_valuation_eq_exp_neg_one_of_surjective
      v hv
  let π : (completeDVFOfWithZeroValuation v).valuationSubring :=
    Classical.choose hnormalized
  have hπval : v (π : K) = WithZero.exp (-1 : ℤ) :=
    Classical.choose_spec hnormalized
  let hπ : v.IsUniformizer (π : K) :=
    WithZeroValuation.isUniformizer_of_valuation_eq_exp_neg_one
      v (π : K) hπval
  let p : ℕ := LF.residueCharacteristic
  let e : ℕ := LocalField.ramificationIndexOfWithZeroValuation v
  haveI : Finite F.residueField := by
    change Finite (IsLocalRing.ResidueField v.valuationSubring)
    infer_instance
  letI : Fact p.Prime := by
    dsimp [p, LF]
    infer_instance
  have hlevel' : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ) := by
    simpa [e, p, LF] using hlevel
  have hpden : (0 : ℚ) < (p : ℚ) - 1 := by
    have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
    exact sub_pos.mpr (by exact_mod_cast hp)
  have hepos : (0 : ℚ) < (e : ℚ) := by
    exact_mod_cast LocalField.ramificationIndexOfWithZeroValuation_pos v
  have hnpos : 0 < n := by
    have hnq : (0 : ℚ) < (n : ℚ) :=
      lt_trans (div_pos hepos hpden) hlevel'
    exact_mod_cast hnq
  have hn : 1 ≤ n := hnpos
  let hnKexp : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0) :=
    fun m => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  let hnKlog : ∀ m : ℕ, (((m + 1 : ℕ) : K) ≠ 0) :=
    fun m => Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  let hnvalExp : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))) := by
    intro m
    simpa [e, p, LF] using
      LocalField.valuation_natCast_factorial_eq_exp_neg_ramificationIndex_mul_padicValNat
        v m
  let hnvalLog : ∀ m : ℕ,
      v (((m + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (m + 1) : ℤ))) := by
    intro m
    simpa [e, p, LF] using
      LocalField.valuation_natCast_succ_eq_exp_neg_ramificationIndex_mul_padicValNat
        v m
  have hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K :=
    WithZeroValuationTopology.completeSpace_ofWithZeroValuation v
  have hlevelR : (e : ℝ) / ((p : ℝ) - 1) < (n : ℝ) := by
    exact_mod_cast hlevel'
  have hthreshold_of_mem :
      ∀ (a : F.valuationSubring), a ∈ F.maximalIdeal ^ n →
        ∀ hx : (a : K) ≠ 0,
          (e : ℝ) / ((p : ℝ) - 1) <
            ((ofWithZeroValuation v).val (Units.mk0 (a : K) hx) : ℝ) := by
    intro a ha hx
    have hge :
        (n : ℤ) ≤
          (ofWithZeroValuation v).val (Units.mk0 (a : K) hx) := by
      simpa [F] using
        ofWithZeroValuation_val_ge_of_mem_maximalIdeal_pow
          (v := v) (π := π) hπ hπval n a ha hx
    exact lt_of_lt_of_le hlevelR (by exact_mod_cast hge)
  have hlog_exp :
      ∀ a : (F.maximalIdeal ^ n : Ideal F.valuationSubring),
        principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel'
          hnKlog hnvalLog hcomplete
          (principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π) hπ hπval hn hlevel'
            hnKexp hnvalExp hcomplete a) = a := by
    intro a
    apply Subtype.ext
    apply Subtype.ext
    simpa [principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled,
      principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled, F] using
      logOnePlusSeries_expSeries_sub_one_eq_self_ofWithZeroValuation_scaled_of_threshold
        (v := v) (p := p) e (((a : F.valuationSubring) : K))
        hnKexp hnvalExp hnKlog hnvalLog
        (hthreshold_of_mem (a : F.valuationSubring) a.property) hcomplete
  have hexp_log :
      ∀ u : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n,
        principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel'
          hnKexp hnvalExp hcomplete
          (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π) hπ hπval hn hlevel'
            hnKlog hnvalLog hcomplete u) = u := by
    intro u
    let a : F.valuationSubring :=
      ((u : F.valuationSubringˣ) : F.valuationSubring) - 1
    have ha : a ∈ F.maximalIdeal ^ n := by
      simpa [a] using
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.mem_iff
          (F := F) n (u : F.valuationSubringˣ)).1 u.property
    have hexact :=
      expSeries_logOnePlusSeries_eq_one_add_ofWithZeroValuation_scaled_of_threshold
        (v := v) (p := p) e (a : K) hnKlog hnvalLog hnKexp hnvalExp
        (hthreshold_of_mem a ha) hcomplete
    apply Subtype.ext
    apply Units.ext
    apply Subtype.ext
    simpa [a,
      principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled,
      principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled, F] using hexact
  exact
    principalUnitExpLogContinuousMulEquivOfExact_ofWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπval hn hlevel'
      hnKexp hnvalExp hnKlog hnvalLog hcomplete hlog_exp hexp_log

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField
end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.MixedCharacteristicStructure.IntegralLattice
section
noncomputable section

universe u v

namespace LocalFieldTheory.DiscreteValuationField
namespace LocalField

open scoped WithZero nonZeroDivisors
open Module

variable {K : Type u} [Field K]

class MixedQPadicContext (F : LocalField.{u, v} K) : Prop where

  residueCharacteristic_prime : F.residueCharacteristic.Prime

theorem mixedQPadicContext (F : LocalField.{u, v} K) :
    MixedQPadicContext F :=
  ⟨F.residueCharacteristic_prime⟩

instance mixedQPadicContextFact
    (F : LocalField.{u, v} K) [ctx : MixedQPadicContext F] :
    Fact F.residueCharacteristic.Prime :=
  ⟨ctx.residueCharacteristic_prime⟩

noncomputable instance mixedQPadicContextAlgebra
    (F : LocalField.{u, v} K) [CharZero K] [MixedQPadicContext F] :
    Algebra ℚ_[F.residueCharacteristic] K :=
  F.qpadicNumbersAlgebra

noncomputable instance mixedQPadicContextFiniteDimensional
    (F : LocalField.{u, v} K) [CharZero K] [MixedQPadicContext F] :
    FiniteDimensional ℚ_[F.residueCharacteristic] K :=
  F.finiteDimensional_over_qpadicNumbers

theorem padicDVRValuation_le_one_iff_norm_le_one
    (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    Examples.Qp.padicDVRValuation p x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  constructor
  · intro hx
    obtain ⟨z, hz⟩ :=
      IsDiscreteValuationRing.exists_lift_of_le_one
        (A := ℤ_[p]) (K := ℚ_[p]) hx
    have hzx : (z : ℚ_[p]) = x := by
      simpa using hz
    rw [← hzx]
    exact PadicInt.norm_le_one z
  · intro hx
    let z : ℤ_[p] := ⟨x, hx⟩
    have hz :
        Examples.Qp.padicDVRValuation p (z : ℚ_[p]) ≤ 1 :=
      (Examples.Qp.padicIntEquivValuationSubring p z).property
    simpa [z] using hz

theorem qpadicInt_algebraMap_mem_valuationSubring
    (F : LocalField.{u, v} K) [CharZero K]
    (z : ℤ_[F.residueCharacteristic]) :
    letI : MixedQPadicContext F := mixedQPadicContext F
    algebraMap ℚ_[F.residueCharacteristic] K (z : ℚ_[F.residueCharacteristic]) ∈
      F.toCompleteDVF.valuation.valuationSubring := by
  let p : ℕ := F.residueCharacteristic
  let : MixedQPadicContext F := mixedQPadicContext F
  let : Fact p.Prime := ⟨F.residueCharacteristic_prime⟩
  let : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  let : NontriviallyNormedField K :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
  have hcontinuous : Continuous (algebraMap ℚ_[p] K) := by
    change Continuous
      (fun x : ℚ_[p] =>
        ((F.qpadicNumbersEquivQpadicClosureSubfield x :
          F.qpadicClosureSubfield) : K))
    exact continuous_subtype_val.comp
      F.qpadicNumbersToQpadicClosureSubfield_isUniformInducing.uniformContinuous.continuous
  have hclosed : IsClosed
      {x : ℤ_[p] |
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F.toCompleteDVF
            (algebraMap ℚ_[p] K (x : ℚ_[p])) ≤ 1} := by
    have hvclosed : IsClosed
        {x : K | LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F.toCompleteDVF x ≤ 1} := by
      have hset :
          {x : K |
              LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict
                F.toCompleteDVF x ≤ 1} =
            ((Valued.v : Valuation K
              (MonoidHom.mrange
                F.toCompleteDVF.valuation.toMonoidWithZeroHom)).valuationSubring :
              Set K) := by
        ext x
        change
          LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict
                F.toCompleteDVF x ≤ 1 ↔
            (Valued.v : Valuation K
              (MonoidHom.mrange
                F.toCompleteDVF.valuation.toMonoidWithZeroHom)) x ≤ 1
        rfl
      rw [hset]
      exact Valued.isClosed_valuationSubring K
    exact hvclosed.preimage
      (hcontinuous.comp continuous_subtype_val)
  have hz' :
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F.toCompleteDVF
          (algebraMap ℚ_[p] K (z : ℚ_[p])) ≤ 1 := by
    refine PadicInt.denseRange_natCast.induction_on z hclosed ?_
    intro n
    change LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F.toCompleteDVF
        (algebraMap ℚ_[p] K ((n : ℤ_[p]) : ℚ_[p])) ≤ 1
    rw [← Subtype.coe_le_coe]
    simpa [LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_apply] using
      F.valuation_natCast_le_one n
  rw [← Subtype.coe_le_coe] at hz'
  simpa [LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_apply, p] using hz'

theorem qpadicNumbersAlgebra_mem_valuationSubring_iff
    (F : LocalField.{u, v} K) [CharZero K]
    (x : ℚ_[F.residueCharacteristic]) :
    letI : MixedQPadicContext F := mixedQPadicContext F
    algebraMap ℚ_[F.residueCharacteristic] K x ∈
        F.toCompleteDVF.valuation.valuationSubring ↔
      ‖x‖ ≤ 1 := by
  let p : ℕ := F.residueCharacteristic
  let : MixedQPadicContext F := mixedQPadicContext F
  let : Fact p.Prime := ⟨F.residueCharacteristic_prime⟩
  constructor
  · intro hx
    by_contra hxnorm
    have hnorm : 1 < ‖x‖ := lt_of_not_ge hxnorm
    have hx0 : x ≠ 0 := by
      intro hzero
      have : ¬ (1 : ℝ) < 0 := not_lt_of_ge zero_le_one
      exact this (by simpa [hzero] using hnorm)
    have hinvnorm : ‖x⁻¹‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hnorm
    let y : ℤ_[p] := ⟨x⁻¹, hinvnorm.le⟩
    have hymax : y ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
      exact hinvnorm
    rw [PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton] at hymax
    obtain ⟨c, hc⟩ := hymax
    have hcmem :
        algebraMap ℚ_[p] K (c : ℚ_[p]) ∈
          F.toCompleteDVF.valuation.valuationSubring := by
      simpa [p] using
        F.qpadicInt_algebraMap_mem_valuationSubring c
    have hcval :
        F.toCompleteDVF.valuation
            (algebraMap ℚ_[p] K (c : ℚ_[p])) ≤ 1 :=
      (F.toCompleteDVF.mem_valuationSubring_iff _).1 hcmem
    have hpval :
        F.toCompleteDVF.valuation
            (algebraMap ℚ_[p] K (p : ℚ_[p])) < 1 := by
      simpa [p] using
        F.valuation_natCast_residueCharacteristic_lt_one
    have hyfield : (y : ℚ_[p]) = (p : ℚ_[p]) * (c : ℚ_[p]) := by
      simpa [mul_comm] using congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hc
    have hyval :
        F.toCompleteDVF.valuation
            (algebraMap ℚ_[p] K (y : ℚ_[p])) < 1 := by
      rw [hyfield, map_mul, F.toCompleteDVF.valuation.map_mul]
      exact mul_lt_one_of_lt_of_le hpval hcval
    have hprod :
        F.toCompleteDVF.valuation (algebraMap ℚ_[p] K x) *
            F.toCompleteDVF.valuation
              (algebraMap ℚ_[p] K (x⁻¹)) < 1 := by
      apply Right.mul_lt_one_of_le_of_lt
      · exact (F.toCompleteDVF.mem_valuationSubring_iff _).1 hx
      · simpa [y] using hyval
    have hone_lt :
        F.toCompleteDVF.valuation
            (algebraMap ℚ_[p] K (x * x⁻¹)) < 1 := by
      simpa only [map_mul, F.toCompleteDVF.valuation.map_mul] using hprod
    rw [mul_inv_cancel₀ hx0, map_one,
      F.toCompleteDVF.valuation.map_one] at hone_lt
    exact (lt_irrefl (1 : F.toCompleteDVF.ValueGroup)) hone_lt
  · intro hx
    let z : ℤ_[p] := ⟨x, hx⟩
    simpa [z, p] using
      F.qpadicInt_algebraMap_mem_valuationSubring z

theorem qpadicDVRValuation_hasExtension
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : MixedQPadicContext F := mixedQPadicContext F
    (Examples.Qp.padicDVRValuation F.residueCharacteristic).HasExtension
      F.toCompleteDVF.valuation := by
  let p : ℕ := F.residueCharacteristic
  let : MixedQPadicContext F := mixedQPadicContext F
  refine ⟨(Valuation.isEquiv_iff_val_le_one).2 ?_⟩
  intro x
  have htarget :
      F.toCompleteDVF.valuation (algebraMap ℚ_[p] K x) ≤ 1 ↔
        ‖x‖ ≤ 1 :=
    (F.toCompleteDVF.mem_valuationSubring_iff _).symm.trans
      (by simpa [p] using
        F.qpadicNumbersAlgebra_mem_valuationSubring_iff x)
  exact
    (padicDVRValuation_le_one_iff_norm_le_one p x).trans
      htarget.symm

noncomputable instance mixedQPadicContextValuationExtension
    (F : LocalField.{u, v} K) [CharZero K] [MixedQPadicContext F] :
    (Examples.Qp.padicCompleteDVF F.residueCharacteristic).valuation.HasExtension
      F.toCompleteDVF.valuation :=
  F.qpadicDVRValuation_hasExtension

instance mixedQPadicContextValuationSubringTower
    (F : LocalField.{u, v} K) [CharZero K] [MixedQPadicContext F] :
    IsScalarTower
      (Examples.Qp.padicCompleteDVF F.residueCharacteristic).valuationSubring
      F.toCompleteDVF.valuationSubring K :=
  IsScalarTower.of_algebraMap_eq (by intro a; rfl)

theorem valuationSubring_isIntegralClosure_over_qpadicIntegers
    (F : LocalField.{u, v} K) [CharZero K] :
    let p := F.residueCharacteristic
    letI : MixedQPadicContext F := mixedQPadicContext F
    IsIntegralClosure F.toCompleteDVF.valuationSubring
      (Examples.Qp.padicCompleteDVF p).valuationSubring K := by
  let p : ℕ := F.residueCharacteristic
  let : MixedQPadicContext F := mixedQPadicContext F
  let : Algebra.IsSeparable ℚ_[p] K := by infer_instance
  exact ValuationTheory.DiscreteValuationField.ValuedExtension.target_valuationSubring_isIntegralClosure_of_finite_separable
    (Examples.Qp.padicCompleteDVF p) F.toCompleteDVF

theorem valuationSubring_moduleFinite_over_qpadicIntegers
    (F : LocalField.{u, v} K) [CharZero K] :
    let p := F.residueCharacteristic
    letI : MixedQPadicContext F := mixedQPadicContext F
    Module.Finite (Examples.Qp.padicCompleteDVF p).valuationSubring
      F.toCompleteDVF.valuationSubring := by
  let p : ℕ := F.residueCharacteristic
  let : MixedQPadicContext F := mixedQPadicContext F
  let : Algebra.IsSeparable ℚ_[p] K := by infer_instance
  exact ValuationTheory.DiscreteValuationField.ValuedExtension.moduleFinite_target_valuationSubring_of_finite_separable
    (Examples.Qp.padicCompleteDVF p) F.toCompleteDVF

theorem valuationSubring_moduleFree_over_qpadicIntegers
    (F : LocalField.{u, v} K) [CharZero K] :
    let p := F.residueCharacteristic
    letI : MixedQPadicContext F := mixedQPadicContext F
    Module.Free (Examples.Qp.padicCompleteDVF p).valuationSubring
      F.toCompleteDVF.valuationSubring := by
  let p : ℕ := F.residueCharacteristic
  let : MixedQPadicContext F := mixedQPadicContext F
  let : Algebra.IsSeparable ℚ_[p] K := by infer_instance
  let : Module.Finite
      (Examples.Qp.padicCompleteDVF p).valuationSubring
      F.toCompleteDVF.valuationSubring :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.moduleFinite_target_valuationSubring_of_finite_separable
      (Examples.Qp.padicCompleteDVF p) F.toCompleteDVF
  let : IsIntegralClosure F.toCompleteDVF.valuationSubring
      (Examples.Qp.padicCompleteDVF p).valuationSubring K :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.target_valuationSubring_isIntegralClosure_of_finite_separable
      (Examples.Qp.padicCompleteDVF p) F.toCompleteDVF
  let : IsFractionRing
      (Examples.Qp.padicCompleteDVF p).valuationSubring ℚ_[p] :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.base_valuationSubring_isFractionRing
      (K := ℚ_[p]) (Examples.Qp.padicCompleteDVF p)
  let : FaithfulSMul
      (Examples.Qp.padicCompleteDVF p).valuationSubring K :=
    FaithfulSMul.of_field_isFractionRing
      (Examples.Qp.padicCompleteDVF p).valuationSubring K ℚ_[p] K
  let : Module.IsTorsionFree
      (Examples.Qp.padicCompleteDVF p).valuationSubring K := inferInstance
  let : Module.IsTorsionFree
      (Examples.Qp.padicCompleteDVF p).valuationSubring
      F.toCompleteDVF.valuationSubring :=
    IsIntegralClosure.isTorsionFree
      (Examples.Qp.padicCompleteDVF p).valuationSubring K
  exact Module.free_of_finite_type_torsion_free'

theorem valuationSubring_finrank_over_qpadicIntegers
    (F : LocalField.{u, v} K) [CharZero K] :
    let p := F.residueCharacteristic
    letI : MixedQPadicContext F := mixedQPadicContext F
    Module.finrank (Examples.Qp.padicCompleteDVF p).valuationSubring
        F.toCompleteDVF.valuationSubring =
      Module.finrank ℚ_[p] K := by
  let p : ℕ := F.residueCharacteristic
  let : MixedQPadicContext F := mixedQPadicContext F
  let : Algebra.IsSeparable ℚ_[p] K := by infer_instance
  let : IsIntegralClosure F.toCompleteDVF.valuationSubring
      (Examples.Qp.padicCompleteDVF p).valuationSubring K :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.target_valuationSubring_isIntegralClosure_of_finite_separable
      (Examples.Qp.padicCompleteDVF p) F.toCompleteDVF
  let : IsFractionRing
      (Examples.Qp.padicCompleteDVF p).valuationSubring ℚ_[p] :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.base_valuationSubring_isFractionRing
      (K := ℚ_[p]) (Examples.Qp.padicCompleteDVF p)
  let : FaithfulSMul
      (Examples.Qp.padicCompleteDVF p).valuationSubring K :=
    FaithfulSMul.of_field_isFractionRing
      (Examples.Qp.padicCompleteDVF p).valuationSubring K ℚ_[p] K
  let : Module.IsTorsionFree
      (Examples.Qp.padicCompleteDVF p).valuationSubring K :=
    inferInstance
  exact IsIntegralClosure.rank
    (Examples.Qp.padicCompleteDVF p).valuationSubring ℚ_[p] K
      F.toCompleteDVF.valuationSubring

noncomputable def padicIntToValuationSubring
    (F : LocalField.{u, v} K) [CharZero K] :
    ℤ_[F.residueCharacteristic] →+* F.toCompleteDVF.valuationSubring := by
  let p : ℕ := F.residueCharacteristic
  letI : MixedQPadicContext F := mixedQPadicContext F
  exact
    ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom).codRestrict
      F.toCompleteDVF.valuation.valuationSubring
      (fun z => by
        exact F.qpadicInt_algebraMap_mem_valuationSubring z)

@[simp]
theorem padicIntToValuationSubring_coe
    (F : LocalField.{u, v} K) [CharZero K]
    (z : ℤ_[F.residueCharacteristic]) :
    letI : MixedQPadicContext F := mixedQPadicContext F
    ((F.padicIntToValuationSubring z : F.toCompleteDVF.valuationSubring) : K) =
      algebraMap ℚ_[F.residueCharacteristic] K
        (z : ℚ_[F.residueCharacteristic]) := by
  rfl

noncomputable abbrev padicIntValuationSubringAlgebra
    (F : LocalField.{u, v} K) [CharZero K] :
    Algebra ℤ_[F.residueCharacteristic]
      F.toCompleteDVF.valuationSubring :=
  RingHom.toAlgebra F.padicIntToValuationSubring

noncomputable abbrev padicIntFieldAlgebra
    (F : LocalField.{u, v} K) [CharZero K] :
    Algebra ℤ_[F.residueCharacteristic] K := by
  let p : ℕ := F.residueCharacteristic
  letI : MixedQPadicContext F := mixedQPadicContext F
  exact RingHom.toAlgebra
    ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom)

theorem padicIntValuationSubring_isScalarTower
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : Algebra ℤ_[F.residueCharacteristic]
        F.toCompleteDVF.valuationSubring :=
      F.padicIntValuationSubringAlgebra
    letI : Algebra ℤ_[F.residueCharacteristic] K :=
      F.padicIntFieldAlgebra
    IsScalarTower ℤ_[F.residueCharacteristic]
      F.toCompleteDVF.valuationSubring K := by
  let : Algebra ℤ_[F.residueCharacteristic]
      F.toCompleteDVF.valuationSubring :=
    F.padicIntValuationSubringAlgebra
  let : Algebra ℤ_[F.residueCharacteristic] K :=
    F.padicIntFieldAlgebra
  exact IsScalarTower.of_algebraMap_eq (by intro z; rfl)

class MixedIntegralAlgebraContext (F : LocalField.{u, v} K) : Prop where

  qpadic : MixedQPadicContext F

theorem mixedIntegralAlgebraContext (F : LocalField.{u, v} K) :
    MixedIntegralAlgebraContext F :=
  ⟨mixedQPadicContext F⟩

instance mixedIntegralAlgebraContextQPadic
    (F : LocalField.{u, v} K) [ctx : MixedIntegralAlgebraContext F] :
    MixedQPadicContext F :=
  ctx.qpadic

noncomputable instance mixedIntegralAlgebraContextValuationSubringAlgebra
    (F : LocalField.{u, v} K) [CharZero K]
    [MixedIntegralAlgebraContext F] :
    Algebra ℤ_[F.residueCharacteristic]
      F.toCompleteDVF.valuationSubring :=
  F.padicIntValuationSubringAlgebra

noncomputable instance mixedIntegralAlgebraContextFieldAlgebra
    (F : LocalField.{u, v} K) [CharZero K]
    [MixedIntegralAlgebraContext F] :
    Algebra ℤ_[F.residueCharacteristic] K :=
  F.padicIntFieldAlgebra

instance mixedIntegralAlgebraContextQPadicTower
    (F : LocalField.{u, v} K) [CharZero K]
    [MixedIntegralAlgebraContext F] :
    IsScalarTower ℤ_[F.residueCharacteristic]
      ℚ_[F.residueCharacteristic] K :=
  IsScalarTower.of_algebraMap_eq (by intro z; rfl)

instance mixedIntegralAlgebraContextValuationSubringTower
    (F : LocalField.{u, v} K) [CharZero K]
    [MixedIntegralAlgebraContext F] :
    IsScalarTower ℤ_[F.residueCharacteristic]
      F.toCompleteDVF.valuationSubring K :=
  F.padicIntValuationSubring_isScalarTower

theorem valuationSubring_isIntegralClosure_over_padicInt
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : MixedIntegralAlgebraContext F :=
      mixedIntegralAlgebraContext F
    IsIntegralClosure F.toCompleteDVF.valuationSubring
      ℤ_[F.residueCharacteristic] K := by
  let p : ℕ := F.residueCharacteristic
  let : MixedIntegralAlgebraContext F :=
    mixedIntegralAlgebraContext F
  let : Algebra.IsSeparable ℚ_[p] K := by infer_instance
  let hclosure : IsIntegralClosure F.toCompleteDVF.valuationSubring
      (Examples.Qp.padicCompleteDVF p).valuationSubring K :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.target_valuationSubring_isIntegralClosure_of_finite_separable
      (Examples.Qp.padicCompleteDVF p) F.toCompleteDVF
  let e : ℤ_[p] ≃+* (Examples.Qp.padicCompleteDVF p).valuationSubring :=
    Examples.Qp.padicIntEquivValuationSubring p
  have hcompat :
      (algebraMap (Examples.Qp.padicCompleteDVF p).valuationSubring K).comp
          e.toRingHom =
        algebraMap ℤ_[p] K := by
    ext z
    rfl
  refine
    { algebraMap_injective := by
        intro a b hab
        exact Subtype.ext hab
      isIntegral_iff := ?_ }
  intro x
  exact (e.isIntegral_iff hcompat x).trans hclosure.isIntegral_iff

theorem mixed_valuationSubring_moduleFinite
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : MixedIntegralAlgebraContext F :=
      mixedIntegralAlgebraContext F
    Module.Finite ℤ_[F.residueCharacteristic]
      F.toCompleteDVF.valuationSubring := by
  let p : ℕ := F.residueCharacteristic
  let : MixedIntegralAlgebraContext F :=
    mixedIntegralAlgebraContext F
  let : IsIntegralClosure F.toCompleteDVF.valuationSubring ℤ_[p] K :=
    F.valuationSubring_isIntegralClosure_over_padicInt
  exact IsIntegralClosure.finite ℤ_[p] ℚ_[p] K
    F.toCompleteDVF.valuationSubring

theorem mixed_valuationSubring_moduleFree
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : MixedIntegralAlgebraContext F :=
      mixedIntegralAlgebraContext F
    Module.Free ℤ_[F.residueCharacteristic]
      F.toCompleteDVF.valuationSubring := by
  let p : ℕ := F.residueCharacteristic
  let : MixedIntegralAlgebraContext F :=
    mixedIntegralAlgebraContext F
  let : IsIntegralClosure F.toCompleteDVF.valuationSubring ℤ_[p] K :=
    F.valuationSubring_isIntegralClosure_over_padicInt
  let : FaithfulSMul ℤ_[p] K :=
    FaithfulSMul.of_field_isFractionRing ℤ_[p] K ℚ_[p] K
  let : Module.IsTorsionFree ℤ_[p] K := inferInstance
  exact IsIntegralClosure.module_free
    ℤ_[p] ℚ_[p] K F.toCompleteDVF.valuationSubring

theorem mixed_valuationSubring_finrank
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : MixedIntegralAlgebraContext F :=
      mixedIntegralAlgebraContext F
    Module.finrank ℤ_[F.residueCharacteristic]
        F.toCompleteDVF.valuationSubring =
      Module.finrank ℚ_[F.residueCharacteristic] K := by
  let p : ℕ := F.residueCharacteristic
  let : MixedIntegralAlgebraContext F :=
    mixedIntegralAlgebraContext F
  let : IsIntegralClosure F.toCompleteDVF.valuationSubring ℤ_[p] K :=
    F.valuationSubring_isIntegralClosure_over_padicInt
  let : FaithfulSMul ℤ_[p] K :=
    FaithfulSMul.of_field_isFractionRing ℤ_[p] K ℚ_[p] K
  let : Module.IsTorsionFree ℤ_[p] K := inferInstance
  exact IsIntegralClosure.rank
    ℤ_[p] ℚ_[p] K F.toCompleteDVF.valuationSubring

class MixedIntegralLatticeContext (F : LocalField.{u, v} K) : Prop where

  integralAlgebra : MixedIntegralAlgebraContext F

theorem mixedIntegralLatticeContext (F : LocalField.{u, v} K) :
    MixedIntegralLatticeContext F :=
  ⟨mixedIntegralAlgebraContext F⟩

instance mixedIntegralLatticeContextAlgebra
    (F : LocalField.{u, v} K) [ctx : MixedIntegralLatticeContext F] :
    MixedIntegralAlgebraContext F :=
  ctx.integralAlgebra

noncomputable instance mixedIntegralLatticeContextModuleFinite
    (F : LocalField.{u, v} K) [CharZero K]
    [MixedIntegralLatticeContext F] :
    Module.Finite ℤ_[F.residueCharacteristic]
      F.toCompleteDVF.valuationSubring :=
  F.mixed_valuationSubring_moduleFinite

noncomputable instance mixedIntegralLatticeContextModuleFree
    (F : LocalField.{u, v} K) [CharZero K]
    [MixedIntegralLatticeContext F] :
    Module.Free ℤ_[F.residueCharacteristic]
      F.toCompleteDVF.valuationSubring :=
  F.mixed_valuationSubring_moduleFree

noncomputable def mixed_integralBasis
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : MixedIntegralLatticeContext F :=
      mixedIntegralLatticeContext F
    Basis (Fin (Module.finrank ℚ_[F.residueCharacteristic] K))
      ℤ_[F.residueCharacteristic] F.toCompleteDVF.valuationSubring := by
  let p : ℕ := F.residueCharacteristic
  letI : MixedIntegralLatticeContext F :=
    mixedIntegralLatticeContext F
  exact Module.finBasisOfFinrankEq ℤ_[p] F.toCompleteDVF.valuationSubring
    F.mixed_valuationSubring_finrank

noncomputable def mixed_valuationSubringLinearEquivPi
    (F : LocalField.{u, v} K) [CharZero K] :
    letI : MixedIntegralLatticeContext F :=
      mixedIntegralLatticeContext F
    F.toCompleteDVF.valuationSubring ≃ₗ[ℤ_[F.residueCharacteristic]]
      (Fin (Module.finrank ℚ_[F.residueCharacteristic] K) →
        ℤ_[F.residueCharacteristic]) := by
  let p : ℕ := F.residueCharacteristic
  letI : MixedIntegralLatticeContext F :=
    mixedIntegralLatticeContext F
  exact F.mixed_integralBasis.equivFun

theorem mixed_maximalIdealPow_moduleFinite
    (F : LocalField.{u, v} K) [CharZero K] (n : ℕ) :
    letI : MixedIntegralLatticeContext F :=
      mixedIntegralLatticeContext F
    Module.Finite ℤ_[F.residueCharacteristic]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) := by
  let p : ℕ := F.residueCharacteristic
  let : MixedIntegralLatticeContext F :=
    mixedIntegralLatticeContext F
  exact Module.Finite.of_injective
    (((F.toCompleteDVF.maximalIdeal ^ n :
      Ideal F.toCompleteDVF.valuationSubring).subtype).restrictScalars ℤ_[p])
    Subtype.val_injective

theorem mixed_maximalIdealPow_moduleFree
    (F : LocalField.{u, v} K) [CharZero K] (n : ℕ) :
    letI : MixedIntegralLatticeContext F :=
      mixedIntegralLatticeContext F
    Module.Free ℤ_[F.residueCharacteristic]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) := by
  let p : ℕ := F.residueCharacteristic
  let : MixedIntegralLatticeContext F :=
    mixedIntegralLatticeContext F
  let : Module.Finite ℤ_[p]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) :=
    F.mixed_maximalIdealPow_moduleFinite n
  let : Module.IsTorsionFree ℤ_[p] F.toCompleteDVF.valuationSubring :=
    inferInstance
  let : Module.IsTorsionFree ℤ_[p]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) := by
    refine Module.IsTorsionFree.of_smul_eq_zero ?_
    intro r x hrx
    have hrx' : r • (x : F.toCompleteDVF.valuationSubring) = 0 := by
      simpa using congrArg Subtype.val hrx
    rcases (smul_eq_zero.mp hrx') with hr | hx
    · exact Or.inl hr
    · exact Or.inr (Subtype.ext hx)
  exact Module.free_of_finite_type_torsion_free'

class MixedMaximalIdealPowContext
    (F : LocalField.{u, v} K) [CharZero K] (n : ℕ)
    [MixedIntegralLatticeContext F] : Prop where

  moduleFinite : Module.Finite ℤ_[F.residueCharacteristic]
    ((F.toCompleteDVF.maximalIdeal ^ n :
      Ideal F.toCompleteDVF.valuationSubring))

  moduleFree : Module.Free ℤ_[F.residueCharacteristic]
    ((F.toCompleteDVF.maximalIdeal ^ n :
      Ideal F.toCompleteDVF.valuationSubring))

theorem mixedMaximalIdealPowContext
    (F : LocalField.{u, v} K) [CharZero K] (n : ℕ) :
    letI : MixedIntegralLatticeContext F :=
      mixedIntegralLatticeContext F
    MixedMaximalIdealPowContext F n := by
  let : MixedIntegralLatticeContext F :=
    mixedIntegralLatticeContext F
  exact
    ⟨F.mixed_maximalIdealPow_moduleFinite n,
      F.mixed_maximalIdealPow_moduleFree n⟩

noncomputable instance mixedMaximalIdealPowContextModuleFinite
    (F : LocalField.{u, v} K) [CharZero K] (n : ℕ)
    [MixedIntegralLatticeContext F]
    [ctx : MixedMaximalIdealPowContext F n] :
    Module.Finite ℤ_[F.residueCharacteristic]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) :=
  ctx.moduleFinite

noncomputable instance mixedMaximalIdealPowContextModuleFree
    (F : LocalField.{u, v} K) [CharZero K] (n : ℕ)
    [MixedIntegralLatticeContext F]
    [ctx : MixedMaximalIdealPowContext F n] :
    Module.Free ℤ_[F.residueCharacteristic]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) :=
  ctx.moduleFree

theorem mixed_maximalIdealPow_finrank
    (F : LocalField.{u, v} K) [CharZero K] (n : ℕ) :
    letI : MixedIntegralLatticeContext F :=
      mixedIntegralLatticeContext F
    letI : MixedMaximalIdealPowContext F n :=
      mixedMaximalIdealPowContext F n
    Module.finrank ℤ_[F.residueCharacteristic]
        ((F.toCompleteDVF.maximalIdeal ^ n :
          Ideal F.toCompleteDVF.valuationSubring)) =
      Module.finrank ℚ_[F.residueCharacteristic] K := by
  let p : ℕ := F.residueCharacteristic
  let : MixedIntegralLatticeContext F :=
    mixedIntegralLatticeContext F
  let : MixedMaximalIdealPowContext F n :=
    mixedMaximalIdealPowContext F n
  calc
    Module.finrank ℤ_[p]
        ((F.toCompleteDVF.maximalIdeal ^ n :
          Ideal F.toCompleteDVF.valuationSubring)) =
        Module.finrank ℤ_[p] F.toCompleteDVF.valuationSubring := by
          exact Ideal.finrank_eq_finrank
            F.mixed_integralBasis
            (F.toCompleteDVF.maximalIdeal ^ n)
            (pow_ne_zero n F.toCompleteDVF.maximalIdeal_ne_bot)
    _ = Module.finrank ℚ_[p] K :=
      F.mixed_valuationSubring_finrank

noncomputable def mixed_maximalIdealPowLinearEquivPi
    (F : LocalField.{u, v} K) [CharZero K] (n : ℕ) :
    letI : MixedIntegralLatticeContext F :=
      mixedIntegralLatticeContext F
    letI : MixedMaximalIdealPowContext F n :=
      mixedMaximalIdealPowContext F n
    ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring))
      ≃ₗ[ℤ_[F.residueCharacteristic]]
        (Fin (Module.finrank ℚ_[F.residueCharacteristic] K) →
          ℤ_[F.residueCharacteristic]) := by
  let p : ℕ := F.residueCharacteristic
  letI : MixedIntegralLatticeContext F :=
    mixedIntegralLatticeContext F
  letI : MixedMaximalIdealPowContext F n :=
    mixedMaximalIdealPowContext F n
  exact
    (Module.finBasisOfFinrankEq ℤ_[p]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring))
      (F.mixed_maximalIdealPow_finrank n)).equivFun

def higherPrincipalUnitToFirst
    (F : LocalField.{u, v} K) {r : ℕ} (hr : 1 ≤ r) :
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r →*
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1 where
  toFun x := ⟨(x : F.toCompleteDVF.valuationSubringˣ),
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.antitone F.toCompleteDVF hr x.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem higherPrincipalUnitToFirst_injective
    (F : LocalField.{u, v} K) {r : ℕ} (hr : 1 ≤ r) :
    Function.Injective (F.higherPrincipalUnitToFirst hr) := by
  intro x y hxy
  apply Subtype.ext
  exact congrArg
    (fun z : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1 =>
      (z : F.toCompleteDVF.valuationSubringˣ)) hxy

def higherPrincipalUnitAddToFirst
    (F : LocalField.{u, v} K) {r : ℕ} (hr : 1 ≤ r) :
    Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r) →+
      Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1) :=
  MonoidHom.toAdditive (F.higherPrincipalUnitToFirst hr)

theorem higherPrincipalUnitAddToFirst_injective
    (F : LocalField.{u, v} K) {r : ℕ} (hr : 1 ≤ r) :
    Function.Injective (F.higherPrincipalUnitAddToFirst hr) := by
  intro x y hxy
  apply Additive.toMul.injective
  exact F.higherPrincipalUnitToFirst_injective hr
    (congrArg Additive.toMul hxy)

noncomputable abbrev higherPrincipalUnitPadicSMul
    (F : LocalField.{u, v} K) {r : ℕ} (hr : 1 ≤ r) :
    SMul ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r)) where
  smul a x := by
    let x1 : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1 :=
      F.higherPrincipalUnitToFirst hr (Additive.toMul x)
    let y1 : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1 :=
      Additive.toMul (a • Additive.ofMul x1)
    exact Additive.ofMul ⟨(y1 : F.toCompleteDVF.valuationSubringˣ),
      CompleteDVF.higherPrincipalUnitGroup.principalUnitPadic_smul_mem_higher
        F hr a x1 (by simp [x1, higherPrincipalUnitToFirst])⟩

@[simp]
theorem higherPrincipalUnitAddToFirst_smul
    (F : LocalField.{u, v} K) {r : ℕ} (hr : 1 ≤ r)
    (a : ℤ_[F.residueCharacteristic])
    (x : Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r)) :
    letI : SMul ℤ_[F.residueCharacteristic]
        (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r)) :=
      F.higherPrincipalUnitPadicSMul hr
    F.higherPrincipalUnitAddToFirst hr (a • x) =
      a • F.higherPrincipalUnitAddToFirst hr x := by
  rfl

noncomputable abbrev higherPrincipalUnitPadicModule
    (F : LocalField.{u, v} K) {r : ℕ} (hr : 1 ≤ r) :
    Module ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r)) := by
  letI : SMul ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r)) :=
    F.higherPrincipalUnitPadicSMul hr
  exact Module.ofMinimalAxioms
    (fun a x y => by
      apply F.higherPrincipalUnitAddToFirst_injective hr
      simp only [map_add, F.higherPrincipalUnitAddToFirst_smul]
      exact smul_add a
        (F.higherPrincipalUnitAddToFirst hr x :
          Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1))
        (F.higherPrincipalUnitAddToFirst hr y :
          Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1)))
    (fun a b x => by
      apply F.higherPrincipalUnitAddToFirst_injective hr
      simp only [map_add, F.higherPrincipalUnitAddToFirst_smul]
      exact add_smul a b
        (F.higherPrincipalUnitAddToFirst hr x :
          Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1)))
    (fun a b x => by
      apply F.higherPrincipalUnitAddToFirst_injective hr
      simp only [F.higherPrincipalUnitAddToFirst_smul, mul_smul])
    (fun x => by
      apply F.higherPrincipalUnitAddToFirst_injective hr
      simp only [F.higherPrincipalUnitAddToFirst_smul, one_smul])

theorem higherPrincipalUnitPadic_natCast_smul
    (F : LocalField.{u, v} K) {r : ℕ} (hr : 1 ≤ r)
    (m : ℕ) (x : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r) :
    letI : Module ℤ_[F.residueCharacteristic]
        (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r)) :=
      F.higherPrincipalUnitPadicModule hr
    (m : ℤ_[F.residueCharacteristic]) • Additive.ofMul x =
      Additive.ofMul (x ^ m) := by
  let : Module ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r)) :=
    F.higherPrincipalUnitPadicModule hr
  apply F.higherPrincipalUnitAddToFirst_injective hr
  rw [F.higherPrincipalUnitAddToFirst_smul]
  exact
    CompleteDVF.higherPrincipalUnitGroup.principalUnitPadic_natCast_smul
      F m (F.higherPrincipalUnitToFirst hr x)

noncomputable def higherPrincipalUnitLinearToFirst
    (F : LocalField.{u, v} K) {r : ℕ} (hr : 1 ≤ r) :
    letI : Module ℤ_[F.residueCharacteristic]
        (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r)) :=
      F.higherPrincipalUnitPadicModule hr
    Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r) →ₗ[
        ℤ_[F.residueCharacteristic]]
      Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1) := by
  letI : Module ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r)) :=
    F.higherPrincipalUnitPadicModule hr
  exact
    { F.higherPrincipalUnitAddToFirst hr with
      map_smul' := fun a x => F.higherPrincipalUnitAddToFirst_smul hr a x }

noncomputable def higherPrincipalUnitPadicSubmodule
    (F : LocalField.{u, v} K) {r : ℕ} (hr : 1 ≤ r) :
    Submodule ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1)) := by
  refine
    { carrier :=
        {x | ((Additive.toMul x :
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1) :
          F.toCompleteDVF.valuationSubringˣ) ∈
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r}
      zero_mem' := ?proofZeromem, add_mem' := ?proofAddmem, smul_mem' := ?proofSmulmem }
  case proofZeromem =>
    change (1 : F.toCompleteDVF.valuationSubringˣ) ∈
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r
    exact Subgroup.one_mem _
  case proofAddmem =>
    intro x y hx hy
    change (((Additive.toMul x :
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1) :
          F.toCompleteDVF.valuationSubringˣ) *
      ((Additive.toMul y :
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1) :
          F.toCompleteDVF.valuationSubringˣ)) ∈
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r
    exact Subgroup.mul_mem _ hx hy
  case proofSmulmem =>
    intro a x hx
    exact 
      CompleteDVF.higherPrincipalUnitGroup.principalUnitPadic_smul_mem_higher
        F hr a (Additive.toMul x) hx

noncomputable def higherPrincipalUnitLinearEquivPadicSubmodule
    (F : LocalField.{u, v} K) {r : ℕ} (hr : 1 ≤ r) :
    letI : Module ℤ_[F.residueCharacteristic]
        (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r)) :=
      F.higherPrincipalUnitPadicModule hr
    Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r) ≃ₗ[
        ℤ_[F.residueCharacteristic]] F.higherPrincipalUnitPadicSubmodule hr := by
  letI : Module ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r)) :=
    F.higherPrincipalUnitPadicModule hr
  exact
    { toFun := fun x => ⟨F.higherPrincipalUnitAddToFirst hr x,
        (Additive.toMul x).property⟩
      invFun := fun x => Additive.ofMul
        ⟨((Additive.toMul x.1 :
          LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1) :
            F.toCompleteDVF.valuationSubringˣ), x.2⟩
      left_inv := fun x => by
        apply Additive.toMul.injective
        apply Subtype.ext
        rfl
      right_inv := fun x => by
        apply Subtype.ext
        apply Additive.toMul.injective
        apply Subtype.ext
        rfl
      map_add' := fun x y => by
        apply Subtype.ext
        exact map_add (F.higherPrincipalUnitAddToFirst hr) x y
      map_smul' := fun a x => by
        apply Subtype.ext
        exact F.higherPrincipalUnitAddToFirst_smul hr a x }

noncomputable def principalUnitQuotientProjectionLinear
    (F : LocalField.{u, v} K) (n : ℕ) :
    Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1) →ₗ[
        ℤ_[F.residueCharacteristic]]
      CompleteDVF.higherPrincipalUnitGroup.DiscretePrincipalUnitQuotient
        F.toCompleteDVF n :=
  (CompleteDVF.higherPrincipalUnitGroup.adicPrincipalUnitsCoordinateLinear
    F n).comp
    (CompleteDVF.higherPrincipalUnitGroup.AdicPrincipalUnits.linearEquivUnderlying
      F).symm.toLinearMap

noncomputable def principalUnitSuccPadicSubmodule
    (F : LocalField.{u, v} K) (n : ℕ) :
    Submodule ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1)) :=
  F.higherPrincipalUnitPadicSubmodule
    (Nat.succ_le_succ (Nat.zero_le n))

theorem principalUnitQuotientProjectionLinear_ker
    (F : LocalField.{u, v} K) (n : ℕ) :
    LinearMap.ker (F.principalUnitQuotientProjectionLinear n) =
      F.principalUnitSuccPadicSubmodule n := by
  let hn : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  change LinearMap.ker (F.principalUnitQuotientProjectionLinear n) =
    F.higherPrincipalUnitPadicSubmodule hn
  ext x
  rw [LinearMap.mem_ker]
  change (F.principalUnitQuotientProjectionLinear n) x = 0 ↔
    ((Additive.toMul x : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1) :
      F.toCompleteDVF.valuationSubringˣ) ∈
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) (n + 1)
  constructor
  · intro hx
    have hxq :
        (QuotientGroup.mk (Additive.toMul x) :
          CompleteDVF.higherPrincipalUnitGroup.Internal.principalUnitQuotientCarrier
            F.toCompleteDVF n) = 1 := by
      have hx' := congrArg
        (CompleteDVF.higherPrincipalUnitGroup.DiscretePrincipalUnitQuotient.addEquiv
          F.toCompleteDVF n) hx
      have hxadd : Additive.ofMul
          (QuotientGroup.mk (Additive.toMul x) :
            CompleteDVF.higherPrincipalUnitGroup.Internal.principalUnitQuotientCarrier
              F.toCompleteDVF n) = 0 := by
        rw [map_zero] at hx'
        change Additive.ofMul
          (QuotientGroup.mk (Additive.toMul x) :
            CompleteDVF.higherPrincipalUnitGroup.Internal.principalUnitQuotientCarrier
              F.toCompleteDVF n) = 0 at hx'
        exact hx'
      have hxtomul := congrArg Additive.toMul hxadd
      simpa using hxtomul
    have hxmem : ((Additive.toMul x :
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1) :
          F.toCompleteDVF.valuationSubringˣ) ∈
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) (n + 1) := by
      exact (QuotientGroup.eq_one_iff
        (N := (CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)).subgroupOf
          (CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF 1))
        (Additive.toMul x)).mp hxq
    exact hxmem
  · intro hx
    apply (CompleteDVF.higherPrincipalUnitGroup.DiscretePrincipalUnitQuotient.addEquiv
      F.toCompleteDVF n).injective
    apply Additive.ofMul.injective
    apply (QuotientGroup.eq_one_iff
      (N := (CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)).subgroupOf
        (CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF 1))
      (Additive.toMul x)).mpr
    exact hx

theorem discretePrincipalUnitQuotient_moduleIsTorsion
    (F : LocalField.{u, v} K) (n : ℕ) :
    Module.IsTorsion ℤ_[F.residueCharacteristic]
      (CompleteDVF.higherPrincipalUnitGroup.DiscretePrincipalUnitQuotient
        F.toCompleteDVF n) := by
  let exponent : ℕ := F.residueCharacteristic ^
    ((CompleteDVF.higherPrincipalUnitGroup.principalUnitResidueDegree F : ℕ) * n)
  have hexponent : exponent ≠ 0 := by
    exact pow_ne_zero _ F.residueCharacteristic_prime.ne_zero
  let a : (ℤ_[F.residueCharacteristic])⁰ :=
    ⟨(exponent : ℤ_[F.residueCharacteristic]), by
      rw [mem_nonZeroDivisors_iff_ne_zero]
      exact_mod_cast hexponent⟩
  intro x
  refine ⟨a, ?_⟩
  change (exponent : ℤ_[F.residueCharacteristic]) • x = 0
  rw [Nat.cast_smul_eq_nsmul]
  exact
    CompleteDVF.higherPrincipalUnitGroup.discretePrincipalUnitQuotient_nsmul_residueCharacteristic_pow_eq_zero
      F n x

theorem discretePrincipalUnitQuotient_isPGroup
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsPGroup F.residueCharacteristic
      (Multiplicative
        (CompleteDVF.higherPrincipalUnitGroup.DiscretePrincipalUnitQuotient
          F.toCompleteDVF n)) := by
  apply IsPGroup.of_card
    (n := (CompleteDVF.higherPrincipalUnitGroup.principalUnitResidueDegree F : ℕ) * n)
  calc
    Nat.card
        (Multiplicative
          (CompleteDVF.higherPrincipalUnitGroup.DiscretePrincipalUnitQuotient
            F.toCompleteDVF n)) =
        Nat.card
          (CompleteDVF.higherPrincipalUnitGroup.DiscretePrincipalUnitQuotient
            F.toCompleteDVF n) :=
      Nat.card_congr Multiplicative.toAdd
    _ = F.residueCharacteristic ^
          ((CompleteDVF.higherPrincipalUnitGroup.principalUnitResidueDegree F : ℕ) * n) :=
      CompleteDVF.higherPrincipalUnitGroup.card_discretePrincipalUnitQuotient_eq_residueCharacteristic_pow
        F n

theorem higherPrincipalUnitPadicSubmodule_moduleFinite
    (F : LocalField.{u, v} K) {r : ℕ} (hr : 1 ≤ r)
    (hfinite : @Module.Finite ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r)) _ _
      (F.higherPrincipalUnitPadicModule hr)) :
    Module.Finite ℤ_[F.residueCharacteristic]
      (F.higherPrincipalUnitPadicSubmodule hr) := by
  let : Module ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r)) :=
    F.higherPrincipalUnitPadicModule hr
  let : Module.Finite ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r)) := hfinite
  exact Module.Finite.equiv
    (F.higherPrincipalUnitLinearEquivPadicSubmodule hr)

end LocalField
end LocalFieldTheory.DiscreteValuationField
end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.MixedCharacteristicStructure.DeepPrincipalUnits
section
noncomputable section

universe u v

namespace LocalFieldTheory.DiscreteValuationField
namespace LocalField

open scoped WithZero nonZeroDivisors
open Module

variable {K : Type u} [Field K]

class MixedWithZeroValuationContext
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] where

  integralAlgebra :
    MixedIntegralAlgebraContext (ofWithZeroValuation v)

  valued : Valued K (WithZero (Multiplicative ℤ))

abbrev mixedWithZeroValuationContext
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] :
    MixedWithZeroValuationContext v :=
  { integralAlgebra :=
      mixedIntegralAlgebraContext (ofWithZeroValuation v)
    valued := Valued.mk' v }

instance mixedWithZeroValuationContextIntegralAlgebra
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    [ctx : MixedWithZeroValuationContext v] :
    MixedIntegralAlgebraContext (ofWithZeroValuation v) :=
  ctx.integralAlgebra

theorem continuous_qpadicNumbersAlgebra_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Continuous (algebraMap ℚ_[F.residueCharacteristic] K) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let p : ℕ := F.residueCharacteristic
  let direct : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let restricted : Valued K F.mrangeValueGroup :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  have hrestricted :
      @Continuous ℚ_[p] K inferInstance restricted.toTopologicalSpace
        (algebraMap ℚ_[p] K) := by
    let : Valued K F.mrangeValueGroup := restricted
    let : NontriviallyNormedField K :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
    change Continuous
      (fun x : ℚ_[p] =>
        ((F.qpadicNumbersEquivQpadicClosureSubfield x :
          F.qpadicClosureSubfield) : K))
    exact continuous_subtype_val.comp
      F.qpadicNumbersToQpadicClosureSubfield_isUniformInducing.uniformContinuous.continuous
  have huniform :
      (Valued.mk' v).toUniformSpace =
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued
          F.toCompleteDVF).toUniformSpace := by
    change (Valued.mk' v).toUniformSpace =
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued
        (WithZeroValuationTopology.completeDVF v)).toUniformSpace
    exact WithZeroValuationTopology.valuedMk_uniformSpace_eq_mrangeRestrict v
  let : Valued K (WithZero (Multiplicative ℤ)) := direct
  rw [show direct.toTopologicalSpace = restricted.toTopologicalSpace by
    exact congrArg (fun U : UniformSpace K => U.toTopologicalSpace) huniform]
  exact hrestricted

theorem continuous_padicIntToValuationSubring_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Continuous F.padicIntToValuationSubring := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  apply Continuous.subtype_mk
  exact (continuous_qpadicNumbersAlgebra_ofWithZeroValuation v).comp
    continuous_subtype_val

theorem continuousSMul_padicInt_valuationSubring_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    ContinuousSMul ℤ_[F.residueCharacteristic]
      F.toCompleteDVF.valuationSubring := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  refine ⟨?_⟩
  apply Continuous.subtype_mk
  change Continuous
    (fun z : ℤ_[F.residueCharacteristic] ×
        F.toCompleteDVF.valuationSubring =>
      ((F.padicIntToValuationSubring z.1 :
        F.toCompleteDVF.valuationSubring) : K) * (z.2 : K))
  exact
    (continuous_subtype_val.comp
      ((continuous_padicIntToValuationSubring_ofWithZeroValuation v).comp
        continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)

theorem continuousSMul_padicInt_maximalIdealPow_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (n : ℕ) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    ContinuousSMul ℤ_[F.residueCharacteristic]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let : ContinuousSMul ℤ_[F.residueCharacteristic]
      F.toCompleteDVF.valuationSubring :=
    continuousSMul_padicInt_valuationSubring_ofWithZeroValuation v
  refine ⟨?_⟩
  apply Continuous.subtype_mk
  change Continuous
    (fun z : ℤ_[F.residueCharacteristic] ×
        ((F.toCompleteDVF.maximalIdeal ^ n :
          Ideal F.toCompleteDVF.valuationSubring)) =>
      z.1 • (z.2 : F.toCompleteDVF.valuationSubring))
  exact continuous_fst.smul (continuous_subtype_val.comp continuous_snd)

theorem continuousSMul_padicInt_firstPrincipalUnit_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    ContinuousSMul ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1)) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  exact
    CompleteDVF.higherPrincipalUnitGroup.principalUnitPadicContinuousSMulOfWithZeroValuation
      v

theorem continuousSMul_padicInt_higherPrincipalUnit_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    {r : ℕ} (hr : 1 ≤ r) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    letI : Module ℤ_[F.residueCharacteristic]
        (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r)) :=
      F.higherPrincipalUnitPadicModule hr
    ContinuousSMul ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r)) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let : Module ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r)) :=
    F.higherPrincipalUnitPadicModule hr
  let : ContinuousSMul ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1)) :=
    continuousSMul_padicInt_firstPrincipalUnit_ofWithZeroValuation v
  have hinc : Continuous (F.higherPrincipalUnitAddToFirst hr) := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val
  have hsmulFirst : Continuous
      (fun z : ℤ_[F.residueCharacteristic] ×
          Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
            F.toCompleteDVF r) =>
        z.1 • F.higherPrincipalUnitAddToFirst hr z.2) :=
    continuous_fst.smul (hinc.comp continuous_snd)
  refine ⟨?_⟩
  apply Continuous.subtype_mk
  apply (continuous_subtype_val.comp hsmulFirst).congr
  intro z
  exact congrArg
    (fun y :
        Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
          F.toCompleteDVF 1) =>
      ((Additive.toMul y :
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
          F.toCompleteDVF 1) : F.toCompleteDVF.valuationSubringˣ))
    (F.higherPrincipalUnitAddToFirst_smul hr z.1 z.2).symm

noncomputable def mixed_maximalIdealPowHomeomorphPi_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (n : ℕ) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) ≃ₜ
      (Fin (Module.finrank ℚ_[F.residueCharacteristic] K) →
        ℤ_[F.residueCharacteristic]) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  letI : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let p : ℕ := F.residueCharacteristic
  let d : ℕ := Module.finrank ℚ_[p] K
  letI : Module.Finite ℤ_[p]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) :=
    F.mixed_maximalIdealPow_moduleFinite n
  letI : Module.Free ℤ_[p]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) :=
    F.mixed_maximalIdealPow_moduleFree n
  letI : ContinuousSMul ℤ_[p]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) :=
    continuousSMul_padicInt_maximalIdealPow_ofWithZeroValuation v n
  letI : ContinuousAdd
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) := by
    refine ⟨?_⟩
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact
      (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_fst)).add
      (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd))
  let b : Basis (Fin d) ℤ_[p]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) :=
    Module.finBasisOfFinrankEq ℤ_[p]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring))
      (by simpa [d] using
        F.mixed_maximalIdealPow_finrank n)
  let e := b.equivFun
  have heinv : Continuous e.symm := by
    have hsum : Continuous (fun x : Fin d → ℤ_[p] => ∑ i, x i • b i) := by
      fun_prop
    convert hsum using 1
    funext x
    exact b.equivFun_symm_apply x
  exact
    (e.symm.toEquiv.toHomeomorphOfContinuousClosed
      heinv heinv.isClosedMap).symm

theorem mixed_one_le_of_log_level
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (n : ℕ)
    (hlevel :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          (((ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    1 ≤ n := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  have hpden : (0 : ℚ) < (F.residueCharacteristic : ℚ) - 1 := by
    have hpq : (1 : ℚ) < F.residueCharacteristic := by
      exact_mod_cast F.residueCharacteristic_prime.one_lt
    linarith
  have hepos : (0 : ℚ) <
      (ramificationIndexOfWithZeroValuation v : ℚ) := by
    exact_mod_cast ramificationIndexOfWithZeroValuation_pos v
  have hnq : (0 : ℚ) < (n : ℚ) :=
    lt_trans (div_pos hepos hpden) hlevel
  exact_mod_cast hnq

noncomputable def mixed_deepLogContinuousAddEquiv
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    (n : ℕ)
    (hlevel :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          (((ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n) ≃ₜ+
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  letI : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  exact continuousAddEquivOfMultiplicativeSource
    (MultiplicativeIntegerValuation.chosenExpLogContinuousMulEquiv
      v hv n hlevel)

theorem mixed_deepLog_map_natCast_smul
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    (n : ℕ)
    (hlevel :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          (((ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ))
    (m : ℕ)
    (x : Additive
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup ((ofWithZeroValuation v).toCompleteDVF) n)) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    let hn : 1 ≤ n := mixed_one_le_of_log_level v n hlevel
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    letI : Module ℤ_[F.residueCharacteristic]
        (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n)) :=
      F.higherPrincipalUnitPadicModule hn
    mixed_deepLogContinuousAddEquiv
        v hv n hlevel
        ((m : ℤ_[F.residueCharacteristic]) • x) =
      (m : ℤ_[F.residueCharacteristic]) •
        mixed_deepLogContinuousAddEquiv
          v hv n hlevel x := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let hn : 1 ≤ n := mixed_one_le_of_log_level v n hlevel
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let : Module ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n)) :=
    F.higherPrincipalUnitPadicModule hn
  dsimp only
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  change
    (mixed_deepLogContinuousAddEquiv v hv n hlevel).toAddEquiv.toAddMonoidHom
        (m • x) =
      m •
        (mixed_deepLogContinuousAddEquiv v hv n hlevel).toAddEquiv.toAddMonoidHom x
  exact
    (mixed_deepLogContinuousAddEquiv v hv n hlevel).toAddEquiv.toAddMonoidHom.map_nsmul
      m x

noncomputable def mixed_deepLogLinearEquiv
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    (n : ℕ)
    (hlevel :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          (((ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    let hn : 1 ≤ n := mixed_one_le_of_log_level v n hlevel
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    letI : Module ℤ_[F.residueCharacteristic]
        (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n)) :=
      F.higherPrincipalUnitPadicModule hn
    Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n) ≃ₗ[
        ℤ_[F.residueCharacteristic]]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let hn : 1 ≤ n := mixed_one_le_of_log_level v n hlevel
  letI : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  letI : Module ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n)) :=
    F.higherPrincipalUnitPadicModule hn
  letI : ContinuousSMul ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n)) :=
    continuousSMul_padicInt_higherPrincipalUnit_ofWithZeroValuation v hn
  letI : ContinuousSMul ℤ_[F.residueCharacteristic]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) :=
    continuousSMul_padicInt_maximalIdealPow_ofWithZeroValuation v n
  let e := mixed_deepLogContinuousAddEquiv
    v hv n hlevel
  exact padicLinearEquivOfContinuousAddEquiv e.toAddEquiv e.continuous

theorem mixed_deepPrincipalUnit_moduleFinite
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    (n : ℕ)
    (hlevel :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          (((ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    let hn : 1 ≤ n := mixed_one_le_of_log_level v n hlevel
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    letI : Module ℤ_[F.residueCharacteristic]
        (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n)) :=
      F.higherPrincipalUnitPadicModule hn
    Module.Finite ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n)) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let hn : 1 ≤ n := mixed_one_le_of_log_level v n hlevel
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let : Module ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n)) :=
    F.higherPrincipalUnitPadicModule hn
  let : Module.Finite ℤ_[F.residueCharacteristic]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) :=
    F.mixed_maximalIdealPow_moduleFinite n
  exact Module.Finite.equiv
    (mixed_deepLogLinearEquiv
      v hv n hlevel).symm

noncomputable def mixed_deepPrincipalUnitLinearEquivPi
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    (n : ℕ)
    (hlevel :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          (((ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    let hn : 1 ≤ n := mixed_one_le_of_log_level v n hlevel
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    letI : Module ℤ_[F.residueCharacteristic]
        (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n)) :=
      F.higherPrincipalUnitPadicModule hn
    Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n) ≃ₗ[
        ℤ_[F.residueCharacteristic]]
      (Fin (Module.finrank ℚ_[F.residueCharacteristic] K) →
        ℤ_[F.residueCharacteristic]) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let hn : 1 ≤ n := mixed_one_le_of_log_level v n hlevel
  letI : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  letI : Module ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n)) :=
    F.higherPrincipalUnitPadicModule hn
  exact
    (mixed_deepLogLinearEquiv
      v hv n hlevel).trans
        (F.mixed_maximalIdealPowLinearEquivPi n)

noncomputable def mixed_deepPrincipalUnitHomeomorphPi
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    (n : ℕ)
    (hlevel :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          (((ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n) ≃ₜ
      (Fin (Module.finrank ℚ_[F.residueCharacteristic] K) →
        ℤ_[F.residueCharacteristic]) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  letI : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  exact
    (mixed_deepLogContinuousAddEquiv
      v hv n hlevel).toHomeomorph.trans
        (mixed_maximalIdealPowHomeomorphPi_ofWithZeroValuation
          v n)

end LocalField
end LocalFieldTheory.DiscreteValuationField
end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.MixedCharacteristicStructure.Core
section
noncomputable section

universe u v

namespace LocalFieldTheory.DiscreteValuationField
namespace LocalField

open scoped WithZero nonZeroDivisors
open Module

variable {K : Type u} [Field K]

structure FiniteRankTorsionProjectionData
    (R M Q : Type*) [CommRing R]
    [AddCommGroup M] [AddCommGroup Q] [Module R M] [Module R Q]
    (f : M →ₗ[R] Q) (d : ℕ) where

  moduleFinite : Module.Finite R M

  finiteTorsion : Finite (Submodule.torsion R M)

  torsionProjection_injective :
    Function.Injective (f.domRestrict (Submodule.torsion R M))

  finrankMiddle : Module.finrank R M = d

  finrankFree :
    Module.finrank R (M ⧸ Submodule.torsion R M) = d

structure FiniteQuotientSetup
    (R M Q : Type*) [CommRing R]
    [AddCommGroup M] [AddCommGroup Q] [Module R M] [Module R Q]
    (d : ℕ) where

  projection : M →ₗ[R] Q

  projection_surjective : Function.Surjective projection

  kernelFinite : Module.Finite R (LinearMap.ker projection)

  kernelFree : Module.Free R (LinearMap.ker projection)

  kernelFinrank : Module.finrank R (LinearMap.ker projection) = d

  quotientTorsion : Module.IsTorsion R Q

structure FiniteRankTorsionData
    (R M Q : Type*) [CommRing R]
    [AddCommGroup M] [AddCommGroup Q] [Module R M] [Module R Q]
    (d : ℕ) where

  moduleFinite : Module.Finite R M

  finiteTorsion : Finite (Submodule.torsion R M)

  torsionProjection : Submodule.torsion R M →ₗ[R] Q

  torsionProjection_injective : Function.Injective torsionProjection

  finrankMiddle : Module.finrank R M = d

  finrankFree :
    Module.finrank R (M ⧸ Submodule.torsion R M) = d

theorem finite_rank_and_torsion_projection_of_surjective
    {R M Q : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R]
    [AddCommGroup M] [AddCommGroup Q] [Module R M] [Module R Q]
    (f : M →ₗ[R] Q) (hf : Function.Surjective f)
    [Finite Q] [Module.Finite R Q]
    [Module.Finite R (LinearMap.ker f)] [Module.Free R (LinearMap.ker f)]
    (d : ℕ) (hrankKer : Module.finrank R (LinearMap.ker f) = d)
    (hQtorsion : Module.IsTorsion R Q) :
    FiniteRankTorsionProjectionData R M Q f d := by
  let N := LinearMap.ker f
  let eQuot : (M ⧸ N) ≃ₗ[R] Q :=
    LinearMap.quotKerEquivOfSurjective f hf
  let : Module.Finite R (M ⧸ N) := Module.Finite.equiv eQuot.symm
  let hM : Module.Finite R M := Module.Finite.of_submodule_quotient N
  have hquotTorsion : Module.IsTorsion R (M ⧸ N) := by
    intro x
    rcases @hQtorsion (eQuot x) with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    apply eQuot.injective
    calc
      eQuot (a • x) = a • eQuot x := eQuot.map_smul a x
      _ = 0 := ha
      _ = eQuot 0 := (eQuot.map_zero).symm
  have hrankQuot : Module.finrank R (M ⧸ N) = 0 :=
    Module.finrank_eq_zero_iff_isTorsion.mpr hquotTorsion
  have hrankM : Module.finrank R M = d := by
    have hsum := N.finrank_quotient_add_finrank
    rw [hrankQuot, zero_add] at hsum
    exact hsum.symm.trans hrankKer
  let T := Submodule.torsion R M
  let tproj : T →ₗ[R] Q := f.domRestrict T
  have htproj : Function.Injective tproj := by
    intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hzero : tproj (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hzN : (((x - y : T) : M)) ∈ N := by
      change f (((x - y : T) : M)) = 0
      exact hzero
    let zN : N := ⟨(((x - y : T) : M)), hzN⟩
    rcases (x - y).property with ⟨a, ha⟩
    have haz : (a : R) • zN = 0 := by
      apply Subtype.ext
      exact ha
    have ha_ne : (a : R) ≠ 0 :=
      mem_nonZeroDivisors_iff_ne_zero.mp a.property
    have hzN_zero : zN = 0 :=
      (smul_eq_zero.mp haz).resolve_left ha_ne
    exact congrArg Subtype.val hzN_zero
  let hT : Finite T := Finite.of_injective tproj htproj
  let : Module.Finite R T := inferInstance
  have hTtorsion : Module.IsTorsion R T := by
    intro x
    rcases x.property with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    apply Subtype.ext
    exact ha
  have hrankT : Module.finrank R T = 0 :=
    Module.finrank_eq_zero_iff_isTorsion.mpr hTtorsion
  let : Module.Finite R (M ⧸ T) := Module.Finite.quotient R T
  have hrankFree : Module.finrank R (M ⧸ T) = d := by
    have hsum := T.finrank_quotient_add_finrank
    rw [hrankT, add_zero] at hsum
    exact hsum.trans hrankM
  exact
    { moduleFinite := hM
      finiteTorsion := hT
      torsionProjection_injective := htproj
      finrankMiddle := hrankM
      finrankFree := hrankFree }

noncomputable def finite_rank_torsion_data_of_setup
    {R M Q : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R]
    [AddCommGroup M] [AddCommGroup Q] [Module R M] [Module R Q]
    [Finite Q] [Module.Finite R Q]
    (d : ℕ) (setup : FiniteQuotientSetup R M Q d) :
    FiniteRankTorsionData R M Q d := by
  letI : Module.Finite R (LinearMap.ker setup.projection) :=
    setup.kernelFinite
  letI : Module.Free R (LinearMap.ker setup.projection) :=
    setup.kernelFree
  let core := finite_rank_and_torsion_projection_of_surjective
    setup.projection setup.projection_surjective d
      setup.kernelFinrank setup.quotientTorsion
  exact
    { moduleFinite := core.moduleFinite
      finiteTorsion := core.finiteTorsion
      torsionProjection :=
        setup.projection.domRestrict (Submodule.torsion R M)
      torsionProjection_injective := core.torsionProjection_injective
      finrankMiddle := core.finrankMiddle
      finrankFree := core.finrankFree }

structure FirstPrincipalUnitAlgebraicData
    (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (p d : ℕ) where

  a : ℕ

  moduleFinite : Module.Finite R M

  finiteTorsion : Finite (Submodule.torsion R M)

  cyclicTorsion : IsAddCyclic (Submodule.torsion R M)

  cardTorsion :
    letI := finiteTorsion
    Nat.card (Submodule.torsion R M) = p ^ a

  finrankFree :
    Module.finrank R (M ⧸ Submodule.torsion R M) = d

theorem isAddCyclic_of_injective_multiplicative_map
    {A U D : Type*} [AddGroup A] [Group U]
    [CommRing D] [IsDomain D] [Finite A]
    (f : A →+ Additive U) (g : U →* D)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    IsAddCyclic A := by
  let fmul : Multiplicative A →* U :=
    AddMonoidHom.toMultiplicativeLeft f
  have hfmul : Function.Injective fmul := by
    intro x y hxy
    exact Multiplicative.toAdd.injective
      (hf (Additive.toMul.injective hxy))
  exact isCyclic_multiplicative_iff.mp
    (isCyclic_of_injective_ringHom (g.comp fmul) (hg.comp hfmul))

theorem exists_card_eq_prime_power_of_injective_addMonoidHom
    {p : ℕ} {A B : Type*} [Fact p.Prime]
    [AddGroup A] [AddGroup B] [Finite A]
    (f : A →+ B) (hf : Function.Injective f)
    (hB : IsPGroup p (Multiplicative B)) :
    ∃ a : ℕ, Nat.card A = p ^ a := by
  let fmul : Multiplicative A →* Multiplicative B :=
    AddMonoidHom.toMultiplicative f
  have hfmul : Function.Injective fmul := by
    intro x y hxy
    apply Multiplicative.toAdd.injective
    apply hf
    simpa [fmul] using congrArg Multiplicative.toAdd hxy
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (hB.of_injective fmul hfmul)
  exact ⟨a, (Nat.card_congr Multiplicative.ofAdd).trans ha⟩

structure FiniteFreeSubmoduleData
    (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) (d : ℕ) where

  moduleFinite : Module.Finite R N

  moduleFree : Module.Free R N

  finrank : Module.finrank R N = d

theorem mixed_principalUnitSuccKernelData
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    (n : ℕ)
    (hlevel :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          (((ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    let p := F.residueCharacteristic
    let R := ℤ_[p]
    let M := Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1)
    letI : MixedQPadicContext F := mixedQPadicContext F
    letI : Module R M :=
      CompleteDVF.higherPrincipalUnitGroup.principalUnitPadicModule F
    let d := Module.finrank ℚ_[p] K
    FiniteFreeSubmoduleData R M
      (F.principalUnitSuccPadicSubmodule n) d := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let p : ℕ := F.residueCharacteristic
  let R := ℤ_[p]
  let M := Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1)
  let : MixedQPadicContext F := mixedQPadicContext F
  let : Module R M :=
    CompleteDVF.higherPrincipalUnitGroup.principalUnitPadicModule F
  let d : ℕ := Module.finrank ℚ_[p] K
  let : Algebra R F.toCompleteDVF.valuationSubring :=
    F.padicIntValuationSubringAlgebra
  have hlevelSucc :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          ((F.residueCharacteristic : ℚ) - 1) < ((n + 1 : ℕ) : ℚ) :=
    lt_trans hlevel (by exact_mod_cast Nat.lt_succ_self n)
  let hr : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  let deep := Additive
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) (n + 1))
  let : Module R deep := F.higherPrincipalUnitPadicModule hr
  let : Module.Finite R deep :=
    mixed_deepPrincipalUnit_moduleFinite
      v hv (n + 1) hlevelSucc
  let eDeep : deep ≃ₗ[R] (Fin d → R) :=
    mixed_deepPrincipalUnitLinearEquivPi
      v hv (n + 1) hlevelSucc
  let higher := F.principalUnitSuccPadicSubmodule n
  let eHigher : deep ≃ₗ[R] higher :=
    F.higherPrincipalUnitLinearEquivPadicSubmodule hr
  let hHigherFinite : Module.Finite R higher :=
    F.higherPrincipalUnitPadicSubmodule_moduleFinite hr inferInstance
  let : Module.Free R deep := Module.Free.of_equiv eDeep.symm
  let hHigherFree : Module.Free R higher := Module.Free.of_equiv eHigher
  have hrankDeep : Module.finrank R deep = d := by
    simpa [d] using eDeep.finrank_eq
  have hrankHigher : Module.finrank R higher = d := by
    calc
      Module.finrank R higher = Module.finrank R deep := eHigher.finrank_eq.symm
      _ = d := hrankDeep
  exact
    { moduleFinite := hHigherFinite
      moduleFree := hHigherFree
      finrank := hrankHigher }

noncomputable def mixed_firstPrincipalUnitFiniteQuotientSetup
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    (n : ℕ)
    (hlevel :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          (((ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    let p := F.residueCharacteristic
    let R := ℤ_[p]
    let M := Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1)
    letI : MixedQPadicContext F := mixedQPadicContext F
    letI : Module R M :=
      CompleteDVF.higherPrincipalUnitGroup.principalUnitPadicModule F
    let d := Module.finrank ℚ_[p] K
    let q :=
      CompleteDVF.higherPrincipalUnitGroup.DiscretePrincipalUnitQuotient
        F.toCompleteDVF n
    letI : Module R q :=
      CompleteDVF.higherPrincipalUnitGroup.discretePrincipalUnitQuotientPadicModule F n
    FiniteQuotientSetup R M q d := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let p : ℕ := F.residueCharacteristic
  let R := ℤ_[p]
  let M := Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1)
  letI : MixedQPadicContext F := mixedQPadicContext F
  letI : Module R M :=
    CompleteDVF.higherPrincipalUnitGroup.principalUnitPadicModule F
  let d : ℕ := Module.finrank ℚ_[p] K
  let higher := F.principalUnitSuccPadicSubmodule n
  let kernelData := mixed_principalUnitSuccKernelData
    v hv n hlevel
  let q :=
    CompleteDVF.higherPrincipalUnitGroup.DiscretePrincipalUnitQuotient
      F.toCompleteDVF n
  letI : Module R q :=
    CompleteDVF.higherPrincipalUnitGroup.discretePrincipalUnitQuotientPadicModule F n
  letI : Finite q := inferInstance
  letI : Module.Finite R q := Module.Finite.of_finite
  let projection : M →ₗ[R] q := F.principalUnitQuotientProjectionLinear n
  let U := LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.toPrincipalUnitFiltration
    F.toCompleteDVF
  let quotientKernel := (U.principalUnitSubgroup (n + 1)).subgroupOf
    (U.principalUnitSubgroup 1)
  have hsur : Function.Surjective projection := by
    intro y
    obtain ⟨x, hx⟩ :=
      QuotientGroup.mk'_surjective quotientKernel (Additive.toMul y.val)
    refine ⟨Additive.ofMul x, ?_⟩
    apply (CompleteDVF.higherPrincipalUnitGroup.DiscretePrincipalUnitQuotient.addEquiv
      F.toCompleteDVF n).injective
    apply Additive.toMul.injective
    exact hx
  let N := LinearMap.ker projection
  have hN : N = higher :=
    F.principalUnitQuotientProjectionLinear_ker n
  letI hNFinite : Module.Finite R N := by
    rw [hN]
    exact kernelData.moduleFinite
  letI hNFree : Module.Free R N := by
    rw [hN]
    exact kernelData.moduleFree
  have hrankN : Module.finrank R N = d := by
    rw [hN]
    exact kernelData.finrank
  have hqTorsion : Module.IsTorsion R q := by
    intro x
    exact F.discretePrincipalUnitQuotient_moduleIsTorsion n (x := x)
  exact
    { projection := projection
      projection_surjective := hsur
      kernelFinite := hNFinite
      kernelFree := hNFree
      kernelFinrank := hrankN
      quotientTorsion := hqTorsion }

noncomputable def chosenMixed_firstPrincipalUnitAlgebraicData
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    (n : ℕ)
    (hlevel :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          (((ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    let p := F.residueCharacteristic
    let R := ℤ_[p]
    let M := Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1)
    letI : MixedQPadicContext F := mixedQPadicContext F
    letI : Module R M :=
      CompleteDVF.higherPrincipalUnitGroup.principalUnitPadicModule F
    let d := Module.finrank ℚ_[p] K
    FirstPrincipalUnitAlgebraicData R M p d := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let p : ℕ := F.residueCharacteristic
  let R := ℤ_[p]
  let M := Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1)
  letI : MixedQPadicContext F := mixedQPadicContext F
  letI : Module R M :=
    CompleteDVF.higherPrincipalUnitGroup.principalUnitPadicModule F
  let d : ℕ := Module.finrank ℚ_[p] K
  let q :=
    CompleteDVF.higherPrincipalUnitGroup.DiscretePrincipalUnitQuotient
      F.toCompleteDVF n
  letI : Module R q :=
    CompleteDVF.higherPrincipalUnitGroup.discretePrincipalUnitQuotientPadicModule F n
  letI : Finite q := inferInstance
  letI : Module.Finite R q := Module.Finite.of_finite
  let setup :=
    mixed_firstPrincipalUnitFiniteQuotientSetup
      v hv n hlevel
  let exactData : FiniteRankTorsionData R M q d :=
    finite_rank_torsion_data_of_setup d setup
  letI : Module.Finite R M := exactData.moduleFinite
  let T := Submodule.torsion R M
  letI hTAddCommGroup : AddCommGroup T := Submodule.addCommGroup T
  letI hTAddGroup : AddGroup T := hTAddCommGroup.toAddGroup
  letI hTModule : Module R T := Submodule.module T
  letI : Finite T := exactData.finiteTorsion
  letI hqAddGroup : AddGroup q := inferInstance
  let U1 := LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1
  let valuationUnitsToFieldUnits :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.valuationSubringUnitsToFieldUnits F.toCompleteDVF
  let principalToField : U1 →* K :=
    (Units.coeHom K).comp
      (valuationUnitsToFieldUnits.comp U1.subtype)
  have hvaluationUnitsToFieldUnits :
      Function.Injective valuationUnitsToFieldUnits := by
    intro x y hxy
    apply Units.ext
    apply Subtype.ext
    have hxy' := congrArg (fun z : Kˣ => (z : K)) hxy
    simpa [valuationUnitsToFieldUnits] using hxy'
  have hprincipalToField : Function.Injective principalToField := by
    exact Units.val_injective.comp
      (hvaluationUnitsToFieldUnits.comp Subtype.val_injective)
  have hcyclic : IsAddCyclic T :=
    isAddCyclic_of_injective_multiplicative_map
      T.subtype.toAddMonoidHom principalToField
      T.subtype_injective hprincipalToField
  let tproj : T →ₗ[R] q := exactData.torsionProjection
  have hqP : IsPGroup p (Multiplicative q) :=
    F.discretePrincipalUnitQuotient_isPGroup n
  let hcardExists :=
    exists_card_eq_prime_power_of_injective_addMonoidHom
      tproj.toAddMonoidHom exactData.torsionProjection_injective hqP
  let a : ℕ := Classical.choose hcardExists
  have hcard : Nat.card T = p ^ a :=
    Classical.choose_spec hcardExists
  refine
    { a := a
      moduleFinite := exactData.moduleFinite
      finiteTorsion := exactData.finiteTorsion
      cyclicTorsion := hcyclic
      cardTorsion := hcard
      finrankFree := exactData.finrankFree }

noncomputable def mixed_firstPrincipalUnitStructure
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    (n : ℕ)
    (hlevel :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          (((ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    let d := Module.finrank ℚ_[F.residueCharacteristic] K
    Σ a : ℕ,
      Multiplicative
          (ZMod (F.residueCharacteristic ^ a) ×
            (Fin d → ℤ_[F.residueCharacteristic])) ≃ₜ*
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1 := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let p : ℕ := F.residueCharacteristic
  let R := ℤ_[p]
  let M := Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1)
  letI : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let d : ℕ := Module.finrank ℚ_[p] K
  let T := Submodule.torsion R M
  letI : AddCommGroup T := Submodule.addCommGroup T
  letI : Module R T := Submodule.module T
  let data :=
    chosenMixed_firstPrincipalUnitAlgebraicData
      v hv n hlevel
  letI : Module.Finite R M := data.moduleFinite
  letI : Finite T := data.finiteTorsion
  letI : ContinuousAdd M :=
    CompleteDVF.higherPrincipalUnitGroup.principalUnitPadicContinuousAddOfWithZeroValuation v
  letI : ContinuousSMul R M :=
    continuousSMul_padicInt_firstPrincipalUnit_ofWithZeroValuation v
  letI : CompactSpace M := Module.Finite.compactSpace R M
  letI : T2Space M :=
    T2Space.of_injective_continuous Additive.toMul.injective continuous_toMul
  let eAdd :=
    CompleteDVF.higherPrincipalUnitGroup.chosenPadicModuleContinuousAddEquivZModProdFinPi
      p M data.a d data.cyclicTorsion data.cardTorsion data.finrankFree
  exact ⟨data.a, continuousMulEquivOfAdditiveTarget eAdd⟩

noncomputable def chosenMixed_firstPrincipalUnitStructure_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    let d := Module.finrank ℚ_[F.residueCharacteristic] K
    Σ a : ℕ,
      Multiplicative
          (ZMod (F.residueCharacteristic ^ a) ×
            (Fin d → ℤ_[F.residueCharacteristic])) ≃ₜ*
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1 := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let hex := exists_nat_gt
    ((ramificationIndexOfWithZeroValuation v : ℚ) /
      ((F.residueCharacteristic : ℚ) - 1))
  let n : ℕ := Classical.choose hex
  have hn := Classical.choose_spec hex
  exact mixed_firstPrincipalUnitStructure
    v hv n (by simpa [F] using hn)

end LocalField
end LocalFieldTheory.DiscreteValuationField
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.Decomposition
section
open scoped NumberField RestrictedProduct ValuativeRel
open NumberField IsDedekindDomain

noncomputable section

open LocalClassFieldTheory

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

universe u

variable {F : Type u} [Field F] [NumberField F]

abbrev FiniteSPlaceFactors
    (S : Finset (HeightOneSpectrum (𝓞 F))) :=
  (∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∈ S},
      (v.1.adicCompletion F)ˣ) ×
    (∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
      (v.1.adicCompletionIntegers F).units)

abbrev IdeleSPlaceFactors
    (S : Finset (HeightOneSpectrum (𝓞 F))) :=
  InfiniteIdeleGroup F × FiniteSPlaceFactors (F := F) S

noncomputable def finiteIdeleOfSPlaceFactors
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : FiniteSPlaceFactors (F := F) S) :
    FiniteIdeleGroup F := by
  classical
  let f : ∀ v : HeightOneSpectrum (𝓞 F),
      (v.adicCompletion F)ˣ :=
    fun v ↦ if hv : v ∈ S then
      x.1 ⟨v, hv⟩
    else
      (x.2 ⟨v, hv⟩ :
        (v.adicCompletion F)ˣ)
  refine ⟨f, S.eventually_cofinite_notMem.mono ?_⟩
  intro v hv
  simp only [f, dite_eq_right hv]
  exact (x.2 ⟨v, hv⟩).2

@[simp]
theorem finiteIdeleOfSPlaceFactors_apply_mem
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : FiniteSPlaceFactors (F := F) S)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∈ S) :
    finiteIdeleOfSPlaceFactors S x v = x.1 ⟨v, hv⟩ := by
  simp [finiteIdeleOfSPlaceFactors, hv]

@[simp]
theorem finiteIdeleOfSPlaceFactors_apply_notMem
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : FiniteSPlaceFactors (F := F) S)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S) :
    finiteIdeleOfSPlaceFactors S x v =
      (x.2 ⟨v, hv⟩ : (v.adicCompletion F)ˣ) := by
  simp [finiteIdeleOfSPlaceFactors, hv]

noncomputable def finiteSupportedAtEquivSPlaceFactors
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    FiniteIdeleGroup.supportedAt (K := F) (S : Set _) ≃*
      FiniteSPlaceFactors (F := F) S where
  toFun a :=
    ⟨fun v ↦ a.1 v.1,
      fun v ↦ ⟨a.1 v.1, a.2 v.1 v.2⟩⟩
  invFun x :=
    ⟨finiteIdeleOfSPlaceFactors S x, by
      intro v hv
      rw [finiteIdeleOfSPlaceFactors_apply_notMem S x v hv]
      exact (x.2 ⟨v, hv⟩).2⟩
  left_inv a := by
    apply Subtype.ext
    ext v
    by_cases hv : v ∈ S
    · simp [finiteIdeleOfSPlaceFactors_apply_mem, hv]
    · simp [finiteIdeleOfSPlaceFactors_apply_notMem, hv]
  right_inv x := by
    apply Prod.ext
    · funext v
      exact finiteIdeleOfSPlaceFactors_apply_mem S x v.1 v.2
    · funext v
      apply Subtype.ext
      exact finiteIdeleOfSPlaceFactors_apply_notMem S x v.1 v.2
  map_mul' a b := by
    apply Prod.ext
    · funext v
      rfl
    · funext v
      apply Subtype.ext
      rfl

noncomputable def ideleSupportedAtEquivInfiniteProd
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    IdeleGroup.supportedAt (K := F) (S : Set _) ≃*
      InfiniteIdeleGroup F ×
        FiniteIdeleGroup.supportedAt (K := F) (S : Set _) where
  toFun a := ⟨a.1.1, ⟨a.1.2, a.2⟩⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

noncomputable def ideleSupportedAtEquivSPlaceFactors
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    IdeleGroup.supportedAt (K := F) (S : Set _) ≃*
      IdeleSPlaceFactors (F := F) S :=
  (ideleSupportedAtEquivInfiniteProd S).trans
    ((MulEquiv.refl (InfiniteIdeleGroup F)).prodCongr
      (finiteSupportedAtEquivSPlaceFactors S))

@[simp]
theorem ideleSupportedAtEquivSPlaceFactors_infinite
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (a : IdeleGroup.supportedAt (K := F) (S : Set _)) :
    (ideleSupportedAtEquivSPlaceFactors S a).1 = a.1.1 :=
  rfl

@[simp]
theorem ideleSupportedAtEquivSPlaceFactors_inside
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (a : IdeleGroup.supportedAt (K := F) (S : Set _))
    (v : {v : HeightOneSpectrum (𝓞 F) // v ∈ S}) :
    (ideleSupportedAtEquivSPlaceFactors S a).2.1 v =
      a.1.2 v.1 :=
  rfl

@[simp]
theorem ideleSupportedAtEquivSPlaceFactors_outside_coe
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (a : IdeleGroup.supportedAt (K := F) (S : Set _))
    (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) :
    ((ideleSupportedAtEquivSPlaceFactors S a).2.2 v :
        (v.1.adicCompletion F)ˣ) =
      a.1.2 v.1 :=
  rfl

section FiniteTensorFamily

universe uK uL uι

variable {K : Type uK} {L : Type uL}
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

abbrev LocalTensorFamily {ι : Type uι}
    (d : ι → LocalPlaceDatum K L) :=
  ∀ i, (LocalTensorAlgebra (L := L) (d i).base)ˣ

noncomputable abbrev localTensorFamilyAction {ι : Type uι}
    (d : ι → LocalPlaceDatum K L) :
    MulDistribMulAction (L ≃ₐ[K] L)
      (LocalTensorFamily d) := by
  letI : ∀ i, MulDistribMulAction (L ≃ₐ[K] L)
      (LocalTensorAlgebra (L := L) (d i).base)ˣ :=
    fun i ↦ localTensorUnitsAction (d i).base
  exact piMulDistribMulAction (L ≃ₐ[K] L)
    (fun i ↦ (LocalTensorAlgebra (L := L) (d i).base)ˣ)

noncomputable abbrev localBlockFamilyAction {ι : Type uι}
    (d : ι → LocalPlaceDatum K L) :
    MulDistribMulAction (L ≃ₐ[K] L)
      (LocalBlockFamily d) := by
  letI : ∀ i, MulDistribMulAction
      (absoluteValueDecompositionGroup K (d i).extension.1)
      (LocalizedCompletion
        (d i).base (d i).extension)ˣ :=
    fun i ↦ decompositionGroupLocalUnitsAction
      (d i).base (d i).base_isNontrivial
      (d i).extension
  letI : ∀ i, MulDistribMulAction (L ≃ₐ[K] L)
      (LocalPlaceBlock
        (d i).base (d i).base_isNontrivial
        (d i).extension) :=
    fun i ↦ inducedMulDistribMulAction
      (absoluteValueDecompositionGroup K (d i).extension.1)
  exact piMulDistribMulAction (L ≃ₐ[K] L)
    (fun i ↦ LocalPlaceBlock
      (d i).base (d i).base_isNontrivial
      (d i).extension)

noncomputable def localTensorFamilyEquivLocalBlockFamily
    {ι : Type uι} (d : ι → LocalPlaceDatum K L) :
    LocalTensorFamily d ≃* LocalBlockFamily d := by
  letI : ∀ i, MulDistribMulAction
      (absoluteValueDecompositionGroup K (d i).extension.1)
      (LocalizedCompletion
        (d i).base (d i).extension)ˣ :=
    fun i ↦ decompositionGroupLocalUnitsAction
      (d i).base (d i).base_isNontrivial
      (d i).extension
  letI hK : ∀ i,
      Algebra K (d i).extension.1.Completion :=
    fun i ↦ AbsoluteValue.extensionCompletionAlgebra
      (K := K) (d i).extension.1
  letI : ∀ i, SMul K (d i).extension.1.Completion :=
    fun i ↦ (hK i).toSMul
  letI : ∀ i, Algebra (d i).base.Completion
      (d i).extension.1.Completion :=
    fun i ↦ AbsoluteValue.completionAlgebra
      (d i).base (d i).extension.1 (d i).extension.2
  exact MulEquiv.piCongrRight fun i ↦
    localTensorUnitsEquivLocalPlaceBlock
      (d i).base (d i).base_isNontrivial
      (d i).extension

theorem localTensorFamilyEquivLocalBlockFamily_smul
    {ι : Type uι} (d : ι → LocalPlaceDatum K L)
    (τ : L ≃ₐ[K] L) (z : LocalTensorFamily d) :
    localTensorFamilyEquivLocalBlockFamily d
        ((localTensorFamilyAction d).smul τ z) =
      (localBlockFamilyAction d).smul τ
        (localTensorFamilyEquivLocalBlockFamily d z) := by
  funext i
  let _ :=
    decompositionGroupLocalUnitsAction
      (d i).base (d i).base_isNontrivial
      (d i).extension
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) (d i).extension.1
  let _ : SMul K (d i).extension.1.Completion :=
    hK.toSMul
  let _ :=
    AbsoluteValue.completionAlgebra
      (d i).base (d i).extension.1
      (d i).extension.2
  let _ : ∀ w' : AbsoluteValueExtension (d i).base L,
      Algebra (d i).base.Completion w'.1.Completion :=
    fun w' ↦ AbsoluteValue.completionAlgebra
      (d i).base w'.1 w'.2
  let _ :=
    localTensorUnitsAction (K := K) (L := L)
      (d i).base
  let _ : MulDistribMulAction (L ≃ₐ[K] L)
      (LocalPlaceBlock
        (d i).base (d i).base_isNontrivial
        (d i).extension) :=
    inducedMulDistribMulAction
      (absoluteValueDecompositionGroup K (d i).extension.1)
  change
    localTensorUnitsEquivLocalPlaceBlock
        (d i).base (d i).base_isNontrivial
        (d i).extension (τ • z i) =
      τ •
        localTensorUnitsEquivLocalPlaceBlock
          (d i).base (d i).base_isNontrivial
          (d i).extension (z i)
  exact localTensorUnitsEquivLocalPlaceBlock_smul
    (d i).base (d i).base_isNontrivial
    (d i).extension τ (z i)

theorem localTensorFamilyEquivLocalBlockFamily_symm_smul
    {ι : Type uι} (d : ι → LocalPlaceDatum K L)
    (τ : L ≃ₐ[K] L) (z : LocalBlockFamily d) :
    (localTensorFamilyEquivLocalBlockFamily d).symm
        ((localBlockFamilyAction d).smul τ z) =
      (localTensorFamilyAction d).smul τ
        ((localTensorFamilyEquivLocalBlockFamily d).symm z) := by
  apply (localTensorFamilyEquivLocalBlockFamily d).injective
  rw [localTensorFamilyEquivLocalBlockFamily_smul]
  simp

end FiniteTensorFamily

section UnramifiedLocalUnits

theorem unramifiedLocalIntegerUnitsHerbrand_subsingleton
    (k ell : Type)
    [Field k] [Field ell] [Algebra k ell]
    [FiniteDimensional k ell] [IsGalois k ell]
    [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [ValuativeRel ell] [UniformSpace ell]
    [IsUniformAddGroup ell]
    [IsNonarchimedeanLocalField ell]
    [Valuation.HasExtension
      (ValuativeRel.valuation k) (ValuativeRel.valuation ell)]
    [IsIntegralClosure 𝒪[ell] 𝒪[k] ell]
    [Module.Finite 𝒪[k] 𝒪[ell]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
      k ell]
    (g : Gal(ell / k))
    (hg : ∀ σ : Gal(ell / k),
      σ ∈ Subgroup.zpowers g) :
    letI :=
      galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure
        k ell
    Subsingleton
        (HerbrandH0 (Gal(ell / k)) 𝒪[ell]ˣ) ∧
      Subsingleton
        (HerbrandHMinusOne
          (Gal(ell / k)) 𝒪[ell]ˣ g) := by
  exact
    (unramified_units_tateCohomology_and_norm_surjective_for_generator
      k ell g hg).1

theorem unramifiedLocalIntegerUnitsHerbrand_subsingleton_frobenius
    (k ell : Type)
    [Field k] [Field ell] [Algebra k ell]
    [FiniteDimensional k ell] [IsGalois k ell]
    [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [ValuativeRel ell] [UniformSpace ell]
    [IsUniformAddGroup ell]
    [IsNonarchimedeanLocalField ell]
    [Valuation.HasExtension
      (ValuativeRel.valuation k) (ValuativeRel.valuation ell)]
    [IsIntegralClosure 𝒪[ell] 𝒪[k] ell]
    [Module.Finite 𝒪[k] 𝒪[ell]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
      k ell] :
    let φ := arithmeticFrobeniusOfUnramifiedValuation k ell
    letI :=
      galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure
        k ell
    Subsingleton
        (HerbrandH0 (Gal(ell / k)) 𝒪[ell]ˣ) ∧
      Subsingleton
        (HerbrandHMinusOne
          (Gal(ell / k)) 𝒪[ell]ˣ φ) := by
  exact
    (unramified_units_tateCohomology_and_norm_surjective
      k ell).1

section InducedOutsideSBlock

universe uG

variable {G : Type uG} [Group G] [Fintype G]

noncomputable def unramifiedInducedIntegerUnitsHerbrandH0Equiv
    (H : Subgroup G)
    (k ell : Type)
    [Field k] [Field ell] [Algebra k ell]
    [FiniteDimensional k ell]
    [ValuativeRel ell]
    [MulDistribMulAction (Gal(ell / k)) 𝒪[ell]ˣ]
    (e : H ≃* Gal(ell / k))
    (σ : G)
    (hσ : ∀ τ : G, τ ∈ Subgroup.zpowers σ) :
    letI : MulDistribMulAction H 𝒪[ell]ˣ :=
      MulDistribMulAction.compHom 𝒪[ell]ˣ e.toMonoidHom
    letI : Fintype H := Fintype.ofFinite H
    HerbrandH0 G (InducedModule (B := 𝒪[ell]ˣ) H) ≃*
      HerbrandH0 (Gal(ell / k)) 𝒪[ell]ˣ := by
  letI : MulDistribMulAction H 𝒪[ell]ˣ :=
    MulDistribMulAction.compHom 𝒪[ell]ˣ e.toMonoidHom
  letI : Fintype H := Fintype.ofFinite H
  exact
    (inducedHerbrandH0EquivOfFiniteCyclic H σ hσ).trans
      (herbrandH0CompMulEquiv (A := 𝒪[ell]ˣ) e)

noncomputable def unramifiedInducedIntegerUnitsHerbrandHMinusOneEquiv
    (H : Subgroup G)
    (k ell : Type)
    [Field k] [Field ell] [Algebra k ell]
    [FiniteDimensional k ell]
    [ValuativeRel ell]
    [MulDistribMulAction (Gal(ell / k)) 𝒪[ell]ˣ]
    (e : H ≃* Gal(ell / k))
    (σ : G)
    (hσ : ∀ τ : G, τ ∈ Subgroup.zpowers σ) :
    letI : MulDistribMulAction H 𝒪[ell]ˣ :=
      MulDistribMulAction.compHom 𝒪[ell]ˣ e.toMonoidHom
    letI : Fintype H := Fintype.ofFinite H
    HerbrandHMinusOne G
        (InducedModule (B := 𝒪[ell]ˣ) H) σ ≃*
      HerbrandHMinusOne (Gal(ell / k)) 𝒪[ell]ˣ
        (e (subgroupGeneratorOfGenerator H σ hσ)) := by
  letI : MulDistribMulAction H 𝒪[ell]ˣ :=
    MulDistribMulAction.compHom 𝒪[ell]ˣ e.toMonoidHom
  letI : Fintype H := Fintype.ofFinite H
  exact
    (inducedHerbrandHMinusOneEquivOfFiniteCyclic
      H σ hσ).trans
      (herbrandHMinusOneCompMulEquiv
        (A := 𝒪[ell]ˣ) e
        (subgroupGeneratorOfGenerator H σ hσ))

theorem unramifiedInducedIntegerUnitsHerbrand_subsingleton
    (H : Subgroup G)
    (k ell : Type)
    [Field k] [Field ell] [Algebra k ell]
    [FiniteDimensional k ell] [IsGalois k ell]
    [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [ValuativeRel ell] [UniformSpace ell]
    [IsUniformAddGroup ell]
    [IsNonarchimedeanLocalField ell]
    [Valuation.HasExtension
      (ValuativeRel.valuation k) (ValuativeRel.valuation ell)]
    [IsIntegralClosure 𝒪[ell] 𝒪[k] ell]
    [Module.Finite 𝒪[k] 𝒪[ell]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
      k ell]
    (e : H ≃* Gal(ell / k))
    (σ : G)
    (hσ : ∀ τ : G, τ ∈ Subgroup.zpowers σ) :
    letI : MulDistribMulAction (Gal(ell / k)) 𝒪[ell]ˣ :=
      galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure
        k ell
    letI : MulDistribMulAction H 𝒪[ell]ˣ :=
      MulDistribMulAction.compHom 𝒪[ell]ˣ e.toMonoidHom
    letI : Fintype H := Fintype.ofFinite H
    Subsingleton
        (HerbrandH0 G
          (InducedModule (B := 𝒪[ell]ˣ) H)) ∧
      Subsingleton
        (HerbrandHMinusOne G
          (InducedModule (B := 𝒪[ell]ˣ) H) σ) := by
  let _ : MulDistribMulAction (Gal(ell / k)) 𝒪[ell]ˣ :=
    galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure
      k ell
  let _ : MulDistribMulAction H 𝒪[ell]ˣ :=
    MulDistribMulAction.compHom 𝒪[ell]ˣ e.toMonoidHom
  let _ : Fintype H := Fintype.ofFinite H
  let δ := subgroupGeneratorOfGenerator H σ hσ
  have hδ : ∀ τ : Gal(ell / k),
      τ ∈ Subgroup.zpowers (e δ) := by
    intro τ
    have hmem :
        e.symm τ ∈ Subgroup.zpowers δ :=
      subgroupGeneratorOfGenerator_generates H σ hσ (e.symm τ)
    have himage :
        e (e.symm τ) ∈
          (Subgroup.zpowers δ).map e.toMonoidHom :=
      ⟨e.symm τ, hmem, rfl⟩
    rw [MonoidHom.map_zpowers] at himage
    simpa using himage
  have hlocal :=
    unramifiedLocalIntegerUnitsHerbrand_subsingleton
      k ell (e δ) hδ
  constructor
  · let E :=
      unramifiedInducedIntegerUnitsHerbrandH0Equiv
        H k ell e σ hσ
    exact
      ⟨fun x y ↦ E.injective
        (by exact @Subsingleton.elim _ hlocal.1 (E x) (E y))⟩
  · let E :=
      unramifiedInducedIntegerUnitsHerbrandHMinusOneEquiv
        H k ell e σ hσ
    exact
      ⟨fun x y ↦ E.injective
        (by exact @Subsingleton.elim _ hlocal.2 (E x) (E y))⟩

end InducedOutsideSBlock

end UnramifiedLocalUnits
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Completion.ChosenLocalization
section
open scoped NumberField Classical ValuativeRel NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

abbrev ChosenFinitePlaceBaseCompletion
    (w₀ : HeightOneSpectrum (𝓞 K)) :=
  (HeightOneSpectrum.adicAbv K w₀).Completion

noncomputable instance chosenFinitePlaceExtensionCompletionAlgebra
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    Algebra K
      (chosenFinitePlaceExtension (L := L) w₀).1.Completion :=
  AbsoluteValue.extensionCompletionAlgebra
    (K := K) (chosenFinitePlaceExtension (L := L) w₀).1

noncomputable instance chosenFinitePlaceExtensionCompletionSMul
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    SMul K
      (chosenFinitePlaceExtension (L := L) w₀).1.Completion :=
  (chosenFinitePlaceExtensionCompletionAlgebra
    (K := K) (L := L) w₀).toSMul

noncomputable instance chosenFinitePlaceCompletionAlgebra
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    Algebra
      (ChosenFinitePlaceBaseCompletion (K := K) w₀)
      (chosenFinitePlaceExtension (L := L) w₀).1.Completion :=
  AbsoluteValue.completionAlgebra
    (HeightOneSpectrum.adicAbv K w₀)
    (chosenFinitePlaceExtension (L := L) w₀).1
    (chosenFinitePlaceExtension (L := L) w₀).2

noncomputable instance chosenFinitePlaceBaseValued
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    Valued
      (ChosenFinitePlaceBaseCompletion (K := K) w₀) ℝ≥0 :=
  finitePlaceCompletionValued
    (HeightOneSpectrum.adicAbv K w₀)
    (HeightOneSpectrum.isNonarchimedean_adicAbv K w₀)

noncomputable instance chosenFinitePlaceBaseValuativeRel
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    ValuativeRel
      (ChosenFinitePlaceBaseCompletion (K := K) w₀) :=
  finitePlaceCompletionValuativeRel
    (HeightOneSpectrum.adicAbv K w₀)
    (HeightOneSpectrum.isNonarchimedean_adicAbv K w₀)

noncomputable instance chosenFinitePlaceLocalizedValued
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    Valued
      (ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) w₀) ℝ≥0 :=
  localizedCompletionFinitePlaceValued
    (HeightOneSpectrum.adicAbv K w₀)
    (chosenFinitePlaceExtension (L := L) w₀)
    (HeightOneSpectrum.isNonarchimedean_adicAbv K w₀)

noncomputable instance chosenFinitePlaceLocalizedValuativeRel
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    ValuativeRel
      (ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) w₀) :=
  localizedCompletionFinitePlaceValuativeRel
    (HeightOneSpectrum.adicAbv K w₀)
    (chosenFinitePlaceExtension (L := L) w₀)
    (HeightOneSpectrum.isNonarchimedean_adicAbv K w₀)

noncomputable instance
    chosenFinitePlaceLocalizedValuationHasExtension
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    Valuation.HasExtension
      (ValuativeRel.valuation
        (ChosenFinitePlaceBaseCompletion (K := K) w₀))
      (ValuativeRel.valuation
        (ChosenFinitePlaceLocalizedCompletion
          (K := K) (L := L) w₀)) :=
  localizedCompletionValuationHasExtension
    (HeightOneSpectrum.adicAbv K w₀)
    (chosenFinitePlaceExtension (L := L) w₀)
    (HeightOneSpectrum.isNonarchimedean_adicAbv K w₀)

noncomputable instance chosenFinitePlaceLocalizedIntegerAlgebra
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    Algebra
      𝒪[ChosenFinitePlaceBaseCompletion (K := K) w₀]
      (ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) w₀) :=
  Algebra.ofSubsemiring
    𝒪[ChosenFinitePlaceBaseCompletion (K := K) w₀]

noncomputable instance chosenFinitePlaceLocalizedIsIntegralClosure
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    IsIntegralClosure
      𝒪[ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) w₀]
      𝒪[ChosenFinitePlaceBaseCompletion (K := K) w₀]
      (ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) w₀) :=
  localizedCompletionIsIntegralClosureWithExtension
    (HeightOneSpectrum.adicAbv K w₀)
    (chosenFinitePlaceExtension (L := L) w₀)
    (RayClass.adicAbv_isNontrivial w₀)
    (HeightOneSpectrum.isNonarchimedean_adicAbv K w₀)

noncomputable instance
    chosenFinitePlaceBaseNontriviallyNormedField
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    NontriviallyNormedField
      (ChosenFinitePlaceBaseCompletion (K := K) w₀) :=
  absoluteValueExtension_completionNontriviallyNormedField
    (HeightOneSpectrum.adicAbv K w₀)
    (RayClass.adicAbv_isNontrivial w₀)

noncomputable instance chosenFinitePlaceBaseLocallyCompactSpace
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    LocallyCompactSpace
      (ChosenFinitePlaceBaseCompletion (K := K) w₀) :=
  AbsoluteValue.Completion.locallyCompactSpace
    (finitePlaceCompletionBaseMap_isometry w₀)

noncomputable instance chosenFinitePlaceBaseIsUltrametricDist
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    IsUltrametricDist
      (ChosenFinitePlaceBaseCompletion (K := K) w₀) :=
  completionIsUltrametricDist
    (HeightOneSpectrum.adicAbv K w₀)
    (HeightOneSpectrum.isNonarchimedean_adicAbv K w₀)

noncomputable instance
    chosenFinitePlaceBaseValuationIsNontrivial
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    (Valued.v :
      Valuation
        (ChosenFinitePlaceBaseCompletion (K := K) w₀)
        ℝ≥0).IsNontrivial :=
  (inferInstance :
    (NormedField.valuation
      (K := ChosenFinitePlaceBaseCompletion (K := K) w₀)).IsNontrivial)

noncomputable instance chosenFinitePlaceBaseValuationCompatible
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    (Valued.v :
      Valuation
        (ChosenFinitePlaceBaseCompletion (K := K) w₀)
        ℝ≥0).Compatible :=
  Valuation.Compatible.ofValuation _

noncomputable instance
    chosenFinitePlaceBaseValuativeRelIsNontrivial
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    ValuativeRel.IsNontrivial
      (ChosenFinitePlaceBaseCompletion (K := K) w₀) :=
  (ValuativeRel.isNontrivial_iff_isNontrivial
    (Valued.v :
      Valuation
        (ChosenFinitePlaceBaseCompletion (K := K) w₀)
        ℝ≥0)).2 inferInstance

noncomputable instance chosenFinitePlaceBaseIsValuativeTopology
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    IsValuativeTopology
      (ChosenFinitePlaceBaseCompletion (K := K) w₀) :=
  isValuativeTopology_of_valued_ofValuation
    (ChosenFinitePlaceBaseCompletion (K := K) w₀) ℝ≥0

noncomputable instance
    chosenFinitePlaceBaseIsNonarchimedeanLocalField
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    IsNonarchimedeanLocalField
      (ChosenFinitePlaceBaseCompletion (K := K) w₀) :=
  { toIsValuativeTopology := inferInstance
    toLocallyCompactSpace := inferInstance
    toIsNontrivial := inferInstance }

noncomputable instance chosenFinitePlaceCompletionFiniteDimensional
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    FiniteDimensional
      (ChosenFinitePlaceBaseCompletion (K := K) w₀)
      (chosenFinitePlaceExtension (L := L) w₀).1.Completion :=
  completionModuleFinite
    (HeightOneSpectrum.adicAbv K w₀)
    (RayClass.adicAbv_isNontrivial w₀)
    (chosenFinitePlaceExtension (L := L) w₀)

noncomputable instance chosenFinitePlaceCompletionContinuousSMul
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    ContinuousSMul
      (ChosenFinitePlaceBaseCompletion (K := K) w₀)
      (chosenFinitePlaceExtension (L := L) w₀).1.Completion :=
  continuousSMul_of_algebraMap _ _
    (AbsoluteValue.completionMap_isometry
      (HeightOneSpectrum.adicAbv K w₀)
      (chosenFinitePlaceExtension (L := L) w₀).1
      (chosenFinitePlaceExtension (L := L) w₀).2).continuous

noncomputable instance chosenFinitePlaceCompletionLocallyCompactSpace
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    LocallyCompactSpace
      (chosenFinitePlaceExtension (L := L) w₀).1.Completion :=
  LocallyCompactSpace.of_finiteDimensional_of_complete
    (ChosenFinitePlaceBaseCompletion (K := K) w₀)
    (chosenFinitePlaceExtension (L := L) w₀).1.Completion

noncomputable instance chosenFinitePlaceLocalizedFiniteDimensional
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    FiniteDimensional
      (ChosenFinitePlaceBaseCompletion (K := K) w₀)
      (ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) w₀) :=
  AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite
    (HeightOneSpectrum.adicAbv K w₀)
    (RayClass.adicAbv_isNontrivial w₀)
    (chosenFinitePlaceExtension (L := L) w₀)

noncomputable instance chosenFinitePlaceLocalizedIsGalois
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    IsGalois
      (ChosenFinitePlaceBaseCompletion (K := K) w₀)
      (ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) w₀) :=
  HilbertRamification.algebraicLocalization_isGalois
    (HeightOneSpectrum.adicAbv K w₀)
    (chosenFinitePlaceExtension (L := L) w₀)

noncomputable instance
    chosenFinitePlaceLocalizedLocallyCompactSpace
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    LocallyCompactSpace
      (ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) w₀) := by
  let e :
      ChosenFinitePlaceLocalizedCompletion
          (K := K) (L := L) w₀ ≃ᵢ
        (chosenFinitePlaceExtension (L := L) w₀).1.Completion :=
    { toEquiv :=
        (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
          (HeightOneSpectrum.adicAbv K w₀)
          (RayClass.adicAbv_isNontrivial w₀)
          (chosenFinitePlaceExtension (L := L) w₀)).toEquiv
      isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl }
  exact (e.toHomeomorph.locallyCompactSpace_iff).2 inferInstance

noncomputable instance chosenFinitePlaceLocalizedIsUltrametricDist
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    IsUltrametricDist
      (ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) w₀) :=
  localizedCompletionIsUltrametricDist
    (HeightOneSpectrum.adicAbv K w₀)
    (chosenFinitePlaceExtension (L := L) w₀)
    (HeightOneSpectrum.isNonarchimedean_adicAbv K w₀)

noncomputable instance chosenFinitePlaceLocalizedValuationCompatible
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    (Valued.v :
      Valuation
        (ChosenFinitePlaceLocalizedCompletion
          (K := K) (L := L) w₀)
        ℝ≥0).Compatible :=
  Valuation.Compatible.ofValuation _

noncomputable instance
    chosenFinitePlaceLocalizedValuationIsNontrivial
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    (ValuativeRel.valuation
      (ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) w₀)).IsNontrivial :=
  Valuation.IsNontrivial.of_hasExtension
    (ValuativeRel.valuation
      (ChosenFinitePlaceBaseCompletion (K := K) w₀))
    (ValuativeRel.valuation
      (ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) w₀))

noncomputable instance
    chosenFinitePlaceLocalizedValuativeRelIsNontrivial
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    ValuativeRel.IsNontrivial
      (ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) w₀) :=
  (ValuativeRel.isNontrivial_iff_isNontrivial
    (ValuativeRel.valuation
      (ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) w₀))).2 inferInstance

noncomputable instance chosenFinitePlaceLocalizedIsValuativeTopology
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    IsValuativeTopology
      (ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) w₀) :=
  isValuativeTopology_of_valued_ofValuation
    (ChosenFinitePlaceLocalizedCompletion
      (K := K) (L := L) w₀) ℝ≥0

noncomputable instance
    chosenFinitePlaceLocalizedIsNonarchimedeanLocalField
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    IsNonarchimedeanLocalField
      (ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) w₀) :=
  { toIsValuativeTopology := inferInstance
    toLocallyCompactSpace := inferInstance
    toIsNontrivial := inferInstance }

noncomputable instance chosenFinitePlaceLocalizedIntegerModuleFinite
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    Module.Finite
      𝒪[ChosenFinitePlaceBaseCompletion (K := K) w₀]
      𝒪[ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) w₀] := by
  let : Algebra.IsSeparable
      (ChosenFinitePlaceBaseCompletion (K := K) w₀)
      (ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) w₀) :=
    (chosenFinitePlaceLocalizedIsGalois (K := K) (L := L) w₀).to_isSeparable
  exact integerRing_moduleFinite_of_isIntegralClosure
    (ChosenFinitePlaceBaseCompletion (K := K) w₀)
    (ChosenFinitePlaceLocalizedCompletion
      (K := K) (L := L) w₀)

noncomputable def ChosenFinitePlaceIsUnramified
    (w₀ : HeightOneSpectrum (𝓞 K)) : Prop :=
  IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
    (ChosenFinitePlaceBaseCompletion (K := K) w₀)
    (ChosenFinitePlaceLocalizedCompletion
      (K := K) (L := L) w₀)
end
end


-- Catalan.Density.InertiaRestrictions
section
open NumberField
noncomputable section
namespace Catalan.A3
variable (K A B L : Type*) [Field K] [NumberField K]
variable [Field A] [NumberField A] [Field B] [NumberField B] [Field L] [NumberField L]
variable [Algebra K A] [Algebra K B] [Algebra K L] [Algebra A L] [Algebra B L]
variable [IsScalarTower K A L] [IsScalarTower K B L] [Normal K A] [Normal K B]

lemma inertiaTrivial_of_restrictions
    (hgen : ∀ σ : L ≃ₐ[K] L, σ.restrictNormal A = 1 → σ.restrictNormal B = 1 → σ = 1)
    (P : Ideal (𝓞 L))
    (hA : InertiaTrivial K A (P.under (𝓞 A)))
    (hB : InertiaTrivial K B (P.under (𝓞 B))) :
    InertiaTrivial K L P := by
  intro σ _ hσ
  have hdiffA (x : 𝓞 A) : integralAut (σ.restrictNormal A) x - x ∈ P.under (𝓞 A) := by
    rw [Ideal.mem_under, map_sub]
    have hcompat : algebraMap (𝓞 A) (𝓞 L) (integralAut (σ.restrictNormal A) x) =
        integralAut σ (algebraMap (𝓞 A) (𝓞 L) x) := by
      apply RingOfIntegers.coe_injective
      change algebraMap A L (σ.restrictNormal A (x : A)) = σ (algebraMap A L (x : A))
      exact σ.restrictNormal_commutes A (x : A)
    rw [hcompat]
    exact hσ (algebraMap (𝓞 A) (𝓞 L) x)
  have hdiffB (x : 𝓞 B) : integralAut (σ.restrictNormal B) x - x ∈ P.under (𝓞 B) := by
    rw [Ideal.mem_under, map_sub]
    have hcompat : algebraMap (𝓞 B) (𝓞 L) (integralAut (σ.restrictNormal B) x) =
        integralAut σ (algebraMap (𝓞 B) (𝓞 L) x) := by
      apply RingOfIntegers.coe_injective
      change algebraMap B L (σ.restrictNormal B (x : B)) = σ (algebraMap B L (x : B))
      exact σ.restrictNormal_commutes B (x : B)
    rw [hcompat]
    exact hσ (algebraMap (𝓞 B) (𝓞 L) x)
  apply hgen σ
  · apply hA (σ.restrictNormal A) _ hdiffA
    intro x
    constructor
    · intro hx
      simpa only [sub_sub_cancel] using (P.under (𝓞 A)).sub_mem hx (hdiffA x)
    · intro hx
      simpa only [sub_add_cancel] using (P.under (𝓞 A)).add_mem (hdiffA x) hx
  · apply hB (σ.restrictNormal B) _ hdiffB
    intro x
    constructor
    · intro hx
      simpa only [sub_sub_cancel] using (P.under (𝓞 B)).sub_mem hx (hdiffB x)
    · intro hx
      simpa only [sub_add_cancel] using (P.under (𝓞 B)).add_mem (hdiffB x) hx

end Catalan.A3
end
end


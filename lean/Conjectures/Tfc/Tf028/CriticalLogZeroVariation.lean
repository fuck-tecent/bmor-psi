import Conjectures.Tfc.Tf028.CriticalLogQuotientVariation
import Mathlib.Analysis.Calculus.LocalExtr.Basic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual original finite-alpha one-sided density zero variation

F045 / TF028, source Section 2 before (2.1). All beta>1 are retained.
Actual zero-support integral moment laws precede the derivative; the beta
moment has genuine derivative zero at insertion time zero. The frozen
finite-pair interaction jet and the SAME actual two-moment gauge derive
right-side local maximality, rather than assume an extremum or limit.
Mathlib's positive tangent cone theorem supplies the one-sided sign.
There is no density L2, positive-level, support or zero-law premise.
See zero-complementarity-reuse-interfaces-v1.md for the exact paid reuse.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

/-- A true integral identity on the legal insertion side, including beta<2. -/
theorem localLq_zero_set_indicator {N : ℕ} {rho : Profile N} {r t : ℝ}
    (hr : 0 < r) (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N))
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞)
    (hzero : ∀ᵐ x ∂lebesgue N, x ∈ S → rho x = 0) (ht : 0 ≤ t) :
    localLq (N := N) r (CriticalProfile.indicatorPerturbation rho S t) =
      localLq (N := N) r rho + t ^ r * (lebesgue N).real S := by
  have hI : Integrable (TfcTf000.absPow (N := N) r rho) (lebesgue N) := by
    change Integrable (fun x : Space N => |rho x| ^ r) (lebesgue N)
    simpa only [TfcTf000.absPow, Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
      hrho.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
  have hpatch : Integrable (S.indicator (fun _x : Space N => t ^ r)) (lebesgue N) :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hSf)
  have hpoint : (TfcTf000.absPow (N := N) r (CriticalProfile.indicatorPerturbation rho S t)) =ᵐ[lebesgue N]
      (fun x : Space N => TfcTf000.absPow (N := N) r rho x + S.indicator (fun _ => t ^ r) x) := by
    filter_upwards [hzero] with x hxzero
    change |rho x + t * S.indicator (fun _ : Space N => (1 : ℝ)) x| ^ r =
      |rho x| ^ r + S.indicator (fun _ : Space N => t ^ r) x
    by_cases hx : x ∈ S
    · simp only [indicator_of_mem hx, hxzero hx, mul_one, zero_add, abs_zero,
        Real.zero_rpow hr.ne', zero_add, abs_of_nonneg ht]
    · simp only [indicator_of_notMem hx, mul_zero, add_zero]
  calc
    _ = ∫ x : Space N, TfcTf000.absPow (N := N) r rho x +
        S.indicator (fun _ => t ^ r) x ∂lebesgue N := integral_congr_ae hpoint
    _ = localLq (N := N) r rho +
        (∫ x : Space N, S.indicator (fun _ => t ^ r) x ∂lebesgue N) := integral_add hI hpatch
    _ = _ := by
      rw [integral_indicator hS, setIntegral_const]
      simp only [smul_eq_mul, mul_comm]

/-- On t>=0 this is proved equal to the ACTUAL original moment quotient.
Its global scalar extension is used only to obtain the right-side jet. -/
def zeroSetTrialQuotient (N : ℕ) (beta epsilon : ℝ) (rho : Profile N)
    (S : Set (Space N)) (t : ℝ) : ℝ :=
  CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon)
      (CriticalProfile.indicatorPerturbation rho S t) /
    ((1 + t * (lebesgue N).real S) ^ densityMassExponent N beta epsilon *
      (1 + t ^ beta * (lebesgue N).real S) ^ densityLocalExponent N beta epsilon)

/-- Both actual source moments are identified before any quotient variation. -/
theorem DensityClass.zeroSetTrialQuotient_eq_actual {N : ℕ} {beta epsilon t : ℝ}
    {rho : Profile N} (hrho : DensityClass N beta rho) (hb : 1 < beta)
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞)
    (hzero : ∀ᵐ x ∂lebesgue N, x ∈ S → rho x = 0) (ht : 0 ≤ t) :
    zeroSetTrialQuotient N beta epsilon rho S t =
      densityRestoringQuotient N beta epsilon (CriticalProfile.indicatorPerturbation rho S t) := by
  have h1 : MemLp rho (ENNReal.ofReal (1 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_one] using hrho.memLp_one
  have hA := localLq_zero_set_indicator (by norm_num : (0 : ℝ) < 1) h1 hS hSf hzero ht
  have hB := localLq_zero_set_indicator (zero_lt_one.trans hb) hrho.memLp_beta hS hSf hzero ht
  rw [hrho.localLq_one_eq_one, Real.rpow_one] at hA
  rw [hrho.beta_moment] at hB
  unfold zeroSetTrialQuotient densityRestoringQuotient densityTrialDenominator
  rw [hA, hB]

/-- The actual numerator jet and genuine beta>1 zero-power derivative
pay the right-side quotient jet without assuming an integral limit. -/
theorem DensityClass.zeroSetTrialQuotient_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hrho : DensityClass N beta rho) {S : Set (Space N)}
    (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞) :
    HasDerivAt (zeroSetTrialQuotient N beta epsilon rho S)
      (2 * (∫ x in S, SmallSetInteraction.densityPotential N ((N : ℝ) - epsilon) rho x ∂lebesgue N) -
        CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) rho *
          densityMassExponent N beta epsilon * (lebesgue N).real S) 0 := by
  let m : ℝ := (lebesgue N).real S
  let a : ℝ := densityMassExponent N beta epsilon
  let b : ℝ := densityLocalExponent N beta epsilon
  let A : ℝ → ℝ := fun t => 1 + t * m
  let B : ℝ → ℝ := fun t => 1 + t ^ beta * m
  have hpow : HasDerivAt (fun t : ℝ => t ^ beta) 0 0 := by
    simpa only [Real.zero_rpow (sub_pos.mpr hb).ne', mul_zero] using
      (Real.hasDerivAt_rpow_const (x := 0) (p := beta) (Or.inr hb.le))
  have hA : HasDerivAt A m 0 := by
    convert (hasDerivAt_const 0 (1 : ℝ)).add ((hasDerivAt_id 0).mul_const m) using 1 <;>
      first | rfl | ring
  have hB : HasDerivAt B 0 0 := by
    convert (hasDerivAt_const 0 (1 : ℝ)).add (hpow.mul_const m) using 1 <;>
      first | rfl | ring
  have hAz : A 0 = 1 := by dsimp only [A]; ring
  have hBz : B 0 = 1 := by
    dsimp only [B]
    rw [Real.zero_rpow (zero_lt_one.trans hb).ne']
    ring
  have hAp : HasDerivAt (fun t => A t ^ a) (a * m) 0 := by
    have h := hA.rpow_const (p := a) (Or.inl (by rw [hAz]; norm_num))
    convert h using 1 <;> first | rfl | (simp only [hAz, Real.one_rpow, mul_one]; ring)
  have hBp : HasDerivAt (fun t => B t ^ b) 0 0 := by
    have h := hB.rpow_const (p := b) (Or.inl (by rw [hBz]; norm_num))
    convert h using 1 <;> first | rfl | simp only [zero_mul]
  let den : ℝ → ℝ := fun t => A t ^ a * B t ^ b
  have hden : HasDerivAt den (a * m) 0 := by
    convert hAp.mul hBp using 1 <;> first | rfl |
      simp only [hAz, hBz, Real.one_rpow, mul_one, mul_zero, add_zero]
  have hdenz : den 0 = 1 := by simp only [den, hAz, hBz, Real.one_rpow, one_mul]
  have hnum := rieszDensityEnergy_indicator_hasDerivAt_zero hN hb he hedual
    hrho.nonnegative hrho.memLp_one hrho.memLp_beta hS hSf
  have hquot := hnum.fun_div hden (by rw [hdenz]; norm_num)
  change HasDerivAt (zeroSetTrialQuotient N beta epsilon rho S) _ 0 at hquot
  convert hquot using 1 <;> first | rfl |
    (simp only [CriticalProfile.indicatorPerturbation_zero, hdenz,
      mul_one, one_pow, div_one, a, m]; ring)

/-- The same true density gauge and full nonradial supremum derive
one-sided local maximality; no negative insertion is asserted legal. -/
theorem DensityClass.zeroSetTrialQuotient_isLocalMaxOn {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hrho : DensityClass N beta rho)
    (hmax : rawDensityEnergy epsilon rho = unitDensitySupremum N beta epsilon)
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞)
    (hzero : ∀ᵐ x ∂lebesgue N, x ∈ S → rho x = 0) :
    IsLocalMaxOn (zeroSetTrialQuotient N beta epsilon rho S) (Ici 0) 0 := by
  let Gamma : ℝ := rieszConstant N ((N : ℝ) - epsilon)
  have heN := epsilon_lt_dimension_of_dual hb he hedual
  have hGamma : 0 < Gamma := rieszConstant_pos (sub_pos.mpr heN) (sub_lt_self _ he)
  have hnum := rieszDensityEnergy_indicator_hasDerivAt_zero hN hb he hedual
    hrho.nonnegative hrho.memLp_one hrho.memLp_beta hS hSf
  have hE0 : 0 < CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon)
      (CriticalProfile.indicatorPerturbation rho S 0) := by
    rw [CriticalProfile.indicatorPerturbation_zero, rieszDensityEnergy_eq_gamma_raw, hmax]
    exact mul_pos hGamma (unitDensitySupremum_pos hN hb he hedual)
  have hEpos : ∀ᶠ t in 𝓝 (0 : ℝ),
      0 < CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon)
        (CriticalProfile.indicatorPerturbation rho S t) :=
    hnum.continuousAt.tendsto.eventually (lt_mem_nhds hE0)
  have hvalue : zeroSetTrialQuotient N beta epsilon rho S 0 =
      Gamma * unitDensitySupremum N beta epsilon := by
    simp only [zeroSetTrialQuotient, CriticalProfile.indicatorPerturbation_zero,
      zero_mul, add_zero, Real.zero_rpow (zero_lt_one.trans hb).ne',
      Real.one_rpow, one_mul, div_one]
    calc
      _ = Gamma * rawDensityEnergy epsilon rho := rieszDensityEnergy_eq_gamma_raw epsilon rho
      _ = Gamma * unitDensitySupremum N beta epsilon := congrArg (fun e : ℝ => Gamma * e) hmax
  change ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0,
    zeroSetTrialQuotient N beta epsilon rho S t ≤ zeroSetTrialQuotient N beta epsilon rho S 0
  filter_upwards [hEpos.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hEt ht
  have ht0 : 0 ≤ t := ht
  have hNN : NonnegativeAE (CriticalProfile.indicatorPerturbation rho S t) := by
    filter_upwards [hrho.nonnegative] with x hx
    change 0 ≤ rho x at hx
    change 0 ≤ rho x + t * CriticalProfile.densityIndicator S x
    exact add_nonneg hx (mul_nonneg ht0 (CriticalProfile.densityIndicator_nonnegative S x))
  have h1 : MemLp (CriticalProfile.indicatorPerturbation rho S t) 1 (lebesgue N) :=
    hrho.memLp_one.add ((CriticalProfile.densityIndicator_memLp hS hSf 1).const_smul t)
  have hbeta : MemLp (CriticalProfile.indicatorPerturbation rho S t)
      (ENNReal.ofReal beta) (lebesgue N) :=
    hrho.memLp_beta.add ((CriticalProfile.densityIndicator_memLp hS hSf _).const_smul t)
  have hRawPos : 0 < rawDensityEnergy epsilon (CriticalProfile.indicatorPerturbation rho S t) := by
    rw [rieszDensityEnergy_eq_gamma_raw] at hEt
    by_contra! hnonpos
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hGamma.le hnonpos)) hEt
  obtain ⟨_hApos, _hBpos, hgauge, hrestored⟩ :=
    densityGauge_data hN hb he hedual hNN h1 hbeta hRawPos
  rw [hrho.zeroSetTrialQuotient_eq_actual hb hS hSf hzero ht0, hvalue]
  calc
    densityRestoringQuotient N beta epsilon (CriticalProfile.indicatorPerturbation rho S t) =
        Gamma * rawDensityEnergy epsilon (CriticalProfile.indicatorPerturbation rho S t) /
          densityTrialDenominator N beta epsilon
            (localLq 1 (CriticalProfile.indicatorPerturbation rho S t))
            (localLq beta (CriticalProfile.indicatorPerturbation rho S t)) := by
      rw [densityRestoringQuotient, rieszDensityEnergy_eq_gamma_raw]
    _ = Gamma * (rawDensityEnergy epsilon (CriticalProfile.indicatorPerturbation rho S t) /
          densityTrialDenominator N beta epsilon
            (localLq 1 (CriticalProfile.indicatorPerturbation rho S t))
            (localLq beta (CriticalProfile.indicatorPerturbation rho S t))) := mul_div_assoc _ _ _
    _ = Gamma * rawDensityEnergy epsilon
        (densityGauge beta epsilon (CriticalProfile.indicatorPerturbation rho S t)) :=
      congrArg (fun e : ℝ => Gamma * e) hrestored.symm
    _ ≤ Gamma * unitDensitySupremum N beta epsilon :=
      mul_le_mul_of_nonneg_left
        (hgauge.rawDensityEnergy_le_unitDensitySupremum hN hb he hedual) hGamma.le

/-- The genuine density zero-set residual, before any AE conclusion. -/
def zeroDensityResidual (N : ℕ) (beta epsilon : ℝ) (rho : Profile N) : Profile N :=
  fun x => CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) rho *
      densityMassExponent N beta epsilon -
    2 * SmallSetInteraction.densityPotential N ((N : ℝ) - epsilon) rho x

/-- Actual finite-set integrability and the one-sided first-variation sign.
These are the needed inputs of Mathlib's AE inequality criterion. -/
theorem DensityClass.zeroResidual_integrableOn_and_integral_nonneg {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hrho : DensityClass N beta rho)
    (hmax : rawDensityEnergy epsilon rho = unitDensitySupremum N beta epsilon)
    {S : Set (Space N)} (hS : MeasurableSet S) (hSf : lebesgue N S ≠ ∞)
    (hzero : ∀ᵐ x ∂lebesgue N, x ∈ S → rho x = 0) :
    IntegrableOn (zeroDensityResidual N beta epsilon rho) S (lebesgue N) ∧
      0 ≤ ∫ x in S, zeroDensityResidual N beta epsilon rho x ∂lebesgue N := by
  let D : ℝ := CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) rho
  let a : ℝ := densityMassExponent N beta epsilon
  let V : Profile N := SmallSetInteraction.densityPotential N ((N : ℝ) - epsilon) rho
  have hV : IntegrableOn V S (lebesgue N) :=
    (indicator_mixed_pair_eq_setPotential hN hb he hedual hrho.nonnegative
      hrho.memLp_one hrho.memLp_beta hS hSf).1
  have hconst : IntegrableOn (fun _x : Space N => D * a) S (lebesgue N) := integrableOn_const hSf
  have hres : IntegrableOn (zeroDensityResidual N beta epsilon rho) S (lebesgue N) :=
    hconst.sub (hV.const_mul 2)
  have hjet := hrho.zeroSetTrialQuotient_hasDerivAt_zero hN hb he hedual hS hSf
  have hmaxOn := hrho.zeroSetTrialQuotient_isLocalMaxOn hN hb he hedual hmax hS hSf hzero
  have hcone : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) (0 : ℝ) := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [zero_add, segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 1)]
    intro z hz
    exact hz.1
  have hsign := hmaxOn.hasFDerivWithinAt_nonpos hjet.hasFDerivAt.hasFDerivWithinAt hcone
  have hslope : 2 * (∫ x in S, V x ∂lebesgue N) - D * a * (lebesgue N).real S ≤ 0 := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply_one] using hsign
  have hIntegral : (∫ x in S, zeroDensityResidual N beta epsilon rho x ∂lebesgue N) =
      D * a * (lebesgue N).real S - 2 * (∫ x in S, V x ∂lebesgue N) := by
    change (∫ x in S, (D * a - 2 * V x) ∂lebesgue N) = _
    rw [integral_sub hconst (hV.const_mul 2), setIntegral_const, integral_const_mul]
    simp only [smul_eq_mul, mul_comm]
  refine ⟨hres, ?_⟩
  rw [hIntegral]
  linarith only [hslope]

end TfcTf000.CriticalLog

import Conjectures.Erdos.P1038.Part008L

section
open Filter MeasureTheory Set
open scoped Topology
namespace Erdos1038
noncomputable section
set_option maxHeartbeats 800000 in
lemma platformPoissonKernel_nonneg {rho theta : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    0 ≤ platformPoissonKernel rho theta := by
  unfold platformPoissonKernel
  exact div_nonneg (by nlinarith [sq_nonneg rho])
    (platformPoissonKernel_den_pos hrho0 hrho1).le
set_option maxHeartbeats 800000 in
lemma integral_platformPoissonKernel_reflected {rho : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    (∫ theta in 0..Real.pi,
        platformPoissonKernel rho (Real.pi - theta)) = Real.pi := by
  rw [intervalIntegral.integral_comp_sub_left]
  simpa using! integral_platformPoissonKernel hrho0 hrho1
set_option maxHeartbeats 800000 in
theorem tendsto_platformPoissonEndpointIntegral
    {F : ℝ → ℝ}
    (hFmeas : Measurable F)
    (hFint : IntervalIntegrable F volume 0 Real.pi)
    (hFcont : ContinuousWithinAt F (Icc (0 : ℝ) Real.pi) Real.pi)
    {lambda : ℕ → ℝ}
    (hlambda0 : ∀ n, 0 ≤ lambda n)
    (hlambda1 : ∀ n, lambda n < 1)
    (hlambda : Tendsto lambda atTop (nhds 1)) :
    Tendsto
      (fun n ↦ (1 / Real.pi) *
        ∫ theta in 0..Real.pi,
          F theta * platformPoissonKernel (lambda n) (Real.pi - theta))
      atTop (nhds (F Real.pi)) := by
  rw [Metric.tendsto_atTop]
  intro epsilon hepsilon
  let eta := epsilon / 4
  have heta : 0 < eta := by
    dsimp only [eta]
    positivity
  obtain ⟨delta, hdelta, hcontinuous⟩ :=
    (Metric.continuousWithinAt_iff.mp hFcont) eta heta
  let width := min (delta / 2) (Real.pi / 2)
  let cut := Real.pi - width
  have hwidth : 0 < width := by
    dsimp only [width]
    exact lt_min (half_pos hdelta) (half_pos Real.pi_pos)
  have hwidthDelta : width < delta := by
    dsimp only [width]
    exact (min_le_left _ _).trans_lt (half_lt_self hdelta)
  have hwidthPi : width ≤ Real.pi := by
    dsimp only [width]
    exact (min_le_right _ _).trans (half_le_self Real.pi_pos.le)
  have hcut0 : 0 ≤ cut := by
    dsimp only [cut]
    linarith
  have hcutPi : cut < Real.pi := by
    dsimp only [cut]
    linarith
  have hcutPiLe : cut ≤ Real.pi := hcutPi.le
  have hwidthMem : width ∈ Icc (0 : ℝ) Real.pi :=
    ⟨hwidth.le, hwidthPi⟩
  have hcosWidth : 0 < 1 - Real.cos width := by
    have hcoslt : Real.cos width < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hwidthMem hwidth
    simpa only [Real.cos_zero] using! sub_pos.mpr hcoslt
  have herrorInt : IntervalIntegrable (fun theta ↦ F theta - F Real.pi)
      volume 0 Real.pi := hFint.sub intervalIntegrable_const
  have hhalf : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ lambda n := by
    have hnhds : Ioi (1 / 2 : ℝ) ∈ nhds (1 : ℝ) :=
      Ioi_mem_nhds (by norm_num)
    filter_upwards [hlambda.eventually hnhds] with n hn
    exact hn.le
  let farTerm : ℕ → ℝ → ℝ := fun n theta ↦
    (F theta - F Real.pi) *
      platformPoissonKernel (lambda n) (Real.pi - theta)
  let farBound : ℝ → ℝ := fun theta ↦
    (1 / (1 - Real.cos width)) * |F theta - F Real.pi|
  have hfarMeas : ∀ᶠ n : ℕ in atTop,
      AEStronglyMeasurable (farTerm n)
        (volume.restrict (uIoc (0 : ℝ) cut)) := by
    apply Eventually.of_forall
    intro n
    apply Measurable.aestronglyMeasurable
    dsimp only [farTerm]
    exact (hFmeas.sub measurable_const).mul (by
      unfold platformPoissonKernel
      fun_prop)
  have hfarBound : ∀ᶠ n : ℕ in atTop, ∀ᵐ theta ∂volume,
      theta ∈ uIoc (0 : ℝ) cut →
        ‖farTerm n theta‖ ≤ farBound theta := by
    filter_upwards [hhalf] with n hn
    filter_upwards with theta
    intro htheta
    rw [uIoc_of_le hcut0] at htheta
    have htheta0 : 0 ≤ theta := htheta.1.le
    have hthetaCut : theta ≤ cut := htheta.2
    have ht0 : 0 ≤ Real.pi - theta := by linarith
    have htPi : Real.pi - theta ≤ Real.pi := by linarith
    have hwidthT : width ≤ Real.pi - theta := by
      dsimp only [cut] at hthetaCut
      linarith
    have hcos : Real.cos (Real.pi - theta) ≤ Real.cos width :=
      Real.cos_le_cos_of_nonneg_of_le_pi hwidth.le htPi hwidthT
    have hr0 := hlambda0 n
    have hr1 := hlambda1 n
    have hdenPos := platformPoissonKernel_den_pos
      (θ := Real.pi - theta) hr0 hr1
    have hdenLower :
        1 - Real.cos width ≤
          1 - 2 * lambda n * Real.cos (Real.pi - theta) + lambda n ^ 2 := by
      have htwor : 1 ≤ 2 * lambda n := by linarith
      have honeCos : 0 ≤ 1 - Real.cos (Real.pi - theta) :=
        sub_nonneg.mpr (Real.cos_le_one _)
      have hfactor :
          1 - Real.cos width ≤
            2 * lambda n * (1 - Real.cos (Real.pi - theta)) := by
        calc
          1 - Real.cos width ≤ 1 - Real.cos (Real.pi - theta) := by
            linarith
          _ ≤ 2 * lambda n * (1 - Real.cos (Real.pi - theta)) := by
            nlinarith
      nlinarith [sq_nonneg (1 - lambda n)]
    have hnum1 : 1 - lambda n ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (lambda n)]
    have hkernelBound :
        platformPoissonKernel (lambda n) (Real.pi - theta) ≤
          1 / (1 - Real.cos width) := by
      unfold platformPoissonKernel
      apply (div_le_div_iff₀ hdenPos hcosWidth).2
      calc
        (1 - lambda n ^ 2) * (1 - Real.cos width) ≤
            1 * (1 - Real.cos width) :=
          mul_le_mul_of_nonneg_right hnum1 hcosWidth.le
        _ = 1 - Real.cos width := one_mul _
        _ ≤ 1 *
            (1 - 2 * lambda n * Real.cos (Real.pi - theta) +
              lambda n ^ 2) := by simpa using! hdenLower
    have hkernel0 := platformPoissonKernel_nonneg
      (theta := Real.pi - theta) hr0 hr1
    dsimp only [farTerm, farBound]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hkernel0]
    calc
      |F theta - F Real.pi| *
          platformPoissonKernel (lambda n) (Real.pi - theta) ≤
          |F theta - F Real.pi| * (1 / (1 - Real.cos width)) :=
        mul_le_mul_of_nonneg_left hkernelBound (abs_nonneg _)
      _ = 1 / (1 - Real.cos width) * |F theta - F Real.pi| := by
        ring
  have hfarBoundInt : IntervalIntegrable farBound volume 0 cut := by
    have hsubset : uIcc (0 : ℝ) cut ⊆ uIcc (0 : ℝ) Real.pi := by
      rw [uIcc_of_le hcut0, uIcc_of_le Real.pi_pos.le]
      exact Icc_subset_Icc le_rfl hcutPiLe
    dsimp only [farBound]
    exact (herrorInt.mono_set hsubset).abs.const_mul
      (1 / (1 - Real.cos width))
  have hfarPointwise : ∀ᵐ theta ∂volume,
      theta ∈ uIoc (0 : ℝ) cut →
        Tendsto (fun n ↦ farTerm n theta) atTop (nhds 0) := by
    filter_upwards with theta
    intro htheta
    rw [uIoc_of_le hcut0] at htheta
    have htheta0 : 0 < theta := htheta.1
    have hthetaCut : theta ≤ cut := htheta.2
    have ht0 : 0 < Real.pi - theta := by linarith
    have htPi : Real.pi - theta ≤ Real.pi := by linarith
    have hcoslt : Real.cos (Real.pi - theta) < 1 := by
      have := Real.strictAntiOn_cos
        ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht0.le, htPi⟩ ht0
      simpa only [Real.cos_zero] using! this
    have hdenLimit : 1 - 2 * Real.cos (Real.pi - theta) + 1 ≠ 0 := by
      nlinarith
    have hnumTendsto : Tendsto
        (fun n ↦ 1 - lambda n ^ 2) atTop (nhds 0) := by
      convert! tendsto_const_nhds.sub (hlambda.pow 2) using 1
      all_goals norm_num
    have hdenTendsto : Tendsto
        (fun n ↦ 1 - 2 * lambda n * Real.cos (Real.pi - theta) +
          lambda n ^ 2)
        atTop (nhds (1 - 2 * Real.cos (Real.pi - theta) + 1)) := by
      convert!
        (tendsto_const_nhds.sub
          ((tendsto_const_nhds.mul hlambda).mul tendsto_const_nhds)).add
            (hlambda.pow 2) using 1
      all_goals norm_num
    have hkernelTendsto : Tendsto
        (fun n ↦ platformPoissonKernel (lambda n) (Real.pi - theta))
        atTop (nhds 0) := by
      unfold platformPoissonKernel
      simpa using! hnumTendsto.div hdenTendsto hdenLimit
    dsimp only [farTerm]
    simpa using! (tendsto_const_nhds.mul hkernelTendsto)
  have hfarTendsto : Tendsto
      (fun n ↦ ∫ theta in 0..cut, farTerm n theta)
      atTop (nhds 0) := by
    simpa using! intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      farBound hfarMeas hfarBound hfarBoundInt hfarPointwise
  have hfarSmall : ∀ᶠ n : ℕ in atTop,
      |∫ theta in 0..cut, farTerm n theta| < eta * Real.pi := by
    have hball := hfarTendsto.eventually
      (Metric.ball_mem_nhds 0 (mul_pos heta Real.pi_pos))
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using! hball
  obtain ⟨N, hN⟩ := (eventually_atTop.1 hfarSmall)
  refine ⟨N, ?_⟩
  intro n hn
  have hfarSmallN := hN n hn
  have hr0 := hlambda0 n
  have hr1 := hlambda1 n
  let reflectedKernel : ℝ → ℝ := fun theta ↦
    platformPoissonKernel (lambda n) (Real.pi - theta)
  have hreflectedContinuous : Continuous reflectedKernel := by
    dsimp only [reflectedKernel]
    unfold platformPoissonKernel
    apply Continuous.div
    · fun_prop
    · have hDen : Continuous (fun theta : ℝ =>
          1 - 2 * lambda n * Real.cos (Real.pi - theta) + (lambda n) ^ 2) :=
        (continuous_const.sub
          (continuous_const.mul (Real.continuous_cos.comp
              (continuous_const.sub continuous_id)))).add continuous_const
      exact hDen
    · intro theta
      exact (platformPoissonKernel_den_pos
        (θ := Real.pi - theta) hr0 hr1).ne'
  have hreflectedInt : IntervalIntegrable reflectedKernel volume 0 Real.pi :=
    hreflectedContinuous.intervalIntegrable 0 Real.pi
  have hreflectedNonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) Real.pi)]
      reflectedKernel := by
    filter_upwards with theta
    exact platformPoissonKernel_nonneg hr0 hr1
  have hnearMass :
      (∫ theta in cut..Real.pi, reflectedKernel theta) ≤ Real.pi := by
    calc
      (∫ theta in cut..Real.pi, reflectedKernel theta) ≤
          ∫ theta in 0..Real.pi, reflectedKernel theta :=
        intervalIntegral.integral_mono_interval hcut0 hcutPiLe le_rfl
          hreflectedNonneg hreflectedInt
      _ = Real.pi := integral_platformPoissonKernel_reflected hr0 hr1
  have hnearContinuity : ∀ theta ∈ Icc cut Real.pi,
      |F theta - F Real.pi| < eta := by
    intro theta htheta
    have hthetaCut : cut ≤ theta := htheta.1
    have hthetaFull : theta ∈ Icc (0 : ℝ) Real.pi :=
      ⟨hcut0.trans htheta.1, htheta.2⟩
    have hdist : dist theta Real.pi < delta := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htheta.2)]
      dsimp only [cut] at hthetaCut
      linarith
    simpa only [Real.dist_eq] using! hcontinuous hthetaFull hdist
  have hnearErrorInt : IntervalIntegrable
      (fun theta ↦ F theta - F Real.pi) volume cut Real.pi := by
    have hsubset : uIcc cut Real.pi ⊆ uIcc (0 : ℝ) Real.pi := by
      rw [uIcc_of_le hcutPiLe, uIcc_of_le Real.pi_pos.le]
      exact Icc_subset_Icc hcut0 le_rfl
    exact herrorInt.mono_set hsubset
  have hnearProductInt : IntervalIntegrable
      (fun theta ↦ (F theta - F Real.pi) * reflectedKernel theta)
      volume cut Real.pi :=
    hnearErrorInt.mul_continuousOn hreflectedContinuous.continuousOn
  have hnearMajorantInt : IntervalIntegrable
      (fun theta ↦ eta * reflectedKernel theta) volume cut Real.pi :=
    (continuous_const.mul hreflectedContinuous).intervalIntegrable cut Real.pi
  have hnearAbs :
      |∫ theta in cut..Real.pi,
          (F theta - F Real.pi) * reflectedKernel theta| ≤
        eta * Real.pi := by
    calc
      |∫ theta in cut..Real.pi,
          (F theta - F Real.pi) * reflectedKernel theta| ≤
          ∫ theta in cut..Real.pi,
            |(F theta - F Real.pi) * reflectedKernel theta| :=
        intervalIntegral.abs_integral_le_integral_abs hcutPiLe
      _ ≤ ∫ theta in cut..Real.pi, eta * reflectedKernel theta := by
        apply intervalIntegral.integral_mono_on hcutPiLe
          hnearProductInt.abs hnearMajorantInt
        intro theta htheta
        have hkernel0 : 0 ≤ reflectedKernel theta :=
          platformPoissonKernel_nonneg hr0 hr1
        rw [abs_mul, abs_of_nonneg hkernel0]
        exact mul_le_mul_of_nonneg_right
          (hnearContinuity theta htheta |>.le) hkernel0
      _ = eta * ∫ theta in cut..Real.pi, reflectedKernel theta := by
        rw [intervalIntegral.integral_const_mul]
      _ ≤ eta * Real.pi := mul_le_mul_of_nonneg_left hnearMass heta.le
  have hfullMass :
      (∫ theta in 0..Real.pi, reflectedKernel theta) = Real.pi :=
    integral_platformPoissonKernel_reflected hr0 hr1
  have hconstantConvolution :
      (1 / Real.pi) *
          (∫ theta in 0..Real.pi, F Real.pi * reflectedKernel theta) =
        F Real.pi := by
    rw [intervalIntegral.integral_const_mul, hfullMass]
    field_simp [Real.pi_ne_zero]
  have hconstantInt : IntervalIntegrable
      (fun _theta : ℝ ↦ F Real.pi) volume 0 Real.pi :=
    intervalIntegrable_const
  have hFProductInt : IntervalIntegrable
      (fun theta ↦ F theta * reflectedKernel theta) volume 0 Real.pi :=
    hFint.mul_continuousOn hreflectedContinuous.continuousOn
  have hconstantProductInt : IntervalIntegrable
      (fun theta ↦ F Real.pi * reflectedKernel theta) volume 0 Real.pi :=
    hconstantInt.mul_continuousOn hreflectedContinuous.continuousOn
  have hconvolutionError :
      (1 / Real.pi) *
          (∫ theta in 0..Real.pi, F theta * reflectedKernel theta) -
        F Real.pi =
      (1 / Real.pi) *
          ∫ theta in 0..Real.pi,
            (F theta - F Real.pi) * reflectedKernel theta := by
    calc
      (1 / Real.pi) *
          (∫ theta in 0..Real.pi, F theta * reflectedKernel theta) -
        F Real.pi =
          (1 / Real.pi) *
              (∫ theta in 0..Real.pi, F theta * reflectedKernel theta) -
            (1 / Real.pi) *
              (∫ theta in 0..Real.pi,
                F Real.pi * reflectedKernel theta) :=
        congrArg
          (fun z : ℝ ↦ (1 / Real.pi) *
            (∫ theta in 0..Real.pi, F theta * reflectedKernel theta) - z)
          hconstantConvolution.symm
      _ = (1 / Real.pi) *
          ((∫ theta in 0..Real.pi, F theta * reflectedKernel theta) -
            ∫ theta in 0..Real.pi,
              F Real.pi * reflectedKernel theta) := by ring
      _ = (1 / Real.pi) *
          ∫ theta in 0..Real.pi,
            (F theta - F Real.pi) * reflectedKernel theta := by
        congr 1
        rw [← intervalIntegral.integral_sub
          hFProductInt hconstantProductInt]
        apply intervalIntegral.integral_congr
        intro theta _htheta
        ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((herrorInt.mono_set (by
      rw [uIcc_of_le hcut0, uIcc_of_le Real.pi_pos.le]
      exact Icc_subset_Icc le_rfl hcutPiLe)).mul_continuousOn
        hreflectedContinuous.continuousOn)
    hnearProductInt
  have htotalSmall :
      |∫ theta in 0..Real.pi,
          (F theta - F Real.pi) * reflectedKernel theta| <
        2 * eta * Real.pi := by
    rw [← hsplit]
    calc
      |(∫ theta in 0..cut,
          (F theta - F Real.pi) * reflectedKernel theta) +
          ∫ theta in cut..Real.pi,
            (F theta - F Real.pi) * reflectedKernel theta| ≤
          |∫ theta in 0..cut,
            (F theta - F Real.pi) * reflectedKernel theta| +
          |∫ theta in cut..Real.pi,
            (F theta - F Real.pi) * reflectedKernel theta| := abs_add_le _ _
      _ < eta * Real.pi + eta * Real.pi :=
        show _ from add_lt_add_of_lt_of_le hfarSmallN hnearAbs
      _ = 2 * eta * Real.pi := by ring
  rw [Real.dist_eq, hconvolutionError]
  rw [abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  calc
    1 / Real.pi *
        |∫ theta in 0..Real.pi,
          (F theta - F Real.pi) * reflectedKernel theta| <
        (1 / Real.pi) * (2 * eta * Real.pi) :=
      mul_lt_mul_of_pos_left htotalSmall (one_div_pos.mpr Real.pi_pos)
    _ = epsilon / 2 := by
      dsimp only [eta]
      field_simp [Real.pi_ne_zero]
      ring
    _ < epsilon := half_lt_self hepsilon
end
end Erdos1038
end
section
open Filter MeasureTheory Set
open scoped BigOperators Topology
namespace Erdos1038
noncomputable section
lemma one_div_pi_mul_integral_platformDensity_finiteAbelTransform_eq_endpoint
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    (coefficient : ℕ → ℝ) (lambda : ℝ) (N : ℕ) :
    (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta *
            platformAbelFiniteHilbertTransform
              (platformRadius a) coefficient lambda N theta) =
      (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          endpointAdjointAngularDensity sigmaMinus sigmaPlus
              (platformRho a xMinus) (platformRho a xPlus) theta *
            platformAbelFiniteHilbertTransform
              (platformRadius a) coefficient lambda N theta) := by
  congr 1
  apply intervalIntegral.integral_congr
  intro theta htheta
  rw [uIcc_of_le Real.pi_pos.le] at htheta
  change platformAngularAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus theta *
      platformAbelFiniteHilbertTransform
        (platformRadius a) coefficient lambda N theta =
    endpointAdjointAngularDensity sigmaMinus sigmaPlus
        (platformRho a xMinus) (platformRho a xPlus) theta *
      platformAbelFiniteHilbertTransform
        (platformRadius a) coefficient lambda N theta
  rw [endpointAdjointAngularDensity_platformRho_eq
    hxMinus hxPlus ha2 htheta]
theorem tendsto_one_div_pi_mul_integral_platformDensity_finiteAbelTransform
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C) :
    Tendsto
      (fun N ↦ (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta *
            platformAbelFiniteHilbertTransform
              (platformRadius a) coefficient lambda N theta))
      atTop
      (nhds (platformAbelAdjointPairingSeries (platformRadius a)
        sigmaMinus sigmaPlus (platformRho a xMinus)
          (platformRho a xPlus) coefficient lambda)) := by
  have hrhoMinus := platformRho_mem_Ioo hxMinus ha2
  have hrhoPlus := platformRho_mem_Ioo hxPlus ha2
  have hendpoint :=
    tendsto_one_div_pi_mul_integral_endpointAdjointDensity_finiteAbelTransform
      (r := platformRadius a) (sigmaMinus := sigmaMinus)
      (sigmaPlus := sigmaPlus) hrhoMinus.1.le hrhoMinus.2
        hrhoPlus.1.le hrhoPlus.2 hlambda hbound
  apply hendpoint.congr'
  exact Eventually.of_forall fun N ↦
    (one_div_pi_mul_integral_platformDensity_finiteAbelTransform_eq_endpoint
      hxMinus hxPlus ha2 coefficient lambda N).symm
theorem platformAbelExteriorVariation_sub_platformAdjointPairing
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C)
    (f0 : ℝ) :
    platformAbelExteriorVariation a xMinus xPlus
        sigmaMinus sigmaPlus f0 coefficient lambda -
      (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta *
            platformAbelHilbertSeries (platformRadius a)
              coefficient lambda theta) =
      -endpointAdjointGamma (platformRadius a)
          sigmaMinus sigmaPlus (platformRho a xMinus)
            (platformRho a xPlus) *
        platformAbelEndpointSeriesValue f0 coefficient lambda := by
  let Gamma : ℝ := endpointAdjointGamma (platformRadius a)
    sigmaMinus sigmaPlus (platformRho a xMinus) (platformRho a xPlus)
  have hExterior := tendsto_platformAbelFiniteExteriorVariation
    (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
    hxMinus hxPlus ha2 hlambda hbound f0
  have hPairing :=
    tendsto_one_div_pi_mul_integral_platformDensity_finiteAbelTransform
      (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
      hxMinus hxPlus ha2 hlambda hbound
  have hEndpoint := tendsto_platformAbelFiniteCosinePolynomial_at_pi
    hlambda hbound f0
  have hLeft := hExterior.sub hPairing
  have hGamma : Tendsto (fun _N : ℕ ↦ -Gamma) atTop (nhds (-Gamma)) :=
    tendsto_const_nhds
  have hRight := hGamma.mul hEndpoint
  have hsequence :
      (fun N ↦
        platformAbelFiniteExteriorVariation a xMinus xPlus
            sigmaMinus sigmaPlus f0 coefficient lambda N -
          (1 / Real.pi) *
            (∫ theta in 0..Real.pi,
              platformAngularAdjointDensity
                  a xMinus xPlus sigmaMinus sigmaPlus theta *
                platformAbelFiniteHilbertTransform (platformRadius a)
                  coefficient lambda N theta)) =
      fun N ↦ -Gamma *
        platformAbelFiniteCosinePolynomial
          f0 coefficient lambda N Real.pi := by
    funext N
    simpa only [Gamma] using!
      platformAbelFiniteExteriorVariation_sub_adjointPairing
        hxMinus hxPlus ha2 f0 coefficient lambda N
  rw [hsequence] at hLeft
  have hlimit :
      platformAbelExteriorVariation a xMinus xPlus
          sigmaMinus sigmaPlus f0 coefficient lambda -
        platformAbelAdjointPairingSeries (platformRadius a)
          sigmaMinus sigmaPlus (platformRho a xMinus)
            (platformRho a xPlus) coefficient lambda =
        -Gamma * platformAbelEndpointSeriesValue
          f0 coefficient lambda :=
    tendsto_nhds_unique hLeft hRight
  rw [one_div_pi_mul_integral_platformAdjointDensity_mul_abelHilbertSeries
    hxMinus hxPlus ha2 hlambda hbound]
  simpa only [Gamma] using! hlimit
end
end Erdos1038
end
section
open Filter MeasureTheory Set
open scoped Topology
namespace Erdos1038
noncomputable section
def InteriorAbelApproach (lambda : ℕ → ℝ) : Prop :=
  (∀ n, |lambda n| < 1) ∧ Tendsto lambda atTop (nhds 1)
def canonicalAbelParameter (n : ℕ) : ℝ :=
  n / (n + 1)
theorem canonicalAbelParameter_isInteriorApproach :
    InteriorAbelApproach canonicalAbelParameter := by
  constructor
  · intro n
    have hn : 0 ≤ (n : ℝ) := by positivity
    have hden : 0 < (n : ℝ) + 1 := by positivity
    rw [canonicalAbelParameter, abs_of_nonneg (div_nonneg hn hden.le)]
    exact (div_lt_one hden).2 (by linarith)
  · simpa only [canonicalAbelParameter, Nat.cast_add, Nat.cast_one] using!
      (tendsto_natCast_div_add_atTop (1 : ℝ))
theorem platformAdjoint_boundary_identity_of_abel_limits
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    {coefficient : ℕ → ℝ} {C : ℝ}
    (hbound : RealSequenceBoundedBy coefficient C)
    (f0 : ℝ) {lambda : ℕ → ℝ}
    (hlambda : InteriorAbelApproach lambda)
    {exteriorLimit pairingLimit endpointLimit : ℝ}
    (hExterior : Tendsto
      (fun n ↦ platformAbelExteriorVariation a xMinus xPlus
        sigmaMinus sigmaPlus f0 coefficient (lambda n))
      atTop (nhds exteriorLimit))
    (hPairing : Tendsto
      (fun n ↦ (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta *
            platformAbelHilbertSeries (platformRadius a)
              coefficient (lambda n) theta))
      atTop (nhds pairingLimit))
    (hEndpoint : Tendsto
      (fun n ↦ platformAbelEndpointSeriesValue
        f0 coefficient (lambda n))
      atTop (nhds endpointLimit)) :
    exteriorLimit - pairingLimit =
      -endpointAdjointGamma (platformRadius a)
          sigmaMinus sigmaPlus (platformRho a xMinus)
            (platformRho a xPlus) * endpointLimit := by
  let Gamma : ℝ := endpointAdjointGamma (platformRadius a)
    sigmaMinus sigmaPlus (platformRho a xMinus) (platformRho a xPlus)
  have hLeft := hExterior.sub hPairing
  have hGamma : Tendsto (fun _n : ℕ ↦ -Gamma) atTop (nhds (-Gamma)) :=
    tendsto_const_nhds
  have hRight := hGamma.mul hEndpoint
  have hPointwise : ∀ n,
      platformAbelExteriorVariation a xMinus xPlus
          sigmaMinus sigmaPlus f0 coefficient (lambda n) -
        (1 / Real.pi) *
          (∫ theta in 0..Real.pi,
            platformAngularAdjointDensity
                a xMinus xPlus sigmaMinus sigmaPlus theta *
              platformAbelHilbertSeries (platformRadius a)
                coefficient (lambda n) theta) =
        -Gamma * platformAbelEndpointSeriesValue
          f0 coefficient (lambda n) := by
    intro n
    simpa only [Gamma] using!
      platformAbelExteriorVariation_sub_platformAdjointPairing
        hxMinus hxPlus ha2 (hlambda.1 n) hbound f0
  have hLeftOnRight : Tendsto
      (fun n ↦ -Gamma * platformAbelEndpointSeriesValue
        f0 coefficient (lambda n))
      atTop (nhds (exteriorLimit - pairingLimit)) :=
    hLeft.congr' (Eventually.of_forall hPointwise)
  have hlimit : exteriorLimit - pairingLimit = -Gamma * endpointLimit :=
    tendsto_nhds_unique hLeftOnRight hRight
  simpa only [Gamma] using! hlimit
theorem endpointAdjointGamma_nonneg_of_nonneg
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    (hsigmaMinus : 0 ≤ sigmaMinus) (hsigmaPlus : 0 ≤ sigmaPlus) :
    0 ≤ endpointAdjointGamma (platformRadius a)
      sigmaMinus sigmaPlus (platformRho a xMinus)
        (platformRho a xPlus) := by
  rw [endpointAdjointGamma_eq_crossingScales hxMinus hxPlus ha2]
  exact add_nonneg
    (div_nonneg hsigmaMinus (platformCrossingScale_pos hxMinus ha2).le)
    (div_nonneg hsigmaPlus (platformCrossingScale_pos hxPlus ha2).le)
theorem tendsto_platformAdjointPairing_of_exterior_endpoint_abel_limits
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    {coefficient : ℕ → ℝ} {C : ℝ}
    (hbound : RealSequenceBoundedBy coefficient C)
    (f0 : ℝ) {lambda : ℕ → ℝ}
    (hlambda : InteriorAbelApproach lambda)
    {exteriorLimit endpointLimit : ℝ}
    (hExterior : Tendsto
      (fun n ↦ platformAbelExteriorVariation a xMinus xPlus
        sigmaMinus sigmaPlus f0 coefficient (lambda n))
      atTop (nhds exteriorLimit))
    (hEndpoint : Tendsto
      (fun n ↦ platformAbelEndpointSeriesValue
        f0 coefficient (lambda n))
      atTop (nhds endpointLimit)) :
    Tendsto
      (fun n ↦ (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta *
            platformAbelHilbertSeries (platformRadius a)
              coefficient (lambda n) theta))
      atTop
      (nhds (exteriorLimit +
        endpointAdjointGamma (platformRadius a)
          sigmaMinus sigmaPlus (platformRho a xMinus)
            (platformRho a xPlus) * endpointLimit)) := by
  let Gamma := endpointAdjointGamma (platformRadius a)
    sigmaMinus sigmaPlus (platformRho a xMinus) (platformRho a xPlus)
  have hGamma : Tendsto (fun _n : ℕ ↦ Gamma) atTop (nhds Gamma) :=
    tendsto_const_nhds
  have hsum := hExterior.add (hGamma.mul hEndpoint)
  apply hsum.congr'
  filter_upwards with n
  have hid :=
    platformAbelExteriorVariation_sub_platformAdjointPairing
      (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
      hxMinus hxPlus ha2 (hlambda.1 n) hbound f0
  dsimp only [Gamma]
  linarith
theorem platformAdjointPairingLimit_le_exterior_of_endpoint_nonpos
    {a xMinus xPlus sigmaMinus sigmaPlus exteriorLimit endpointLimit : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    (hsigmaMinus : 0 ≤ sigmaMinus) (hsigmaPlus : 0 ≤ sigmaPlus)
    (hEndpointNonpos : endpointLimit ≤ 0) :
    exteriorLimit +
        endpointAdjointGamma (platformRadius a)
          sigmaMinus sigmaPlus (platformRho a xMinus)
            (platformRho a xPlus) * endpointLimit ≤
      exteriorLimit := by
  have hGamma := endpointAdjointGamma_nonneg_of_nonneg
    hxMinus hxPlus ha2 hsigmaMinus hsigmaPlus
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    hGamma hEndpointNonpos)
theorem platformAdjointPairing_le_exterior_of_abel_limits
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    (hsigmaMinus : 0 ≤ sigmaMinus) (hsigmaPlus : 0 ≤ sigmaPlus)
    {coefficient : ℕ → ℝ} {C : ℝ}
    (hbound : RealSequenceBoundedBy coefficient C)
    (f0 : ℝ) {lambda : ℕ → ℝ}
    (hlambda : InteriorAbelApproach lambda)
    {exteriorLimit pairingLimit endpointLimit : ℝ}
    (hExterior : Tendsto
      (fun n ↦ platformAbelExteriorVariation a xMinus xPlus
        sigmaMinus sigmaPlus f0 coefficient (lambda n))
      atTop (nhds exteriorLimit))
    (hPairing : Tendsto
      (fun n ↦ (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta *
            platformAbelHilbertSeries (platformRadius a)
              coefficient (lambda n) theta))
      atTop (nhds pairingLimit))
    (hEndpoint : Tendsto
      (fun n ↦ platformAbelEndpointSeriesValue
        f0 coefficient (lambda n))
      atTop (nhds endpointLimit))
    (hEndpointNonpos : endpointLimit ≤ 0) :
    pairingLimit ≤ exteriorLimit := by
  have hidentity := platformAdjoint_boundary_identity_of_abel_limits
    hxMinus hxPlus ha2 hbound f0 hlambda hExterior hPairing hEndpoint
  have hGamma := endpointAdjointGamma_nonneg_of_nonneg
    hxMinus hxPlus ha2 hsigmaMinus hsigmaPlus
  have hproduct : 0 ≤
      endpointAdjointGamma (platformRadius a)
          sigmaMinus sigmaPlus (platformRho a xMinus)
            (platformRho a xPlus) * (-endpointLimit) :=
    mul_nonneg hGamma (neg_nonneg.mpr hEndpointNonpos)
  nlinarith
end
end Erdos1038
end
section
open Filter Set
open scoped BigOperators Topology
namespace Erdos1038
noncomputable section
def platformAbelEndpointSequence
    (coefficient : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else 2 * (-1 : ℝ) ^ n * coefficient n
@[simp] theorem platformAbelEndpointSequence_zero
    (coefficient : ℕ → ℝ) :
    platformAbelEndpointSequence coefficient 0 = 0 := by
  simp [platformAbelEndpointSequence]
@[simp] theorem platformAbelEndpointSequence_of_pos
    (coefficient : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    platformAbelEndpointSequence coefficient n =
      2 * (-1 : ℝ) ^ n * coefficient n := by
  simp [platformAbelEndpointSequence, Nat.ne_of_gt hn]
theorem platformAbelEndpointSeriesValue_eq_tsum_endpointSequence
    {coefficient : ℕ → ℝ} {lambda C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C)
    (f0 : ℝ) :
    platformAbelEndpointSeriesValue f0 coefficient lambda =
      f0 + ∑' n : ℕ,
        platformAbelEndpointSequence coefficient n * lambda ^ n := by
  let term : ℕ → ℝ := fun n ↦
    platformAbelEndpointSequence coefficient n * lambda ^ n
  have hEvenBase : Summable (fun m : ℕ ↦
      2 * (lambda ^ (2 * (m + 1)) * coefficient (2 * (m + 1)))) :=
    (summable_platformAbelEvenCoefficient hlambda hbound).mul_left 2
  have hEvenShift : Summable (fun m : ℕ ↦ term (2 * (m + 1))) := by
    exact hEvenBase.congr (fun m ↦ by
      dsimp only [term]
      rw [platformAbelEndpointSequence_of_pos coefficient (by omega)]
      simp only [pow_mul, neg_one_sq, one_pow]
      ring)
  have hEven : Summable (fun m : ℕ ↦ term (2 * m)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.add_eq, Nat.add_comm] using! hEvenShift
  have hOddBase : Summable (fun m : ℕ ↦
      -2 * (lambda ^ (2 * m + 1) * coefficient (2 * m + 1))) :=
    (summable_platformAbelOddCoefficient hlambda hbound).mul_left (-2)
  have hOdd : Summable (fun m : ℕ ↦ term (2 * m + 1)) := by
    exact hOddBase.congr (fun m ↦ by
      dsimp only [term]
      rw [platformAbelEndpointSequence_of_pos coefficient (by omega)]
      simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one]
      ring)
  have hEvenTsum :
      (∑' m : ℕ, term (2 * m)) =
        ∑' m : ℕ,
          2 * (lambda ^ (2 * (m + 1)) * coefficient (2 * (m + 1))) := by
    rw [hEven.tsum_eq_zero_add]
    dsimp only [term]
    rw [Nat.mul_zero, platformAbelEndpointSequence_zero, pow_zero,
      mul_one, zero_add]
    apply tsum_congr
    intro m
    rw [platformAbelEndpointSequence_of_pos coefficient (by omega)]
    simp only [pow_mul, neg_one_sq, one_pow]
    ring
  have hOddTsum :
      (∑' m : ℕ, term (2 * m + 1)) =
        -∑' m : ℕ,
          2 * (lambda ^ (2 * m + 1) * coefficient (2 * m + 1)) := by
    rw [← tsum_neg]
    apply tsum_congr
    intro m
    dsimp only [term]
    rw [platformAbelEndpointSequence_of_pos coefficient (by omega)]
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one]
    ring
  have hsplit :
      (∑' m : ℕ, term (2 * m)) + (∑' m : ℕ, term (2 * m + 1)) =
        ∑' n : ℕ, term n :=
    tsum_even_add_odd hEven hOdd
  rw [platformAbelEndpointSeriesValue, ← hsplit, hEvenTsum, hOddTsum]
  ring
theorem tendsto_platformAbelEndpointSeriesValue_of_partialSums
    {coefficient : ℕ → ℝ} {C f0 endpointLimit : ℝ}
    (hbound : RealSequenceBoundedBy coefficient C)
    (hpartial : Tendsto
      (fun N ↦ ∑ n ∈ Finset.range N,
        platformAbelEndpointSequence coefficient n)
      atTop (nhds (endpointLimit - f0)))
    {lambda : ℕ → ℝ}
    (hlambda : InteriorAbelApproach lambda) :
    Tendsto
      (fun n ↦ platformAbelEndpointSeriesValue
        f0 coefficient (lambda n))
      atTop (nhds endpointLimit) := by
  have hlambdaWithin : Tendsto lambda atTop (nhdsWithin 1 (Iio 1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlambda.2, Eventually.of_forall (fun n ↦ by
      exact (abs_lt.mp (hlambda.1 n)).2)⟩
  have hAbel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hpartial
  have hseries := hAbel.comp hlambdaWithin
  have hsum := (tendsto_const_nhds :
    Tendsto (fun _n : ℕ ↦ f0) atTop (nhds f0)).add hseries
  have hsum' : Tendsto
      (fun n ↦ f0 + ∑' k : ℕ,
        platformAbelEndpointSequence coefficient k * lambda n ^ k)
      atTop (nhds endpointLimit) := by
    have hlimit : f0 + (endpointLimit - f0) = endpointLimit := by abel
    rw [hlimit] at hsum
    simpa only [Function.comp_apply] using! hsum
  apply hsum'.congr'
  filter_upwards with n
  exact (platformAbelEndpointSeriesValue_eq_tsum_endpointSequence
    (hlambda.1 n) hbound f0).symm
end
end Erdos1038
end
section
open Filter MeasureTheory Set
open scoped BigOperators Topology
namespace Erdos1038
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
set_option maxHeartbeats 800000 in
private def residualEndpointPoissonTerm
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (rho : ℝ) (n : ℕ) (theta : ℝ) : ℝ :=
  platformResidualMaterialField C k a hk ha ha2 hthreshold theta *
    (2 * rho ^ (n + 1) *
      Real.cos (((n + 1 : ℕ) : ℝ) * (Real.pi - theta)))
set_option maxHeartbeats 800000 in
private def residualEndpointPoissonBound
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (rho : ℝ) (n : ℕ) (theta : ℝ) : ℝ :=
  2 * |rho| ^ (n + 1) *
    |platformResidualMaterialField C k a hk ha ha2 hthreshold theta|
set_option maxHeartbeats 800000 in
private theorem hasSum_integral_residualEndpointPoissonTerm
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {rho : ℝ} (hrho : |rho| < 1) :
    HasSum
      (fun n ↦ ∫ theta in 0..Real.pi,
        residualEndpointPoissonTerm C k a hk ha ha2 hthreshold
          rho n theta)
      (∫ theta in 0..Real.pi,
        platformResidualMaterialField C k a hk ha ha2 hthreshold theta *
          (platformPoissonKernel rho (Real.pi - theta) - 1)) := by
  let F := platformResidualMaterialField C k a hk ha ha2 hthreshold
  let term := residualEndpointPoissonTerm C k a hk ha ha2 hthreshold rho
  let bound := residualEndpointPoissonBound C k a hk ha ha2 hthreshold rho
  have hF : IntervalIntegrable F volume 0 Real.pi :=
    intervalIntegrable_platformResidualMaterialField
      C k a hk ha ha2 hthreshold
  have hFmeas : Measurable F :=
    measurable_platformResidualMaterialField C k a hk ha ha2 hthreshold
  have htermMeas (n : ℕ) : AEStronglyMeasurable (term n)
      (volume.restrict (uIoc (0 : ℝ) Real.pi)) := by
    apply Measurable.aestronglyMeasurable
    change Measurable (fun theta ↦
      F theta *
        (2 * rho ^ (n + 1) *
          Real.cos (((n + 1 : ℕ) : ℝ) * (Real.pi - theta))))
    exact hFmeas.mul (by fun_prop)
  have hboundPoint (n : ℕ) : ∀ᵐ theta ∂volume,
      theta ∈ uIoc (0 : ℝ) Real.pi →
        ‖term n theta‖ ≤ bound n theta := by
    filter_upwards with theta
    intro _htheta
    dsimp only [term, bound, residualEndpointPoissonTerm,
      residualEndpointPoissonBound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      |platformResidualMaterialField C k a hk ha ha2 hthreshold theta| *
          (2 * |rho| ^ (n + 1) *
            |Real.cos (((n + 1 : ℕ) : ℝ) * (Real.pi - theta))|) ≤
          |platformResidualMaterialField C k a hk ha ha2 hthreshold theta| *
            (2 * |rho| ^ (n + 1) * 1) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (Real.abs_cos_le_one
                    (((n + 1 : ℕ) : ℝ) * (Real.pi - theta)))
                  (mul_nonneg (by norm_num)
                    (pow_nonneg (abs_nonneg rho) (n + 1))))
                (abs_nonneg _)
      _ = 2 * |rho| ^ (n + 1) *
          |platformResidualMaterialField C k a hk ha ha2 hthreshold theta| := by
            ring
  have hgeom : Summable (fun n : ℕ ↦ |rho| ^ (n + 1)) := by
    exact (summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (abs_nonneg rho) hrho)
  have hboundSummable : ∀ᵐ theta ∂volume,
      theta ∈ uIoc (0 : ℝ) Real.pi → Summable (fun n ↦ bound n theta) := by
    filter_upwards with theta
    intro _htheta
    dsimp only [bound, residualEndpointPoissonBound]
    have hs := hgeom.mul_right
      (2 * |platformResidualMaterialField C k a hk ha ha2 hthreshold theta|)
    exact hs.congr (fun n ↦ by ring)
  have hboundTsum : (fun theta ↦ ∑' n, bound n theta) =
      fun theta ↦
        (2 * ∑' n : ℕ, |rho| ^ (n + 1)) * |F theta| := by
    funext theta
    dsimp only [bound, residualEndpointPoissonBound, F]
    rw [show (∑' n : ℕ,
        2 * |rho| ^ (n + 1) *
          |platformResidualMaterialField C k a hk ha ha2 hthreshold theta|) =
        (∑' n : ℕ, |rho| ^ (n + 1)) *
          (2 * |platformResidualMaterialField C k a hk ha ha2 hthreshold theta|) by
      rw [← tsum_mul_right]
      apply tsum_congr
      intro n
      ring]
    ring
  have hboundIntegrable : IntervalIntegrable
      (fun theta ↦ ∑' n, bound n theta) volume 0 Real.pi := by
    rw [hboundTsum]
    exact hF.abs.const_mul (2 * ∑' n : ℕ, |rho| ^ (n + 1))
  have htermHasSum : ∀ᵐ theta ∂volume,
      theta ∈ uIoc (0 : ℝ) Real.pi →
        HasSum (fun n ↦ term n theta)
          (F theta * (platformPoissonKernel rho (Real.pi - theta) - 1)) := by
    filter_upwards with theta
    intro _htheta
    let base : ℕ → ℝ := fun n ↦
      2 * rho ^ (n + 1) *
        Real.cos (((n + 1 : ℕ) : ℝ) * (Real.pi - theta))
    have hbase : Summable base := by
      apply Summable.of_norm_bounded (hgeom.mul_left 2)
      intro n
      calc
        ‖base n‖ = 2 * |rho| ^ (n + 1) *
            |Real.cos (((n + 1 : ℕ) : ℝ) * (Real.pi - theta))| := by
              simp only [base, Real.norm_eq_abs, abs_mul, abs_pow,
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ 2 * |rho| ^ (n + 1) := by
              exact mul_le_of_le_one_right
                (mul_nonneg (by norm_num)
                  (pow_nonneg (abs_nonneg rho) (n + 1)))
                (Real.abs_cos_le_one
                  (((n + 1 : ℕ) : ℝ) * (Real.pi - theta)))
    have hkernel := platformPoissonKernel_eq_one_add_two_tsum
      hrho (Real.pi - theta)
    have hbaseTsum : ∑' n, base n =
        platformPoissonKernel rho (Real.pi - theta) - 1 := by
      dsimp only [base]
      rw [show (∑' n : ℕ,
          2 * rho ^ (n + 1) *
            Real.cos (((n + 1 : ℕ) : ℝ) * (Real.pi - theta))) =
          2 * ∑' n : ℕ,
            rho ^ (n + 1) *
              Real.cos (((n + 1 : ℕ) : ℝ) * (Real.pi - theta)) by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro n
        ring]
      linarith
    have hscaled := hbase.hasSum.mul_left (F theta)
    rw [hbaseTsum] at hscaled
    exact HasSum.congr_fun hscaled (fun _n ↦ rfl)
  exact intervalIntegral.hasSum_integral_of_dominated_convergence
    bound htermMeas hboundPoint hboundSummable hboundIntegrable htermHasSum
set_option maxHeartbeats 800000 in
theorem platformResidualMaterialAbelEndpoint_eq_poissonIntegral
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {rho : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    platformAbelEndpointSeriesValue
        (platformResidualMaterialMean C k a hk ha ha2 hthreshold)
        (platformResidualMaterialCosineCoefficient
          C k a hk ha ha2 hthreshold) rho =
      (1 / Real.pi) *
        ∫ theta in 0..Real.pi,
          platformResidualMaterialField C k a hk ha ha2 hthreshold theta *
            platformPoissonKernel rho (Real.pi - theta) := by
  let F := platformResidualMaterialField C k a hk ha ha2 hthreshold
  let coefficient := platformResidualMaterialCosineCoefficient
    C k a hk ha ha2 hthreshold
  let f0 := platformResidualMaterialMean C k a hk ha ha2 hthreshold
  let seq : ℕ → ℝ := fun n ↦
    platformAbelEndpointSequence coefficient n * rho ^ n
  have hrhoAbs : |rho| < 1 := by
    rw [abs_of_nonneg hrho0]
    exact hrho1
  have hbound := platformResidualMaterialCosineCoefficient_bounded
    C k a hk ha ha2 hthreshold
  have hseries := hasSum_integral_residualEndpointPoissonTerm
    C k a hk ha ha2 hthreshold hrhoAbs
  have hseriesScaled := hseries.mul_left (1 / Real.pi)
  have hterm (n : ℕ) :
      (1 / Real.pi) *
          (∫ theta in 0..Real.pi,
            residualEndpointPoissonTerm C k a hk ha ha2 hthreshold
              rho n theta) = seq (n + 1) := by
    have hcos (theta : ℝ) :
        Real.cos (((n + 1 : ℕ) : ℝ) * (Real.pi - theta)) =
          (-1 : ℝ) ^ (n + 1) *
            Real.cos (((n + 1 : ℕ) : ℝ) * theta) := by
      rw [show (((n + 1 : ℕ) : ℝ) * (Real.pi - theta)) =
          ((n + 1 : ℕ) : ℝ) * Real.pi -
            (((n + 1 : ℕ) : ℝ) * theta) by ring,
        Real.cos_nat_mul_pi_sub]
    have hintegrand :
        (fun theta ↦
          residualEndpointPoissonTerm C k a hk ha ha2 hthreshold
            rho n theta) =
        fun theta ↦
          (2 * rho ^ (n + 1) * (-1 : ℝ) ^ (n + 1)) *
            (F theta * Real.cos (((n + 1 : ℕ) : ℝ) * theta)) := by
      funext theta
      dsimp only [residualEndpointPoissonTerm, F]
      rw [hcos]
      ring
    rw [hintegrand, intervalIntegral.integral_const_mul]
    dsimp only [seq]
    rw [platformAbelEndpointSequence_of_pos coefficient (by omega)]
    dsimp only [coefficient, platformResidualMaterialCosineCoefficient]
    ring
  have hshift : HasSum (fun n ↦ seq (n + 1))
      ((1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          F theta * (platformPoissonKernel rho (Real.pi - theta) - 1))) := by
    exact HasSum.congr_fun hseriesScaled (fun n ↦ (hterm n).symm)
  have hseqSummable : Summable seq := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.add_comm] using! hshift.summable
  have hseqTsum : ∑' n, seq n =
      (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          F theta * (platformPoissonKernel rho (Real.pi - theta) - 1)) := by
    rw [hseqSummable.tsum_eq_zero_add]
    have hzero : seq 0 = 0 := by
      simp [seq]
    rw [hzero, zero_add]
    simpa only [Nat.add_comm] using! hshift.tsum_eq
  have hendpoint := platformAbelEndpointSeriesValue_eq_tsum_endpointSequence
    hrhoAbs hbound f0
  change platformAbelEndpointSeriesValue f0 coefficient rho = _
  rw [hendpoint]
  change f0 + ∑' n, seq n = _
  rw [hseqTsum]
  have hF : IntervalIntegrable F volume 0 Real.pi :=
    intervalIntegrable_platformResidualMaterialField
      C k a hk ha ha2 hthreshold
  have hP : Continuous
      (fun theta ↦ platformPoissonKernel rho (Real.pi - theta)) := by
    unfold platformPoissonKernel
    apply Continuous.div
    · fun_prop
    · have hDen : Continuous (fun theta : ℝ =>
          1 - 2 * rho * Real.cos (Real.pi - theta) + rho ^ 2) :=
        (continuous_const.sub
          (continuous_const.mul (Real.continuous_cos.comp
              (continuous_const.sub continuous_id)))).add continuous_const
      exact hDen
    · intro theta
      exact (platformPoissonKernel_den_pos hrho0 hrho1).ne'
  have hdiff : IntervalIntegrable
      (fun theta ↦ F theta *
        (platformPoissonKernel rho (Real.pi - theta) - 1))
      volume 0 Real.pi :=
    hF.mul_continuousOn (hP.sub continuous_const).continuousOn
  have hsumIntegral :
      (∫ theta in 0..Real.pi,
        F theta * platformPoissonKernel rho (Real.pi - theta)) =
      (∫ theta in 0..Real.pi, F theta) +
        ∫ theta in 0..Real.pi,
          F theta * (platformPoissonKernel rho (Real.pi - theta) - 1) := by
    rw [← intervalIntegral.integral_add hF hdiff]
    apply intervalIntegral.integral_congr
    intro theta _htheta
    ring
  dsimp only [f0, platformResidualMaterialMean]
  rw [hsumIntegral]
  ring
set_option maxHeartbeats 800000 in
theorem tendsto_platformResidualMaterialAbelEndpoint
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {lambda : ℕ → ℝ} (hlambda : InteriorAbelApproach lambda)
    (hlambda0 : ∀ n, 0 ≤ lambda n) :
    Tendsto
      (fun n ↦ platformAbelEndpointSeriesValue
        (platformResidualMaterialMean C k a hk ha ha2 hthreshold)
        (platformResidualMaterialCosineCoefficient
          C k a hk ha ha2 hthreshold) (lambda n))
      atTop
      (nhds (platformResidualMaterialField
        C k a hk ha ha2 hthreshold Real.pi)) := by
  have hlambda1 (n : ℕ) : lambda n < 1 := by
    exact (le_abs_self (lambda n)).trans_lt (hlambda.1 n)
  have hpoisson := tendsto_platformPoissonEndpointIntegral
    (measurable_platformResidualMaterialField
      C k a hk ha ha2 hthreshold)
    (intervalIntegrable_platformResidualMaterialField
      C k a hk ha ha2 hthreshold)
    (continuousWithinAt_platformResidualMaterialField_pi
      C k a hk ha ha2 hthreshold)
    hlambda0 hlambda1 hlambda.2
  apply hpoisson.congr'
  filter_upwards with n
  exact (platformResidualMaterialAbelEndpoint_eq_poissonIntegral
    C k a hk ha ha2 hthreshold (hlambda0 n) (hlambda1 n)).symm
set_option maxHeartbeats 800000 in
theorem tendsto_platformResidualMaterialAbelEndpoint_canonical
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    Tendsto
      (fun n ↦ platformAbelEndpointSeriesValue
        (platformResidualMaterialMean C k a hk ha ha2 hthreshold)
        (platformResidualMaterialCosineCoefficient
          C k a hk ha ha2 hthreshold) (canonicalAbelParameter n))
      atTop
      (nhds (platformResidualMaterialField
        C k a hk ha ha2 hthreshold Real.pi)) := by
  apply tendsto_platformResidualMaterialAbelEndpoint
    C k a hk ha ha2 hthreshold canonicalAbelParameter_isInteriorApproach
  intro n
  unfold canonicalAbelParameter
  positivity
end
end Erdos1038
end
section
open Filter
open scoped Topology
namespace Erdos1038
noncomputable section
def platformAbelExteriorSeriesValue
    (a xMinus xPlus sigmaMinus sigmaPlus f0 : ℝ)
    (coefficient : ℕ → ℝ) (lambda : ℝ) : ℝ :=
  -endpointAdjointGamma (platformRadius a)
      sigmaMinus sigmaPlus (platformRho a xMinus) (platformRho a xPlus) * f0 +
    ∑' m : ℕ,
      (lambda ^ (2 * (m + 1)) * coefficient (2 * (m + 1))) *
        endpointExteriorCosCoefficient (platformRadius a)
          sigmaMinus sigmaPlus (platformRho a xMinus)
            (platformRho a xPlus) (2 * (m + 1)) +
    ∑' m : ℕ,
      (lambda ^ (2 * m + 1) * coefficient (2 * m + 1)) *
        endpointExteriorCosCoefficient (platformRadius a)
          sigmaMinus sigmaPlus (platformRho a xMinus)
            (platformRho a xPlus) (2 * m + 1)
def platformBoundaryExteriorVariation
    (a xMinus xPlus sigmaMinus sigmaPlus f0 : ℝ)
    (coefficient : ℕ → ℝ) : ℝ :=
  platformAbelExteriorSeriesValue a xMinus xPlus
    sigmaMinus sigmaPlus f0 coefficient 1
private lemma abs_mul_platformRho_lt_one
    {a x lambda : ℝ} (hx : x < a) (ha2 : a < 2)
    (hlambda : |lambda| ≤ 1) :
    |lambda * platformRho a x| < 1 := by
  have hrho := platformRho_mem_Ioo hx ha2
  rw [abs_mul, abs_of_nonneg hrho.1.le]
  calc
    |lambda| * platformRho a x ≤ 1 * platformRho a x :=
      mul_le_mul_of_nonneg_right hlambda hrho.1.le
    _ < 1 := by simpa using! hrho.2
lemma summable_platformAbelExteriorEvenTerm
    {a xMinus xPlus sigmaMinus sigmaPlus lambda : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    {coefficient : ℕ → ℝ} {C : ℝ}
    (hbound : RealSequenceBoundedBy coefficient C)
    (hlambda : |lambda| ≤ 1) :
    Summable (fun m : ℕ ↦
      (lambda ^ (2 * (m + 1)) * coefficient (2 * (m + 1))) *
        endpointExteriorCosCoefficient (platformRadius a)
          sigmaMinus sigmaPlus (platformRho a xMinus)
            (platformRho a xPlus) (2 * (m + 1))) := by
  have hm := (summable_platformAbelEvenCoefficient
    (abs_mul_platformRho_lt_one hxMinus ha2 hlambda) hbound).mul_left
      (-2 * (sigmaMinus / platformCrossingScale a xMinus))
  have hp := (summable_platformAbelEvenCoefficient
    (abs_mul_platformRho_lt_one hxPlus ha2 hlambda) hbound).mul_left
      (-2 * (sigmaPlus / platformCrossingScale a xPlus))
  apply (hm.add hp).congr
  intro m
  rw [endpointExteriorCosCoefficient_eq_crossingScales
    hxMinus hxPlus ha2]
  simp only [mul_pow]
  ring
lemma summable_platformAbelExteriorOddTerm
    {a xMinus xPlus sigmaMinus sigmaPlus lambda : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    {coefficient : ℕ → ℝ} {C : ℝ}
    (hbound : RealSequenceBoundedBy coefficient C)
    (hlambda : |lambda| ≤ 1) :
    Summable (fun m : ℕ ↦
      (lambda ^ (2 * m + 1) * coefficient (2 * m + 1)) *
        endpointExteriorCosCoefficient (platformRadius a)
          sigmaMinus sigmaPlus (platformRho a xMinus)
            (platformRho a xPlus) (2 * m + 1)) := by
  have hm := (summable_platformAbelOddCoefficient
    (abs_mul_platformRho_lt_one hxMinus ha2 hlambda) hbound).mul_left
      (-2 * (sigmaMinus / platformCrossingScale a xMinus))
  have hp := (summable_platformAbelOddCoefficient
    (abs_mul_platformRho_lt_one hxPlus ha2 hlambda) hbound).mul_left
      (-2 * (sigmaPlus / platformCrossingScale a xPlus))
  apply (hm.add hp).congr
  intro m
  rw [endpointExteriorCosCoefficient_eq_crossingScales
    hxMinus hxPlus ha2]
  simp only [mul_pow]
  ring
theorem platformAbelExteriorVariation_eq_seriesValue
    {a xMinus xPlus sigmaMinus sigmaPlus lambda : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    {coefficient : ℕ → ℝ} {C : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient C) (f0 : ℝ) :
    platformAbelExteriorVariation a xMinus xPlus
        sigmaMinus sigmaPlus f0 coefficient lambda =
      platformAbelExteriorSeriesValue a xMinus xPlus
        sigmaMinus sigmaPlus f0 coefficient lambda := by
  have hactual := tendsto_platformAbelFiniteExteriorVariation
    (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
    hxMinus hxPlus ha2 hlambda hbound f0
  have heven := (summable_platformAbelExteriorEvenTerm
    (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
    hxMinus hxPlus ha2 hbound hlambda.le).hasSum.tendsto_sum_nat
  have hodd := (summable_platformAbelExteriorOddTerm
    (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
    hxMinus hxPlus ha2 hbound hlambda.le).hasSum.tendsto_sum_nat
  have hconst : Tendsto (fun _N : ℕ ↦
      -endpointAdjointGamma (platformRadius a)
          sigmaMinus sigmaPlus (platformRho a xMinus)
            (platformRho a xPlus) * f0) atTop
      (nhds (-endpointAdjointGamma (platformRadius a)
          sigmaMinus sigmaPlus (platformRho a xMinus)
            (platformRho a xPlus) * f0)) := tendsto_const_nhds
  have hseries := (hconst.add heven).add hodd
  apply tendsto_nhds_unique hactual
  apply hseries.congr'
  filter_upwards with N
  symm
  rw [platformAbelFiniteExteriorVariation]
  rw [finitePlatformExteriorVariation_eq_finiteEndpointExteriorVariation
    hxMinus hxPlus ha2]
  unfold finiteEndpointExteriorVariation
  simp only [platformAbelEvenCoefficient, platformAbelOddCoefficient]
  have hevenFin :
      (∑ i : Fin N,
        lambda ^ (2 * (i.1 + 1)) * coefficient (2 * (i.1 + 1)) *
          endpointExteriorCosCoefficient (platformRadius a)
            sigmaMinus sigmaPlus (platformRho a xMinus)
              (platformRho a xPlus) (2 * (i.1 + 1))) =
        ∑ i ∈ Finset.range N,
          lambda ^ (2 * (i + 1)) * coefficient (2 * (i + 1)) *
            endpointExteriorCosCoefficient (platformRadius a)
              sigmaMinus sigmaPlus (platformRho a xMinus)
                (platformRho a xPlus) (2 * (i + 1)) :=
    Fin.sum_univ_eq_sum_range
      (fun i : ℕ ↦
        lambda ^ (2 * (i + 1)) * coefficient (2 * (i + 1)) *
          endpointExteriorCosCoefficient (platformRadius a)
            sigmaMinus sigmaPlus (platformRho a xMinus)
              (platformRho a xPlus) (2 * (i + 1))) N
  have hoddFin :
      (∑ i : Fin N,
        lambda ^ (2 * i.1 + 1) * coefficient (2 * i.1 + 1) *
          endpointExteriorCosCoefficient (platformRadius a)
            sigmaMinus sigmaPlus (platformRho a xMinus)
              (platformRho a xPlus) (2 * i.1 + 1)) =
        ∑ i ∈ Finset.range N,
          lambda ^ (2 * i + 1) * coefficient (2 * i + 1) *
            endpointExteriorCosCoefficient (platformRadius a)
              sigmaMinus sigmaPlus (platformRho a xMinus)
                (platformRho a xPlus) (2 * i + 1) :=
    Fin.sum_univ_eq_sum_range
      (fun i : ℕ ↦
        lambda ^ (2 * i + 1) * coefficient (2 * i + 1) *
          endpointExteriorCosCoefficient (platformRadius a)
            sigmaMinus sigmaPlus (platformRho a xMinus)
              (platformRho a xPlus) (2 * i + 1)) N
  rw [hevenFin, hoddFin]
private lemma tendsto_platformAbelExteriorEvenSeries
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    {coefficient : ℕ → ℝ} {C : ℝ}
    (hbound : RealSequenceBoundedBy coefficient C)
    {lambda : ℕ → ℝ} (hlambda : InteriorAbelApproach lambda) :
    Tendsto (fun n ↦ ∑' m : ℕ,
      (lambda n ^ (2 * (m + 1)) * coefficient (2 * (m + 1))) *
        endpointExteriorCosCoefficient (platformRadius a)
          sigmaMinus sigmaPlus (platformRho a xMinus)
            (platformRho a xPlus) (2 * (m + 1)))
      atTop (nhds (∑' m : ℕ,
        coefficient (2 * (m + 1)) *
          endpointExteriorCosCoefficient (platformRadius a)
            sigmaMinus sigmaPlus (platformRho a xMinus)
              (platformRho a xPlus) (2 * (m + 1)))) := by
  let boundaryTerm : ℕ → ℝ := fun m ↦
    coefficient (2 * (m + 1)) *
      endpointExteriorCosCoefficient (platformRadius a)
        sigmaMinus sigmaPlus (platformRho a xMinus)
          (platformRho a xPlus) (2 * (m + 1))
  have hsum : Summable (fun m ↦ ‖boundaryTerm m‖) :=
    by simpa only [boundaryTerm, one_pow, one_mul] using!
      (summable_platformAbelExteriorEvenTerm
      (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
      hxMinus hxPlus ha2 hbound (by norm_num : |(1 : ℝ)| ≤ 1)).norm
  apply tendsto_tsum_of_dominated_convergence hsum
  · intro m
    have hpow := (hlambda.2.pow (2 * (m + 1)))
    have ht := hpow.mul_const (coefficient (2 * (m + 1)) *
        endpointExteriorCosCoefficient (platformRadius a)
          sigmaMinus sigmaPlus (platformRho a xMinus)
            (platformRho a xPlus) (2 * (m + 1)))
    rw [show (fun n ↦
        lambda n ^ (2 * (m + 1)) * coefficient (2 * (m + 1)) *
          endpointExteriorCosCoefficient (platformRadius a)
            sigmaMinus sigmaPlus (platformRho a xMinus)
              (platformRho a xPlus) (2 * (m + 1))) =
        (fun n ↦ lambda n ^ (2 * (m + 1)) *
          (coefficient (2 * (m + 1)) *
            endpointExteriorCosCoefficient (platformRadius a)
              sigmaMinus sigmaPlus (platformRho a xMinus)
                (platformRho a xPlus) (2 * (m + 1)))) by
      funext n
      ring]
    simpa only [one_pow, one_mul] using! ht
  · exact Eventually.of_forall fun n m ↦ by
      rw [mul_assoc, norm_mul]
      have hpow : ‖lambda n ^ (2 * (m + 1))‖ ≤ 1 := by
        rw [norm_pow, Real.norm_eq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hlambda.1 n).le
      rw [show ‖coefficient (2 * (m + 1)) *
          endpointExteriorCosCoefficient (platformRadius a)
            sigmaMinus sigmaPlus (platformRho a xMinus)
              (platformRho a xPlus) (2 * (m + 1))‖ =
        ‖boundaryTerm m‖ by rfl]
      exact mul_le_of_le_one_left (norm_nonneg _) hpow
private lemma tendsto_platformAbelExteriorOddSeries
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    {coefficient : ℕ → ℝ} {C : ℝ}
    (hbound : RealSequenceBoundedBy coefficient C)
    {lambda : ℕ → ℝ} (hlambda : InteriorAbelApproach lambda) :
    Tendsto (fun n ↦ ∑' m : ℕ,
      (lambda n ^ (2 * m + 1) * coefficient (2 * m + 1)) *
        endpointExteriorCosCoefficient (platformRadius a)
          sigmaMinus sigmaPlus (platformRho a xMinus)
            (platformRho a xPlus) (2 * m + 1))
      atTop (nhds (∑' m : ℕ,
        coefficient (2 * m + 1) *
          endpointExteriorCosCoefficient (platformRadius a)
            sigmaMinus sigmaPlus (platformRho a xMinus)
              (platformRho a xPlus) (2 * m + 1))) := by
  let boundaryTerm : ℕ → ℝ := fun m ↦
    coefficient (2 * m + 1) *
      endpointExteriorCosCoefficient (platformRadius a)
        sigmaMinus sigmaPlus (platformRho a xMinus)
          (platformRho a xPlus) (2 * m + 1)
  have hsum : Summable (fun m ↦ ‖boundaryTerm m‖) :=
    by simpa only [boundaryTerm, one_pow, one_mul] using!
      (summable_platformAbelExteriorOddTerm
      (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
      hxMinus hxPlus ha2 hbound (by norm_num : |(1 : ℝ)| ≤ 1)).norm
  apply tendsto_tsum_of_dominated_convergence hsum
  · intro m
    have hpow := hlambda.2.pow (2 * m + 1)
    have ht := hpow.mul_const (coefficient (2 * m + 1) *
        endpointExteriorCosCoefficient (platformRadius a)
          sigmaMinus sigmaPlus (platformRho a xMinus)
            (platformRho a xPlus) (2 * m + 1))
    rw [show (fun n ↦
        lambda n ^ (2 * m + 1) * coefficient (2 * m + 1) *
          endpointExteriorCosCoefficient (platformRadius a)
            sigmaMinus sigmaPlus (platformRho a xMinus)
              (platformRho a xPlus) (2 * m + 1)) =
        (fun n ↦ lambda n ^ (2 * m + 1) *
          (coefficient (2 * m + 1) *
            endpointExteriorCosCoefficient (platformRadius a)
              sigmaMinus sigmaPlus (platformRho a xMinus)
                (platformRho a xPlus) (2 * m + 1))) by
      funext n
      ring]
    simpa only [one_pow, one_mul] using! ht
  · exact Eventually.of_forall fun n m ↦ by
      rw [mul_assoc, norm_mul]
      have hpow : ‖lambda n ^ (2 * m + 1)‖ ≤ 1 := by
        rw [norm_pow, Real.norm_eq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hlambda.1 n).le
      rw [show ‖coefficient (2 * m + 1) *
          endpointExteriorCosCoefficient (platformRadius a)
            sigmaMinus sigmaPlus (platformRho a xMinus)
              (platformRho a xPlus) (2 * m + 1)‖ =
        ‖boundaryTerm m‖ by rfl]
      exact mul_le_of_le_one_left (norm_nonneg _) hpow
theorem tendsto_platformAbelExteriorVariation_boundary
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    {coefficient : ℕ → ℝ} {C : ℝ}
    (hbound : RealSequenceBoundedBy coefficient C) (f0 : ℝ)
    {lambda : ℕ → ℝ} (hlambda : InteriorAbelApproach lambda) :
    Tendsto
      (fun n ↦ platformAbelExteriorVariation a xMinus xPlus
        sigmaMinus sigmaPlus f0 coefficient (lambda n))
      atTop (nhds (platformBoundaryExteriorVariation a xMinus xPlus
        sigmaMinus sigmaPlus f0 coefficient)) := by
  have heven := tendsto_platformAbelExteriorEvenSeries
    (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
    hxMinus hxPlus ha2 hbound hlambda
  have hodd := tendsto_platformAbelExteriorOddSeries
    (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
    hxMinus hxPlus ha2 hbound hlambda
  have hconst : Tendsto (fun _n : ℕ ↦
      -endpointAdjointGamma (platformRadius a)
          sigmaMinus sigmaPlus (platformRho a xMinus)
            (platformRho a xPlus) * f0) atTop
      (nhds (-endpointAdjointGamma (platformRadius a)
          sigmaMinus sigmaPlus (platformRho a xMinus)
            (platformRho a xPlus) * f0)) := tendsto_const_nhds
  have hseries := (hconst.add heven).add hodd
  simp only [platformBoundaryExteriorVariation,
    platformAbelExteriorSeriesValue, one_pow, one_mul]
  apply hseries.congr'
  filter_upwards with n
  rw [platformAbelExteriorVariation_eq_seriesValue
    hxMinus hxPlus ha2 (hlambda.1 n) hbound f0]
  rfl
end
end Erdos1038
end
section
open Filter MeasureTheory Set
open scoped BigOperators Topology
namespace Erdos1038
noncomputable section
variable {iota : Type*} [Fintype iota] [LinearOrder iota]
set_option maxHeartbeats 800000 in
theorem weight_mul_integral_platformResidualBlockReferenceIntegrand_eq_angular
    (C : ResidualConfiguration iota) (i : iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (F : ℝ → ℝ) (hF : ContinuousOn F (Icc a 2)) :
    C.weight i *
        (∫ t in (0 : ℝ)..1,
          platformResidualBlockReferenceIntegrand C i
            k a hk ha ha2 hthreshold F t) =
      (1 / Real.pi) *
        ∫ theta in
          platformResidualBlockLeft C k a hk ha ha2 hthreshold i..
            platformResidualBlockRight C k a hk ha ha2 hthreshold i,
          platformAngularDensity k a theta *
            F (platformAngularDistance a theta) := by
  rw [weight_mul_integral_platformResidualBlockReferenceIntegrand]
  let G := platformReferenceQuantileIntegrand k a
    hk ha ha2 hthreshold F
  let left := platformResidualBlockLeft C k a hk ha ha2 hthreshold i
  let right := platformResidualBlockRight C k a hk ha ha2 hthreshold i
  have hG : Continuous G :=
    continuous_platformReferenceQuantileIntegrand
      k a hk ha ha2 hthreshold F hF
  have hderivative : ∀ theta ∈ uIcc left right,
      HasDerivAt (platformReferenceCumulative k a)
        ((1 / Real.pi) * platformAngularDensity k a theta) theta :=
    fun theta _ ↦ hasDerivAt_platformReferenceCumulative k ha ha2.le
  have hderivativeContinuous : ContinuousOn
      (fun theta ↦ (1 / Real.pi) * platformAngularDensity k a theta)
      (uIcc left right) := by
    have hd : Continuous (fun theta : ℝ =>
        platformCenter a - platformRadius a * Real.cos theta) :=
      continuous_const.sub (continuous_const.mul Real.continuous_cos)
    have hDensity : Continuous (platformAngularDensity k a) := by
      unfold platformAngularDensity platformDensityCoefficient
      exact continuous_const.sub
        (continuous_const.div hd (fun theta ↦
          (ha.trans_le (platformAngularDistance_ge_all ha2.le theta)).ne'))
    exact (continuous_const.mul hDensity).continuousOn
  have hsubstitution := intervalIntegral.integral_comp_mul_deriv
    (a := left) (b := right)
    (f := platformReferenceCumulative k a)
    (f' := fun theta ↦ (1 / Real.pi) * platformAngularDensity k a theta)
    (g := G) hderivative hderivativeContinuous hG
  have hleftCumulative :
      platformReferenceCumulative k a left =
        orderedResidualLeftMass C i := by
    dsimp only [left, platformResidualBlockLeft]
    exact platformReferenceCumulative_cut
      k a hk ha ha2 hthreshold _
  have hrightCumulative :
      platformReferenceCumulative k a right =
        orderedResidualRightMass C i := by
    dsimp only [right, platformResidualBlockRight]
    exact platformReferenceCumulative_cut
      k a hk ha ha2 hthreshold _
  rw [hleftCumulative, hrightCumulative] at hsubstitution
  have hleftMem := platformResidualBlockLeft_mem_Icc
    C k a hk ha ha2 hthreshold i
  have hrightMem := platformResidualBlockRight_mem_Icc
    C k a hk ha ha2 hthreshold i
  have hleftRight : left < right := by
    exact platformResidualBlockLeft_lt_right
      C k a hk ha ha2 hthreshold i
  have hcompose (theta : ℝ) (htheta : theta ∈ uIcc left right) :
      G (platformReferenceCumulative k a theta) =
        F (platformAngularDistance a theta) := by
    rw [uIcc_of_le hleftRight.le] at htheta
    have hthetaFull : theta ∈ Icc (0 : ℝ) Real.pi :=
      ⟨hleftMem.1.trans htheta.1, htheta.2.trans hrightMem.2⟩
    have hcumulative := platformReferenceCumulative_mem_Icc
      hk ha ha2 hthreshold hthetaFull
    dsimp only [G, platformReferenceQuantileIntegrand]
    rw [projIcc_of_mem zero_le_one hcumulative]
    change F (platformReferenceQuantile k a hk ha ha2 hthreshold
      (platformReferenceCumulativeMap k a hk ha ha2 hthreshold
        ⟨theta, hthetaFull⟩)) = _
    rw [platformReferenceQuantile_cumulativeMap]
  calc
    (∫ u in orderedResidualLeftMass C i..orderedResidualRightMass C i,
        platformReferenceQuantileIntegrand k a
          hk ha ha2 hthreshold F u) =
        ∫ theta in left..right,
          (G ∘ platformReferenceCumulative k a) theta *
            ((1 / Real.pi) * platformAngularDensity k a theta) := by
      simpa only [G] using! hsubstitution.symm
    _ = ∫ theta in left..right,
          (1 / Real.pi) *
            (platformAngularDensity k a theta *
              F (platformAngularDistance a theta)) := by
      apply intervalIntegral.integral_congr
      intro theta htheta
      change G (platformReferenceCumulative k a theta) *
          ((1 / Real.pi) * platformAngularDensity k a theta) = _
      rw [hcompose theta htheta]
      ring
    _ = (1 / Real.pi) *
        ∫ theta in left..right,
          platformAngularDensity k a theta *
            F (platformAngularDistance a theta) := by
      rw [intervalIntegral.integral_const_mul]
set_option maxHeartbeats 800000 in
private theorem integral_indicator_Ioc_over_platform
    {g : ℝ → ℝ} {left right : ℝ}
    (hleft : 0 ≤ left) (hlr : left ≤ right) (hright : right ≤ Real.pi) :
    (∫ theta in (0 : ℝ)..Real.pi,
        (Ioc left right).indicator g theta) =
      ∫ theta in left..right, g theta := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le hlr,
    integral_indicator measurableSet_Ioc]
  have hsubset : Ioc left right ⊆ Ioc 0 Real.pi := by
    intro theta htheta
    exact ⟨hleft.trans_lt htheta.1, htheta.2.trans hright⟩
  rw [Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr hsubset]
set_option maxHeartbeats 800000 in
theorem platformReferenceExteriorPotentialMaterialVelocityLimit_eq_materialFieldIntegral
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {x : ℝ} (hxa : x < a) :
    platformReferenceExteriorPotentialMaterialVelocityLimit C k a
        hk ha ha2 hthreshold x =
      (1 / k) * (1 / Real.pi) *
        ∫ theta in (0 : ℝ)..Real.pi,
          platformResidualMaterialField C k a hk ha ha2 hthreshold theta /
            (platformAngularDistance a theta - x) := by
  classical
  let base : iota → ℝ → ℝ := fun i theta ↦
    platformAngularDensity k a theta *
      (C.location i - platformAngularDistance a theta) /
        (platformAngularDistance a theta - x)
  have hbaseContinuous (i : iota) : Continuous (base i) := by
    dsimp only [base]
    have hd : Continuous (platformAngularDistance a) := by
      unfold platformAngularDistance
      fun_prop
    have hden (theta : ℝ) : platformAngularDistance a theta - x ≠ 0 := by
      exact (platformAngularDistance_sub_pos_all hxa ha2.le theta).ne'
    have hDensity : Continuous (platformAngularDensity k a) := by
      unfold platformAngularDensity platformDensityCoefficient
      apply Continuous.sub continuous_const
      apply Continuous.div continuous_const hd
      intro theta
      exact (ha.trans_le (platformAngularDistance_ge_all ha2.le theta)).ne'
    exact (hDensity.mul (continuous_const.sub hd)).div
      (hd.sub continuous_const) hden
  have htermIntegrable (i : iota) : IntervalIntegrable
      ((Ioc
        (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
        (platformResidualBlockRight C k a hk ha ha2 hthreshold i)).indicator
        (base i)) volume 0 Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
    have hbase : IntegrableOn (base i) (Ioc (0 : ℝ) Real.pi) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
      exact (hbaseContinuous i).intervalIntegrable 0 Real.pi
    exact hbase.indicator measurableSet_Ioc
  have hfield :
      (fun theta ↦
        platformResidualMaterialField C k a hk ha ha2 hthreshold theta /
          (platformAngularDistance a theta - x)) =
        fun theta ↦ ∑ i,
          (Ioc
            (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
            (platformResidualBlockRight C k a hk ha ha2 hthreshold i)).indicator
            (base i) theta := by
    funext theta
    unfold platformResidualMaterialField
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _hi
    by_cases htheta : theta ∈ Ioc
        (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
        (platformResidualBlockRight C k a hk ha ha2 hthreshold i)
    · rw [indicator_of_mem htheta, indicator_of_mem htheta]
    · rw [indicator_of_notMem htheta, indicator_of_notMem htheta,
        zero_div]
  have hsumIntegral :
      (∫ theta in (0 : ℝ)..Real.pi,
          ∑ i,
            (Ioc
              (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
              (platformResidualBlockRight C k a hk ha ha2 hthreshold i)).indicator
              (base i) theta) =
        ∑ i, ∫ theta in (0 : ℝ)..Real.pi,
          (Ioc
            (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
            (platformResidualBlockRight C k a hk ha ha2 hthreshold i)).indicator
            (base i) theta := by
    simpa only [Finset.sum_apply] using!
      intervalIntegral.integral_finsetSum (s := Finset.univ)
        (fun i _hi ↦ htermIntegrable i)
  have hblockIntegral (i : iota) :
      (∫ theta in (0 : ℝ)..Real.pi,
          (Ioc
            (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
            (platformResidualBlockRight C k a hk ha ha2 hthreshold i)).indicator
            (base i) theta) =
        ∫ theta in
          platformResidualBlockLeft C k a hk ha ha2 hthreshold i..
            platformResidualBlockRight C k a hk ha ha2 hthreshold i,
          base i theta := by
    exact integral_indicator_Ioc_over_platform
      (platformResidualBlockLeft_mem_Icc
        C k a hk ha ha2 hthreshold i).1
      (platformResidualBlockLeft_lt_right
        C k a hk ha ha2 hthreshold i).le
      (platformResidualBlockRight_mem_Icc
        C k a hk ha ha2 hthreshold i).2
  unfold platformReferenceExteriorPotentialMaterialVelocityLimit
    platformReferenceBlockObservableLimit
  calc
    (∑ i, residualLagrangeAlpha C k i *
        (∫ t in (0 : ℝ)..1,
          platformResidualBlockReferenceIntegrand C i
            k a hk ha ha2 hthreshold
              (fun d ↦ (C.location i - d) / (d - x)) t)) =
        ∑ i, (1 / k) *
          (C.weight i *
            (∫ t in (0 : ℝ)..1,
              platformResidualBlockReferenceIntegrand C i
                k a hk ha ha2 hthreshold
                  (fun d ↦ (C.location i - d) / (d - x)) t)) := by
      apply Finset.sum_congr rfl
      intro i _hi
      unfold residualLagrangeAlpha
      ring
    _ = ∑ i, (1 / k) * ((1 / Real.pi) *
          ∫ theta in
            platformResidualBlockLeft C k a hk ha ha2 hthreshold i..
              platformResidualBlockRight C k a hk ha ha2 hthreshold i,
            base i theta) := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [weight_mul_integral_platformResidualBlockReferenceIntegrand_eq_angular
        C i k a hk ha ha2 hthreshold]
      · congr 3
        funext theta
        dsimp only [base]
        ring
      · exact (continuousOn_const.sub continuousOn_id).div
          (continuousOn_id.sub continuousOn_const) fun d hd ↦
            (sub_pos.mpr (hxa.trans_le hd.1)).ne'
    _ = (1 / k) * (1 / Real.pi) *
          ∑ i, ∫ theta in
            platformResidualBlockLeft C k a hk ha ha2 hthreshold i..
              platformResidualBlockRight C k a hk ha ha2 hthreshold i,
            base i theta := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring
    _ = (1 / k) * (1 / Real.pi) *
        ∫ theta in (0 : ℝ)..Real.pi,
          platformResidualMaterialField C k a hk ha ha2 hthreshold theta /
            (platformAngularDistance a theta - x) := by
      rw [hfield, hsumIntegral]
      congr 2
      funext i
      exact (hblockIntegral i).symm
set_option maxHeartbeats 800000 in
def platformAbelZeroSequence
    (coefficient : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else 2 * coefficient n
set_option maxHeartbeats 800000 in
@[simp] theorem platformAbelZeroSequence_zero
    (coefficient : ℕ → ℝ) :
    platformAbelZeroSequence coefficient 0 = 0 := by
  simp [platformAbelZeroSequence]
set_option maxHeartbeats 800000 in
@[simp] theorem platformAbelZeroSequence_of_pos
    (coefficient : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    platformAbelZeroSequence coefficient n = 2 * coefficient n := by
  simp [platformAbelZeroSequence, Nat.ne_of_gt hn]
set_option maxHeartbeats 800000 in
theorem platformAbelCosineSeries_zero_eq_tsum_zeroSequence
    {coefficient : ℕ → ℝ} {lambda coefficientBound : ℝ}
    (hlambda : |lambda| < 1)
    (hbound : RealSequenceBoundedBy coefficient coefficientBound)
    (f0 : ℝ) :
    platformAbelCosineSeries f0 coefficient lambda 0 =
      f0 + ∑' n : ℕ,
        platformAbelZeroSequence coefficient n * lambda ^ n := by
  let term : ℕ → ℝ := fun n ↦
    platformAbelZeroSequence coefficient n * lambda ^ n
  have hEvenBase : Summable (fun m : ℕ ↦
      2 * (lambda ^ (2 * (m + 1)) * coefficient (2 * (m + 1)))) :=
    (summable_platformAbelEvenCoefficient hlambda hbound).mul_left 2
  have hEvenShift : Summable (fun m : ℕ ↦ term (2 * (m + 1))) := by
    exact hEvenBase.congr (fun m ↦ by
      dsimp only [term]
      rw [platformAbelZeroSequence_of_pos coefficient (by omega)]
      ring)
  have hEven : Summable (fun m : ℕ ↦ term (2 * m)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.add_eq, Nat.add_comm] using! hEvenShift
  have hOddBase : Summable (fun m : ℕ ↦
      2 * (lambda ^ (2 * m + 1) * coefficient (2 * m + 1))) :=
    (summable_platformAbelOddCoefficient hlambda hbound).mul_left 2
  have hOdd : Summable (fun m : ℕ ↦ term (2 * m + 1)) := by
    exact hOddBase.congr (fun m ↦ by
      dsimp only [term]
      rw [platformAbelZeroSequence_of_pos coefficient (by omega)]
      ring)
  have hEvenTsum :
      (∑' m : ℕ, term (2 * m)) =
        ∑' m : ℕ,
          2 * (lambda ^ (2 * (m + 1)) *
            coefficient (2 * (m + 1))) := by
    rw [hEven.tsum_eq_zero_add]
    dsimp only [term]
    rw [Nat.mul_zero, platformAbelZeroSequence_zero, pow_zero,
      mul_one, zero_add]
    apply tsum_congr
    intro m
    rw [platformAbelZeroSequence_of_pos coefficient (by omega)]
    ring
  have hOddTsum :
      (∑' m : ℕ, term (2 * m + 1)) =
        ∑' m : ℕ,
          2 * (lambda ^ (2 * m + 1) * coefficient (2 * m + 1)) := by
    apply tsum_congr
    intro m
    dsimp only [term]
    rw [platformAbelZeroSequence_of_pos coefficient (by omega)]
    ring
  have hsplit :
      (∑' m : ℕ, term (2 * m)) +
          (∑' m : ℕ, term (2 * m + 1)) =
        ∑' n : ℕ, term n :=
    tsum_even_add_odd hEven hOdd
  rw [platformAbelCosineSeries, ← hsplit, hEvenTsum, hOddTsum]
  simp only [platformAbelEvenCosineTerm, platformAbelOddCosineTerm,
    mul_zero, Real.cos_zero, mul_one]
  ring
set_option maxHeartbeats 800000 in
private def residualZeroPoissonTerm
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (rho : ℝ) (n : ℕ) (theta : ℝ) : ℝ :=
  platformResidualMaterialField C k a hk ha ha2 hthreshold theta *
    (2 * rho ^ (n + 1) *
      Real.cos (((n + 1 : ℕ) : ℝ) * theta))
set_option maxHeartbeats 800000 in
private def residualZeroPoissonBound
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (rho : ℝ) (n : ℕ) (theta : ℝ) : ℝ :=
  2 * |rho| ^ (n + 1) *
    |platformResidualMaterialField C k a hk ha ha2 hthreshold theta|
set_option maxHeartbeats 800000 in
private theorem hasSum_integral_residualZeroPoissonTerm
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {rho : ℝ} (hrho : |rho| < 1) :
    HasSum
      (fun n ↦ ∫ theta in 0..Real.pi,
        residualZeroPoissonTerm C k a hk ha ha2 hthreshold
          rho n theta)
      (∫ theta in 0..Real.pi,
        platformResidualMaterialField C k a hk ha ha2 hthreshold theta *
          (platformPoissonKernel rho theta - 1)) := by
  let F := platformResidualMaterialField C k a hk ha ha2 hthreshold
  let term := residualZeroPoissonTerm C k a hk ha ha2 hthreshold rho
  let bound := residualZeroPoissonBound C k a hk ha ha2 hthreshold rho
  have hF : IntervalIntegrable F volume 0 Real.pi :=
    intervalIntegrable_platformResidualMaterialField
      C k a hk ha ha2 hthreshold
  have hFmeas : Measurable F :=
    measurable_platformResidualMaterialField C k a hk ha ha2 hthreshold
  have htermMeas (n : ℕ) : AEStronglyMeasurable (term n)
      (volume.restrict (uIoc (0 : ℝ) Real.pi)) := by
    apply Measurable.aestronglyMeasurable
    change Measurable (fun theta ↦
      F theta *
        (2 * rho ^ (n + 1) *
          Real.cos (((n + 1 : ℕ) : ℝ) * theta)))
    exact hFmeas.mul (by fun_prop)
  have hboundPoint (n : ℕ) : ∀ᵐ theta ∂volume,
      theta ∈ uIoc (0 : ℝ) Real.pi →
        ‖term n theta‖ ≤ bound n theta := by
    filter_upwards with theta
    intro _htheta
    dsimp only [term, bound, residualZeroPoissonTerm,
      residualZeroPoissonBound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      |platformResidualMaterialField C k a hk ha ha2 hthreshold theta| *
          (2 * |rho| ^ (n + 1) *
            |Real.cos (((n + 1 : ℕ) : ℝ) * theta)|) ≤
          |platformResidualMaterialField C k a hk ha ha2 hthreshold theta| *
            (2 * |rho| ^ (n + 1) * 1) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (Real.abs_cos_le_one
                    (((n + 1 : ℕ) : ℝ) * theta))
                  (mul_nonneg (by norm_num)
                    (pow_nonneg (abs_nonneg rho) (n + 1))))
                (abs_nonneg _)
      _ = 2 * |rho| ^ (n + 1) *
          |platformResidualMaterialField C k a hk ha ha2 hthreshold theta| := by
            ring
  have hgeom : Summable (fun n : ℕ ↦ |rho| ^ (n + 1)) := by
    exact (summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (abs_nonneg rho) hrho)
  have hboundSummable : ∀ᵐ theta ∂volume,
      theta ∈ uIoc (0 : ℝ) Real.pi → Summable (fun n ↦ bound n theta) := by
    filter_upwards with theta
    intro _htheta
    dsimp only [bound, residualZeroPoissonBound]
    have hs := hgeom.mul_right
      (2 * |platformResidualMaterialField C k a hk ha ha2 hthreshold theta|)
    exact hs.congr (fun n ↦ by ring)
  have hboundTsum : (fun theta ↦ ∑' n, bound n theta) =
      fun theta ↦
        (2 * ∑' n : ℕ, |rho| ^ (n + 1)) * |F theta| := by
    funext theta
    dsimp only [bound, residualZeroPoissonBound, F]
    rw [show (∑' n : ℕ,
        2 * |rho| ^ (n + 1) *
          |platformResidualMaterialField C k a hk ha ha2 hthreshold theta|) =
        (∑' n : ℕ, |rho| ^ (n + 1)) *
          (2 * |platformResidualMaterialField C k a hk ha ha2 hthreshold theta|) by
      rw [← tsum_mul_right]
      apply tsum_congr
      intro n
      ring]
    ring
  have hboundIntegrable : IntervalIntegrable
      (fun theta ↦ ∑' n, bound n theta) volume 0 Real.pi := by
    rw [hboundTsum]
    exact hF.abs.const_mul (2 * ∑' n : ℕ, |rho| ^ (n + 1))
  have htermHasSum : ∀ᵐ theta ∂volume,
      theta ∈ uIoc (0 : ℝ) Real.pi →
        HasSum (fun n ↦ term n theta)
          (F theta * (platformPoissonKernel rho theta - 1)) := by
    filter_upwards with theta
    intro _htheta
    let base : ℕ → ℝ := fun n ↦
      2 * rho ^ (n + 1) *
        Real.cos (((n + 1 : ℕ) : ℝ) * theta)
    have hbase : Summable base := by
      apply Summable.of_norm_bounded (hgeom.mul_left 2)
      intro n
      calc
        ‖base n‖ = 2 * |rho| ^ (n + 1) *
            |Real.cos (((n + 1 : ℕ) : ℝ) * theta)| := by
              simp only [base, Real.norm_eq_abs, abs_mul, abs_pow,
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ 2 * |rho| ^ (n + 1) := by
              exact mul_le_of_le_one_right
                (mul_nonneg (by norm_num)
                  (pow_nonneg (abs_nonneg rho) (n + 1)))
                (Real.abs_cos_le_one
                  (((n + 1 : ℕ) : ℝ) * theta))
    have hkernel := platformPoissonKernel_eq_one_add_two_tsum hrho theta
    have hbaseTsum : ∑' n, base n =
        platformPoissonKernel rho theta - 1 := by
      dsimp only [base]
      rw [show (∑' n : ℕ,
          2 * rho ^ (n + 1) *
            Real.cos (((n + 1 : ℕ) : ℝ) * theta)) =
          2 * ∑' n : ℕ,
            rho ^ (n + 1) *
              Real.cos (((n + 1 : ℕ) : ℝ) * theta) by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro n
        ring]
      linarith
    have hscaled := hbase.hasSum.mul_left (F theta)
    rw [hbaseTsum] at hscaled
    exact HasSum.congr_fun hscaled (fun _n ↦ rfl)
  exact intervalIntegral.hasSum_integral_of_dominated_convergence
    bound htermMeas hboundPoint hboundSummable hboundIntegrable htermHasSum
set_option maxHeartbeats 800000 in
theorem platformResidualMaterialAbelCosineSeries_zero_eq_poissonIntegral
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {rho : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    platformAbelCosineSeries
        (platformResidualMaterialMean C k a hk ha ha2 hthreshold)
        (platformResidualMaterialCosineCoefficient
          C k a hk ha ha2 hthreshold) rho 0 =
      (1 / Real.pi) *
        ∫ theta in 0..Real.pi,
          platformResidualMaterialField C k a hk ha ha2 hthreshold theta *
            platformPoissonKernel rho theta := by
  let F := platformResidualMaterialField C k a hk ha ha2 hthreshold
  let coefficient := platformResidualMaterialCosineCoefficient
    C k a hk ha ha2 hthreshold
  let f0 := platformResidualMaterialMean C k a hk ha ha2 hthreshold
  let seq : ℕ → ℝ := fun n ↦
    platformAbelZeroSequence coefficient n * rho ^ n
  have hrhoAbs : |rho| < 1 := by
    rw [abs_of_nonneg hrho0]
    exact hrho1
  have hbound := platformResidualMaterialCosineCoefficient_bounded
    C k a hk ha ha2 hthreshold
  have hseries := hasSum_integral_residualZeroPoissonTerm
    C k a hk ha ha2 hthreshold hrhoAbs
  have hseriesScaled := hseries.mul_left (1 / Real.pi)
  have hterm (n : ℕ) :
      (1 / Real.pi) *
          (∫ theta in 0..Real.pi,
            residualZeroPoissonTerm C k a hk ha ha2 hthreshold
              rho n theta) = seq (n + 1) := by
    have hintegrand :
        (fun theta ↦
          residualZeroPoissonTerm C k a hk ha ha2 hthreshold
            rho n theta) =
        fun theta ↦
          (2 * rho ^ (n + 1)) *
            (F theta * Real.cos (((n + 1 : ℕ) : ℝ) * theta)) := by
      funext theta
      dsimp only [residualZeroPoissonTerm, F]
      ring
    rw [hintegrand, intervalIntegral.integral_const_mul]
    dsimp only [seq]
    rw [platformAbelZeroSequence_of_pos coefficient (by omega)]
    dsimp only [coefficient, platformResidualMaterialCosineCoefficient]
    ring
  have hshift : HasSum (fun n ↦ seq (n + 1))
      ((1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          F theta * (platformPoissonKernel rho theta - 1))) := by
    exact HasSum.congr_fun hseriesScaled (fun n ↦ (hterm n).symm)
  have hseqSummable : Summable seq := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.add_comm] using! hshift.summable
  have hseqTsum : ∑' n, seq n =
      (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          F theta * (platformPoissonKernel rho theta - 1)) := by
    rw [hseqSummable.tsum_eq_zero_add]
    have hzero : seq 0 = 0 := by
      simp [seq]
    rw [hzero, zero_add]
    simpa only [Nat.add_comm] using! hshift.tsum_eq
  have hzeroSeries := platformAbelCosineSeries_zero_eq_tsum_zeroSequence
    hrhoAbs hbound f0
  change platformAbelCosineSeries f0 coefficient rho 0 = _
  rw [hzeroSeries]
  change f0 + ∑' n, seq n = _
  rw [hseqTsum]
  have hF : IntervalIntegrable F volume 0 Real.pi :=
    intervalIntegrable_platformResidualMaterialField
      C k a hk ha ha2 hthreshold
  have hP : Continuous (fun theta ↦ platformPoissonKernel rho theta) := by
    unfold platformPoissonKernel
    apply Continuous.div
    · fun_prop
    · have hDen : Continuous (fun theta : ℝ =>
          1 - 2 * rho * Real.cos theta + rho ^ 2) :=
        (continuous_const.sub
          (continuous_const.mul Real.continuous_cos)).add continuous_const
      exact hDen
    · intro theta
      exact (platformPoissonKernel_den_pos hrho0 hrho1).ne'
  have hdiff : IntervalIntegrable
      (fun theta ↦ F theta * (platformPoissonKernel rho theta - 1))
      volume 0 Real.pi :=
    hF.mul_continuousOn (hP.sub continuous_const).continuousOn
  have hsumIntegral :
      (∫ theta in 0..Real.pi,
        F theta * platformPoissonKernel rho theta) =
      (∫ theta in 0..Real.pi, F theta) +
        ∫ theta in 0..Real.pi,
          F theta * (platformPoissonKernel rho theta - 1) := by
    rw [← intervalIntegral.integral_add hF hdiff]
    apply intervalIntegral.integral_congr
    intro theta _htheta
    ring
  dsimp only [f0, platformResidualMaterialMean]
  rw [hsumIntegral]
  ring
set_option maxHeartbeats 800000 in
private theorem tsum_crossing_split
    (aMinus aPlus : ℝ) (coefficient powerMinus powerPlus : ℕ → ℝ)
    (hminus : Summable (fun n ↦ coefficient n * powerMinus n))
    (hplus : Summable (fun n ↦ coefficient n * powerPlus n)) :
    (∑' n, coefficient n *
        (-2 * (aMinus * powerMinus n + aPlus * powerPlus n))) =
      -2 * aMinus * ∑' n, coefficient n * powerMinus n +
        -2 * aPlus * ∑' n, coefficient n * powerPlus n := by
  calc
    (∑' n, coefficient n *
        (-2 * (aMinus * powerMinus n + aPlus * powerPlus n))) =
        ∑' n, (
          (-2 * aMinus) * (coefficient n * powerMinus n) +
            (-2 * aPlus) * (coefficient n * powerPlus n)) := by
      apply tsum_congr
      intro n
      ring
    _ = (∑' n, (-2 * aMinus) * (coefficient n * powerMinus n)) +
          ∑' n, (-2 * aPlus) * (coefficient n * powerPlus n) := by
      rw [(hminus.mul_left _).tsum_add (hplus.mul_left _)]
    _ = _ := by
      rw [tsum_mul_left, tsum_mul_left]
set_option maxHeartbeats 800000 in
theorem platformBoundaryExteriorVariation_eq_abelCosineSeries_zero
    {a xMinus xPlus sigmaMinus sigmaPlus f0 : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    {coefficient : ℕ → ℝ} {coefficientBound : ℝ}
    (hbound : RealSequenceBoundedBy coefficient coefficientBound) :
    platformBoundaryExteriorVariation a xMinus xPlus
        sigmaMinus sigmaPlus f0 coefficient =
      -(sigmaMinus / platformCrossingScale a xMinus) *
          platformAbelCosineSeries f0 coefficient
            (platformRho a xMinus) 0 -
        (sigmaPlus / platformCrossingScale a xPlus) *
          platformAbelCosineSeries f0 coefficient
            (platformRho a xPlus) 0 := by
  have hrhoMinus := platformRho_mem_Ioo hxMinus ha2
  have hrhoPlus := platformRho_mem_Ioo hxPlus ha2
  have hrhoMinusAbs : |platformRho a xMinus| < 1 := by
    rw [abs_of_pos hrhoMinus.1]
    exact hrhoMinus.2
  have hrhoPlusAbs : |platformRho a xPlus| < 1 := by
    rw [abs_of_pos hrhoPlus.1]
    exact hrhoPlus.2
  have hEvenMinus : Summable (fun m : ℕ ↦
      coefficient (2 * (m + 1)) *
        platformRho a xMinus ^ (2 * (m + 1))) :=
    (summable_platformAbelEvenCoefficient hrhoMinusAbs hbound).congr
      (fun m ↦ by ring)
  have hEvenPlus : Summable (fun m : ℕ ↦
      coefficient (2 * (m + 1)) *
        platformRho a xPlus ^ (2 * (m + 1))) :=
    (summable_platformAbelEvenCoefficient hrhoPlusAbs hbound).congr
      (fun m ↦ by ring)
  have hOddMinus : Summable (fun m : ℕ ↦
      coefficient (2 * m + 1) *
        platformRho a xMinus ^ (2 * m + 1)) :=
    (summable_platformAbelOddCoefficient hrhoMinusAbs hbound).congr
      (fun m ↦ by ring)
  have hOddPlus : Summable (fun m : ℕ ↦
      coefficient (2 * m + 1) *
        platformRho a xPlus ^ (2 * m + 1)) :=
    (summable_platformAbelOddCoefficient hrhoPlusAbs hbound).congr
      (fun m ↦ by ring)
  have hEvenSeriesMinus :
      (∑' m, platformAbelEvenCosineTerm coefficient
          (platformRho a xMinus) m 0) =
        2 * ∑' m, coefficient (2 * (m + 1)) *
          platformRho a xMinus ^ (2 * (m + 1)) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro m
    simp only [platformAbelEvenCosineTerm, mul_zero,
      Real.cos_zero, mul_one]
    ring
  have hEvenSeriesPlus :
      (∑' m, platformAbelEvenCosineTerm coefficient
          (platformRho a xPlus) m 0) =
        2 * ∑' m, coefficient (2 * (m + 1)) *
          platformRho a xPlus ^ (2 * (m + 1)) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro m
    simp only [platformAbelEvenCosineTerm, mul_zero,
      Real.cos_zero, mul_one]
    ring
  have hOddSeriesMinus :
      (∑' m, platformAbelOddCosineTerm coefficient
          (platformRho a xMinus) m 0) =
        2 * ∑' m, coefficient (2 * m + 1) *
          platformRho a xMinus ^ (2 * m + 1) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro m
    simp only [platformAbelOddCosineTerm, mul_zero,
      Real.cos_zero, mul_one]
    ring
  have hOddSeriesPlus :
      (∑' m, platformAbelOddCosineTerm coefficient
          (platformRho a xPlus) m 0) =
        2 * ∑' m, coefficient (2 * m + 1) *
          platformRho a xPlus ^ (2 * m + 1) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro m
    simp only [platformAbelOddCosineTerm, mul_zero,
      Real.cos_zero, mul_one]
    ring
  have hAbelMinus :
      platformAbelCosineSeries f0 coefficient
          (platformRho a xMinus) 0 =
        f0 +
          2 * ∑' m, coefficient (2 * (m + 1)) *
            platformRho a xMinus ^ (2 * (m + 1)) +
          2 * ∑' m, coefficient (2 * m + 1) *
            platformRho a xMinus ^ (2 * m + 1) := by
    unfold platformAbelCosineSeries
    rw [hEvenSeriesMinus, hOddSeriesMinus]
  have hAbelPlus :
      platformAbelCosineSeries f0 coefficient
          (platformRho a xPlus) 0 =
        f0 +
          2 * ∑' m, coefficient (2 * (m + 1)) *
            platformRho a xPlus ^ (2 * (m + 1)) +
          2 * ∑' m, coefficient (2 * m + 1) *
            platformRho a xPlus ^ (2 * m + 1) := by
    unfold platformAbelCosineSeries
    rw [hEvenSeriesPlus, hOddSeriesPlus]
  unfold platformBoundaryExteriorVariation platformAbelExteriorSeriesValue
  simp only [one_pow, one_mul]
  rw [endpointAdjointGamma_eq_crossingScales hxMinus hxPlus ha2]
  simp_rw [endpointExteriorCosCoefficient_eq_crossingScales
    hxMinus hxPlus ha2]
  rw [tsum_crossing_split
      (sigmaMinus / platformCrossingScale a xMinus)
      (sigmaPlus / platformCrossingScale a xPlus)
      (fun m ↦ coefficient (2 * (m + 1)))
      (fun m ↦ platformRho a xMinus ^ (2 * (m + 1)))
      (fun m ↦ platformRho a xPlus ^ (2 * (m + 1)))
      hEvenMinus hEvenPlus,
    tsum_crossing_split
      (sigmaMinus / platformCrossingScale a xMinus)
      (sigmaPlus / platformCrossingScale a xPlus)
      (fun m ↦ coefficient (2 * m + 1))
      (fun m ↦ platformRho a xMinus ^ (2 * m + 1))
      (fun m ↦ platformRho a xPlus ^ (2 * m + 1))
      hOddMinus hOddPlus]
  rw [hAbelMinus, hAbelPlus]
  ring
set_option maxHeartbeats 800000 in
theorem platformResidualMaterialAbelCosineSeries_zero_eq_materialVelocity
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {x : ℝ} (hxa : x < a) :
    platformAbelCosineSeries
        (platformResidualMaterialMean C k a hk ha ha2 hthreshold)
        (platformResidualMaterialCosineCoefficient
          C k a hk ha ha2 hthreshold)
        (platformRho a x) 0 =
      platformCrossingScale a x * k *
        platformReferenceExteriorPotentialMaterialVelocityLimit
          C k a hk ha ha2 hthreshold x := by
  have hrho := platformRho_mem_Ioo hxa ha2
  rw [platformResidualMaterialAbelCosineSeries_zero_eq_poissonIntegral
    C k a hk ha ha2 hthreshold hrho.1.le hrho.2]
  rw [platformReferenceExteriorPotentialMaterialVelocityLimit_eq_materialFieldIntegral
    C k a hk ha ha2 hthreshold hxa]
  let F := platformResidualMaterialField C k a hk ha ha2 hthreshold
  have hintegral :
      (∫ theta in 0..Real.pi,
        F theta * platformPoissonKernel (platformRho a x) theta) =
      platformCrossingScale a x *
        ∫ theta in 0..Real.pi,
          F theta / (platformAngularDistance a theta - x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro theta htheta
    rw [uIcc_of_le Real.pi_pos.le] at htheta
    have hpoisson := platformCrossingScale_div_distance_eq_poisson
      hxa ha2 htheta
    change F theta * platformPoissonKernel (platformRho a x) theta =
      platformCrossingScale a x *
        (F theta / (platformAngularDistance a theta - x))
    rw [← hpoisson]
    ring
  rw [hintegral]
  have hk0 : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  field_simp [hk0]
  ring
set_option maxHeartbeats 800000 in
theorem platformBoundaryExteriorVariation_material_eq_resolvents
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) :
    platformBoundaryExteriorVariation a xMinus xPlus
        sigmaMinus sigmaPlus
        (platformResidualMaterialMean C k a hk ha ha2 hthreshold)
        (platformResidualMaterialCosineCoefficient
          C k a hk ha ha2 hthreshold) =
      -sigmaMinus * k *
          platformReferenceExteriorPotentialMaterialVelocityLimit
            C k a hk ha ha2 hthreshold xMinus -
        sigmaPlus * k *
          platformReferenceExteriorPotentialMaterialVelocityLimit
            C k a hk ha ha2 hthreshold xPlus := by
  rw [platformBoundaryExteriorVariation_eq_abelCosineSeries_zero
    hxMinus hxPlus ha2
    (platformResidualMaterialCosineCoefficient_bounded
      C k a hk ha ha2 hthreshold)]
  rw [platformResidualMaterialAbelCosineSeries_zero_eq_materialVelocity
      C k a hk ha ha2 hthreshold hxMinus,
    platformResidualMaterialAbelCosineSeries_zero_eq_materialVelocity
      C k a hk ha ha2 hthreshold hxPlus]
  have hscaleMinus : platformCrossingScale a xMinus ≠ 0 :=
    (platformCrossingScale_pos hxMinus ha2).ne'
  have hscalePlus : platformCrossingScale a xPlus ≠ 0 :=
    (platformCrossingScale_pos hxPlus ha2).ne'
  field_simp [hscaleMinus, hscalePlus]
set_option maxHeartbeats 800000 in
def platformReferenceNegativeCrossingAdjointWeight
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (xMinus : ℝ) : ℝ :=
  -1 / (k * platformReferenceExteriorPotentialXDerivativeLimit
    C k a hk ha ha2 hthreshold xMinus)
set_option maxHeartbeats 800000 in
def platformReferencePositiveCrossingAdjointWeight
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (xPlus : ℝ) : ℝ :=
  1 / (k * platformReferenceExteriorPotentialXDerivativeLimit
    C k a hk ha ha2 hthreshold xPlus)
set_option maxHeartbeats 800000 in
theorem platformBoundaryExteriorVariation_material_eq_crossingWidthMaterialVelocity
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {xMinus xPlus : ℝ} (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hminusDerivative : platformReferenceExteriorPotentialXDerivativeLimit
      C k a hk ha ha2 hthreshold xMinus ≠ 0)
    (hplusDerivative : platformReferenceExteriorPotentialXDerivativeLimit
      C k a hk ha ha2 hthreshold xPlus ≠ 0) :
    platformBoundaryExteriorVariation a xMinus xPlus
        (platformReferenceNegativeCrossingAdjointWeight
          C k a hk ha ha2 hthreshold xMinus)
        (platformReferencePositiveCrossingAdjointWeight
          C k a hk ha ha2 hthreshold xPlus)
        (platformResidualMaterialMean C k a hk ha ha2 hthreshold)
        (platformResidualMaterialCosineCoefficient
          C k a hk ha ha2 hthreshold) =
      platformReferenceCrossingWidthMaterialVelocity C k a
        hk ha ha2 hthreshold xMinus xPlus := by
  rw [platformBoundaryExteriorVariation_material_eq_resolvents
    C k a hk ha ha2 hthreshold hxMinus hxPlus]
  unfold platformReferenceNegativeCrossingAdjointWeight
    platformReferencePositiveCrossingAdjointWeight
    platformReferenceCrossingWidthMaterialVelocity
  have hk0 : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  field_simp [hk0, hminusDerivative, hplusDerivative]
  ring
end
end Erdos1038
end
section
open Filter Set SignType
namespace Erdos1038
noncomputable section
variable {iota : Type*} [Fintype iota] [LinearOrder iota]
open HighKPlatformFormula
theorem isNegativeSlopeExteriorCrossing_of_hasDerivAt
    {P : ℝ → ℝ} {d x : ℝ}
    (hx : x < 0) (hP : HasDerivAt P d x) (hzero : P x = 0)
    (hd : d < 0) :
    IsNegativeSlopeExteriorCrossing P x := by
  have hderiv : deriv P x < 0 := by
    rw [hP.deriv]
    exact hd
  have hsign :
      ∀ᶠ y in nhds x, sign (P y) = sign (x - y) :=
    eventually_nhdsWithin_sign_eq_of_deriv_neg hderiv hzero
  have hsignMem :
      {y : ℝ | sign (P y) = sign (x - y)} ∈ nhds x := hsign
  obtain ⟨lo, hi, hxI, hI⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp hsignMem
  refine ⟨hx, ?_, ?_⟩
  · intro l hl
    let y := (max l lo + x) / 2
    have hmax : max l lo < x := max_lt hl hxI.1
    have hly : l < y := by
      dsimp only [y]
      linarith [le_max_left l lo]
    have hloy : lo < y := by
      dsimp only [y]
      linarith [le_max_right l lo]
    have hyx : y < x := by
      dsimp only [y]
      linarith
    have hyhi : y < hi := hyx.trans hxI.2
    have hsy := hI (show y ∈ Ioo lo hi from ⟨hloy, hyhi⟩)
    change sign (P y) = sign (x - y) at hsy
    have hxyPos : 0 < x - y := sub_pos.mpr hyx
    rw [sign_pos hxyPos] at hsy
    exact ⟨y, hly, hyx, sign_eq_one_iff.mp hsy⟩
  · intro u hu
    let m := min (min hi u) 0
    have hxm : x < m := lt_min (lt_min hxI.2 hu) hx
    have hmhi : m ≤ hi :=
      (min_le_left (min hi u) 0).trans (min_le_left hi u)
    have hmu : m ≤ u :=
      (min_le_left (min hi u) 0).trans (min_le_right hi u)
    have hm0 : m ≤ 0 := min_le_right (min hi u) 0
    let y := (x + m) / 2
    have hxy : x < y := by
      dsimp only [y]
      linarith
    have hym : y < m := by
      dsimp only [y]
      linarith
    have hloy : lo < y := hxI.1.trans hxy
    have hyhi : y < hi := hym.trans_le hmhi
    have hyu : y < u := hym.trans_le hmu
    have hy0 : y < 0 := hym.trans_le hm0
    have hsy := hI (show y ∈ Ioo lo hi from ⟨hloy, hyhi⟩)
    change sign (P y) = sign (x - y) at hsy
    rw [sign_neg (sub_neg.mpr hxy)] at hsy
    exact ⟨y, hxy, hyu, hy0, sign_eq_neg_one_iff.mp hsy⟩
theorem isPositiveSlopeExteriorCrossing_of_hasDerivAt
    {P : ℝ → ℝ} {d a x : ℝ}
    (hx : 0 < x) (hxa : x < a) (hP : HasDerivAt P d x)
    (hzero : P x = 0) (hd : 0 < d) :
    IsPositiveSlopeExteriorCrossing P a x := by
  have hderiv : 0 < deriv P x := by
    rw [hP.deriv]
    exact hd
  have hsign :
      ∀ᶠ y in nhds x, sign (P y) = sign (y - x) :=
    eventually_nhdsWithin_sign_eq_of_deriv_pos hderiv hzero
  have hsignMem :
      {y : ℝ | sign (P y) = sign (y - x)} ∈ nhds x := hsign
  obtain ⟨lo, hi, hxI, hI⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp hsignMem
  refine ⟨hx, hxa, ?_, ?_⟩
  · intro l hl
    let m := max (max l lo) 0
    have hmx : m < x := max_lt (max_lt hl hxI.1) hx
    have hlm : l ≤ m :=
      (le_max_left l lo).trans (le_max_left (max l lo) 0)
    have hlom : lo ≤ m :=
      (le_max_right l lo).trans (le_max_left (max l lo) 0)
    have h0m : 0 ≤ m := le_max_right (max l lo) 0
    let y := (m + x) / 2
    have hmy : m < y := by
      dsimp only [y]
      linarith
    have hyx : y < x := by
      dsimp only [y]
      linarith
    have hly : l < y := hlm.trans_lt hmy
    have hloy : lo < y := hlom.trans_lt hmy
    have hy0 : 0 < y := h0m.trans_lt hmy
    have hyhi : y < hi := hyx.trans hxI.2
    have hsy := hI (show y ∈ Ioo lo hi from ⟨hloy, hyhi⟩)
    change sign (P y) = sign (y - x) at hsy
    rw [sign_neg (sub_neg.mpr hyx)] at hsy
    exact ⟨y, hly, hy0, hyx, sign_eq_neg_one_iff.mp hsy⟩
  · intro u hu
    let m := min (min hi u) a
    have hxm : x < m := lt_min (lt_min hxI.2 hu) hxa
    have hmhi : m ≤ hi :=
      (min_le_left (min hi u) a).trans (min_le_left hi u)
    have hmu : m ≤ u :=
      (min_le_left (min hi u) a).trans (min_le_right hi u)
    have hma : m ≤ a := min_le_right (min hi u) a
    let y := (x + m) / 2
    have hxy : x < y := by
      dsimp only [y]
      linarith
    have hym : y < m := by
      dsimp only [y]
      linarith
    have hloy : lo < y := hxI.1.trans hxy
    have hyhi : y < hi := hym.trans_le hmhi
    have hyu : y < u := hym.trans_le hmu
    have hya : y < a := hym.trans_le hma
    have hsy := hI (show y ∈ Ioo lo hi from ⟨hloy, hyhi⟩)
    change sign (P y) = sign (y - x) at hsy
    rw [sign_pos (sub_pos.mpr hxy)] at hsy
    exact ⟨y, hxy, hyu, hya, sign_eq_one_iff.mp hsy⟩
theorem platformExteriorCorrection_ne_zero
    {a x : ℝ} (ha : 0 < a) (ha2 : a < 2) (hxa : x < a) :
    1 - ((Real.sqrt 2 - Real.sqrt a) /
          (Real.sqrt 2 + Real.sqrt a)) * platformRho a x ≠ 0 := by
  have hS : 0 < Real.sqrt (2 * a) :=
    Real.sqrt_pos.2 (mul_pos (by norm_num) ha)
  have hSsq : (Real.sqrt (2 * a)) ^ 2 = 2 * a :=
    Real.sq_sqrt (mul_nonneg (by norm_num) ha.le)
  have hSa : a < Real.sqrt (2 * a) := by
    nlinarith [sq_nonneg (Real.sqrt (2 * a) + a)]
  have hK : 0 < platformCrossingScale a x :=
    platformCrossingScale_pos hxa ha2
  have hcenter : a < platformCenter a := by
    simp [platformCenter]
    linarith
  have hnum :
      0 < Real.sqrt (2 * a) + platformCrossingScale a x - x := by
    linarith
  have hden :
      0 < platformCenter a - x + platformCrossingScale a x :=
    show _ from add_pos (sub_pos.mpr (hxa.trans hcenter)) hK
  rw [platformExteriorCorrection_eq ha ha2 hxa]
  exact (div_pos hnum hden).ne'
theorem hasDerivAt_platformReferenceExteriorPotentialLimit_explicit
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {x : ℝ} (hxa : x < a) (hx0 : x ≠ 0) :
    HasDerivAt
      (platformReferenceExteriorPotentialLimit C k a
        hk ha ha2 hthreshold)
      (platformReferenceExteriorPotentialXDerivativeLimit C k a
        hk ha ha2 hthreshold x) x := by
  have hkpos : 0 < k := zero_lt_one.trans_le hk
  have hk0 : k ≠ 0 := hkpos.ne'
  have hW := hasDerivAt_platformExteriorW_x
    (k := k) hxa ha2 hx0
      (platformExteriorCorrection_ne_zero ha ha2 hxa)
  have hscaled := hW.const_mul (1 / k)
  have hevent :
      (platformReferenceExteriorPotentialLimit C k a
          hk ha ha2 hthreshold) =ᶠ[nhds x]
        (fun y : ℝ ↦ (1 / k) * platformExteriorW k a y) := by
    filter_upwards [Iio_mem_nhds hxa, eventually_ne_nhds hx0]
      with y hya hy0
    have hscale :=
      k_mul_platformReferenceExteriorPotentialLimit_eq_platformExteriorW
        C k a hk ha ha2 hthreshold hya hy0
    calc
      platformReferenceExteriorPotentialLimit C k a
          hk ha ha2 hthreshold y =
          (1 / k) *
            (k * platformReferenceExteriorPotentialLimit C k a
              hk ha ha2 hthreshold y) := by field_simp [hk0]
      _ = (1 / k) * platformExteriorW k a y := by rw [hscale]
  have hcanonical := hscaled.congr_of_eventuallyEq hevent
  apply hcanonical.congr_deriv
  have hscaleDerivative :=
    k_mul_platformReferenceExteriorPotentialXDerivativeLimit_eq_platformExteriorWx
      C k a hk ha ha2 hthreshold hxa hx0
  rw [← hscaleDerivative]
  field_simp [hk0]
theorem platformReference_isNegativeSlopeExteriorCrossing_of_checker
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {x : ℝ} (hx : x < 0)
    (hzero : platformExteriorW k a x = 0)
    (hWx : platformExteriorWx k a x < 0) :
    IsNegativeSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit C k a
        hk ha ha2 hthreshold) x := by
  have hkpos : 0 < k := zero_lt_one.trans_le hk
  have hxa : x < a := hx.trans ha
  have hx0 : x ≠ 0 := hx.ne
  have hP := hasDerivAt_platformReferenceExteriorPotentialLimit_explicit
    C k a hk ha ha2 hthreshold hxa hx0
  have hscale :=
    k_mul_platformReferenceExteriorPotentialLimit_eq_platformExteriorW
      C k a hk ha ha2 hthreshold hxa hx0
  have hPzero :
      platformReferenceExteriorPotentialLimit C k a
        hk ha ha2 hthreshold x = 0 :=
    (mul_eq_zero.mp (hscale.trans hzero)).resolve_left hkpos.ne'
  have hscaleDerivative :=
    k_mul_platformReferenceExteriorPotentialXDerivativeLimit_eq_platformExteriorWx
      C k a hk ha ha2 hthreshold hxa hx0
  have hmulNeg :
      k * platformReferenceExteriorPotentialXDerivativeLimit C k a
          hk ha ha2 hthreshold x < 0 := by
    rw [hscaleDerivative]
    exact hWx
  exact isNegativeSlopeExteriorCrossing_of_hasDerivAt hx hP hPzero
    (neg_of_mul_neg_right hmulNeg hkpos.le)
theorem platformReference_isPositiveSlopeExteriorCrossing_of_checker
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {x : ℝ} (hx : 0 < x) (hxa : x < a)
    (hzero : platformExteriorW k a x = 0)
    (hWx : 0 < platformExteriorWx k a x) :
    IsPositiveSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit C k a
        hk ha ha2 hthreshold) a x := by
  have hkpos : 0 < k := zero_lt_one.trans_le hk
  have hx0 : x ≠ 0 := hx.ne'
  have hP := hasDerivAt_platformReferenceExteriorPotentialLimit_explicit
    C k a hk ha ha2 hthreshold hxa hx0
  have hscale :=
    k_mul_platformReferenceExteriorPotentialLimit_eq_platformExteriorW
      C k a hk ha ha2 hthreshold hxa hx0
  have hPzero :
      platformReferenceExteriorPotentialLimit C k a
        hk ha ha2 hthreshold x = 0 :=
    (mul_eq_zero.mp (hscale.trans hzero)).resolve_left hkpos.ne'
  have hscaleDerivative :=
    k_mul_platformReferenceExteriorPotentialXDerivativeLimit_eq_platformExteriorWx
      C k a hk ha ha2 hthreshold hxa hx0
  have hmulPos :
      0 < k * platformReferenceExteriorPotentialXDerivativeLimit C k a
          hk ha ha2 hthreshold x := by
    rw [hscaleDerivative]
    exact hWx
  exact isPositiveSlopeExteriorCrossing_of_hasDerivAt hx hxa hP hPzero
    (pos_of_mul_pos_right hmulPos hkpos.le)
theorem platformReferenceNegativeCrossingAdjointWeight_eq_neg_one_div_platformExteriorWx
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {x : ℝ} (hxa : x < a) (hx0 : x ≠ 0) :
    platformReferenceNegativeCrossingAdjointWeight C k a
        hk ha ha2 hthreshold x =
      -1 / platformExteriorWx k a x := by
  unfold platformReferenceNegativeCrossingAdjointWeight
  rw [k_mul_platformReferenceExteriorPotentialXDerivativeLimit_eq_platformExteriorWx
    C k a hk ha ha2 hthreshold hxa hx0]
theorem platformReferencePositiveCrossingAdjointWeight_eq_one_div_platformExteriorWx
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {x : ℝ} (hxa : x < a) (hx0 : x ≠ 0) :
    platformReferencePositiveCrossingAdjointWeight C k a
        hk ha ha2 hthreshold x =
      1 / platformExteriorWx k a x := by
  unfold platformReferencePositiveCrossingAdjointWeight
  rw [k_mul_platformReferenceExteriorPotentialXDerivativeLimit_eq_platformExteriorWx
    C k a hk ha ha2 hthreshold hxa hx0]
structure PlatformExplicitExteriorCrossingCertificate
    (k a xMinus xPlus : ℝ) : Prop where
  xMinus_neg : xMinus < 0
  xPlus_pos : 0 < xPlus
  xPlus_lt_platform : xPlus < a
  xMinus_zero : platformExteriorW k a xMinus = 0
  xPlus_zero : platformExteriorW k a xPlus = 0
  xMinus_slope_neg : platformExteriorWx k a xMinus < 0
  xPlus_slope_pos : 0 < platformExteriorWx k a xPlus
structure PlatformCanonicalExteriorCrossingData
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (xMinus xPlus : ℝ) : Prop where
  negativeCrossing : IsNegativeSlopeExteriorCrossing
    (platformReferenceExteriorPotentialLimit C k a
      hk ha ha2 hthreshold) xMinus
  positiveCrossing : IsPositiveSlopeExteriorCrossing
    (platformReferenceExteriorPotentialLimit C k a
      hk ha ha2 hthreshold) a xPlus
  negativeDerivative_ne :
    platformReferenceExteriorPotentialXDerivativeLimit C k a
      hk ha ha2 hthreshold xMinus ≠ 0
  positiveDerivative_ne :
    platformReferenceExteriorPotentialXDerivativeLimit C k a
      hk ha ha2 hthreshold xPlus ≠ 0
  negativeWeight_pos : 0 <
    platformReferenceNegativeCrossingAdjointWeight C k a
      hk ha ha2 hthreshold xMinus
  positiveWeight_pos : 0 <
    platformReferencePositiveCrossingAdjointWeight C k a
      hk ha ha2 hthreshold xPlus
theorem PlatformExplicitExteriorCrossingCertificate.toCanonical
    {k a xMinus xPlus : ℝ}
    (hcert : PlatformExplicitExteriorCrossingCertificate
      k a xMinus xPlus)
    (C : ResidualConfiguration iota)
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    PlatformCanonicalExteriorCrossingData C k a
      hk ha ha2 hthreshold xMinus xPlus := by
  have hxMinusA : xMinus < a := hcert.xMinus_neg.trans ha
  have hxMinus0 : xMinus ≠ 0 := hcert.xMinus_neg.ne
  have hxPlus0 : xPlus ≠ 0 := hcert.xPlus_pos.ne'
  have hminusScale :=
    k_mul_platformReferenceExteriorPotentialXDerivativeLimit_eq_platformExteriorWx
      C k a hk ha ha2 hthreshold hxMinusA hxMinus0
  have hplusScale :=
    k_mul_platformReferenceExteriorPotentialXDerivativeLimit_eq_platformExteriorWx
      C k a hk ha ha2 hthreshold hcert.xPlus_lt_platform hxPlus0
  refine
    { negativeCrossing :=
        platformReference_isNegativeSlopeExteriorCrossing_of_checker
          C k a hk ha ha2 hthreshold hcert.xMinus_neg
            hcert.xMinus_zero hcert.xMinus_slope_neg
      positiveCrossing :=
        platformReference_isPositiveSlopeExteriorCrossing_of_checker
          C k a hk ha ha2 hthreshold hcert.xPlus_pos
            hcert.xPlus_lt_platform hcert.xPlus_zero hcert.xPlus_slope_pos
      negativeDerivative_ne := ?_
      positiveDerivative_ne := ?_
      negativeWeight_pos := ?_
      positiveWeight_pos := ?_ }
  · intro hzero
    rw [hzero, mul_zero] at hminusScale
    exact hcert.xMinus_slope_neg.ne hminusScale.symm
  · intro hzero
    rw [hzero, mul_zero] at hplusScale
    exact hcert.xPlus_slope_pos.ne' hplusScale.symm
  · rw [platformReferenceNegativeCrossingAdjointWeight_eq_neg_one_div_platformExteriorWx
      C k a hk ha ha2 hthreshold hxMinusA hxMinus0]
    exact div_pos_of_neg_of_neg (by norm_num) hcert.xMinus_slope_neg
  · rw [platformReferencePositiveCrossingAdjointWeight_eq_one_div_platformExteriorWx
      C k a hk ha ha2 hthreshold hcert.xPlus_lt_platform hxPlus0]
    exact one_div_pos.mpr hcert.xPlus_slope_pos
end
end Erdos1038
end

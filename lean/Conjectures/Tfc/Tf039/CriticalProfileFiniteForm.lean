import Conjectures.Tfc.Tf039.AlphaZeroFixedTrialFirstOrder
import Conjectures.Tfc.Tf039.CriticalProfileFar
import Conjectures.Tfc.Tf039.CriticalProfileTranslation

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Finite-near first-order formula on the entire critical class

F042 / TF029, original proof Section 2. FiniteNearForm is the natural finite
branch of the full extended functional; it is NOT imposed on DensityClass.
For each finite-branch member the exact Gamma interaction expansion is proved
by DCT. There is no compact support, L1, linear displacement bound or assumed
expansion. Every full-class far majorant is paid by CriticalProfileFar, including
1<m<2 where the density need not be integrable. The same actual signed Riesz
pair is finite at positive admissible alpha before its identity is used.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- The finite zero-alpha increment form itself supplies the near majorant;
no stronger regularity estimate is introduced. -/
theorem finite_near_tendsto {N : ℕ} (hN : 1 ≤ N) {rho : Profile N}
    (h2 : MemLp rho 2 (lebesgue N)) (hfinite : FiniteNearForm rho) :
    Tendsto (fun alpha : ℝ => AlphaZero.nearTranslationIntegral alpha rho)
      (𝓝[>] (0 : ℝ)) (𝓝 (AlphaZero.nearTranslationIntegral 0 rho)) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let bound : Profile N := nearIntegrand rho
  have hI : Integrable bound (lebesgue N) := hfinite
  have herror : Measurable (AlphaZero.translationError rho) :=
    (continuous_translationError h2).measurable
  have hmeas : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun z => AlphaZero.criticalNearKernel N alpha z * AlphaZero.translationError rho z)
      (lebesgue N) := by
    apply Eventually.of_forall
    intro alpha
    exact (((measurable_norm.pow_const (alpha - (N : ℝ))).indicator measurableSet_ball).mul
      herror).aestronglyMeasurable
  have hne : ∀ᵐ z ∂lebesgue N, z ≠ 0 := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hbound : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂lebesgue N,
      ‖AlphaZero.criticalNearKernel N alpha z * AlphaZero.translationError rho z‖ ≤ bound z := by
    filter_upwards [self_mem_nhdsWithin] with alpha ha
    filter_upwards [hne] with z hz0
    rw [Real.norm_eq_abs, abs_of_nonneg (AlphaZero.criticalNearIntegrand_nonneg alpha rho z)]
    by_cases hz : z ∈ Metric.ball (0 : Space N) 1
    · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hn1 : ‖z‖ ≤ 1 :=
        (show ‖z‖ < 1 by simpa only [Metric.mem_ball, dist_zero_right] using hz).le
      have hpow := Real.rpow_le_rpow_of_exponent_ge hn hn1
        (show 0 - (N : ℝ) ≤ alpha - (N : ℝ) by linarith [show 0 < alpha from ha])
      simpa only [bound, nearIntegrand, AlphaZero.criticalNearKernel, indicator_of_mem hz,
        AlphaZero.translationError] using mul_le_mul_of_nonneg_right hpow
          (massL2_nonneg (rho - translate z rho))
    · simp only [bound, nearIntegrand, AlphaZero.criticalNearKernel,
        indicator_of_notMem hz, zero_mul, le_refl]
  have halpha : Tendsto (fun alpha : ℝ => alpha) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    (tendsto_id : Tendsto (fun alpha : ℝ => alpha) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).mono_left
      nhdsWithin_le_nhds
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun alpha : ℝ => AlphaZero.criticalNearKernel N alpha z * AlphaZero.translationError rho z)
      (𝓝[>] (0 : ℝ)) (𝓝 (bound z)) := by
    filter_upwards [hne] with z hz0
    by_cases hz : z ∈ Metric.ball (0 : Space N) 1
    · have hpow := (Real.continuousAt_const_rpow (norm_pos_iff.mpr hz0).ne').tendsto.comp
        (halpha.sub_const (N : ℝ))
      simpa only [bound, nearIntegrand, AlphaZero.criticalNearKernel,
        indicator_of_mem hz, Function.comp_def] using hpow.mul
          (tendsto_const_nhds : Tendsto (fun _alpha : ℝ => AlphaZero.translationError rho z)
            (𝓝[>] (0 : ℝ)) (𝓝 (AlphaZero.translationError rho z)))
    · simp only [bound, nearIntegrand, AlphaZero.criticalNearKernel,
        indicator_of_notMem hz, zero_mul]
      exact tendsto_const_nhds
  exact tendsto_integral_filter_of_dominated_convergence bound hmeas hbound hI hpoint

/-- The actual integrable fixed far majorant comes from BOTH moments.
No L1 assumption excludes the m>1 competitors. -/
theorem full_class_far_tendsto {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p)
    {rho : Profile N} (hrho : DensityClass N (2 / p) rho) :
    Tendsto (fun alpha : ℝ => AlphaZero.farCorrelationIntegral alpha rho)
      (𝓝[>] (0 : ℝ)) (𝓝 (AlphaZero.farCorrelationIntegral 0 rho)) := by
  let a := AlphaZero.alphaZeroWindow N p
  have ha : 0 < a := AlphaZero.alphaZeroWindow_pos hN hp
  have hIraw := (full_class_far_tail_bound hN hp hrho ha
    (AlphaZero.alphaZeroWindow_lt_N hN hp) (AlphaZero.alphaZeroWindow_lt_critical hN hp)
    le_rfl (le_rfl : (1 : ℝ) ≤ 1)).1
  have hI : Integrable (fun z => AlphaZero.criticalFarKernel N a z * AlphaZero.correlation rho z)
      (lebesgue N) := by simpa only [criticalTailKernel_one] using hIraw
  have hcorr : Measurable (AlphaZero.correlation rho) :=
    (continuous_correlation hrho.memLp_two).measurable
  have hmeas : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun z => AlphaZero.criticalFarKernel N alpha z * AlphaZero.correlation rho z)
      (lebesgue N) := Eventually.of_forall fun alpha =>
    ((AlphaZero.criticalFarKernel_measurable N alpha).mul hcorr).aestronglyMeasurable
  have hsmall : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), alpha < a :=
    (gt_mem_nhds ha).filter_mono nhdsWithin_le_nhds
  have hbound : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂lebesgue N,
      ‖AlphaZero.criticalFarKernel N alpha z * AlphaZero.correlation rho z‖ ≤
        AlphaZero.criticalFarKernel N a z * AlphaZero.correlation rho z := by
    filter_upwards [hsmall] with alpha halpha
    exact Eventually.of_forall fun z => by
      have hnonneg := AlphaZero.correlation_nonneg hrho.nonnegative z
      have hK := AlphaZero.criticalTailKernel_le_fixed (R := 1) halpha.le z
      rw [criticalTailKernel_one, criticalTailKernel_one] at hK
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnonneg]
      exact mul_le_mul_of_nonneg_right hK hnonneg
  have halpha : Tendsto (fun alpha : ℝ => alpha) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun alpha : ℝ => AlphaZero.criticalFarKernel N alpha z * AlphaZero.correlation rho z)
      (𝓝[>] (0 : ℝ)) (𝓝 (AlphaZero.criticalFarKernel N 0 z * AlphaZero.correlation rho z)) := by
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
    · have hn : 1 ≤ ‖z‖ := by
        simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz
      have hpow := (Real.continuousAt_const_rpow (zero_lt_one.trans_le hn).ne').tendsto.comp
        (halpha.sub_const (N : ℝ))
      simpa only [AlphaZero.criticalFarKernel, indicator_of_mem hz, Function.comp_def] using
        hpow.mul (tendsto_const_nhds : Tendsto (fun _alpha : ℝ => AlphaZero.correlation rho z)
          (𝓝[>] (0 : ℝ)) (𝓝 (AlphaZero.correlation rho z)))
    · simp only [AlphaZero.criticalFarKernel, indicator_of_notMem hz, zero_mul]
      exact tendsto_const_nhds
  exact tendsto_integral_filter_of_dominated_convergence
    (fun z => AlphaZero.criticalFarKernel N a z * AlphaZero.correlation rho z)
    hmeas hbound hI hpoint

/-- The original full-real own-P trial expansion on the entire finite branch
of M_m, with actual Gamma coefficients and NO linear translation/L1 premise. -/
theorem full_class_pairEnergy_first_order_tendsto {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {rho : Profile N} (hrho : DensityClass N (2 / p) rho)
    (hfinite : FiniteNearForm rho) :
    Tendsto (fun alpha : ℝ =>
      (AlphaZero.pairEnergy (rieszKernel N alpha) rho rho - 1) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (AlphaZero.criticalForm rho)) := by
  have hn := finite_near_tendsto hN hrho.memLp_two hfinite
  have hf := full_class_far_tendsto hN hp hrho
  have hc := AlphaZero.rieszConstant_div_alpha_tendsto hN
  have hm := AlphaZero.kernelMassFactor_first_order hN
  have hlim := (hm.sub ((hc.div_const 2).mul hn)).add (hc.mul hf)
  have hresult : Tendsto (fun alpha : ℝ =>
      (AlphaZero.kernelMassFactor N alpha - 1) / alpha -
        (rieszConstant N alpha / (2 * alpha)) * AlphaZero.nearTranslationIntegral alpha rho +
        (rieszConstant N alpha / alpha) * AlphaZero.farCorrelationIntegral alpha rho)
      (𝓝[>] (0 : ℝ)) (𝓝 (AlphaZero.criticalForm rho)) := by
    convert hlim using 1
    · funext alpha
      ring
    · dsimp only [AlphaZero.criticalForm]
      rw [hrho.moment_two]
      ring
  have ha := AlphaZero.alphaZeroWindow_pos hN hp
  have hsmall : ∀ᶠ alpha in 𝓝[>] (0 : ℝ), alpha ≤ AlphaZero.alphaZeroWindow N p :=
    ((gt_mem_nhds ha).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
  apply hresult.congr'
  filter_upwards [self_mem_nhdsWithin, hsmall] with alpha halpha hwindow
  have hparams := AlphaZero.zeroParameters_isAdmissible hN hp le_rfl halpha hwindow
  have hidentity := (AlphaZero.pairEnergy_first_order_identity hN halpha
    (hwindow.trans_lt (AlphaZero.alphaZeroWindow_lt_N hN hp)) hrho.memLp_two
    (hrho.riesz_pair_integrable hparams)).2
  simpa only [hrho.moment_two, mul_one] using hidentity.symm

end TfcTf000.CriticalProfile

import Conjectures.Tfc.Tf003.EndpointKernel
import Conjectures.Tfc.Tf028.CriticalLogPotential
import Conjectures.Tfc.Tf028.CriticalLogSpatialKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.UniformConvergence

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Actual positive-width log convolutions and their true value limit

F045 / TF028, Section 4 (4.5). The parameter-integral theorem
differentiates the actual smooth-width log convolution. Finite compact
support is required only in the generic positive-width derivative lemma;
the original caller must derive it. The genuine value limit instead uses
actual L1 and every finite true log row, with only the null diagonal
discarded. Neither the localized singular derivative limit nor original
potential C1 is asserted before their remaining analytic estimates.
-/

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace TfcTf000.CriticalLog

def regularizedLogPotential (N : ℕ) (rho : Profile N) (a : ℝ) (x : Space N) : ℝ :=
  ∫ y, regularizedLogKernel N a (x - y) * rho y ∂lebesgue N

def regularizedLogPotentialGradient (N : ℕ) (rho : Profile N) (a : ℝ) (x : Space N) :
    Space N →L[ℝ] ℝ :=
  ∫ y, rho y • regularizedLogSpatialGradient N a (x - y) ∂lebesgue N

/-- The positive-width force has a genuine L1 density row for each x. -/
theorem regularizedLogPotentialGradient_row_integrable {N : ℕ} {rho : Profile N}
    (h1 : Integrable rho (lebesgue N)) {a : ℝ} (ha : 0 < a) (x : Space N) :
    Integrable (fun y : Space N => rho y • regularizedLogSpatialGradient N a (x - y))
      (lebesgue N) := by
  have hm : AEStronglyMeasurable
      (fun y : Space N => rho y • regularizedLogSpatialGradient N a (x - y)) (lebesgue N) :=
    h1.aestronglyMeasurable.smul
      ((regularizedLogSpatialGradient_continuous N ha).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  apply (h1.norm.const_mul a⁻¹).mono' hm
  apply Eventually.of_forall
  intro y
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (regularizedLogSpatialGradient_norm_le N ha (x - y))
    (norm_nonneg (rho y))).trans_eq (mul_comm _ _)

set_option maxHeartbeats 800000 in
/-- The real Frechet derivative is computed under a paid density majorant.
The density is not differentiated, and no smoothness beyond continuity
and genuine compact support is introduced in this generic lemma. -/
theorem regularizedLogPotential_hasFDerivAt {N : ℕ} {rho : Profile N}
    (hrho : Continuous rho) (hs : HasCompactSupport rho) {a : ℝ} (ha : 0 < a) (x : Space N) :
    HasFDerivAt (regularizedLogPotential N rho a) (regularizedLogPotentialGradient N rho a x) x := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have h1 : Integrable rho (lebesgue N) := hrho.integrable_of_hasCompactSupport hs
  let F : Space N → Space N → ℝ := fun w y => regularizedLogKernel N a (w - y) * rho y
  let D : Space N → Space N → (Space N →L[ℝ] ℝ) :=
    fun w y => rho y • regularizedLogSpatialGradient N a (w - y)
  have hm : ∀ᶠ w : Space N in 𝓝 x, AEStronglyMeasurable (F w) (lebesgue N) := by
    apply Eventually.of_forall
    intro w
    exact (((regularizedLogKernel_continuous N ha).comp
      (continuous_const.sub continuous_id)).mul hrho).aestronglyMeasurable
  have hF : Integrable (F x) (lebesgue N) := by
    have hc : Continuous (F x) :=
      ((regularizedLogKernel_continuous N ha).comp
        (continuous_const.sub continuous_id)).mul hrho
    have hsupport : HasCompactSupport (F x) := hs.mul_left
    exact hc.integrable_of_hasCompactSupport hsupport
  have hDm : AEStronglyMeasurable (D x) (lebesgue N) :=
    (regularizedLogPotentialGradient_row_integrable h1 ha x).aestronglyMeasurable
  have hbound : ∀ᵐ y ∂lebesgue N, ∀ w ∈ (univ : Set (Space N)),
      ‖D w y‖ ≤ a⁻¹ * ‖rho y‖ := by
    apply Eventually.of_forall
    intro y w _hw
    change ‖rho y • regularizedLogSpatialGradient N a (w - y)‖ ≤ _
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (regularizedLogSpatialGradient_norm_le N ha (w - y))
      (norm_nonneg (rho y))).trans_eq (mul_comm _ _)
  have hd : ∀ᵐ y ∂lebesgue N, ∀ w ∈ (univ : Set (Space N)),
      HasFDerivAt (fun v : Space N => F v y) (D w y) w := by
    apply Eventually.of_forall
    intro y w _hw
    have ht : HasFDerivAt (fun v : Space N => v - y) (ContinuousLinearMap.id ℝ (Space N)) w :=
      (hasFDerivAt_id w).sub_const y
    have hkernel := (regularizedLogKernel_hasFDerivAt N ha (w - y)).comp w ht
    have hkernel' : HasFDerivAt (fun v : Space N => regularizedLogKernel N a (v - y))
        (regularizedLogSpatialGradient N a (w - y)) w :=
      hkernel.congr_fderiv (by simp only [ContinuousLinearMap.comp_id])
    exact hkernel'.mul_const (rho y)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := D) (μ := lebesgue N) (s := univ)
    (bound := fun y : Space N => a⁻¹ * ‖rho y‖) (by simp) hm hF hDm hbound
    (h1.norm.const_mul a⁻¹) hd

/-- Each true positive-width gradient is continuous by its global kernel
bound and actual density L1, before any singular-width limit. -/
theorem regularizedLogPotentialGradient_continuous {N : ℕ} {rho : Profile N}
    (h1 : Integrable rho (lebesgue N)) {a : ℝ} (ha : 0 < a) :
    Continuous (regularizedLogPotentialGradient N rho a) := by
  apply continuous_of_dominated (bound := fun y : Space N => a⁻¹ * ‖rho y‖)
  · intro x
    exact (regularizedLogPotentialGradient_row_integrable h1 ha x).aestronglyMeasurable
  · intro x
    apply Eventually.of_forall
    intro y
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (regularizedLogSpatialGradient_norm_le N ha (x - y))
      (norm_nonneg (rho y))).trans_eq (mul_comm _ _)
  · exact h1.norm.const_mul a⁻¹
  · apply Eventually.of_forall
    intro y
    exact ((regularizedLogSpatialGradient_continuous N ha).comp
      (continuous_id.sub continuous_const)).const_smul (rho y)

private theorem logWidth_abs_bound {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    |-(1 / 2 : ℝ) * Real.log (r ^ 2 + a ^ 2)| ≤ |Real.log r| + Real.log 2 := by
  have hq : 0 < r ^ 2 + a ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (sq_nonneg a)
  have ha2 : a ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ha ha1 2
  have hlower : 2 * Real.log r ≤ Real.log (r ^ 2 + a ^ 2) := by
    have h := Real.log_le_log (sq_pos_of_pos hr) (le_add_of_nonneg_right (sq_nonneg a))
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hmain : |Real.log (r ^ 2 + a ^ 2)| ≤ 2 * |Real.log r| + 2 * Real.log 2 := by
    by_cases hr1 : 1 ≤ r
    · have hr2 : 1 ≤ r ^ 2 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hr1 2
      have hqupper : r ^ 2 + a ^ 2 ≤ 2 * r ^ 2 := by linarith only [ha2, hr2]
      have hupper : Real.log (r ^ 2 + a ^ 2) ≤ Real.log 2 + 2 * Real.log r := by
        have h := Real.log_le_log hq hqupper
        simpa only [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (sq_pos_of_pos hr).ne',
          Real.log_pow, Nat.cast_ofNat] using h
      have hlogr : 0 ≤ Real.log r := Real.log_nonneg hr1
      rw [abs_of_nonneg hlogr]
      exact abs_le.mpr ⟨by linarith only [hlower, hlogr, hlog2],
        by linarith only [hupper, hlog2]⟩
    · have hr2 : r ^ 2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ hr.le (le_of_not_ge hr1) 2
      have hqupper : r ^ 2 + a ^ 2 ≤ 2 := by linarith only [ha2, hr2]
      have hupper : Real.log (r ^ 2 + a ^ 2) ≤ Real.log 2 := Real.log_le_log hq hqupper
      have hlogr : Real.log r ≤ 0 := Real.log_nonpos hr.le (le_of_not_ge hr1)
      rw [abs_of_nonpos hlogr]
      exact abs_le.mpr ⟨by linarith only [hlower, hlog2],
        by linarith only [hupper, hlogr, hlog2]⟩
  rw [abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 from by norm_num]
  nlinarith only [hmain]

private theorem regularizedLogKernel_tendsto {N : ℕ} {z : Space N} (hz : z ≠ 0) :
    Tendsto (fun a : ℝ => regularizedLogKernel N a z) (𝓝[>] 0) (𝓝 (-Real.log ‖z‖)) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hq : ContinuousAt (fun a : ℝ => ‖z‖ ^ 2 + a ^ 2) 0 :=
    (continuous_const.add (continuous_id.pow 2)).continuousAt
  have hc : ContinuousAt (fun a : ℝ => regularizedLogKernel N a z) 0 :=
    (hq.log (by simpa only [zero_pow two_ne_zero, add_zero] using
      (sq_pos_of_pos hr).ne')).const_mul (-(1 / 2 : ℝ))
  have he : regularizedLogKernel N 0 z = -Real.log ‖z‖ := by
    simp only [regularizedLogKernel, zero_pow two_ne_zero, add_zero, Real.log_pow,
      Nat.cast_ofNat]
    ring
  simpa only [he] using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- The limit is the TRUE logarithmic row integral. Actual density L1
and finite log rows pay DCT; the only removed exceptional set is the
singleton singularity, null for every original N>=1. -/
theorem regularizedLogPotential_tendsto {N : ℕ} (hN : 1 ≤ N) {rho : Profile N}
    (h1 : Integrable rho (lebesgue N))
    (hrows : ∀ x : Space N, Integrable (fun y => (-Real.log ‖x - y‖) * rho y) (lebesgue N))
    (x : Space N) :
    Tendsto (fun a : ℝ => regularizedLogPotential N rho a x) (𝓝[>] 0) (𝓝 (logPotential rho x)) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let B : Profile N := fun y => ‖(-Real.log ‖x - y‖) * rho y‖ + Real.log 2 * ‖rho y‖
  have hB : Integrable B (lebesgue N) := (hrows x).norm.add (h1.norm.const_mul (Real.log 2))
  have hne : ∀ᵐ y ∂lebesgue N, y ≠ x := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne x
  have hm : ∀ᶠ a : ℝ in 𝓝[>] 0, AEStronglyMeasurable
      (fun y : Space N => regularizedLogKernel N a (x - y) * rho y) (lebesgue N) := by
    filter_upwards [show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin] with a ha
    exact ((regularizedLogKernel_continuous N ha).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul h1.aestronglyMeasurable
  have hb : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᵐ y ∂lebesgue N,
      ‖regularizedLogKernel N a (x - y) * rho y‖ ≤ B y := by
    have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0, a < 1 :=
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    filter_upwards [show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin, hsmall] with a ha ha1
    filter_upwards [hne] with y hy
    have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
    have hk : ‖regularizedLogKernel N a (x - y)‖ ≤ |Real.log ‖x - y‖| + Real.log 2 :=
      by simpa only [regularizedLogKernel, Real.norm_eq_abs] using logWidth_abs_bound hr ha.le ha1.le
    calc
      _ = ‖regularizedLogKernel N a (x - y)‖ * ‖rho y‖ := norm_mul _ _
      _ ≤ (|Real.log ‖x - y‖| + Real.log 2) * ‖rho y‖ :=
        mul_le_mul_of_nonneg_right hk (norm_nonneg (rho y))
      _ = B y := by
        simp only [B, norm_mul, Real.norm_eq_abs, abs_neg]
        ring
  have hp : ∀ᵐ y ∂lebesgue N, Tendsto
      (fun a : ℝ => regularizedLogKernel N a (x - y) * rho y) (𝓝[>] 0)
      (𝓝 ((-Real.log ‖x - y‖) * rho y)) := by
    filter_upwards [hne] with y hy
    exact (regularizedLogKernel_tendsto (sub_ne_zero.mpr (Ne.symm hy))).mul_const (rho y)
  exact tendsto_integral_filter_of_dominated_convergence B hm hb hB hp

end TfcTf000.CriticalLog
end
end


section

/-!
# Genuine finite near log-force rows and uniform error majorant

F045 / TF028, source Section 4 (4.5). Density Holder cancellation yields
the actual local power norm^(gamma-1). The frozen all-N generic Haar
majorant pays L1, including N=1. The positive-width error integral truly
tends to zero by DCT. No singular derivative is assumed here.
-/

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology RealInnerProductSpace ENNReal

namespace TfcTf000.CriticalLog

theorem logSpatialGradient_measurable (N : ℕ) : Measurable (logSpatialGradient N) :=
  ((measurable_norm.pow_const (2 : ℕ)).inv.neg).smul
    (innerSL ℝ : Space N →L[ℝ] (Space N →L[ℝ] ℝ)).continuous.measurable

private theorem nearLogPower_majorant_integrable {N : ℕ} (hN : 1 ≤ N)
    {gamma : ℝ} (hg : 0 < gamma) :
    Integrable (EndpointKernel.majorant N (1 - gamma)) (lebesgue N) := by
  have hdim : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hdt : (1 - gamma) * 1 < (N : ℝ) := by linarith only [hg, hdim]
  apply memLp_one_iff_integrable.mp
  simpa only [ENNReal.ofReal_one] using
    EndpointKernel.majorant_memLp hN (d := 1 - gamma) (by norm_num : (0 : ℝ) < 1) hdt

private theorem nearLogPower_le_majorant {N : ℕ} {gamma : ℝ} (z : Space N)
    (hz : z ∈ Metric.ball (0 : Space N) 1) :
    ‖z‖ ^ gamma * ‖z‖⁻¹ ≤ EndpointKernel.majorant N (1 - gamma) z := by
  by_cases hz0 : z = 0
  · subst z
    simpa only [norm_zero, inv_zero, mul_zero] using
      EndpointKernel.majorant_nonneg N (1 - gamma) (0 : Space N)
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hB : z ∈ Metric.ball (0 : Space N) 2 :=
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hz).trans (by norm_num : (1 : ℝ) < 2))
    have he : ‖z‖ ^ gamma * ‖z‖⁻¹ = ‖z‖ ^ (-(1 - gamma)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr]
      congr 1
      ring
    rw [he, EndpointKernel.majorant, indicator_of_mem hB]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)

/-- The cancelled singular near row is genuinely integrable, including
the origin of the N=1 kernel. The density modulus is a generic input;
the original source consumer derives it separately. -/
theorem logSpatialGradient_near_row_integrable {N : ℕ} (hN : 1 ≤ N) {rho : Profile N}
    (hrho : Continuous rho) {gamma C : ℝ} (hg : 0 < gamma) (hC : 0 ≤ C)
    (hHolder : ∀ x y : Space N, |rho x - rho y| ≤ C * ‖x - y‖ ^ gamma) (x : Space N) :
    IntegrableOn (fun z : Space N => (rho (x - z) - rho x) • logSpatialGradient N z)
      (Metric.ball 0 1) (lebesgue N) := by
  have hm : AEStronglyMeasurable
      (fun z : Space N => (rho (x - z) - rho x) • logSpatialGradient N z) (lebesgue N) :=
    (((hrho.comp (continuous_const.sub continuous_id)).sub continuous_const).measurable.smul
      (logSpatialGradient_measurable N)).aestronglyMeasurable
  apply ((nearLogPower_majorant_integrable hN hg).const_mul C).integrableOn.mono' hm.restrict
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  have hmod : |rho (x - z) - rho x| ≤ C * ‖z‖ ^ gamma := by
    have h := hHolder (x - z) x
    simpa only [show (x - z) - x = -z by abel, norm_neg] using h
  calc
    _ = |rho (x - z) - rho x| * ‖z‖⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs, logSpatialGradient_norm]
    _ ≤ (C * ‖z‖ ^ gamma) * ‖z‖⁻¹ :=
      mul_le_mul_of_nonneg_right hmod (inv_nonneg.mpr (norm_nonneg z))
    _ = C * (‖z‖ ^ gamma * ‖z‖⁻¹) := by ring
    _ ≤ C * EndpointKernel.majorant N (1 - gamma) z :=
      mul_le_mul_of_nonneg_left (nearLogPower_le_majorant z hz) hC

def nearLogGradientError (N : ℕ) (gamma C a : ℝ) : Profile N :=
  (Metric.ball (0 : Space N) 1).indicator (fun z : Space N =>
    C * ‖z‖ ^ gamma * ‖regularizedLogSpatialGradient N a z - logSpatialGradient N z‖)

theorem nearLogGradientError_measurable (N : ℕ) {gamma a : ℝ} (hg : 0 < gamma)
    (ha : 0 < a) (C : ℝ) : Measurable (nearLogGradientError N gamma C a) := by
  have hp : Continuous (fun z : Space N => ‖z‖ ^ gamma) :=
    continuous_norm.rpow_const (fun _ => Or.inr hg.le)
  exact ((hp.const_mul C).measurable.mul
    (((regularizedLogSpatialGradient_continuous N ha).measurable.sub
      (logSpatialGradient_measurable N)).norm)).indicator measurableSet_ball

theorem nearLogGradientError_nonneg (N : ℕ) (gamma a : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (z : Space N) : 0 ≤ nearLogGradientError N gamma C a z := by
  by_cases hz : z ∈ Metric.ball (0 : Space N) 1
  · rw [nearLogGradientError, indicator_of_mem hz]
    exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg z) _)) (norm_nonneg _)
  · simpa only [nearLogGradientError, indicator_of_notMem hz] using (le_rfl : (0 : ℝ) ≤ 0)

/-- A single spatial majorant works for EVERY positive smooth width and
EVERY x. Neither a target derivative nor uniform convergence is assumed. -/
theorem nearLogGradientError_bound (N : ℕ) {gamma C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (z : Space N) :
    nearLogGradientError N gamma C a z ≤ (2 * C) * EndpointKernel.majorant N (1 - gamma) z := by
  by_cases hz : z ∈ Metric.ball (0 : Space N) 1
  · rw [nearLogGradientError, indicator_of_mem hz]
    calc
      _ ≤ C * ‖z‖ ^ gamma * (2 * ‖z‖⁻¹) :=
        mul_le_mul_of_nonneg_left (regularizedLogSpatialGradient_error_bound N ha z)
          (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg z) _))
      _ = (2 * C) * (‖z‖ ^ gamma * ‖z‖⁻¹) := by ring
      _ ≤ (2 * C) * EndpointKernel.majorant N (1 - gamma) z :=
        mul_le_mul_of_nonneg_left (nearLogPower_le_majorant z hz) (mul_nonneg (by norm_num) hC)
  · rw [nearLogGradientError, indicator_of_notMem hz]
    exact mul_nonneg (mul_nonneg (by norm_num) hC) (EndpointKernel.majorant_nonneg N _ z)

theorem nearLogGradientError_integrable {N : ℕ} (hN : 1 ≤ N) {gamma C a : ℝ}
    (hg : 0 < gamma) (hC : 0 ≤ C) (ha : 0 < a) :
    Integrable (nearLogGradientError N gamma C a) (lebesgue N) := by
  apply ((nearLogPower_majorant_integrable hN hg).const_mul (2 * C)).mono'
    (nearLogGradientError_measurable N hg ha C).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (nearLogGradientError_nonneg N gamma a hC z)]
    exact nearLogGradientError_bound N hC ha z

/-- The finite near error integral truly tends to zero. The N=1 power
gain is paid by gamma>0; no separately divergent force is integrated. -/
theorem nearLogGradientError_integral_tendsto_zero {N : ℕ} (hN : 1 ≤ N) {gamma C : ℝ}
    (hg : 0 < gamma) (hC : 0 ≤ C) :
    Tendsto (fun a : ℝ => ∫ z, nearLogGradientError N gamma C a z ∂lebesgue N)
      (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
  let B : Profile N := fun z => (2 * C) * EndpointKernel.majorant N (1 - gamma) z
  have hm : ∀ᶠ a : ℝ in 𝓝[>] 0, AEStronglyMeasurable
      (nearLogGradientError N gamma C a) (lebesgue N) := by
    filter_upwards [show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin] with a ha
    exact (nearLogGradientError_measurable N hg ha C).aestronglyMeasurable
  have hb : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᵐ z ∂lebesgue N,
      ‖nearLogGradientError N gamma C a z‖ ≤ B z := by
    filter_upwards [show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin] with a ha
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (nearLogGradientError_nonneg N gamma a hC z)]
      exact nearLogGradientError_bound N hC ha z
  have hp : ∀ᵐ z ∂lebesgue N, Tendsto (fun a : ℝ => nearLogGradientError N gamma C a z)
      (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    apply Eventually.of_forall
    intro z
    by_cases hzB : z ∈ Metric.ball (0 : Space N) 1
    · by_cases hz : z = 0
      · subst z
        simpa only [nearLogGradientError, indicator_of_mem hzB, regularizedLogSpatialGradient,
          logSpatialGradient, map_zero, smul_zero, sub_self, norm_zero, mul_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0))
      · have hc : Tendsto (fun _a : ℝ => logSpatialGradient N z) (𝓝[>] 0)
            (𝓝 (logSpatialGradient N z)) := tendsto_const_nhds
        have h := ((regularizedLogSpatialGradient_tendsto N hz).sub hc).norm
        have h' := h.const_mul (C * ‖z‖ ^ gamma)
        simpa only [nearLogGradientError, indicator_of_mem hzB, sub_self, norm_zero, mul_zero] using h'
    · simpa only [nearLogGradientError, indicator_of_notMem hzB] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0))
  have hI : Integrable B (lebesgue N) := (nearLogPower_majorant_integrable hN hg).const_mul (2 * C)
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence B hm hb hI hp

end TfcTf000.CriticalLog
end
end


section

/-!
# Actual cancelled near/far gradient and uniform positive-width limit

F045 / TF028, Section 4 (4.5). Every row in the displayed localized
gradient is integrable. Finite-ball odd cancellation is used before
taking the width limit; a separately divergent N=1 force is never
integrated. The true near error tends to zero by the paid power DCT,
and the far error is bounded by width^2 times the genuine density L1.
This proves uniform convergence, rather than assuming it as an input.
-/

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace TfcTf000.CriticalLog

local instance (N : ℕ) : (lebesgue N).IsNegInvariant := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : (lebesgue N).IsAddLeftInvariant := by
  unfold lebesgue
  infer_instance

def localizedLogGradient (N : ℕ) (rho : Profile N) (x : Space N) : Space N →L[ℝ] ℝ :=
  (∫ z in Metric.ball (0 : Space N) 1,
    (rho (x - z) - rho x) • logSpatialGradient N z ∂lebesgue N) +
  (∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
    rho (x - z) • logSpatialGradient N z ∂lebesgue N)

/-- Outside the unit ball the true force is bounded by one, so actual
translated L1 suffices. No compact support or density height is assumed. -/
theorem logSpatialGradient_far_row_integrable {N : ℕ} {rho : Profile N}
    (h1 : Integrable rho (lebesgue N)) (x : Space N) :
    IntegrableOn (fun z : Space N => rho (x - z) • logSpatialGradient N z)
      (Metric.ball (0 : Space N) 1)ᶜ (lebesgue N) := by
  have hshift : Integrable (fun z : Space N => rho (x - z)) (lebesgue N) :=
    h1.comp_sub_left x
  have hm : AEStronglyMeasurable
      (fun z : Space N => rho (x - z) • logSpatialGradient N z) (lebesgue N) :=
    hshift.aestronglyMeasurable.smul (logSpatialGradient_measurable N).aestronglyMeasurable
  apply hshift.norm.integrableOn.mono' hm.restrict
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
  have hr : 1 ≤ ‖z‖ := le_of_not_gt (by simpa only [mem_compl_iff, mem_ball_zero_iff] using hz)
  calc
    _ = ‖rho (x - z)‖ * ‖z‖⁻¹ := by rw [norm_smul, logSpatialGradient_norm]
    _ ≤ ‖rho (x - z)‖ * 1 :=
      mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hr) (norm_nonneg _)
    _ = _ := mul_one _

private theorem regularizedLogGradient_shift_row_integrable {N : ℕ} {rho : Profile N}
    (h1 : Integrable rho (lebesgue N)) {a : ℝ} (ha : 0 < a) (x : Space N) :
    Integrable (fun z : Space N => rho (x - z) • regularizedLogSpatialGradient N a z)
      (lebesgue N) := by
  have h := (regularizedLogPotentialGradient_row_integrable h1 ha x).comp_sub_left x
  simpa only [sub_sub_cancel] using h

private theorem regularizedLogGradient_near_row_integrable {N : ℕ} {rho : Profile N}
    (h1 : Integrable rho (lebesgue N)) {a : ℝ} (ha : 0 < a) (x : Space N) :
    IntegrableOn (fun z : Space N => (rho (x - z) - rho x) • regularizedLogSpatialGradient N a z)
      (Metric.ball (0 : Space N) 1) (lebesgue N) := by
  have hwhole := regularizedLogGradient_shift_row_integrable h1 ha x
  have hconst : IntegrableOn (fun z : Space N => rho x • regularizedLogSpatialGradient N a z)
      (Metric.ball (0 : Space N) 1) (lebesgue N) :=
    (regularizedLogSpatialGradient_finite_ball_cancellation N ha 1).1.smul (rho x)
  apply (hwhole.integrableOn.sub hconst).congr
  exact Eventually.of_forall fun z => by
    simp only [Pi.sub_apply]
    exact (sub_smul (rho (x - z)) (rho x) (regularizedLogSpatialGradient N a z)).symm

/-- The positive-width gradient equals the finite localized expression.
The constant near density is cancelled by the proved finite odd integral,
before passage to any singular-width limit. -/
theorem regularizedLogPotentialGradient_eq_localized {N : ℕ} {rho : Profile N}
    (h1 : Integrable rho (lebesgue N)) {a : ℝ} (ha : 0 < a) (x : Space N) :
    regularizedLogPotentialGradient N rho a x =
      (∫ z in Metric.ball (0 : Space N) 1,
        (rho (x - z) - rho x) • regularizedLogSpatialGradient N a z ∂lebesgue N) +
      (∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
        rho (x - z) • regularizedLogSpatialGradient N a z ∂lebesgue N) := by
  have hwhole := regularizedLogGradient_shift_row_integrable h1 ha x
  have hcancel := regularizedLogSpatialGradient_finite_ball_cancellation N ha 1
  have hconst : IntegrableOn (fun z : Space N => rho x • regularizedLogSpatialGradient N a z)
      (Metric.ball (0 : Space N) 1) (lebesgue N) := hcancel.1.smul (rho x)
  have hnear :
      (∫ z in Metric.ball (0 : Space N) 1,
        (rho (x - z) - rho x) • regularizedLogSpatialGradient N a z ∂lebesgue N) =
      ∫ z in Metric.ball (0 : Space N) 1,
        rho (x - z) • regularizedLogSpatialGradient N a z ∂lebesgue N := by
    calc
      _ = ∫ z in Metric.ball (0 : Space N) 1,
          (rho (x - z) • regularizedLogSpatialGradient N a z -
            rho x • regularizedLogSpatialGradient N a z) ∂lebesgue N :=
        integral_congr_ae (Eventually.of_forall fun z => sub_smul _ _ _)
      _ = (∫ z in Metric.ball (0 : Space N) 1,
          rho (x - z) • regularizedLogSpatialGradient N a z ∂lebesgue N) -
          ∫ z in Metric.ball (0 : Space N) 1,
            rho x • regularizedLogSpatialGradient N a z ∂lebesgue N :=
        integral_sub hwhole.integrableOn hconst
      _ = _ := by rw [integral_smul, hcancel.2, smul_zero, sub_zero]
  calc
    _ = ∫ z, rho (x - z) • regularizedLogSpatialGradient N a (x - (x - z)) ∂lebesgue N :=
      (integral_sub_left_eq_self (fun y : Space N =>
        rho y • regularizedLogSpatialGradient N a (x - y)) (lebesgue N) x).symm
    _ = ∫ z, rho (x - z) • regularizedLogSpatialGradient N a z ∂lebesgue N :=
      integral_congr_ae (Eventually.of_forall fun z => by
        change rho (x - z) • regularizedLogSpatialGradient N a (x - (x - z)) =
          rho (x - z) • regularizedLogSpatialGradient N a z
        rw [sub_sub_cancel])
    _ = (∫ z in Metric.ball (0 : Space N) 1,
          rho (x - z) • regularizedLogSpatialGradient N a z ∂lebesgue N) +
        (∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
          rho (x - z) • regularizedLogSpatialGradient N a z ∂lebesgue N) :=
      (integral_add_compl measurableSet_ball hwhole).symm
    _ = _ := congrArg (fun L : Space N →L[ℝ] ℝ => L +
      (∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
        rho (x - z) • regularizedLogSpatialGradient N a z ∂lebesgue N)) hnear.symm

/-- One real error bound holds for EVERY spatial point. Both singular
near rows and ordinary far rows have their actual integrability paid. -/
theorem regularizedLogPotentialGradient_error_bound {N : ℕ} (hN : 1 ≤ N) {rho : Profile N}
    (hrho : Continuous rho) (h1 : Integrable rho (lebesgue N)) {gamma C a : ℝ}
    (hg : 0 < gamma) (hC : 0 ≤ C) (ha : 0 < a)
    (hHolder : ∀ x y : Space N, |rho x - rho y| ≤ C * ‖x - y‖ ^ gamma) (x : Space N) :
    ‖regularizedLogPotentialGradient N rho a x - localizedLogGradient N rho x‖ ≤
      (∫ z, nearLogGradientError N gamma C a z ∂lebesgue N) +
        a ^ 2 * ∫ y, ‖rho y‖ ∂lebesgue N := by
  have hnearA := regularizedLogGradient_near_row_integrable h1 ha x
  have hnear0 := logSpatialGradient_near_row_integrable hN hrho hg hC hHolder x
  have hfarA : IntegrableOn (fun z : Space N => rho (x - z) • regularizedLogSpatialGradient N a z)
      (Metric.ball (0 : Space N) 1)ᶜ (lebesgue N) :=
    (regularizedLogGradient_shift_row_integrable h1 ha x).integrableOn
  have hfar0 := logSpatialGradient_far_row_integrable h1 x
  have hNE :
      (∫ z in Metric.ball (0 : Space N) 1,
        (rho (x - z) - rho x) • regularizedLogSpatialGradient N a z ∂lebesgue N) -
      (∫ z in Metric.ball (0 : Space N) 1,
        (rho (x - z) - rho x) • logSpatialGradient N z ∂lebesgue N) =
      ∫ z in Metric.ball (0 : Space N) 1,
        (rho (x - z) - rho x) •
          (regularizedLogSpatialGradient N a z - logSpatialGradient N z) ∂lebesgue N := by
    calc
      _ = ∫ z in Metric.ball (0 : Space N) 1,
          ((rho (x - z) - rho x) • regularizedLogSpatialGradient N a z -
            (rho (x - z) - rho x) • logSpatialGradient N z) ∂lebesgue N :=
        (integral_sub hnearA hnear0).symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun z => (smul_sub _ _ _).symm)
  have hFE :
      (∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
        rho (x - z) • regularizedLogSpatialGradient N a z ∂lebesgue N) -
      (∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
        rho (x - z) • logSpatialGradient N z ∂lebesgue N) =
      ∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
        rho (x - z) •
          (regularizedLogSpatialGradient N a z - logSpatialGradient N z) ∂lebesgue N := by
    calc
      _ = ∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
          (rho (x - z) • regularizedLogSpatialGradient N a z -
            rho (x - z) • logSpatialGradient N z) ∂lebesgue N :=
        (integral_sub hfarA hfar0).symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun z => (smul_sub _ _ _).symm)
  have hEI := nearLogGradientError_integrable hN hg hC ha
  have hnearBound :
      ‖∫ z in Metric.ball (0 : Space N) 1,
        (rho (x - z) - rho x) •
          (regularizedLogSpatialGradient N a z - logSpatialGradient N z) ∂lebesgue N‖ ≤
      ∫ z, nearLogGradientError N gamma C a z ∂lebesgue N := by
    apply (norm_integral_le_of_norm_le hEI.integrableOn ?_).trans
      (setIntegral_le_integral hEI
        (Eventually.of_forall fun z => nearLogGradientError_nonneg N gamma a hC z))
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hmod : |rho (x - z) - rho x| ≤ C * ‖z‖ ^ gamma := by
      simpa only [show (x - z) - x = -z by abel, norm_neg] using hHolder (x - z) x
    rw [norm_smul, Real.norm_eq_abs, nearLogGradientError, indicator_of_mem hz]
    exact mul_le_mul_of_nonneg_right hmod (norm_nonneg _)
  have hshift : Integrable (fun z : Space N => rho (x - z)) (lebesgue N) :=
    h1.comp_sub_left x
  have hMI : Integrable (fun z : Space N => a ^ 2 * ‖rho (x - z)‖) (lebesgue N) :=
    hshift.norm.const_mul (a ^ 2)
  have hfarBound :
      ‖∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
        rho (x - z) •
          (regularizedLogSpatialGradient N a z - logSpatialGradient N z) ∂lebesgue N‖ ≤
      a ^ 2 * ∫ y, ‖rho y‖ ∂lebesgue N := by
    calc
      _ ≤ ∫ z in (Metric.ball (0 : Space N) 1)ᶜ, a ^ 2 * ‖rho (x - z)‖ ∂lebesgue N := by
        apply norm_integral_le_of_norm_le hMI.integrableOn
        filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
        have hr : 1 ≤ ‖z‖ :=
          le_of_not_gt (by simpa only [mem_compl_iff, mem_ball_zero_iff] using hz)
        rw [norm_smul]
        exact (mul_le_mul_of_nonneg_left (regularizedLogSpatialGradient_far_error_bound N ha hr)
          (norm_nonneg (rho (x - z)))).trans_eq (mul_comm _ _)
      _ ≤ ∫ z, a ^ 2 * ‖rho (x - z)‖ ∂lebesgue N :=
        setIntegral_le_integral hMI (Eventually.of_forall fun z =>
          mul_nonneg (sq_nonneg a) (norm_nonneg _))
      _ = _ := by
        rw [integral_const_mul, integral_sub_left_eq_self (fun y : Space N => ‖rho y‖) (lebesgue N) x]
  rw [regularizedLogPotentialGradient_eq_localized h1 ha x, localizedLogGradient]
  have hsplit (A B U V : Space N →L[ℝ] ℝ) : (A + B) - (U + V) = (A - U) + (B - V) := by abel
  rw [hsplit, hNE, hFE]
  exact (norm_add_le _ _).trans (add_le_add hnearBound hfarBound)

/-- The genuine finite near/far error estimate proves uniform convergence
on all spatial points. This is an analytic conclusion, not a premise. -/
theorem regularizedLogPotentialGradient_tendstoUniformly {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrho : Continuous rho) (h1 : Integrable rho (lebesgue N))
    {gamma C : ℝ} (hg : 0 < gamma) (hC : 0 ≤ C)
    (hHolder : ∀ x y : Space N, |rho x - rho y| ≤ C * ‖x - y‖ ^ gamma) :
    TendstoUniformly (regularizedLogPotentialGradient N rho) (localizedLogGradient N rho) (𝓝[>] 0) := by
  have hi : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    (tendsto_id : Tendsto (fun a : ℝ => a) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).mono_left
      nhdsWithin_le_nhds
  have hs : Tendsto (fun a : ℝ => a ^ 2) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa only [zero_pow two_ne_zero] using hi.pow 2
  have ht : Tendsto (fun a : ℝ =>
      (∫ z, nearLogGradientError N gamma C a z ∂lebesgue N) +
        a ^ 2 * ∫ y, ‖rho y‖ ∂lebesgue N) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul, add_zero] using
      (nearLogGradientError_integral_tendsto_zero hN hg hC).add
        (hs.mul_const (∫ y, ‖rho y‖ ∂lebesgue N))
  apply Metric.tendstoUniformly_iff.mpr
  intro epsilon hepsilon
  filter_upwards [ht.eventually (gt_mem_nhds hepsilon),
    show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin] with a haerror ha
  intro x
  rw [dist_eq_norm, norm_sub_rev]
  exact (regularizedLogPotentialGradient_error_bound hN hrho h1 hg hC ha hHolder x).trans_lt haerror

/-- The complete original near/far analytic input package. The redundant
upper restriction gamma<1 retains the frozen source consumer interface. -/
theorem localizedLogGradient_data {N : ℕ} (hN : 1 ≤ N) {rho : Profile N}
    (hrho : Continuous rho) (h1 : Integrable rho (lebesgue N)) {gamma C : ℝ}
    (hg : 0 < gamma) (_hg1 : gamma < 1) (hC : 0 ≤ C)
    (hHolder : ∀ x y : Space N, |rho x - rho y| ≤ C * ‖x - y‖ ^ gamma) :
    (∀ x : Space N, IntegrableOn (fun z : Space N => (rho (x - z) - rho x) • logSpatialGradient N z)
      (Metric.ball (0 : Space N) 1) (lebesgue N)) ∧
    (∀ x : Space N, IntegrableOn (fun z : Space N => rho (x - z) • logSpatialGradient N z)
      (Metric.ball (0 : Space N) 1)ᶜ (lebesgue N)) ∧
    TendstoUniformly (regularizedLogPotentialGradient N rho) (localizedLogGradient N rho) (𝓝[>] 0) :=
  ⟨logSpatialGradient_near_row_integrable hN hrho hg hC hHolder,
    logSpatialGradient_far_row_integrable h1,
    regularizedLogPotentialGradient_tendstoUniformly hN hrho h1 hg hC hHolder⟩

end TfcTf000.CriticalLog
end
end

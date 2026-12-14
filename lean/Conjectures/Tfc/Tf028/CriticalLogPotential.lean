import Conjectures.Tfc.Tf028.CriticalLogFarPotential
import Conjectures.Tfc.Tf028.CriticalLogNearForm
import Conjectures.Tfc.Tf028.CriticalProfileBoundedDCT
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Actual continuous near-log approximations on the whole Euclidean space

F045 / TF028, original Section 4 before density boundedness. The literal
near kernel is approximated by continuous compactly supported clipped
logarithms. Their actual finite positive-power error tends to zero by
dominated convergence; the singular singleton is paid by N>=1 Lebesgue
nullity. No density, profile height or support assumption is used here.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

def clippedNearLogKernel (N : ℕ) (eta : ℝ) : Profile N :=
  fun z => max 0 (-Real.log (max eta ‖z‖))

def nearClipRadius (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

theorem nearClipRadius_pos (j : ℕ) : 0 < nearClipRadius j := by
  unfold nearClipRadius
  positivity

theorem nearClipRadius_tendsto :
    Tendsto nearClipRadius atTop (𝓝 (0 : ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem nearLogKernel_eq_max {N : ℕ} (z : Space N) :
    nearLogKernel N z = max 0 (-Real.log ‖z‖) := by
  by_cases hz : z ∈ Metric.ball (0 : Space N) 1
  · have hz1 : ‖z‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hn : 0 ≤ -Real.log ‖z‖ :=
      neg_nonneg.mpr (Real.log_nonpos (norm_nonneg z) hz1.le)
    rw [nearLogKernel, indicator_of_mem hz, max_eq_right hn]
  · have hz1 : 1 ≤ ‖z‖ := by
      simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hz
    have hn : -Real.log ‖z‖ ≤ 0 := neg_nonpos.mpr (Real.log_nonneg hz1)
    rw [nearLogKernel, indicator_of_notMem hz, max_eq_left hn]

theorem clippedNearLogKernel_continuous {N : ℕ} {eta : ℝ} (he : 0 < eta) :
    Continuous (clippedNearLogKernel N eta) := by
  have hc : Continuous (fun z : Space N => max eta ‖z‖) :=
    continuous_const.max continuous_norm
  exact continuous_const.max (hc.log (fun z =>
    (he.trans_le (le_max_left eta ‖z‖)).ne')).neg

theorem clippedNearLogKernel_bounds {N : ℕ} {eta : ℝ} (he : 0 < eta)
    (z : Space N) :
    0 ≤ clippedNearLogKernel N eta z ∧
      clippedNearLogKernel N eta z ≤ max 0 (-Real.log eta) := by
  refine ⟨le_max_left _ _, max_le_max le_rfl ?_⟩
  exact neg_le_neg (Real.log_le_log he (le_max_left eta ‖z‖))

theorem clippedNearLogKernel_zero_exterior {N : ℕ} (eta : ℝ)
    {z : Space N} (hz : 1 < ‖z‖) : clippedNearLogKernel N eta z = 0 := by
  change max 0 (-Real.log (max eta ‖z‖)) = 0
  exact max_eq_left (neg_nonpos.mpr (Real.log_nonneg
    (hz.le.trans (le_max_right eta ‖z‖))))

theorem clippedNearLogKernel_memLp {N : ℕ} {eta : ℝ} (he : 0 < eta)
    (r : ENNReal) : MemLp (clippedNearLogKernel N eta) r (lebesgue N) :=
  CriticalProfile.bounded_compact_memLp
    (clippedNearLogKernel_continuous he).aestronglyMeasurable
    (clippedNearLogKernel_bounds he)
    (fun _ hz => clippedNearLogKernel_zero_exterior eta hz) r

theorem clippedNearLogKernel_le_near {N : ℕ} (eta : ℝ) {z : Space N}
    (hz : z ≠ 0) : clippedNearLogKernel N eta z ≤ nearLogKernel N z := by
  rw [nearLogKernel_eq_max]
  apply max_le_max le_rfl
  exact neg_le_neg (Real.log_le_log (norm_pos_iff.mpr hz) (le_max_right eta ‖z‖))

theorem clippedNearLogKernel_eq_near {N : ℕ} {eta : ℝ} {z : Space N}
    (hz : eta ≤ ‖z‖) : clippedNearLogKernel N eta z = nearLogKernel N z := by
  rw [nearLogKernel_eq_max]
  change max 0 (-Real.log (max eta ‖z‖)) = max 0 (-Real.log ‖z‖)
  rw [max_eq_right hz]

theorem clippedNearLogKernel_error_le {N : ℕ} (eta : ℝ) {z : Space N}
    (hz : z ≠ 0) :
    ‖clippedNearLogKernel N eta z - nearLogKernel N z‖ ≤ nearLogKernel N z := by
  have hle := clippedNearLogKernel_le_near eta hz
  have hnn : 0 ≤ clippedNearLogKernel N eta z := le_max_left _ _
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith only [hnn]

theorem clippedNearLogKernel_eventually_eq {N : ℕ} {z : Space N} (hz : z ≠ 0) :
    ∀ᶠ j : ℕ in atTop,
      clippedNearLogKernel N (nearClipRadius j) z = nearLogKernel N z := by
  have hsmall : ∀ᶠ j : ℕ in atTop, nearClipRadius j < ‖z‖ :=
    nearClipRadius_tendsto.eventually (gt_mem_nhds (norm_pos_iff.mpr hz))
  exact hsmall.mono fun _ hj => clippedNearLogKernel_eq_near hj.le

/-- The genuine finite-power approximation error, with its singular point
removed only through actual Lebesgue nullity, tends to zero. -/
theorem clippedNearLogKernel_error_power_tendsto {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun j : ℕ => ∫ z,
      ‖clippedNearLogKernel N (nearClipRadius j) z - nearLogKernel N z‖ ^ t
      ∂lebesgue N) atTop (𝓝 (0 : ℝ)) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hne : ∀ᵐ z ∂lebesgue N, z ≠ 0 := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hmajor : Integrable (fun z : Space N => ‖nearLogKernel N z‖ ^ t)
      (lebesgue N) := by
    simpa only [ENNReal.toReal_ofReal ht.le] using
      (nearLogKernel_memLp hN ht).integrable_norm_rpow
        (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top
  have hmeas (j : ℕ) : AEStronglyMeasurable
      (fun z : Space N =>
        ‖clippedNearLogKernel N (nearClipRadius j) z - nearLogKernel N z‖ ^ t)
      (lebesgue N) :=
    (((clippedNearLogKernel_continuous (nearClipRadius_pos j)).measurable.sub
      (nearLogKernel_measurable N)).norm.pow measurable_const).aestronglyMeasurable
  have hbound (j : ℕ) : ∀ᵐ z ∂lebesgue N,
      ‖‖clippedNearLogKernel N (nearClipRadius j) z - nearLogKernel N z‖ ^ t‖ ≤
        ‖nearLogKernel N z‖ ^ t := by
    filter_upwards [hne] with z hz
    have hnorm :
        ‖clippedNearLogKernel N (nearClipRadius j) z - nearLogKernel N z‖ ≤
          ‖nearLogKernel N z‖ := by
      have hKnorm : ‖nearLogKernel N z‖ = nearLogKernel N z :=
        (Real.norm_eq_abs _).trans (abs_of_nonneg (nearLogKernel_nonneg N z))
      rw [hKnorm]
      exact clippedNearLogKernel_error_le _ hz
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hnorm ht.le
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun j : ℕ =>
        ‖clippedNearLogKernel N (nearClipRadius j) z - nearLogKernel N z‖ ^ t)
      atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hne] with z hz
    have heq : (fun j : ℕ =>
        ‖clippedNearLogKernel N (nearClipRadius j) z - nearLogKernel N z‖ ^ t)
        =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
      filter_upwards [clippedNearLogKernel_eventually_eq hz] with j hj
      rw [hj, sub_self, norm_zero, Real.zero_rpow ht.ne']
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
      (Filter.EventuallyEq.symm heq)
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (fun z : Space N => ‖nearLogKernel N z‖ ^ t) hmeas hmajor hbound hpoint

end TfcTf000.CriticalLog
end
end


section

/-!
# Actual near logarithmic potential continuity on the full Lbeta class

F045 / TF028, original Section 4 before density boundedness. Continuous
clipped log kernels give continuous actual potentials using only L1.
Their actual kernel-power error and the paid Holder row estimate give
global uniform convergence at every fixed beta>1. No density height,
compact support, radiality or L2 premise is introduced.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

def nearLogPotential {N : ℕ} (rho : Profile N) : Profile N :=
  fun x => ∫ y, nearLogKernel N (x - y) * rho y ∂lebesgue N

def clippedNearLogPotential {N : ℕ} (eta : ℝ) (rho : Profile N) : Profile N :=
  fun x => ∫ y, clippedNearLogKernel N eta (x - y) * rho y ∂lebesgue N

theorem clippedNearLogPotential_continuous {N : ℕ} {rho : Profile N}
    (h1 : Integrable rho (lebesgue N)) {eta : ℝ} (he : 0 < eta) :
    Continuous (clippedNearLogPotential eta rho) := by
  have hmeas (x : Space N) : AEStronglyMeasurable
      (fun y => clippedNearLogKernel N eta (x - y) * rho y) (lebesgue N) :=
    ((clippedNearLogKernel_continuous he).measurable.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.mul h1.aestronglyMeasurable
  have hbound (x : Space N) : ∀ᵐ y ∂lebesgue N,
      ‖clippedNearLogKernel N eta (x - y) * rho y‖ ≤
        max 0 (-Real.log eta) * ‖rho y‖ := by
    apply Eventually.of_forall
    intro y
    rw [norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (clippedNearLogKernel_bounds he (x - y)).1]
    exact mul_le_mul_of_nonneg_right (clippedNearLogKernel_bounds he (x - y)).2
      (norm_nonneg _)
  apply continuous_iff_continuousAt.mpr
  intro x0
  apply continuousAt_of_dominated (Eventually.of_forall hmeas)
    (Eventually.of_forall hbound) (h1.norm.const_mul (max 0 (-Real.log eta)))
  apply Eventually.of_forall
  intro y
  exact (((clippedNearLogKernel_continuous he).comp
    (continuous_id.sub continuous_const)).mul_const (rho y)).continuousAt

/-- The actual all-space potential difference is controlled by the
literal finite conjugate-power norm of the actual clipped-kernel error. -/
theorem clippedNearLogPotential_error_le {N : ℕ} (hN : 1 ≤ N) {beta : ℝ}
    (hb : 1 < beta) {rho : Profile N}
    (hbeta : MemLp rho (ENNReal.ofReal beta) (lebesgue N))
    (hB : localLq beta rho = 1) (j : ℕ) (x : Space N) :
    |clippedNearLogPotential (nearClipRadius j) rho x - nearLogPotential rho x| ≤
      kernelRowConstant beta
        (clippedNearLogKernel N (nearClipRadius j) - nearLogKernel N) := by
  have ht : 0 < dualExponent beta := zero_lt_one.trans (dualExponent_gt_one hb)
  have hnear := nearLogKernel_memLp hN ht
  have hclip := clippedNearLogKernel_memLp (N := N) (nearClipRadius_pos j)
    (ENNReal.ofReal (dualExponent beta))
  have herror := hclip.sub hnear
  have nearRows := kernel_rows_unit_beta hb hnear hbeta hB
  have clipRows := kernel_rows_unit_beta hb hclip hbeta hB
  have errorRows := kernel_rows_unit_beta hb herror hbeta hB
  have hdiff : clippedNearLogPotential (nearClipRadius j) rho x - nearLogPotential rho x =
      ∫ y, (clippedNearLogKernel N (nearClipRadius j) (x - y) -
        nearLogKernel N (x - y)) * rho y ∂lebesgue N := by
    change (∫ y, clippedNearLogKernel N (nearClipRadius j) (x - y) * rho y ∂lebesgue N) -
      (∫ y, nearLogKernel N (x - y) * rho y ∂lebesgue N) = _
    calc
      _ = ∫ y, clippedNearLogKernel N (nearClipRadius j) (x - y) * rho y -
          nearLogKernel N (x - y) * rho y ∂lebesgue N :=
        (integral_sub (clipRows x).1 (nearRows x).1).symm
      _ = _ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by ring
  rw [hdiff]
  have hnorm : |∫ y, (clippedNearLogKernel N (nearClipRadius j) (x - y) -
      nearLogKernel N (x - y)) * rho y ∂lebesgue N| ≤
      ∫ y, ‖(clippedNearLogKernel N (nearClipRadius j) (x - y) -
        nearLogKernel N (x - y)) * rho y‖ ∂lebesgue N := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun y => (clippedNearLogKernel N (nearClipRadius j) (x - y) -
        nearLogKernel N (x - y)) * rho y)
  exact hnorm.trans (errorRows x).2

theorem clippedNearLogPotential_uniform_tendsto {N : ℕ} (hN : 1 ≤ N) {beta : ℝ}
    (hb : 1 < beta) {rho : Profile N}
    (hbeta : MemLp rho (ENNReal.ofReal beta) (lebesgue N))
    (hB : localLq beta rho = 1) :
    TendstoUniformly (fun j : ℕ => clippedNearLogPotential (nearClipRadius j) rho)
      (nearLogPotential rho) atTop := by
  have ht : 0 < dualExponent beta := zero_lt_one.trans (dualExponent_gt_one hb)
  have hC : Tendsto (fun j : ℕ => kernelRowConstant beta
      (clippedNearLogKernel N (nearClipRadius j) - nearLogKernel N))
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [kernelRowConstant, Pi.sub_apply] using
      (clippedNearLogKernel_error_power_tendsto hN ht).rpow_const_nhds_zero
        (one_div_pos.mpr ht)
  apply Metric.tendstoUniformly_iff.mpr
  intro epsilon hepsilon
  have hsmall : ∀ᶠ j : ℕ in atTop, kernelRowConstant beta
      (clippedNearLogKernel N (nearClipRadius j) - nearLogKernel N) < epsilon :=
    hC.eventually (gt_mem_nhds hepsilon)
  filter_upwards [hsmall] with j hj
  intro x
  calc
    dist (nearLogPotential rho x) (clippedNearLogPotential (nearClipRadius j) rho x) =
        |clippedNearLogPotential (nearClipRadius j) rho x - nearLogPotential rho x| := by
      rw [dist_eq_norm, Real.norm_eq_abs]
      exact abs_sub_comm _ _
    _ ≤ kernelRowConstant beta
        (clippedNearLogKernel N (nearClipRadius j) - nearLogKernel N) :=
      clippedNearLogPotential_error_le hN hb hbeta hB j x
    _ < epsilon := hj

/-- Genuine continuity follows from the actual uniform clipped-potential
limit, at every fixed beta>1, before assuming a profile height bound. -/
theorem nearLogPotential_continuous {N : ℕ} (hN : 1 ≤ N) {beta : ℝ}
    (hb : 1 < beta) {rho : Profile N} (h1 : Integrable rho (lebesgue N))
    (hbeta : MemLp rho (ENNReal.ofReal beta) (lebesgue N))
    (hB : localLq beta rho = 1) : Continuous (nearLogPotential rho) :=
  (clippedNearLogPotential_uniform_tendsto hN hb hbeta hB).continuous
    (Eventually.of_forall fun j : ℕ =>
      clippedNearLogPotential_continuous h1 (nearClipRadius_pos j)).frequently

end TfcTf000.CriticalLog
end
end


section

/-!
# True full-class logarithmic potential before profile boundedness

F045 / TF028, original Section 4. Actual near and far row integrabilities
give the literal real logarithmic potential and its near-minus-far split.
For every original unit density with finite extended far energy, the
logarithmic moment, all finite rows, genuine potential continuity and a
fixed upper bound are derived, with no profile height/support premise.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

theorem logPotential_row_data {N : ℕ} {rho : Profile N} (x : Space N)
    (hnear : Integrable (fun y => nearLogKernel N (x - y) * rho y) (lebesgue N))
    (hfar : Integrable (fun y => farLogKernel N (x - y) * rho y) (lebesgue N)) :
    Integrable (fun y => (-Real.log ‖x - y‖) * rho y) (lebesgue N) ∧
      logPotential rho x = nearLogPotential rho x - farLogPotential rho x := by
  have hpoint (y : Space N) :
      nearLogKernel N (x - y) * rho y - farLogKernel N (x - y) * rho y =
        (-Real.log ‖x - y‖) * rho y := by
    rw [← nearLogKernel_sub_farLogKernel N (x - y)]
    ring
  refine ⟨(hnear.sub hfar).congr (Eventually.of_forall hpoint), ?_⟩
  calc
    logPotential rho x = ∫ y,
        nearLogKernel N (x - y) * rho y - farLogKernel N (x - y) * rho y
        ∂lebesgue N := integral_congr_ae (Eventually.of_forall fun y => (hpoint y).symm)
    _ = nearLogPotential rho x - farLogPotential rho x := integral_sub hnear hfar

/-- Every finite-energy member of the actual full nonradial class has
the source potential data before a height bound or support conclusion. -/
theorem DensityClass.logPotential_data {N : ℕ} (hN : 1 ≤ N) {beta : ℝ}
    (hb : 1 < beta) {rho : Profile N} (hrho : DensityClass N beta rho)
    (hfinite : FiniteFarEnergy rho) :
    FiniteLogMoment rho ∧
      (∀ x : Space N, Integrable (fun y => (-Real.log ‖x - y‖) * rho y) (lebesgue N)) ∧
      Continuous (logPotential rho) ∧
      (∀ x : Space N, logPotential rho x ≤ kernelRowConstant beta (nearLogKernel N)) := by
  have hlog := hrho.finite_log_moment hfinite
  have h1 : Integrable rho (lebesgue N) := memLp_one_iff_integrable.mp hrho.memLp_one
  have nearRows := hrho.near_rows_data hN hb
  have farRows := farLogPotential_rows h1 hlog
  have fullRows (x : Space N) := logPotential_row_data x (nearRows x).1 (farRows x)
  have heq : logPotential rho = nearLogPotential rho - farLogPotential rho := by
    funext x
    exact (fullRows x).2
  have hcontinuous : Continuous (logPotential rho) := by
    rw [heq]
    exact (nearLogPotential_continuous hN hb h1 hrho.memLp_beta hrho.beta_moment).sub
      (farLogPotential_continuous h1 hlog)
  refine ⟨hlog, fun x => (fullRows x).1, hcontinuous, ?_⟩
  intro x
  have hfar0 : 0 ≤ farLogPotential rho x := by
    apply integral_nonneg_of_ae
    filter_upwards [hrho.nonnegative] with y hy
    have hyn : 0 ≤ rho y := hy
    exact mul_nonneg (farLogKernel_nonneg N (x - y)) hyn
  calc
    logPotential rho x = nearLogPotential rho x - farLogPotential rho x := (fullRows x).2
    _ ≤ |nearLogPotential rho x| := by
      linarith only [hfar0, le_abs_self (nearLogPotential rho x)]
    _ ≤ kernelRowConstant beta (nearLogKernel N) := (nearRows x).2

end TfcTf000.CriticalLog
end
end

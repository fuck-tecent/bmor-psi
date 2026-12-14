import Mathlib
import Conjectures.Tfc.Tf004.AllGroundLargeQ
import Conjectures.Tfc.Tf018.PeakBound
import Conjectures.Tfc.Tf018.AnnularHolder

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf018

open TfcTf000 TfcTf000.LargeQ TfcTf000.Endpoint TfcTf000.SmallSetInteraction
open TfcTf000.BoundaryScalar TfcTf000.RadialBoundary TfcTf000.OriginalSymmetry

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

private theorem qMid_gt_two_mul {p : ℝ} (hp : 2 < p) : 2 * p < qMid p := by
  have ht := threshold_gt_two_mul hp
  unfold qMid
  linarith

private theorem logGrowthFloor_at_threshold_sub {p q : ℝ} (hp : 2 < p) :
    logGrowthFloor p q = p - (p - 2) / p * (threshold p - q) := by
  have hp0 : p ≠ 0 := by linarith
  have hp2 : p - 2 ≠ 0 := (sub_pos.mpr hp).ne'
  unfold logGrowthFloor threshold
  field_simp [hp0, hp2]
  ring

private theorem logGrowthFloor_gt_of_near_threshold {p δ q : ℝ} (hp : 2 < p) (hδ : 0 < δ)
    (hq_low : threshold p - p * δ / (p - 2) < q) :
    p - δ < logGrowthFloor p q := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  have hsub : threshold p - q < p * δ / (p - 2) := by linarith
  have hmul : (p - 2) / p * (threshold p - q) < (p - 2) / p * (p * δ / (p - 2)) :=
    mul_lt_mul_of_pos_left hsub (div_pos hp2 hp0)
  have hsimp : (p - 2) / p * (p * δ / (p - 2)) = δ := by
    field_simp [hp0.ne', hp2.ne']
  rw [hsimp] at hmul
  rw [logGrowthFloor_at_threshold_sub hp]
  linarith

private theorem exp_neg_le_one_sub {u K : ℝ} (hu0 : 0 ≤ u) (huK : u ≤ K) :
    Real.exp (-u) ≤ 1 - u / (1 + K) := by
  have h1u : 0 < 1 + u := by linarith
  have hexp : 1 + u ≤ Real.exp u := by
    linarith [Real.add_one_le_exp u]
  have hinv : Real.exp (-u) ≤ 1 / (1 + u) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le h1u hexp
  have hfrac : u / (1 + K) ≤ u / (1 + u) :=
    div_le_div_of_nonneg_left hu0 h1u (by linarith)
  have h1 : 1 / (1 + u) = 1 - u / (1 + u) := by
    field_simp [h1u.ne']
    ring
  linarith

private theorem annular_log_contraction {θ u K : ℝ} (hθ0 : 0 ≤ θ)
    (hu0 : 0 ≤ u) (huK : u ≤ K) :
    (1 - θ) + θ * Real.exp (-u) ≤ Real.exp (-(θ * u / (1 + K))) := by
  have h1 : (1 - θ) + θ * Real.exp (-u) ≤ 1 - θ * u / (1 + K) := by
    have he := mul_le_mul_of_nonneg_left (exp_neg_le_one_sub hu0 huK) hθ0
    linarith [show θ * (1 - u / (1 + K)) = θ - θ * u / (1 + K) by ring]
  have h2 : 1 - θ * u / (1 + K) ≤ Real.exp (-(θ * u / (1 + K))) := by
    linarith [Real.add_one_le_exp (-(θ * u / (1 + K)))]
  exact h1.trans h2

private def outerAnnulus (N : ℕ) (r0 : ℝ) : Set (Space N) :=
  unitBall N \ Metric.closedBall 0 (1 - r0)

private theorem outerAnnulus_measurable (N : ℕ) (r0 : ℝ) :
    MeasurableSet (outerAnnulus N r0) :=
  measurableSet_ball.diff measurableSet_closedBall

private theorem outerAnnulus_measureReal_pos {N : ℕ} (hN : 1 ≤ N) {r0 : ℝ}
    (hr0 : 0 < r0) (hr0_half : r0 ≤ 1 / 2) :
    0 < (lebesgue N).real (outerAnnulus N r0) := by
  have : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have : (lebesgue N).IsOpenPosMeasure := by unfold lebesgue; infer_instance
  obtain ⟨e, he⟩ := exists_norm_eq (Space N) (zero_le_one : (0 : ℝ) ≤ 1)
  have hopen : IsOpen (outerAnnulus N r0) :=
    Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hne : (outerAnnulus N r0).Nonempty := by
    refine ⟨(1 - r0 / 2) • e, ?_, ?_⟩
    · simp only [unitBall, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        he, mul_one, abs_of_pos (by linarith : 0 < 1 - r0 / 2)]
      linarith
    · simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        he, mul_one, abs_of_pos (by linarith : 0 < 1 - r0 / 2), not_le]
      linarith
  have hmeas_ne : (lebesgue N) (outerAnnulus N r0) ≠ 0 :=
    hopen.measure_ne_zero (lebesgue N) hne
  have hmeas_lt : (lebesgue N) (outerAnnulus N r0) < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top
  exact ENNReal.toReal_pos hmeas_ne hmeas_lt.ne

private def contractionDelta (N : ℕ) (alpha p M r0 : ℝ) : ℝ :=
  let c_low := rieszConstant N alpha * (2 : ℝ) ^ (alpha - (N : ℝ))
  let K_max := M ^ p * ((2 : ℝ) ^ alpha * kernelMassOne N alpha + 1)
  let θ := min (1 / 2) (c_low * (lebesgue N).real (outerAnnulus N r0) / K_max)
  let K_u := p * Real.log M / 2
  θ * (p / 4) / (1 + K_u)

private theorem contractionDelta_pos {N : ℕ} (hN : 1 ≤ N) {alpha p M r0 : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hp : 0 < p) (hM : 1 ≤ M)
    (hr0 : 0 < r0) (hr0_half : r0 ≤ 1 / 2) :
    0 < contractionDelta N alpha p M r0 := by
  unfold contractionDelta
  dsimp only
  have hc_low : 0 < rieszConstant N alpha * (2 : ℝ) ^ (alpha - (N : ℝ)) :=
    mul_pos (rieszConstant_pos ha haN) (Real.rpow_pos_of_pos two_pos _)
  have hK_max : 0 < M ^ p * ((2 : ℝ) ^ alpha * kernelMassOne N alpha + 1) :=
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) p)
      (add_pos_of_nonneg_of_pos
        (mul_nonneg (Real.rpow_nonneg two_pos.le _) (kernelMassOne_nonneg ha haN)) zero_lt_one)
  have hS : 0 < (lebesgue N).real (outerAnnulus N r0) :=
    outerAnnulus_measureReal_pos hN hr0 hr0_half
  have hθ : 0 < min (1 / 2)
      (rieszConstant N alpha * (2 : ℝ) ^ (alpha - (N : ℝ)) *
        (lebesgue N).real (outerAnnulus N r0) /
        (M ^ p * ((2 : ℝ) ^ alpha * kernelMassOne N alpha + 1))) :=
    lt_min (by norm_num) (div_pos (mul_pos hc_low hS) hK_max)
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hKu : 0 < 1 + p * Real.log M / 2 := by positivity
  exact div_pos (mul_pos hθ (by positivity)) hKu

private theorem profileKernel_upper_of_peak {N : ℕ} (hN : 1 ≤ N) {alpha p M : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hp : 0 < p) (hM : 1 ≤ M)
    {v : Profile N} (hvC : ContinuousOn v (closedUnitBall N))
    (hv1 : ∀ y ∈ closedUnitBall N, 1 ≤ v y) (hvM : ∀ y ∈ closedUnitBall N, v y ≤ M)
    {x : Space N} (hx : x ∈ closedUnitBall N) :
    profileKernel N alpha p v x ≤ M ^ p * ((2 : ℝ) ^ alpha * kernelMassOne N alpha + 1) := by
  have hrow := (profileKernel_row_and_continuous hN ha haN hp.le hvC).1 x
  have hcut : Integrable (fun y => M ^ p * kernelCutoff N alpha 2 (x - y)) (lebesgue N) :=
    ((kernelCutoff_integrable hN ha haN 2).comp_sub_left x).const_mul (M ^ p)
  have hle : (fun y => rieszKernel N alpha (x - y) * profileDensity p v y) ≤ᵐ[lebesgue N]
      (fun y => M ^ p * kernelCutoff N alpha 2 (x - y)) := by
    filter_upwards [] with y
    by_cases hy : y ∈ unitBall N
    · have hx1 : ‖x‖ ≤ 1 := by
        simpa only [closedUnitBall, Metric.mem_closedBall, dist_zero_right] using hx
      have hy1 : ‖y‖ < 1 := by
        simpa only [unitBall, Metric.mem_ball, dist_zero_right] using hy
      have hxy2 : x - y ∈ Metric.ball (0 : Space N) 2 := by
        simp only [Metric.mem_ball, dist_zero_right]
        linarith [norm_sub_le x y]
      have hyB : y ∈ closedUnitBall N := Metric.ball_subset_closedBall hy
      have hrho_le : profileDensity p v y ≤ M ^ p := by
        simp only [profileDensity, indicator_of_mem hy, absPow,
          abs_of_nonneg (zero_le_one.trans (hv1 y hyB))]
        exact Real.rpow_le_rpow (zero_le_one.trans (hv1 y hyB)) (hvM y hyB) hp.le
      simp only [kernelCutoff, indicator_of_mem hxy2]
      calc
        rieszKernel N alpha (x - y) * profileDensity p v y ≤
            rieszKernel N alpha (x - y) * M ^ p :=
          mul_le_mul_of_nonneg_left hrho_le (rieszKernel_nonneg ha haN (x - y))
        _ = M ^ p * rieszKernel N alpha (x - y) := mul_comm _ _
    · simp only [profileDensity, indicator_of_notMem hy, mul_zero]
      exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hM) p)
        (kernelCutoff_nonneg ha haN (x - y))
  have hint := integral_mono_ae hrow hcut hle
  have htrans : (∫ y, kernelCutoff N alpha 2 (x - y) ∂lebesgue N) =
      (2 : ℝ) ^ alpha * kernelMassOne N alpha := by
    have hsub : (∫ y, kernelCutoff N alpha 2 (x - y) ∂lebesgue N) =
        ∫ z, kernelCutoff N alpha 2 z ∂lebesgue N :=
      integral_sub_left_eq_self (kernelCutoff N alpha 2) (lebesgue N) x
    rw [hsub, kernelCutoff, integral_indicator measurableSet_ball]
    exact kernel_ball_integral_scale two_pos
  rw [integral_const_mul, htrans] at hint
  have hMp : 0 ≤ M ^ p := Real.rpow_nonneg (zero_le_one.trans hM) p
  calc
    profileKernel N alpha p v x ≤ M ^ p * ((2 : ℝ) ^ alpha * kernelMassOne N alpha) := hint
    _ ≤ M ^ p * ((2 : ℝ) ^ alpha * kernelMassOne N alpha + 1) := by nlinarith

private theorem profileKernel_nonstrict_lower {N : ℕ} (hN : 1 ≤ N) {alpha p A : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hp : 0 < p) {v1 v2 : Profile N}
    (h1C : ContinuousOn v1 (closedUnitBall N)) (h2C : ContinuousOn v2 (closedUnitBall N))
    (h1 : ∀ y ∈ closedUnitBall N, 1 ≤ v1 y) (h2 : ∀ y ∈ closedUnitBall N, 1 ≤ v2 y)
    (hlower : ∀ y ∈ closedUnitBall N, A ≤ profileLogRatio v1 v2 y)
    (x : Space N) :
    Real.exp (p * A) * profileKernel N alpha p v2 x ≤ profileKernel N alpha p v1 x := by
  let c := Real.exp (p * A)
  have hf : Integrable (fun y => c * (rieszKernel N alpha (x - y) * profileDensity p v2 y))
      (lebesgue N) :=
    ((profileKernel_row_and_continuous hN ha haN hp.le h2C).1 x).const_mul c
  have hg : Integrable (fun y => rieszKernel N alpha (x - y) * profileDensity p v1 y)
      (lebesgue N) :=
    (profileKernel_row_and_continuous hN ha haN hp.le h1C).1 x
  have hle : (fun y => c * (rieszKernel N alpha (x - y) * profileDensity p v2 y)) ≤ᵐ[lebesgue N]
      (fun y => rieszKernel N alpha (x - y) * profileDensity p v1 y) := by
    filter_upwards [] with y
    by_cases hy : y ∈ unitBall N
    · have hrho : c * profileDensity p v2 y ≤ profileDensity p v1 y := by
        rw [profileDensity_ratio h1 h2 hy]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (hlower y (Metric.ball_subset_closedBall hy)) hp.le))
          (zero_le_one.trans (profileDensity_one_le hp.le h2 hy))
      calc
        c * (rieszKernel N alpha (x - y) * profileDensity p v2 y) =
            rieszKernel N alpha (x - y) * (c * profileDensity p v2 y) := by ring
        _ ≤ rieszKernel N alpha (x - y) * profileDensity p v1 y :=
          mul_le_mul_of_nonneg_left hrho (rieszKernel_nonneg ha haN (x - y))
    · simp only [profileDensity, indicator_of_notMem hy, mul_zero, le_refl]
  have hi := integral_mono_ae hf hg hle
  simpa only [profileKernel, densityPotential, integral_const_mul] using hi

private theorem profileKernel_annular_upper_case {N : ℕ} (hN : 1 ≤ N)
    {alpha p M r0 A B : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hp : 0 < p) (hM : 1 ≤ M) (hr0 : 0 < r0) (hr0_half : r0 ≤ 1 / 2)
    {v1 v2 : Profile N}
    (h1C : ContinuousOn v1 (closedUnitBall N)) (h2C : ContinuousOn v2 (closedUnitBall N))
    (h1 : ∀ y ∈ closedUnitBall N, 1 ≤ v1 y) (h2 : ∀ y ∈ closedUnitBall N, 1 ≤ v2 y)
    (h2M : ∀ y ∈ closedUnitBall N, v2 y ≤ M)
    (hupper : ∀ y ∈ closedUnitBall N, profileLogRatio v1 v2 y ≤ B)
    (hann : ∀ y ∈ closedUnitBall N, 1 - r0 ≤ ‖y‖ → |profileLogRatio v1 v2 y| ≤ (B - A) / 4)
    (hAB : A ≤ B) (hBhalf : (B - A) / 2 ≤ B) (hBA_le : B - A ≤ 2 * Real.log M)
    {x : Space N} (hx : x ∈ closedUnitBall N) :
    profileKernel N alpha p v1 x / profileKernel N alpha p v2 x ≤
      Real.exp (p * B - contractionDelta N alpha p M r0 * (B - A)) := by
  have : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let c_low := rieszConstant N alpha * (2 : ℝ) ^ (alpha - (N : ℝ))
  let K_max := M ^ p * ((2 : ℝ) ^ alpha * kernelMassOne N alpha + 1)
  let θ := min (1 / 2) (c_low * (lebesgue N).real (outerAnnulus N r0) / K_max)
  let K_u := p * Real.log M / 2
  have hc_low_pos : 0 < c_low :=
    mul_pos (rieszConstant_pos ha haN) (Real.rpow_pos_of_pos two_pos _)
  have hK_max_pos : 0 < K_max :=
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) p)
      (add_pos_of_nonneg_of_pos
        (mul_nonneg (Real.rpow_nonneg two_pos.le _) (kernelMassOne_nonneg ha haN)) zero_lt_one)
  have hS_pos : 0 < (lebesgue N).real (outerAnnulus N r0) :=
    outerAnnulus_measureReal_pos hN hr0 hr0_half
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos (mul_pos hc_low_pos hS_pos) hK_max_pos)
  let u := p * (B - A) / 4
  have hu0 : 0 ≤ u := by
    dsimp only [u]
    have hBA : 0 ≤ B - A := sub_nonneg.mpr hAB
    positivity
  have huK : u ≤ K_u := by
    dsimp only [u, K_u]
    have hm := mul_le_mul_of_nonneg_left hBA_le hp.le
    linarith
  have h1_sub : 0 ≤ 1 - Real.exp (-u) := by
    have hle : Real.exp (-u) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_zero] at hle
    linarith
  let indS : Profile N := (outerAnnulus N r0).indicator (fun _ => (1 : ℝ))
  have hindS_int : Integrable indS (lebesgue N) := by
    refine (ballIndicator_integrable N).mono' ?_ ?_
    · exact (measurable_const.indicator (outerAnnulus_measurable N r0)).aestronglyMeasurable
    · filter_upwards [] with y
      by_cases hy : y ∈ outerAnnulus N r0
      · simp only [indS, Endpoint.ballIndicator, indicator_of_mem hy,
          indicator_of_mem hy.1, norm_one, le_refl]
      · simp only [indS, indicator_of_notMem hy, norm_zero]
        by_cases hyb : y ∈ unitBall N <;>
          simp [Endpoint.ballIndicator, hyb]
  have hindS_eq : (∫ y, indS y ∂lebesgue N) = (lebesgue N).real (outerAnnulus N r0) :=
    integral_indicator_one (outerAnnulus_measurable N r0)
  have hrow1 := (profileKernel_row_and_continuous hN ha haN hp.le h1C).1 x
  have hrow2 := (profileKernel_row_and_continuous hN ha haN hp.le h2C).1 x
  let d := Real.exp (p * B) * (1 - Real.exp (-u)) * c_low
  have hrhs_int : Integrable
      (fun y => Real.exp (p * B) * (rieszKernel N alpha (x - y) * profileDensity p v2 y) -
        d * indS y) (lebesgue N) :=
    (hrow2.const_mul (Real.exp (p * B))).sub (hindS_int.const_mul d)
  have hne : ∀ᵐ y ∂lebesgue N, y ≠ x := by
    simpa [lebesgue] using (volume : Measure (Space N)).ae_ne x
  have hle_ae : (fun y => rieszKernel N alpha (x - y) * profileDensity p v1 y) ≤ᵐ[lebesgue N]
      (fun y => Real.exp (p * B) * (rieszKernel N alpha (x - y) * profileDensity p v2 y) -
        d * indS y) := by
    filter_upwards [hne] with y hyx
    by_cases hyS : y ∈ outerAnnulus N r0
    · have hyB : y ∈ unitBall N := hyS.1
      have hyClosed : y ∈ closedUnitBall N := Metric.ball_subset_closedBall hyB
      have hyNorm : 1 - r0 ≤ ‖y‖ := by
        have hnot : y ∉ Metric.closedBall (0 : Space N) (1 - r0) := hyS.2
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
        exact hnot.le
      have hz_ann : profileLogRatio v1 v2 y ≤ B - (B - A) / 4 := by
        have habs := (abs_le.mp (hann y hyClosed hyNorm)).2
        linarith
      have hrho_ann : profileDensity p v1 y ≤
          Real.exp (p * B - u) * profileDensity p v2 y := by
        rw [profileDensity_ratio h1 h2 hyB]
        have hexp_le : Real.exp (p * profileLogRatio v1 v2 y) ≤ Real.exp (p * B - u) := by
          apply Real.exp_le_exp.mpr
          have hm := mul_le_mul_of_nonneg_left hz_ann hp.le
          dsimp only [u]
          linarith
        exact mul_le_mul_of_nonneg_right hexp_le
          (zero_le_one.trans (profileDensity_one_le hp.le h2 hyB))
      have hxy : x - y ≠ 0 := fun h => hyx (sub_eq_zero.mp h).symm
      have hnorm2 : ‖x - y‖ ≤ 2 := by
        have hx' : ‖x‖ ≤ 1 := by
          simpa only [closedUnitBall, Metric.mem_closedBall, dist_zero_right] using hx
        have hy' : ‖y‖ ≤ 1 := by
          simpa only [closedUnitBall, Metric.mem_closedBall, dist_zero_right] using hyClosed
        linarith [norm_sub_le x y]
      have hk_low : c_low ≤ rieszKernel N alpha (x - y) := by
        rw [rieszKernel_eq_of_ne_zero N alpha hxy]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hxy) hnorm2 (sub_nonpos.mpr haN.le))
          (rieszConstant_pos ha haN).le
      have hprod_low : c_low ≤ rieszKernel N alpha (x - y) * profileDensity p v2 y := by
        calc
          c_low = c_low * 1 := (mul_one _).symm
          _ ≤ rieszKernel N alpha (x - y) * profileDensity p v2 y :=
            mul_le_mul hk_low (profileDensity_one_le hp.le h2 hyB) zero_le_one
              (rieszKernel_nonneg ha haN (x - y))
      have hexp_split : Real.exp (p * B - u) = Real.exp (p * B) * Real.exp (-u) := by
        rw [sub_eq_add_neg, Real.exp_add]
      simp only [indS, indicator_of_mem hyS, mul_one]
      have hstep1 : rieszKernel N alpha (x - y) * profileDensity p v1 y ≤
          rieszKernel N alpha (x - y) * (Real.exp (p * B - u) * profileDensity p v2 y) :=
        mul_le_mul_of_nonneg_left hrho_ann (rieszKernel_nonneg ha haN (x - y))
      have hstep2 : Real.exp (p * B) * (1 - Real.exp (-u)) * c_low ≤
          Real.exp (p * B) * (1 - Real.exp (-u)) *
            (rieszKernel N alpha (x - y) * profileDensity p v2 y) :=
        mul_le_mul_of_nonneg_left hprod_low
          (mul_nonneg (Real.exp_pos (p * B)).le h1_sub)
      rw [hexp_split] at hstep1
      dsimp only [d]
      nlinarith
    · simp only [indS, indicator_of_notMem hyS, mul_zero, sub_zero]
      by_cases hyB : y ∈ unitBall N
      · have hrho : profileDensity p v1 y ≤ Real.exp (p * B) * profileDensity p v2 y := by
          rw [profileDensity_ratio h1 h2 hyB]
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (hupper y (Metric.ball_subset_closedBall hyB)) hp.le))
            (zero_le_one.trans (profileDensity_one_le hp.le h2 hyB))
        calc
          rieszKernel N alpha (x - y) * profileDensity p v1 y ≤
              rieszKernel N alpha (x - y) * (Real.exp (p * B) * profileDensity p v2 y) :=
            mul_le_mul_of_nonneg_left hrho (rieszKernel_nonneg ha haN (x - y))
          _ = Real.exp (p * B) * (rieszKernel N alpha (x - y) * profileDensity p v2 y) := by ring
      · simp only [profileDensity, indicator_of_notMem hyB, mul_zero, le_refl]
  have hint := integral_mono_ae hrow1 hrhs_int hle_ae
  rw [integral_sub (hrow2.const_mul (Real.exp (p * B))) (hindS_int.const_mul d),
    integral_const_mul, integral_const_mul, hindS_eq] at hint
  change profileKernel N alpha p v1 x ≤
    Real.exp (p * B) * profileKernel N alpha p v2 x -
      d * (lebesgue N).real (outerAnnulus N r0) at hint
  have hK2_pos : 0 < profileKernel N alpha p v2 x :=
    profileKernel_pos hN ha haN hp.le h2C h2 hx
  have hK2_le : profileKernel N alpha p v2 x ≤ K_max :=
    profileKernel_upper_of_peak hN ha haN hp hM h2C h2 h2M hx
  have hθ_le_ratio : θ ≤ c_low * (lebesgue N).real (outerAnnulus N r0) /
      profileKernel N alpha p v2 x := by
    calc
      θ ≤ c_low * (lebesgue N).real (outerAnnulus N r0) / K_max := min_le_right _ _
      _ ≤ c_low * (lebesgue N).real (outerAnnulus N r0) / profileKernel N alpha p v2 x :=
        div_le_div_of_nonneg_left (mul_nonneg hc_low_pos.le hS_pos.le) hK2_pos hK2_le
  have hdiv : profileKernel N alpha p v1 x / profileKernel N alpha p v2 x ≤
      Real.exp (p * B) * ((1 - θ) + θ * Real.exp (-u)) := by
    apply (div_le_iff₀ hK2_pos).mpr
    have hmul_θ : θ * profileKernel N alpha p v2 x ≤
        c_low * (lebesgue N).real (outerAnnulus N r0) :=
      (le_div_iff₀ hK2_pos).mp hθ_le_ratio
    have hmul_exp : Real.exp (p * B) * (1 - Real.exp (-u)) *
          (θ * profileKernel N alpha p v2 x) ≤
        d * (lebesgue N).real (outerAnnulus N r0) := by
      dsimp only [d]
      calc
        Real.exp (p * B) * (1 - Real.exp (-u)) * (θ * profileKernel N alpha p v2 x) ≤
            Real.exp (p * B) * (1 - Real.exp (-u)) *
              (c_low * (lebesgue N).real (outerAnnulus N r0)) :=
          mul_le_mul_of_nonneg_left hmul_θ (mul_nonneg (Real.exp_pos _).le h1_sub)
        _ = Real.exp (p * B) * (1 - Real.exp (-u)) * c_low *
              (lebesgue N).real (outerAnnulus N r0) := by ring
    nlinarith
  have hcontr := annular_log_contraction hθ_pos.le hu0 huK
  have heq_exp : -(θ * u / (1 + K_u)) = -(contractionDelta N alpha p M r0 * (B - A)) := by
    unfold contractionDelta
    dsimp only [c_low, K_max, θ, K_u, u]
    ring
  rw [heq_exp] at hcontr
  calc
    profileKernel N alpha p v1 x / profileKernel N alpha p v2 x ≤
        Real.exp (p * B) * ((1 - θ) + θ * Real.exp (-u)) := hdiv
    _ ≤ Real.exp (p * B) * Real.exp (-(contractionDelta N alpha p M r0 * (B - A))) :=
      mul_le_mul_of_nonneg_left hcontr (Real.exp_pos _).le
    _ = Real.exp (p * B - contractionDelta N alpha p M r0 * (B - A)) := by
      rw [← Real.exp_add]
      rfl

private theorem kernelLogRatio_quantitative_oscillation {N : ℕ} (hN : 1 ≤ N)
    {alpha p M r0 A B : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hp : 0 < p) (hM : 1 ≤ M) (hr0 : 0 < r0) (hr0_half : r0 ≤ 1 / 2)
    {v1 v2 : Profile N}
    (h1C : ContinuousOn v1 (closedUnitBall N)) (h2C : ContinuousOn v2 (closedUnitBall N))
    (h1 : ∀ y ∈ closedUnitBall N, 1 ≤ v1 y) (h2 : ∀ y ∈ closedUnitBall N, 1 ≤ v2 y)
    (h1M : ∀ y ∈ closedUnitBall N, v1 y ≤ M) (h2M : ∀ y ∈ closedUnitBall N, v2 y ≤ M)
    (hlower : ∀ y ∈ closedUnitBall N, A ≤ profileLogRatio v1 v2 y)
    (hupper : ∀ y ∈ closedUnitBall N, profileLogRatio v1 v2 y ≤ B)
    (hann : ∀ y ∈ closedUnitBall N, 1 - r0 ≤ ‖y‖ → |profileLogRatio v1 v2 y| ≤ (B - A) / 4)
    (hAB : A ≤ B) (hBA_le : B - A ≤ 2 * Real.log M)
    {xA xB : Space N} (hxA : xA ∈ closedUnitBall N) (hxB : xB ∈ closedUnitBall N) :
    kernelLogRatio N alpha p v1 v2 xB - kernelLogRatio N alpha p v1 v2 xA ≤
      (p - contractionDelta N alpha p M r0) * (B - A) := by
  have hK1A := profileKernel_pos hN ha haN hp.le h1C h1 hxA
  have hK2A := profileKernel_pos hN ha haN hp.le h2C h2 hxA
  have hK1B := profileKernel_pos hN ha haN hp.le h1C h1 hxB
  have hK2B := profileKernel_pos hN ha haN hp.le h2C h2 hxB
  by_cases hBhalf : (B - A) / 2 ≤ B
  · have hupB := profileKernel_annular_upper_case hN ha haN hp hM hr0 hr0_half
      h1C h2C h1 h2 h2M hupper hann hAB hBhalf hBA_le hxB
    have hloA := (le_div_iff₀ hK2A).mpr
      (profileKernel_nonstrict_lower hN ha haN hp h1C h2C h1 h2 hlower xA)
    have hlogB := Real.log_le_log (div_pos hK1B hK2B) hupB
    have hlogA := Real.log_le_log (Real.exp_pos (p * A)) hloA
    rw [Real.log_exp, Real.log_div hK1B.ne' hK2B.ne'] at hlogB
    rw [Real.log_exp, Real.log_div hK1A.ne' hK2A.ne'] at hlogA
    dsimp only [kernelLogRatio]
    linarith
  · have hAhalf : ((-A) - (-B)) / 2 ≤ -A := by linarith
    have hAB_swap : -B ≤ -A := by linarith
    have hBA_swap : (-A) - (-B) ≤ 2 * Real.log M := by linarith
    have hupper_swap : ∀ y ∈ closedUnitBall N, profileLogRatio v2 v1 y ≤ -A := by
      intro y hy
      have hl := hlower y hy
      dsimp only [profileLogRatio] at hl ⊢
      linarith
    have hlower_swap : ∀ y ∈ closedUnitBall N, -B ≤ profileLogRatio v2 v1 y := by
      intro y hy
      have hu := hupper y hy
      dsimp only [profileLogRatio] at hu ⊢
      linarith
    have hann_swap : ∀ y ∈ closedUnitBall N, 1 - r0 ≤ ‖y‖ →
        |profileLogRatio v2 v1 y| ≤ ((-A) - (-B)) / 4 := by
      intro y hy hyn
      have ha_y := hann y hy hyn
      have heq : profileLogRatio v2 v1 y = -(profileLogRatio v1 v2 y) := by
        dsimp only [profileLogRatio]
        ring
      rw [heq, abs_neg]
      linarith
    have hupA := profileKernel_annular_upper_case hN ha haN hp hM hr0 hr0_half
      h2C h1C h2 h1 h1M hupper_swap hann_swap hAB_swap hAhalf hBA_swap hxA
    have hloB := (le_div_iff₀ hK1B).mpr
      (profileKernel_nonstrict_lower hN ha haN hp h2C h1C h2 h1 hlower_swap xB)
    have hlogA := Real.log_le_log (div_pos hK2A hK1A) hupA
    have hlogB := Real.log_le_log (Real.exp_pos (p * (-B))) hloB
    rw [Real.log_exp, Real.log_div hK2A.ne' hK1A.ne'] at hlogA
    rw [Real.log_exp, Real.log_div hK2B.ne' hK1B.ne'] at hlogB
    have hsub_eq : (-A) - (-B) = B - A := by ring
    rw [hsub_eq] at hlogA
    dsimp only [kernelLogRatio]
    linarith

private theorem innerProfile_log_growth_general_nonneg {params : Parameters}
    {u1 u2 : Profile params.N} (w1 : WeakRadialWitness u1) (w2 : WeakRadialWitness u2)
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2) (hp2 : 2 < params.p)
    {x : Space params.N} (hx : x ∈ closedUnitBall params.N)
    (hz : 0 ≤ profileLogRatio (innerProfile (params := params) w1)
      (innerProfile (params := params) w2) x) :
    logGrowthFloor params.p params.q *
        profileLogRatio (innerProfile (params := params) w1)
          (innerProfile (params := params) w2) x ≤
      Real.log (boundaryNonlinearity params.p params.q
        (jumpValue params.p params.q * innerProfile (params := params) w1 x)) -
      Real.log (boundaryNonlinearity params.p params.q
        (jumpValue params.p params.q * innerProfile (params := params) w2 x)) := by
  have hpq := hu1.isAdmissible.q_gt_p
  have hL := jumpValue_pos hp2 hpq
  have h1 := (innerProfile_floor_and_equation w1 hu1 hp2 hx).1
  have h2 := (innerProfile_floor_and_equation w2 hu2 hp2 hx).1
  have h1p := zero_lt_one.trans_le h1
  have h2p := zero_lt_one.trans_le h2
  have horder : innerProfile (params := params) w2 x ≤ innerProfile (params := params) w1 x :=
    (Real.log_le_log_iff h2p h1p).mp (sub_nonneg.mp hz)
  have hs : jumpValue params.p params.q ≤
      jumpValue params.p params.q * innerProfile (params := params) w2 x := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 hL.le
  have ht : jumpValue params.p params.q ≤
      jumpValue params.p params.q * innerProfile (params := params) w1 x := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hL.le
  have h := branch_log_growth hp2 hpq hs ht (mul_le_mul_of_nonneg_left horder hL.le)
  rw [Real.log_mul hL.ne' h1p.ne', Real.log_mul hL.ne' h2p.ne'] at h
  dsimp only [profileLogRatio]
  linarith

private theorem innerProfile_log_growth_general_nonpos {params : Parameters}
    {u1 u2 : Profile params.N} (w1 : WeakRadialWitness u1) (w2 : WeakRadialWitness u2)
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2) (hp2 : 2 < params.p)
    {x : Space params.N} (hx : x ∈ closedUnitBall params.N)
    (hz : profileLogRatio (innerProfile (params := params) w1)
      (innerProfile (params := params) w2) x ≤ 0) :
    Real.log (boundaryNonlinearity params.p params.q
        (jumpValue params.p params.q * innerProfile (params := params) w1 x)) -
      Real.log (boundaryNonlinearity params.p params.q
        (jumpValue params.p params.q * innerProfile (params := params) w2 x)) ≤
      logGrowthFloor params.p params.q *
        profileLogRatio (innerProfile (params := params) w1)
          (innerProfile (params := params) w2) x := by
  have hzswap : 0 ≤ profileLogRatio (innerProfile (params := params) w2)
      (innerProfile (params := params) w1) x := by
    dsimp only [profileLogRatio] at hz ⊢
    linarith
  have h := innerProfile_log_growth_general_nonneg w2 w1 hu2 hu1 hp2 hx hzswap
  dsimp only [profileLogRatio] at h ⊢
  linarith

private theorem near_threshold_innerProfiles_eqOn {params : Parameters}
    (hp2 : 2 < params.p) {M r0 : ℝ} (hM : 1 ≤ M) (hr0 : 0 < r0) (hr0_half : r0 ≤ 1 / 2)
    (hfloor : params.p - contractionDelta params.N params.alpha params.p M r0 <
      logGrowthFloor params.p params.q)
    {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (w1 : WeakRadialWitness u1) (w2 : WeakRadialWitness u2)
    (hv1M : ∀ y ∈ closedUnitBall params.N, innerProfile (params := params) w1 y ≤ M)
    (hv2M : ∀ y ∈ closedUnitBall params.N, innerProfile (params := params) w2 y ≤ M)
    (hann_gen : ∀ {A B : ℝ}, A ≤ 0 → 0 ≤ B →
      (∀ y ∈ closedUnitBall params.N,
        A ≤ profileLogRatio (innerProfile (params := params) w1)
          (innerProfile (params := params) w2) y) →
      (∀ y ∈ closedUnitBall params.N,
        profileLogRatio (innerProfile (params := params) w1)
          (innerProfile (params := params) w2) y ≤ B) →
      ∀ x ∈ closedUnitBall params.N, 1 - r0 ≤ ‖x‖ →
        |profileLogRatio (innerProfile (params := params) w1)
          (innerProfile (params := params) w2) x| ≤ (B - A) / 4) :
    EqOn (innerProfile (params := params) w1) (innerProfile (params := params) w2)
      (closedUnitBall params.N) := by
  have hp := hu1.isAdmissible
  have : Nonempty (Fin params.N) := ⟨⟨0, hp.N_pos⟩⟩
  obtain ⟨e, he⟩ := exists_norm_eq (Space params.N) (zero_le_one : (0 : ℝ) ≤ 1)
  have heB : e ∈ closedUnitBall params.N := by
    simp only [closedUnitBall, Metric.mem_closedBall, dist_zero_right, he, le_refl]
  let v1 : Profile params.N := innerProfile (params := params) w1
  let v2 : Profile params.N := innerProfile (params := params) w2
  let z : Profile params.N := profileLogRatio v1 v2
  have h1C : ContinuousOn v1 (closedUnitBall params.N) := innerProfile_continuousOn w1 hu1 hp2
  have h2C : ContinuousOn v2 (closedUnitBall params.N) := innerProfile_continuousOn w2 hu2 hp2
  have h1 : ∀ x ∈ closedUnitBall params.N, 1 ≤ v1 x :=
    fun x hx => (innerProfile_floor_and_equation w1 hu1 hp2 hx).1
  have h2 : ∀ x ∈ closedUnitBall params.N, 1 ≤ v2 x :=
    fun x hx => (innerProfile_floor_and_equation w2 hu2 hp2 hx).1
  have hzC : ContinuousOn z (closedUnitBall params.N) := profileLogRatio_continuousOn h1C h2C h1 h2
  have hze : z e = 0 := by
    dsimp only [z, profileLogRatio, v1, v2]
    rw [innerProfile_eq_one_on_sphere w1 hu1 hp2 he,
      innerProfile_eq_one_on_sphere w2 hu2 hp2 he, sub_self]
  have hcompact : IsCompact (closedUnitBall params.N) :=
    isCompact_closedBall (0 : Space params.N) 1
  obtain ⟨xA, hxA, hmin⟩ := hcompact.exists_isMinOn ⟨e, heB⟩ hzC
  obtain ⟨xB, hxB, hmax⟩ := hcompact.exists_isMaxOn ⟨e, heB⟩ hzC
  let A := z xA
  let B := z xB
  have hA0 : A ≤ 0 := by
    have h : A ≤ z e := hmin heB
    rw [hze] at h
    exact h
  have hB0 : 0 ≤ B := by
    have h : z e ≤ B := hmax heB
    rw [hze] at h
    exact h
  have hABle : A ≤ B := hmin hxB
  have hBA_le : B - A ≤ 2 * Real.log M := by
    have h1xB : 0 ≤ Real.log (v1 xB) := Real.log_nonneg (h1 xB hxB)
    have h2xB : 0 ≤ Real.log (v2 xB) := Real.log_nonneg (h2 xB hxB)
    have h1MxB : Real.log (v1 xB) ≤ Real.log M :=
      Real.log_le_log (zero_lt_one.trans_le (h1 xB hxB)) (hv1M xB hxB)
    have h1xA : 0 ≤ Real.log (v1 xA) := Real.log_nonneg (h1 xA hxA)
    have h2MxA : Real.log (v2 xA) ≤ Real.log M :=
      Real.log_le_log (zero_lt_one.trans_le (h2 xA hxA)) (hv2M xA hxA)
    dsimp only [A, B, z, profileLogRatio]
    linarith
  have hAB : A = B := by
    by_contra hne
    have hlt : A < B := lt_of_le_of_ne hABle hne
    have hBA_pos : 0 < B - A := sub_pos.mpr hlt
    have hann := hann_gen hA0 hB0 (fun y hy => hmin hy) (fun y hy => hmax hy)
    have hkernel := kernelLogRatio_quantitative_oscillation hp.1 hp.alpha_pos hp.alpha_lt_N
      (by linarith : 0 < params.p) hM hr0 hr0_half h1C h2C h1 h2 hv1M hv2M
      (fun y hy => hmin hy) (fun y hy => hmax hy) hann hABle hBA_le hxA hxB
    have hgrowthB := innerProfile_log_growth_general_nonneg w1 w2 hu1 hu2 hp2 hxB hB0
    have hgrowthA := innerProfile_log_growth_general_nonpos w1 w2 hu1 hu2 hp2 hxA hA0
    have heqB := innerProfile_log_equation_difference w1 w2 hu1 hu2 hp2 he hxB
    have heqA := innerProfile_log_equation_difference w1 w2 hu1 hu2 hp2 he hxA
    change logGrowthFloor params.p params.q * B ≤ _ at hgrowthB
    change _ ≤ logGrowthFloor params.p params.q * A at hgrowthA
    change _ = kernelLogRatio params.N params.alpha params.p v1 v2 xB -
      kernelLogRatio params.N params.alpha params.p v1 v2 e at heqB
    change _ = kernelLogRatio params.N params.alpha params.p v1 v2 xA -
      kernelLogRatio params.N params.alpha params.p v1 v2 e at heqA
    have hcomb : logGrowthFloor params.p params.q * (B - A) ≤
        (params.p - contractionDelta params.N params.alpha params.p M r0) * (B - A) := by
      linarith
    have hstrict : (params.p - contractionDelta params.N params.alpha params.p M r0) * (B - A) <
        logGrowthFloor params.p params.q * (B - A) :=
      mul_lt_mul_of_pos_right hfloor hBA_pos
    linarith
  intro x hx
  have hzx : z x = 0 := by
    have hl : A ≤ z x := hmin hx
    have hu : z x ≤ B := hmax hx
    linarith
  have hlogs : Real.log (v1 x) = Real.log (v2 x) := sub_eq_zero.mp hzx
  calc
    v1 x = Real.exp (Real.log (v1 x)) := (Real.exp_log (zero_lt_one.trans_le (h1 x hx))).symm
    _ = Real.exp (Real.log (v2 x)) := congrArg Real.exp hlogs
    _ = v2 x := Real.exp_log (zero_lt_one.trans_le (h2 x hx))

private theorem radial_ground_eq_of_innerProfiles_eqOn {params : Parameters}
    (hp2 : 2 < params.p) {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (w1 : WeakRadialWitness u1) (w2 : WeakRadialWitness u2)
    (hinner : EqOn (innerProfile (params := params) w1) (innerProfile (params := params) w2)
      (closedUnitBall params.N)) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  have hp := hu1.isAdmissible
  have : Nonempty (Fin params.N) := ⟨⟨0, hp.N_pos⟩⟩
  obtain ⟨e, he⟩ := exists_norm_eq (Space params.N) (zero_le_one : (0 : ℝ) ≤ 1)
  have heB : e ∈ closedUnitBall params.N := by
    simp only [closedUnitBall, Metric.mem_closedBall, dist_zero_right, he, le_refl]
  let L := jumpValue params.p params.q
  let K := profileKernel params.N params.alpha params.p (innerProfile (params := params) w1) e
  let c := L ^ params.p * K
  have hL : 0 < L := jumpValue_pos hp2 hp.q_gt_p
  have hR1 := w1.supportRadius_pos hu1.isAdmissible hu1.isSolution hp2
  have hR2 := w2.supportRadius_pos hu2.isAdmissible hu2.isSolution hp2
  have hK : 0 < K := profileKernel_pos hp.1 hp.alpha_pos hp.alpha_lt_N
    (by linarith : 0 ≤ params.p) (innerProfile_continuousOn w1 hu1 hp2)
    (fun x hx => (innerProfile_floor_and_equation w1 hu1 hp2 hx).1) heB
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos hL _) hK
  have hKeq : K = profileKernel params.N params.alpha params.p
      (innerProfile (params := params) w2) e := by
    unfold K profileKernel SmallSetInteraction.densityPotential
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ unitBall params.N
    · simp only [profileDensity, indicator_of_mem hy, absPow,
        hinner (Metric.ball_subset_closedBall hy)]
    · simp only [profileDensity, indicator_of_notMem hy, mul_zero]
  have hb1 : boundaryNonlinearity params.p params.q L = c * w1.supportRadius ^ params.alpha := by
    have h := innerProfile_boundary_scale w1 hu1 hp2 he
    change boundaryNonlinearity params.p params.q L =
      L ^ params.p * w1.supportRadius ^ params.alpha * K at h
    exact h.trans (by dsimp only [c]; ring)
  have hb2 : boundaryNonlinearity params.p params.q L = c * w2.supportRadius ^ params.alpha := by
    have h := innerProfile_boundary_scale w2 hu2 hp2 he
    rw [← hKeq] at h
    exact h.trans (by dsimp only [c, L]; ring)
  have hpow : w1.supportRadius ^ params.alpha = w2.supportRadius ^ params.alpha :=
    mul_left_cancel₀ hc.ne' (hb1.symm.trans hb2)
  have hReq : w1.supportRadius = w2.supportRadius :=
    Real.rpow_left_injOn hp.alpha_pos.ne' hR1.le hR2.le hpow
  have hs : supportedInnerProfile (params := params) w1 =
      supportedInnerProfile (params := params) w2 := by
    funext x
    by_cases hx : x ∈ unitBall params.N
    · simp only [supportedInnerProfile, indicator_of_mem hx]
      exact hinner (Metric.ball_subset_closedBall hx)
    · simp only [supportedInnerProfile, indicator_of_notMem hx]
  have hsae : supportedInnerProfile (params := params) w1 =ᵐ[lebesgue params.N]
      supportedInnerProfile (params := params) w2 :=
    Eventually.of_forall (congrFun hs)
  have hprofiles : radialNormalizedProfile params w1 =ᵐ[lebesgue params.N]
      radialNormalizedProfile params w2 :=
    (innerProfile_ae_original w1 hu1 hp2).trans
      (hsae.trans (innerProfile_ae_original w2 hu2 hp2).symm)
  have hscaled := (Measure.quasiMeasurePreserving_smul (volume : Measure (Space params.N))
    (inv_ne_zero hR1.ne')).ae hprofiles
  let v1 := radialNormalizedProfile params w1
  let v2 := radialNormalizedProfile params w2
  have hrec1 : u1 = fun y => L * dilate w1.supportRadius v1 y :=
    normalizedProfile_reconstruct u1 hR1 hL
  have hrec2 : u2 = fun y => L * dilate w2.supportRadius v2 y :=
    normalizedProfile_reconstruct u2 hR2 hL
  filter_upwards [hscaled] with y hy
  calc
    u1 y = L * v1 (w1.supportRadius⁻¹ • y) := congrArg (fun f : Profile params.N => f y) hrec1
    _ = L * v2 (w1.supportRadius⁻¹ • y) := congrArg (fun a : ℝ => L * a) hy
    _ = L * v2 (w2.supportRadius⁻¹ • y) := by rw [hReq]
    _ = u2 y := (congrArg (fun f : Profile params.N => f y) hrec2).symm

private theorem parameters_isAdmissible_of_two_mul_lt {N : ℕ} {alpha p q : ℝ}
    (hN : 1 ≤ N) (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hp2 : 2 < p)
    (hq : 2 * p < q) :
    (Parameters.mk N alpha p q).IsAdmissible := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hNa : (0 : ℝ) < (N : ℝ) + alpha := by linarith
  have hp_adm : ((N : ℝ) + alpha) / (N : ℝ) < p := by
    have hlt2 : ((N : ℝ) + alpha) / (N : ℝ) < 2 := by
      rw [div_lt_iff₀ hNr]
      linarith
    exact hlt2.trans hp2
  have hq_adm : 2 * (N : ℝ) * p / ((N : ℝ) + alpha) < q := by
    have hlt2p : 2 * (N : ℝ) * p / ((N : ℝ) + alpha) < 2 * p := by
      rw [div_lt_iff₀ hNa]
      have hp0 : 0 < p := by linarith
      nlinarith
    exact hlt2p.trans hq
  exact ⟨hN, ha, haN, hp_adm, hq_adm⟩

theorem left_neighborhood_uniqueness
    (N : ℕ) (hN : 1 ≤ N) (alpha p : ℝ)
    (ha : 0 < alpha) (ha_min : alpha < min 2 (N : ℝ)) (hp2 : 2 < p) :
    let t := threshold p
    ∃ d : ℝ, 0 < d ∧ d < t - 2 * p ∧
      ∀ q : ℝ, t - d < q → q < t →
        GroundStateUniqueness ⟨N, alpha, p, q⟩ := by
  intro t
  have haN : alpha < (N : ℝ) := lt_of_lt_of_le ha_min (min_le_right 2 (N : ℝ))
  have hp0 : 0 < p := by linarith
  obtain ⟨M, hM, hPeak⟩ := exists_innerProfile_peak_bound N hN alpha p ha haN hp2
  obtain ⟨r0, hr0, hr0_half, hAnn⟩ :=
    exists_annular_logRatio_quarter_bound N hN alpha p M ha haN hp2 hM
  let δ_star := contractionDelta N alpha p M r0
  have hδ_pos : 0 < δ_star := contractionDelta_pos hN ha haN hp0 hM hr0 hr0_half
  have ht_gap : 0 < t - 2 * p := sub_pos.mpr (threshold_gt_two_mul hp2)
  let d := min ((t - 2 * p) / 2) (p * (δ_star / 2) / (p - 2))
  have hd_pos : 0 < d := lt_min (half_pos ht_gap)
    (div_pos (mul_pos hp0 (half_pos hδ_pos)) (sub_pos.mpr hp2))
  have hd_lt : d < t - 2 * p :=
    (min_le_left _ _).trans_lt (half_lt_self ht_gap)
  refine ⟨d, hd_pos, hd_lt, fun q hq_lo hq_hi u1 u2 hu1 hu2 => ?_⟩
  have hqMid : qMid p ≤ q := by
    have hd1 : d ≤ (t - 2 * p) / 2 := min_le_left _ _
    unfold qMid
    dsimp only [t] at hq_lo hd1
    linarith
  have hfloor : p - δ_star < logGrowthFloor p q := by
    have hd2 : d ≤ p * (δ_star / 2) / (p - 2) := min_le_right _ _
    have hq_near : threshold p - p * (δ_star / 2) / (p - 2) < q := by
      dsimp only [t] at hq_lo
      linarith
    have hhalf := logGrowthFloor_gt_of_near_threshold hp2 (half_pos hδ_pos) hq_near
    linarith
  obtain ⟨v1, hv1, htrans1, ⟨w1⟩⟩ :=
    original_ground_has_translated_weakRadialWitness (params := ⟨N, alpha, p, q⟩) hu1
  obtain ⟨v2, hv2, htrans2, ⟨w2⟩⟩ :=
    original_ground_has_translated_weakRadialWitness (params := ⟨N, alpha, p, q⟩) hu2
  have hv1M := hPeak q hqMid hq_hi hv1 w1
  have hv2M := hPeak q hqMid hq_hi hv2 w2
  have hann := fun {A B : ℝ} => hAnn q hqMid hq_hi hv1 hv2 w1 w2 hv1M hv2M (A := A) (B := B)
  have hinner := near_threshold_innerProfiles_eqOn (params := ⟨N, alpha, p, q⟩)
    hp2 hM hr0 hr0_half hfloor hv1 hv2 w1 w2 hv1M hv2M hann
  have hae := radial_ground_eq_of_innerProfiles_eqOn (params := ⟨N, alpha, p, q⟩)
    hp2 hv1 hv2 w1 w2 hinner
  have htrans : @TranslationEquivalent N v1 v2 := by
    refine ⟨(0 : Space N), ?_⟩
    rw [translate_zero]
    exact hae
  exact htrans1.trans (htrans.trans htrans2.symm)

end TfcTf018

theorem Conjectures.Tfc.Tf018 : (by
    classical
    exact
    let target := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ∀ u v : X → ℝ, ground u → ground v → ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = v (x-a);
    ∀ (N : ℕ) (α p : ℝ), 1 ≤ N → 0 < α → α < min 2 (N : ℝ) → 2 < p → let t := 2*p*(p-1)/(p-2); ∃ d : ℝ, 0 < d ∧ d < t-2*p ∧ ∀ q : ℝ, t-d < q → q < t → target N α p q) := by
  intro target N α p hN hα hα_min hp2 t
  obtain ⟨d, hd0, hdt, huniq⟩ := TfcTf018.left_neighborhood_uniqueness N hN α p hα hα_min hp2
  refine ⟨d, hd0, hdt, fun q hq_lo hq_hi => ?_⟩
  dsimp only [target]
  intro u v hu hv
  let params : TfcTf000.Parameters := ⟨N, α, p, q⟩
  have haN : α < (N : ℝ) := lt_of_lt_of_le hα_min (min_le_right 2 (N : ℝ))
  have h2pq : 2 * p < q := by
    have hteq : t = TfcTf000.LargeQ.threshold p := rfl
    linarith [hdt, hq_lo, hteq]
  have hadm : params.IsAdmissible :=
    TfcTf018.parameters_isAdmissible_of_two_mul_lt hN hα haN hp2 h2pq
  have hP_eq : ∀ w : EuclideanSpace ℝ (Fin N) → ℝ,
      TfcTf000.pohozaev params w =
        (N : ℝ) * ((∫ x, |w x| ^ (2 : ℕ)) / 2 + (∫ x, |w x| ^ q) / q) -
          ((N : ℝ) + α) * (∫ x, (∫ y, (if (x - y) = 0 then 0 else
            Real.Gamma (((N : ℝ) - α) / 2) /
              (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2)) *
                ‖x - y‖ ^ (α - (N : ℝ))) * |w y| ^ p) * |w x| ^ p) / (2 * p) := by
    intro w
    rw [TfcTf000.pohozaev_eq_localEnergy]
    rfl
  have hE_eq : ∀ w : EuclideanSpace ℝ (Fin N) → ℝ,
      TfcTf000.energy params w =
        ((∫ x, |w x| ^ (2 : ℕ)) / 2 + (∫ x, |w x| ^ q) / q) -
          (∫ x, (∫ y, (if (x - y) = 0 then 0 else
            Real.Gamma (((N : ℝ) - α) / 2) /
              (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2)) *
                ‖x - y‖ ^ (α - (N : ℝ))) * |w y| ^ p) * |w x| ^ p) / (2 * p) := by
    intro w
    rfl
  have hcomp : ∀ w : EuclideanSpace ℝ (Fin N) → ℝ,
      TfcTf000.IsPohozaevCompetitor params w ↔
        (MeasureTheory.MemLp w 2 MeasureTheory.volume ∧
          MeasureTheory.MemLp w (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (w =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧
          (N : ℝ) * ((∫ x, |w x| ^ (2 : ℕ)) / 2 + (∫ x, |w x| ^ q) / q) -
            ((N : ℝ) + α) * (∫ x, (∫ y, (if (x - y) = 0 then 0 else
              Real.Gamma (((N : ℝ) - α) / 2) /
                (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2)) *
                  ‖x - y‖ ^ (α - (N : ℝ))) * |w y| ^ p) * |w x| ^ p) / (2 * p) = 0) := by
    intro w
    unfold TfcTf000.IsPohozaevCompetitor TfcTf000.AdmissibleFunction TfcTf000.NonzeroAE TfcTf000.lebesgue
    rw [hP_eq w]
    exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, h4⟩,
      fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩
  have hgs : ∀ w : EuclideanSpace ℝ (Fin N) → ℝ,
      (MeasureTheory.MemLp w 2 MeasureTheory.volume ∧
        MeasureTheory.MemLp w (ENNReal.ofReal q) MeasureTheory.volume ∧
        ¬ (w =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧
        (N : ℝ) * ((∫ x, |w x| ^ (2 : ℕ)) / 2 + (∫ x, |w x| ^ q) / q) -
          ((N : ℝ) + α) * (∫ x, (∫ y, (if (x - y) = 0 then 0 else
            Real.Gamma (((N : ℝ) - α) / 2) /
              (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2)) *
                ‖x - y‖ ^ (α - (N : ℝ))) * |w y| ^ p) * |w x| ^ p) / (2 * p) = 0) ∧
      (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ w x) ∧
      (∀ᵐ x ∂MeasureTheory.volume,
        w x + (w x) ^ (q - 1) =
          (∫ y, (if (x - y) = 0 then 0 else
            Real.Gamma (((N : ℝ) - α) / 2) /
              (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2)) *
                ‖x - y‖ ^ (α - (N : ℝ))) * |w y| ^ p) * (w x) ^ (p - 1)) ∧
      (∀ w' : EuclideanSpace ℝ (Fin N) → ℝ,
        (MeasureTheory.MemLp w' 2 MeasureTheory.volume ∧
          MeasureTheory.MemLp w' (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (w' =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧
          (N : ℝ) * ((∫ x, |w' x| ^ (2 : ℕ)) / 2 + (∫ x, |w' x| ^ q) / q) -
            ((N : ℝ) + α) * (∫ x, (∫ y, (if (x - y) = 0 then 0 else
              Real.Gamma (((N : ℝ) - α) / 2) /
                (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2)) *
                  ‖x - y‖ ^ (α - (N : ℝ))) * |w' y| ^ p) * |w' x| ^ p) / (2 * p) = 0) →
        ((∫ x, |w x| ^ (2 : ℕ)) / 2 + (∫ x, |w x| ^ q) / q) -
          (∫ x, (∫ y, (if (x - y) = 0 then 0 else
            Real.Gamma (((N : ℝ) - α) / 2) /
              (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2)) *
                ‖x - y‖ ^ (α - (N : ℝ))) * |w y| ^ p) * |w x| ^ p) / (2 * p) ≤
        ((∫ x, |w' x| ^ (2 : ℕ)) / 2 + (∫ x, |w' x| ^ q) / q) -
          (∫ x, (∫ y, (if (x - y) = 0 then 0 else
            Real.Gamma (((N : ℝ) - α) / 2) /
              (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2)) *
                ‖x - y‖ ^ (α - (N : ℝ))) * |w' y| ^ p) * |w' x| ^ p) / (2 * p)) →
      TfcTf000.IsGroundState params w := by
    intro w ⟨hadmw, hnn, heq, hmin⟩
    have hpc : TfcTf000.IsPohozaevCompetitor params w := (hcomp w).mpr hadmw
    refine ⟨hadm, ⟨hpc.1, hnn, hpc.2.1, heq⟩, hpc, fun w' hw' => ?_⟩
    rw [hE_eq w, hE_eq w']
    exact hmin w' ((hcomp w').mp hw')
  obtain ⟨a, hae⟩ := huniq q hq_lo hq_hi u v (hgs u hu) (hgs v hv)
  exact ⟨a, hae⟩

import Conjectures.Tfc.Tf029.CriticalProfilePolarizationCompactness
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.IsLUB

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual weighted score for the classical inward-polarization construction

TF029 Section 1's classical rearrangement dependency, Burchard Proposition
2.13. On the SAME compact support ball, -norm(x)^2 is a genuine strictly
radially decreasing weight. Its actual integrability, quadratic orbit gain,
strict equality consumer and uniform-limit continuity are proved. This is
the temporary continuous compact test stage, not an extra hypothesis on the
original finite-power density class. No maximizing or rearrangement oracle.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace TfcTf000.CriticalProfile
open HalfspacePolarization PolarizationOrbit

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : (lebesgue N).IsOpenPosMeasure := by
  unfold lebesgue
  infer_instance

def radialScoreIntegrand {N : ℕ} (f : Profile N) (x : Space N) : ℝ :=
  -(‖x‖ ^ 2) * f x

def radialScore {N : ℕ} (f : Profile N) : ℝ :=
  ∫ x, radialScoreIntegrand f x ∂lebesgue N

def radialScoreOrbit {N : ℕ} (f : Profile N) (n : Space N) (t : ℝ)
    (x : Space N) : ℝ :=
  radialScoreIntegrand f x + radialScoreIntegrand f (reflection n t x)

def radialScoreGain {N : ℕ} (f : Profile N) (n : Space N) (t : ℝ)
    (x : Space N) : ℝ :=
  radialScoreOrbit (polarize n t f) n t x - radialScoreOrbit f n t x

theorem continuous_radialScoreIntegrand {N : ℕ} {f : Profile N} (hf : Continuous f) :
    Continuous (radialScoreIntegrand f) :=
  ((continuous_norm.pow 2).neg).mul hf

/-- The actual common support ball pays score integrability. -/
theorem radialScoreIntegrand_integrable {N : ℕ} {f : Profile N} {R : ℝ}
    (hf : Continuous f) (hR : ∀ x, R < ‖x‖ → f x = 0) :
    Integrable (radialScoreIntegrand f) (lebesgue N) := by
  apply (continuous_radialScoreIntegrand hf).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space N) R)
  intro x hx
  have hxr : R < ‖x‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  simp only [radialScoreIntegrand, hR x hxr, mul_zero]

theorem radialScore_nonpos {N : ℕ} {f : Profile N} (hf : ∀ x, 0 ≤ f x) :
    radialScore f ≤ 0 :=
  integral_nonpos fun x =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ‖x‖)) (hf x)

theorem reflection_norm_sq_gap {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (t : ℝ) (x : Space N) :
    ‖reflection n t x‖ ^ 2 - ‖x‖ ^ 2 = 4 * (⟪n, x⟫_ℝ - t) * (-t) := by
  have hg := cross_distance_sq_gap hn t x (0 : Space N)
  have heq : ‖x - reflection n t (0 : Space N)‖ = ‖reflection n t x‖ := by
    have h := reflection_sub_norm n t x (reflection n t (0 : Space N))
    simpa only [reflection_involutive n t (0 : Space N), sub_zero] using h.symm
  simpa only [sub_zero, inner_zero_right, zero_sub, heq] using hg

theorem radialScoreGain_reflection {N : ℕ} (f : Profile N) (n : Space N)
    (t : ℝ) (x : Space N) :
    radialScoreGain f n t (reflection n t x) = radialScoreGain f n t x := by
  simp only [radialScoreGain, radialScoreOrbit, reflection_involutive n t x]
  ring

/-- This is the genuine weighted pair gain, not an auxiliary expression
silently substituted for the actual integral. -/
theorem radialScoreGain_of_height_ge {N : ℕ} (f : Profile N)
    {n : Space N} (hn : ‖n‖ = 1) {t : ℝ} {x : Space N}
    (hx : t ≤ ⟪n, x⟫_ℝ) :
    radialScoreGain f n t x =
      (‖reflection n t x‖ ^ 2 - ‖x‖ ^ 2) *
        (max (f x) (f (reflection n t x)) - f x) := by
  have hmin : min (f x) (f (reflection n t x)) =
      f x + f (reflection n t x) - max (f x) (f (reflection n t x)) := by
    linarith [min_add_max (f x) (f (reflection n t x))]
  unfold radialScoreGain radialScoreOrbit radialScoreIntegrand
  rw [polarize_of_height_ge hn hx, polarize_reflection_of_height_ge hn hx, hmin]
  ring

theorem radialScoreGain_nonnegative {N : ℕ} (f : Profile N)
    {n : Space N} (hn : ‖n‖ = 1) {t : ℝ} (ht : t ≤ 0) :
    ∀ x, 0 ≤ radialScoreGain f n t x := by
  have hp (x : Space N) (hx : t ≤ ⟪n, x⟫_ℝ) :
      0 ≤ radialScoreGain f n t x := by
    rw [radialScoreGain_of_height_ge f hn hx, reflection_norm_sq_gap hn]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx)) (neg_nonneg.mpr ht))
      (sub_nonneg.mpr (le_max_left _ _))
  intro x
  by_cases hx : t ≤ ⟪n, x⟫_ℝ
  · exact hp x hx
  · have hrx : t ≤ ⟪n, reflection n t x⟫_ℝ := by
      rw [reflection_height hn]
      linarith
    simpa only [radialScoreGain_reflection] using hp (reflection n t x) hrx

private theorem integrable_orbit_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (r : X → X) (hr : MeasurePreserving r μ μ) (k : X → ℝ) (hk : Integrable k μ) :
    Integrable (fun x => k x + k (r x)) μ :=
  hk.add (hr.integrable_comp_of_integrable hk)

theorem radialScoreOrbit_integrable {N : ℕ} {f : Profile N}
    (hf : Integrable (radialScoreIntegrand f) (lebesgue N))
    (n : Space N) (t : ℝ) :
    Integrable (radialScoreOrbit f n t) (lebesgue N) :=
  integrable_orbit_sum (reflection n t) (reflection_measurePreserving n t) (radialScoreIntegrand f) hf

theorem radialScoreOrbit_integral {N : ℕ} {f : Profile N}
    (hf : Integrable (radialScoreIntegrand f) (lebesgue N))
    (n : Space N) (t : ℝ) :
    (∫ x, radialScoreOrbit f n t x ∂lebesgue N) = 2 * radialScore f := by
  have hfr : Integrable (fun x => radialScoreIntegrand f (reflection n t x)) (lebesgue N) := by
    simpa only [Function.comp_def] using
      (reflection_measurePreserving n t).integrable_comp_of_integrable hf
  change (∫ x, radialScoreIntegrand f x + radialScoreIntegrand f (reflection n t x)
    ∂lebesgue N) = _
  rw [integral_add hf hfr,
    (reflection_measurePreserving n t).integral_comp
      (reflection_measurableEmbedding n t) (radialScoreIntegrand f)]
  unfold radialScore
  ring

theorem radialScoreGain_integral {N : ℕ} {f : Profile N}
    (n : Space N) (t : ℝ)
    (hf : Integrable (radialScoreIntegrand f) (lebesgue N))
    (hp : Integrable (radialScoreIntegrand (polarize n t f)) (lebesgue N)) :
    (∫ x, radialScoreGain f n t x ∂lebesgue N) =
      2 * (radialScore (polarize n t f) - radialScore f) := by
  change (∫ x, radialScoreOrbit (polarize n t f) n t x - radialScoreOrbit f n t x
    ∂lebesgue N) = _
  rw [integral_sub (radialScoreOrbit_integrable hp n t)
    (radialScoreOrbit_integrable hf n t), radialScoreOrbit_integral hp,
    radialScoreOrbit_integral hf]
  ring

theorem radialScore_polarize_ge {N : ℕ} {f : Profile N} {K : NNReal} {R : ℝ}
    (hf : LipschitzWith K f) (hnn : ∀ x, 0 ≤ f x)
    (hR : ∀ x, R < ‖x‖ → f x = 0)
    {n : Space N} (hn : ‖n‖ = 1) {t : ℝ} (ht : t ≤ 0) :
    radialScore f ≤ radialScore (polarize n t f) := by
  have hI := radialScoreIntegrand_integrable hf.continuous hR
  have hP := radialScoreIntegrand_integrable (polarize_lipschitz hf hn t).continuous
    (polarize_zero_exterior hnn hR hn ht)
  have hpos : 0 ≤ ∫ x, radialScoreGain f n t x ∂lebesgue N :=
    MeasureTheory.integral_nonneg (radialScoreGain_nonnegative f hn ht)
  rw [radialScoreGain_integral n t hI hP] at hpos
  linarith

/-- Strict inward offset makes actual weighted equality force pointwise
fixedness. No false strictness on a plane through the origin is used. -/
theorem polarize_eq_of_radialScore_eq {N : ℕ} {f : Profile N} {K : NNReal} {R : ℝ}
    (hf : LipschitzWith K f) (hnn : ∀ x, 0 ≤ f x)
    (hR : ∀ x, R < ‖x‖ → f x = 0)
    {n : Space N} (hn : ‖n‖ = 1) {t : ℝ} (ht : t < 0)
    (heq : radialScore (polarize n t f) = radialScore f) :
    polarize n t f = f := by
  have hI := radialScoreIntegrand_integrable hf.continuous hR
  have hP := radialScoreIntegrand_integrable (polarize_lipschitz hf hn t).continuous
    (polarize_zero_exterior hnn hR hn ht.le)
  have hG : Integrable (radialScoreGain f n t) (lebesgue N) :=
    (radialScoreOrbit_integrable hP n t).sub (radialScoreOrbit_integrable hI n t)
  have hGcont : Continuous (radialScoreGain f n t) :=
    ((continuous_radialScoreIntegrand (polarize_lipschitz hf hn t).continuous).add
      ((continuous_radialScoreIntegrand (polarize_lipschitz hf hn t).continuous).comp
        (reflection_continuous n t))).sub
      ((continuous_radialScoreIntegrand hf.continuous).add
        ((continuous_radialScoreIntegrand hf.continuous).comp (reflection_continuous n t)))
  have hGI : (∫ x, radialScoreGain f n t x ∂lebesgue N) = 0 := by
    rw [radialScoreGain_integral n t hI hP, heq, sub_self, mul_zero]
  have hGae : radialScoreGain f n t =ᵐ[lebesgue N] 0 :=
    (integral_eq_zero_iff_of_nonneg (radialScoreGain_nonnegative f hn ht.le) hG).mp hGI
  have hGzero : radialScoreGain f n t = 0 :=
    MeasureTheory.Measure.eq_of_ae_eq hGae hGcont continuous_const
  have horder (x : Space N) (hx : t < ⟪n, x⟫_ℝ) : f (reflection n t x) ≤ f x := by
    have hgap : 0 < ‖reflection n t x‖ ^ 2 - ‖x‖ ^ 2 := by
      rw [reflection_norm_sq_gap hn]
      exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx)) (neg_pos.mpr ht)
    have hz : radialScoreGain f n t x = 0 := congrFun hGzero x
    rw [radialScoreGain_of_height_ge f hn hx.le] at hz
    have hmax : max (f x) (f (reflection n t x)) = f x :=
      sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hgap.ne')
    rw [← hmax]
    exact le_max_right _ _
  funext x
  by_cases hx : x ∈ side n t
  · simp only [polarize, if_pos hx, max_eq_left (horder x hx)]
  · by_cases hxe : ⟪n, x⟫_ℝ = t
    · simp only [polarize, if_neg hx, reflection_eq_self_of_height hn hxe, min_self]
    · have hrx : t < ⟪n, reflection n t x⟫_ℝ := by
        rw [reflection_height hn]
        have hxlt : ⟪n, x⟫_ℝ < t := lt_of_le_of_ne (le_of_not_gt hx) hxe
        linarith
      have hle := horder (reflection n t x) hrx
      rw [reflection_involutive n t x] at hle
      simp only [polarize, if_neg hx, min_eq_left hle]

/-- Max/min pair estimates pay actual uniform nonexpansion of the
polarization operator. No spatial regularity of the varying sequence is
assumed in this statement. -/
theorem polarize_tendstoUniformly {N : ℕ} {f : ℕ → Profile N} {v : Profile N}
    (h : TendstoUniformly f v atTop) (n : Space N) (t : ℝ) :
    TendstoUniformly (fun j => polarize n t (f j)) (polarize n t v) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro epsilon hepsilon
  filter_upwards [Metric.tendstoUniformly_iff.mp h epsilon hepsilon] with j hj
  intro x
  have hx : |v x - f j x| < epsilon := by simpa only [Real.dist_eq] using hj x
  have hr : |v (reflection n t x) - f j (reflection n t x)| < epsilon := by
    simpa only [Real.dist_eq] using hj (reflection n t x)
  by_cases hs : x ∈ side n t
  · simp only [polarize, if_pos hs, Real.dist_eq]
    exact (abs_max_sub_max_le_max _ _ _ _).trans_lt (max_lt hx hr)
  · simp only [polarize, if_neg hs, Real.dist_eq]
    exact (abs_min_sub_min_le_max _ _ _ _).trans_lt (max_lt hx hr)

/-- The actual score is continuous along the genuine uniformly converging
test sequence by dominated convergence on its SAME finite ball. -/
theorem radialScore_tendsto_of_uniform {N : ℕ} {f : ℕ → Profile N} {v : Profile N}
    {B R : ℝ} (hR : 0 ≤ R) (hc : ∀ j, Continuous (f j))
    (hB : ∀ j x, 0 ≤ f j x ∧ f j x ≤ B)
    (hsupport : ∀ j x, R < ‖x‖ → f j x = 0)
    (h : TendstoUniformly f v atTop) :
    Tendsto (fun j => radialScore (f j)) atTop (𝓝 (radialScore v)) := by
  classical
  let S : Set (Space N) := Metric.closedBall 0 R
  let bound : Profile N := S.indicator (fun _ => R ^ 2 * B)
  have hbI : Integrable bound (lebesgue N) :=
    (integrableOn_const (isCompact_closedBall (0 : Space N) R).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hbound (j : ℕ) : ∀ᵐ x ∂lebesgue N, ‖radialScoreIntegrand (f j) x‖ ≤ bound x := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ S
    · have hnorm : ‖x‖ ≤ R := by simpa only [S, Metric.mem_closedBall, dist_zero_right] using hx
      have hsq := (sq_le_sq₀ (norm_nonneg x) hR).mpr hnorm
      change ‖radialScoreIntegrand (f j) x‖ ≤ S.indicator (fun _ => R ^ 2 * B) x
      rw [indicator_of_mem hx]
      simp only [radialScoreIntegrand, norm_mul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (sq_nonneg ‖x‖), abs_of_nonneg (hB j x).1]
      exact mul_le_mul hsq (hB j x).2 (hB j x).1 (sq_nonneg R)
    · have hxnorm : R < ‖x‖ := by
        simpa only [S, Metric.mem_closedBall, dist_zero_right, not_le] using hx
      simp only [radialScoreIntegrand, hsupport j x hxnorm, mul_zero, norm_zero,
        bound, indicator_of_notMem hx, le_refl]
  exact tendsto_integral_of_dominated_convergence bound
    (fun j => (continuous_radialScoreIntegrand (hc j)).aestronglyMeasurable)
    hbI hbound (Eventually.of_forall fun x => (h.tendsto_at x).const_mul (-(‖x‖ ^ 2)))

end TfcTf000.CriticalProfile

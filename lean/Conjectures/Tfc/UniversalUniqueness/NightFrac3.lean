import Mathlib
import Conjectures.Tfc.UniversalUniqueness.NightFrac1
import Conjectures.Tfc.UniversalUniqueness.NightFrac2
import Conjectures.Tfc.UniversalUniqueness.NightNewton1
import Conjectures.Tfc.Tf000.Covariance
import Conjectures.Tfc.Tf000.KernelIntegrability

-- TF006 quadratic fractional case with the common Newton and mass definitions.
-- Adapted from goldbach-proofs at 2af586ccdbc3ec220e91ebb2d52a1f83cb6bbe0f under Apache-2.0.
noncomputable section
open Set Filter MeasureTheory InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

open TfcTf000.NewtonRepresentation RadialBoundary

private theorem scalar_comparison_deriv {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (lambda mu c r : ℝ) :
    deriv (fun t : ℝ => lambda * f (mu * t) - g t + c) r =
      (lambda * mu) * deriv f (mu * r) - deriv g r := by
  have h1 := (hf (mu * r)).hasDerivAt.comp r ((hasDerivAt_id r).const_mul mu)
  have h := ((h1.const_mul lambda).sub (hg r).hasDerivAt).add_const c
  calc
    _ = lambda * (deriv f (mu * r) * (mu * 1)) - deriv g r := by
      convert h.deriv using 1 <;> rfl
    _ = _ := by ring

private theorem scalar_comparison_second_deriv {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (lambda mu c r : ℝ) :
    deriv (deriv (fun t : ℝ => lambda * f (mu * t) - g t + c)) r =
      (lambda * mu ^ 2) * deriv (deriv f) (mu * r) - deriv (deriv g) r := by
  have heq : deriv (fun t : ℝ => lambda * f (mu * t) - g t + c) =
      fun t : ℝ => (lambda * mu) * deriv f (mu * t) - deriv g t := by
    funext t
    exact scalar_comparison_deriv (hf.differentiable two_ne_zero)
      (hg.differentiable two_ne_zero) lambda mu c t
  have h1 := (hf.differentiable_deriv_two (mu * r)).hasDerivAt.comp r
    ((hasDerivAt_id r).const_mul mu)
  have h := (h1.const_mul (lambda * mu)).sub (hg.differentiable_deriv_two r).hasDerivAt
  rw [heq]
  calc
    _ = (lambda * mu) * (deriv (deriv f) (mu * r) * (mu * 1)) - deriv (deriv g) r := by
      convert h.deriv using 1 <;> rfl
    _ = _ := by ring

theorem ground_centerMatchingComparison_contDiff_ray {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : Space params.N) {y : ℝ} (hy : 0 < y) :
    ContDiff ℝ 2 (fun r : ℝ =>
      plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) (r • theta) y) := by
  let lambda := centerMatchingAmplitude params u v
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have h1 := ground_rieszExtension_contDiff_ray hp w hu theta (mul_pos hmu hy)
  have h2 := ground_rieszExtension_contDiff_ray hp z hv theta hy
  have hline : ContDiff ℝ 2 (fun t : ℝ => mu * t) := contDiff_const.mul contDiff_id
  have hscaled : ContDiff ℝ 2 (fun r : ℝ => lambda *
      rieszExtension params.alpha (plasmaDensity (params := params) w)
        ((mu * r) • theta) (mu * y)) := contDiff_const.mul (h1.comp hline)
  have h := (hscaled.sub h2).add (contDiff_const (c := (1 - lambda)))
  simpa only [plasmaComparisonExtension, smul_smul] using h

theorem ground_centerMatchingComparison_deriv_ray {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : Space params.N) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    deriv (fun t : ℝ =>
      plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) (t • theta) y) r =
      (centerMatchingAmplitude params u v * centerMatchingDilation params u v) *
        deriv (fun t : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w)
          (t • theta) (centerMatchingDilation params u v * y))
          (centerMatchingDilation params u v * r) -
      deriv (fun t : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) z)
        (t • theta) y) r := by
  have hmu := centerMatchingDilation_pos hp w z hu hv
  have h1 := ground_rieszExtension_contDiff_ray hp w hu theta (mul_pos hmu hy)
  have h2 := ground_rieszExtension_contDiff_ray hp z hv theta hy
  have h := scalar_comparison_deriv (h1.differentiable two_ne_zero)
    (h2.differentiable two_ne_zero) (centerMatchingAmplitude params u v)
    (centerMatchingDilation params u v) (1 - centerMatchingAmplitude params u v) r
  simpa only [plasmaComparisonExtension, smul_smul] using h

theorem ground_centerMatchingComparison_second_deriv_ray {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : Space params.N) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    deriv (deriv (fun t : ℝ =>
      plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) (t • theta) y)) r =
      (centerMatchingAmplitude params u v * centerMatchingDilation params u v ^ 2) *
        deriv (deriv (fun t : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w)
          (t • theta) (centerMatchingDilation params u v * y)))
          (centerMatchingDilation params u v * r) -
      deriv (deriv (fun t : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) z)
        (t • theta) y)) r := by
  have hmu := centerMatchingDilation_pos hp w z hu hv
  have h1 := ground_rieszExtension_contDiff_ray hp w hu theta (mul_pos hmu hy)
  have h2 := ground_rieszExtension_contDiff_ray hp z hv theta hy
  have h := scalar_comparison_second_deriv h1 h2 (centerMatchingAmplitude params u v)
    (centerMatchingDilation params u v) (1 - centerMatchingAmplitude params u v) r
  simpa only [plasmaComparisonExtension, smul_smul] using h

theorem ground_centerMatchingComparison_second_deriv_height {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (x : Space params.N) {y : ℝ} (hy : 0 < y) :
    deriv (deriv (fun t : ℝ =>
      plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) x t)) y =
      (centerMatchingAmplitude params u v * centerMatchingDilation params u v ^ 2) *
        deriv (deriv (fun t : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w)
          (centerMatchingDilation params u v • x) t)) (centerMatchingDilation params u v * y) -
      deriv (deriv (fun t : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) z)
        x t)) y := by
  let lambda := centerMatchingAmplitude params u v
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have h1 := (rieszExtension_deriv_hasDerivAt_height hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N (plasmaDensity_integrable w hu hp.p_eq_two)
    (mu • x) (mul_pos hmu hy)).2.differentiableAt.hasDerivAt
  have h2 := (rieszExtension_deriv_hasDerivAt_height hp.isAdmissible.alpha_pos
    hp.isAdmissible.alpha_lt_N (plasmaDensity_integrable z hv hp.p_eq_two) x hy).2.differentiableAt.hasDerivAt
  have h := ((h1.comp y ((hasDerivAt_id y).const_mul mu)).const_mul (lambda * mu)).sub h2
  have heq : deriv (fun t : ℝ =>
      plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) lambda mu x t) =ᶠ[𝓝 y]
      (fun t : ℝ => (lambda * mu) *
        deriv (fun b : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w)
          (mu • x) b) (mu * t) -
        deriv (fun b : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) z) x b) t) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact plasmaComparisonExtension_deriv_height hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
      (plasmaDensity_integrable w hu hp.p_eq_two) (plasmaDensity_integrable z hv hp.p_eq_two)
      lambda hmu x (mem_Ioi.mp ht)
  rw [heq.deriv_eq]
  calc
    _ = (lambda * mu) *
        (deriv (deriv (fun t : ℝ => rieszExtension params.alpha
          (plasmaDensity (params := params) w) (mu • x) t)) (mu * y) * (mu * 1)) -
        deriv (deriv (fun t : ℝ => rieszExtension params.alpha
          (plasmaDensity (params := params) z) x t)) y := by
      convert h.deriv using 1 <;> rfl
    _ = _ := by ring

private theorem scaled_radial_equations {A B C D E F G H n a lambda mu r y : ℝ}
    (hmu : mu ≠ 0) (hr : r ≠ 0) (hy : y ≠ 0)
    (h1 : A + n / (mu * r) * B + C + a / (mu * y) * D = 0)
    (h2 : E + n / r * F + G + a / y * H = 0) :
    (lambda * mu ^ 2 * A - E) + n / r * (lambda * mu * B - F) +
      (lambda * mu ^ 2 * C - G) + a / y * (lambda * mu * D - H) = 0 := by
  have hc : (lambda * mu ^ 2 * A - E) + n / r * (lambda * mu * B - F) +
      (lambda * mu ^ 2 * C - G) + a / y * (lambda * mu * D - H) =
      (lambda * mu ^ 2) * (A + n / (mu * r) * B + C + a / (mu * y) * D) -
        (E + n / r * F + G + a / y * H) := by
    field_simp [hmu, hr, hy]
    ring
  rw [hc, h1, h2, mul_zero, sub_self]

theorem ground_centerMatchingComparison_radial_weighted_PDE {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : UnitSphere params.N) {r y : ℝ} (hr : 0 < r) (hy : 0 < y) :
    deriv (deriv (fun t : ℝ =>
      plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) (t • theta.1) y)) r +
      ((params.N : ℝ) - 1) / r * deriv (fun t : ℝ =>
        plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
          (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
          (centerMatchingDilation params u v) (t • theta.1) y) r +
      deriv (deriv (fun t : ℝ =>
        plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
          (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
          (centerMatchingDilation params u v) (r • theta.1) t)) y +
      (1 - params.alpha) / y * deriv (fun t : ℝ =>
        plasmaComparisonExtension params.alpha (plasmaDensity (params := params) w)
          (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
          (centerMatchingDilation params u v) (r • theta.1) t) y = 0 := by
  let mu := centerMatchingDilation params u v
  have hmu : 0 < mu := centerMatchingDilation_pos hp w z hu hv
  have h1 := ground_rieszExtension_radial_weighted_PDE hp w hu theta (mul_pos hmu hr) (mul_pos hmu hy)
  have h2 := ground_rieszExtension_radial_weighted_PDE hp z hv theta hr hy
  rw [ground_centerMatchingComparison_second_deriv_ray hp w z hu hv theta.1 r hy,
    ground_centerMatchingComparison_deriv_ray hp w z hu hv theta.1 r hy,
    ground_centerMatchingComparison_second_deriv_height hp w z hu hv (r • theta.1) hy,
    plasmaComparisonExtension_deriv_height hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
      (plasmaDensity_integrable w hu hp.p_eq_two) (plasmaDensity_integrable z hv hp.p_eq_two)
      (centerMatchingAmplitude params u v) hmu (r • theta.1) hy]
  simp only [smul_smul]
  exact scaled_radial_equations hmu.ne' hr.ne' hy.ne' h1 h2

end TfcTf000.P2Fractional
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

def rieszKernelIncrement (N : ℕ) (alpha : ℝ) (h x : Space N) : ℝ :=
  rieszKernel N alpha (x + h) - rieszKernel N alpha x

private theorem rpow_lower_increment {b p r s : ℝ}
    (hb : 0 < b) (hp : p ≤ 0) (hr : b ≤ r) (hs : b ≤ s) :
    ‖s ^ p - r ^ p‖ ≤ (-p * b ^ (p - 1)) * ‖s - r‖ := by
  have hd : ∀ t ∈ Ici b, HasDerivWithinAt (fun z : ℝ => z ^ p)
      (p * t ^ (p - 1)) (Ici b) t := by
    intro t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl (hb.trans_le ht).ne')).hasDerivWithinAt
  have hbound : ∀ t ∈ Ici b, ‖p * t ^ (p - 1)‖ ≤ -p * b ^ (p - 1) := by
    intro t ht
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonpos hp,
      Real.norm_of_nonneg (Real.rpow_nonneg (hb.le.trans ht) _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hb ht (by linarith)) (neg_nonneg.mpr hp)
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound
    (convex_Ici b) hr hs

theorem rieszKernelIncrement_far_norm_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {h x : Space N}
    (hx : 0 < ‖x‖) (hh : ‖h‖ ≤ ‖x‖ / 2) :
    ‖rieszKernelIncrement N alpha h x‖ ≤
      (rieszConstant N alpha * ((N : ℝ) - alpha) *
        (1 / 2 : ℝ) ^ (alpha - (N : ℝ) - 1) * ‖h‖) *
          ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
  have habs : ‖‖x + h‖ - ‖x‖‖ ≤ ‖h‖ := by
    simpa only [Real.norm_eq_abs, add_sub_cancel_left] using
      abs_norm_sub_norm_le (x + h) x
  have hs : ‖x‖ / 2 ≤ ‖x + h‖ := by
    have h := (le_abs_self (‖x‖ - ‖x + h‖)).trans
      (by simpa only [Real.norm_eq_abs, abs_sub_comm] using habs)
    linarith
  have hx0 : x ≠ 0 := (norm_pos_iff.mp hx)
  have hxh0 : x + h ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖x + h‖)
  have hp : alpha - (N : ℝ) ≤ 0 := by linarith
  have hb : 0 < ‖x‖ / 2 := by positivity
  have hm := rpow_lower_increment hb hp (by linarith : ‖x‖ / 2 ≤ ‖x‖) hs
  have he : (‖x‖ / 2) ^ (alpha - (N : ℝ) - 1) =
      (1 / 2 : ℝ) ^ (alpha - (N : ℝ) - 1) * ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
    rw [show ‖x‖ / 2 = (1 / 2 : ℝ) * ‖x‖ by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (norm_nonneg x)]
  unfold rieszKernelIncrement
  rw [rieszKernel_eq_of_ne_zero N alpha hxh0, rieszKernel_eq_of_ne_zero N alpha hx0,
    ← mul_sub, norm_mul, Real.norm_of_nonneg (rieszConstant_pos ha haN).le]
  calc
    _ ≤ rieszConstant N alpha *
        ((-(alpha - (N : ℝ)) * (‖x‖ / 2) ^ (alpha - (N : ℝ) - 1)) *
          ‖‖x + h‖ - ‖x‖‖) :=
      mul_le_mul_of_nonneg_left hm (rieszConstant_pos ha haN).le
    _ ≤ rieszConstant N alpha *
        ((-(alpha - (N : ℝ)) * (‖x‖ / 2) ^ (alpha - (N : ℝ) - 1)) * ‖h‖) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left habs (mul_nonneg (neg_nonneg.mpr hp)
          (Real.rpow_nonneg hb.le _))) (rieszConstant_pos ha haN).le
    _ = _ := by rw [he]; ring

private theorem norm_rpow_integrableOn_far {N : ℕ} (hN : 1 ≤ N)
    {e R : ℝ} (he : e < -(N : ℝ)) (hR : 0 < R) :
    IntegrableOn (fun x : Space N => ‖x‖ ^ e) (Metric.ball 0 R)ᶜ (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let F : ℝ → ℝ := (Ici R).indicator (fun r : ℝ => r ^ e)
  have hp : (N : ℝ) - 1 + e < -1 := by linarith
  have hI : IntegrableOn (fun r : ℝ => r ^ ((N : ℝ) - 1 + e)) (Ici R) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_Ioi_rpow_of_lt hp hR)
  have hJ := hI.integrable_indicator measurableSet_Ici
  have hrad : IntegrableOn (fun r : ℝ => r ^ (Module.finrank ℝ (Space N) - 1) • F r)
      (Ioi 0) := by
    apply hJ.integrableOn.congr_fun _ measurableSet_Ioi
    intro r hr
    have hr0 : 0 < r := mem_Ioi.mp hr
    by_cases hRr : R ≤ r
    · simp only [F, indicator_of_mem (show r ∈ Ici R from hRr), finrank_euclideanSpace_fin, smul_eq_mul]
      rw [← Real.rpow_natCast r (N - 1), ← Real.rpow_add hr0,
        Nat.cast_sub hN, Nat.cast_one]
    · simp only [F, indicator_of_notMem (show r ∉ Ici R from hRr), smul_zero]
  have hwhole : Integrable (fun x : Space N => F ‖x‖) (lebesgue N) :=
    (integrable_fun_norm_addHaar (lebesgue N)).2 hrad
  have hfun : ((Metric.ball 0 R)ᶜ).indicator (fun x : Space N => ‖x‖ ^ e) =
      (fun x : Space N => F ‖x‖) := by
    funext x
    simp [F, indicator, Metric.mem_ball, dist_zero_right]
  have hind : Integrable (((Metric.ball 0 R)ᶜ).indicator (fun x : Space N => ‖x‖ ^ e))
      (lebesgue N) := by
    rw [hfun]
    convert hwhole using 1 <;> rfl
  exact (integrable_indicator_iff measurableSet_ball.compl).mp hind

theorem rieszKernelIncrement_integrable {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (ha1 : alpha < 1) (h : Space N) :
    Integrable (rieszKernelIncrement N alpha h) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let R : ℝ := 2 * ‖h‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hm : AEStronglyMeasurable (rieszKernelIncrement N alpha h) (lebesgue N) := by
    unfold rieszKernelIncrement
    exact ((rieszKernel_measurable N alpha).comp (measurable_id.add measurable_const)).sub
      (rieszKernel_measurable N alpha) |>.aestronglyMeasurable
  have hK := (rieszKernel_integrableOn_ball hN ha haN (R + ‖h‖ + 1)).integrable_indicator
    measurableSet_ball
  have hshift : IntegrableOn (fun x : Space N => rieszKernel N alpha (x + h))
      (Metric.ball 0 R) (lebesgue N) := by
    apply (hK.comp_add_right h).integrableOn.congr_fun _ measurableSet_ball
    intro x hx
    have hxR : ‖x‖ < R := mem_ball_zero_iff.mp hx
    have hxL : x + h ∈ Metric.ball 0 (R + ‖h‖ + 1) :=
      mem_ball_zero_iff.mpr ((norm_add_le x h).trans_lt (by linarith))
    exact indicator_of_mem hxL _
  have hnear : IntegrableOn (rieszKernelIncrement N alpha h) (Metric.ball 0 R) (lebesgue N) := by
    convert hshift.sub (rieszKernel_integrableOn_ball hN ha haN R) using 1 <;> rfl
  let C : ℝ := rieszConstant N alpha * ((N : ℝ) - alpha) *
    (1 / 2 : ℝ) ^ (alpha - (N : ℝ) - 1) * ‖h‖
  have hpow := norm_rpow_integrableOn_far hN
    (show alpha - (N : ℝ) - 1 < -(N : ℝ) by linarith) hR
  have hfar : IntegrableOn (rieszKernelIncrement N alpha h) (Metric.ball 0 R)ᶜ (lebesgue N) := by
    apply (hpow.const_mul C).mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have hxR : R ≤ ‖x‖ := by simpa only [mem_compl_iff, mem_ball_zero_iff, not_lt] using hx
    have hx0 : 0 < ‖x‖ := hR.trans_le hxR
    have hh : ‖h‖ ≤ ‖x‖ / 2 := by dsimp [R] at hxR; linarith
    exact rieszKernelIncrement_far_norm_bound ha haN hx0 hh
  simpa only [union_compl_self, integrableOn_univ] using hnear.union hfar

theorem rieszKernelIncrement_finite_cancellation {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (ha1 : alpha < 1) (h : Space N) :
    Integrable (rieszKernelIncrement N alpha h) (lebesgue N) ∧
      (∫ x, rieszKernelIncrement N alpha h x ∂lebesgue N) = 0 := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  refine ⟨rieszKernelIncrement_integrable hN ha haN ha1 h, ?_⟩
  have heven : ∀ x : Space N, rieszKernel N alpha (-x) = rieszKernel N alpha x := by
    intro x
    rw [rieszKernel_eq_norm_rpow haN]
    simp only [norm_neg]
  have hreflect : ∀ x : Space N,
      rieszKernelIncrement N alpha h (-h - x) = -rieszKernelIncrement N alpha h x := by
    intro x
    unfold rieszKernelIncrement
    rw [show -h - x + h = -x by abel, show -h - x = -(x + h) by abel,
      heven, heven]
    ring
  have hi : (∫ x, rieszKernelIncrement N alpha h x ∂lebesgue N) =
      -(∫ x, rieszKernelIncrement N alpha h x ∂lebesgue N) := by
    calc
      _ = ∫ x, rieszKernelIncrement N alpha h (-h - x) ∂lebesgue N :=
        (integral_sub_left_eq_self (rieszKernelIncrement N alpha h) (lebesgue N) (-h)).symm
      _ = ∫ x, -rieszKernelIncrement N alpha h x ∂lebesgue N :=
        integral_congr_ae (Eventually.of_forall hreflect)
      _ = _ := integral_neg _
  linarith

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

open TfcTf000.NewtonHarmonic

def rieszTraceGradient (N : ℕ) (alpha : ℝ) (x : Space N) : Space N →L[ℝ] ℝ :=
  rieszConstant N alpha • normPowerGradient N (alpha - (N : ℝ)) x

def rieszTraceHessian (N : ℕ) (alpha : ℝ) (x : Space N) :
    Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
  rieszConstant N alpha • normPowerHessian N (alpha - (N : ℝ)) x

theorem rieszKernel_hasFDerivAt_trace {N : ℕ} {alpha : ℝ}
    (haN : alpha < (N : ℝ)) {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (rieszKernel N alpha) (rieszTraceGradient N alpha x) x := by
  rw [rieszKernel_eq_norm_rpow haN]
  change HasFDerivAt (fun z : Space N => rieszConstant N alpha * ‖z‖ ^ (alpha - (N : ℝ)))
    (rieszConstant N alpha • normPowerGradient N (alpha - (N : ℝ)) x) x
  exact (normPower_hasFDerivAt (p := alpha - (N : ℝ)) hx).const_mul (rieszConstant N alpha)

theorem rieszTraceGradient_hasFDerivAt {N : ℕ} {alpha : ℝ} {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (rieszTraceGradient N alpha) (rieszTraceHessian N alpha x) x := by
  exact (normPowerGradient_hasFDerivAt (p := alpha - (N : ℝ)) hx).const_smul
    (rieszConstant N alpha)

theorem rieszKernel_fderiv_hasFDerivAt_trace {N : ℕ} {alpha : ℝ}
    (haN : alpha < (N : ℝ)) {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (fderiv ℝ (rieszKernel N alpha)) (rieszTraceHessian N alpha x) x := by
  apply (rieszTraceGradient_hasFDerivAt (alpha := alpha) hx).congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hx] with z hz
  exact (rieszKernel_hasFDerivAt_trace haN hz).fderiv

theorem rieszTraceGradient_norm {N : ℕ} {alpha : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) (x : Space N) :
    ‖rieszTraceGradient N alpha x‖ =
      rieszConstant N alpha * ((N : ℝ) - alpha) * ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
  by_cases hx : x = 0
  · subst x
    simp [rieszTraceGradient, normPowerGradient,
      Real.zero_rpow (show alpha - (N : ℝ) - 1 ≠ 0 by linarith)]
  · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hpw : ‖x‖ ^ (alpha - (N : ℝ) - 2) * ‖x‖ =
        ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
      have he := Real.rpow_add_one hn.ne' (alpha - (N : ℝ) - 2)
      rw [show alpha - (N : ℝ) - 2 + 1 = alpha - (N : ℝ) - 1 by ring] at he
      exact he.symm
    simp only [rieszTraceGradient, normPowerGradient, norm_smul, innerSL_apply_norm,
      Real.norm_eq_abs, abs_mul, abs_of_pos (rieszConstant_pos ha haN),
      abs_of_neg (sub_neg.mpr haN), abs_of_pos (Real.rpow_pos_of_pos hn _), neg_sub]
    calc
      _ = rieszConstant N alpha * ((N : ℝ) - alpha) *
          (‖x‖ ^ (alpha - (N : ℝ) - 2) * ‖x‖) := by ring
      _ = _ := by rw [hpw]

theorem rieszTraceHessian_norm_bound {N : ℕ} {alpha : ℝ} (ha : 0 < alpha)
    (haN : alpha < (N : ℝ)) {x : Space N} (hx : x ≠ 0) :
    ‖rieszTraceHessian N alpha x‖ ≤
      rieszConstant N alpha * ((N : ℝ) - alpha) * ((N : ℝ) + 3 - alpha) *
        ‖x‖ ^ (alpha - (N : ℝ) - 2) := by
  let p : ℝ := alpha - (N : ℝ)
  have hp : p < 0 := by dsimp [p]; linarith
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let A : Space N →L[ℝ] (Space N →L[ℝ] ℝ) := (p * ‖x‖ ^ (p - 2)) • (innerSL ℝ : Space N →L[ℝ] (Space N →L[ℝ] ℝ))
  let R : Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
    ((p * (p - 2) * ‖x‖ ^ (p - 4)) • innerSL ℝ x).smulRight (innerSL ℝ x)
  have hA : ‖A‖ ≤ (-p) * ‖x‖ ^ (p - 2) := by
    apply ContinuousLinearMap.opNorm_le_bound A
      (mul_nonneg (neg_nonneg.mpr hp.le) (Real.rpow_nonneg hn.le _))
    intro v
    change ‖(p * ‖x‖ ^ (p - 2)) • innerSL ℝ v‖ ≤
      ((-p) * ‖x‖ ^ (p - 2)) * ‖v‖
    rw [norm_smul, innerSL_apply_norm]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_neg hp,
      abs_of_pos (Real.rpow_pos_of_pos hn _)]
    exact le_rfl
  have hR : ‖R‖ = (-p) * (2 - p) * ‖x‖ ^ (p - 4) * ‖x‖ ^ 2 := by
    dsimp only [R]
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, innerSL_apply_norm]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_neg hp,
      abs_of_neg (by linarith : p - 2 < 0), abs_of_pos (Real.rpow_pos_of_pos hn _), neg_sub]
    ring
  have hpw : ‖x‖ ^ (p - 4) * ‖x‖ ^ 2 = ‖x‖ ^ (p - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add hn,
      show p - 4 + 2 = p - 2 by ring]
  have hH : ‖A + R‖ ≤ (-p) * (3 - p) * ‖x‖ ^ (p - 2) := by
    calc
      _ ≤ ‖A‖ + ‖R‖ := norm_add_le A R
      _ ≤ (-p) * ‖x‖ ^ (p - 2) + (-p) * (2 - p) * ‖x‖ ^ (p - 4) * ‖x‖ ^ 2 :=
        (add_le_add hA hR.le)
      _ = (-p) * ‖x‖ ^ (p - 2) + (-p) * (2 - p) * (‖x‖ ^ (p - 4) * ‖x‖ ^ 2) := by ring
      _ = _ := by rw [hpw]; ring
  have hB : 0 ≤ (-p) * (3 - p) * ‖x‖ ^ (p - 2) := by
    exact mul_nonneg (mul_nonneg (neg_nonneg.mpr hp.le) (by linarith))
      (Real.rpow_nonneg hn.le _)
  have hscaled : ‖rieszConstant N alpha • (A + R)‖ ≤
      rieszConstant N alpha * ((-p) * (3 - p) * ‖x‖ ^ (p - 2)) := by
    apply ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (rieszConstant_pos ha haN).le hB)
    intro v
    change ‖rieszConstant N alpha • ((A + R) v)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (rieszConstant_pos ha haN).le]
    calc
      _ ≤ rieszConstant N alpha * (‖A + R‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((A + R).le_opNorm v) (rieszConstant_pos ha haN).le
      _ ≤ rieszConstant N alpha * (((-p) * (3 - p) * ‖x‖ ^ (p - 2)) * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH (norm_nonneg v))
          (rieszConstant_pos ha haN).le
      _ = _ := by ring
  change ‖rieszConstant N alpha • (A + R)‖ ≤ _
  calc
    _ ≤ rieszConstant N alpha * ((-p) * (3 - p) * ‖x‖ ^ (p - 2)) := hscaled
    _ = _ := by dsimp [p]; ring

theorem rieszTraceGradient_measurable (N : ℕ) (alpha : ℝ) :
    Measurable (rieszTraceGradient N alpha) := by
  have hi : Continuous (fun x : Space N => innerSL ℝ x) :=
    (innerSL ℝ : Space N →L[ℝ] (Space N →L[ℝ] ℝ)).continuous
  have hc : Measurable (fun x : Space N =>
      (alpha - (N : ℝ)) * ‖x‖ ^ (alpha - (N : ℝ) - 2)) :=
    measurable_const.mul (measurable_norm.pow_const (alpha - (N : ℝ) - 2))
  have hg : Measurable (fun x : Space N =>
      ((alpha - (N : ℝ)) * ‖x‖ ^ (alpha - (N : ℝ) - 2)) • innerSL ℝ x) :=
    hc.smul hi.measurable
  unfold rieszTraceGradient normPowerGradient
  exact (measurable_const : Measurable (fun _ : Space N => rieszConstant N alpha)).smul hg

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

theorem extendedRieszSpatialGradient_trace (N : ℕ) (alpha : ℝ) (x : Space N) :
    extendedRieszSpatialGradient N alpha x 0 = rieszTraceGradient N alpha x := by
  ext v
  simp only [extendedRieszSpatialGradient, rieszTraceGradient,
    TfcTf000.NewtonHarmonic.normPowerGradient, ContinuousLinearMap.smul_apply,
    innerSL_apply_apply, smul_eq_mul, zero_pow two_ne_zero, add_zero]
  rw [← Real.rpow_natCast_mul (norm_nonneg x)]
  norm_num only [Nat.cast_ofNat]
  rw [show (2 : ℝ) * ((alpha - (N : ℝ)) / 2 - 1) = alpha - (N : ℝ) - 2 by ring]
  ring

theorem extendedRieszSpatialGradient_continuous_height_away (N : ℕ) (alpha : ℝ)
    {x : Space N} (hx : x ≠ 0) :
    Continuous (fun y : ℝ => extendedRieszSpatialGradient N alpha x y) := by
  have hb : Continuous (fun y : ℝ => ‖x‖ ^ 2 + y ^ 2) :=
    continuous_const.add (continuous_id.pow 2)
  have hp := hb.rpow_const (p := (alpha - (N : ℝ)) / 2 - 1) (fun y =>
    Or.inl (show ‖x‖ ^ 2 + y ^ 2 ≠ 0 by
      have hpos : 0 < ‖x‖ ^ 2 + y ^ 2 :=
        (add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hx)) (sq_nonneg y))
      exact hpos.ne'))
  have hc : Continuous (fun y : ℝ => rieszConstant N alpha * (alpha - (N : ℝ)) *
      (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)) :=
    hp.const_mul (rieszConstant N alpha * (alpha - (N : ℝ)))
  exact hc.smul continuous_const

theorem extendedRieszSpatialGradient_tendsto_trace (N : ℕ) (alpha : ℝ)
    {x : Space N} (hx : x ≠ 0) :
    Tendsto (fun y : ℝ => extendedRieszSpatialGradient N alpha x y)
      (𝓝[>] 0) (𝓝 (rieszTraceGradient N alpha x)) := by
  have ht : Tendsto (fun y : ℝ => extendedRieszSpatialGradient N alpha x y)
      (𝓝[>] 0) (𝓝 (extendedRieszSpatialGradient N alpha x 0)) :=
    (extendedRieszSpatialGradient_continuous_height_away N alpha hx).continuousAt.tendsto
      |>.mono_left nhdsWithin_le_nhds
  simpa only [extendedRieszSpatialGradient_trace] using ht

theorem extendedRieszSpatialGradient_norm_le_trace {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {x : Space N} (hx : x ≠ 0)
    {y : ℝ} (hy : 0 < y) :
    ‖extendedRieszSpatialGradient N alpha x y‖ ≤ ‖rieszTraceGradient N alpha x‖ := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hc : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  have hpow : (‖x‖ ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) * ‖x‖ =
      ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg x)]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * ((alpha - (N : ℝ)) / 2 - 1) = alpha - (N : ℝ) - 2 by ring]
    have he := Real.rpow_add_one hn.ne' (alpha - (N : ℝ) - 2)
    rw [show alpha - (N : ℝ) - 2 + 1 = alpha - (N : ℝ) - 1 by ring] at he
    exact he.symm
  rw [extendedRieszSpatialGradient_norm ha haN x hy, rieszTraceGradient_norm ha haN]
  calc
    _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) *
        (‖x‖ ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) * ‖x‖ := by
      apply mul_le_mul_of_nonneg_right _ hn.le
      apply mul_le_mul_of_nonneg_left _ hc
      exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hn)
        (le_add_of_nonneg_right (sq_nonneg y)) (by linarith)
    _ = (rieszConstant N alpha * ((N : ℝ) - alpha)) *
        ((‖x‖ ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) * ‖x‖) := by ring
    _ = _ := by rw [hpow]

theorem extendedRieszSpatialGradient_neg (N : ℕ) (alpha : ℝ) (x : Space N) (y : ℝ) :
    extendedRieszSpatialGradient N alpha (-x) y = -extendedRieszSpatialGradient N alpha x y := by
  simp only [extendedRieszSpatialGradient, norm_neg, map_neg, smul_neg]

theorem extendedRieszSpatialGradient_finite_ball_cancellation (N : ℕ) (alpha : ℝ)
    {y : ℝ} (hy : 0 < y) (R : ℝ) :
    IntegrableOn (fun x : Space N => extendedRieszSpatialGradient N alpha x y)
      (Metric.ball 0 R) (lebesgue N) ∧
      (∫ x in Metric.ball 0 R, extendedRieszSpatialGradient N alpha x y ∂lebesgue N) = 0 := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hclosed : IntegrableOn (fun x : Space N => extendedRieszSpatialGradient N alpha x y)
      (Metric.closedBall 0 R) (lebesgue N) :=
    (extendedRieszSpatialGradient_continuous N alpha hy).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Space N) R)
  have hball : IntegrableOn (fun x : Space N => extendedRieszSpatialGradient N alpha x y)
      (Metric.ball 0 R) (lebesgue N) := hclosed.mono_set Metric.ball_subset_closedBall
  refine ⟨hball, ?_⟩
  let F : Space N → (Space N →L[ℝ] ℝ) :=
    (Metric.ball (0 : Space N) R).indicator (fun x => extendedRieszSpatialGradient N alpha x y)
  have hfinite : Integrable F (lebesgue N) := by
    change Integrable ((Metric.ball (0 : Space N) R).indicator
      (fun x : Space N => extendedRieszSpatialGradient N alpha x y)) (lebesgue N)
    exact (MeasureTheory.integrable_indicator_iff
      (f := fun x : Space N => extendedRieszSpatialGradient N alpha x y)
      (μ := lebesgue N)
      (show MeasurableSet (Metric.ball (0 : Space N) R) from measurableSet_ball)).mpr hball
  have hodd : ∀ x : Space N, F (0 - x) = -F x := by
    intro x
    by_cases hx : x ∈ Metric.ball (0 : Space N) R
    · have hn : -x ∈ Metric.ball (0 : Space N) R := by
        simpa only [mem_ball_zero_iff, norm_neg] using hx
      simp only [F, zero_sub, indicator_of_mem hx, indicator_of_mem hn,
        extendedRieszSpatialGradient_neg]
    · have hn : -x ∉ Metric.ball (0 : Space N) R := by
        simpa only [mem_ball_zero_iff, norm_neg] using hx
      simp only [F, zero_sub, indicator_of_notMem hx, indicator_of_notMem hn, neg_zero]
  have he : (∫ x, F x ∂lebesgue N) = -(∫ x, F x ∂lebesgue N) := by
    calc
      _ = ∫ x, F (0 - x) ∂lebesgue N := (integral_sub_left_eq_self F (lebesgue N) 0).symm
      _ = ∫ x, -F x ∂lebesgue N := integral_congr_ae (Eventually.of_forall hodd)
      _ = _ := integral_neg F
  have hz : (∫ x, F x ∂lebesgue N) = 0 := by
    ext v
    have hev := congrArg (fun L : Space N →L[ℝ] ℝ => L v) he
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.zero_apply] at hev ⊢
    linarith
  simpa only [F, integral_indicator measurableSet_ball] using hz

end TfcTf000.P2Fractional
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

theorem extendedRieszKernel_nonneg {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) (y : ℝ) :
    0 ≤ extendedRieszKernel N alpha x y := by
  unfold extendedRieszKernel
  exact mul_nonneg (rieszConstant_pos ha haN).le
    (Real.rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _)

theorem extendedRieszKernel_le_trace {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {x : Space N}
    (hx : x ≠ 0) (y : ℝ) :
    extendedRieszKernel N alpha x y ≤ rieszKernel N alpha x := by
  rw [← extendedRieszKernel_trace haN x]
  unfold extendedRieszKernel
  simp only [zero_pow two_ne_zero, add_zero]
  apply mul_le_mul_of_nonneg_left _ (rieszConstant_pos ha haN).le
  apply Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (norm_pos_iff.mpr hx))
    (le_add_of_nonneg_right (sq_nonneg y))
  linarith

theorem extendedRieszKernel_continuous_height_away (N : ℕ) (alpha : ℝ)
    {x : Space N} (hx : x ≠ 0) :
    Continuous (fun y : ℝ => extendedRieszKernel N alpha x y) := by
  have hb : Continuous (fun y : ℝ => ‖x‖ ^ 2 + y ^ 2) :=
    continuous_const.add (continuous_id.pow 2)
  have hc := hb.rpow_const (p := (alpha - (N : ℝ)) / 2) (fun y =>
    Or.inl (show ‖x‖ ^ 2 + y ^ 2 ≠ 0 by
      have : 0 < ‖x‖ ^ 2 + y ^ 2 :=
        (add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hx)) (sq_nonneg y))
      exact this.ne'))
  exact hc.const_mul (rieszConstant N alpha)

theorem ae_sub_ne_zero (N : ℕ) (hN : 1 ≤ N) (x : Space N) :
    ∀ᵐ z ∂lebesgue N, x - z ≠ 0 := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  apply ae_iff.2
  have he : {z : Space N | ¬x - z ≠ 0} = {x} := by
    ext z
    simp only [not_ne_iff, mem_setOf_eq, mem_singleton_iff, sub_eq_zero, eq_comm]
  rw [he]
  change volume {x} = 0
  exact measure_singleton x

theorem rieszExtension_tendsto_trace {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N)
    (hrow : Integrable (fun z => rieszKernel N alpha (x - z) * rho z) (lebesgue N)) :
    Tendsto (fun y : ℝ => rieszExtension alpha rho x y) (𝓝[>] 0)
      (𝓝 (∫ z, rieszKernel N alpha (x - z) * rho z ∂lebesgue N)) := by
  have hneq := ae_sub_ne_zero N hN x
  have hmeas : ∀ᶠ y : ℝ in 𝓝[>] 0,
      AEStronglyMeasurable (fun z => extendedRieszKernel N alpha (x - z) y * rho z)
        (lebesgue N) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (rieszExtension_row_integrable ha haN hrho x (mem_Ioi.mp hy)).aestronglyMeasurable
  have hbound : ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ᵐ z ∂lebesgue N,
      ‖extendedRieszKernel N alpha (x - z) y * rho z‖ ≤
        ‖rieszKernel N alpha (x - z) * rho z‖ := by
    apply Eventually.of_forall
    intro y
    filter_upwards [hneq] with z hz
    rw [norm_mul, norm_mul,
      Real.norm_of_nonneg (extendedRieszKernel_nonneg ha haN (x - z) y),
      Real.norm_of_nonneg (rieszKernel_nonneg ha haN (x - z))]
    exact mul_le_mul_of_nonneg_right (extendedRieszKernel_le_trace ha haN hz y)
      (norm_nonneg (rho z))
  have hpoint : ∀ᵐ z ∂lebesgue N,
      Tendsto (fun y : ℝ => extendedRieszKernel N alpha (x - z) y * rho z)
        (𝓝[>] 0) (𝓝 (rieszKernel N alpha (x - z) * rho z)) := by
    filter_upwards [hneq] with z hz
    have hc : Continuous (fun y : ℝ => extendedRieszKernel N alpha (x - z) y * rho z) :=
      (extendedRieszKernel_continuous_height_away N alpha hz).mul continuous_const
    have ht : Tendsto (fun y : ℝ => extendedRieszKernel N alpha (x - z) y * rho z)
        (𝓝[>] 0) (𝓝 (extendedRieszKernel N alpha (x - z) 0 * rho z)) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [extendedRieszKernel_trace haN] using ht
  exact tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖rieszKernel N alpha (x - z) * rho z‖) hmeas hbound hrow.norm hpoint

theorem ground_rieszExtension_tendsto_potential {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : params.p = 2) (x : Space params.N) :
    Tendsto (fun y : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) x y)
      (𝓝[>] 0) (𝓝 (potential params u x)) := by
  rw [ground_potential_eq_plasmaDensity_convolution w hu hp2 x]
  exact rieszExtension_tendsto_trace (Nat.succ_le_iff.mpr hu.isAdmissible.N_pos)
    hu.isAdmissible.alpha_pos hu.isAdmissible.alpha_lt_N
    (plasmaDensity_integrable w hu hp2) x (ground_potential_row_plasmaDensity w hu hp2 x)

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

def traceGradientNearError (N : ℕ) (alpha beta H y : ℝ) (z : Space N) : ℝ :=
  (Metric.ball (0 : Space N) 1).indicator
    (fun z : Space N => ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ *
      H * ‖z‖ ^ beta) z

theorem traceGradient_near_power_integrable {N : ℕ} (hN : 1 ≤ N) {alpha beta : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hb0 : 0 < beta) (hb : 1 - alpha < beta) (hb1 : beta < 1) :
    IntegrableOn (fun z : Space N => ‖rieszTraceGradient N alpha z‖ * ‖z‖ ^ beta)
      (Metric.ball 0 1) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hm : AEStronglyMeasurable (fun z : Space N =>
      ‖rieszTraceGradient N alpha z‖ * ‖z‖ ^ beta) (lebesgue N) :=
    ((rieszTraceGradient_measurable N alpha).norm.mul (measurable_norm.pow measurable_const)).aestronglyMeasurable
  apply integrableOn_ball_of_norm_le_rpow
    (by simpa only [finrank_euclideanSpace_fin] using hN)
    (α := -(alpha - (N : ℝ) - 1 + beta))
    (C := rieszConstant N alpha * ((N : ℝ) - alpha))
    (by rw [finrank_euclideanSpace_fin]; linarith) _ hm
  exact Eventually.of_forall fun z => by
    have hn : 0 ≤ ‖rieszTraceGradient N alpha z‖ * ‖z‖ ^ beta :=
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg z) _)
    rw [Real.norm_of_nonneg hn, rieszTraceGradient_norm ha haN]
    by_cases hz : z = 0
    · subst z
      simp only [norm_zero, Real.zero_rpow (show beta ≠ 0 from hb0.ne'), mul_zero,
        neg_neg, Real.zero_rpow (show alpha - (N : ℝ) - 1 + beta ≠ 0 by linarith), le_refl]
    · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
      rw [neg_neg, mul_assoc, ← Real.rpow_add hr]

theorem traceGradient_near_cancelled_integrable {N : ℕ} (hN : 1 ≤ N) {alpha beta H : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hb0 : 0 < beta) (hb : 1 - alpha < beta) (hb1 : beta < 1)
    {rho : Profile N} (hc : Continuous rho) (hH : 0 ≤ H)
    (hmod : ∀ a b, ‖rho a - rho b‖ ≤ H * ‖a - b‖ ^ beta) (x : Space N) :
    IntegrableOn (fun z : Space N => (rho (x - z) - rho x) • rieszTraceGradient N alpha z)
      (Metric.ball 0 1) (lebesgue N) := by
  have hm : AEStronglyMeasurable (fun z : Space N =>
      (rho (x - z) - rho x) • rieszTraceGradient N alpha z) (lebesgue N) :=
    ((hc.comp (continuous_const.sub continuous_id)).sub continuous_const).aestronglyMeasurable.smul
      (rieszTraceGradient_measurable N alpha).aestronglyMeasurable
  apply ((traceGradient_near_power_integrable hN ha haN hb0 hb hb1).const_mul H).mono' hm.restrict
  exact Eventually.of_forall fun z => by
    have hd := hmod (x - z) x
    rw [show (x - z) - x = -z by abel, norm_neg] at hd
    rw [norm_smul]
    calc
      _ ≤ (H * ‖z‖ ^ beta) * ‖rieszTraceGradient N alpha z‖ :=
        mul_le_mul_of_nonneg_right hd (norm_nonneg _)
      _ = _ := by ring

theorem traceGradientNearError_integrable {N : ℕ} (hN : 1 ≤ N) {alpha beta H y : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hb0 : 0 < beta) (hb : 1 - alpha < beta) (hb1 : beta < 1) (hH : 0 ≤ H) (hy : 0 < y) :
    Integrable (traceGradientNearError N alpha beta H y) (lebesgue N) := by
  let B : Space N → ℝ := (Metric.ball (0 : Space N) 1).indicator
    (fun z : Space N => (2 * H) * (‖rieszTraceGradient N alpha z‖ * ‖z‖ ^ beta))
  have hB : Integrable B (lebesgue N) :=
    (MeasureTheory.integrable_indicator_iff
      (f := fun z : Space N => (2 * H) * (‖rieszTraceGradient N alpha z‖ * ‖z‖ ^ beta))
      (μ := lebesgue N) measurableSet_ball).mpr
        ((traceGradient_near_power_integrable hN ha haN hb0 hb hb1).const_mul (2 * H))
  have hm : AEStronglyMeasurable (traceGradientNearError N alpha beta H y) (lebesgue N) := by
    unfold traceGradientNearError
    exact (((extendedRieszSpatialGradient_continuous N alpha hy).aestronglyMeasurable.sub
      (rieszTraceGradient_measurable N alpha).aestronglyMeasurable).norm.mul_const H |>.mul
        (measurable_norm.pow measurable_const).aestronglyMeasurable).indicator measurableSet_ball
  apply hB.mono' hm
  filter_upwards [ae_sub_ne_zero N hN (0 : Space N)] with z hz
  have hz0 : z ≠ 0 := by simpa only [zero_sub, neg_ne_zero] using hz
  by_cases hzball : z ∈ Metric.ball (0 : Space N) 1
  · simp only [traceGradientNearError, B, indicator_of_mem hzball]
    have hn : 0 ≤ ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ * H * ‖z‖ ^ beta :=
      mul_nonneg (mul_nonneg (norm_nonneg _) hH) (Real.rpow_nonneg (norm_nonneg _) _)
    rw [Real.norm_of_nonneg hn]
    have hd : ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ ≤
        2 * ‖rieszTraceGradient N alpha z‖ :=
      (norm_sub_le _ _).trans (by linarith [extendedRieszSpatialGradient_norm_le_trace ha haN hz0 hy])
    calc
      _ ≤ (2 * ‖rieszTraceGradient N alpha z‖) * H * ‖z‖ ^ beta :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hH) (Real.rpow_nonneg (norm_nonneg _) _)
      _ = _ := by ring
  · simp only [traceGradientNearError, B, indicator_of_notMem hzball, norm_zero, le_refl]

theorem traceGradientNearError_integral_tendsto_zero {N : ℕ} (hN : 1 ≤ N) {alpha beta H : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hb0 : 0 < beta) (hb : 1 - alpha < beta) (hb1 : beta < 1) (hH : 0 ≤ H) :
    Tendsto (fun y : ℝ => ∫ z, traceGradientNearError N alpha beta H y z ∂lebesgue N)
      (𝓝[>] 0) (𝓝 0) := by
  let B : Space N → ℝ := (Metric.ball (0 : Space N) 1).indicator
    (fun z : Space N => (2 * H) * (‖rieszTraceGradient N alpha z‖ * ‖z‖ ^ beta))
  have hB : Integrable B (lebesgue N) :=
    (MeasureTheory.integrable_indicator_iff
      (f := fun z : Space N => (2 * H) * (‖rieszTraceGradient N alpha z‖ * ‖z‖ ^ beta))
      (μ := lebesgue N) measurableSet_ball).mpr
        ((traceGradient_near_power_integrable hN ha haN hb0 hb hb1).const_mul (2 * H))
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  have hm : ∀ᶠ y : ℝ in 𝓝[>] 0, AEStronglyMeasurable
      (traceGradientNearError N alpha beta H y) (lebesgue N) :=
    hpos.mono fun y hy => (traceGradientNearError_integrable hN ha haN hb0 hb hb1 hH hy).aestronglyMeasurable
  have hbound : ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ᵐ z ∂lebesgue N,
      ‖traceGradientNearError N alpha beta H y z‖ ≤ B z := by
    refine hpos.mono fun y hy => ?_
    filter_upwards [ae_sub_ne_zero N hN (0 : Space N)] with z hz
    have hz0 : z ≠ 0 := by simpa only [zero_sub, neg_ne_zero] using hz
    by_cases hzball : z ∈ Metric.ball (0 : Space N) 1
    · simp only [traceGradientNearError, B, indicator_of_mem hzball]
      have hn : 0 ≤ ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ * H * ‖z‖ ^ beta :=
        mul_nonneg (mul_nonneg (norm_nonneg _) hH) (Real.rpow_nonneg (norm_nonneg _) _)
      rw [Real.norm_of_nonneg hn]
      have hd : ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ ≤
          2 * ‖rieszTraceGradient N alpha z‖ :=
        (norm_sub_le _ _).trans (by linarith [extendedRieszSpatialGradient_norm_le_trace ha haN hz0 hy])
      calc
        _ ≤ (2 * ‖rieszTraceGradient N alpha z‖) * H * ‖z‖ ^ beta :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hH) (Real.rpow_nonneg (norm_nonneg _) _)
        _ = _ := by ring
    · simp only [traceGradientNearError, B, indicator_of_notMem hzball, norm_zero, le_refl]
  have hlim : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun y : ℝ => traceGradientNearError N alpha beta H y z) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_sub_ne_zero N hN (0 : Space N)] with z hz
    have hz0 : z ≠ 0 := by simpa only [zero_sub, neg_ne_zero] using hz
    by_cases hzball : z ∈ Metric.ball (0 : Space N) 1
    · have ht := extendedRieszSpatialGradient_tendsto_trace N alpha hz0
      have hc : Tendsto (fun _ : ℝ => rieszTraceGradient N alpha z) (𝓝[>] 0)
          (𝓝 (rieszTraceGradient N alpha z)) := tendsto_const_nhds
      have hn : Tendsto (fun y : ℝ => ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖)
          (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
        simpa only [sub_self, norm_zero] using (ht.sub hc).norm
      simpa only [traceGradientNearError, indicator_of_mem hzball, zero_mul] using
        (hn.mul_const H).mul_const (‖z‖ ^ beta)
    · have he : (fun y : ℝ => traceGradientNearError N alpha beta H y z) = fun _ => 0 := by
        funext y
        exact indicator_of_notMem hzball _
      rw [he]
      exact tendsto_const_nhds
  have ht := tendsto_integral_filter_of_dominated_convergence B hm hbound hB hlim
  simpa only [integral_zero] using ht

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

def traceGradientFarErrorCoefficient (N : ℕ) (alpha : ℝ) : ℝ :=
  rieszConstant N alpha * ((N : ℝ) - alpha) * (1 + ((N : ℝ) - alpha) / 2)

theorem traceGradientFarErrorCoefficient_pos {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
    0 < traceGradientFarErrorCoefficient N alpha := by
  unfold traceGradientFarErrorCoefficient
  exact mul_pos (mul_pos (rieszConstant_pos ha haN) (sub_pos.mpr haN)) (by linarith)

theorem extendedRieszSpatialGradient_far_trace_error {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {z : Space N} (hz : 1 ≤ ‖z‖) (y : ℝ) :
    ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ ≤
      traceGradientFarErrorCoefficient N alpha * y ^ 2 := by
  let p : ℝ := (alpha - (N : ℝ)) / 2 - 1
  have hp : p < 0 := by dsimp [p]; linarith
  have hr : 0 < ‖z‖ := by linarith
  have hb : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hr
  have hD : ∀ t ∈ Ici (‖z‖ ^ 2), HasDerivWithinAt (fun r : ℝ => r ^ p)
      (p * t ^ (p - 1)) (Ici (‖z‖ ^ 2)) t := by
    intro t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl (hb.trans_le ht).ne')).hasDerivWithinAt
  have hB : ∀ t ∈ Ici (‖z‖ ^ 2), ‖p * t ^ (p - 1)‖ ≤
      -p * (‖z‖ ^ 2) ^ (p - 1) := by
    intro t ht
    rw [norm_mul, Real.norm_eq_abs, abs_of_neg hp,
      Real.norm_of_nonneg (Real.rpow_nonneg (hb.le.trans ht) _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hb ht (by linarith)) (neg_nonneg.mpr hp.le)
  have hM : ‖(‖z‖ ^ 2 + y ^ 2) ^ p - (‖z‖ ^ 2) ^ p‖ ≤
      (-p * (‖z‖ ^ 2) ^ (p - 1)) * y ^ 2 := by
    have ht := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hB
      (convex_Ici (‖z‖ ^ 2)) (Set.mem_Ici.mpr (le_refl (‖z‖ ^ 2 : ℝ)))
      (show ‖z‖ ^ 2 + y ^ 2 ∈ Ici (‖z‖ ^ 2) from le_add_of_nonneg_right (sq_nonneg y))
    simpa only [add_sub_cancel_left, Real.norm_of_nonneg (sq_nonneg y)] using ht
  have hEq : extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z =
      (rieszConstant N alpha * (alpha - (N : ℝ)) *
        ((‖z‖ ^ 2 + y ^ 2) ^ p - (‖z‖ ^ 2) ^ p)) • innerSL ℝ z := by
    rw [← extendedRieszSpatialGradient_trace N alpha z]
    ext v
    simp only [extendedRieszSpatialGradient, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul,
      zero_pow two_ne_zero, add_zero, p]
    ring
  have hn : ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ =
      rieszConstant N alpha * ((N : ℝ) - alpha) *
        ‖(‖z‖ ^ 2 + y ^ 2) ^ p - (‖z‖ ^ 2) ^ p‖ * ‖z‖ := by
    rw [hEq, norm_smul, innerSL_apply_norm]
    simp only [norm_mul, Real.norm_of_nonneg (rieszConstant_pos ha haN).le,
      Real.norm_eq_abs, abs_of_neg (sub_neg.mpr haN), neg_sub]
  have hpow : (‖z‖ ^ 2) ^ (p - 1) * ‖z‖ = ‖z‖ ^ (alpha - (N : ℝ) - 3) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg z)]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * (p - 1) = alpha - (N : ℝ) - 4 by dsimp [p]; ring]
    have he := Real.rpow_add_one hr.ne' (alpha - (N : ℝ) - 4)
    rw [show alpha - (N : ℝ) - 4 + 1 = alpha - (N : ℝ) - 3 by ring] at he
    exact he.symm
  have hsmall : ‖z‖ ^ (alpha - (N : ℝ) - 3) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos
      (by norm_num : (0 : ℝ) < 1) hz (by linarith : alpha - (N : ℝ) - 3 ≤ 0)
  rw [hn]
  calc
    _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) *
        ((-p * (‖z‖ ^ 2) ^ (p - 1)) * y ^ 2) * ‖z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM
        (mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le)) hr.le
    _ = (traceGradientFarErrorCoefficient N alpha * y ^ 2) *
        ((‖z‖ ^ 2) ^ (p - 1) * ‖z‖) := by
      dsimp [traceGradientFarErrorCoefficient, p]
      ring
    _ = (traceGradientFarErrorCoefficient N alpha * y ^ 2) *
        ‖z‖ ^ (alpha - (N : ℝ) - 3) := by rw [hpow]
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsmall
        (mul_nonneg (traceGradientFarErrorCoefficient_pos ha haN).le (sq_nonneg y))

private theorem farGradient_row_of_bound {N : ℕ} {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N)
    {G : Space N → (Space N →L[ℝ] ℝ)} (hG : AEStronglyMeasurable G (lebesgue N))
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ z : Space N, 1 ≤ ‖z‖ → ‖G z‖ ≤ B) :
    IntegrableOn (fun z : Space N => rho (x - z) • G z) (Metric.ball 0 1)ᶜ (lebesgue N) ∧
      ‖∫ z in (Metric.ball (0 : Space N) 1)ᶜ, rho (x - z) • G z ∂lebesgue N‖ ≤
        B * (∫ z, ‖rho z‖ ∂lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let F : Space N → (Space N →L[ℝ] ℝ) :=
    (Metric.ball (0 : Space N) 1)ᶜ |>.indicator (fun z : Space N => rho (x - z) • G z)
  have hscalar : Integrable (fun z : Space N => ‖rho (x - z)‖) (lebesgue N) :=
    (hrho.comp_sub_left x).norm
  have hm : AEStronglyMeasurable F (lebesgue N) :=
    ((hrho.comp_sub_left x).aestronglyMeasurable.smul hG).indicator measurableSet_ball.compl
  have hn : ∀ z : Space N, ‖F z‖ ≤ B * ‖rho (x - z)‖ := by
    intro z
    by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
    · have hz1 : 1 ≤ ‖z‖ := by
        simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz
      dsimp only [F]
      rw [indicator_of_mem hz, norm_smul]
      exact (mul_le_mul_of_nonneg_left (hbound z hz1) (norm_nonneg _)).trans_eq (mul_comm _ _)
    · simp only [F, indicator_of_notMem hz, norm_zero]
      exact mul_nonneg hB (norm_nonneg _)
  have hF : Integrable F (lebesgue N) :=
    (hscalar.const_mul B).mono' hm (Eventually.of_forall hn)
  refine ⟨(MeasureTheory.integrable_indicator_iff
    (f := fun z : Space N => rho (x - z) • G z) (μ := lebesgue N) measurableSet_ball.compl).mp hF, ?_⟩
  rw [← integral_indicator measurableSet_ball.compl]
  calc
    ‖∫ z, F z ∂lebesgue N‖ ≤ ∫ z, B * ‖rho (x - z)‖ ∂lebesgue N :=
      norm_integral_le_of_norm_le (hscalar.const_mul B) (Eventually.of_forall hn)
    _ = _ := by
      rw [integral_const_mul]
      exact congrArg (fun t : ℝ => B * t) (MeasureTheory.integral_sub_left_eq_self
        (fun z : Space N => ‖rho z‖) (lebesgue N) x)

theorem traceGradient_far_row_integrable {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) :
    IntegrableOn (fun z : Space N => rho (x - z) • rieszTraceGradient N alpha z)
      (Metric.ball 0 1)ᶜ (lebesgue N) := by
  refine (farGradient_row_of_bound hrho x (rieszTraceGradient_measurable N alpha).aestronglyMeasurable
    (mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le) ?_).1
  intro z hz
  rw [rieszTraceGradient_norm ha haN]
  have hp : ‖z‖ ^ (alpha - (N : ℝ) - 1) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos
      (by norm_num : (0 : ℝ) < 1) hz (by linarith : alpha - (N : ℝ) - 1 ≤ 0)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hp
    (mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le)

theorem farHeightGradient_trace_error_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun z : Space N => rho (x - z) •
      (extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z))
        (Metric.ball 0 1)ᶜ (lebesgue N) ∧
      ‖∫ z in (Metric.ball (0 : Space N) 1)ᶜ, rho (x - z) •
        (extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z) ∂lebesgue N‖ ≤
          (traceGradientFarErrorCoefficient N alpha * y ^ 2) *
            (∫ z, ‖rho z‖ ∂lebesgue N) := by
  have hm : AEStronglyMeasurable (fun z : Space N =>
      extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z) (lebesgue N) :=
    (extendedRieszSpatialGradient_continuous N alpha hy).aestronglyMeasurable.sub
      (rieszTraceGradient_measurable N alpha).aestronglyMeasurable
  exact farGradient_row_of_bound hrho x hm
    (mul_nonneg (traceGradientFarErrorCoefficient_pos ha haN).le (sq_nonneg y))
    (fun z hz => extendedRieszSpatialGradient_far_trace_error ha haN hz y)

end TfcTf000.P2Fractional
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

private theorem ground_translated_riesz_row_integrable {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp2 : params.p = 2) (x h : Space params.N) :
    Integrable (fun z => rieszKernel params.N params.alpha (z + h) *
      plasmaDensity (params := params) w (x - z)) (lebesgue params.N) := by
  letI : (lebesgue params.N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  refine ((ground_potential_row_plasmaDensity w hu hp2 (x + h)).comp_sub_left x).congr ?_
  apply Eventually.of_forall
  intro z
  dsimp only
  rw [show x + h - (x - z) = z + h by abel]

private theorem ground_potential_eq_translated_row {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp2 : params.p = 2) (x h : Space params.N) :
    potential params u (x + h) =
      ∫ z, rieszKernel params.N params.alpha (z + h) *
        plasmaDensity (params := params) w (x - z) ∂lebesgue params.N := by
  letI : (lebesgue params.N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  rw [ground_potential_eq_plasmaDensity_convolution w hu hp2 (x + h)]
  calc
    _ = ∫ z, rieszKernel params.N params.alpha (x + h - (x - z)) *
        plasmaDensity (params := params) w (x - z) ∂lebesgue params.N :=
      (integral_sub_left_eq_self (fun z => rieszKernel params.N params.alpha (x + h - z) *
        plasmaDensity (params := params) w z) (lebesgue params.N) x).symm
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      dsimp only
      rw [show x + h - (x - z) = z + h by abel]

theorem ground_potential_increment_finite_identity {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp2 : params.p = 2) (ha1 : params.alpha < 1) (x h : Space params.N) :
    Integrable (fun z => rieszKernelIncrement params.N params.alpha h z *
      (plasmaDensity (params := params) w (x - z) - plasmaDensity (params := params) w x))
        (lebesgue params.N) ∧
      potential params u (x + h) - potential params u x =
        ∫ z, rieszKernelIncrement params.N params.alpha h z *
          (plasmaDensity (params := params) w (x - z) - plasmaDensity (params := params) w x)
            ∂lebesgue params.N := by
  let rho := plasmaDensity (params := params) w
  let D := rieszKernelIncrement params.N params.alpha h
  have hc := rieszKernelIncrement_finite_cancellation
    (Nat.succ_le_iff.mpr hu.isAdmissible.N_pos) hu.isAdmissible.alpha_pos
    hu.isAdmissible.alpha_lt_N ha1 h
  have hD : Integrable D (lebesgue params.N) := hc.1
  obtain ⟨K, hK, hbound⟩ := plasmaDensity_pointwise_bound w hu hp2
  have hrhom : AEStronglyMeasurable (fun z : Space params.N => rho (x - z))
      (lebesgue params.N) :=
    ((plasmaDensity_continuous w hu hp2).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hI : Integrable (fun z => D z * rho (x - z)) (lebesgue params.N) := by
    apply (hD.norm.const_mul K).mono' (hD.aestronglyMeasurable.mul hrhom)
    apply Eventually.of_forall
    intro z
    change ‖D z * rho (x - z)‖ ≤ K * ‖D z‖
    rw [norm_mul]
    calc
      _ ≤ ‖D z‖ * K := mul_le_mul_of_nonneg_left (hbound (x - z)) (norm_nonneg _)
      _ = K * ‖D z‖ := mul_comm _ _
  have hC : Integrable (fun z => D z * rho x) (lebesgue params.N) := hD.mul_const (rho x)
  have hfinite : Integrable (fun z => D z * (rho (x - z) - rho x)) (lebesgue params.N) := by
    apply (hI.sub hC).congr
    apply Eventually.of_forall
    intro z
    change D z * rho (x - z) - D z * rho x = D z * (rho (x - z) - rho x)
    ring
  refine ⟨hfinite, ?_⟩
  have hrow1 := ground_translated_riesz_row_integrable w hu hp2 x h
  have hrow0 : Integrable (fun z => rieszKernel params.N params.alpha z * rho (x - z))
      (lebesgue params.N) := by
    simpa only [add_zero] using ground_translated_riesz_row_integrable w hu hp2 x 0
  have hpot0 : potential params u x =
      ∫ z, rieszKernel params.N params.alpha z * rho (x - z) ∂lebesgue params.N := by
    simpa only [add_zero] using ground_potential_eq_translated_row w hu hp2 x 0
  calc
    _ = ∫ z, D z * rho (x - z) ∂lebesgue params.N := by
      rw [ground_potential_eq_translated_row w hu hp2 x h, hpot0, ← integral_sub hrow1 hrow0]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      dsimp only [D, rieszKernelIncrement, rho]
      ring
    _ = ∫ z, (D z * rho (x - z) - D z * rho x) ∂lebesgue params.N := by
      rw [integral_sub hI hC, integral_mul_const, hc.2, zero_mul, sub_zero]
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      dsimp only
      ring

end TfcTf000.P2Fractional
end

noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

def weightedRieszKernelIncrement (N : ℕ) (alpha beta : ℝ) (h x : Space N) : ℝ :=
  ‖rieszKernelIncrement N alpha h x‖ * ‖x‖ ^ beta

def traceWeightedIncrementCoefficient (N : ℕ) (alpha beta : ℝ) : ℝ :=
  1 + 2 * (2 : ℝ) ^ beta *
    (∫ x in Metric.ball (0 : Space N) 4, rieszKernel N alpha x ∂lebesgue N) +
      energySpatialTailCoefficient N alpha *
        (∫ x in (Metric.closedBall (0 : Space N) 1)ᶜ,
          ‖x‖ ^ (alpha - (N : ℝ) - 1 + beta) ∂lebesgue N)

private theorem traceWeightedIncrementCoefficient_pos {N : ℕ} {alpha beta : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
    0 < traceWeightedIncrementCoefficient N alpha beta := by
  have hK : 0 ≤ ∫ x in Metric.ball (0 : Space N) 4,
      rieszKernel N alpha x ∂lebesgue N :=
    integral_nonneg (fun x => rieszKernel_nonneg ha haN x)
  have hP : 0 ≤ ∫ x in (Metric.closedBall (0 : Space N) 1)ᶜ,
      ‖x‖ ^ (alpha - (N : ℝ) - 1 + beta) ∂lebesgue N :=
    integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg x) _)
  have hc : 0 ≤ energySpatialTailCoefficient N alpha := by
    unfold energySpatialTailCoefficient
    exact mul_nonneg (mul_nonneg (rieszConstant_pos ha haN).le (by linarith))
      (Real.rpow_nonneg (by norm_num) _)
  unfold traceWeightedIncrementCoefficient
  have hnear : 0 ≤ 2 * (2 : ℝ) ^ beta *
      (∫ x in Metric.ball (0 : Space N) 4, rieszKernel N alpha x ∂lebesgue N) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)) hK
  have hfar := mul_nonneg hc hP
  linarith

theorem weightedRieszKernelIncrement_smul {N : ℕ} (alpha beta : ℝ)
    {t : ℝ} (ht : 0 < t) (h x : Space N) :
    weightedRieszKernelIncrement N alpha beta (t • h) (t • x) =
      t ^ (alpha - (N : ℝ) + beta) * weightedRieszKernelIncrement N alpha beta h x := by
  have hd : rieszKernelIncrement N alpha (t • h) (t • x) =
      t ^ (alpha - (N : ℝ)) * rieszKernelIncrement N alpha h x := by
    unfold rieszKernelIncrement
    rw [← smul_add, rieszKernel_smul alpha ht, rieszKernel_smul alpha ht]
    ring
  calc
    _ = (t ^ (alpha - (N : ℝ)) * ‖rieszKernelIncrement N alpha h x‖) *
        (t ^ beta * ‖x‖ ^ beta) := by
      unfold weightedRieszKernelIncrement
      rw [hd, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
        norm_smul, (Real.norm_eq_abs t), abs_of_pos ht,
        Real.mul_rpow ht.le (norm_nonneg x)]
    _ = (t ^ (alpha - (N : ℝ)) * t ^ beta) *
        (‖rieszKernelIncrement N alpha h x‖ * ‖x‖ ^ beta) := by ring
    _ = _ := by
      change (t ^ (alpha - (N : ℝ)) * t ^ beta) *
        (‖rieszKernelIncrement N alpha h x‖ * ‖x‖ ^ beta) = _
      rw [← Real.rpow_add ht]
      rfl

private theorem weightedRieszKernelIncrement_unit_bound {N : ℕ} (hN : 1 ≤ N)
    {alpha beta : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hb : 0 ≤ beta) (hab : alpha + beta < 1) (theta : Space N) (htheta : ‖theta‖ = 1) :
    Integrable (weightedRieszKernelIncrement N alpha beta theta) (lebesgue N) ∧
      (∫ x, weightedRieszKernelIncrement N alpha beta theta x ∂lebesgue N) ≤
        traceWeightedIncrementCoefficient N alpha beta := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let Q : Space N → ℝ := (Metric.ball 0 4).indicator (rieszKernel N alpha)
  let P : Space N → ℝ := (Metric.closedBall 0 1)ᶜ |>.indicator
    (fun x : Space N => ‖x‖ ^ (alpha - (N : ℝ) - 1 + beta))
  let b : ℝ := (2 : ℝ) ^ beta
  let C : ℝ := energySpatialTailCoefficient N alpha
  let H : Space N → ℝ := fun x => b * (Q (x + theta) + Q x) + C * P x
  have hQ : Integrable Q (lebesgue N) :=
    (rieszKernel_integrableOn_ball hN ha haN 4).integrable_indicator measurableSet_ball
  have hP : Integrable P (lebesgue N) :=
    (norm_rpow_spatial_tail_integrable hN (by norm_num : (0 : ℝ) < 1)
      (by linarith : (N : ℝ) + (alpha - (N : ℝ) - 1 + beta) < 0)).integrable_indicator
        measurableSet_closedBall.compl
  have hQshift := hQ.comp_add_right theta
  have hB : Integrable (fun x => b * (Q (x + theta) + Q x)) (lebesgue N) := by
    convert (hQshift.add hQ).const_mul b using 1 <;> rfl
  have hCP : Integrable (fun x => C * P x) (lebesgue N) := hP.const_mul C
  have hH : Integrable H (lebesgue N) := by
    convert hB.add hCP using 1 <;> rfl
  have hb0 : 0 ≤ b := Real.rpow_nonneg (by norm_num) _
  have hC0 : 0 ≤ C := by
    dsimp [C, energySpatialTailCoefficient]
    exact mul_nonneg (mul_nonneg (rieszConstant_pos ha haN).le (by linarith))
      (Real.rpow_nonneg (by norm_num) _)
  have hQ0 : ∀ x, 0 ≤ Q x := by
    intro x
    by_cases hx : x ∈ Metric.ball (0 : Space N) 4
    · dsimp only [Q]
      rw [indicator_of_mem hx]
      exact rieszKernel_nonneg ha haN x
    · simp only [Q, indicator_of_notMem hx, le_refl]
  have hP0 : ∀ x, 0 ≤ P x := by
    intro x
    by_cases hx : x ∈ (Metric.closedBall (0 : Space N) 1)ᶜ
    · dsimp only [P]
      rw [indicator_of_mem hx]
      exact Real.rpow_nonneg (norm_nonneg x) _
    · simp only [P, indicator_of_notMem hx, le_refl]
  have hm : AEStronglyMeasurable (weightedRieszKernelIncrement N alpha beta theta)
      (lebesgue N) := by
    unfold weightedRieszKernelIncrement rieszKernelIncrement
    exact (((rieszKernel_measurable N alpha).comp (measurable_id.add measurable_const)).sub
      (rieszKernel_measurable N alpha)).norm.mul
        (measurable_norm.pow measurable_const) |>.aestronglyMeasurable
  have hbound : ∀ x, weightedRieszKernelIncrement N alpha beta theta x ≤ H x := by
    intro x
    by_cases hx : ‖x‖ ≤ 2
    · have hxQ : x ∈ Metric.ball (0 : Space N) 4 := mem_ball_zero_iff.mpr (by linarith)
      have hxQs : x + theta ∈ Metric.ball (0 : Space N) 4 :=
        mem_ball_zero_iff.mpr ((norm_add_le x theta).trans_lt (by rw [htheta]; linarith))
      have hd : ‖rieszKernelIncrement N alpha theta x‖ ≤
          rieszKernel N alpha (x + theta) + rieszKernel N alpha x := by
        simpa only [rieszKernelIncrement,
          Real.norm_of_nonneg (rieszKernel_nonneg ha haN (x + theta)),
          Real.norm_of_nonneg (rieszKernel_nonneg ha haN x)]
          using norm_sub_le (rieszKernel N alpha (x + theta)) (rieszKernel N alpha x)
      have hp : ‖x‖ ^ beta ≤ b := Real.rpow_le_rpow (norm_nonneg x) hx hb
      have hsum : 0 ≤ rieszKernel N alpha (x + theta) + rieszKernel N alpha x :=
        (add_nonneg (rieszKernel_nonneg ha haN _) (rieszKernel_nonneg ha haN _))
      calc
        _ ≤ (rieszKernel N alpha (x + theta) + rieszKernel N alpha x) * ‖x‖ ^ beta :=
          mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg (norm_nonneg x) _)
        _ ≤ (rieszKernel N alpha (x + theta) + rieszKernel N alpha x) * b :=
          mul_le_mul_of_nonneg_left hp hsum
        _ = b * (Q (x + theta) + Q x) := by
          rw [show Q (x + theta) = rieszKernel N alpha (x + theta) from indicator_of_mem hxQs _,
            show Q x = rieszKernel N alpha x from indicator_of_mem hxQ _]
          ring
        _ ≤ H x := le_add_of_nonneg_right (mul_nonneg hC0 (hP0 x))
    · have hx2 : 2 < ‖x‖ := lt_of_not_ge hx
      have hx0 : 0 < ‖x‖ := by linarith
      have hxP : x ∈ (Metric.closedBall (0 : Space N) 1)ᶜ := by
        simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
        linarith
      have hd : ‖rieszKernelIncrement N alpha theta x‖ ≤
          C * ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
        simpa only [htheta, mul_one, C, energySpatialTailCoefficient] using
          rieszKernelIncrement_far_norm_bound ha haN hx0
            (by rw [htheta]; linarith : ‖theta‖ ≤ ‖x‖ / 2)
      calc
        _ ≤ (C * ‖x‖ ^ (alpha - (N : ℝ) - 1)) * ‖x‖ ^ beta :=
          mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg (norm_nonneg x) _)
        _ = C * P x := by
          rw [show P x = ‖x‖ ^ (alpha - (N : ℝ) - 1 + beta) from indicator_of_mem hxP _,
            Real.rpow_add hx0]
          ring
        _ ≤ H x := le_add_of_nonneg_left
          (mul_nonneg hb0 (add_nonneg (hQ0 (x + theta)) (hQ0 x)))
  have hW : Integrable (weightedRieszKernelIncrement N alpha beta theta) (lebesgue N) := by
    apply hH.mono' hm
    apply Eventually.of_forall
    intro x
    have hw0 : 0 ≤ weightedRieszKernelIncrement N alpha beta theta x :=
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg x) _)
    rw [Real.norm_of_nonneg hw0]
    exact hbound x
  refine ⟨hW, (integral_mono hW hH hbound).trans ?_⟩
  have hHI : (∫ x, H x ∂lebesgue N) =
      b * (2 * (∫ x, Q x ∂lebesgue N)) + C * (∫ x, P x ∂lebesgue N) := by
    change (∫ x, b * (Q (x + theta) + Q x) + C * P x ∂lebesgue N) = _
    rw [integral_add hB hCP, integral_const_mul, integral_const_mul,
      integral_add hQshift hQ, integral_add_right_eq_self Q theta]
    ring
  rw [hHI]
  dsimp [b, C, Q, P, traceWeightedIncrementCoefficient]
  rw [integral_indicator measurableSet_ball, integral_indicator measurableSet_closedBall.compl]
  linarith

theorem weightedRieszKernelIncrement_finite_bound {N : ℕ} (hN : 1 ≤ N)
    {alpha beta : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hb : 0 ≤ beta) (hab : alpha + beta < 1) :
    0 < traceWeightedIncrementCoefficient N alpha beta ∧
      ∀ h : Space N, Integrable (weightedRieszKernelIncrement N alpha beta h) (lebesgue N) ∧
        (∫ x, weightedRieszKernelIncrement N alpha beta h x ∂lebesgue N) ≤
          traceWeightedIncrementCoefficient N alpha beta * ‖h‖ ^ (alpha + beta) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hc := traceWeightedIncrementCoefficient_pos ha haN (beta := beta)
  refine ⟨hc, fun h => ?_⟩
  by_cases hh : h = 0
  · subst h
    have hfun : weightedRieszKernelIncrement N alpha beta (0 : Space N) = fun _ => 0 := by
      funext x
      simp [weightedRieszKernelIncrement, rieszKernelIncrement]
    rw [hfun]
    refine ⟨integrable_zero _ _ _, ?_⟩
    simp [Real.zero_rpow (show alpha + beta ≠ 0 by linarith)]
  · let t : ℝ := ‖h‖
    have ht : 0 < t := norm_pos_iff.mpr hh
    let theta : Space N := t⁻¹ • h
    have htheta : ‖theta‖ = 1 := by
      dsimp [theta]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
      exact inv_mul_cancel₀ ht.ne'
    have hhscale : t • theta = h := by simp [theta, smul_smul, ht.ne']
    obtain ⟨hu, hbound⟩ := weightedRieszKernelIncrement_unit_bound hN ha haN hb hab theta htheta
    have hscale : weightedRieszKernelIncrement N alpha beta h =
        fun x => t ^ (alpha - (N : ℝ) + beta) *
          weightedRieszKernelIncrement N alpha beta theta (t⁻¹ • x) := by
      funext x
      have hs := weightedRieszKernelIncrement_smul alpha beta ht theta (t⁻¹ • x)
      rw [hhscale, smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at hs
      exact hs
    have hI : Integrable (weightedRieszKernelIncrement N alpha beta h) (lebesgue N) := by
      rw [hscale]
      exact (hu.comp_smul (inv_ne_zero ht.ne')).const_mul _
    have hi : (∫ x, weightedRieszKernelIncrement N alpha beta h x ∂lebesgue N) =
        t ^ (alpha + beta) * (∫ x, weightedRieszKernelIncrement N alpha beta theta x ∂lebesgue N) := by
      rw [hscale, integral_const_mul,
        integral_comp_inv_smul_of_nonneg (lebesgue N)
          (weightedRieszKernelIncrement N alpha beta theta) ht.le,
        finrank_euclideanSpace_fin, smul_eq_mul]
      rw [← mul_assoc, ← Real.rpow_natCast t N, ← Real.rpow_add ht,
        show alpha - (N : ℝ) + beta + (N : ℝ) = alpha + beta by ring]
    refine ⟨hI, ?_⟩
    rw [hi]
    exact (mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg ht.le _)).trans_eq
      (mul_comm _ _)

end TfcTf000.P2Fractional
end

noncomputable section
open Set

namespace TfcTf000.P2Fractional

open RadialBoundary

private theorem nonnegative_rpow_modulus {B p a b : ℝ} (hp : 1 ≤ p)
    (ha : a ∈ Icc 0 B) (hb : b ∈ Icc 0 B) :
    ‖b ^ p - a ^ p‖ ≤ (p * B ^ (p - 1)) * ‖b - a‖ := by
  have hd : ∀ t ∈ Icc 0 B, HasDerivWithinAt (fun r : ℝ => r ^ p)
      (p * t ^ (p - 1)) (Icc 0 B) t := by
    intro t ht
    exact (Real.hasDerivAt_rpow_const (Or.inr hp)).hasDerivWithinAt
  have hbound : ∀ t ∈ Icc 0 B, ‖p * t ^ (p - 1)‖ ≤ p * B ^ (p - 1) := by
    intro t ht
    rw [norm_mul, Real.norm_of_nonneg (by linarith : 0 ≤ p),
      Real.norm_of_nonneg (Real.rpow_nonneg ht.1 _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 (by linarith))
      (by linarith)
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound
    (convex_Icc 0 B) ha hb

theorem ground_plasmaDensity_modulus_bound {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y : Space params.N,
      ‖plasmaDensity (params := params) w x - plasmaDensity (params := params) w y‖ ≤
        L * ‖potential params u x - potential params u y‖ := by
  let p : ℝ := plasmaExponent params.q
  let B : ℝ := potential params u 0 + 1
  have hp1 : 1 < p := hp.exponent_gt_one
  have hV0 : 0 < potential params u 0 := hu.isSolution.potential_pos hp.isAdmissible 0
  have hB : 0 < B := by dsimp [B]; linarith
  let L : ℝ := p * B ^ (p - 1)
  have hL : 0 < L := mul_pos (by linarith) (Real.rpow_pos_of_pos hB _)
  refine ⟨L, hL, fun x y => ?_⟩
  have hVx : potential params u x ≤ potential params u 0 :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
      ground_potential_bound_by_center w hu x)
  have hVy : potential params u y ≤ potential params u 0 :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
      ground_potential_bound_by_center w hu y)
  have hx : max (potential params u x - 1) 0 ∈ Icc (0 : ℝ) B :=
    ⟨le_max_right _ _, max_le (by dsimp [B]; linarith) hB.le⟩
  have hy : max (potential params u y - 1) 0 ∈ Icc (0 : ℝ) B :=
    ⟨le_max_right _ _, max_le (by dsimp [B]; linarith) hB.le⟩
  have hmax : ‖max (potential params u x - 1) 0 - max (potential params u y - 1) 0‖ ≤
      ‖potential params u x - potential params u y‖ := by
    have h := abs_max_sub_max_le_abs (potential params u x - 1) (potential params u y - 1) 0
    rw [show (potential params u x - 1) - (potential params u y - 1) =
      potential params u x - potential params u y by ring] at h
    simpa only [Real.norm_eq_abs] using h
  rw [plasmaDensity_eq_positivePart w hu hp.p_eq_two x,
    plasmaDensity_eq_positivePart w hu hp.p_eq_two y]
  exact (nonnegative_rpow_modulus hp1.le hy hx).trans
    (mul_le_mul_of_nonneg_left hmax hL.le)

end TfcTf000.P2Fractional
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def HasUniformPowerModulus {N : ℕ} (f : Profile N) (beta : ℝ) : Prop :=
  ∃ H : ℝ, 0 ≤ H ∧ ∀ x y : Space N, ‖f x - f y‖ ≤ H * ‖x - y‖ ^ beta

private theorem uniformPowerModulus_zero_of_bounded {N : ℕ} {f : Profile N} {K : ℝ}
    (hK : 0 ≤ K) (hbound : ∀ x, ‖f x‖ ≤ K) : HasUniformPowerModulus f 0 := by
  refine ⟨2 * K, by linarith, fun x y => ?_⟩
  simp only [Real.rpow_zero, mul_one]
  exact (norm_sub_le (f x) (f y)).trans (by linarith [hbound x, hbound y])

private theorem uniformPowerModulus_downgrade {N : ℕ} {f : Profile N}
    {beta gamma K : ℝ} (hf : HasUniformPowerModulus f gamma) (hK : 0 ≤ K)
    (hbound : ∀ x, ‖f x‖ ≤ K) (hb : 0 ≤ beta) (hbg : beta ≤ gamma) :
    HasUniformPowerModulus f beta := by
  obtain ⟨H, hH, hh⟩ := hf
  refine ⟨H + 2 * K, by linarith, fun x y => ?_⟩
  by_cases hr : ‖x - y‖ ≤ 1
  · calc
      _ ≤ H * ‖x - y‖ ^ gamma := hh x y
      _ ≤ H * ‖x - y‖ ^ beta := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hr hb hbg) hH
      _ ≤ (H + 2 * K) * ‖x - y‖ ^ beta := mul_le_mul_of_nonneg_right
        (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
  · have hr1 : 1 ≤ ‖x - y‖ := (lt_of_not_ge hr).le
    calc
      _ ≤ 2 * K := (norm_sub_le (f x) (f y)).trans (by linarith [hbound x, hbound y])
      _ ≤ (2 * K) * ‖x - y‖ ^ beta := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.one_le_rpow hr1 hb) (by linarith : 0 ≤ 2 * K)
      _ ≤ (H + 2 * K) * ‖x - y‖ ^ beta := mul_le_mul_of_nonneg_right
        (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)

theorem ground_potential_holder_gain {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    {beta : ℝ} (hb : 0 ≤ beta) (hab : params.alpha + beta < 1)
    (hdensity : HasUniformPowerModulus (plasmaDensity (params := params) w) beta) :
    HasUniformPowerModulus (potential params u) (params.alpha + beta) := by
  obtain ⟨H, hH, hmod⟩ := hdensity
  have ha1 : params.alpha < 1 := by linarith
  have hweighted := weightedRieszKernelIncrement_finite_bound
    (Nat.succ_le_iff.mpr hu.isAdmissible.N_pos) hu.isAdmissible.alpha_pos
    hu.isAdmissible.alpha_lt_N hb hab
  let C : ℝ := traceWeightedIncrementCoefficient params.N params.alpha beta
  refine ⟨H * C, mul_nonneg hH hweighted.1.le, fun x y => ?_⟩
  have hc := ground_potential_increment_finite_identity w hu hp2 ha1 y (x - y)
  have hw := hweighted.2 (x - y)
  let F : Space params.N → ℝ := fun z => rieszKernelIncrement params.N params.alpha (x - y) z *
    (plasmaDensity (params := params) w (y - z) - plasmaDensity (params := params) w y)
  have hF : Integrable F (lebesgue params.N) := hc.1
  have hval : potential params u x - potential params u y =
      ∫ z, F z ∂lebesgue params.N := by
    have hv := hc.2
    rw [show y + (x - y) = x by abel] at hv
    exact hv
  have hbound : ∀ z, ‖F z‖ ≤ H * weightedRieszKernelIncrement params.N params.alpha beta (x - y) z := by
    intro z
    have hm := hmod (y - z) y
    rw [show (y - z) - y = -z by abel, norm_neg] at hm
    change ‖rieszKernelIncrement params.N params.alpha (x - y) z *
      (plasmaDensity (params := params) w (y - z) - plasmaDensity (params := params) w y)‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ ‖rieszKernelIncrement params.N params.alpha (x - y) z‖ * (H * ‖z‖ ^ beta) :=
        mul_le_mul_of_nonneg_left hm (norm_nonneg _)
      _ = _ := by unfold weightedRieszKernelIncrement; ring
  have hG : Integrable (fun z => H * weightedRieszKernelIncrement params.N params.alpha beta (x - y) z)
      (lebesgue params.N) := hw.1.const_mul H
  calc
    _ = ‖∫ z, F z ∂lebesgue params.N‖ := by rw [hval]
    _ ≤ ∫ z, ‖F z‖ ∂lebesgue params.N := norm_integral_le_integral_norm F
    _ ≤ ∫ z, H * weightedRieszKernelIncrement params.N params.alpha beta (x - y) z
        ∂lebesgue params.N := integral_mono hF.norm hG hbound
    _ = H * (∫ z, weightedRieszKernelIncrement params.N params.alpha beta (x - y) z
        ∂lebesgue params.N) := integral_const_mul H _
    _ ≤ H * (C * ‖x - y‖ ^ (params.alpha + beta)) := mul_le_mul_of_nonneg_left hw.2 hH
    _ = _ := by ring

theorem ground_plasmaDensity_holder_of_potential_holder {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) {beta : ℝ}
    (hV : HasUniformPowerModulus (potential params u) beta) :
    HasUniformPowerModulus (plasmaDensity (params := params) w) beta := by
  obtain ⟨H, hH, hmod⟩ := hV
  obtain ⟨L, hL, hnonlin⟩ := ground_plasmaDensity_modulus_bound hp w hu
  refine ⟨L * H, mul_nonneg hL.le hH, fun x y => ?_⟩
  calc
    _ ≤ L * ‖potential params u x - potential params u y‖ := hnonlin x y
    _ ≤ L * (H * ‖x - y‖ ^ beta) := mul_le_mul_of_nonneg_left (hmod x y) hL.le
    _ = _ := by ring

theorem ground_plasmaDensity_holder_above_threshold {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : params.alpha < 1) :
    ∃ beta : ℝ, 1 - params.alpha < beta ∧ beta < 1 ∧
      HasUniformPowerModulus (plasmaDensity (params := params) w) beta := by
  have ha : 0 < params.alpha := hp.isAdmissible.alpha_pos
  let epsilon : ℝ := params.alpha / 2
  have hepsilon : 0 < epsilon := by dsimp [epsilon]; linarith
  obtain ⟨K, hK, hbound⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  have hzero : HasUniformPowerModulus (plasmaDensity (params := params) w) 0 :=
    uniformPowerModulus_zero_of_bounded hK hbound
  have hiter : ∀ n : ℕ, (n : ℝ) * epsilon < 1 - params.alpha →
      HasUniformPowerModulus (plasmaDensity (params := params) w) ((n : ℝ) * epsilon) := by
    intro n
    induction n with
    | zero =>
      intro hn
      simpa only [Nat.cast_zero, zero_mul] using hzero
    | succ n ih =>
      intro hn
      have hnprev : (n : ℝ) * epsilon < 1 - params.alpha := by
        rw [Nat.cast_succ, add_mul, one_mul] at hn
        linarith
      have hn0 : 0 ≤ (n : ℝ) * epsilon := mul_nonneg (Nat.cast_nonneg _) hepsilon.le
      have hg := ground_potential_holder_gain w hu hp.p_eq_two hn0
        (by linarith : params.alpha + (n : ℝ) * epsilon < 1) (ih hnprev)
      have hd := ground_plasmaDensity_holder_of_potential_holder hp w hu hg
      apply uniformPowerModulus_downgrade hd hK hbound
        (mul_nonneg (Nat.cast_nonneg _) hepsilon.le)
      rw [Nat.cast_succ, add_mul, one_mul]
      have he : epsilon = params.alpha / 2 := rfl
      linarith
  have hcover : ∃ n : ℕ, 1 - params.alpha ≤ (n : ℝ) * epsilon := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 - params.alpha) / epsilon)
    exact ⟨n, ((div_lt_iff₀ hepsilon).mp hn).le⟩
  have hnotzero : ¬(1 - params.alpha ≤ ((0 : ℕ) : ℝ) * epsilon) := by
    simpa only [Nat.cast_zero, zero_mul] using not_le.mpr (sub_pos.mpr ha1)
  obtain ⟨n, hn, hnstep⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hnotzero hcover
  have hnlt : (n : ℝ) * epsilon < 1 - params.alpha := lt_of_not_ge hn
  have hn0 : 0 ≤ (n : ℝ) * epsilon := mul_nonneg (Nat.cast_nonneg _) hepsilon.le
  have hg := ground_potential_holder_gain w hu hp.p_eq_two hn0
    (by linarith : params.alpha + (n : ℝ) * epsilon < 1) (hiter n hnlt)
  have hd := ground_plasmaDensity_holder_of_potential_holder hp w hu hg
  refine ⟨(n : ℝ) * epsilon + params.alpha, ?_, by linarith, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hnstep
    have he : epsilon = params.alpha / 2 := rfl
    linarith
  · rw [add_comm params.alpha ((n : ℝ) * epsilon)] at hd
    exact hd

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

def localizedTraceGradient (N : ℕ) (alpha : ℝ) (rho : Profile N) (x : Space N) :
    Space N →L[ℝ] ℝ :=
  (∫ z in Metric.ball (0 : Space N) 1,
    (rho (x - z) - rho x) • rieszTraceGradient N alpha z ∂lebesgue N) +
  ∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
    rho (x - z) • rieszTraceGradient N alpha z ∂lebesgue N

def localizedHeightGradient (N : ℕ) (alpha : ℝ) (rho : Profile N) (y : ℝ) (x : Space N) :
    Space N →L[ℝ] ℝ :=
  (∫ z in Metric.ball (0 : Space N) 1,
    (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) +
  ∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
    rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N

theorem rieszExtension_localized_hasFDerivAt {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun z : Space N =>
      (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y)
        (Metric.ball 0 1) (lebesgue N) ∧
    HasFDerivAt (fun v : Space N => rieszExtension alpha rho v y)
      (localizedHeightGradient N alpha rho y x) x := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hraw := extendedRieszSpatialGradient_row_integrable ha haN hrho x hy
  have hf : Integrable (fun z : Space N => rho (x - z) • extendedRieszSpatialGradient N alpha z y)
      (lebesgue N) := by
    apply (hraw.comp_sub_left x).congr
    exact Eventually.of_forall fun z => by
      dsimp only
      rw [show x - (x - z) = z by abel]
  have hG := extendedRieszSpatialGradient_finite_ball_cancellation N alpha hy 1
  have hconst : IntegrableOn (fun z : Space N => rho x • extendedRieszSpatialGradient N alpha z y)
      (Metric.ball 0 1) (lebesgue N) := MeasureTheory.Integrable.fun_smul (rho x) hG.1
  have hcancel : IntegrableOn (fun z : Space N =>
      (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y)
        (Metric.ball 0 1) (lebesgue N) := by
    apply (hf.integrableOn.sub hconst).congr
    exact Eventually.of_forall fun z => by
      dsimp only [Pi.sub_apply]
      exact (sub_smul (rho (x - z)) (rho x) (extendedRieszSpatialGradient N alpha z y)).symm
  have htransform : (∫ z, rho z • extendedRieszSpatialGradient N alpha (x - z) y ∂lebesgue N) =
      ∫ z, rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N := by
    calc
      _ = ∫ z, rho (x - z) • extendedRieszSpatialGradient N alpha (x - (x - z)) y ∂lebesgue N :=
        (integral_sub_left_eq_self
          (fun z : Space N => rho z • extendedRieszSpatialGradient N alpha (x - z) y)
          (lebesgue N) x).symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun z => by
        dsimp only
        rw [show x - (x - z) = z by abel])
  have hnear : (∫ z in Metric.ball (0 : Space N) 1,
      (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) =
      ∫ z in Metric.ball (0 : Space N) 1,
        rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N := by
    calc
      _ = ∫ z in Metric.ball (0 : Space N) 1,
          (rho (x - z) • extendedRieszSpatialGradient N alpha z y -
            rho x • extendedRieszSpatialGradient N alpha z y) ∂lebesgue N :=
        integral_congr_ae (Eventually.of_forall fun z => sub_smul _ _ _)
      _ = (∫ z in Metric.ball (0 : Space N) 1,
          rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) -
          ∫ z in Metric.ball (0 : Space N) 1,
            rho x • extendedRieszSpatialGradient N alpha z y ∂lebesgue N :=
        integral_sub hf.integrableOn hconst
      _ = _ := by rw [integral_smul, hG.2, smul_zero, sub_zero]
  have he : localizedHeightGradient N alpha rho y x =
      ∫ z, rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N := by
    unfold localizedHeightGradient
    rw [hnear]
    exact integral_add_compl measurableSet_ball hf
  exact ⟨hcancel, (rieszExtension_hasFDerivAt_spatial ha haN hrho x hy).congr_fderiv
    (htransform.trans he.symm)⟩

theorem localizedHeightGradient_error_bound {N : ℕ} (hN : 1 ≤ N) {alpha beta H : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hb0 : 0 < beta) (hb : 1 - alpha < beta) (hb1 : beta < 1)
    {rho : Profile N} (hc : Continuous rho) (hrho : Integrable rho (lebesgue N))
    (hH : 0 ≤ H) (hmod : ∀ a b, ‖rho a - rho b‖ ≤ H * ‖a - b‖ ^ beta)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖localizedHeightGradient N alpha rho y x - localizedTraceGradient N alpha rho x‖ ≤
      (∫ z, traceGradientNearError N alpha beta H y z ∂lebesgue N) +
        (traceGradientFarErrorCoefficient N alpha * y ^ 2) *
          (∫ z, ‖rho z‖ ∂lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have htnear := traceGradient_near_cancelled_integrable hN ha haN hb0 hb hb1 hc hH hmod x
  have hhnear := (rieszExtension_localized_hasFDerivAt ha haN hrho x hy).1
  have hnear : ‖(∫ z in Metric.ball (0 : Space N) 1,
      (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) -
      ∫ z in Metric.ball (0 : Space N) 1,
        (rho (x - z) - rho x) • rieszTraceGradient N alpha z ∂lebesgue N‖ ≤
      ∫ z, traceGradientNearError N alpha beta H y z ∂lebesgue N := by
    rw [← integral_sub hhnear htnear, ← integral_indicator measurableSet_ball]
    apply norm_integral_le_of_norm_le
      (traceGradientNearError_integrable hN ha haN hb0 hb hb1 hH hy)
    exact Eventually.of_forall fun z => by
      by_cases hz : z ∈ Metric.ball (0 : Space N) 1
      · simp only [traceGradientNearError, indicator_of_mem hz, Pi.sub_apply]
        have hs : (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y -
            (rho (x - z) - rho x) • rieszTraceGradient N alpha z =
            (rho (x - z) - rho x) •
              (extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z) := by
          ext v
          simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul]
          ring
        rw [hs, norm_smul]
        have hm := hmod (x - z) x
        rw [show (x - z) - x = -z by abel, norm_neg] at hm
        calc
          _ ≤ (H * ‖z‖ ^ beta) *
              ‖extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z‖ :=
            mul_le_mul_of_nonneg_right hm (norm_nonneg _)
          _ = _ := by ring
      · simp only [traceGradientNearError, indicator_of_notMem hz, norm_zero, le_refl]
  have hraw := extendedRieszSpatialGradient_row_integrable ha haN hrho x hy
  have hhfar : IntegrableOn (fun z : Space N => rho (x - z) • extendedRieszSpatialGradient N alpha z y)
      (Metric.ball 0 1)ᶜ (lebesgue N) := by
    have hh : Integrable (fun z : Space N => rho (x - z) • extendedRieszSpatialGradient N alpha z y)
        (lebesgue N) := by
      apply (hraw.comp_sub_left x).congr
      exact Eventually.of_forall fun z => by
        dsimp only
        rw [show x - (x - z) = z by abel]
    exact hh.integrableOn
  have htfar := traceGradient_far_row_integrable ha haN hrho x
  have hefar : ((∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
      rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) -
      ∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
        rho (x - z) • rieszTraceGradient N alpha z ∂lebesgue N) =
      ∫ z in (Metric.ball (0 : Space N) 1)ᶜ, rho (x - z) •
        (extendedRieszSpatialGradient N alpha z y - rieszTraceGradient N alpha z) ∂lebesgue N := by
    rw [← integral_sub hhfar htfar]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      dsimp only [Pi.sub_apply]
      ext v
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul]
      ring
  have hfar := (farHeightGradient_trace_error_bound ha haN hrho x hy).2
  unfold localizedHeightGradient localizedTraceGradient
  calc
    _ = ‖((∫ z in Metric.ball (0 : Space N) 1,
          (rho (x - z) - rho x) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) -
          ∫ z in Metric.ball (0 : Space N) 1,
            (rho (x - z) - rho x) • rieszTraceGradient N alpha z ∂lebesgue N) +
        ((∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
          rho (x - z) • extendedRieszSpatialGradient N alpha z y ∂lebesgue N) -
          ∫ z in (Metric.ball (0 : Space N) 1)ᶜ,
            rho (x - z) • rieszTraceGradient N alpha z ∂lebesgue N)‖ := by
      congr 1
      abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hnear (by rw [hefar]; exact hfar))

theorem localizedHeightGradient_tendstoUniformly {N : ℕ} (hN : 1 ≤ N) {alpha beta : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hb0 : 0 < beta) (hb : 1 - alpha < beta) (hb1 : beta < 1) {rho : Profile N}
    (hc : Continuous rho) (hrho : Integrable rho (lebesgue N))
    (hmod : HasUniformPowerModulus rho beta) :
    TendstoUniformly (localizedHeightGradient N alpha rho) (localizedTraceGradient N alpha rho)
      (𝓝[>] 0) := by
  obtain ⟨H, hH, hm⟩ := hmod
  have hnear := traceGradientNearError_integral_tendsto_zero hN ha haN hb0 hb hb1 hH
  have hcont : Continuous (fun y : ℝ =>
      (traceGradientFarErrorCoefficient N alpha * y ^ 2) *
        (∫ z, ‖rho z‖ ∂lebesgue N)) :=
    (continuous_const.mul (continuous_id.pow 2)).mul continuous_const
  have hfar : Tendsto (fun y : ℝ => (traceGradientFarErrorCoefficient N alpha * y ^ 2) *
      (∫ z, ‖rho z‖ ∂lebesgue N)) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa only [zero_pow two_ne_zero, mul_zero, zero_mul] using
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have htotal : Tendsto (fun y : ℝ =>
      (∫ z, traceGradientNearError N alpha beta H y z ∂lebesgue N) +
        (traceGradientFarErrorCoefficient N alpha * y ^ 2) *
          (∫ z, ‖rho z‖ ∂lebesgue N)) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa only [zero_add] using hnear.add hfar
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  rw [Metric.tendstoUniformly_iff]
  intro epsilon hepsilon
  have hsmall := htotal.eventually (gt_mem_nhds hepsilon)
  filter_upwards [hpos, hsmall] with y hy hsmall
  intro x
  rw [dist_eq_norm, norm_sub_rev]
  exact (localizedHeightGradient_error_bound hN ha haN hb0 hb hb1 hc hrho hH hm x hy).trans_lt hsmall

end TfcTf000.P2Fractional
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

def traceBoundedIncrementCoefficient (N : ℕ) (alpha gamma R : ℝ) : ℝ :=
  rieszConstant N alpha / rieszConstant N gamma *
    ((alpha - (N : ℝ)) / (gamma - (N : ℝ))) *
      (R ^ (gamma - (N : ℝ))) ^
        ((alpha - (N : ℝ)) / (gamma - (N : ℝ)) - 1)

private theorem rpow_increment_le_lower_power {a p R r s : ℝ}
    (hp : p < 0) (ha : a < 0) (hpa : p < a) (hR : 0 < R)
    (hr : 0 < r) (hs : 0 < s) (hrR : r ≤ R) (hsR : s ≤ R) :
    ‖s ^ a - r ^ a‖ ≤
      ((a / p) * (R ^ p) ^ (a / p - 1)) * ‖s ^ p - r ^ p‖ := by
  let d : ℝ := a / p
  let b : ℝ := R ^ p
  have hd : 0 < d := div_pos_of_neg_of_neg ha hp
  have he : d * p = a := div_mul_cancel₀ _ hp.ne
  have hd1 : d < 1 := by nlinarith
  have hb : 0 < b := Real.rpow_pos_of_pos hR _
  have hrd : b ≤ r ^ p := Real.rpow_le_rpow_of_nonpos hr hrR hp.le
  have hsd : b ≤ s ^ p := Real.rpow_le_rpow_of_nonpos hs hsR hp.le
  have hD : ∀ t ∈ Ici b, HasDerivWithinAt (fun z : ℝ => z ^ d)
      (d * t ^ (d - 1)) (Ici b) t := by
    intro t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl (hb.trans_le ht).ne')).hasDerivWithinAt
  have hB : ∀ t ∈ Ici b, ‖d * t ^ (d - 1)‖ ≤ d * b ^ (d - 1) := by
    intro t ht
    rw [norm_mul, Real.norm_of_nonneg hd.le,
      Real.norm_of_nonneg (Real.rpow_nonneg (hb.le.trans ht) _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hb ht (by linarith)) hd.le
  have hM := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hB
    (convex_Ici b) hrd hsd
  have hpd : p * d = a := (mul_comm p d).trans he
  have hrpow : (r ^ p) ^ d = r ^ a := by
    rw [← Real.rpow_mul hr.le, hpd]
  have hspow : (s ^ p) ^ d = s ^ a := by
    rw [← Real.rpow_mul hs.le, hpd]
  simpa only [hrpow, hspow, d, b] using hM

theorem traceBoundedIncrementCoefficient_pos {N : ℕ} {alpha gamma R : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hg : 0 < gamma) (hgN : gamma < (N : ℝ)) (hR : 0 < R) :
    0 < traceBoundedIncrementCoefficient N alpha gamma R := by
  unfold traceBoundedIncrementCoefficient
  exact mul_pos
    (mul_pos (div_pos (rieszConstant_pos ha haN) (rieszConstant_pos hg hgN))
      (div_pos_of_neg_of_neg (by linarith) (by linarith)))
    (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hR _) _)

theorem rieszKernelIncrement_bounded_by_lower_exponent {N : ℕ} {alpha gamma R : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hg : 0 < gamma) (hga : gamma < alpha) (hR : 0 < R)
    {h z : Space N} (hz : z ≠ 0) (hzh : z + h ≠ 0)
    (hzR : ‖z‖ ≤ R) (hzhR : ‖z + h‖ ≤ R) :
    ‖rieszKernelIncrement N alpha h z‖ ≤
      traceBoundedIncrementCoefficient N alpha gamma R *
        ‖rieszKernelIncrement N gamma h z‖ := by
  have hgN : gamma < (N : ℝ) := hga.trans haN
  have hcA := rieszConstant_pos ha haN
  have hcG := rieszConstant_pos hg hgN
  have hM := rpow_increment_le_lower_power
    (show gamma - (N : ℝ) < 0 by linarith)
    (show alpha - (N : ℝ) < 0 by linarith)
    (show gamma - (N : ℝ) < alpha - (N : ℝ) by linarith)
    hR (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hzh) hzR hzhR
  have hA : ‖rieszKernelIncrement N alpha h z‖ = rieszConstant N alpha *
      ‖‖z + h‖ ^ (alpha - (N : ℝ)) - ‖z‖ ^ (alpha - (N : ℝ))‖ := by
    unfold rieszKernelIncrement
    rw [rieszKernel_eq_of_ne_zero N alpha hzh, rieszKernel_eq_of_ne_zero N alpha hz,
      ← mul_sub, norm_mul, Real.norm_of_nonneg hcA.le]
  have hG : ‖rieszKernelIncrement N gamma h z‖ = rieszConstant N gamma *
      ‖‖z + h‖ ^ (gamma - (N : ℝ)) - ‖z‖ ^ (gamma - (N : ℝ))‖ := by
    unfold rieszKernelIncrement
    rw [rieszKernel_eq_of_ne_zero N gamma hzh, rieszKernel_eq_of_ne_zero N gamma hz,
      ← mul_sub, norm_mul, Real.norm_of_nonneg hcG.le]
  rw [hA, hG]
  calc
    _ ≤ rieszConstant N alpha *
        (((alpha - (N : ℝ)) / (gamma - (N : ℝ)) *
          (R ^ (gamma - (N : ℝ))) ^
            ((alpha - (N : ℝ)) / (gamma - (N : ℝ)) - 1)) *
          ‖‖z + h‖ ^ (gamma - (N : ℝ)) - ‖z‖ ^ (gamma - (N : ℝ))‖) :=
      mul_le_mul_of_nonneg_left hM hcA.le
    _ = _ := by
      unfold traceBoundedIncrementCoefficient
      field_simp [hcG.ne']
      <;> ring

end TfcTf000.P2Fractional
end

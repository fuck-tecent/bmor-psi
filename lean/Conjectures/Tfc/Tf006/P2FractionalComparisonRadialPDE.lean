import Conjectures.Tfc.Tf006.P2FractionalRadialPDE
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# The literal center-matched comparison satisfies the actual radial PDE

F044 / TF006, original consumer Sections5-6 and CGHMV Section3.
True positive-height original C2 and actual finite height derivative rows
pay the literal first/second comparison derivatives. Scalar dilation of the
proved radial PDE then retains the complete (N-1)/r dimension coefficient.
The constant tail remains in the function, with zero genuine derivatives.
No comparison PDE or comparison differentiability is a theorem premise.
-/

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

/-- Actual comparison ray C2 at every positive height; no trace C2 is claimed. -/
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

/-- The actual first-height derivative is transported on a true positive neighborhood. -/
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

/-- Every original pair's literal comparison satisfies the complete radial PDE. -/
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

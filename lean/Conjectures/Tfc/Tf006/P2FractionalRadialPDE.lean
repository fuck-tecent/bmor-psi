import Conjectures.Tfc.Tf006.P2FractionalSpatialC2
import Conjectures.Tfc.Tf006.P2FractionalExtensionPDE
import Conjectures.Tfc.Tf006.NewtonHarmonic
import Conjectures.Tfc.Tf006.NewtonAngular
import Conjectures.Tfc.Tf006.NewtonShellHarmonic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Genuine original radial extension PDE with the complete dimension factor

F044 / TF006, original consumer Sections 5-6 and CGHMV Section3.
The private generic norm/radial gradient/Hessian/Laplacian chain below is
verbatim reuse from frozen NewtonRadialHarmonic, with namespace access only.
Its generic hypotheses have no Newton exponent or N>=3 restriction.
The actual fractional consumers supply paid C2 and true cylindrical symmetry;
the literal PDE therefore retains (N-1)/r, including its zero N=1 value.
No original radiality, C2 or weighted PDE is a new premise.
-/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

open TfcTf000.NewtonRepresentation TfcTf000.NewtonHarmonic TfcTf000.NewtonAngular TfcTf000.NewtonShellHarmonic

-- BEGIN EXACT FROZEN GENERIC PRIVATE ACCESS ADAPTATION.
-- Source: TFC/NewtonRadialHarmonic.lean; the delivery binds all six headers,
-- complete bodies, source context and the byte-exact normalized fragment.
private def radialGradient (N : ℕ) (w : ℝ → ℝ) (x : Space N) : Space N →L[ℝ] ℝ :=
  deriv w ‖x‖ • normPowerGradient N 1 x

private def radialHessian (N : ℕ) (w : ℝ → ℝ) (x : Space N) :
    Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
  deriv w ‖x‖ • normPowerHessian N 1 x +
    (deriv (deriv w) ‖x‖ • normPowerGradient N 1 x).smulRight (normPowerGradient N 1 x)

private theorem norm_hasFDerivAt {N : ℕ} {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space N => ‖y‖) (normPowerGradient N 1 x) x := by
  simpa only [Real.rpow_one] using (normPower_hasFDerivAt (p := 1) hx)

private theorem radial_hasFDerivAt {N : ℕ} {w : ℝ → ℝ} {x : Space N}
    (hx : x ≠ 0) (hw : DifferentiableAt ℝ w ‖x‖) :
    HasFDerivAt (fun y : Space N => w ‖y‖) (radialGradient N w x) x := by
  simpa only [Function.comp_def, radialGradient] using
    (hw.hasDerivAt.comp_hasFDerivAt x (norm_hasFDerivAt hx))

/-- The second derivative belongs to the actual fderiv of the radial function. -/
private theorem radial_fderiv_hasFDerivAt {N : ℕ} {w : ℝ → ℝ} {x : Space N}
    (hx : x ≠ 0) (hw : ContDiffAt ℝ 2 w ‖x‖) :
    HasFDerivAt (fderiv ℝ (fun y : Space N => w ‖y‖)) (radialHessian N w x) x := by
  have hwd : ContDiffAt ℝ 1 (deriv w) ‖x‖ := hw.derivWithin (by norm_num)
  have ha : HasFDerivAt (fun y : Space N => deriv w ‖y‖)
      (deriv (deriv w) ‖x‖ • normPowerGradient N 1 x) x := by
    simpa only [Function.comp_def] using
      (hwd.differentiableAt one_ne_zero).hasDerivAt.comp_hasFDerivAt x (norm_hasFDerivAt hx)
  have h := ha.smul (normPowerGradient_hasFDerivAt (p := 1) hx)
  change HasFDerivAt (radialGradient N w) (radialHessian N w x) x at h
  apply h.congr_of_eventuallyEq
  have hne : ∀ᶠ y : Space N in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hx
  have hnormcont : ContinuousAt (fun y : Space N => ‖y‖) x := continuous_norm.continuousAt
  have hwnear : ∀ᶠ y : Space N in 𝓝 x, ContDiffAt ℝ 2 w ‖y‖ :=
    hnormcont.eventually (hw.eventually (by simp))
  filter_upwards [hne, hwnear] with y hy hwy
  exact (radial_hasFDerivAt hy (hwy.differentiableAt two_ne_zero)).fderiv

/-- Scalar chain rule and the genuine norm Hessian pay the radial Laplacian. -/
private theorem radial_laplacian {N : ℕ} {w : ℝ → ℝ} {x : Space N}
    (hx : x ≠ 0) (hw : ContDiffAt ℝ 2 w ‖x‖) :
    Δ (fun y : Space N => w ‖y‖) x =
      deriv (deriv w) ‖x‖ + ((N : ℝ) - 1) / ‖x‖ * deriv w ‖x‖ := by
  classical
  let b : OrthonormalBasis (Fin N) ℝ (Space N) := EuclideanSpace.basisFun (Fin N) ℝ
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hG : ∀ v : Space N, normPowerGradient N 1 x v = ‖x‖⁻¹ * ⟪x, v⟫ := by
    intro v
    change (1 * ‖x‖ ^ ((1 : ℝ) - 2)) * ⟪x, v⟫ = _
    simp only [one_mul, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  have htraceG : (∑ i : Fin N, (normPowerGradient N 1 x (b i)) ^ 2) = (1 : ℝ) := by
    simp only [hG, mul_pow]
    rw [← Finset.mul_sum, b.sum_sq_inner_left, ← mul_pow, inv_mul_cancel₀ hnorm]
    norm_num
  have htraceH : (∑ i : Fin N, normPowerHessian N 1 x (b i) (b i)) =
      ((N : ℝ) - 1) * ‖x‖⁻¹ := by
    have h := laplacian_normPower (p := 1) hx
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b] at h
    simp only [iteratedFDeriv_two_apply, (normPower_fderiv_hasFDerivAt (p := 1) hx).fderiv,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    simpa only [one_mul, show (1 : ℝ) + (N : ℝ) - 2 = (N : ℝ) - 1 by ring,
      show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one] using h
  have hdiag : ∀ i : Fin N, radialHessian N w x (b i) (b i) =
      deriv w ‖x‖ * normPowerHessian N 1 x (b i) (b i) +
        deriv (deriv w) ‖x‖ * (normPowerGradient N 1 x (b i)) ^ 2 := by
    intro i
    simp only [radialHessian, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, (radial_fderiv_hasFDerivAt hx hw).fderiv,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hdiag]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htraceH, htraceG]
  simp only [div_eq_mul_inv, mul_one]
  ring

-- END EXACT FROZEN GENERIC PRIVATE ACCESS ADAPTATION.

/-- Public access to the existing generic identity, with unchanged assumptions. -/
theorem radial_laplacian_of_c2 {N : ℕ} {w : ℝ → ℝ} {x : Space N}
    (hx : x ≠ 0) (hw : ContDiffAt ℝ 2 w ‖x‖) :
    Δ (fun y : Space N => w ‖y‖) x =
      deriv (deriv w) ‖x‖ + ((N : ℝ) - 1) / ‖x‖ * deriv w ‖x‖ :=
  radial_laplacian hx hw

private theorem laplacian_of_actual_unit_ray {N : ℕ} {F : Space N → ℝ}
    (theta : UnitSphere N) {r : ℝ} (hr : 0 < r)
    (hsym : ∀ x : Space N, F x = F (‖x‖ • theta.1))
    (hC2 : ContDiff ℝ 2 (fun t : ℝ => F (t • theta.1))) :
    Δ F (r • theta.1) =
      deriv (deriv (fun t : ℝ => F (t • theta.1))) r +
        ((N : ℝ) - 1) / r * deriv (fun t : ℝ => F (t • theta.1)) r := by
  have hn : ‖r • theta.1‖ = r := norm_positive_smul_sphere theta hr
  have hx : r • theta.1 ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hr)
  have hw : ContDiffAt ℝ 2 (fun t : ℝ => F (t • theta.1)) ‖r • theta.1‖ :=
    hC2.contDiffAt
  have heq : F = fun x : Space N => (fun t : ℝ => F (t • theta.1)) ‖x‖ :=
    funext hsym
  calc
    Δ F (r • theta.1) =
        Δ (fun x : Space N => (fun t : ℝ => F (t • theta.1)) ‖x‖) (r • theta.1) := by
      exact congrArg (fun f : Space N → ℝ => Δ f (r • theta.1)) heq
    _ = _ := by rw [radial_laplacian hx hw, hn]

/-- C2 and cylindrical symmetry belong to the actual original extension. -/
theorem ground_rieszExtension_radial_laplacian {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : RadialBoundary.WeakRadialWitness u) (hu : IsGroundState params u)
    (theta : UnitSphere params.N) {r y : ℝ} (hr : 0 < r) (hy : 0 < y) :
    Δ (fun x : Space params.N =>
      rieszExtension params.alpha (plasmaDensity (params := params) w) x y) (r • theta.1) =
      deriv (deriv (fun t : ℝ =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) (t • theta.1) y)) r +
      ((params.N : ℝ) - 1) / r * deriv (fun t : ℝ =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) (t • theta.1) y) r := by
  apply laplacian_of_actual_unit_ray theta hr
  · intro x
    apply ground_rieszExtension_same_norm hp w hu (y := y) (hy := hy)
    have htheta : ‖theta.1‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
    simp only [norm_smul, Real.norm_eq_abs, abs_norm, htheta, mul_one]
  · exact ground_rieszExtension_contDiff_ray hp w hu theta.1 hy

/-- The actual radial weighted PDE; the dimension factor is derived, not dropped. -/
theorem ground_rieszExtension_radial_weighted_PDE {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : RadialBoundary.WeakRadialWitness u) (hu : IsGroundState params u)
    (theta : UnitSphere params.N) {r y : ℝ} (hr : 0 < r) (hy : 0 < y) :
    deriv (deriv (fun t : ℝ =>
      rieszExtension params.alpha (plasmaDensity (params := params) w) (t • theta.1) y)) r +
      ((params.N : ℝ) - 1) / r * deriv (fun t : ℝ =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) (t • theta.1) y) r +
      deriv (deriv (fun t : ℝ =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) (r • theta.1) t)) y +
      (1 - params.alpha) / y * deriv (fun t : ℝ =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) (r • theta.1) t) y = 0 := by
  have h := ground_rieszExtension_weighted_PDE hp w hu (r • theta.1) hy
  rw [ground_rieszExtension_radial_laplacian hp w hu theta hr hy] at h
  exact h

end TfcTf000.P2Fractional

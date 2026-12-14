import Conjectures.Tfc.Tf026.N07NewtonAngular
import Conjectures.Tfc.Tf026.N07NewtonHarmonic
import Conjectures.Tfc.Tf026.N07NewtonShellHarmonic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The actual shell profile satisfies the radial harmonic ODE

F027, G1.1's radial classification input. Radiality is the proved invariance
of the genuine angular integral; harmonicity is its proved off-shell property.
The norm Hessian and the scalar chain rule calculate its actual Laplacian,
producing w'' + (N-1) w'/r = 0 on each positive-radius open component.
This equation is derived for the actual shell integral, not an oracle.
Its integration, constants, and the equal-radius cap remain separate steps.
-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace

namespace TfcTf000.NewtonRadialHarmonic

open TfcTf000.NewtonRepresentation TfcTf000.NewtonHarmonic TfcTf000.NewtonAngular TfcTf000.NewtonShellHarmonic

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

/-- A radial representative of the genuine angular Newton integral along any
unit direction. The unit direction is data, not a symmetry assumption. -/
def shellProfile {N : ℕ} (s : ℝ) (θ : UnitSphere N) (r : ℝ) : ℝ :=
  kernelShell N (r • θ.1) s

/-- Radiality holds everywhere from the proved actual angular invariance. -/
theorem kernelShell_eq_shellProfile {N : ℕ} (hN : 3 ≤ N) (s : ℝ)
    (θ : UnitSphere N) (x : Space N) :
    kernelShell N x s = shellProfile s θ ‖x‖ := by
  have hθ : ‖θ.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.2
  change kernelShell N x s = kernelShell N (‖x‖ • θ.1) s
  apply kernelShell_eq_of_norm_eq hN (s := s)
  simp only [norm_smul, Real.norm_eq_abs, abs_norm, hθ, mul_one]

/-- C2 scalar regularity is obtained from the actual off-shell integral. -/
theorem shellProfile_contDiffAt {N : ℕ} (hN : 3 ≤ N) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hrs : r ≠ s) (θ : UnitSphere N) :
    ContDiffAt ℝ 2 (shellProfile s θ) r := by
  have hx : ‖r • θ.1‖ ≠ s := by
    rw [norm_positive_smul_sphere θ hr]
    exact hrs
  have hspace : ContDiffAt ℝ 2 (fun x : Space N => kernelShell N x s) (r • θ.1) :=
    (kernelShell_harmonicAt hN hs hx).1
  have hline : ContDiffAt ℝ 2 (fun t : ℝ => t • θ.1) r := by
    exact (contDiffAt_id : ContDiffAt ℝ 2 (fun t : ℝ => t) r).smul_const θ.1
  have hcomp := hspace.comp r hline
  change ContDiffAt ℝ 2 (shellProfile s θ) r at hcomp
  exact hcomp

/-- G1.1's radial harmonic differential equation is derived for the actual
original Gamma angular integral on both positive-radius open components. -/
theorem shellProfile_ode {N : ℕ} (hN : 3 ≤ N) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hrs : r ≠ s) (θ : UnitSphere N) :
    deriv (deriv (shellProfile s θ)) r + ((N : ℝ) - 1) / r * deriv (shellProfile s θ) r = 0 := by
  have hn : ‖r • θ.1‖ = r := norm_positive_smul_sphere θ hr
  have hx : r • θ.1 ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hr)
  have hxsh : ‖r • θ.1‖ ≠ s := by rw [hn]; exact hrs
  have hw : ContDiffAt ℝ 2 (shellProfile s θ) ‖r • θ.1‖ := by
    rw [hn]
    exact shellProfile_contDiffAt hN hs hr hrs θ
  have heq : (fun x : Space N => kernelShell N x s) = fun x => shellProfile s θ ‖x‖ :=
    funext (kernelShell_eq_shellProfile hN s θ)
  have h := (kernelShell_harmonicAt hN hs hxsh).2.eq_of_nhds
  rw [heq, radial_laplacian hx hw, hn] at h
  exact h

end TfcTf000.NewtonRadialHarmonic

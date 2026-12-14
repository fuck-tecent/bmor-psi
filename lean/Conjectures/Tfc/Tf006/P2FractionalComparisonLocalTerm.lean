import Conjectures.Tfc.Tf006.P2FractionalComparisonDividedDifference
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Genuine original local comparison term and threshold cancellation

F044 / TF006, original Section6. The physical term a*w^2/2 equals f*w/2,
where both actual original functions f and w are C1 for kappa>1.
No global C1 coefficient or pointwise strict derivative is assumed.
Only where w is nonzero do we differentiate the genuine quotient f/w.
The continuous cancellation supplies the source's a-prime*w^2 term.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def plasmaComparisonLocalTerm (params : Parameters) (u v : Profile params.N)
    (x : Space params.N) : ℝ :=
  plasmaComparisonCoefficient params u v x * (plasmaComparisonTrace params u v x) ^ 2 / 2

def plasmaComparisonCancellation (params : Parameters) (u v : Profile params.N)
    (theta : Space params.N) (r : ℝ) : ℝ :=
  deriv (fun t : ℝ => plasmaComparisonSource params u v (t • theta)) r *
      plasmaComparisonTrace params u v (r • theta) -
    plasmaComparisonSource params u v (r • theta) *
      deriv (fun t : ℝ => plasmaComparisonTrace params u v (t • theta)) r

/-- The actual trace is globally C1, including the positive-part thresholds. -/
theorem ground_plasmaComparisonTrace_contDiff_one {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    ContDiff ℝ 1 (plasmaComparisonTrace params u v) := by
  have hU := ground_potential_contDiff_one hp w hu
  have hV := ground_potential_contDiff_one hp z hv
  have hscale : ContDiff ℝ 1 (fun x : Space params.N =>
      centerMatchingDilation params u v • x) :=
    ContDiff.const_smul (centerMatchingDilation params u v) contDiff_id
  have hA : ContDiff ℝ 1 (fun x : Space params.N => centerMatchingAmplitude params u v *
      (potential params u (centerMatchingDilation params u v • x) - 1)) :=
    contDiff_const.mul ((hU.comp hscale).sub
      (contDiff_const : ContDiff ℝ 1 (fun _ : Space params.N => (1 : ℝ))))
  have hB : ContDiff ℝ 1 (fun x : Space params.N => potential params v x - 1) :=
    hV.sub (contDiff_const : ContDiff ℝ 1 (fun _ : Space params.N => (1 : ℝ)))
  exact hA.sub hB

/-- The actual signed nonlinear source is C1; its derivative need not itself be C1. -/
theorem ground_plasmaComparisonSource_contDiff_one {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    ContDiff ℝ 1 (plasmaComparisonSource params u v) := by
  have hU := ground_potential_contDiff_one hp w hu
  have hV := ground_potential_contDiff_one hp z hv
  have hscale : ContDiff ℝ 1 (fun x : Space params.N =>
      centerMatchingDilation params u v • x) :=
    ContDiff.const_smul (centerMatchingDilation params u v) contDiff_id
  have hA : ContDiff ℝ 1 (fun x : Space params.N => centerMatchingAmplitude params u v *
      (potential params u (centerMatchingDilation params u v • x) - 1)) :=
    contDiff_const.mul ((hU.comp hscale).sub
      (contDiff_const : ContDiff ℝ 1 (fun _ : Space params.N => (1 : ℝ))))
  have hB : ContDiff ℝ 1 (fun x : Space params.N => potential params v x - 1) :=
    hV.sub (contDiff_const : ContDiff ℝ 1 (fun _ : Space params.N => (1 : ℝ)))
  have h := ((plasmaNonlinearity_contDiff_one hp.exponent_gt_one).comp hA).sub
    ((plasmaNonlinearity_contDiff_one hp.exponent_gt_one).comp hB)
  convert h using 1 <;> rfl

/-- The physical local term is exactly the same source-times-trace product. -/
theorem plasmaComparisonLocalTerm_eq_source_mul_trace {params : Parameters}
    (hp : OriginalSlice params) (u v : Profile params.N) (x : Space params.N) :
    plasmaComparisonLocalTerm params u v x =
      plasmaComparisonSource params u v x * plasmaComparisonTrace params u v x / 2 := by
  have hfactor := plasmaComparisonCoefficient_mul_trace hp u v x
  unfold plasmaComparisonLocalTerm
  calc
    _ = (plasmaComparisonCoefficient params u v x * plasmaComparisonTrace params u v x) *
        plasmaComparisonTrace params u v x / 2 := by ring
    _ = _ := by rw [hfactor]

/-- This exact physical product is C1 globally without a C1 premise for the coefficient. -/
theorem ground_plasmaComparisonLocalTerm_contDiff_one {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    ContDiff ℝ 1 (plasmaComparisonLocalTerm params u v) := by
  have hfun : plasmaComparisonLocalTerm params u v =
      (fun x => plasmaComparisonSource params u v x * plasmaComparisonTrace params u v x / 2) :=
    funext fun x => plasmaComparisonLocalTerm_eq_source_mul_trace hp u v x
  rw [hfun]
  exact ((ground_plasmaComparisonSource_contDiff_one hp w z hu hv).mul
    (ground_plasmaComparisonTrace_contDiff_one hp w z hu hv)).div_const 2

private theorem factor_coefficient_hasDerivAt {f g a : ℝ → ℝ} {f' g' r : ℝ}
    (hf : HasDerivAt f f' r) (hg : HasDerivAt g g' r)
    (hfactor : ∀ t : ℝ, a t * g t = f t) (hgr : g r ≠ 0) :
    HasDerivAt a ((f' * g r - f r * g') / (g r) ^ 2) r := by
  have hq := hf.fun_div hg hgr
  have heq : a =ᶠ[𝓝 r] (fun t => f t / g t) := by
    filter_upwards [hg.continuousAt.eventually_ne hgr] with t ht
    exact (eq_div_iff ht).2 (hfactor t)
  exact hq.congr_of_eventuallyEq heq

private theorem factor_cancellation_nonpos {f g a : ℝ → ℝ} {f' g' r : ℝ}
    (hf : HasDerivAt f f' r) (hg : HasDerivAt g g' r)
    (hfactor : ∀ t : ℝ, a t * g t = f t)
    (ha : AntitoneOn a (Ici 0)) (hr : 0 < r) :
    f' * g r - f r * g' ≤ 0 := by
  by_cases hgr : g r = 0
  · have hfr : f r = 0 := by
      simpa only [hgr, mul_zero] using (hfactor r).symm
    simp only [hgr, hfr, mul_zero, zero_mul, sub_self, le_refl]
  · have hq := factor_coefficient_hasDerivAt hf hg hfactor hgr
    have hsign : derivWithin a (Ici 0) r ≤ 0 := ha.derivWithin_nonpos
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hr), hq.deriv] at hsign
    have hnum := (div_le_iff₀ (sq_pos_of_ne_zero hgr)).1 hsign
    simpa only [zero_mul] using hnum

/-- The actual cancellation is continuous through all common-zero/threshold points. -/
theorem ground_plasmaComparisonCancellation_continuous {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (theta : Space params.N) :
    Continuous (plasmaComparisonCancellation params u v theta) := by
  have hline : ContDiff ℝ 1 (fun t : ℝ => t • theta) := contDiff_id.smul_const theta
  have hF := (ground_plasmaComparisonSource_contDiff_one hp w z hu hv).comp hline
  have hW := (ground_plasmaComparisonTrace_contDiff_one hp w z hu hv).comp hline
  exact (hF.continuous_deriv_one.mul hW.continuous).sub
    (hF.continuous.mul hW.continuous_deriv_one)

set_option maxHeartbeats 3000000 in
/-- Only at nonzero actual trace do we differentiate the genuine local quotient. -/
theorem ground_plasmaComparisonCoefficient_hasDerivAt_of_trace_ne_zero {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : Space params.N) (r : ℝ) (hwr : plasmaComparisonTrace params u v (r • theta) ≠ 0) :
    HasDerivAt (fun t : ℝ => plasmaComparisonCoefficient params u v (t • theta))
      (plasmaComparisonCancellation params u v theta r /
        (plasmaComparisonTrace params u v (r • theta)) ^ 2) r := by
  have hline : ContDiff ℝ 1 (fun t : ℝ => t • theta) := contDiff_id.smul_const theta
  have hF := (ground_plasmaComparisonSource_contDiff_one hp w z hu hv).comp hline
  have hW := (ground_plasmaComparisonTrace_contDiff_one hp w z hu hv).comp hline
  exact factor_coefficient_hasDerivAt
    ((hF.differentiable one_ne_zero) r).hasDerivAt
    ((hW.differentiable one_ne_zero) r).hasDerivAt
    (fun t => plasmaComparisonCoefficient_mul_trace hp u v (t • theta)) hwr

/-- The source's derivative-weighted coefficient term is exact wherever the trace is nonzero. -/
theorem ground_plasmaComparisonCancellation_eq_deriv_mul_sq {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : Space params.N) (r : ℝ) (hwr : plasmaComparisonTrace params u v (r • theta) ≠ 0) :
    plasmaComparisonCancellation params u v theta r =
      deriv (fun t : ℝ => plasmaComparisonCoefficient params u v (t • theta)) r *
        (plasmaComparisonTrace params u v (r • theta)) ^ 2 := by
  rw [(ground_plasmaComparisonCoefficient_hasDerivAt_of_trace_ne_zero hp w z hu hv theta r hwr).deriv]
  exact (div_mul_cancel₀ _ (pow_ne_zero 2 hwr)).symm

/-- At a common trace zero the actual original factorization forces the cancellation to vanish. -/
theorem plasmaComparisonCancellation_eq_zero_of_trace_zero {params : Parameters}
    (hp : OriginalSlice params) (u v : Profile params.N) (theta : Space params.N) (r : ℝ)
    (hwr : plasmaComparisonTrace params u v (r • theta) = 0) :
    plasmaComparisonCancellation params u v theta r = 0 := by
  have hfr : plasmaComparisonSource params u v (r • theta) = 0 := by
    simpa only [hwr, mul_zero] using (plasmaComparisonCoefficient_mul_trace hp u v (r • theta)).symm
  simp only [plasmaComparisonCancellation, hwr, hfr, mul_zero, zero_mul, sub_self]

/-- All original grounds derive the nonpositive cancellation at every positive radius. -/
theorem ground_plasmaComparisonCancellation_nonpos {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) {r : ℝ} (hr : 0 < r) :
    plasmaComparisonCancellation params u v theta r ≤ 0 := by
  have hline : ContDiff ℝ 1 (fun t : ℝ => t • theta) := contDiff_id.smul_const theta
  have hF := (ground_plasmaComparisonSource_contDiff_one hp w z hu hv).comp hline
  have hW := (ground_plasmaComparisonTrace_contDiff_one hp w z hu hv).comp hline
  exact factor_cancellation_nonpos
    ((hF.differentiable one_ne_zero) r).hasDerivAt
    ((hW.differentiable one_ne_zero) r).hasDerivAt
    (fun t => plasmaComparisonCoefficient_mul_trace hp u v (t • theta))
    (ground_plasmaComparisonCoefficient_antitoneOn hp w z hu hv htheta) hr

/-- The genuine local-term derivative splits into the actual boundary term plus continuous cancellation. -/
theorem ground_plasmaComparisonLocalTerm_hasDerivAt_ray {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (theta : Space params.N) (r : ℝ) :
    HasDerivAt (fun t : ℝ => plasmaComparisonLocalTerm params u v (t • theta))
      (plasmaComparisonSource params u v (r • theta) *
          deriv (fun t : ℝ => plasmaComparisonTrace params u v (t • theta)) r +
        plasmaComparisonCancellation params u v theta r / 2) r := by
  let F : ℝ → ℝ := fun t => plasmaComparisonSource params u v (t • theta)
  let W : ℝ → ℝ := fun t => plasmaComparisonTrace params u v (t • theta)
  have hline : ContDiff ℝ 1 (fun t : ℝ => t • theta) := contDiff_id.smul_const theta
  have hF : ContDiff ℝ 1 F := (ground_plasmaComparisonSource_contDiff_one hp w z hu hv).comp hline
  have hW : ContDiff ℝ 1 W := (ground_plasmaComparisonTrace_contDiff_one hp w z hu hv).comp hline
  have hraw := (((hF.differentiable one_ne_zero) r).hasDerivAt.mul
    ((hW.differentiable one_ne_zero) r).hasDerivAt).div_const 2
  have hvalue : (deriv F r * W r + F r * deriv W r) / 2 =
      plasmaComparisonSource params u v (r • theta) *
          deriv (fun t : ℝ => plasmaComparisonTrace params u v (t • theta)) r +
        plasmaComparisonCancellation params u v theta r / 2 := by
    change (deriv F r * W r + F r * deriv W r) / 2 =
      F r * deriv W r + (deriv F r * W r - F r * deriv W r) / 2
    ring
  have heq : (fun t : ℝ => plasmaComparisonLocalTerm params u v (t • theta)) =ᶠ[𝓝 r]
      (fun t : ℝ => F t * W t / 2) :=
    Eventually.of_forall fun t => plasmaComparisonLocalTerm_eq_source_mul_trace hp u v (t • theta)
  exact (hraw.congr_deriv hvalue).congr_of_eventuallyEq heq

end TfcTf000.P2Fractional

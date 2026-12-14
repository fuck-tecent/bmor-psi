import Conjectures.Tfc.Tf006.P2FractionalComparisonHamiltonianZero
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Original finite active-interval comparison and the explicit N=1 supplement

F044 / TF006, consumer-proof Section6. The actual cancellation is zero.
At a nonzero trace point the true local quotient coefficient therefore
has zero derivative on a finite open neighborhood. Its constancy there
contradicts the paid finite-endpoint strict decrease at an active endpoint.
This works at every original N>=1, including N=1 with zero geometrical
factor. No global C1 coefficient or pointwise negative derivative is used.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary TfcTf000.NewtonRepresentation

/-- The actual difference is zero wherever either original comparison level is active. -/
theorem ground_plasmaComparisonTrace_eq_zero_of_active {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r)
    (hactive : 0 < centerMatchingAmplitude params u v *
        (potential params u (centerMatchingDilation params u v • (r • theta.1)) - 1) ∨
      0 < potential params v (r • theta.1) - 1) :
    plasmaComparisonTrace params u v (r • theta.1) = 0 := by
  by_contra hwr
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hc : Continuous (fun t : ℝ => plasmaComparisonTrace params u v (t • theta.1)) :=
    (ground_plasmaComparisonTrace_contDiff_one hp w z hu hv).continuous.comp
      (continuous_id.smul continuous_const)
  have hnear : {t : ℝ | 0 < t ∧ plasmaComparisonTrace params u v (t • theta.1) ≠ 0} ∈ 𝓝 r := by
    filter_upwards [Ioi_mem_nhds hr, hc.continuousAt.eventually_ne hwr] with t ht hnt
    exact ⟨mem_Ioi.mp ht, hnt⟩
  obtain ⟨a, b, hrab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  let A : ℝ → ℝ := fun t => plasmaComparisonCoefficient params u v (t • theta.1)
  have hA : ∀ t ∈ Ioo a b, HasDerivAt A 0 t := by
    intro t ht
    have htpos : 0 < t := (hsub ht).1
    have hnt : plasmaComparisonTrace params u v (t • theta.1) ≠ 0 := (hsub ht).2
    have hd := ground_plasmaComparisonCoefficient_hasDerivAt_of_trace_ne_zero
      hp w z hu hv theta.1 t hnt
    rw [ground_plasmaComparisonCancellation_eq_zero hp w z hu hv theta htpos, zero_div] at hd
    exact hd
  have hdiff : DifferentiableOn ℝ A (Ioo a b) :=
    fun t ht => (hA t ht).differentiableAt.differentiableWithinAt
  have hzero : (Ioo a b).EqOn (deriv A) 0 := fun t ht => (hA t ht).deriv
  obtain ⟨c, hconst⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (𝕜 := ℝ) a b).isPreconnected hdiff hzero
  let a1 : ℝ := (a + r) / 2
  have ha1 : a1 ∈ Ioo a b := by
    constructor <;> dsimp only [a1] <;> linarith [hrab.1, hrab.2]
  have ha1pos : 0 < a1 := (hsub ha1).1
  have ha1r : a1 < r := by dsimp only [a1]; linarith [hrab.1]
  have hstrict := ground_plasmaComparisonCoefficient_lt_of_active hp w z hu hv htheta
    ha1pos.le hr.le ha1r hactive
  have hequal : plasmaComparisonCoefficient params u v (r • theta.1) =
      plasmaComparisonCoefficient params u v (a1 • theta.1) :=
    (hconst r hrab).trans (hconst a1 ha1).symm
  exact (ne_of_lt hstrict) hequal

/-- On each positive radius the active equality or true inactive zero proves actual nonlinear source equality. -/
theorem ground_plasmaComparisonSource_eq_zero_on_unit_ray {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) :
    plasmaComparisonSource params u v (r • theta.1) = 0 := by
  by_cases hactive : 0 < centerMatchingAmplitude params u v *
        (potential params u (centerMatchingDilation params u v • (r • theta.1)) - 1) ∨
      0 < potential params v (r • theta.1) - 1
  · have htrace := ground_plasmaComparisonTrace_eq_zero_of_active hp w z hu hv theta hr hactive
    have hfactor := plasmaComparisonCoefficient_mul_trace hp u v (r • theta.1)
    rw [htrace, mul_zero] at hfactor
    exact hfactor.symm
  · have hA : centerMatchingAmplitude params u v *
        (potential params u (centerMatchingDilation params u v • (r • theta.1)) - 1) ≤ 0 :=
      le_of_not_gt (fun h => hactive (Or.inl h))
    have hB : potential params v (r • theta.1) - 1 ≤ 0 :=
      le_of_not_gt (fun h => hactive (Or.inr h))
    have hk : plasmaExponent params.q ≠ 0 := by linarith [hp.exponent_gt_one]
    simp only [plasmaComparisonSource, max_eq_right hA, max_eq_right hB,
      Real.zero_rpow hk, sub_self]

/-- The actual normalized comparison nonlinear source is zero everywhere, including the matched origin. -/
theorem ground_plasmaComparisonSource_eq_zero {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (x : Space params.N) :
    plasmaComparisonSource params u v x = 0 := by
  by_cases hx : x = 0
  · subst x
    have hfactor := plasmaComparisonCoefficient_mul_trace hp u v (0 : Space params.N)
    rw [plasmaComparisonTrace_origin hp w z hu hv, mul_zero] at hfactor
    exact hfactor.symm
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let eta : Space params.N := ‖x‖⁻¹ • x
    have heta : ‖eta‖ = 1 := by
      dsimp only [eta]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
      exact inv_mul_cancel₀ hxpos.ne'
    let theta : UnitSphere params.N := ⟨eta, by
      simpa only [Metric.mem_sphere, dist_zero_right] using heta⟩
    have hpoint : ‖x‖ • theta.1 = x := by
      change ‖x‖ • (‖x‖⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
    have hz := ground_plasmaComparisonSource_eq_zero_on_unit_ray hp w z hu hv theta hxpos
    simpa only [hpoint] using hz

/-- Literal equality of the two actual compact positive-part sources, before any Riesz scaling inference. -/
theorem ground_plasmaComparison_nonlinear_sources_eq {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) (x : Space params.N) :
    max (centerMatchingAmplitude params u v *
      (potential params u (centerMatchingDilation params u v • x) - 1)) 0 ^ plasmaExponent params.q =
      max (potential params v x - 1) 0 ^ plasmaExponent params.q := by
  exact sub_eq_zero.mp (ground_plasmaComparisonSource_eq_zero hp w z hu hv x)

end TfcTf000.P2Fractional

import Conjectures.Tfc.Tf006.P2FractionalComparisonRadialEnergy
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual original Hamiltonian zero and cancellation

F044 / TF006, source Section6. True radial tail L1, nonpositivity and
nonincrease force the actual Hamiltonian to be zero. Its infinity limit
is a conclusion, not a premise. This proof applies at N=1 as well; the
zero geometric term there supplies no strictness. The actual cancellation
is then zero, leaving the distinct finite-active-interval supplement.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace TfcTf000.P2Fractional

open RadialBoundary TfcTf000.NewtonRepresentation

/-- Original finite energy and nonincrease force the actual Phi to vanish at every nonnegative radius. -/
theorem ground_comparisonRayHamiltonian_eq_zero {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 ≤ r) :
    comparisonRayHamiltonian params u v w z theta.1 r = 0 := by
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hnonpos := ground_comparisonRayHamiltonian_nonpos hp w z hu hv theta hr
  apply le_antisymm hnonpos
  by_contra hn
  have hnegative : comparisonRayHamiltonian params u v w z theta.1 r < 0 := lt_of_not_ge hn
  let R : ℝ := max 1 r
  let c : ℝ := -comparisonRayHamiltonian params u v w z theta.1 r
  have hc : 0 < c := neg_pos.mpr hnegative
  have htail : IntegrableOn (comparisonRayHamiltonian params u v w z theta.1) (Ioi R) volume :=
    (ground_comparisonRayHamiltonian_tail_integrable hp w z hu hv htheta).mono_set
      (Ioi_subset_Ioi (le_max_left 1 r))
  have hconstant : IntegrableOn (fun _ : ℝ => c) (Ioi R) volume := by
    apply htail.norm.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hrt : r ≤ t := le_trans (le_max_right 1 r) (mem_Ioi.mp ht).le
    have htpos : 0 ≤ t := le_trans (by norm_num : (0 : ℝ) ≤ 1)
      (le_trans (le_max_left 1 r) (mem_Ioi.mp ht).le)
    have htPhi := (ground_comparisonRayHamiltonian_antitoneOn hp w z hu hv theta)
      (mem_Ici.mpr hr) (mem_Ici.mpr htpos) hrt
    have htNonpos := ground_comparisonRayHamiltonian_nonpos hp w z hu hv theta htpos
    rw [Real.norm_of_nonneg hc.le, Real.norm_eq_abs, abs_of_nonpos htNonpos]
    dsimp only [c]
    linarith
  rcases (integrableOn_const_iff (C := c) (μ := volume) (s := Ioi R)).1 hconstant with hc0 | hfinite
  · have hz : c = 0 := by simpa only [enorm_eq_zero] using hc0
    exact hc.ne' hz
  · rw [Real.volume_Ioi] at hfinite
    exact (lt_irrefl (⊤ : ℝ≥0∞)) hfinite

/-- The source radial infinity limit is derived from actual zero, without an endpoint assumption. -/
theorem ground_comparisonRayHamiltonian_tendsto_zero {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : UnitSphere params.N) :
    Tendsto (comparisonRayHamiltonian params u v w z theta.1) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  exact (ground_comparisonRayHamiltonian_eq_zero hp w z hu hv theta hr).symm

/-- True zero Hamiltonian, the nonpositive geometry and the paid cancellation sign force Gamma=0. -/
theorem ground_plasmaComparisonCancellation_eq_zero {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) :
    plasmaComparisonCancellation params u v theta.1 r = 0 := by
  have heq : comparisonRayHamiltonian params u v w z theta.1 =ᶠ[𝓝 r] (fun _ : ℝ => 0) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact ground_comparisonRayHamiltonian_eq_zero hp w z hu hv theta (mem_Ioi.mp ht).le
  have hd : deriv (comparisonRayHamiltonian params u v w z theta.1) r = 0 := by
    simpa only [deriv_const] using heq.deriv_eq
  have hid := ground_comparisonRayHamiltonian_deriv_identity hp w z hu hv theta hr
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hGamma := ground_plasmaComparisonCancellation_nonpos hp w z hu hv htheta hr
  have hds : 0 < extensionConstant (fractionalOrder params.alpha) :=
    extensionConstant_pos hp.order_pos_lt_one.1 hp.order_pos_lt_one.2
  have hN : 0 ≤ (params.N : ℝ) - 1 := by
    have hNreal : (1 : ℝ) ≤ (params.N : ℝ) := by exact_mod_cast hp.1
    linarith
  have hI : 0 ≤ ∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
      (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
        (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
        (centerMatchingDilation params u v) theta.1 r y) ^ 2 := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hy).le _) (sq_nonneg _)
  have hgeometry : -extensionConstant (fractionalOrder params.alpha) * ((params.N : ℝ) - 1) / r *
      (∫ y : ℝ in Ioi 0, y ^ (1 - params.alpha) *
        (comparisonRaySpatialDerivative params.alpha (plasmaDensity (params := params) w)
          (plasmaDensity (params := params) z) (centerMatchingAmplitude params u v)
          (centerMatchingDilation params u v) theta.1 r y) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hds.le) hN) hr.le) hI
  rw [hd] at hid
  linarith

end TfcTf000.P2Fractional

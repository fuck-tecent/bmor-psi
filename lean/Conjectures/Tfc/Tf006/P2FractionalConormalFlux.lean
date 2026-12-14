import Conjectures.Tfc.Tf006.P2FractionalPoissonTrace
import Conjectures.Tfc.Tf006.P2FractionalHeightDerivative
import Conjectures.Tfc.Tf006.P2FractionalParameters
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual normalized boundary flux of the original Riesz extension

F044 / TF006, CS duality and Cabre--Sire Proposition 3.9/Remark 3.11.
The actual convolution derivative precedes the kernel normalization.
The genuine dual Poisson trace then gives the original density flux at
every point. Its mass-one bound also pays the actual near-boundary
height-gradient estimate. No fractional inversion theorem is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

theorem dualPoisson_source_row_integrable {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => poissonKernel N (1 - s) (x - z) y * rho z) (lebesgue N) := by
  have hI := (rieszExtension_hasDerivAt_height (by linarith : 0 < 2 * s) hN hrho x hy).1
  apply (hI.const_mul (-extensionConstant s * y ^ (1 - 2 * s))).congr
  apply Eventually.of_forall
  intro z
  change (-extensionConstant s * y ^ (1 - 2 * s)) *
    (extendedRieszHeightDerivative N (2 * s) (x - z) y * rho z) =
      poissonKernel N (1 - s) (x - z) y * rho z
  rw [← mul_assoc, extendedRieszKernel_normalized_dual hs hs1 hN (x - z) hy]

/-- Literal derivative of U, rather than a postulated extension flux. -/
theorem rieszExtension_normalized_flux_eq_poisson {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    -extensionConstant s * y ^ (1 - 2 * s) *
        deriv (fun t : ℝ => rieszExtension (2 * s) rho x t) y =
      poissonExtension (1 - s) rho x y := by
  rw [rieszExtension_deriv_height (by linarith : 0 < 2 * s) hN hrho x hy,
    poissonExtension_eq_source_row N (1 - s) rho x y]
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  change (-extensionConstant s * y ^ (1 - 2 * s)) *
    (extendedRieszHeightDerivative N (2 * s) (x - z) y * rho z) =
      poissonKernel N (1 - s) (x - z) y * rho z
  rw [← mul_assoc, extendedRieszKernel_normalized_dual hs hs1 hN (x - z) hy]

theorem rieszExtension_tendsto_normalized_flux {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hcont : Continuous rho)
    {C : ℝ} (hC : ∀ z, ‖rho z‖ ≤ C) (x : Space N) :
    Tendsto (fun y : ℝ => -extensionConstant s * y ^ (1 - 2 * s) *
      deriv (fun t : ℝ => rieszExtension (2 * s) rho x t) y)
      (𝓝[>] 0) (𝓝 (rho x)) := by
  have h := poissonExtension_tendsto_trace N (sub_pos.mpr hs1) hcont hC x
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (rieszExtension_normalized_flux_eq_poisson hs hs1 hN hrho x (mem_Ioi.mp hy)).symm

theorem rieszExtension_deriv_height_bound {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hcont : Continuous rho)
    {C : ℝ} (hC : ∀ z, ‖rho z‖ ≤ C) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖deriv (fun t : ℝ => rieszExtension (2 * s) rho x t) y‖ ≤
      (C / extensionConstant s) * y ^ (2 * s - 1) := by
  have hd : 0 < extensionConstant s := extensionConstant_pos hs hs1
  have hp : 0 < y ^ (1 - 2 * s) := Real.rpow_pos_of_pos hy _
  have h := poissonExtension_bound N (sub_pos.mpr hs1) hcont hC x hy
  rw [← rieszExtension_normalized_flux_eq_poisson hs hs1 hN hrho x hy] at h
  simp only [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos hd, abs_of_pos hp] at h
  have hquot : ‖deriv (fun t : ℝ => rieszExtension (2 * s) rho x t) y‖ ≤
      C / (extensionConstant s * y ^ (1 - 2 * s)) := by
    apply (le_div_iff₀ (mul_pos hd hp)).2
    simpa only [Real.norm_eq_abs, mul_comm] using h
  have hinv : (y ^ (1 - 2 * s))⁻¹ = y ^ (2 * s - 1) := by
    rw [← Real.rpow_neg hy.le]
    congr 1
    ring
  calc
    _ ≤ C / (extensionConstant s * y ^ (1 - 2 * s)) := hquot
    _ = _ := by
      rw [div_mul_eq_div_div,
        div_eq_mul_inv (C / extensionConstant s) (y ^ (1 - 2 * s)), hinv]

/-- Every original ground satisfies the genuine normalized conormal limit. -/
theorem ground_rieszExtension_tendsto_normalized_flux {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (x : Space params.N) :
    Tendsto (fun y : ℝ => -extensionConstant (fractionalOrder params.alpha) * y ^ (1 - params.alpha) *
      deriv (fun t : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) x t) y)
      (𝓝[>] 0) (𝓝 (plasmaDensity (params := params) w x)) := by
  obtain ⟨C, hCpos, hC⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  have hs := hp.order_pos_lt_one
  have hAlpha : 2 * fractionalOrder params.alpha = params.alpha := by
    unfold fractionalOrder
    ring
  have h := rieszExtension_tendsto_normalized_flux hs.1 hs.2 hp.dimension_gt_twice_order
    (plasmaDensity_integrable w hu hp.p_eq_two) (plasmaDensity_continuous w hu hp.p_eq_two) hC x
  simpa only [hAlpha] using h

/-- Actual uniform-in-space near-boundary height-gradient control. -/
theorem ground_rieszExtension_height_gradient_bound {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space params.N, ∀ y : ℝ, 0 < y →
      ‖deriv (fun t : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) x t) y‖ ≤
        C * y ^ (params.alpha - 1) := by
  obtain ⟨K, hK, hb⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  have hs := hp.order_pos_lt_one
  have hd := extensionConstant_pos hs.1 hs.2
  have hAlpha : 2 * fractionalOrder params.alpha = params.alpha := by
    unfold fractionalOrder
    ring
  refine ⟨K / extensionConstant (fractionalOrder params.alpha), div_nonneg hK hd.le, ?_⟩
  intro x y hy
  have h := rieszExtension_deriv_height_bound hs.1 hs.2 hp.dimension_gt_twice_order
    (plasmaDensity_integrable w hu hp.p_eq_two) (plasmaDensity_continuous w hu hp.p_eq_two) hb x hy
  simpa only [hAlpha] using h

end TfcTf000.P2Fractional

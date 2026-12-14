import Conjectures.Tfc.Tf009.P2FractionalDensity
import Conjectures.Tfc.Tf009.P2FractionalHeightDerivative
import Conjectures.Tfc.Tf009.P2FractionalParameters
import Conjectures.Tfc.Tf009.P2FractionalPoissonMass
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Genuine Poisson convolution trace and finite bounded rows

F044 / TF006, CS Section 2.4 and Cabre--Sire Proposition 3.7.
The canonical Haar dilation puts every row on a fixed unit-height kernel.
Bounded continuous original density then gives a true DCT approximate
identity, including every support-boundary point. Value at height zero
is not silently identified with the boundary limit.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def poissonExtension {N : ℕ} (s : ℝ) (f : Profile N) (x : Space N) (y : ℝ) : ℝ :=
  ∫ z, poissonKernel N s z y * f (x - z) ∂lebesgue N

theorem poissonExtension_eq_source_row (N : ℕ) (s : ℝ) (f : Profile N)
    (x : Space N) (y : ℝ) :
    poissonExtension s f x y =
      ∫ z, poissonKernel N s (x - z) y * f z ∂lebesgue N := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  unfold poissonExtension
  have h := integral_sub_left_eq_self
    (fun z : Space N => poissonKernel N s z y * f (x - z)) (lebesgue N) x
  simpa only [sub_sub_cancel] using h.symm

/-- An actual invertible Haar substitution, with its full Jacobian. -/
theorem poissonExtension_scaled (N : ℕ) (s : ℝ) (f : Profile N)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    poissonExtension s f x y =
      ∫ z, poissonKernel N s z 1 * f (x - y • z) ∂lebesgue N := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let G : Space N → ℝ := fun z => poissonKernel N s z 1 * f (x - y • z)
  have he : (fun z : Space N => poissonKernel N s z y * f (x - z)) =
      fun z => y ^ (-(N : ℝ)) * G (y⁻¹ • z) := by
    funext z
    dsimp [G]
    rw [smul_smul, mul_inv_cancel₀ hy.ne', one_smul, poissonKernel_inv_smul N s z hy]
    ring
  unfold poissonExtension
  rw [he, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg (lebesgue N) G hy.le]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  rw [Real.rpow_neg hy.le, Real.rpow_natCast, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero N hy.ne'), one_mul]

theorem poissonExtension_row_integrable (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f : Profile N} (hf : Continuous f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => poissonKernel N s z y * f (x - z)) (lebesgue N) := by
  have hk := poissonKernel_integrable N hs hy
  have hm : AEStronglyMeasurable
      (fun z : Space N => poissonKernel N s z y * f (x - z)) (lebesgue N) :=
    (poissonKernel_continuous N s hy).aestronglyMeasurable.mul
      (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  apply (hk.const_mul C).mono' hm
  apply Eventually.of_forall
  intro z
  rw [norm_mul, Real.norm_of_nonneg (poissonKernel_pos N hs z hy).le]
  exact (mul_le_mul_of_nonneg_left (hC (x - z)) (poissonKernel_pos N hs z hy).le).trans_eq
    (mul_comm _ _)

theorem poissonExtension_bound (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f : Profile N} (hf : Continuous f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C)
    (x : Space N) {y : ℝ} (hy : 0 < y) : ‖poissonExtension s f x y‖ ≤ C := by
  have hi := poissonExtension_row_integrable N hs hf hC x hy
  have hk := poissonKernel_integrable N hs hy
  calc
    _ ≤ ∫ z, ‖poissonKernel N s z y * f (x - z)‖ ∂lebesgue N :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, C * poissonKernel N s z y ∂lebesgue N := by
      apply integral_mono_ae hi.norm (hk.const_mul C)
      apply Eventually.of_forall
      intro z
      change ‖poissonKernel N s z y * f (x - z)‖ ≤ C * poissonKernel N s z y
      rw [norm_mul, Real.norm_of_nonneg (poissonKernel_pos N hs z hy).le]
      exact (mul_le_mul_of_nonneg_left (hC (x - z)) (poissonKernel_pos N hs z hy).le).trans_eq
        (mul_comm _ _)
    _ = C := by rw [integral_const_mul, poissonKernel_integral N hs hy, mul_one]

/-- No L1 assumption on f: its actual continuous bounded class suffices. -/
theorem poissonExtension_tendsto_trace (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f : Profile N} (hf : Continuous f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C)
    (x : Space N) :
    Tendsto (fun y : ℝ => poissonExtension s f x y) (𝓝[>] 0) (𝓝 (f x)) := by
  have hmeas : ∀ᶠ y : ℝ in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun z : Space N => poissonKernel N s z 1 * f (x - y • z))
        (lebesgue N) := by
    apply Eventually.of_forall
    intro y
    have hshift : Continuous (fun z : Space N => x - y • z) := by fun_prop
    have hfshift : Continuous (fun z : Space N => f (x - y • z)) := hf.comp hshift
    have hk : Continuous (fun z : Space N => poissonKernel N s z 1) :=
      poissonKernel_continuous N s zero_lt_one
    have hprod : Continuous (fun z : Space N => poissonKernel N s z 1 * f (x - y • z)) :=
      hk.mul hfshift
    exact hprod.aestronglyMeasurable
  have hbound : ∀ᶠ y : ℝ in 𝓝 (0 : ℝ), ∀ᵐ z ∂lebesgue N,
      ‖poissonKernel N s z 1 * f (x - y • z)‖ ≤ C * poissonKernel N s z 1 := by
    apply Eventually.of_forall
    intro y
    apply Eventually.of_forall
    intro z
    rw [norm_mul, Real.norm_of_nonneg (poissonKernel_pos N hs z zero_lt_one).le]
    exact (mul_le_mul_of_nonneg_left (hC (x - y • z))
      (poissonKernel_pos N hs z zero_lt_one).le).trans_eq (mul_comm _ _)
  have hpoint : ∀ᵐ z ∂lebesgue N,
      Tendsto (fun y : ℝ => poissonKernel N s z 1 * f (x - y • z))
        (𝓝 0) (𝓝 (poissonKernel N s z 1 * f x)) := by
    apply Eventually.of_forall
    intro z
    have hshift : Continuous (fun y : ℝ => x - y • z) := by fun_prop
    have hfshift : Continuous (fun y : ℝ => f (x - y • z)) := hf.comp hshift
    have hc : Continuous (fun y : ℝ => poissonKernel N s z 1 * f (x - y • z)) :=
      hfshift.const_mul (poissonKernel N s z 1)
    have ht : Tendsto (fun y : ℝ => poissonKernel N s z 1 * f (x - y • z))
        (𝓝 0) (𝓝 (poissonKernel N s z 1 * f (x - (0 : ℝ) • z))) :=
      hc.continuousAt.tendsto
    simpa only [zero_smul, sub_zero] using ht
  have h := tendsto_integral_filter_of_dominated_convergence
    (fun z : Space N => C * poissonKernel N s z 1) hmeas hbound
    ((poissonKernel_integrable_one N hs).const_mul C) hpoint
  rw [integral_mul_const, poissonKernel_integral_one N hs, one_mul] at h
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (poissonExtension_scaled N s f x (mem_Ioi.mp hy)).symm

theorem ground_poissonExtension_tendsto_density {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp2 : params.p = 2) {s : ℝ} (hs : 0 < s) (x : Space params.N) :
    Tendsto (fun y : ℝ => poissonExtension s (plasmaDensity (params := params) w) x y)
      (𝓝[>] 0) (𝓝 (plasmaDensity (params := params) w x)) := by
  obtain ⟨C, hCpos, hC⟩ := plasmaDensity_pointwise_bound w hu hp2
  exact poissonExtension_tendsto_trace params.N hs (plasmaDensity_continuous w hu hp2) hC x

end TfcTf000.P2Fractional
end
end


section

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
end
end

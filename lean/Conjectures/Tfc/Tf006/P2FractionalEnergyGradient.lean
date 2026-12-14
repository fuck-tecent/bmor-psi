import Conjectures.Tfc.Tf006.P2FractionalEnergyKernelBounds
import Conjectures.Tfc.Tf006.P2FractionalSpatialConvolution
import Conjectures.Tfc.Tf006.P2FractionalConormalFlux
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual original convolution gradients at the energy boundary

F044 / TF006. The signed L1 row, genuine Frechet derivative and actual
unit-mass Poisson row precede the norm inequality. The original consumer
discharges every density and auxiliary-order hypothesis and gives an
actual finite height majorant for the weighted gradient-square sum.
No joint space-height integrability or finite energy is asserted yet.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

theorem rieszExtension_spatial_gradient_energy_bound {N : ℕ} {alpha nu : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hnu : nu ≤ alpha) (hnu1 : nu < 1)
    {rho : Profile N} (hrho : Integrable rho (lebesgue N))
    {C : ℝ} (hC : ∀ z, ‖rho z‖ ≤ C) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖fderiv ℝ (fun w : Space N => rieszExtension alpha rho w y) x‖ ≤
      rieszConstant N alpha * ((N : ℝ) - alpha) * (∫ z, ‖rho z‖ ∂lebesgue N) +
        energyKernelPoissonCoefficient N alpha nu * C * y ^ (nu - 1) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hs : 0 < (1 - nu) / 2 := by linarith
  have hrow := extendedRieszSpatialGradient_row_integrable ha haN hrho x hy
  have hPk : Integrable (fun z : Space N => poissonKernel N ((1 - nu) / 2) (x - z) y)
      (lebesgue N) := (poissonKernel_integrable N hs hy).comp_sub_left x
  have hA := hrho.norm.const_mul (rieszConstant N alpha * ((N : ℝ) - alpha))
  have hB := hPk.const_mul (energyKernelPoissonCoefficient N alpha nu * C * y ^ (nu - 1))
  rw [rieszExtension_fderiv_spatial ha haN hrho x hy]
  calc
    _ ≤ ∫ z, ‖rho z • extendedRieszSpatialGradient N alpha (x - z) y‖ ∂lebesgue N :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, rieszConstant N alpha * ((N : ℝ) - alpha) * ‖rho z‖ +
        (energyKernelPoissonCoefficient N alpha nu * C * y ^ (nu - 1)) *
          poissonKernel N ((1 - nu) / 2) (x - z) y ∂lebesgue N := by
      apply integral_mono_ae hrow.norm (hA.add hB)
      apply Eventually.of_forall
      intro z
      change ‖rho z • extendedRieszSpatialGradient N alpha (x - z) y‖ ≤
        rieszConstant N alpha * ((N : ℝ) - alpha) * ‖rho z‖ +
          (energyKernelPoissonCoefficient N alpha nu * C * y ^ (nu - 1)) *
            poissonKernel N ((1 - nu) / 2) (x - z) y
      rw [norm_smul]
      have hcoef : 0 ≤ energyKernelPoissonCoefficient N alpha nu :=
        (energyKernelPoissonCoefficient_pos ha haN hnu1).le
      have hprod : 0 ≤ energyKernelPoissonCoefficient N alpha nu * y ^ (nu - 1) *
          poissonKernel N ((1 - nu) / 2) (x - z) y :=
        mul_nonneg (mul_nonneg hcoef (Real.rpow_nonneg hy.le _))
          (poissonKernel_pos N hs (x - z) hy).le
      calc
        _ ≤ ‖rho z‖ * (rieszConstant N alpha * ((N : ℝ) - alpha) +
            energyKernelPoissonCoefficient N alpha nu * y ^ (nu - 1) *
              poissonKernel N ((1 - nu) / 2) (x - z) y) :=
          mul_le_mul_of_nonneg_left
            ((extendedRieszSpatialGradient_energy_bound ha haN (x - z) hy).trans
              (rieszGradientEnvelope_poisson_bound ha haN hnu hnu1 (x - z) hy))
            (norm_nonneg _)
        _ = rieszConstant N alpha * ((N : ℝ) - alpha) * ‖rho z‖ +
            (energyKernelPoissonCoefficient N alpha nu * y ^ (nu - 1) *
              poissonKernel N ((1 - nu) / 2) (x - z) y) * ‖rho z‖ := by ring
        _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) * ‖rho z‖ +
            (energyKernelPoissonCoefficient N alpha nu * y ^ (nu - 1) *
              poissonKernel N ((1 - nu) / 2) (x - z) y) * C :=
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hC z) hprod))
        _ = _ := by ring
    _ = (∫ z, rieszConstant N alpha * ((N : ℝ) - alpha) * ‖rho z‖ ∂lebesgue N) +
        (∫ z, (energyKernelPoissonCoefficient N alpha nu * C * y ^ (nu - 1)) *
          poissonKernel N ((1 - nu) / 2) (x - z) y ∂lebesgue N) := by
      simpa only [Pi.add_apply] using integral_add hA hB
    _ = _ := by
      rw [integral_const_mul, integral_const_mul,
        integral_sub_left_eq_self (fun z : Space N => poissonKernel N ((1 - nu) / 2) z y)
          (lebesgue N) x,
        poissonKernel_integral N hs hy, mul_one]

/-- The auxiliary order and both density hypotheses are derived for every original ground. -/
theorem ground_rieszExtension_spatial_gradient_energy_bound {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space params.N, ∀ y : ℝ, 0 < y →
      ‖fderiv ℝ (fun z : Space params.N =>
          rieszExtension params.alpha (plasmaDensity (params := params) w) z y) x‖ ≤
        C * (1 + y ^ (energyNearExponent params.alpha - 1)) := by
  have ha := hp.isAdmissible.alpha_pos
  have haN := hp.isAdmissible.alpha_lt_N
  have ha2 : params.alpha < 2 := hp.2.2.1
  have hnu := energyNearExponent_bounds ha ha2
  obtain ⟨K, hK, hKbound⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  let A : ℝ := rieszConstant params.N params.alpha * ((params.N : ℝ) - params.alpha) *
    (∫ z, ‖plasmaDensity (params := params) w z‖ ∂lebesgue params.N)
  let B : ℝ := energyKernelPoissonCoefficient params.N params.alpha
    (energyNearExponent params.alpha) * K
  have hA : 0 ≤ A := by
    exact mul_nonneg (mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le)
      (integral_nonneg fun _ => norm_nonneg _)
  have hB : 0 ≤ B :=
    mul_nonneg (energyKernelPoissonCoefficient_pos ha haN hnu.2.2.2).le hK
  refine ⟨A + B, add_nonneg hA hB, ?_⟩
  intro x y hy
  have h := rieszExtension_spatial_gradient_energy_bound ha haN hnu.2.2.1.le hnu.2.2.2
    (plasmaDensity_integrable w hu hp.p_eq_two) hKbound x hy
  change ‖fderiv ℝ (fun z : Space params.N =>
    rieszExtension params.alpha (plasmaDensity (params := params) w) z y) x‖ ≤
      (A + B) * (1 + y ^ (energyNearExponent params.alpha - 1))
  calc
    _ ≤ A + B * y ^ (energyNearExponent params.alpha - 1) := h
    _ ≤ _ := by nlinarith [mul_nonneg hA (Real.rpow_nonneg hy.le (energyNearExponent params.alpha - 1))]

/-- An actual finite height majorant for the two original weighted gradient squares.
Joint spatial-height measurability and the spatial far tail are separate later obligations. -/
theorem ground_weighted_gradient_near_majorant {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ b : ℝ → ℝ, IntegrableOn b (Ioc 0 1) ∧
      (∀ y ∈ Ioc (0 : ℝ) 1, 0 ≤ b y) ∧
      ∀ x : Space params.N, ∀ y ∈ Ioc (0 : ℝ) 1,
        y ^ (1 - params.alpha) *
          (‖fderiv ℝ (fun z : Space params.N =>
              rieszExtension params.alpha (plasmaDensity (params := params) w) z y) x‖ ^ 2 +
            ‖deriv (fun t : ℝ =>
              rieszExtension params.alpha (plasmaDensity (params := params) w) x t) y‖ ^ 2) ≤ b y := by
  obtain ⟨C, hC, hCbound⟩ := ground_rieszExtension_spatial_gradient_energy_bound hp w hu
  obtain ⟨D, hD, hDbound⟩ := ground_rieszExtension_height_gradient_bound hp w hu
  have ha := hp.isAdmissible.alpha_pos
  have ha2 : params.alpha < 2 := hp.2.2.1
  have hI := energyNear_square_weights_integrable ha ha2
  let b : ℝ → ℝ := fun y =>
    C ^ 2 * (y ^ (1 - params.alpha) * (1 + y ^ (energyNearExponent params.alpha - 1)) ^ 2) +
    D ^ 2 * (y ^ (1 - params.alpha) * (y ^ (params.alpha - 1)) ^ 2)
  refine ⟨b, ?_, ?_, ?_⟩
  · convert (hI.1.const_mul (C ^ 2)).add (hI.2.const_mul (D ^ 2)) using 1 <;> rfl
  · intro y hy
    have hypos : 0 < y := (mem_Ioc.mp hy).1
    change 0 ≤ C ^ 2 * (y ^ (1 - params.alpha) *
      (1 + y ^ (energyNearExponent params.alpha - 1)) ^ 2) +
        D ^ 2 * (y ^ (1 - params.alpha) * (y ^ (params.alpha - 1)) ^ 2)
    exact add_nonneg
      (mul_nonneg (sq_nonneg C) (mul_nonneg (Real.rpow_nonneg hypos.le _) (sq_nonneg _)))
      (mul_nonneg (sq_nonneg D) (mul_nonneg (Real.rpow_nonneg hypos.le _) (sq_nonneg _)))
  · intro x y hy
    have hypos : 0 < y := (mem_Ioc.mp hy).1
    have hg := hCbound x y hypos
    have hh := hDbound x y hypos
    have hgsq : ‖fderiv ℝ (fun z : Space params.N =>
          rieszExtension params.alpha (plasmaDensity (params := params) w) z y) x‖ ^ 2 ≤
        (C * (1 + y ^ (energyNearExponent params.alpha - 1))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hg 2
    have hhsq : ‖deriv (fun t : ℝ =>
          rieszExtension params.alpha (plasmaDensity (params := params) w) x t) y‖ ^ 2 ≤
        (D * y ^ (params.alpha - 1)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hh 2
    have h := mul_le_mul_of_nonneg_left (add_le_add hgsq hhsq)
      (Real.rpow_nonneg hypos.le (1 - params.alpha))
    change _ ≤ C ^ 2 * (y ^ (1 - params.alpha) *
      (1 + y ^ (energyNearExponent params.alpha - 1)) ^ 2) +
        D ^ 2 * (y ^ (1 - params.alpha) * (y ^ (params.alpha - 1)) ^ 2)
    exact h.trans_eq (by ring)

end TfcTf000.P2Fractional

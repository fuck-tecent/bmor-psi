import Conjectures.Tfc.Tf009.P2FractionalConormalFlux
import Conjectures.Tfc.Tf009.P2FractionalHeightDerivative
import Conjectures.Tfc.Tf009.P2FractionalKernelBounds
import Conjectures.Tfc.Tf009.P2FractionalPoissonMass
import Conjectures.Tfc.Tf009.P2FractionalSpatialConvolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Kernel bounds actually consumed by finite weighted extension energy

F044 / TF006. The same Gamma kernel is bounded by its full radial-gradient
power. A derived auxiliary order between alpha/2 and min(alpha,1) supplies
a unit-mass Poisson majorant at the boundary. Its weighted squares have
genuine finite height integrals. These are inputs to the actual energy
proof, not an assumed energy class or a completed Hamiltonian result.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

def energyNearExponent (alpha : ℝ) : ℝ := 2 * alpha / (alpha + 2)

def rieszGradientEnvelope (N : ℕ) (alpha : ℝ) (x : Space N) (y : ℝ) : ℝ :=
  rieszConstant N alpha * ((N : ℝ) - alpha) *
    (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ) - 1) / 2)

def energyKernelPoissonCoefficient (N : ℕ) (alpha nu : ℝ) : ℝ :=
  rieszConstant N alpha * ((N : ℝ) - alpha) * 2 ^ ((alpha - nu) / 2) /
    poissonConstant N ((1 - nu) / 2)

theorem energyNearExponent_bounds {alpha : ℝ} (ha : 0 < alpha) (ha2 : alpha < 2) :
    0 < energyNearExponent alpha ∧ alpha / 2 < energyNearExponent alpha ∧
      energyNearExponent alpha < alpha ∧ energyNearExponent alpha < 1 := by
  have hden : 0 < alpha + 2 := by linarith
  dsimp only [energyNearExponent]
  refine ⟨div_pos (by linarith) hden, ?_, ?_, ?_⟩
  · apply (lt_div_iff₀ hden).2
    nlinarith [mul_pos ha (sub_pos.mpr ha2)]
  · apply (div_lt_iff₀ hden).2
    nlinarith [sq_pos_of_pos ha]
  · apply (div_lt_iff₀ hden).2
    linarith

private theorem gradient_power_half_step {B : ℝ} (hB : 0 < B) (p : ℝ) :
    B ^ (p - 1) * Real.sqrt B = B ^ (p - 1 / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB]
  congr 1
  ring

theorem extendedRieszSpatialGradient_energy_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖extendedRieszSpatialGradient N alpha x y‖ ≤ rieszGradientEnvelope N alpha x y := by
  have hB : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hx : ‖x‖ ≤ Real.sqrt (‖x‖ ^ 2 + y ^ 2) :=
    (Real.le_sqrt (norm_nonneg x) hB.le).2 (by nlinarith [sq_nonneg y])
  have hc : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  rw [extendedRieszSpatialGradient_norm ha haN x hy]
  calc
    _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) *
          Real.sqrt (‖x‖ ^ 2 + y ^ 2) :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg hc (Real.rpow_nonneg hB.le _))
    _ = rieszGradientEnvelope N alpha x y := by
      rw [mul_assoc, gradient_power_half_step hB]
      unfold rieszGradientEnvelope
      congr 2
      ring

theorem extendedRieszHeightDerivative_energy_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖extendedRieszHeightDerivative N alpha x y‖ ≤ rieszGradientEnvelope N alpha x y := by
  have hB : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hyB : y ≤ Real.sqrt (‖x‖ ^ 2 + y ^ 2) :=
    (Real.le_sqrt hy.le hB.le).2 (by nlinarith [sq_nonneg ‖x‖])
  have hc : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  rw [extendedRieszHeightDerivative_norm ha haN x hy]
  calc
    _ = rieszConstant N alpha * ((N : ℝ) - alpha) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) * y := by ring
    _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) *
          Real.sqrt (‖x‖ ^ 2 + y ^ 2) :=
      mul_le_mul_of_nonneg_left hyB (mul_nonneg hc (Real.rpow_nonneg hB.le _))
    _ = rieszGradientEnvelope N alpha x y := by
      rw [mul_assoc, gradient_power_half_step hB]
      unfold rieszGradientEnvelope
      congr 2
      ring

/-- Actual positive-height Poisson factor, with its proved nonzero coefficient. -/
theorem energyPower_poisson_factorization (N : ℕ) {nu : ℝ} (hnu1 : nu < 1)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    (‖x‖ ^ 2 + y ^ 2) ^ ((nu - (N : ℝ) - 1) / 2) =
      y ^ (nu - 1) / poissonConstant N ((1 - nu) / 2) *
        poissonKernel N ((1 - nu) / 2) x y := by
  have hc : poissonConstant N ((1 - nu) / 2) ≠ 0 :=
    (poissonConstant_pos (N := N) (by linarith : 0 < (1 - nu) / 2)).ne'
  have he : -((N : ℝ) + 2 * ((1 - nu) / 2)) / 2 =
      (nu - (N : ℝ) - 1) / 2 := by ring
  have hpy : y ^ (nu - 1) * y ^ (2 * ((1 - nu) / 2)) = 1 := by
    rw [← Real.rpow_add hy, show nu - 1 + 2 * ((1 - nu) / 2) = 0 by ring,
      Real.rpow_zero]
  unfold poissonKernel
  rw [he]
  calc
    _ = (y ^ (nu - 1) * y ^ (2 * ((1 - nu) / 2))) *
        (poissonConstant N ((1 - nu) / 2) / poissonConstant N ((1 - nu) / 2)) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((nu - (N : ℝ) - 1) / 2) := by
      rw [hpy, div_self hc]
      ring
    _ = _ := by
      simp only [div_eq_mul_inv]
      ring

theorem energyKernelPoissonCoefficient_pos {N : ℕ} {alpha nu : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hnu1 : nu < 1) :
    0 < energyKernelPoissonCoefficient N alpha nu := by
  unfold energyKernelPoissonCoefficient
  exact div_pos (mul_pos (mul_pos (rieszConstant_pos ha haN) (sub_pos.mpr haN))
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _))
    (poissonConstant_pos (N := N) (by linarith : 0 < (1 - nu) / 2))

/-- The auxiliary order is later discharged by energyNearExponent_bounds. -/
theorem rieszGradientEnvelope_poisson_bound {N : ℕ} {alpha nu : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hnu : nu ≤ alpha) (hnu1 : nu < 1)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    rieszGradientEnvelope N alpha x y ≤ rieszConstant N alpha * ((N : ℝ) - alpha) +
      energyKernelPoissonCoefficient N alpha nu * y ^ (nu - 1) *
        poissonKernel N ((1 - nu) / 2) x y := by
  let B : ℝ := ‖x‖ ^ 2 + y ^ 2
  have hB : 0 < B := by dsimp [B]; nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hdelta : 0 ≤ (alpha - nu) / 2 := by linarith
  have hpow : B ^ ((alpha - (N : ℝ) - 1) / 2) ≤
      1 + 2 ^ ((alpha - nu) / 2) * B ^ ((nu - (N : ℝ) - 1) / 2) := by
    by_cases hb : B ≤ 2
    · have he : B ^ ((alpha - (N : ℝ) - 1) / 2) =
          B ^ ((alpha - nu) / 2) * B ^ ((nu - (N : ℝ) - 1) / 2) := by
        rw [← Real.rpow_add hB]
        congr 1
        ring
      rw [he]
      exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hB.le hb hdelta)
        (Real.rpow_nonneg hB.le _)).trans (by linarith)
    · have hb1 : 1 ≤ B := by linarith
      have hsmall : B ^ ((alpha - (N : ℝ) - 1) / 2) ≤ 1 := by
        simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_le hb1
            (show (alpha - (N : ℝ) - 1) / 2 ≤ 0 by linarith)
      have hpos : 0 ≤ 2 ^ ((alpha - nu) / 2) * B ^ ((nu - (N : ℝ) - 1) / 2) :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hB.le _)
      linarith
  have hc : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  change rieszConstant N alpha * ((N : ℝ) - alpha) * B ^ ((alpha - (N : ℝ) - 1) / 2) ≤ _
  calc
    _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) *
        (1 + 2 ^ ((alpha - nu) / 2) * B ^ ((nu - (N : ℝ) - 1) / 2)) :=
      mul_le_mul_of_nonneg_left hpow hc
    _ = _ := by
      dsimp only [B]
      rw [energyPower_poisson_factorization N hnu1 x hy]
      simp only [energyKernelPoissonCoefficient, div_eq_mul_inv]
      ring

/-- Both near-boundary square weights have actual finite improper integrals. -/
theorem energyNear_square_weights_integrable {alpha : ℝ} (ha : 0 < alpha) (ha2 : alpha < 2) :
    IntegrableOn (fun y : ℝ => y ^ (1 - alpha) *
      (1 + y ^ (energyNearExponent alpha - 1)) ^ 2) (Ioc 0 1) ∧
    IntegrableOn (fun y : ℝ => y ^ (1 - alpha) * (y ^ (alpha - 1)) ^ 2) (Ioc 0 1) := by
  have hnu := (energyNearExponent_bounds ha ha2).2.1
  have h1 : IntegrableOn (fun y : ℝ => y ^ (1 - alpha)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
  have h2 : IntegrableOn (fun y : ℝ => y ^ (energyNearExponent alpha - alpha)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
  have h3 : IntegrableOn (fun y : ℝ => y ^ (2 * energyNearExponent alpha - alpha - 1)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
  constructor
  · apply (h1.add ((h2.const_mul 2).add h3)).congr_fun _ measurableSet_Ioc
    intro y hy
    change y ^ (1 - alpha) + (2 * y ^ (energyNearExponent alpha - alpha) +
      y ^ (2 * energyNearExponent alpha - alpha - 1)) =
        y ^ (1 - alpha) * (1 + y ^ (energyNearExponent alpha - 1)) ^ 2
    have hypos : 0 < y := (mem_Ioc.mp hy).1
    have hp1 : y ^ (1 - alpha) * y ^ (energyNearExponent alpha - 1) =
        y ^ (energyNearExponent alpha - alpha) := by
      rw [← Real.rpow_add hypos]
      congr 1
      ring
    have hp2 : y ^ (1 - alpha) * (y ^ (energyNearExponent alpha - 1)) ^ 2 =
        y ^ (2 * energyNearExponent alpha - alpha - 1) := by
      rw [pow_two, ← mul_assoc, ← Real.rpow_add hypos, ← Real.rpow_add hypos]
      congr 1
      ring
    calc
      _ = y ^ (1 - alpha) + (2 * (y ^ (1 - alpha) *
          y ^ (energyNearExponent alpha - 1)) + y ^ (1 - alpha) *
          (y ^ (energyNearExponent alpha - 1)) ^ 2) := by rw [hp1, hp2]
      _ = _ := by ring
  · have h : IntegrableOn (fun y : ℝ => y ^ (alpha - 1)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
    apply h.congr_fun _ measurableSet_Ioc
    intro y hy
    change y ^ (alpha - 1) = y ^ (1 - alpha) * (y ^ (alpha - 1)) ^ 2
    have hypos : 0 < y := (mem_Ioc.mp hy).1
    rw [pow_two, ← mul_assoc, ← Real.rpow_add hypos, ← Real.rpow_add hypos]
    congr 1
    ring

theorem energyFar_height_weight_integrable {N : ℕ} {alpha : ℝ}
    (haN : alpha < (N : ℝ)) :
    IntegrableOn (fun y : ℝ => y ^ (alpha - (N : ℝ) - 1)) (Ioi 1) :=
  integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one

end TfcTf000.P2Fractional
end
end


section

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
              poissonKernel N ((1 - nu) / 2) (x - z) y) * C := by
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hC z) hprod)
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
end
end


section

/-!
# Actual joint gradient energy near the boundary on bounded spatial sets

F044 / TF006. The explicit kernel rows are jointly measurable. Their
already proved finite positive-height rows identify the literal spatial
and height derivatives. The actual original-ground height majorant then
pays the joint integral on every closed spatial ball and 0 < y <= 1.
Spatial infinity, large heights and full weighted energy are separate.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

open RadialBoundary

/-- The actual squared derivatives, with the source extension weight. -/
def weightedGradientEnergyDensity {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (p : Space N × ℝ) : ℝ :=
  p.2 ^ (1 - alpha) *
    (‖fderiv ℝ (fun x : Space N => rieszExtension alpha rho x p.2) p.1‖ ^ 2 +
      ‖deriv (fun y : ℝ => rieszExtension alpha rho p.1 y) p.2‖ ^ 2)

theorem weightedGradientEnergyDensity_nonneg {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    0 ≤ weightedGradientEnergyDensity alpha rho (x, y) := by
  exact mul_nonneg (Real.rpow_nonneg hy.le _)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem joint_gradient_rows_stronglyMeasurable {N : ℕ} (alpha : ℝ)
    {rho : Profile N} (hrho : Continuous rho) :
    StronglyMeasurable (fun p : Space N × ℝ =>
      ∫ z, rho z • extendedRieszSpatialGradient N alpha (p.1 - z) p.2 ∂lebesgue N) ∧
    StronglyMeasurable (fun p : Space N × ℝ =>
      ∫ z, extendedRieszHeightDerivative N alpha (p.1 - z) p.2 * rho z ∂lebesgue N) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hx : Measurable (fun p : (Space N × ℝ) × Space N => p.1.1 - p.2) :=
    measurable_fst.fst.sub measurable_snd
  have hy : Measurable (fun p : (Space N × ℝ) × Space N => p.1.2) :=
    measurable_fst.snd
  have hB : Measurable (fun p : (Space N × ℝ) × Space N =>
      ‖p.1.1 - p.2‖ ^ 2 + p.1.2 ^ 2) :=
    (hx.norm.pow_const (2 : ℕ)).add (hy.pow_const (2 : ℕ))
  have hR : Measurable (fun p : (Space N × ℝ) × Space N => rho p.2) :=
    hrho.measurable.comp measurable_snd
  have hscale : Measurable (fun p : (Space N × ℝ) × Space N =>
      rieszConstant N alpha * (alpha - (N : ℝ)) *
        (‖p.1.1 - p.2‖ ^ 2 + p.1.2 ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)) :=
    measurable_const.mul (hB.pow_const ((alpha - (N : ℝ)) / 2 - 1))
  have hinner : Measurable (fun p : (Space N × ℝ) × Space N =>
      innerSL ℝ (p.1.1 - p.2)) :=
    (innerSL ℝ).continuous.measurable.comp hx
  have hG : StronglyMeasurable (fun p : (Space N × ℝ) × Space N =>
      rho p.2 • extendedRieszSpatialGradient N alpha (p.1.1 - p.2) p.1.2) := by
    convert (hR.smul (hscale.smul hinner)).stronglyMeasurable using 1 <;> rfl
  have hD : StronglyMeasurable (fun p : (Space N × ℝ) × Space N =>
      extendedRieszHeightDerivative N alpha (p.1.1 - p.2) p.1.2 * rho p.2) := by
    convert (((measurable_const.mul hy).mul
      (hB.pow_const ((alpha - (N : ℝ)) / 2 - 1))).mul hR).stronglyMeasurable using 1 <;> rfl
  exact ⟨hG.integral_prod_right', hD.integral_prod_right'⟩

/-- Joint measurability of the literal derivatives on any positive-height measurable set.
The explicit row integrals are finite before they are substituted for derivatives. -/
theorem weightedGradientEnergyDensity_aestronglyMeasurable {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hrhoC : Continuous rho)
    (mu : Measure (Space N)) {T : Set ℝ} (hT : MeasurableSet T)
    (hTpos : ∀ y ∈ T, 0 < y) :
    AEStronglyMeasurable (weightedGradientEnergyDensity alpha rho)
      (mu.prod (volume.restrict T)) := by
  obtain ⟨hG, hD⟩ := joint_gradient_rows_stronglyMeasurable alpha hrhoC
  have hJ : Measurable (fun p : Space N × ℝ =>
      p.2 ^ (1 - alpha) *
        (‖∫ z, rho z • extendedRieszSpatialGradient N alpha (p.1 - z) p.2 ∂lebesgue N‖ ^ 2 +
          ‖∫ z, extendedRieszHeightDerivative N alpha (p.1 - z) p.2 * rho z ∂lebesgue N‖ ^ 2)) :=
    (measurable_snd.pow_const (1 - alpha)).mul
      ((hG.norm.measurable.pow_const (2 : ℕ)).add
        (hD.norm.measurable.pow_const (2 : ℕ)))
  have hAE : ∀ᵐ p : Space N × ℝ ∂mu.prod (volume.restrict T), p.2 ∈ T :=
    (Measure.ae_prod_iff_ae_ae (hT.preimage measurable_snd)).2
      (Eventually.of_forall fun _ => ae_restrict_mem hT)
  apply hJ.stronglyMeasurable.aestronglyMeasurable.congr
  filter_upwards [hAE] with p hp
  rw [weightedGradientEnergyDensity,
    rieszExtension_fderiv_spatial ha haN hrho p.1 (hTpos p.2 hp),
    rieszExtension_deriv_height ha haN hrho p.1 (hTpos p.2 hp)]

theorem ground_weightedGradientEnergyDensity_aestronglyMeasurable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (mu : Measure (Space params.N)) {T : Set ℝ} (hT : MeasurableSet T)
    (hTpos : ∀ y ∈ T, 0 < y) :
    AEStronglyMeasurable
      (weightedGradientEnergyDensity params.alpha (plasmaDensity (params := params) w))
      (mu.prod (volume.restrict T)) :=
  weightedGradientEnergyDensity_aestronglyMeasurable
    hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
    (plasmaDensity_integrable w hu hp.p_eq_two)
    (plasmaDensity_continuous w hu hp.p_eq_two) mu hT hTpos

/-- Every original ground has finite joint near-boundary gradient energy on each spatial ball. -/
theorem ground_weightedGradientEnergy_near_closedBall_integrable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (R : ℝ) :
    Integrable
      (weightedGradientEnergyDensity params.alpha (plasmaDensity (params := params) w))
      (((lebesgue params.N).restrict (Metric.closedBall (0 : Space params.N) R)).prod
        (volume.restrict (Ioc (0 : ℝ) 1))) := by
  letI : IsFiniteMeasureOnCompacts (lebesgue params.N) := by
    unfold lebesgue
    infer_instance
  let mu : Measure (Space params.N) :=
    (lebesgue params.N).restrict (Metric.closedBall (0 : Space params.N) R)
  letI : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  obtain ⟨b, hbI, hb0, hb⟩ := ground_weighted_gradient_near_majorant hp w hu
  have hM := ground_weightedGradientEnergyDensity_aestronglyMeasurable hp w hu mu (T := Ioc (0 : ℝ) 1)
    measurableSet_Ioc (fun y hy => (mem_Ioc.mp hy).1)
  have hAE : ∀ᵐ p : Space params.N × ℝ ∂mu.prod (volume.restrict (Ioc (0 : ℝ) 1)),
      p.2 ∈ Ioc (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)).2
      (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioc)
  apply (hbI.comp_snd mu).mono' hM
  filter_upwards [hAE] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg
    (weightedGradientEnergyDensity_nonneg params.alpha
      (plasmaDensity (params := params) w) p.1 (mem_Ioc.mp hp).1)]
  exact hb p.1 p.2 hp

end TfcTf000.P2Fractional
end
end

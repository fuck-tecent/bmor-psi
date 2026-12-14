import Conjectures.Tfc.Tf006.P2FractionalKernelBounds
import Conjectures.Tfc.Tf006.P2FractionalHeightDerivative
import Conjectures.Tfc.Tf006.P2FractionalPoissonMass
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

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

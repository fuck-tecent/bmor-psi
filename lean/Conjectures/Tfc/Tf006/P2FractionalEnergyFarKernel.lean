import Conjectures.Tfc.Tf006.P2FractionalEnergyKernelBounds
import Conjectures.Tfc.Tf006.P2FractionalPoissonMass
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# The actual squared gradient-envelope integral at large heights

F044 / TF006. The exact square of the fundamental gradient envelope is
identified with an already normalized, genuinely integrable Poisson
kernel. Its actual spatial integral gives the large-height power
y^(alpha-N-1) after multiplication by the source extension weight.
This pays the kernel majorant only, not a convolution-energy conclusion.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

def energyFarPoissonOrder (N : ℕ) (alpha : ℝ) : ℝ := (N : ℝ) / 2 + 1 - alpha

def energyFarKernelCoefficient (N : ℕ) (alpha : ℝ) : ℝ :=
  (rieszConstant N alpha * ((N : ℝ) - alpha)) ^ 2 /
    poissonConstant N (energyFarPoissonOrder N alpha)

def weightedEnvelopeEnergyDensity {N : ℕ} (alpha : ℝ) (p : Space N × ℝ) : ℝ :=
  p.2 ^ (1 - alpha) * (rieszGradientEnvelope N alpha p.1 p.2) ^ 2

theorem energyFarPoissonOrder_pos {N : ℕ} {alpha : ℝ}
    (haN : alpha < (N : ℝ)) (ha2 : alpha < 2) :
    0 < energyFarPoissonOrder N alpha := by
  unfold energyFarPoissonOrder
  linarith

/-- The actual physical square retains its Gamma factor and exact scaling exponent. -/
theorem rieszGradientEnvelope_sq_poisson (N : ℕ) {alpha : ℝ}
    (hs : 0 < energyFarPoissonOrder N alpha) (x : Space N) {y : ℝ} (hy : 0 < y) :
    (rieszGradientEnvelope N alpha x y) ^ 2 =
      energyFarKernelCoefficient N alpha * y ^ (2 * alpha - (N : ℝ) - 2) *
        poissonKernel N (energyFarPoissonOrder N alpha) x y := by
  have hB : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hsq : (rieszGradientEnvelope N alpha x y) ^ 2 =
      (rieszConstant N alpha * ((N : ℝ) - alpha)) ^ 2 *
        (‖x‖ ^ 2 + y ^ 2) ^ (alpha - (N : ℝ) - 1) := by
    unfold rieszGradientEnvelope
    rw [mul_pow, ← Real.rpow_natCast
      ((‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ) - 1) / 2)) 2,
      ← Real.rpow_mul hB.le]
    congr 2
    norm_num only [Nat.cast_ofNat]
    ring
  have hpow : -((N : ℝ) + 2 * energyFarPoissonOrder N alpha) / 2 =
      alpha - (N : ℝ) - 1 := by unfold energyFarPoissonOrder; ring
  have hsum : 2 * alpha - (N : ℝ) - 2 + 2 * energyFarPoissonOrder N alpha = 0 := by
    unfold energyFarPoissonOrder
    ring
  have hcancel : y ^ (2 * alpha - (N : ℝ) - 2) *
      y ^ (2 * energyFarPoissonOrder N alpha) = 1 := by
    rw [← Real.rpow_add hy, hsum, Real.rpow_zero]
  have hP : y ^ (2 * alpha - (N : ℝ) - 2) *
      poissonKernel N (energyFarPoissonOrder N alpha) x y =
      poissonConstant N (energyFarPoissonOrder N alpha) *
        (‖x‖ ^ 2 + y ^ 2) ^ (alpha - (N : ℝ) - 1) := by
    unfold poissonKernel
    rw [hpow]
    calc
      _ = poissonConstant N (energyFarPoissonOrder N alpha) *
          (y ^ (2 * alpha - (N : ℝ) - 2) * y ^ (2 * energyFarPoissonOrder N alpha)) *
            (‖x‖ ^ 2 + y ^ 2) ^ (alpha - (N : ℝ) - 1) := by ring
      _ = _ := by rw [hcancel, mul_one]
  rw [hsq]
  have hPc := (poissonConstant_pos (N := N) hs).ne'
  calc
    _ = energyFarKernelCoefficient N alpha *
        (poissonConstant N (energyFarPoissonOrder N alpha) *
          (‖x‖ ^ 2 + y ^ 2) ^ (alpha - (N : ℝ) - 1)) := by
      unfold energyFarKernelCoefficient
      field_simp [hPc]
    _ = _ := by rw [← hP]; ring

theorem rieszGradientEnvelope_sq_integrable (N : ℕ) {alpha : ℝ}
    (hs : 0 < energyFarPoissonOrder N alpha) {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : Space N => (rieszGradientEnvelope N alpha x y) ^ 2) (lebesgue N) := by
  apply ((poissonKernel_integrable N hs hy).const_mul
    (energyFarKernelCoefficient N alpha * y ^ (2 * alpha - (N : ℝ) - 2))).congr
  exact Eventually.of_forall fun x => (rieszGradientEnvelope_sq_poisson N hs x hy).symm

theorem rieszGradientEnvelope_sq_integral (N : ℕ) {alpha : ℝ}
    (hs : 0 < energyFarPoissonOrder N alpha) {y : ℝ} (hy : 0 < y) :
    (∫ x : Space N, (rieszGradientEnvelope N alpha x y) ^ 2 ∂lebesgue N) =
      energyFarKernelCoefficient N alpha * y ^ (2 * alpha - (N : ℝ) - 2) := by
  have hI := rieszGradientEnvelope_sq_integrable N hs hy
  calc
    _ = ∫ x : Space N,
        (energyFarKernelCoefficient N alpha * y ^ (2 * alpha - (N : ℝ) - 2)) *
          poissonKernel N (energyFarPoissonOrder N alpha) x y ∂lebesgue N := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => rieszGradientEnvelope_sq_poisson N hs x hy
    _ = _ := by rw [integral_const_mul, poissonKernel_integral N hs hy, mul_one]

/-- A genuine joint L1 kernel majorant at y>1; alpha<N is the exact height-tail condition. -/
theorem weightedEnvelopeEnergy_far_integrable {N : ℕ} {alpha : ℝ}
    (haN : alpha < (N : ℝ)) (ha2 : alpha < 2) :
    Integrable (weightedEnvelopeEnergyDensity (N := N) alpha)
      ((lebesgue N).prod (volume.restrict (Ioi (1 : ℝ)))) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hs := energyFarPoissonOrder_pos haN ha2
  have hB : Measurable (fun p : Space N × ℝ => ‖p.1‖ ^ 2 + p.2 ^ 2) :=
    (measurable_fst.norm.pow_const (2 : ℕ)).add (measurable_snd.pow_const (2 : ℕ))
  have hE : Measurable (fun p : Space N × ℝ => rieszGradientEnvelope N alpha p.1 p.2) := by
    exact measurable_const.mul (hB.pow_const ((alpha - (N : ℝ) - 1) / 2))
  have hM : StronglyMeasurable (weightedEnvelopeEnergyDensity (N := N) alpha) := by
    convert ((measurable_snd.pow_const (1 - alpha)).mul
      (hE.pow_const (2 : ℕ))).stronglyMeasurable using 1 <;> rfl
  apply (integrable_prod_iff' hM.aestronglyMeasurable).2
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hypos : 0 < y := zero_lt_one.trans (mem_Ioi.mp hy)
    convert (rieszGradientEnvelope_sq_integrable N hs hypos).const_mul (y ^ (1 - alpha)) using 1 <;> rfl
  · apply ((energyFar_height_weight_integrable haN).const_mul
      (energyFarKernelCoefficient N alpha)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hypos : 0 < y := zero_lt_one.trans (mem_Ioi.mp hy)
    have hrow := rieszGradientEnvelope_sq_integrable N hs hypos
    change energyFarKernelCoefficient N alpha * y ^ (alpha - (N : ℝ) - 1) =
      ∫ x : Space N, ‖y ^ (1 - alpha) * (rieszGradientEnvelope N alpha x y) ^ 2‖ ∂lebesgue N
    symm
    calc
      _ = ∫ x : Space N, y ^ (1 - alpha) * (rieszGradientEnvelope N alpha x y) ^ 2 ∂lebesgue N := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => Real.norm_of_nonneg
          (mul_nonneg (Real.rpow_nonneg hypos.le _) (sq_nonneg _))
      _ = y ^ (1 - alpha) *
          (energyFarKernelCoefficient N alpha * y ^ (2 * alpha - (N : ℝ) - 2)) := by
        rw [integral_const_mul, rieszGradientEnvelope_sq_integral N hs hypos]
      _ = energyFarKernelCoefficient N alpha * y ^ (alpha - (N : ℝ) - 1) := by
        calc
          _ = energyFarKernelCoefficient N alpha *
              (y ^ (1 - alpha) * y ^ (2 * alpha - (N : ℝ) - 2)) := by ring
          _ = _ := by rw [← Real.rpow_add hypos]; congr 2; ring

end TfcTf000.P2Fractional

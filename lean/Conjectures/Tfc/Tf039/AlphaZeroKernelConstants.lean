import Conjectures.Tfc.Tf000.Definitions
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Original alpha-zero Gamma coefficients

F040, source shape-proof Sections 2 and 3.2. The Gamma recurrence removes
the actual alpha=0 pole in the original Riesz coefficient. The continuous
extension has value one and its genuine derivative supplies the c1 in the
critical real-space expansion. No HLS inequality or optimal-constant limit
is inferred from these scalar calculations alone.

All N>=1 are included. No source limit, compactness, energy limsup or trial
improvement is supplied as an assumption. Root owns actual checks.
-/

noncomputable section
open Filter
open scoped Topology

namespace TfcTf000.AlphaZero

/-- The source's explicit omega coefficient. Its geometric polar-integral
identification is separate from the scalar Gamma calculations here. -/
def sphereCoefficient (N : ℕ) : ℝ :=
  2 * Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2)

/-- Genuine smooth extension of c_alpha*omega/alpha across alpha=0. -/
def kernelMassFactor (N : ℕ) (alpha : ℝ) : ℝ :=
  Real.Gamma (((N : ℝ) - alpha) / 2) /
    (Real.Gamma ((N : ℝ) / 2) * (2 : ℝ) ^ alpha * Real.Gamma (1 + alpha / 2))

/-- c1 is the actual derivative of the displayed smooth extension. -/
def firstCoefficient (N : ℕ) : ℝ := deriv (kernelMassFactor N) 0

private theorem realDimension_pos {N : ℕ} (hN : 1 ≤ N) : 0 < (N : ℝ) := by
  exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN

private theorem gamma_differentiableAt_pos {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ Real.Gamma s := by
  apply Real.differentiableAt_Gamma
  intro n
  exact ne_of_gt ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans_lt hs)

theorem sphereCoefficient_pos {N : ℕ} (hN : 1 ≤ N) : 0 < sphereCoefficient N := by
  unfold sphereCoefficient
  exact div_pos (mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _))
    (Real.Gamma_pos_of_pos (half_pos (realDimension_pos hN)))

theorem kernelMassFactor_zero {N : ℕ} (hN : 1 ≤ N) : kernelMassFactor N 0 = 1 := by
  have hg := (Real.Gamma_pos_of_pos (half_pos (realDimension_pos hN))).ne'
  simp [kernelMassFactor, Real.Gamma_one, hg]

/-- Exact original Riesz binding at every positive alpha, not a new prefactor. -/
theorem kernelMassFactor_eq_rieszConstant {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) :
    kernelMassFactor N alpha = rieszConstant N alpha * sphereCoefficient N / alpha := by
  have hGhalf := (Real.Gamma_pos_of_pos (half_pos (realDimension_pos hN))).ne'
  have hGa := (Real.Gamma_pos_of_pos (half_pos ha)).ne'
  have hpi := (Real.rpow_pos_of_pos Real.pi_pos ((N : ℝ) / 2)).ne'
  have htwo := (Real.rpow_pos_of_pos two_pos alpha).ne'
  have hrec : Real.Gamma (1 + alpha / 2) = (alpha / 2) * Real.Gamma (alpha / 2) := by
    rw [add_comm]
    exact Real.Gamma_add_one (half_pos ha).ne'
  unfold kernelMassFactor rieszConstant sphereCoefficient
  rw [hrec]
  field_simp [hGhalf, hGa, hpi, htwo, ha.ne'] <;> ring

theorem rieszConstant_div_alpha_eq {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) :
    rieszConstant N alpha / alpha = kernelMassFactor N alpha / sphereCoefficient N := by
  rw [kernelMassFactor_eq_rieszConstant hN ha]
  field_simp [(sphereCoefficient_pos hN).ne', ha.ne']

theorem kernelMassFactor_differentiableAt_zero {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableAt ℝ (kernelMassFactor N) 0 := by
  have hnum : DifferentiableAt ℝ
      (fun a : ℝ => Real.Gamma (((N : ℝ) - a) / 2)) 0 := by
    have harg : DifferentiableAt ℝ (fun a : ℝ => ((N : ℝ) - a) / 2) 0 := by fun_prop
    have hG : DifferentiableAt ℝ Real.Gamma (((N : ℝ) - (0 : ℝ)) / 2) := by
      simpa only [sub_zero] using gamma_differentiableAt_pos (half_pos (realDimension_pos hN))
    exact DifferentiableAt.comp (g := Real.Gamma)
      (f := fun a : ℝ => ((N : ℝ) - a) / 2) (0 : ℝ) hG harg
  have harg1 : DifferentiableAt ℝ (fun a : ℝ => 1 + a / 2) 0 := by fun_prop
  have hG1 : DifferentiableAt ℝ (fun a : ℝ => Real.Gamma (1 + a / 2)) 0 := by
    have hG : DifferentiableAt ℝ Real.Gamma (1 + (0 : ℝ) / 2) := by
      simpa only [zero_div, add_zero] using gamma_differentiableAt_pos zero_lt_one
    exact DifferentiableAt.comp (g := Real.Gamma)
      (f := fun a : ℝ => 1 + a / 2) (0 : ℝ) hG harg1
  have hpow : DifferentiableAt ℝ (fun a : ℝ => (2 : ℝ) ^ a) 0 :=
    (Real.hasStrictDerivAt_const_rpow two_pos (0 : ℝ)).hasDerivAt.differentiableAt
  have hden := (hpow.const_mul (Real.Gamma ((N : ℝ) / 2))).mul hG1
  have hden0 : Real.Gamma ((N : ℝ) / 2) * (2 : ℝ) ^ (0 : ℝ) *
      Real.Gamma (1 + (0 : ℝ) / 2) ≠ 0 := by
    simpa only [Real.rpow_zero, mul_one, zero_div, add_zero, Real.Gamma_one] using
      (Real.Gamma_pos_of_pos (half_pos (realDimension_pos hN))).ne'
  exact hnum.div hden hden0

theorem kernelMassFactor_hasDerivAt_zero {N : ℕ} (hN : 1 ≤ N) :
    HasDerivAt (kernelMassFactor N) (firstCoefficient N) 0 :=
  (kernelMassFactor_differentiableAt_zero hN).hasDerivAt

theorem kernelMassFactor_tendsto_zero {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (kernelMassFactor N) (𝓝 0) (𝓝 1) := by
  simpa only [kernelMassFactor_zero hN] using
    (kernelMassFactor_differentiableAt_zero hN).continuousAt.tendsto

/-- Actual first-order difference quotient; c1 is not a supplied jet. -/
theorem kernelMassFactor_first_order {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun a : ℝ => (kernelMassFactor N a - 1) / a)
      (𝓝[>] 0) (𝓝 (firstCoefficient N)) := by
  simpa only [zero_add, kernelMassFactor_zero hN, smul_eq_mul, div_eq_mul_inv, mul_comm] using
    (kernelMassFactor_hasDerivAt_zero hN).tendsto_slope_zero_right

theorem rieszConstant_div_alpha_tendsto {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun a : ℝ => rieszConstant N a / a)
      (𝓝[>] 0) (𝓝 (1 / sphereCoefficient N)) := by
  have hlim := (kernelMassFactor_tendsto_zero hN).div_const (sphereCoefficient N)
  have hright := hlim.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  apply hright.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (rieszConstant_div_alpha_eq hN ha).symm

theorem original_mass_coefficient_tendsto {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun a : ℝ => rieszConstant N a * sphereCoefficient N / a)
      (𝓝[>] 0) (𝓝 1) := by
  have hright := (kernelMassFactor_tendsto_zero hN).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  apply hright.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact kernelMassFactor_eq_rieszConstant hN ha

theorem original_mass_coefficient_first_order {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun a : ℝ => (rieszConstant N a * sphereCoefficient N / a - 1) / a)
      (𝓝[>] 0) (𝓝 (firstCoefficient N)) := by
  apply (kernelMassFactor_first_order hN).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [kernelMassFactor_eq_rieszConstant hN ha]

theorem rieszConstant_tendsto_zero {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (rieszConstant N) (𝓝[>] 0) (𝓝 0) := by
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim := ha.mul (rieszConstant_div_alpha_tendsto hN)
  have hzero : Tendsto (fun a : ℝ => a * (rieszConstant N a / a)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using hlim
  apply hzero.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha0 : (0 : ℝ) < a := ha
  field_simp [ha0.ne']

end TfcTf000.AlphaZero

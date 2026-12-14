import Conjectures.Tfc.Tf000.Definitions
import Conjectures.Tfc.Tf000.RieszSplitLp
import Conjectures.Tfc.Tf028.AlphaZeroCorrelation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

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
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Literal near Riesz mass and its geometric Gamma coefficient

F040, shape-proof Sections 3.2 and 4, also used by the approved strict-branch
near/far adaptation. The explicit omega is identified with N times the
actual Euclidean unit-ball volume. The near-kernel integral is computed by
Mathlib's proved polar change of variables and the genuine scalar integral.
No kernel mass, interaction estimate or source limit is postulated.
-/

noncomputable section
open MeasureTheory Set

namespace TfcTf000.AlphaZero

theorem unitBall_real_gamma {N : ℕ} (hN : 1 ≤ N) :
    (lebesgue N).real (Metric.ball (0 : Space N) 1) =
      Real.sqrt Real.pi ^ N / Real.Gamma ((N : ℝ) / 2 + 1) := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hg : 0 < Real.Gamma ((N : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hnonneg : 0 ≤ Real.sqrt Real.pi ^ N / Real.Gamma ((N : ℝ) / 2 + 1) :=
    div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hg.le
  have hvol := EuclideanSpace.volume_ball (Fin N) (0 : Space N) (1 : ℝ)
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul] at hvol
  change (volume (Metric.ball (0 : Space N) 1)).toReal = _
  rw [hvol, ENNReal.toReal_ofReal hnonneg]

/-- Geometric identification includes N=1 and retains the canonical volume. -/
theorem sphereCoefficient_eq_dimension_ballVolume {N : ℕ} (hN : 1 ≤ N) :
    sphereCoefficient N = (N : ℝ) * (lebesgue N).real (Metric.ball (0 : Space N) 1) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hg := (Real.Gamma_pos_of_pos (half_pos hn)).ne'
  have hrec := Real.Gamma_add_one (half_pos hn).ne'
  have hpow : Real.sqrt Real.pi ^ N = Real.pi ^ ((N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring
  rw [unitBall_real_gamma hN, hpow, hrec]
  unfold sphereCoefficient
  field_simp [hg, hn.ne'] <;> ring

private theorem integral_scalar_near_power {alpha : ℝ} (ha : 0 < alpha) :
    (∫ r in Ioo (0 : ℝ) 1, r ^ (alpha - 1)) = 1 / alpha := by
  have h := integral_rpow (a := (0 : ℝ)) (b := 1)
    (r := alpha - 1) (Or.inl (by linarith : -1 < alpha - 1))
  have hexp : alpha - 1 + 1 = alpha := by ring
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hexp] at h
  simpa only [Real.one_rpow, Real.zero_rpow ha.ne', sub_zero] using h

theorem rieszNear_integrable {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
    Integrable (rieszNearKernel N alpha) (lebesgue N) :=
  (rieszKernel_integrableOn_ball hN ha haN 1).integrable_indicator measurableSet_ball

/-- The actual unit-radius near kernel has exactly the original mass factor. -/
theorem rieszNear_integral {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
    (∫ x, rieszNearKernel N alpha x ∂lebesgue N) = kernelMassFactor N alpha := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let f : ℝ → ℝ := (Iio 1).indicator (fun r => rieszConstant N alpha * r ^ (alpha - (N : ℝ)))
  have hrepr : rieszNearKernel N alpha = fun x => f ‖x‖ := by
    funext x
    have hkernel := congrFun (rieszKernel_eq_norm_rpow haN) x
    by_cases hx : x ∈ Metric.ball (0 : Space N) 1
    · have hxnorm : ‖x‖ ∈ Iio (1 : ℝ) := by
        simpa only [Metric.mem_ball, dist_zero_right, mem_Iio] using hx
      simp only [rieszNearKernel, indicator_of_mem hx, f, indicator_of_mem hxnorm, hkernel]
    · have hxnorm : ‖x‖ ∉ Iio (1 : ℝ) := by
        simpa only [Metric.mem_ball, dist_zero_right, mem_Iio] using hx
      simp only [rieszNearKernel, indicator_of_notMem hx, f, indicator_of_notMem hxnorm]
  have hscalar : (∫ r in Ioi (0 : ℝ), r ^ (N - 1) * f r) =
      rieszConstant N alpha / alpha := by
    calc
      _ = ∫ r in Ioi (0 : ℝ),
          (Iio 1).indicator (fun r => rieszConstant N alpha * r ^ (alpha - 1)) r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        have hrpos : 0 < r := hr
        by_cases hr1 : r ∈ Iio (1 : ℝ)
        · simp only [f, indicator_of_mem hr1]
          rw [← Real.rpow_natCast r (N - 1), Nat.cast_sub hN, Nat.cast_one]
          calc
            r ^ ((N : ℝ) - 1) * (rieszConstant N alpha * r ^ (alpha - (N : ℝ))) =
                rieszConstant N alpha *
                  (r ^ ((N : ℝ) - 1) * r ^ (alpha - (N : ℝ))) := by ring
            _ = _ := by
              rw [← Real.rpow_add hrpos]
              congr 2
              ring
        · simp only [f, indicator_of_notMem hr1, mul_zero]
      _ = ∫ r in Ioo (0 : ℝ) 1, rieszConstant N alpha * r ^ (alpha - 1) := by
        rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
      _ = rieszConstant N alpha / alpha := by
        rw [integral_const_mul, integral_scalar_near_power ha]
        ring
  rw [hrepr, integral_fun_norm_addHaar (lebesgue N) f]
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, hscalar]
  rw [← mul_assoc, ← sphereCoefficient_eq_dimension_ballVolume hN,
    kernelMassFactor_eq_rieszConstant hN ha]
  ring

theorem rieszNear_absolute_integral {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
    (∫ x, |rieszNearKernel N alpha x| ∂lebesgue N) = kernelMassFactor N alpha := by
  have heq : (fun x => |rieszNearKernel N alpha x|) = rieszNearKernel N alpha := by
    funext x
    apply abs_of_nonneg
    by_cases hx : x ∈ Metric.ball (0 : Space N) 1
    · simpa only [rieszNearKernel, indicator_of_mem hx] using rieszKernel_nonneg ha haN x
    · simp only [rieszNearKernel, indicator_of_notMem hx, le_refl]
  rw [heq]
  exact rieszNear_integral hN ha haN

/-- Quantitative actual near-pair estimate for every L2 density. -/
theorem rieszNear_pairEnergy_bound {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) :
    |pairEnergy (rieszNearKernel N alpha) rho rho| ≤ massL2 rho * kernelMassFactor N alpha := by
  have h := pairEnergy_abs_bound_L2_L1 hrho (rieszNear_integrable hN ha haN)
  rw [rieszNear_absolute_integral hN ha haN] at h
  exact h

end TfcTf000.AlphaZero
end
end

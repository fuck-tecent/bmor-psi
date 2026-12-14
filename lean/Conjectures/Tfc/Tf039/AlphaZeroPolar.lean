import Conjectures.Tfc.Tf000.RieszSplitLp
import Conjectures.Tfc.Tf039.AlphaZeroCorrelation
import Conjectures.Tfc.Tf039.AlphaZeroKernelConstants
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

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

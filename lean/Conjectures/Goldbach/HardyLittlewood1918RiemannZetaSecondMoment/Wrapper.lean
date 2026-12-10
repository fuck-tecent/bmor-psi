import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Real Complex MeasureTheory Filter Set
open scoped Topology

namespace HardyLittlewoodWrapper

noncomputable def integrand (t : ℝ) : ℝ :=
  ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2

lemma continuous_integrand : Continuous integrand := by
  apply Continuous.pow _ 2
  apply Continuous.norm
  rw [continuous_iff_continuousAt]
  intro t
  apply (differentiableAt_riemannZeta ?_).continuousAt.comp
  · fun_prop
  · intro h
    have h' := congrArg Complex.re h
    norm_num at h'

lemma harmonic_limit :
    Tendsto (fun M : ℕ => (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) -
      Real.log (M : ℝ)) atTop (nhds Real.eulerMascheroniConstant) := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast, one_div] using Real.tendsto_harmonic_sub_log

lemma power_domination (ε T : ℝ) (hε : 0 < ε) (hT : 1 ≤ T) :
    Real.sqrt T * (1 + Real.log T) ≤
      (1 + 1 / ε) * T ^ ((1 : ℝ) / 2 + ε) := by
  have hp : 1 ≤ T ^ ε := Real.one_le_rpow hT hε.le
  have hl := Real.log_le_rpow_div (zero_le_one.trans hT) hε
  calc
    Real.sqrt T * (1 + Real.log T) ≤ Real.sqrt T * (T ^ ε + T ^ ε / ε) :=
      mul_le_mul_of_nonneg_left (add_le_add hp hl) (Real.sqrt_nonneg T)
    _ = (1 + 1 / ε) * T ^ ((1 : ℝ) / 2 + ε) := by
      rw [Real.rpow_add (zero_lt_one.trans_le hT), Real.sqrt_eq_rpow]
      ring

lemma from_core
    (hcore : ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 8 * Real.pi ≤ T →
      |(∫ t in (1 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + t * Complex.I)‖ ^ 2) -
        (T * Real.log (T / (2 * Real.pi)) +
          (2 * Real.eulerMascheroniConstant - 1) * T)| ≤
        C * Real.sqrt T * (1 + Real.log T)) :
    (letI := Classical.propDecidable;
    ∃ γ : ℝ,
      Filter.Tendsto
        (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (M : ℝ))
        Filter.atTop (nhds γ) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧
          ∀ T : ℝ, 2 ≤ T →
            |MeasureTheory.integral
                (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) T))
                (fun t : ℝ => ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) -
              T * (Real.log (T / (2 * Real.pi)) + 2 * γ - 1)| ≤
              C * (T ^ (((1 : ℝ) / 2) + ε))) := by
  classical
  refine ⟨Real.eulerMascheroniConstant, harmonic_limit, ?_⟩
  intro ε hε
  obtain ⟨C, hC, hc⟩ := hcore
  let I₀ : ℝ := ∫ t in (0 : ℝ)..1, integrand t
  let E : ℝ → ℝ := fun T => (∫ t in (0 : ℝ)..T, integrand t) -
    T * (Real.log (T / (2 * Real.pi)) + 2 * Real.eulerMascheroniConstant - 1)
  have hF : Continuous (fun T : ℝ => ∫ t in (0 : ℝ)..T, integrand t) := by
    rw [continuous_iff_continuousAt]
    intro T
    exact (continuous_integrand.integral_hasStrictDerivAt 0 T).hasDerivAt.continuousAt
  have hE : ContinuousOn E (Set.Icc 2 (8 * Real.pi)) := by
    apply hF.continuousOn.sub
    apply continuousOn_id.mul
    apply ContinuousOn.sub _ continuousOn_const
    apply ContinuousOn.add _ continuousOn_const
    apply ContinuousOn.log (continuousOn_id.div_const _)
    intro T hT
    exact ne_of_gt (div_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hT.1) (by positivity))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hE
  let K : ℝ := |I₀| + C * (1 + 1 / ε) + |B| + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro T hT
  have hT₀ : 0 ≤ T := by linarith
  have hT₁ : 1 ≤ T := by linarith
  have hp : 1 ≤ T ^ ((1 : ℝ) / 2 + ε) :=
    Real.one_le_rpow hT₁ (by linarith)
  have heq : (MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) T))
      (fun t : ℝ => ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) -
      T * (Real.log (T / (2 * Real.pi)) + 2 * Real.eulerMascheroniConstant - 1)) = E T := by
    dsimp only [E, integrand]
    rw [intervalIntegral.integral_of_le hT₀, integral_Icc_eq_integral_Ioc]
  rw [heq]
  by_cases ht : 8 * Real.pi ≤ T
  · have hsplit : (∫ t in (0 : ℝ)..T, integrand t) =
        I₀ + (∫ t in (1 : ℝ)..T, integrand t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (continuous_integrand.intervalIntegrable 0 1)
        (continuous_integrand.intervalIntegrable 1 T)).symm
    have hmain : T * (Real.log (T / (2 * Real.pi)) +
        2 * Real.eulerMascheroniConstant - 1) =
      T * Real.log (T / (2 * Real.pi)) +
        (2 * Real.eulerMascheroniConstant - 1) * T := by ring
    have hbound : |E T| ≤ |I₀| + C * Real.sqrt T * (1 + Real.log T) := by
      dsimp only [E]
      rw [hsplit, hmain, add_sub_assoc]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (hc ht))
    have hpower := mul_le_mul_of_nonneg_left (power_domination ε T hε hT₁) hC.le
    have hconst := mul_le_mul_of_nonneg_left hp (abs_nonneg I₀)
    have hmore : |I₀| + C * (1 + 1 / ε) ≤ K := by dsimp [K]; linarith [abs_nonneg B]
    calc
      |E T| ≤ (|I₀| + C * (1 + 1 / ε)) * T ^ ((1 : ℝ) / 2 + ε) := by
        nlinarith only [hbound, hpower, hconst]
      _ ≤ K * T ^ ((1 : ℝ) / 2 + ε) :=
        mul_le_mul_of_nonneg_right hmore (Real.rpow_nonneg hT₀ _)
  · have hbound : |E T| ≤ B := by
      simpa only [Real.norm_eq_abs] using hB T ⟨hT, le_of_lt (lt_of_not_ge ht)⟩
    have hBK : B ≤ K := by
      dsimp [K]
      linarith [le_abs_self B, abs_nonneg I₀, mul_nonneg hC.le (show 0 ≤ 1 + 1 / ε by positivity)]
    exact hbound.trans (hBK.trans (le_mul_of_one_le_right hK.le hp))

end HardyLittlewoodWrapper

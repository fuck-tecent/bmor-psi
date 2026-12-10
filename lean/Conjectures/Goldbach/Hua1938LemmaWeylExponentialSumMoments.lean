import Conjectures.Goldbach.HardyLittlewood1922WaringAsymptoticMajorMinor.HuaMoment
import Mathlib
open MeasureTheory
theorem Conjectures.Goldbach.Hua1938LemmaWeylExponentialSumMoments : (letI := Classical.propDecidable;
∀ k j : ℕ, 1 ≤ j → j ≤ k →
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 1 ≤ N →
        MeasureTheory.integral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
          (fun α : ℝ =>
            ‖Finset.sum (Finset.Icc 1 N) (fun n : ℕ =>
              Complex.exp (2 * Real.pi * Complex.I * (α * ((n : ℝ) ^ k))))‖ ^ (2 ^ j)) ≤
          C * ((N : ℝ) ^ (((2 ^ j : ℕ) : ℝ) - (j : ℝ) + ε))) := by
  intro k j hj hjk ε hε
  obtain ⟨C,hC,H⟩ := AnalyticNumberTheory.ExponentialSums.hua_lemma_step (hj.trans hjk) hj hjk hε
  refine ⟨C,hC,?_⟩
  intro N _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,
    mul_assoc,mul_left_comm,mul_comm] using H N
import Main
import Conjectures.Goldbach.KcDeviationExceptionSqrtLog.Core.PowerSaving
import Conjectures.Goldbach.KcDeviationExceptionSqrtLog.Consumer

theorem Conjectures.Goldbach.KcDeviationExceptionSqrtLog : (
by
  classical
  exact
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ X : ℝ, 3 ≤ X → ((Finset.Icc 4 (Nat.floor X)).filter (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)).card ≤ C * Real.sqrt X * Real.exp (-c * Real.sqrt (Real.log X))
) := by
  classical
  obtain ⟨C, hC, hdyadic⟩ := Goldbach.goldbach_power_saving LFunction_eq_zero_re
  apply SqrtLogPostprocess.sqrt_log_of_dyadic C hC
  intro D hD
  have hset : SqrtLogPostprocess.dyadicExceptional D = Goldbach.sumFailures D := by
    apply Finset.ext
    intro n
    simp only [SqrtLogPostprocess.dyadicExceptional, Finset.mem_filter,
      Finset.mem_Icc, Goldbach.Exc.mem_sumFailures]
  rw [hset]
  exact hdyadic D hD

import Main
import Conjectures.Goldbach.KcDeviationGlobalFormV2.Core.DeviationPowerSaving
import Conjectures.Goldbach.KcDeviationGlobalFormV2.GlobalCount

theorem Conjectures.Goldbach.KcDeviationGlobalFormV2 : (
by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let R := fun n : ℕ => ∑ p ∈ Finset.range (n+1), w p * w (n-p); let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ γ : ℝ, 0 < γ → γ < 1/2 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ X : ℝ, 4 ≤ X → ((Finset.Icc 4 (Nat.floor X)).filter (fun n : ℕ => Even n ∧ |R n - (n : ℝ) * S n| > (n : ℝ) * Real.exp (-(Real.log (n : ℝ)) ^ γ))).card ≤ C * Real.sqrt X * Real.exp (-c * Real.sqrt (Real.log X * Real.log (Real.log X)))
) := by
  classical
  exact Goldbach.GlobalDeviation.global_of_signed
    (Goldbach.GlobalDeviation.deviation_power_saving 1 (Or.inl rfl) LFunction_eq_zero_re)
    (Goldbach.GlobalDeviation.deviation_power_saving (-1) (Or.inr rfl) LFunction_eq_zero_re)

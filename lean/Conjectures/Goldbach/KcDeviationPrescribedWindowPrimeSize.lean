import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationPrescribedWindowPrimeSize.MainAssembly

theorem Conjectures.Goldbach.KcDeviationPrescribedWindowPrimeSize : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ (ε : ℝ), 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ), Even M → C ≤ (M : ℝ) → ∃ (r p q p' q' : ℕ), Nat.Prime r ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime p' ∧ Nat.Prime q' ∧ (r : ℝ) ≤ (Real.log (M : ℝ)) ^ (5 + ε) ∧ p + q + 2 * r ^ 2 = M ∧ (p : ℝ) ≤ Real.sqrt (M : ℝ) * (Real.log (M : ℝ)) ^ (15 / 2 + ε) ∧ p' + q' = M + 2 * r ^ 2 ∧ (p' : ℝ) ≤ Real.sqrt (M : ℝ) * (Real.log (M : ℝ)) ^ (15 / 2 + ε)) :=
  KcPWPS.main_of_grh LFunction_eq_zero_re

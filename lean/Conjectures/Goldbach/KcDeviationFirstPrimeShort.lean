import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationFirstPrimeShort.MainTheorem

theorem Conjectures.Goldbach.KcDeviationFirstPrimeShort : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℤ => 2 * C2 * ∏ p ∈ (n.toNat).primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∃ C : ℝ, 0 < C ∧ ∀ (N ϑ : ℝ), 3 ≤ N → N ^ (-1/10 : ℝ) ≤ ϑ → ϑ ≤ 1 → ∀ (a d : ℤ) (m : ℕ), d ≠ 0 → (((Finset.range m).filter (fun k : ℕ => let n := a + d * (k : ℤ); N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧ ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ (n : ℝ) ∧ |(∑ t ∈ Finset.range (n.toNat + 1), if ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)) then w t * w (n.toNat - t) else 0) - (hi - lo) * S n| > ϑ * (n : ℝ) * S n)).card : ℝ) ≤ C * (1 / ϑ ^ 2) * (Real.log (2 / ϑ)) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3) := by
  exact KcFirstPrimeShort.kc_deviation_first_prime_short_under_grh
    (fun d _ ψ _ s hs0 hs1 hz => LFunction_eq_zero_re d ψ s hs0 hs1 hz)

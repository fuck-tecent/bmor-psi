import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Basic.Real.Basic

/- Independent counterexample to the task based on the criterion in Our-Proof/The-global-1-plus-2-Goldbach-conjecture,
   section-4/zenodo-v1-numeric-lean/lean/Section4/ArithmeticSieve.lean, line 68,
   revision e4aa0464dba2d3c313ac80a23d45e551191ef868. -/

theorem Conjectures.Cuts.Refutef9530b9c033941aa74e18550 : ¬ (by
  classical
  exact ∀ (z : ℝ) (m q : ℕ), m ≠ 0 →
    q ∈ m.primeFactors.filter (fun (p : ℕ) => z < (p : ℝ) ∧ p ^ 2 ∣ m) ↔
      q.Prime ∧ z < (q : ℝ) ∧ 2 ≤ m.factorization q) := by
  intro h
  have bad := (h 0 0 0).mp (fun hn => (hn rfl).elim)
  exact Nat.not_prime_zero bad.1

import Mathlib

theorem Conjectures.TwinPrimes.Edge168Detect : (by
  classical
  exact
    ∀ (S : Finset ℕ) (w : ℕ → ℝ) (c : ℕ → ℕ), 0 < (∑ n ∈ S, (w n)^2 * ((c n : ℝ)-1)) → ∃ n ∈ S, w n ≠ 0 ∧ 2 ≤ c n) := by
  intro S w c hpos
  by_contra hcon
  push_neg at hcon
  have hle : (∑ n ∈ S, (w n) ^ 2 * ((c n : ℝ) - 1)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro n hn
    by_cases hw : w n = 0
    · simp [hw]
    · have hc := hcon n hn hw
      have h1 : c n ≤ 1 := by omega
      have h2 : (c n : ℝ) ≤ 1 := by exact_mod_cast h1
      have h3 : (0 : ℝ) ≤ (w n) ^ 2 := sq_nonneg _
      nlinarith
  linarith

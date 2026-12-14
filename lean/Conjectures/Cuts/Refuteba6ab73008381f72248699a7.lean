import Mathlib

theorem Conjectures.Cuts.Refuteba6ab73008381f72248699a7 : ¬ (by
  classical
  exact
    ∃ K : ℝ, 0 < K ∧ ∀ a b c d : ℕ, 0<a → 0<b → 0<c → 0<d →
      Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 →
    ∀ m : ℕ, 2 ≤ m → a^7+m*b^7=c^7+m*d^7 → a≠c →
      Real.log ((max (max a b) (max c d)):ℝ) ≤
        K*(1+Real.log ((∏ p ∈ m.primeFactors,p:ℕ):ℝ)) + Real.log (m:ℝ)) := by
  rintro ⟨K, _, h⟩
  let B : ℝ := K*(1+Real.log ((∏ p ∈ (128 : ℕ).primeFactors, p : ℕ) : ℝ)) +
    Real.log (128 : ℝ)
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp B + 2)
  have hn2 : 2 < n := by
    exact_mod_cast (show (2 : ℝ) < n by linarith [Real.exp_pos B])
  have hb := h 2 n (2*n) 1 (by decide) (by omega) (by omega) (by decide)
    (by simp) 128 (by decide) (by ring) (by omega)
  let M := max (max 2 n) (max (2*n) 1)
  have hnm : n ≤ M := le_trans (le_max_right 2 n) (le_max_left _ _)
  have ht : Real.exp B < (M : ℝ) := by
    have hnm' : (n : ℝ) ≤ M := by exact_mod_cast hnm
    linarith
  apply not_lt_of_ge hb
  simpa only [M, B, Nat.cast_max, Nat.cast_ofNat] using (Real.lt_log_iff_exp_lt ((Real.exp_pos B).trans ht)).2 ht

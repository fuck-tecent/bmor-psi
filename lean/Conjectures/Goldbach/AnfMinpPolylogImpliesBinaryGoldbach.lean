import Mathlib

theorem Conjectures.Goldbach.AnfMinpPolylogImpliesBinaryGoldbach :
    (∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ n : ℕ, 3 ≤ n →
        ∃ p : ℕ, p.Prime ∧ p ≤ 2 * n ∧ (2 * n - p).Prime ∧
          (p : ℝ) ≤ C * (Real.log ((2 * n : ℕ) : ℝ)) ^ A) →
    (∀ n : ℕ, 2 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * n = p + q) := by
  rintro ⟨C, A, hC, hA, h⟩ n hn
  rcases Nat.lt_or_ge n 3 with hlt | hge
  · have hn2 : n = 2 := by omega
    subst hn2
    exact ⟨2, 2, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨p, hp, hle, hq, -⟩ := h n hge
    exact ⟨p, 2 * n - p, hp, hq, by omega⟩

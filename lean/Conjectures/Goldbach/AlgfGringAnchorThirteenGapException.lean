import Mathlib

theorem Conjectures.Goldbach.AlgfGringAnchorThirteenGapException : (by
  classical
  exact (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 13 < q ∧ 13 < r ∧ q < 23 ∧ r < 23 ∧ q + r = 23 + 13) ∧
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 13 < q ∧ 13 < r ∧ q < 29 ∧ r < 29 ∧ q + r = 29 + 13) ∧
    (¬ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 13 < q ∧ 13 < r ∧ q < 31 ∧ r < 31 ∧ q + r = 31 + 13)) := by
  classical
  refine ⟨⟨17, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num⟩,
    ⟨19, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num⟩, ?_⟩
  rintro ⟨q, r, hq, hr, hq13, hr13, hq31, hr31, hsum⟩
  interval_cases q <;> interval_cases r <;> norm_num at *

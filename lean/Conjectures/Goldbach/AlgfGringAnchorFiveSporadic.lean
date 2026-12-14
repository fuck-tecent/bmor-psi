import Mathlib

theorem Conjectures.Goldbach.AlgfGringAnchorFiveSporadic : (by
  classical
  exact (¬ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 5 < q ∧ 5 < r ∧ q < 7 ∧ r < 7 ∧ q + r = 7 + 5) ∧
    (¬ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 5 < q ∧ 5 < r ∧ q < 11 ∧ r < 11 ∧ q + r = 11 + 5)) := by
  constructor
  · rintro ⟨q, r, hq, hr, h1, h2, h3, h4, h5⟩
    interval_cases q <;> norm_num at hq
  · rintro ⟨q, r, hq, hr, h1, h2, h3, h4, h5⟩
    interval_cases q <;> norm_num at hq
    interval_cases r <;> norm_num at hr
    omega

import Mathlib

theorem Conjectures.Cuts.Refute12f2580779c79ba00edbfff5 : ¬ (by
  classical
  exact (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p + q = 16 ∧ 16 < 3 * p ∧ 3 * q < 32) ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p + q = 44 ∧ 44 < 3 * p ∧ 3 * q < 88)) := by
  classical
  intro h
  exact h.1 ⟨11, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

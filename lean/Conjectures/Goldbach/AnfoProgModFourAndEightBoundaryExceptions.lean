import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime

theorem Conjectures.Goldbach.AnfoProgModFourAndEightBoundaryExceptions : (by
  classical
  exact
    (∀ p : ℕ, p.Prime → p % 4 = 1 → 5 ≤ p) ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 1 ∧ q % 4 = 1 ∧ p + q = 62) ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 8 = 7 ∧ q % 8 = 7 ∧ p + q = 166)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp h
    have := hp.two_le
    omega
  · rintro ⟨p, q, hp, hq, h1, h2, h3⟩
    have lock (r : ℕ) (hr : r.Prime) (hmod : r % 4 = 1) (hbound : r ≤ 62) :
        r = 5 ∨ r = 13 ∨ r = 17 ∨ r = 29 ∨ r = 37 ∨ r = 41 ∨ r = 53 ∨ r = 61 := by
      have no : r ≠ 1 ∧ r ≠ 9 ∧ r ≠ 21 ∧ r ≠ 25 ∧ r ≠ 33 ∧ r ≠ 45 ∧ r ≠ 49 ∧ r ≠ 57 := by
        repeat' first | constructor | (intro he; subst r; norm_num at hr)
      omega
    have hg := lock p hp h1 (by omega)
    have hh := lock q hq h2 (by omega)
    omega
  · rintro ⟨p, q, hp, hq, h1, h2, h3⟩
    have lock (r : ℕ) (hr : r.Prime) (hmod : r % 8 = 7) (hbound : r ≤ 166) :
        r = 7 ∨ r = 23 ∨ r = 31 ∨ r = 47 ∨ r = 71 ∨ r = 79 ∨ r = 103 ∨ r = 127 ∨ r = 151 := by
      have no : r ≠ 15 ∧ r ≠ 39 ∧ r ≠ 55 ∧ r ≠ 63 ∧ r ≠ 87 ∧ r ≠ 95 ∧ r ≠ 111 ∧ r ≠ 119 ∧ r ≠ 135 ∧ r ≠ 143 ∧ r ≠ 159 := by
        repeat' first | constructor | (intro he; subst r; norm_num at hr)
      omega
    have hg := lock p hp h1 (by omega)
    have hh := lock q hq h2 (by omega)
    omega

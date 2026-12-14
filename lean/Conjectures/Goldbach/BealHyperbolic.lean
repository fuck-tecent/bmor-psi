import Mathlib

theorem Conjectures.Goldbach.BealHyperbolic : (by
  classical
  exact
    ∀ a b c : ℕ, 3 ≤ a → 3 ≤ b → 3 ≤ c → (4 ≤ a ∨ 4 ≤ b ∨ 4 ≤ c) → 1/(a : ℝ) + 1/(b : ℝ) + 1/(c : ℝ) ≤ 11/12) := by
  intro a b c ha hb hc h
  have bound (m n : ℕ) (hm : 0 < m) (h : m ≤ n) :
      1 / (n : ℝ) ≤ 1 / (m : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hm) (by exact_mod_cast h)
  have ha' := bound 3 a (by decide) ha
  have hb' := bound 3 b (by decide) hb
  have hc' := bound 3 c (by decide) hc
  rcases h with h | h | h
  · linarith [bound 4 a (by decide) h]
  · linarith [bound 4 b (by decide) h]
  · linarith [bound 4 c (by decide) h]

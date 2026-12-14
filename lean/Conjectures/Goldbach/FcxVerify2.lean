import Mathlib

theorem Conjectures.Goldbach.FcxVerify2 : (by
  classical
  exact
    let sol := fun (x a y b z c : ℕ) =>
      0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      a*b + b*c + c*a < a*b*c ∧ Nat.Coprime x y ∧
      x^a ≤ y^b ∧ x^a + y^b = z^c
    sol 17 7 76271 3 21063928 2 ∧
    sol 1414 3 2213459 2 65 7 ∧
    sol 9262 3 15312283 2 113 7 ∧
    sol 43 8 96222 3 30042907 2 ∧
    sol 33 8 1549034 2 15613 3) := by
  intro sol
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num [sol] | (simp only [sol]; decide)

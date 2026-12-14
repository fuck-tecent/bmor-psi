import Mathlib

theorem Conjectures.Goldbach.FcxVerify1 : (by
  classical
  exact
    let sol := fun (x a y b z c : ℕ) =>
      0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      a*b + b*c + c*a < a*b*c ∧ Nat.Coprime x y ∧
      x^a ≤ y^b ∧ x^a + y^b = z^c
    sol 1 7 2 3 3 2 ∧
    sol 2 5 7 2 3 4 ∧
    sol 13 2 7 3 2 9 ∧
    sol 2 7 17 3 71 2 ∧
    sol 3 5 11 4 122 2) := by
  intro sol
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | norm_num [sol] | (simp only [sol]; decide)

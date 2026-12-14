import Mathlib

theorem Conjectures.Goldbach.FcxUnique : (by
  classical
  exact
    let sol := fun (x a y b z c : ℕ) =>
      0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      a*b + b*c + c*a < a*b*c ∧ Nat.Coprime x y ∧
      x^a ≤ y^b ∧ x^a + y^b = z^c
    ∀ x a y b z c : ℕ, sol x a y b z c → (3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c) ∨ (a = 2 ∧ 3 ≤ b ∧ 3 ≤ c) ∨
    (3 ≤ a ∧ b = 2 ∧ 3 ≤ c) ∨ (3 ≤ a ∧ 3 ≤ b ∧ c = 2)) := by
  intro sol x a y b z c h
  simp only [sol] at h
  obtain ⟨-, -, -, ha, hb, hc, hh, -⟩ := h
  rcases Nat.eq_or_lt_of_le ha with rfl | ha' <;> rcases Nat.eq_or_lt_of_le hb with rfl | hb' <;>
    rcases Nat.eq_or_lt_of_le hc with rfl | hc' <;> first | omega | (clear hh; omega) | nlinarith

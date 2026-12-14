import Mathlib

theorem Conjectures.Goldbach.AgfGringParallelogramQuadraticSolution : (by
  classical
  exact ∀ (H : Type) [AddCommGroup H] (a : H),
    let f : ℕ → H := fun n => (n ^ 2) • a
    (f 0 = 0) ∧
    (∀ p q : ℕ, q ≤ p → f (p + q) + f (p - q) = (2 : ℕ) • f p + (2 : ℕ) • f q)) := by
  intro H _ a f
  refine ⟨by simp [f], ?_⟩
  intro p q hqp
  show (p + q) ^ 2 • a + (p - q) ^ 2 • a = (2 : ℕ) • (p ^ 2 • a) + (2 : ℕ) • (q ^ 2 • a)
  rw [smul_smul, smul_smul, ← add_smul, ← add_smul]
  congr 1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqp
  rw [Nat.add_sub_cancel_left]
  ring

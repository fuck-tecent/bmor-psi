import Mathlib

theorem Conjectures.Goldbach.R20GoldbachGraphAdjacencySymm : (by
    classical
    exact ∀ (a b : ℕ),
      (Odd ((a + b) / 2) ∧ ((a + b) / 2).Prime ∧
        Odd (Nat.dist a b / 2) ∧ (Nat.dist a b / 2).Prime) →
      (Odd ((b + a) / 2) ∧ ((b + a) / 2).Prime ∧
        Odd (Nat.dist b a / 2) ∧ (Nat.dist b a / 2).Prime)) := by
  intro a b h
  simpa [Nat.add_comm, Nat.dist_comm] using h

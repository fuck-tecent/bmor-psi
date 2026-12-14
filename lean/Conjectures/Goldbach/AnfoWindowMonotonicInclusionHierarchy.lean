import Mathlib.Data.Nat.Basic

theorem Conjectures.Goldbach.AnfoWindowMonotonicInclusionHierarchy : (by
  classical
  exact ∀ n p : ℕ, 10 ≤ n → p ≤ n →
    (10 * (n - p) < n → 8 * (n - p) < n) ∧
    (8 * (n - p) < n → 5 * (n - p) < n) ∧
    (5 * (n - p) < n → 3 * (n - p) < n) ∧
    ((n - p) ^ 3 ≤ n ^ 2 → (n - p) ^ 4 ≤ n ^ 3)) := by
  intro n p hn hp
  refine ⟨by omega,by omega,by omega,?_⟩
  intro h
  exact Nat.mul_le_mul h (Nat.sub_le n p)

import Mathlib

theorem Conjectures.Goldbach.FctCover : (by
  classical
  exact ∀ (a b c : ℕ) (S : Finset (ℕ × ℕ × ℕ)) (M : Finset ℕ),
    (∀ t ∈ S, ∃ m ∈ M, 1 < m ∧ (t.1 ^ a + t.2.1 ^ b) % m ≠ t.2.2 ^ c % m) →
    ∀ x y z : ℕ, (x, y, z) ∈ S → x ^ a + y ^ b ≠ z ^ c) := by
  classical
  intro a b c S M h x y z hS heq
  obtain ⟨m, hM, hm1, hm⟩ := h (x, y, z) hS
  exact hm (by rw [heq])

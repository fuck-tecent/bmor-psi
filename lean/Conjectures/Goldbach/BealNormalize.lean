import Mathlib

theorem Conjectures.Goldbach.BealNormalize : (by
  classical
  exact
    ∀ x a T : ℕ, 0 < x → 3 ≤ a → x^a ≤ T → x ≤ T ∧ ∃ d : ℕ, 3 ≤ d ∧ d ≤ max 3 T ∧ x^d=x^a) := by
  intro x a T hx ha hT
  have hxa : x ≤ x ^ a := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ a := Nat.pow_le_pow_right hx (by omega)
  refine ⟨le_trans hxa hT, ?_⟩
  by_cases h1 : x = 1
  · subst h1
    exact ⟨3, le_refl 3, le_max_left 3 T, by simp⟩
  · have hx2 : 2 ≤ x := by omega
    have h2a : ∀ k : ℕ, k < 2 ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ]; omega
    have h2x : 2 ^ a ≤ x ^ a := Nat.pow_le_pow_left hx2 a
    have haT : a ≤ T := le_of_lt (lt_of_lt_of_le (h2a a) (le_trans h2x hT))
    exact ⟨a, ha, le_max_of_le_right haT, rfl⟩

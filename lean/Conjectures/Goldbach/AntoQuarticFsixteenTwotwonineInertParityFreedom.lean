import Mathlib

theorem Conjectures.Goldbach.AntoQuarticFsixteenTwotwonineInertParityFreedom : (by
  classical
  exact
    let nm229 : ℤ → ℤ → ℤ → ℤ → ℤ := fun a b c d =>
      a ^ 4 - 3 * a ^ 3 * d + 3 * a ^ 2 * b * c + 4 * a ^ 2 * b * d + 2 * a ^ 2 * c ^ 2 +
      3 * a ^ 2 * d ^ 2 - a * b ^ 3 - 4 * a * b ^ 2 * c - 3 * a * b * c * d - 5 * a * b * d ^ 2 +
      a * c ^ 3 + a * c ^ 2 * d + 4 * a * c * d ^ 2 - a * d ^ 3 + b ^ 4 + 3 * b ^ 2 * c * d +
      2 * b ^ 2 * d ^ 2 - b * c ^ 3 - 4 * b * c ^ 2 * d + b * d ^ 3 + c ^ 4 - c * d ^ 3 + d ^ 4
    (∀ a b c d : ℤ, ¬ (Even a ∧ Even b ∧ Even c ∧ Even d) ↔ Odd (nm229 a b c d)) ∧
    (∀ u v w z : ℤ, ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ,
      ¬ (Even a₁ ∧ Even b₁ ∧ Even c₁ ∧ Even d₁) ∧
      ¬ (Even a₂ ∧ Even b₂ ∧ Even c₂ ∧ Even d₂) ∧
      a₁ + a₂ = u ∧ b₁ + b₂ = v ∧ c₁ + c₂ = w ∧ d₁ + d₂ = z)) := by
  constructor
  · intro a b c d
    simp only [← ZMod.intCast_eq_zero_iff_even, ← ZMod.intCast_eq_one_iff_odd]
    push_cast
    generalize (a : ZMod 2) = A
    generalize (b : ZMod 2) = B
    generalize (c : ZMod 2) = C
    generalize (d : ZMod 2) = D
    revert A B C D
    decide +kernel
  · intro u v w z
    refine ⟨1, v-1, w, z, u-1, 1, 0, 0, ?_, ?_, by ring, by ring, by ring, by ring⟩
    · exact fun h => (by norm_num : ¬ Even (1 : ℤ)) h.1
    · exact fun h => (by norm_num : ¬ Even (1 : ℤ)) h.2.1

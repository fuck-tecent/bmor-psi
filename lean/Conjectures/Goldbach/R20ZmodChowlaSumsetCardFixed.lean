import Mathlib

open scoped Pointwise

theorem Conjectures.Goldbach.R20ZmodChowlaSumsetCardFixed : (by
    classical
    exact ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (_ : A.Nonempty) (_ : 0 ∈ B)
      (_ : ∀ b ∈ B, b ≠ 0 → IsUnit b),
      (Finset.image₂ (· + ·) A B).card ≥ min p (A.card + B.card - 1)) := by
  classical
  intro p _ A B hA h0B _
  have heq : A + B = Finset.image₂ (· + ·) A B := rfl
  rw [← heq]
  exact ZMod.cauchy_davenport (Fact.out : p.Prime) hA ⟨0, h0B⟩

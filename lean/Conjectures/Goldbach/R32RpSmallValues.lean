import Mathlib

theorem Conjectures.Goldbach.R32RpSmallValues : (by
    classical
    have rP : ℕ → ℕ := fun n =>
      ((Finset.Icc 2 n ×ˢ Finset.Icc 2 n).filter (fun x : ℕ × ℕ =>
        x.1 ≤ x.2 ∧ x.1.Prime ∧ x.2.Prime ∧ x.1 + x.2 = n)).card
    exact rP 4 = 1 ∧ rP 6 = 1 ∧ rP 8 = 1 ∧ rP 12 = 1 ∧ rP 10 = 2) := by
  intro rP
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only [rP]; decide)

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Gs08PeriodShift : (by
  classical
  exact
    let H := fun (p : ℕ) (a d t : ℝ) => ∃ z : ℤ, |(p:ℝ)*t-a-z| ≤ d; ∀ (p : ℕ) (a d : ℝ), ∀ t : ℝ, ∀ j : ℤ, H p a d (t+j) ↔ H p a d t) := by
  intro H p a d t j
  unfold H
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z - (p : ℤ) * j, ?_⟩
    push_cast
    ring_nf at hz ⊢
    exact hz
  · rintro ⟨z, hz⟩
    refine ⟨z + (p : ℤ) * j, ?_⟩
    push_cast
    ring_nf at hz ⊢
    exact hz

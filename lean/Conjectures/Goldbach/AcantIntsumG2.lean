import Mathlib

open scoped Pointwise

theorem Conjectures.Goldbach.AcantIntsumG2 : (by
  classical
  exact ∀ A B : Finset ℤ, A.Nonempty → B.Nonempty → A.card + B.card - 1 ≤ ((A ×ˢ B).image (fun x : ℤ × ℤ => x.1 + x.2)).card) := by
  intro A B hA hB
  have h : A.card + B.card - 1 ≤ (A + B).card :=
    cauchy_davenport_add_of_linearOrder_isCancelAdd hA hB
  first
  | exact h
  | (rw [Finset.add_def] at h; exact h)
  | (convert h using 2)
  | (rw [Finset.add_def] at h; convert h using 2)

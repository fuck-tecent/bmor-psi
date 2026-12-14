import Mathlib

theorem Conjectures.Goldbach.AcantBasisS08 : (by
  classical
  exact ∀ (A : Finset ℤ) (h : ℕ), (Fintype.piFinset (fun _ : Fin h => A)).card = A.card ^ h) := by
  intro A h
  rw [Fintype.card_piFinset]
  simp

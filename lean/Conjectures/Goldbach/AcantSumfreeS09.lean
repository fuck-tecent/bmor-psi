import Mathlib

theorem Conjectures.Goldbach.AcantSumfreeS09 : (by
  classical
  exact ∀ (n : ℕ) (A : Finset ℕ), A ⊆ Finset.Ioo n (2*n) → (∀ x ∈ A, ∀ y ∈ A, x+y ∉ A)) := by
  intro n A hA x hx y hy hxy
  have hxI := Finset.mem_Ioo.mp (hA hx)
  have hyI := Finset.mem_Ioo.mp (hA hy)
  have hxyI := Finset.mem_Ioo.mp (hA hxy)
  omega

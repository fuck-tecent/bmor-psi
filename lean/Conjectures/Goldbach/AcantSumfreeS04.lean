import Mathlib

theorem Conjectures.Goldbach.AcantSumfreeS04 : (by
  classical
  exact ∀ n : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc (n/2+1) n → (∀ x ∈ A, ∀ y ∈ A, x+y ∉ A)) := by
  classical
  intro n A hA x hx y hy hxy
  have hx' := (Finset.mem_Icc.mp (hA hx)).1
  have hy' := (Finset.mem_Icc.mp (hA hy)).1
  have hxy' := (Finset.mem_Icc.mp (hA hxy)).2
  omega

import Mathlib

theorem Conjectures.Goldbach.AcantReprG2 : (by
  classical
  exact ∀ A B : Finset ℤ, ∀ n : ℤ, ((A ×ˢ B).filter (fun x : ℤ × ℤ => x.1+x.2=n)).card = ((B ×ˢ A).filter (fun x : ℤ × ℤ => x.1+x.2=n)).card) := by
  classical
  intro A B n
  apply Finset.card_nbij' Prod.swap Prod.swap
  · rintro ⟨a,b⟩ h
    simpa [Finset.mem_filter, Finset.mem_product, and_comm, add_comm] using h
  · rintro ⟨b,a⟩ h
    simpa [Finset.mem_filter, Finset.mem_product, and_comm, add_comm] using h
  · intro x _
    exact Prod.swap_swap x
  · intro x _
    exact Prod.swap_swap x

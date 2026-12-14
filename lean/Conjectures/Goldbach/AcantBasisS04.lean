import Mathlib



theorem Conjectures.Goldbach.AcantBasisS04 : (by
  classical
  exact ∀ A B : Finset ℤ, ∀ h : ℕ, A ⊆ B → ((Fintype.piFinset (fun _ : Fin (h) => (A))).image (fun f : Fin (h) → ℤ => ∑ j, f j)) ⊆ ((Fintype.piFinset (fun _ : Fin (h) => (B))).image (fun f : Fin (h) → ℤ => ∑ j, f j))) := by
  classical
  intro A B h hAB
  apply Finset.image_mono
  intro f hf
  exact Fintype.mem_piFinset.mpr fun i => hAB (Fintype.mem_piFinset.mp hf i)

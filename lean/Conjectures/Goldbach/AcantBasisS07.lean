import Mathlib

theorem Conjectures.Goldbach.AcantBasisS07 : (by
  classical
  exact ∀ h : ℕ, 1 ≤ h → ((Fintype.piFinset (fun _ : Fin (h) => ((∅ : Finset ℤ)))).image (fun f : Fin (h) → ℤ => ∑ j, f j)) = ∅) := by
  classical
  simp [Finset.ext_iff, Finset.mem_image, Finset.mem_product, Finset.mem_inter] <;> tauto

import Mathlib

theorem Conjectures.Goldbach.AcantSumfreeG4 : (by
  classical
  exact ∀ (A : Finset ℤ) (t : ℤ), t ≠ 0 → (∀ x ∈ A, ∀ y ∈ A, x+y ∉ A) → (∀ x ∈ A.image (fun x => t*x), ∀ y ∈ A.image (fun x => t*x), x+y ∉ A.image (fun x => t*x))) := by
  intro A t ht hA x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨c, hc, hc'⟩ := Finset.mem_image.mp hxy
  have hcab : c = a + b := mul_left_cancel₀ ht (hc'.trans (mul_add t a b).symm)
  subst hcab
  exact hA a ha b hb hc

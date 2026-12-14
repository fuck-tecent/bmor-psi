import Mathlib

theorem Conjectures.Goldbach.AcantSumfreeS01 : (by
  classical
  exact ∀ A : Finset ℤ, (∀ x ∈ A, ∀ y ∈ A, x+y ∉ A) ↔ A ∩ (((A) ×ˢ (A)).image (fun x : ℤ × ℤ => x.1+x.2)) = ∅) := by
  classical
  intro A
  constructor
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_product] at hz
    obtain ⟨hzA, ⟨x, y⟩, ⟨hx, hy⟩, hf⟩ := hz
    rw [← hf] at hzA
    exact h x hx y hy hzA
  · intro h x hx y hy hxy
    have hmem : x + y ∈ A ∩ (((A) ×ˢ (A)).image (fun z : ℤ × ℤ => z.1 + z.2)) := by
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_product]
      exact ⟨hxy, ⟨(x, y), ⟨hx, hy⟩, rfl⟩⟩
    rw [h] at hmem
    exact Finset.notMem_empty _ hmem

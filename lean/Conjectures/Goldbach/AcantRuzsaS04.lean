import Mathlib

theorem Conjectures.Goldbach.AcantRuzsaS04 :
    (by
      classical
      exact ∀ A : Finset ℤ, A.Nonempty → (0 : ℤ) ∈ (((A) ×ˢ (A)).image (fun x : ℤ × ℤ => x.1-x.2))) := by
  intro A hA
  obtain ⟨a, ha⟩ := hA
  exact Finset.mem_image.mpr ⟨(a, a), by simp [ha], by simp⟩

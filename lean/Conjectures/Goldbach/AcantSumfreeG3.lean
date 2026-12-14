import Mathlib

theorem Conjectures.Goldbach.AcantSumfreeG3 : (by
  classical
  exact ∀ A : Finset ℤ, (∀ x ∈ A, ∀ y ∈ A, x+y ∉ A) → (∀ x ∈ A.image (fun x => -x), ∀ y ∈ A.image (fun x => -x), x+y ∉ A.image (fun x => -x))) := by
  classical
  intro A hA x hx y hy hxy
  obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, hby⟩ := Finset.mem_image.mp hy
  obtain ⟨c, hc, hcz⟩ := Finset.mem_image.mp hxy
  have heq : a+b = c := by omega
  exact hA a ha b hb (heq.symm ▸ hc)

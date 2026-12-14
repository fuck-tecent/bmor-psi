import Mathlib

theorem Conjectures.Goldbach.AcantSumfreeS08 : (by
  classical
  exact ∀ A : Finset ℤ, (∀ x ∈ A, ∀ y ∈ A, x+y ∉ A) → A ∩ A.image (fun x => 2*x) = ∅) := by
  intro A h
  refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
  rw [Finset.mem_inter] at hz
  obtain ⟨hzA, hzI⟩ := hz
  obtain ⟨x, hxA, hxz⟩ := Finset.mem_image.mp hzI
  have hxx : x + x = z := (two_mul x).symm.trans hxz
  exact h x hxA x hxA (hxx ▸ hzA)

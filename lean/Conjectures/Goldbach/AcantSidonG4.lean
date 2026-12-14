import Mathlib

theorem Conjectures.Goldbach.AcantSidonG4 : (by
  classical
  exact ∀ (A : Finset ℤ) (t : ℤ), t ≠ 0 → (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → Multiset.ofList [a,b]=Multiset.ofList [c,d]) → (∀ a ∈ A.image (fun x => t*x), ∀ b ∈ A.image (fun x => t*x), ∀ c ∈ A.image (fun x => t*x), ∀ d ∈ A.image (fun x => t*x), a+b=c+d → Multiset.ofList [a,b]=Multiset.ofList [c,d])) := by
  intro A t ht hA a ha b hb c hc d hd h
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
  have h1 := hA a' ha' b' hb' c' hc' d' hd' (mul_left_cancel₀ ht (by rw [mul_add, mul_add]; exact h))
  have h2 := congrArg (Multiset.map (fun x => t * x)) h1
  simpa using h2

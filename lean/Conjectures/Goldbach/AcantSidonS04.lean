import Mathlib

theorem Conjectures.Goldbach.AcantSidonS04 : (by
  classical
  exact ∀ A : Finset ℤ, (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → Multiset.ofList [a,b]=Multiset.ofList [c,d]) → (∀ a ∈ A.image (fun x => -x), ∀ b ∈ A.image (fun x => -x), ∀ c ∈ A.image (fun x => -x), ∀ d ∈ A.image (fun x => -x), a+b=c+d → Multiset.ofList [a,b]=Multiset.ofList [c,d])) := by
  classical
  intro A hA a ha b hb c hc d hd hsum
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hd
  have heq := hA u hu v hv w hw z hz (by omega)
  exact congrArg (Multiset.map (fun x : ℤ => -x)) heq

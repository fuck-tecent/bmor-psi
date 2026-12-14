import Mathlib

theorem Conjectures.Goldbach.AcantSidonG3 : (by
  classical
  exact ∀ (A : Finset ℤ) (t : ℤ), (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → Multiset.ofList [a,b]=Multiset.ofList [c,d]) → (∀ a ∈ A.image (fun x => x+t), ∀ b ∈ A.image (fun x => x+t), ∀ c ∈ A.image (fun x => x+t), ∀ d ∈ A.image (fun x => x+t), a+b=c+d → Multiset.ofList [a,b]=Multiset.ofList [c,d])) := by
  intro A t hA a ha b hb c hc d hd h
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
  have h1 := hA a' ha' b' hb' c' hc' d' hd' (by linarith)
  have h2 := congrArg (Multiset.map (fun x => x + t)) h1
  simpa using h2

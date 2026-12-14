import Mathlib

theorem Conjectures.Goldbach.AcantRestrictedS08 : (by
  classical
  exact ∀ A : Finset ℤ, (((A) ×ˢ (A)).image (fun x : ℤ × ℤ => x.1+x.2)) = (((((A) ×ˢ (A)).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)) ∪ (A.image (fun a => 2*a)))) := by
  classical
  intro A
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_union]
  constructor
  · rintro ⟨p, ⟨ha, hb⟩, rfl⟩
    by_cases h : p.1 = p.2
    · exact Or.inr ⟨p.1, ha, by omega⟩
    · exact Or.inl ⟨p, ⟨⟨ha, hb⟩, h⟩, rfl⟩
  · rintro (⟨p, ⟨⟨ha, hb⟩, hne⟩, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨p, ⟨ha, hb⟩, rfl⟩
    · refine ⟨(a, a), ⟨ha, ha⟩, ?_⟩
      show a + a = 2 * a
      omega

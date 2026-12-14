import Mathlib

theorem Conjectures.Goldbach.AcantReprS01 :
    (by
      classical
      exact ∀ (A B : Finset ℤ) (n : ℤ), (((A) ×ˢ (B)).filter (fun x : ℤ × ℤ => x.1+x.2=n)).card = (((A.image (fun x => -x)) ×ˢ (B.image (fun x => -x))).filter (fun x : ℤ × ℤ => x.1+x.2=-n)).card) := by
  intro A B n
  refine Finset.card_bij (fun p _ => (-p.1, -p.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    obtain ⟨⟨ha, hb⟩, hsum⟩ := hp
    refine ⟨⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩, ?_⟩
    omega
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    exact Prod.ext (by omega) (by omega)
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp
    obtain ⟨⟨⟨a', ha', rfl⟩, ⟨b', hb', rfl⟩⟩, hsum⟩ := hp
    refine ⟨(a', b'), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ha', hb'⟩, by omega⟩
    · rfl

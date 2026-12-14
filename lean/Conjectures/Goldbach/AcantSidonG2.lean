import Mathlib

theorem Conjectures.Goldbach.AcantSidonG2 : (by
  classical
  exact ∀ A : Finset ℤ, (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → Multiset.ofList [a,b]=Multiset.ofList [c,d]) → ∀ n : ℤ, ((A ×ˢ A).filter (fun x : ℤ × ℤ => x.1 ≠ x.2 ∧ x.1+x.2=n)).card ≤ 2) := by
  intro A hA n
  by_cases hne : ((A ×ˢ A).filter (fun x : ℤ × ℤ => x.1 ≠ x.2 ∧ x.1+x.2=n)).Nonempty
  · obtain ⟨⟨a, b⟩, hab⟩ := hne
    calc _ ≤ ({(a, b), (b, a)} : Finset (ℤ × ℤ)).card := by
          apply Finset.card_le_card
          rintro ⟨c, d⟩ hcd
          simp only [Finset.mem_filter, Finset.mem_product] at hab hcd
          have hm := hA a hab.1.1 b hab.1.2 c hcd.1.1 d hcd.1.2 (by linarith [hab.2.2, hcd.2.2])
          have hc : c ∈ Multiset.ofList [a, b] := by rw [hm]; simp
          simp at hc
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rcases hc with hc | hc
          · left
            exact ⟨hc, by linarith [hab.2.2, hcd.2.2]⟩
          · right
            exact ⟨hc, by linarith [hab.2.2, hcd.2.2]⟩
      _ ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

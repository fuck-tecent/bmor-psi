import Mathlib

theorem Conjectures.Goldbach.AcantBasesS04 : (by
  classical
  exact ∀ A B T : Finset ℤ, T ⊆ (((A) ×ˢ (B)).image (fun x : ℤ × ℤ => x.1+x.2)) → ∃ C : Finset ℤ, C ⊆ A ∧ T ⊆ (C ×ˢ B).image (fun x : ℤ × ℤ => x.1+x.2) ∧ ∀ c ∈ C, ¬ T ⊆ ((C.erase c) ×ˢ B).image (fun x : ℤ × ℤ => x.1+x.2)) := by
  classical
  intro A B T hA
  let Covers := fun C : Finset ℤ =>
    T ⊆ (C ×ˢ B).image (fun x : ℤ × ℤ => x.1 + x.2)
  let P := fun n : ℕ => ∃ C : Finset ℤ, C ⊆ A ∧ Covers C ∧ C.card = n
  have hex : ∃ n, P n := ⟨A.card, A, Finset.Subset.rfl, hA, rfl⟩
  obtain ⟨C, hsub, hcov, hcard⟩ := Nat.find_spec hex
  refine ⟨C, hsub, hcov, ?_⟩
  intro c hc hdel
  have hsmall : P (C.erase c).card :=
    ⟨C.erase c, fun x hx => hsub (Finset.mem_of_mem_erase hx), hdel, rfl⟩
  have hmin := Nat.find_min' hex hsmall
  have hlt := Finset.card_erase_lt_of_mem hc
  omega

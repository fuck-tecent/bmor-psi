import Mathlib.Data.Finset.Card

theorem Conjectures.Goldbach.Gs01StartEndBalance : (by
  classical
  exact
    ∀ A : Finset ℕ,
      let R := fun A : Finset ℕ => A.filter (fun x => x = 0 ∨ x-1 ∉ A)
      (R A).card = (A.filter (fun x => x+1 ∉ A)).card) := by
  classical
  intro A
  have hs := Finset.card_filter_add_card_filter_not (s := A) (fun x => x = 0 ∨ x-1 ∉ A)
  have he := Finset.card_filter_add_card_filter_not (s := A) (fun x => x+1 ∉ A)
  have h : (A.filter (fun x => ¬ (x+1 ∉ A))).card =
      (A.filter (fun x => ¬ (x = 0 ∨ x-1 ∉ A))).card := by
    apply Finset.card_bij (fun x _ => x+1)
    · intro x hx
      simp only [Finset.mem_filter, not_not] at hx
      exact Finset.mem_filter.mpr ⟨hx.2, fun hr =>
        hr.elim (Nat.succ_ne_zero x) (fun hn => hn hx.1)⟩
    · intro x _ y _ hxy
      exact Nat.succ.inj hxy
    · intro y hy
      obtain ⟨hy, hn⟩ := Finset.mem_filter.mp hy
      cases y with
      | zero => exact (hn (Or.inl rfl)).elim
      | succ x =>
        have hx : x ∈ A := by
          by_contra hm
          exact hn (Or.inr hm)
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, fun hm => hm hy⟩, rfl⟩
  rw [h] at he
  exact Nat.add_right_cancel (hs.trans he.symm)

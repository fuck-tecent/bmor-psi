import Mathlib

theorem Conjectures.Goldbach.Gs01SuccessorBoundary : (by
  classical
  exact
    ∀ A : Finset ℕ,
      let R := fun A : Finset ℕ => A.filter (fun x => x = 0 ∨ x-1 ∉ A)
      (R A).card + (A.filter (fun x => x+1 ∈ A)).card = A.card) := by
  classical
  intro A
  let p := fun x : ℕ => x = 0 ∨ x-1 ∉ A
  refine Eq.trans ?_ (Finset.card_filter_add_card_filter_not (s := A) p)
  refine congrArg ((A.filter p).card + ·) ?_
  apply Finset.card_bij (fun x _ => x + 1)
  · intro x hx
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hb, by simp [p, ha]⟩
  · intro x _ y _ h
    exact Nat.add_right_cancel h
  · intro y hy
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hy
    simp only [p, not_or, not_not] at hb
    have e := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hb.1)
    exact ⟨y-1, Finset.mem_filter.mpr ⟨hb.2, by rw [e]; exact ha⟩, e⟩

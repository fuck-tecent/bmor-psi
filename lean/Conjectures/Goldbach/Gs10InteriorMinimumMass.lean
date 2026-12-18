import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Basic
import Mathlib.Logic.Function.Iterate

theorem Conjectures.Goldbach.Gs10InteriorMinimumMass : (by
  classical
  exact
    ∀ u : ℕ → ℕ,
      let H := fun (a b : ℤ) (x : ℕ) => a*(x : ℤ)+b*(u x : ℤ)
      let F := fun T : Finset ℕ => T.filter (fun x =>
        ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∃ y ∈ T, H a b x < H a b y)
      ∀ T : Finset ℕ, ∀ j : ℕ, ((F^[j]) T).Nonempty → 2*j+1 ≤ T.card) := by
  classical
  intro u H F T j
  induction j generalizing T with
  | zero =>
    intro h
    exact Finset.card_pos.mpr h
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    let S := T
    intro h
    have k := ih (F T) h
    have he : (F S).Nonempty := Finset.card_pos.mp (by change 0 < (F T).card; omega)
    obtain ⟨x, hx⟩ := he
    have sub : F S ⊆ S := Finset.filter_subset _ _
    have hs : S.Nonempty := ⟨x, sub hx⟩
    have bounds (z : ℕ) (hz : z ∈ F S) : S.min' hs < z ∧ z < S.max' hs := by
      have p := (Finset.mem_filter.mp hz).2
      obtain ⟨a, ha, la⟩ := p (-1) 0 (Or.inl (by decide))
      obtain ⟨b, hb, lb⟩ := p 1 0 (Or.inl (by decide))
      simp [H] at la lb
      have := S.min'_le a ha
      have := S.le_max' b hb
      omega
    have lo : S.min' hs ∉ F S := fun hz => (lt_irrefl _) (bounds _ hz).1
    have hi : S.max' hs ∉ insert (S.min' hs) (F S) := by
      rw [Finset.mem_insert]
      exact fun e => e.elim (ne_of_gt (lt_trans (bounds x hx).1 (bounds x hx).2))
        (fun hz => (lt_irrefl _) (bounds _ hz).2)
    have c := Finset.card_le_card (Finset.insert_subset (S.max'_mem hs)
      (Finset.insert_subset (S.min'_mem hs) sub))
    rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem lo] at c
    change 2*j+1 ≤ (F S).card at k
    change 2*(j+1)+1 ≤ S.card
    omega

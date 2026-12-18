import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Card

theorem Conjectures.Goldbach.Gs01RankWindow : (by
  classical
  exact
    ∀ P : Finset ℕ, ∀ a b : ℕ,
      let r := fun x => (P.filter (fun p => p < x)).card
      (P ∩ Finset.Ico a b).image r = Finset.Ico (r a) (r b)) := by
  intro P a b r
  have mono : Monotone r := by
    intro x y h
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hpP, hpx⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpP, lt_of_lt_of_le hpx h⟩
  rcases le_total b a with h | h
  · simp [Finset.Ico_eq_empty_of_le h, Finset.Ico_eq_empty_of_le (mono h)]
  induction b, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Nat.Ico_succ_right_eq_insert_Ico hn]
    by_cases hp : n ∈ P
    · have step : r n.succ = (r n).succ := by
        have e : P.filter (fun p => p < n.succ) = insert n (P.filter (fun p => p < n)) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_insert]
          grind
        dsimp only [r]
        rw [e, Finset.card_insert_of_notMem (by simp)]
      rw [Finset.inter_insert_of_mem hp, Finset.image_insert, ih, step,
        Nat.Ico_succ_right_eq_insert_Ico (mono hn)]
    · have step : r n.succ = r n := by
        apply congrArg Finset.card
        ext p
        simp only [Finset.mem_filter]
        grind
      rw [Finset.inter_insert_of_notMem hp, ih, step]

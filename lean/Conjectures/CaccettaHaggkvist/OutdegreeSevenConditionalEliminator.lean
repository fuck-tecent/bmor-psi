import Mathlib
import Conjectures.CaccettaHaggkvist.SinkSccAndBaseCases
import Conjectures.CaccettaHaggkvist.CeilingCounterexample
import Conjectures.CaccettaHaggkvist.ShenLargeOrderElimination

-- The only orders outside the window are covered by the digon and large-order bounds.

theorem Conjectures.CaccettaHaggkvist.OutdegreeSevenConditionalEliminator : (by
  classical
  let WindowSeven : Prop :=
    ∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Prem : Rel → ℕ → Prop := fun A r => 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
      let Target : Rel → ℕ → Prop := fun A r => ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
      ∀ A, Prem A 7 → 15 ≤ Fintype.card V → Fintype.card V ≤ 77 → Target A 7
  exact WindowSeven →
    ∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Prem : Rel → ℕ → Prop := fun A r => 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
      let Target : Rel → ℕ → Prop := fun A r => ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
      ∀ A, Prem A 7 → Target A 7) := by
  classical
  intro WindowSeven window V _ _ Rel Out Cycle Prem Target A p
  by_cases low : Fintype.card V ≤ 14
  · by_contra fail
    have pair := (Conjectures.CaccettaHaggkvist.SinkSccAndBaseCases V A 7 p).2.2 low
    have two := (Conjectures.CaccettaHaggkvist.CeilingCounterexample
      ((Fintype.card V + 7 - 1) / 7) V A 7 p rfl fail).1
    exact fail ⟨2, le_rfl, two, pair⟩
  by_cases mid : Fintype.card V ≤ 77
  · exact window V A p (by omega) mid
  exact Conjectures.CaccettaHaggkvist.ShenLargeOrderElimination V A 7 p (by omega)

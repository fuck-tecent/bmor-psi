import Mathlib
import Conjectures.CaccettaHaggkvist.HompeIndependenceElimination

theorem Conjectures.CaccettaHaggkvist.IndependenceThreeConditionalEliminator : (by
  classical
  let IndepThreeWindow : Prop :=
    ∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Prem : Rel → ℕ → Prop := fun A r =>
        0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
      let Target : Rel → ℕ → Prop := fun A r =>
        ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
      let IndepSet : Rel → Finset V → Prop := fun A S =>
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ A x y
      let IndepLe : Rel → ℕ → Prop := fun A a =>
        ∀ S : Finset V, IndepSet A S → S.card ≤ a
      ∀ A r, Prem A r → IndepLe A 3 → Fintype.card V ≤ 4 * r → Target A r
  exact IndepThreeWindow →
    ∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Prem : Rel → ℕ → Prop := fun A r =>
        0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
      let Target : Rel → ℕ → Prop := fun A r =>
        ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
      let IndepSet : Rel → Finset V → Prop := fun A S =>
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ A x y
      let IndepLe : Rel → ℕ → Prop := fun A a =>
        ∀ S : Finset V, IndepSet A S → S.card ≤ a
      ∀ A r, Prem A r → IndepLe A 3 → Target A r) := by
  dsimp only
  intro small V _ _
  intro A r prem ind
  by_cases sz : Fintype.card V ≤ 4 * r
  · exact small V A r prem ind sz
  apply Conjectures.CaccettaHaggkvist.HompeIndependenceElimination V A r 3 prem ind
  have n : 5 ≤ (Fintype.card V + r - 1) / r :=
    (Nat.le_div_iff_mul_le prem.1).mpr (by omega)
  omega

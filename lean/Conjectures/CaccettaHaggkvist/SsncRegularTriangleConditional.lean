import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open Finset

theorem Conjectures.CaccettaHaggkvist.SsncRegularTriangleConditional : (by
  classical
  let SsncTriFree : Prop :=
    ∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let OutTwo : Rel → V → Finset V := fun A v =>
        Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ∃ u, A v u ∧ A u w)
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      ∀ A, (∀ i, ¬ A i i) → ¬ Cycle A 2 → ¬ Cycle A 3 →
        ∃ v : V, (Out A v).card ≤ (OutTwo A v).card
  exact SsncTriFree →
    ∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Rev : Rel → Rel := fun A v w => A w v
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Prem : Rel → ℕ → Prop := fun A r =>
        0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
      ∀ A r, Prem A r → (∀ i, r ≤ (Out (Rev A) i).card) → Fintype.card V ≤ 3 * r →
        Cycle A 2 ∨ Cycle A 3) := by
  classical
  intro _ ss V _ _
  dsimp only
  intro A r prem hin hsize
  obtain ⟨_, loopless, hout⟩ := prem
  by_contra bad
  obtain ⟨no2, no3⟩ := not_or.mp bad
  obtain ⟨v, hstep⟩ := ss V A loopless no2 no3
  let F := univ.filter (A v)
  let S := univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ∃ u, A v u ∧ A u w)
  let B := univ.filter (fun w => A w v)
  have hF : r ≤ F.card := hout v
  have hS : r ≤ S.card := hF.trans hstep
  have hB : r ≤ B.card := hin v
  have hf : ∀ w, w ∈ F ↔ A v w := by simp [F]
  have hs : ∀ w, w ∈ S ↔ w ≠ v ∧ ¬ A v w ∧ ∃ u, A v u ∧ A u w := by simp [S]
  have hb : ∀ w, w ∈ B ↔ A w v := by simp [B]
  have fs : Disjoint F S := by
    exact disjoint_left.mpr fun w a b => ((hs w).mp b).2.1 ((hf w).mp a)
  have fb : Disjoint F B := by
    apply disjoint_left.mpr
    intro w a b
    have f := (hf w).mp a
    have g := (hb w).mp b
    have vw : v ≠ w := by rintro rfl; exact loopless v f
    apply no2
    refine ⟨![v,w], ?_, ?_⟩
    · intro i j eq
      fin_cases i <;> fin_cases j <;> simp [vw, vw.symm] at eq ⊢
    · intro i
      fin_cases i
      · exact f
      · exact g
  have sb : Disjoint S B := by
    apply disjoint_left.mpr
    intro w a b
    obtain ⟨wv, _, u, f, g⟩ := (hs w).mp a
    have e := (hb w).mp b
    have vu : v ≠ u := by rintro rfl; exact loopless v f
    have uw : u ≠ w := by rintro rfl; exact loopless u g
    apply no3
    refine ⟨![v,u,w], ?_, ?_⟩
    · intro i j eq
      fin_cases i <;> fin_cases j <;> simp [vu, vu.symm, uw, uw.symm, wv, wv.symm] at eq ⊢
    · intro i
      fin_cases i
      · exact f
      · exact g
      · exact e
  have vn : v ∉ (F ∪ S) ∪ B := by
    simp only [mem_union, hf, hs, hb, loopless, ne_eq, not_true_eq_false,
      false_and, or_self, not_false_eq_true]
  have tot := card_le_univ (insert v ((F ∪ S) ∪ B))
  rw [card_insert_of_notMem vn, card_union_of_disjoint (disjoint_union_left.mpr ⟨fb, sb⟩),
    card_union_of_disjoint fs] at tot
  omega

import Mathlib
import Conjectures.CaccettaHaggkvist.CklsFeedbackArcBound
import Conjectures.CaccettaHaggkvist.CssMatchingComplementHalfBound
import Conjectures.CaccettaHaggkvist.CssCircularIntervalHalfBound
open Conjectures.CaccettaHaggkvist

theorem Conjectures.CaccettaHaggkvist.CssThreeCliquesConditional : (by
  classical
  let CssThreeCliques : Prop :=
    ∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Walk : Rel → ℕ → V → V → Prop := fun A m u v =>
        ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Arcs : Rel → Finset (V × V) := fun A => Finset.univ.filter (fun p : V × V => A p.1 p.2)
      let NonEdges : Rel → ℕ := fun A =>
        (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card
      let Acyclic : Rel → Prop := fun B => ∀ v m, 0 < m → ¬ Walk B m v v
      let FeedbackSet : Rel → Finset (V × V) → Prop := fun A F =>
        F ⊆ Arcs A ∧ Acyclic (fun u v => A u v ∧ (u, v) ∉ F)
      let IsClique : Rel → Finset V → Prop := fun A K =>
        ∀ u ∈ K, ∀ v ∈ K, u ≠ v → A u v ∨ A v u
      let ThreeCliques : Rel → Prop := fun A =>
        ∃ K1 K2 K3 : Finset V, IsClique A K1 ∧ IsClique A K2 ∧ IsClique A K3 ∧
          ∀ v : V, v ∈ K1 ∨ v ∈ K2 ∨ v ∈ K3
      ∀ A, (∀ i, ¬ A i i) → ¬ Cycle A 2 → ¬ Cycle A 3 → ThreeCliques A →
        ∃ F : Finset (V × V), FeedbackSet A F ∧ 4 * F.card ≤ NonEdges A
  exact CssThreeCliques →
    ∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Walk : Rel → ℕ → V → V → Prop := fun A m u v =>
        ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Arcs : Rel → Finset (V × V) := fun A => Finset.univ.filter (fun p : V × V => A p.1 p.2)
      let NonEdges : Rel → ℕ := fun A =>
        (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card
      let Acyclic : Rel → Prop := fun B => ∀ v m, 0 < m → ¬ Walk B m v v
      let FeedbackSet : Rel → Finset (V × V) → Prop := fun A F =>
        F ⊆ Arcs A ∧ Acyclic (fun u v => A u v ∧ (u, v) ∉ F)
      let IsClique : Rel → Finset V → Prop := fun A K =>
        ∀ u ∈ K, ∀ v ∈ K, u ≠ v → A u v ∨ A v u
      let ThreeCliques : Rel → Prop := fun A =>
        ∃ K1 K2 K3 : Finset V, IsClique A K1 ∧ IsClique A K2 ∧ IsClique A K3 ∧
          ∀ v : V, v ∈ K1 ∨ v ∈ K2 ∨ v ∈ K3
      let CircOrder : ℕ → ℕ → ℕ → Prop := fun i j k =>
        (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)
      let CircularInt : Rel → Prop := fun A =>
        ∃ e : V ≃ Fin (Fintype.card V), ∀ u v w : V,
          CircOrder (e u).val (e v).val (e w).val → A u w → A u v ∧ A v w
      let MatchingComp : Rel → Prop := fun A =>
        ∀ u : V, (Finset.univ.filter (fun v => v ≠ u ∧ ¬ A u v ∧ ¬ A v u)).card ≤ 1
      ∀ A, (∀ i, ¬ A i i) → ¬ Cycle A 2 → ¬ Cycle A 3 →
        (∀ F : Finset (V × V), FeedbackSet A F → NonEdges A < 4 * F.card) →
        (∃ F : Finset (V × V), FeedbackSet A F ∧ 2500 * F.card ≤ 1077 * NonEdges A) ∧
        ¬ ThreeCliques A ∧ ¬ CircularInt A ∧ ¬ MatchingComp A) := by
  classical
  dsimp only
  intro three V _ _
  intro A h t g e
  refine ⟨CklsFeedbackArcBound V A h t g,?_,?_,?_⟩
  · intro u
    obtain ⟨F,p,q⟩ := three V A h t g u
    exact (e F p).not_ge q
  · intro u
    obtain ⟨F,p,q⟩ := CssCircularIntervalHalfBound V A h t g u
    exact (e F p).not_ge q
  intro u
  obtain ⟨F,p,q⟩ := CssMatchingComplementHalfBound V A h t g u
  exact (e F p).not_ge q

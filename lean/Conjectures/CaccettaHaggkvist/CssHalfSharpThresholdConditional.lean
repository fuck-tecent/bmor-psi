import Mathlib
import Conjectures.CaccettaHaggkvist.ZeroSqrtFeedbackTriangleEngine

theorem Conjectures.CaccettaHaggkvist.CssHalfSharpThresholdConditional : (by
  classical
  let CssHalf : Prop :=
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
      ∀ A, (∀ i, ¬ A i i) → ¬ Cycle A 2 → ¬ Cycle A 3 →
        ∃ F : Finset (V × V), FeedbackSet A F ∧ 4 * F.card ≤ NonEdges A
  exact CssHalf →
    ∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Prem : Rel → ℕ → Prop := fun A r =>
        0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
      ∀ A r, Prem A r → 141 * Fintype.card V ≤ 400 * r → Cycle A 2 ∨ Cycle A 3) := by
  classical
  intro CssHalf hCss V instV neV Rel Out Cycle Prem A r hPrem hDen
  have hEngine := Conjectures.CaccettaHaggkvist.ZeroSqrtFeedbackTriangleEngine
    (1 / 2) (141 / 400) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hEngine
  refine hEngine (by norm_num) (Or.inr (by norm_num)) ?_ V A r hPrem ?_
  · intro W instW neW B hnl h2 h3
    obtain ⟨F, ⟨hsub, hac⟩, hcard⟩ := hCss W B hnl h2 h3
    refine ⟨F, hsub, hac, ?_⟩
    have hq : ((4 * F.card : ℕ) : ℚ) ≤
        ((Finset.univ.filter (fun p : W × W => p.1 ≠ p.2 ∧ ¬ B p.1 p.2 ∧ ¬ B p.2 p.1)).card : ℚ) :=
      Nat.cast_le.mpr hcard
    push_cast at hq
    linarith
  · have hq : ((141 * Fintype.card V : ℕ) : ℚ) ≤ ((400 * r : ℕ) : ℚ) :=
      Nat.cast_le.mpr hDen
    push_cast at hq
    linarith

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

theorem Conjectures.FiveFlow.FoldMeasure : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Closed : (E → V) → (E → V) → Prop := fun t h => ∀ S, (Cut t h S).card ≠ 1
    let Long : (E → V) → (E → V) → Finset E := fun t h => Finset.univ.filter (fun e => t e ≠ h e)
    let Fold : E → V → V := fun d x => if x = h d then t d else x
    (Closed t h → ∀ d ∈ Long t h, Closed (Fold d ∘ t) (Fold d ∘ h) ∧ (Long (Fold d ∘ t) (Fold d ∘ h)).card < (Long t h).card)) := by
  classical
  intro V E _ _ _ _ t h Cut Closed Long Fold hclosed d hd
  constructor
  · intro S
    let T := Finset.univ.filter (fun x => Fold d x ∈ S)
    have hp : Cut (Fold d ∘ t) (Fold d ∘ h) S = Cut t h T := by
      ext e
      simp [Cut, T]
    rw [hp]
    exact hclosed T
  · apply Finset.card_lt_card
    constructor
    · intro e he
      have hne := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun eq => hne (congrArg (Fold d) eq)⟩
    · intro hsub
      have hne := (Finset.mem_filter.mp (hsub hd)).2
      exact hne (by simp [Fold])

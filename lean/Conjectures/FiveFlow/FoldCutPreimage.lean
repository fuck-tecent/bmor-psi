import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

namespace Conjectures.FiveFlow.FoldCutPreimageAux


theorem main :
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
      let Fold : E → V → V := fun d x => if x = h d then t d else x
      (∀ d S, Cut (Fold d ∘ t) (Fold d ∘ h) S = Cut t h (Finset.univ.filter (fun x => Fold d x ∈ S)) ∧ d ∉ Cut (Fold d ∘ t) (Fold d ∘ h) S) := by
  intro V E _ _ _ _ t h Cut Fold d S
  constructor
  · ext e
    simp [Cut, Fold]
  · simp [Cut, Fold]


end Conjectures.FiveFlow.FoldCutPreimageAux

theorem Conjectures.FiveFlow.FoldCutPreimage : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Fold : E → V → V := fun d x => if x = h d then t d else x
    (∀ d S, Cut (Fold d ∘ t) (Fold d ∘ h) S = Cut t h (Finset.univ.filter (fun x => Fold d x ∈ S)) ∧ d ∉ Cut (Fold d ∘ t) (Fold d ∘ h) S)) := by
  classical
  exact Conjectures.FiveFlow.FoldCutPreimageAux.main

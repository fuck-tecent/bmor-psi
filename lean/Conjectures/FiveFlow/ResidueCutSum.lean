import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

namespace Conjectures.FiveFlow.ResidueCutSumAux


theorem main :
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      let K : Type := ZMod 5
      let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
      let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
      let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
      (∀ f, Circ t h f → ∀ S, (∑ e ∈ Cut t h S, if t e ∈ S then f e else -f e) = 0) := by
  intro V E _ _ _ _ t h K BI Cut Circ f hf S
  have hzero : (∑ x ∈ S, BI t h f x) = 0 := Finset.sum_eq_zero (fun x _ => hf x)
  rw [← hzero]
  dsimp only [BI, Cut]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.sum_sub_distrib]
  have ht : (∑ x ∈ S, if t e = x then f e else 0) = if t e ∈ S then f e else 0 := by
    by_cases hmem : t e ∈ S
    · simp only [hmem, ite_true]
      rw [Finset.sum_eq_single (t e)]
      · simp
      · intro x _ hne; simp [Ne.symm hne]
      · intro hnot; exact (hnot hmem).elim
    · simp only [hmem, ite_false]
      refine Finset.sum_eq_zero (fun x hx => ?_)
      have hne : t e ≠ x := fun heq => hmem (heq ▸ hx)
      simp [hne]
  have hh : (∑ x ∈ S, if h e = x then f e else 0) = if h e ∈ S then f e else 0 := by
    by_cases hmem : h e ∈ S
    · simp only [hmem, ite_true]
      rw [Finset.sum_eq_single (h e)]
      · simp
      · intro x _ hne; simp [Ne.symm hne]
      · intro hnot; exact (hnot hmem).elim
    · simp only [hmem, ite_false]
      refine Finset.sum_eq_zero (fun x hx => ?_)
      have hne : h e ≠ x := fun heq => hmem (heq ▸ hx)
      simp [hne]
  rw [ht, hh]
  by_cases h1 : t e ∈ S <;> by_cases h2 : h e ∈ S <;> simp [h1, h2]


end Conjectures.FiveFlow.ResidueCutSumAux

theorem Conjectures.FiveFlow.ResidueCutSum : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    (∀ f, Circ t h f → ∀ S, (∑ e ∈ Cut t h S, if t e ∈ S then f e else -f e) = 0)) := by
  classical
  exact Conjectures.FiveFlow.ResidueCutSumAux.main

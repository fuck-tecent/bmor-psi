import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

namespace Conjectures.FiveFlow.PushforwardChargeAux


theorem main :
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      let K : Type := ZMod 5
      let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
      (∀ (p : V → V) (f : E → K) (y : V), BI (p ∘ t) (p ∘ h) f y = ∑ x ∈ Finset.univ.filter (fun x => p x = y), BI t h f x) := by
  intro V E _ _ _ _ t h K BI p f y
  dsimp only [BI]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.sum_sub_distrib]
  have ht : (∑ x ∈ Finset.univ.filter (fun x => p x = y), if t e = x then f e else 0) =
      if p (t e) = y then f e else 0 := by
    by_cases hp : p (t e) = y
    · simp only [hp, ite_true]
      rw [Finset.sum_eq_single (t e)]
      · simp
      · intro x _ hne; simp [Ne.symm hne]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)).elim
    · simp only [hp, ite_false]
      refine Finset.sum_eq_zero (fun x hx => ?_)
      have hpx : p x = y := (Finset.mem_filter.mp hx).2
      have hne : t e ≠ x := fun heq => hp (heq ▸ hpx)
      simp [hne]
  have hh : (∑ x ∈ Finset.univ.filter (fun x => p x = y), if h e = x then f e else 0) =
      if p (h e) = y then f e else 0 := by
    by_cases hp : p (h e) = y
    · simp only [hp, ite_true]
      rw [Finset.sum_eq_single (h e)]
      · simp
      · intro x _ hne; simp [Ne.symm hne]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)).elim
    · simp only [hp, ite_false]
      refine Finset.sum_eq_zero (fun x hx => ?_)
      have hpx : p x = y := (Finset.mem_filter.mp hx).2
      have hne : h e ≠ x := fun heq => hp (heq ▸ hpx)
      simp [hne]
  rw [ht, hh]
  rfl


end Conjectures.FiveFlow.PushforwardChargeAux

theorem Conjectures.FiveFlow.PushforwardCharge : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    (∀ (p : V → V) (f : E → K) (y : V), BI (p ∘ t) (p ∘ h) f y = ∑ x ∈ Finset.univ.filter (fun x => p x = y), BI t h f x)) := by
  classical
  exact Conjectures.FiveFlow.PushforwardChargeAux.main

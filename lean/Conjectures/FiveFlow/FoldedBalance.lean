import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

namespace Conjectures.FiveFlow.FoldedBalanceAux

theorem main :
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      let K : Type := ZMod 5
      let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
      let Long : (E → V) → (E → V) → Finset E := fun t h => Finset.univ.filter (fun e => t e ≠ h e)
      let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
      let Fold : E → V → V := fun d x => if x = h d then t d else x
      (∀ d ∈ Long t h, ∀ f, Circ (Fold d ∘ t) (Fold d ∘ h) f → (∀ x, x ≠ t d → x ≠ h d → BI t h f x = 0) ∧ BI t h f (t d) + BI t h f (h d) = 0) := by
  intro V E _ _ _ _ t h K BI Long Circ Fold d hd f hCirc
  have hth : t d ≠ h d := (Finset.mem_filter.mp hd).2
  have hpush : ∀ y : V, BI (Fold d ∘ t) (Fold d ∘ h) f y =
      ∑ x ∈ Finset.univ.filter (fun x => Fold d x = y), BI t h f x := by
    intro y
    dsimp only [BI]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Finset.sum_sub_distrib]
    have ht : (∑ x ∈ Finset.univ.filter (fun x => Fold d x = y), if t e = x then f e else 0) =
        if Fold d (t e) = y then f e else 0 := by
      by_cases hp : Fold d (t e) = y
      · simp only [hp, ite_true]
        rw [Finset.sum_eq_single (t e)]
        · simp
        · intro x _ hne; simp [Ne.symm hne]
        · intro hn; exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)).elim
      · simp only [hp, ite_false]
        refine Finset.sum_eq_zero (fun x hx => ?_)
        have hpx : Fold d x = y := (Finset.mem_filter.mp hx).2
        have hne : t e ≠ x := fun heq => hp (heq ▸ hpx)
        simp [hne]
    have hh : (∑ x ∈ Finset.univ.filter (fun x => Fold d x = y), if h e = x then f e else 0) =
        if Fold d (h e) = y then f e else 0 := by
      by_cases hp : Fold d (h e) = y
      · simp only [hp, ite_true]
        rw [Finset.sum_eq_single (h e)]
        · simp
        · intro x _ hne; simp [Ne.symm hne]
        · intro hn; exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)).elim
      · simp only [hp, ite_false]
        refine Finset.sum_eq_zero (fun x hx => ?_)
        have hpx : Fold d x = y := (Finset.mem_filter.mp hx).2
        have hne : h e ≠ x := fun heq => hp (heq ▸ hpx)
        simp [hne]
    rw [ht, hh]
    rfl
  constructor
  · intro x hxt hxh
    have hfib : Finset.univ.filter (fun z => Fold d z = x) = {x} := by
      ext z
      simp only [Fold, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hz : z = h d
      · simp only [hz, ite_true]
        exact ⟨fun h => (hxt h.symm).elim, fun h => (hxh h.symm).elim⟩
      · simp only [hz, ite_false]
    have h0 := hCirc x
    rw [hpush x, hfib, Finset.sum_singleton] at h0
    exact h0
  · have hfib : Finset.univ.filter (fun z => Fold d z = t d) = {t d, h d} := by
      ext z
      simp only [Fold, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      by_cases hz : z = h d
      · simp [hz]
      · simp [hz]
    have h0 := hCirc (t d)
    rw [hpush (t d), hfib, Finset.sum_pair hth] at h0
    exact h0

end Conjectures.FiveFlow.FoldedBalanceAux

theorem Conjectures.FiveFlow.FoldedBalance : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Long : (E → V) → (E → V) → Finset E := fun t h => Finset.univ.filter (fun e => t e ≠ h e)
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Fold : E → V → V := fun d x => if x = h d then t d else x
    (∀ d ∈ Long t h, ∀ f, Circ (Fold d ∘ t) (Fold d ∘ h) f → (∀ x, x ≠ t d → x ≠ h d → BI t h f x = 0) ∧ BI t h f (t d) + BI t h f (h d) = 0)) := by
  classical
  exact Conjectures.FiveFlow.FoldedBalanceAux.main

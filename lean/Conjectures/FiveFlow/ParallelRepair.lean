import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

namespace Conjectures.FiveFlow.ParallelRepairAux


theorem main :
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      let K : Type := ZMod 5
      let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
      let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
      let Full : (E → V) → (E → V) → Prop := fun t h => ∃ f, Circ t h f ∧ ∀ e, f e ≠ 0
      let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
      (∀ d b, d ≠ b → ((t d = t b ∧ h d = h b) ∨ (t d = h b ∧ h d = t b)) → ∀ f, Private d f → Full t h) := by
  intro V E _ _ _ _ t h K BI Circ Full Private d b hdb hpar f ⟨hCirc, hPriv⟩
  have hfd0 : f d = 0 := (hPriv d).mpr rfl
  rcases hpar with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · have ha_ex : ∃ a : K, a ≠ 0 ∧ f b - a ≠ 0 := by
      by_cases h1 : f b - (1 : K) ≠ 0
      · exact ⟨1, by decide, h1⟩
      · refine ⟨2, by decide, ?_⟩
        intro h2
        have hb1 : f b = 1 := sub_eq_zero.mp (not_not.mp h1)
        have hb2 : f b = 2 := sub_eq_zero.mp h2
        exact (by decide : (1 : K) ≠ 2) (hb1.symm.trans hb2)
    rcases ha_ex with ⟨a, ha0, hba0⟩
    let δ : E → K := fun e => (if e = d then a else 0) - (if e = b then a else 0)
    let g : E → K := fun e => f e + δ e
    refine ⟨g, ?_, ?_⟩
    · intro v
      have hsplit : BI t h g v = BI t h f v + BI t h δ v := by
        simp only [BI, g, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        split_ifs <;> ring
      have hδ : BI t h δ v = 0 := by
        have h1 : BI t h δ v =
            (∑ e : E, ((if t e = v then (if e = d then a else 0) else 0) -
                       (if h e = v then (if e = d then a else 0) else 0))) -
            (∑ e : E, ((if t e = v then (if e = b then a else 0) else 0) -
                       (if h e = v then (if e = b then a else 0) else 0))) := by
          simp only [BI, δ, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          split_ifs <;> ring
        rw [h1]
        have hd_s : (∑ e : E, ((if t e = v then (if e = d then a else 0) else 0) -
                               (if h e = v then (if e = d then a else 0) else 0))) =
            (if t d = v then a else 0) - (if h d = v then a else 0) := by
          rw [Finset.sum_eq_single d]
          · simp
          · intro e _ hed; simp [hed]
          · intro hn; exact (hn (Finset.mem_univ d)).elim
        have hb_s : (∑ e : E, ((if t e = v then (if e = b then a else 0) else 0) -
                               (if h e = v then (if e = b then a else 0) else 0))) =
            (if t b = v then a else 0) - (if h b = v then a else 0) := by
          rw [Finset.sum_eq_single b]
          · simp
          · intro e _ heb; simp [heb]
          · intro hn; exact (hn (Finset.mem_univ b)).elim
        rw [hd_s, hb_s, ht, hh, sub_self]
      rw [hsplit, hCirc v, hδ, add_zero]
    · intro e
      by_cases hed : e = d
      · subst hed
        simp [g, δ, hfd0, hdb, ha0]
      · by_cases heb : e = b
        · subst heb
          simp only [g, δ, Ne.symm hdb, ite_false, ite_true, zero_sub, ← sub_eq_add_neg]
          exact hba0
        · simp only [g, δ, hed, heb, ite_false, sub_self, add_zero]
          exact mt (hPriv e).mp hed
  · have ha_ex : ∃ a : K, a ≠ 0 ∧ f b + a ≠ 0 := by
      by_cases h1 : f b + (1 : K) ≠ 0
      · exact ⟨1, by decide, h1⟩
      · refine ⟨2, by decide, ?_⟩
        intro h2
        have hb1 : f b = -1 := eq_neg_of_add_eq_zero_left (not_not.mp h1)
        have hb2 : f b = -2 := eq_neg_of_add_eq_zero_left h2
        exact (by decide : (-1 : K) ≠ -2) (hb1.symm.trans hb2)
    rcases ha_ex with ⟨a, ha0, hba0⟩
    let δ : E → K := fun e => (if e = d then a else 0) + (if e = b then a else 0)
    let g : E → K := fun e => f e + δ e
    refine ⟨g, ?_, ?_⟩
    · intro v
      have hsplit : BI t h g v = BI t h f v + BI t h δ v := by
        simp only [BI, g, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        split_ifs <;> ring
      have hδ : BI t h δ v = 0 := by
        have h1 : BI t h δ v =
            (∑ e : E, ((if t e = v then (if e = d then a else 0) else 0) -
                       (if h e = v then (if e = d then a else 0) else 0))) +
            (∑ e : E, ((if t e = v then (if e = b then a else 0) else 0) -
                       (if h e = v then (if e = b then a else 0) else 0))) := by
          simp only [BI, δ, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          split_ifs <;> ring
        rw [h1]
        have hd_s : (∑ e : E, ((if t e = v then (if e = d then a else 0) else 0) -
                               (if h e = v then (if e = d then a else 0) else 0))) =
            (if t d = v then a else 0) - (if h d = v then a else 0) := by
          rw [Finset.sum_eq_single d]
          · simp
          · intro e _ hed; simp [hed]
          · intro hn; exact (hn (Finset.mem_univ d)).elim
        have hb_s : (∑ e : E, ((if t e = v then (if e = b then a else 0) else 0) -
                               (if h e = v then (if e = b then a else 0) else 0))) =
            (if t b = v then a else 0) - (if h b = v then a else 0) := by
          rw [Finset.sum_eq_single b]
          · simp
          · intro e _ heb; simp [heb]
          · intro hn; exact (hn (Finset.mem_univ b)).elim
        rw [hd_s, hb_s, ht, hh]
        ring
      rw [hsplit, hCirc v, hδ, add_zero]
    · intro e
      by_cases hed : e = d
      · subst hed
        simp [g, δ, hfd0, hdb, ha0]
      · by_cases heb : e = b
        · subst heb
          simp only [g, δ, Ne.symm hdb, ite_false, ite_true, zero_add]
          exact hba0
        · simp only [g, δ, hed, heb, ite_false, add_zero]
          exact mt (hPriv e).mp hed


end Conjectures.FiveFlow.ParallelRepairAux

theorem Conjectures.FiveFlow.ParallelRepair : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Full : (E → V) → (E → V) → Prop := fun t h => ∃ f, Circ t h f ∧ ∀ e, f e ≠ 0
    let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
    (∀ d b, d ≠ b → ((t d = t b ∧ h d = h b) ∨ (t d = h b ∧ h d = t b)) → ∀ f, Private d f → Full t h)) := by
  classical
  exact Conjectures.FiveFlow.ParallelRepairAux.main

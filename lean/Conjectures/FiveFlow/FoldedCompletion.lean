import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem Conjectures.FiveFlow.FoldedCompletion : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Long : (E → V) → (E → V) → Finset E := fun t h => Finset.univ.filter (fun e => t e ≠ h e)
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Fold : E → V → V := fun d x => if x = h d then t d else x
    (∀ d ∈ Long t h, ∀ f, Circ (Fold d ∘ t) (Fold d ∘ h) f → ∃! g, Circ t h g ∧ ∀ e, e ≠ d → g e = f e)) := by
  classical
  intro V E _ _ _ _ t h K BI Long Circ Fold d hd f hf
  have ht : t d ≠ h d := (Finset.mem_filter.mp hd).2
  have hout (x : V) (hxt : x ≠ t d) (hxh : x ≠ h d) : BI t h f x = 0 := by
    have he (z : V) : Fold d z = x ↔ z = x := by
      by_cases hz : z = h d
      · simp [Fold, hz, Ne.symm hxt, Ne.symm hxh]
      · simp [Fold, hz]
    have hh := hf x
    simpa only [BI, Function.comp_apply, he] using hh
  have hdiff (g : E → K) (hgf : ∀ e, e ≠ d → g e = f e) (x : V) :
      BI t h g x - BI t h f x =
      ((if t d = x then g d else 0) - (if h d = x then g d else 0)) -
      ((if t d = x then f d else 0) - (if h d = x then f d else 0)) := by
    unfold BI
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single d]
    · intro e _ he
      rw [hgf e he, sub_self]
    · simp
  let g : E → K := fun e => if e = d then f d - BI t h f (t d) else f e
  have hgf (e) (he : e ≠ d) : g e = f e := ite_eq_right he
  have hrest (x : V) (hxh : x ≠ h d) : BI t h g x = 0 := by
    have hv := hdiff g hgf x
    by_cases hx : x = t d
    · subst x
      simp [ht.symm] at hv
      rw [show g d = f d - BI t h f (t d) from ite_eq_left rfl, sub_right_comm, sub_self, zero_sub] at hv
      exact sub_left_inj.mp (hv.trans (zero_sub _).symm)
    · simpa [hout x hx hxh, Ne.symm hx, Ne.symm hxh] using hv
  have hg : Circ t h g := by
    intro x
    by_cases hx : x = h d
    · subst x
      have hs : (∑ v, BI t h g v) = 0 := by
        unfold BI
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro e _
        rw [Finset.sum_sub_distrib]
        simp
      rw [Finset.sum_eq_single (h d) (fun v _ hv => hrest v hv) (by simp)] at hs
      exact hs
    · exact hrest x hx
  refine ⟨g, ⟨hg, hgf⟩, ?_⟩
  rintro u ⟨hu, huf⟩
  funext e
  by_cases he : e = d
  · subst e
    have hx := hdiff u huf (t d)
    have hy := hdiff g hgf (t d)
    rw [hu] at hx
    rw [hg] at hy
    have hv := hx.symm.trans hy
    simpa [ht.symm] using hv
  · rw [huf e he, hgf e he]

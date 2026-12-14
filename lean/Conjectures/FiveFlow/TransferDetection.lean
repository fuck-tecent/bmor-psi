import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Logic.Relation

namespace Conjectures.FiveFlow.TransferDetectionAux

private lemma rgen_of_path {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {t h : E → V} {p q : E → Prop} {x y : V} {w : E → ℤ}
    (hw_val : ∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e))
    (hw_zi : ∀ v, (∑ e : E, ((if t e = v then w e else 0) - (if h e = v then w e else 0))) =
      (if x = v then 1 else 0) - (if y = v then 1 else 0)) :
    Relation.ReflTransGen (fun u v => ∃ e, (p e ∧ t e = u ∧ h e = v) ∨ (q e ∧ h e = u ∧ t e = v)) x y := by
  classical
  let Arc : V → V → Prop := fun u v => ∃ e, (p e ∧ t e = u ∧ h e = v) ∨ (q e ∧ h e = u ∧ t e = v)
  let Reach : V → V → Prop := Relation.ReflTransGen Arc
  let S : Finset V := Finset.univ.filter (fun v => Reach x v)
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, Relation.ReflTransGen.refl⟩
  by_contra hy_not
  have hyS : y ∉ S := fun hm => hy_not (Finset.mem_filter.mp hm).2
  have hsum1 : (∑ v ∈ S, ((if x = v then (1 : ℤ) else 0) - (if y = v then 1 else 0))) = 1 := by
    rw [Finset.sum_sub_distrib]
    have hxs : (∑ v ∈ S, if x = v then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro v _ hne; simp [Ne.symm hne]
      · intro hn; exact (hn hxS).elim
    have hys : (∑ v ∈ S, if y = v then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun v hv => ?_)
      have hne : y ≠ v := fun heq => hyS (heq ▸ hv)
      simp [hne]
    rw [hxs, hys, sub_zero]
  have hsum_eq : (∑ v ∈ S, ∑ e : E, ((if t e = v then w e else 0) - (if h e = v then w e else 0))) = 1 := by
    rw [← hsum1]
    exact Finset.sum_congr rfl (fun v _ => hw_zi v)
  rw [Finset.sum_comm] at hsum_eq
  have hle0 : ∀ e : E, (∑ v ∈ S, ((if t e = v then w e else 0) - (if h e = v then w e else 0))) ≤ 0 := by
    intro e
    rw [Finset.sum_sub_distrib]
    have ht : (∑ v ∈ S, if t e = v then w e else 0) = if t e ∈ S then w e else 0 := by
      by_cases hm : t e ∈ S
      · simp only [hm, ite_true]
        rw [Finset.sum_eq_single (t e)]
        · simp
        · intro v _ hne; simp [Ne.symm hne]
        · intro hn; exact (hn hm).elim
      · simp only [hm, ite_false]
        refine Finset.sum_eq_zero (fun v hv => ?_)
        have hne : t e ≠ v := fun heq => hm (heq ▸ hv)
        simp [hne]
    have hh : (∑ v ∈ S, if h e = v then w e else 0) = if h e ∈ S then w e else 0 := by
      by_cases hm : h e ∈ S
      · simp only [hm, ite_true]
        rw [Finset.sum_eq_single (h e)]
        · simp
        · intro v _ hne; simp [Ne.symm hne]
        · intro hn; exact (hn hm).elim
      · simp only [hm, ite_false]
        refine Finset.sum_eq_zero (fun v hv => ?_)
        have hne : h e ≠ v := fun heq => hm (heq ▸ hv)
        simp [hne]
    rw [ht, hh]
    by_cases h1 : t e ∈ S <;> by_cases h2 : h e ∈ S
    · simp [h1, h2]
    · simp only [h1, h2, ite_true, ite_false, sub_zero]
      rcases hw_val e with h0 | ⟨_, hpe⟩ | ⟨hm1, _⟩
      · omega
      · exfalso
        have hr1 : Reach x (t e) := (Finset.mem_filter.mp h1).2
        have hr2 : Reach x (h e) := Relation.ReflTransGen.tail hr1 ⟨e, Or.inl ⟨hpe, rfl, rfl⟩⟩
        exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2⟩)
      · omega
    · simp only [h1, h2, ite_true, ite_false, zero_sub]
      rcases hw_val e with h0 | ⟨h1v, _⟩ | ⟨_, hqe⟩
      · omega
      · omega
      · exfalso
        have hr2 : Reach x (h e) := (Finset.mem_filter.mp h2).2
        have hr1 : Reach x (t e) := Relation.ReflTransGen.tail hr2 ⟨e, Or.inr ⟨hqe, rfl, rfl⟩⟩
        exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1⟩)
    · simp [h1, h2]
  have htot : (∑ e : E, ∑ v ∈ S, ((if t e = v then w e else 0) - (if h e = v then w e else 0))) ≤ 0 := by
    have h1 : _ ≤ ∑ _e : E, (0 : ℤ) := Finset.sum_le_sum (fun e _ => hle0 e)
    simpa using h1
  omega

theorem main :
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      let K : Type := ZMod 5
      let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
      let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
      let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
      let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
      let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
      let Path : (E → Prop) → (E → Prop) → V → V → (E → ℤ) → Prop := fun p q x y w => (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧ ∀ v, ZI t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)
      let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
      let Safe : E → (E → K) → K → E → Prop := fun d f a e => e ≠ d ∧ f e + a ≠ 0
      let Single : E → (E → K) → K → E → V → V → Prop := fun d f a b => Reach (fun e => Safe d f a e ∨ (e=b ∧ b≠d)) (fun e => Safe d f (-a) e ∨ (e=b ∧ b≠d))
      let Flip : E → (E → ℤ) → (E → K) := fun d w e => (w e : K) + if e = d then 1 else 0
      let Lift : E → (E → K) → K → (E → ℤ) → (E → K) := fun d f a w e => f e + a * Flip d w e
      let ChargeTransfer : E → E → (E → K) → (E → K) → Prop := fun d b f g => ∃ a : K, a ≠ 0 ∧ ∃ w, Path (fun e => e ≠ d) (fun e => e ≠ d) (h d) (t d) w ∧ Lift d f a w = g ∧ w b ≠ 0
      (∀ d b f g, d ≠ b → Private d f → Private b g → ChargeTransfer d b f g → ∃ a : K, a ≠ 0 ∧ Single d f a b (h d) (t d)) := by
  intro V E _ _ _ _ t h K ZI BI Circ Arc Reach Path Private Safe Single Flip Lift ChargeTransfer
    d b f g hdb _hPf ⟨_hCg, hPg⟩ ⟨a, ha0, w, ⟨hw_val, hw_zi⟩, hlift, _⟩
  refine ⟨a, ha0, rgen_of_path (w := w) ?_ hw_zi⟩
  intro e
  rcases hw_val e with h0 | ⟨h1, hed⟩ | ⟨hm1, hed⟩
  · exact Or.inl h0
  · right; left; refine ⟨h1, ?_⟩
    by_cases heb : e = b
    · exact Or.inr ⟨heb, hdb.symm⟩
    · left
      refine ⟨hed, ?_⟩
      have hge : g e = f e + a := by
        have := congrFun hlift e
        simpa [Lift, Flip, hed, h1] using this.symm
      rw [← hge]
      exact mt (hPg e).mp heb
  · right; right; refine ⟨hm1, ?_⟩
    by_cases heb : e = b
    · exact Or.inr ⟨heb, hdb.symm⟩
    · left
      refine ⟨hed, ?_⟩
      have hge : g e = f e + -a := by
        have := congrFun hlift e
        simpa [Lift, Flip, hed, hm1, sub_eq_add_neg] using this.symm
      rw [← hge]
      exact mt (hPg e).mp heb

end Conjectures.FiveFlow.TransferDetectionAux

theorem Conjectures.FiveFlow.TransferDetection : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
    let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
    let Path : (E → Prop) → (E → Prop) → V → V → (E → ℤ) → Prop := fun p q x y w => (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧ ∀ v, ZI t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)
    let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
    let Safe : E → (E → K) → K → E → Prop := fun d f a e => e ≠ d ∧ f e + a ≠ 0
    let Single : E → (E → K) → K → E → V → V → Prop := fun d f a b => Reach (fun e => Safe d f a e ∨ (e=b ∧ b≠d)) (fun e => Safe d f (-a) e ∨ (e=b ∧ b≠d))
    let Flip : E → (E → ℤ) → (E → K) := fun d w e => (w e : K) + if e = d then 1 else 0
    let Lift : E → (E → K) → K → (E → ℤ) → (E → K) := fun d f a w e => f e + a * Flip d w e
    let ChargeTransfer : E → E → (E → K) → (E → K) → Prop := fun d b f g => ∃ a : K, a ≠ 0 ∧ ∃ w, Path (fun e => e ≠ d) (fun e => e ≠ d) (h d) (t d) w ∧ Lift d f a w = g ∧ w b ≠ 0
    (∀ d b f g, d ≠ b → Private d f → Private b g → ChargeTransfer d b f g → ∃ a : K, a ≠ 0 ∧ Single d f a b (h d) (t d))) := by
  classical
  exact Conjectures.FiveFlow.TransferDetectionAux.main

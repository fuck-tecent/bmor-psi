import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Ring

namespace Conjectures.FiveFlow.TransferDirectionAux

theorem main :
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      let K : Type := ZMod 5
      let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
      let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
      let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
      let Path : (E → Prop) → (E → Prop) → V → V → (E → ℤ) → Prop := fun p q x y w => (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧ ∀ v, ZI t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)
      let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
      let Flip : E → (E → ℤ) → (E → K) := fun d w e => (w e : K) + if e = d then 1 else 0
      let Lift : E → (E → K) → K → (E → ℤ) → (E → K) := fun d f a w e => f e + a * Flip d w e
      let ChargeTransfer : E → E → (E → K) → (E → K) → Prop := fun d b f g => ∃ a : K, a ≠ 0 ∧ ∃ w, Path (fun e => e ≠ d) (fun e => e ≠ d) (h d) (t d) w ∧ Lift d f a w = g ∧ w b ≠ 0
      let Tangent : Prop := ∃ d b, d ≠ b ∧ t d ≠ h d ∧ t b ≠ h b ∧ ∃ f g, Private d f ∧ Private b g ∧ ChargeTransfer d b f g
      let Cycle : E → (E → ℤ) → Prop := fun d u => u d = 1 ∧ (∀ e, |u e| ≤ 1 ∧ (t e = h e → u e = 0)) ∧ ∀ x, ZI t h u x = 0
      let Line : (E → K) → (E → ℤ) → K → (E → K) := fun f u a e => f e + a * (u e : K)
      let Motion : E → (E → ℤ) → Prop := fun d u => Cycle d u ∧ ∃ b, b ≠ d ∧ ∃ f a, Private d f ∧ a ≠ 0 ∧ Private b (Line f u a)
      (Tangent → ∃ d u, Motion d u) := by
  intro V E _ _ _ _ t h K ZI BI Circ Path Private Flip Lift ChargeTransfer Tangent Cycle Line Motion
    ⟨d, b, hdb, htd, htb, f, g, ⟨hCf, hPf⟩, ⟨_hCg, hPg⟩, ⟨a, ha0, w, ⟨hw_val, hw_zi⟩, hlift, _⟩⟩
  have hwd0 : w d = 0 := by
    rcases hw_val d with h0 | ⟨_, hne⟩ | ⟨_, hne⟩
    · exact h0
    · exact (hne rfl).elim
    · exact (hne rfl).elim
  let c : E → ℤ := fun e => w e + if e = d then 1 else 0
  let u : E → ℤ := fun e => if t e = h e then 0 else c e
  have hc_zi : ∀ v : V, ZI t h c v = 0 := by
    intro v
    have hsplit : ZI t h c v = ZI t h w v +
        ∑ e : E, ((if t e = v then (if e = d then (1 : ℤ) else 0) else 0) -
                  (if h e = v then (if e = d then (1 : ℤ) else 0) else 0)) := by
      simp only [ZI, c, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      split_ifs <;> omega
    have hdelta : ∑ e : E, ((if t e = v then (if e = d then (1 : ℤ) else 0) else 0) -
                            (if h e = v then (if e = d then (1 : ℤ) else 0) else 0)) =
        (if t d = v then (1 : ℤ) else 0) - (if h d = v then 1 else 0) := by
      rw [Finset.sum_eq_single d]
      · simp
      · intro e _ hed; simp [hed]
      · intro hn; exact (hn (Finset.mem_univ d)).elim
    rw [hsplit, hw_zi v, hdelta]
    omega
  have hu_zi : ∀ v : V, ZI t h u v = 0 := by
    intro v
    rw [← hc_zi v]
    dsimp only [ZI, u]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases hlp : t e = h e
    · simp [hlp]
    · simp [hlp]
  have huK : ∀ v : V, BI t h (fun e => (u e : K)) v = 0 := by
    intro v
    have h0 := congrArg (Int.cast (R := K)) (hu_zi v)
    simpa [BI, ZI, Int.cast_sum, Int.cast_sub, apply_ite (Int.cast (R := K))] using h0
  refine ⟨d, u, ⟨by simp [u, c, htd, hwd0], ?_, hu_zi⟩, b, hdb.symm, f, a, ⟨hCf, hPf⟩, ha0, ?_, ?_⟩
  · intro e
    by_cases hlp : t e = h e
    · simp [u, hlp]
    · refine ⟨?_, fun h => (hlp h).elim⟩
      simp only [u, hlp, ite_false, c]
      by_cases hed : e = d
      · simp [hed, hwd0]
      · simp only [hed, ite_false, add_zero]
        rcases hw_val e with h0 | ⟨h1, _⟩ | ⟨hm1, _⟩
        · simp [h0]
        · simp [h1]
        · simp [hm1]
  · intro v
    have hsplit : BI t h (Line f u a) v = BI t h f v + a * BI t h (fun e => (u e : K)) v := by
      simp only [BI, Line, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      split_ifs <;> ring
    rw [hsplit, hCf v, huK v, mul_zero, add_zero]
  · intro e
    by_cases hlp : t e = h e
    · have hed : e ≠ d := fun h => htd (h ▸ hlp)
      have heb : e ≠ b := fun h => htb (h ▸ hlp)
      have hue : u e = 0 := by simp [u, hlp]
      have hle : Line f u a e = f e := by simp [Line, hue]
      rw [hle]
      exact ⟨fun h0 => (hed ((hPf e).mp h0)).elim, fun h => (heb h).elim⟩
    · have hue : (u e : K) = Flip d w e := by
        simp only [u, hlp, ite_false, c, Flip]
        push_cast
        split_ifs <;> rfl
      have hle : Line f u a e = g e := by
        have hg := congrFun hlift e
        simpa [Line, Lift, hue] using hg
      rw [hle]
      exact hPg e

end Conjectures.FiveFlow.TransferDirectionAux

theorem Conjectures.FiveFlow.TransferDirection : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Path : (E → Prop) → (E → Prop) → V → V → (E → ℤ) → Prop := fun p q x y w => (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧ ∀ v, ZI t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)
    let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
    let Flip : E → (E → ℤ) → (E → K) := fun d w e => (w e : K) + if e = d then 1 else 0
    let Lift : E → (E → K) → K → (E → ℤ) → (E → K) := fun d f a w e => f e + a * Flip d w e
    let ChargeTransfer : E → E → (E → K) → (E → K) → Prop := fun d b f g => ∃ a : K, a ≠ 0 ∧ ∃ w, Path (fun e => e ≠ d) (fun e => e ≠ d) (h d) (t d) w ∧ Lift d f a w = g ∧ w b ≠ 0
    let Tangent : Prop := ∃ d b, d ≠ b ∧ t d ≠ h d ∧ t b ≠ h b ∧ ∃ f g, Private d f ∧ Private b g ∧ ChargeTransfer d b f g
    let Cycle : E → (E → ℤ) → Prop := fun d u => u d = 1 ∧ (∀ e, |u e| ≤ 1 ∧ (t e = h e → u e = 0)) ∧ ∀ x, ZI t h u x = 0
    let Line : (E → K) → (E → ℤ) → K → (E → K) := fun f u a e => f e + a * (u e : K)
    let Motion : E → (E → ℤ) → Prop := fun d u => Cycle d u ∧ ∃ b, b ≠ d ∧ ∃ f a, Private d f ∧ a ≠ 0 ∧ Private b (Line f u a)
    (Tangent → ∃ d u, Motion d u)) := by
  classical
  exact Conjectures.FiveFlow.TransferDirectionAux.main

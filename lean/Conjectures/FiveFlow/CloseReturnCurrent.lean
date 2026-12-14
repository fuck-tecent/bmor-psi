import Mathlib

theorem Conjectures.FiveFlow.CloseReturnCurrent : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Path : (E → Prop) → (E → Prop) → V → V → (E → ℤ) → Prop := fun p q x y w => (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧ ∀ v, ZI t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)
    let Flip : E → (E → ℤ) → (E → K) := fun d w e => (w e : K) + if e = d then 1 else 0
    (∀ d w, Path (fun e => e ≠ d) (fun e => e ≠ d) (h d) (t d) w → Circ t h (Flip d w) ∧ Flip d w d = 1 ∧ (∀ e, Flip d w e = 0 ∨ Flip d w e = 1 ∨ Flip d w e = -1))) := by
  classical
  intro V E _ _ _ _ t h
  dsimp only
  intro d w hw
  have hwd : w d = 0 := by
    rcases hw.1 d with h0 | ⟨_, hne⟩ | ⟨_, hne⟩
    · exact h0
    · exact (hne rfl).elim
    · exact (hne rfl).elim
  refine ⟨?_, ?_, ?_⟩
  · intro v
    have hsplit : ∀ e : E,
        ((if t e = v then (w e : ZMod 5) + if e = d then 1 else 0 else 0) -
          if h e = v then (w e : ZMod 5) + if e = d then 1 else 0 else 0) =
        (((if t e = v then w e else 0) - if h e = v then w e else 0 : ℤ) : ZMod 5) +
        ((if t e = v then (if e = d then (1 : ZMod 5) else 0) else 0) -
          if h e = v then (if e = d then (1 : ZMod 5) else 0) else 0) := by
      intro e
      split_ifs <;> push_cast <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Int.cast_sum, hw.2 v]
    have hdelta :
        (∑ e : E,
          ((if t e = v then (if e = d then (1 : ZMod 5) else 0) else 0) -
            if h e = v then (if e = d then (1 : ZMod 5) else 0) else 0)) =
        (if t d = v then (1 : ZMod 5) else 0) - if h d = v then 1 else 0 := by
      rw [Finset.sum_eq_single d]
      · simp
      · intro e _ he
        simp [he]
      · intro hm
        exact (hm (Finset.mem_univ d)).elim
    rw [hdelta]
    split_ifs <;> push_cast <;> ring
  · simp [hwd]
  · intro e
    by_cases hed : e = d
    · subst hed; simp [hwd]
    · rcases hw.1 e with h0 | ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp [hed, h0]

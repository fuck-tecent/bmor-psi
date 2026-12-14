import Mathlib

theorem Conjectures.FiveFlow.SignedRepresentativeSwitch : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Path : (E → Prop) → (E → Prop) → V → V → (E → ℤ) → Prop := fun p q x y w => (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧ ∀ v, ZI t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)
    let Rep : (E → K) → (E → ℤ) → Prop := fun f r => ∀ e, 1 ≤ |r e| ∧ |r e| ≤ 4 ∧ (r e : K) = f e
    (∀ f r x y w, Rep f r → Path (fun e => 0 < r e) (fun e => r e < 0) x y w → let u := fun e => r e - 5*w e
      Rep f u ∧ ∀ v, ZI t h u v = ZI t h r v - 5*((if x = v then 1 else 0) - (if y = v then 1 else 0)))) := by
  classical
  intro V E _ _ _ _ t h K ZI Path Rep f r x y w hr hw u
  constructor
  · intro e
    obtain ⟨h1, h4, hc⟩ := hr e
    have he : ((u e : ℤ) : K) = f e := by
      change (((r e - 5*w e : ℤ) : ZMod 5)) = f e
      have h5 : (5 : ZMod 5) = 0 := by decide
      rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, h5, zero_mul, sub_zero]
      exact hc
    dsimp only [u] at *
    rcases hw.1 e with hz | ⟨hp, hpos⟩ | ⟨hm, hneg⟩
    · rw [hz, mul_zero, sub_zero]
      exact ⟨h1, h4, hc⟩
    · refine ⟨?_, ?_, he⟩
      all_goals
        rw [abs_of_pos hpos] at h4
        rw [hp, abs_of_neg (by omega)]
        omega
    · refine ⟨?_, ?_, he⟩
      all_goals
        rw [abs_of_neg hneg] at h4
        rw [hm, abs_of_pos (by omega)]
        omega
  · intro v
    rw [← hw.2 v]
    dsimp only [ZI, u]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases ht : t e = v <;> by_cases hh : h e = v <;> simp [ht, hh]
    ring

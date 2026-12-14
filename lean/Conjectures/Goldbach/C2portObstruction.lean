import Mathlib

theorem Conjectures.Goldbach.C2portObstruction : (by
  classical
  exact
    let surv := fun (x : ℝ) (b : Prop) => 1-(if b then 1 else 2)/x
    ∀ x : ℝ, 2 ≤ x → ∀ b : Prop, Iff (0 < surv x b) (2 ≤ x ∧ (x=2 → b))) := by
  intro surv x hx b
  simp only [surv]
  have hx0 : (0:ℝ) < x := by linarith
  rw [sub_pos, div_lt_one hx0]
  by_cases hb : b
  · simp only [hb, ite_true, imp_true_iff, and_true]
    constructor
    · intro _; exact hx
    · intro _; linarith
  · simp only [hb, ite_false]
    constructor
    · intro h
      refine ⟨hx, fun e => ?_⟩
      exact absurd h (by rw [e]; exact lt_irrefl 2)
    · rintro ⟨_, h⟩
      rcases lt_or_eq_of_le hx with h' | h'
      · exact h'
      · exact (h h'.symm).elim

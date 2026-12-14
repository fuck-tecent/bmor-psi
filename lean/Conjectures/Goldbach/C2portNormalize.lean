import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Field

theorem Conjectures.Goldbach.C2portNormalize : (by
  classical
  exact
    let sigma := fun (x : ℝ) (b : Prop) => if b then x/(x-1) else 1-1/(x-1)^2
    let surv := fun (x : ℝ) (b : Prop) => 1-(if b then 1 else 2)/x
    ∀ x : ℝ, 2 ≤ x → ∀ b : Prop, surv x b = (1-1/x)^2 * sigma x b) := by
  classical
  intro sigma surv x hx b
  have h : 1 < x := one_lt_two.trans_le hx
  have hx₀ : x ≠ 0 := (zero_lt_one.trans h).ne'
  have hx₁ : x - 1 ≠ 0 := (sub_pos.mpr h).ne'
  dsimp only [sigma, surv]
  by_cases hb : b <;> simp only [hb, ite_true, ite_false] <;> field

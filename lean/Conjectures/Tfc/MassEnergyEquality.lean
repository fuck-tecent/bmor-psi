import Mathlib

theorem Conjectures.Tfc.MassEnergyEquality : (by
    classical
    exact ∀ (a b β c Y D ys : ℝ), 0 < b → 0 < Y → 0 < ys → D ≤ c * Y^β → (∀ z : ℝ, 0 < z → z ≠ ys → a*ys - b*c*ys^β < a*z - b*c*z^β) → a*Y - b*D = a*ys - b*c*ys^β → Y = ys ∧ D = c * ys^β) := by
  intro a b β c Y D ys hb hY hys hD hmin hEq
  -- 若 Y 与 ys 不同，则极小性给出严格反向不等式，与 D 的上界冲突
  have hYeq : Y = ys := by
    by_contra hne
    have hlt := hmin Y hY hne
    rw [← hEq] at hlt
    -- hlt : a*Y - b*D < a*Y - b*c*Y^β
    have h1 : b * (c * Y ^ β) < b * D := by linarith
    have h2 : c * Y ^ β < D := lt_of_mul_lt_mul_left h1 hb.le
    linarith
  refine ⟨hYeq, ?_⟩
  -- 代回 Y = ys，只剩一次约去 b
  have hbne : b ≠ 0 := hb.ne'
  rw [hYeq] at hEq
  have h3 : b * D = b * (c * ys ^ β) := by linarith
  exact mul_left_cancel₀ hbne h3

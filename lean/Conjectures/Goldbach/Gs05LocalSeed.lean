import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Gs05LocalSeed : (by
  classical
  exact
    let D := fun h x y z : ℝ => y+z+(h-3)*x-x^2; ∀ c d : ℝ, c ∈ Set.Icc (1/4:ℝ) (13/50) → d ∈ Set.Icc (7/100:ℝ) (3/40) → 0 ≤ D 2 c c d ∧ 0 ≤ D 0 d c 0) := by
  intro D c d hc hd
  unfold D
  constructor
  · have h := mul_self_le_mul_self (by linarith only [hc.1] : 0 ≤ c) hc.2
    linarith only [h, hd.1]
  · have h := mul_self_le_mul_self (by linarith only [hd.1] : 0 ≤ d) hd.2
    linarith only [h, hd.2, hc.1]

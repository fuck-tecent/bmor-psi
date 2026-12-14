import Mathlib

theorem Conjectures.Goldbach.BealGroupFloor : (by
  classical
  exact
    ∀ e : ℕ, 2 ≤ e →
    let j := (e+4095)/4096
    let d := e/j
    min e 7 ≤ d) := by
  intro e he j d
  have hj : 0 < j := by unfold j; omega
  apply (Nat.le_div_iff_mul_le hj).mpr
  by_cases h : e ≤ 4096
  · have t : j = 1 := by unfold j; omega
    rw [t,mul_one]
    exact min_le_left _ _
  · exact (Nat.mul_le_mul_right j (min_le_right e 7)).trans (by unfold j; omega)


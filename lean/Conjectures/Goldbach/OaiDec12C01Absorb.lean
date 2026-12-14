import Mathlib

theorem Conjectures.Goldbach.OaiDec12C01Absorb : (by
  classical
  exact
    ∀ {k a k' a' dk da ε c t B : ℝ}
        (h : k ≤ t + ε * a + c * B)
        (hk : |k' - k| ≤ dk) (ha : |a' - a| ≤ da)
        (hε : 0 < ε) (hB : 1 ≤ B), k' ≤ t + ε * a' + (c + |dk + ε * da|) * B) := by
  intro k a k' a' dk da ε c t B h hk ha hε hB
  have h1 := (abs_le.mp hk).2
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp ha).1 hε.le
  have h3 := (le_abs_self (dk + ε * da)).trans
    (le_mul_of_one_le_right (abs_nonneg _) hB)
  linarith

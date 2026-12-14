import Mathlib

theorem Conjectures.Goldbach.OaiDec12C03CombineHeightcostLe : (by
  classical
  exact
    ∀ {r s : ℝ}, ∀ {X Y Z A B C : ℝ}
        (hX : 0 ≤ X) (hY : 0 ≤ Y) (hA : 0 ≤ A) (hB : 0 ≤ B)
        (hZ : Z ≤ X * Y) (hC : C ≤ 1 + (A + B))
        (hr : 3 + X + A ≤ r) (hs : 3 + Y + B ≤ s), 3 + Z + C ≤ r * s) := by
  intro r s X Y Z A B C hX hY hA hB hZ hC hr hs
  refine le_trans ?_ (mul_le_mul hr hs (by positivity) (by linarith))
  nlinarith [mul_nonneg hX hB, mul_nonneg hA hY, mul_nonneg hA hB]

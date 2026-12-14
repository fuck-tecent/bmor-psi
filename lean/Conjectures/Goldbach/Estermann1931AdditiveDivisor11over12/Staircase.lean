import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace Estermann

theorem reciprocal_oscillation {X u v B W : ℝ}
    (hX : 0 < X) (hXu : X ≤ u) (huv : u ≤ v) (hW : v-u ≤ W) (hB : 0 ≤ B) :
    B/u - B/v ≤ B*W/X^2 := by
  have hu : 0 < u := hX.trans_le hXu
  have hv : 0 < v := hu.trans_le huv
  have hW0 : 0 ≤ W := (sub_nonneg.mpr huv).trans hW
  have hden : X^2 ≤ u*v := by
    rw [pow_two]
    exact mul_le_mul hXu (hXu.trans huv) hX.le hu.le
  calc
    _ = B*(v-u)/(u*v) := by field_simp
    _ ≤ _ := div_le_div₀ (mul_nonneg hB hW0)
      (mul_le_mul_of_nonneg_left hW hB) (sq_pos_of_pos hX) hden

theorem lower_oscillation {X u v B W : ℝ}
    (hX : 0 < X) (hXu : X ≤ u) (huv : u ≤ v) (hW : v-u ≤ W) (hB : 0 ≤ B) :
    max v (B/u) - max u (B/v) ≤ W + B*W/X^2 := by
  have hW0 : 0 ≤ W := (sub_nonneg.mpr huv).trans hW
  have hD : 0 ≤ B*W/X^2 := by positivity
  have hrec := reciprocal_oscillation hX hXu huv hW hB
  rw [sub_le_iff_le_add]
  apply max_le
  · linarith [le_max_left u (B/v)]
  · linarith [le_max_right u (B/v)]

end Estermann

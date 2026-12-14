import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part093
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part083

section
namespace RootTwoDot.HinzWeightedFinalBridge


theorem hinz_frozen_verified :
    (by
  classical
  exact ∃ N : ℕ, ∀ z : QuadraticAlgebra ℤ 1 2,
    0 < 2 * z.re + 2 * z.im → 0 < QuadraticAlgebra.norm z →
    (N : ℤ) ≤ QuadraticAlgebra.norm z →
    (⟨-1, 1⟩ : QuadraticAlgebra ℤ 1 2) ∣ z →
    ∃ p q : QuadraticAlgebra ℤ 1 2,
      Prime p ∧ 0 < 2 * p.re + 2 * p.im ∧ 0 < QuadraticAlgebra.norm p ∧
      0 < 2 * q.re + 2 * q.im ∧ 0 < QuadraticAlgebra.norm q ∧
      (Prime q ∨ ∃ a b : QuadraticAlgebra ℤ 1 2,
        Prime a ∧ Prime b ∧
        0 < 2 * a.re + 2 * a.im ∧ 0 < QuadraticAlgebra.norm a ∧
        0 < 2 * b.re + 2 * b.im ∧ 0 < QuadraticAlgebra.norm b ∧ q = a * b) ∧
      p + q = z) := by
  let r : ℝ := 1 + Real.sqrt 2
  let s : ℝ := 1 - Real.sqrt 2
  have ht : r+s=2 := by unfold r s; ring
  have hn : r*s= -1 := by
    unfold r s
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hr : 1<r := lt_add_of_pos_right 1 (Real.sqrt_pos.mpr (by norm_num))
  exact frozen_hinz_of_actual_raw ht hn hr
    (actualRawRosserLower_of_loss_bounds ht hn hr (actualRosserLossBounds_verified ht hn hr))

end RootTwoDot.HinzWeightedFinalBridge

end

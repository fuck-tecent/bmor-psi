import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part093
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part083

section
namespace GoldbachDot.HinzWeightedFinalBridge

 
theorem hinz_frozen_verified :
    (by
  classical
  exact ∃ N : ℕ, ∀ z : QuadraticAlgebra ℤ 1 1,
    0 < 2 * z.re + z.im → 0 < QuadraticAlgebra.norm z →
    (N : ℤ) ≤ QuadraticAlgebra.norm z →
    ∃ p q : QuadraticAlgebra ℤ 1 1,
      Prime p ∧ 0 < 2 * p.re + p.im ∧ 0 < QuadraticAlgebra.norm p ∧
      0 < 2 * q.re + q.im ∧ 0 < QuadraticAlgebra.norm q ∧
      (Prime q ∨ ∃ a b : QuadraticAlgebra ℤ 1 1,
        Prime a ∧ Prime b ∧
        0 < 2 * a.re + a.im ∧ 0 < QuadraticAlgebra.norm a ∧
        0 < 2 * b.re + b.im ∧ 0 < QuadraticAlgebra.norm b ∧ q = a * b) ∧
      p + q = z) := by
  let r : ℝ := (1+Real.sqrt 5)/2
  let s : ℝ := 1-r
  have h5 : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have ht : r+s=1 := by unfold s; ring
  have hn : r*s= -1 := by unfold s r; nlinarith
  have hr : 1<r := by
    have h : 1<Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    unfold r
    linarith
  exact frozen_hinz_of_actual_raw ht hn hr
    (actualRawRosserLower_of_loss_bounds ht hn hr (actualRosserLossBounds_verified ht hn hr))

end GoldbachDot.HinzWeightedFinalBridge

end

import Conjectures.Tfc.Tf022Part01.MomentBalance
open MeasureTheory
namespace HardCap
theorem peak_dominates_moment {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} {q M : ℝ} (hq : 2 < q) (hm : ∀ᵐ x ∂μ, |u x| ≤ M)
    (hA : Integrable (fun x => |u x| ^ (2:ℕ)) μ) (hB : Integrable (fun x => |u x| ^ q) μ) :
    (∫ x, |u x|^q ∂μ) ≤ M^(q-2)*(∫ x, |u x|^2 ∂μ) := by
  rw [← integral_const_mul]
  apply integral_mono_ae hB (hA.const_mul _)
  filter_upwards [hm] with x hx
  calc
    |u x|^q = |u x|^(q-2)*|u x|^(2:ℕ) := by
      rw [← Real.rpow_natCast]
      rcases (abs_nonneg (u x)).eq_or_lt with he|he
      · rw [←he,Real.zero_rpow (by linarith : q ≠ 0),Real.zero_rpow (by linarith : q-2 ≠ 0),zero_mul]
      · rw [← Real.rpow_add he]; congr 1; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hx (by linarith)) (sq_nonneg _)
end HardCap

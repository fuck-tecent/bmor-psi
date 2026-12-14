import Conjectures.Tfc.Tf004.SolutionRegularity
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
open TfcTf000 MeasureTheory
open scoped ENNReal
namespace HardCap
theorem all_powers {a : Parameters} {u : Profile a.N} (hu : IsGroundState a u)
    {s : ℝ} (hs : 2 ≤ s) : Integrable (absPow s u) (lebesgue a.N) := by
  let M := lpNorm u ∞ (lebesgue a.N)
  have hm := ae_le_lpNorm_exponent_top (hu.isSolution.memLp_top hu.isAdmissible)
  have h2 := hu.isSolution.1.1.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  apply (h2.const_mul (M^(s-2))).mono'
    ((hu.isSolution.1.1.aestronglyMeasurable.aemeasurable.abs.pow_const s).aestronglyMeasurable)
  filter_upwards [hm] with x hx
  change ‖(|u x|^s)‖ ≤ M^(s-2)*‖u x‖^2
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hv : |u x| ≤ M := by simpa [Real.norm_eq_abs] using hx
  rcases eq_or_lt_of_le (abs_nonneg (u x)) with hz|hz
  · rw [←hz,Real.zero_rpow (by linarith : s≠0)]; simp
  have hh := Real.rpow_le_rpow (abs_nonneg _) hv (by linarith : 0≤ s-2)
  calc
    _ = |u x|^(s-2)*|u x|^2 := by
      rw [← Real.rpow_two,← Real.rpow_add hz]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
end HardCap

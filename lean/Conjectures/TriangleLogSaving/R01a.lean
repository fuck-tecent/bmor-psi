import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

theorem Conjectures.TriangleLogSaving.R01a : (∀ (c : ℕ → ℂ) (z : ℂ), (∀ j, ‖c j‖ ≤ 1) → ‖z‖ < 1 →
 Summable (fun j : ℕ => c (j+1) * z^(j+1)) ∧
 ‖∑' j : ℕ, c (j+1) * z^(j+1)‖ ≤ ‖z‖ / (1-‖z‖)) := by
  intro c z hc hz
  have hbound (j : ℕ) : ‖c (j+1)*z^(j+1)‖ ≤ ‖z‖^(j+1) := by
    rw [norm_mul,norm_pow]
    exact (mul_le_mul_of_nonneg_right (hc (j+1)) (pow_nonneg (norm_nonneg z) _)).trans_eq (one_mul _)
  have hg := hasSum_geometric_of_lt_one (norm_nonneg z) hz
  have hG : HasSum (fun j : ℕ => ‖z‖^(j+1)) (‖z‖/(1-‖z‖)) := by
    simpa only [pow_succ',div_eq_mul_inv] using hg.mul_left ‖z‖
  exact ⟨hG.summable.of_norm_bounded hbound,tsum_of_norm_bounded hG hbound⟩

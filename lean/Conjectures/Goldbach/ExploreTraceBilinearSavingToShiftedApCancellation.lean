import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

theorem Conjectures.Goldbach.ExploreTraceBilinearSavingToShiftedApCancellation : (letI := Classical.propDecidable;
∀ (J : Finset ℕ) (B : ℕ → ℂ) (X q δ C : ℝ),
  16 ≤ X → 2 ≤ q → 0 < δ → 0 ≤ C →
  (J.card : ℝ) ≤ (Real.log X) ^ 2 →
  (∀ j ∈ J, ‖B j‖ ≤ C * X * (q ^ (-δ))) →
  ‖∑ j ∈ J, B j‖ ≤ C * X * ((Real.log X) ^ 2) * (q ^ (-δ))) := by
  classical
  intro J B X q δ C hX hq hδ hC hcard hB
  have hX0 : 0 ≤ X := le_trans (by norm_num) hX
  have hq0 : 0 ≤ q := le_trans (by norm_num) hq
  have hM : 0 ≤ C * X * (q ^ (-δ)) :=
    mul_nonneg (mul_nonneg hC hX0) (Real.rpow_nonneg hq0 _)
  calc
    ‖∑ j ∈ J, B j‖ ≤ ∑ j ∈ J, ‖B j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ J, C * X * (q ^ (-δ)) := Finset.sum_le_sum hB
    _ = (J.card : ℝ) * (C * X * (q ^ (-δ))) := by simp
    _ ≤ ((Real.log X) ^ 2) * (C * X * (q ^ (-δ))) :=
      mul_le_mul_of_nonneg_right hcard hM
    _ = C * X * ((Real.log X) ^ 2) * (q ^ (-δ)) := by
      ac_rfl

import Mathlib

open MeasureTheory

theorem Conjectures.TriangleLogSaving.N02a : (∀ g : ℝ → ℂ, Continuous g →
 (∫ y in (0 : ℝ)..1, g (y - (⌊y + 1/2⌋ : ℤ))) = ∫ t in (-1/2 : ℝ)..(1/2 : ℝ), g t) := by
  intro g hg
  let f := fun y : ℝ => g (y - (⌊y + 1/2⌋ : ℤ))
  have left : g =ᵐ[volume.restrict (Set.uIoc (0 : ℝ) (1/2))] f := by
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1/2)]
    have ne : ∀ᵐ y : ℝ ∂volume, y ≠ 1/2 := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae ne] with y hy hne
    have h := lt_of_le_of_ne hy.2 hne
    have hz : ⌊y + 1/2⌋ = (0 : ℤ) := Int.floor_eq_iff.mpr (by
      constructor <;> norm_num <;> linarith [hy.1])
    simp only [f, hz, Int.cast_zero, sub_zero]
  have right : (fun y : ℝ => g (y-1)) =ᵐ[volume.restrict (Set.uIoc (1/2 : ℝ) 1)] f := by
    rw [Set.uIoc_of_le (by norm_num : (1/2 : ℝ) ≤ 1)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hz : ⌊y + 1/2⌋ = (1 : ℤ) := Int.floor_eq_iff.mpr (by
      constructor <;> norm_num <;> linarith [hy.1, hy.2])
    simp only [f, hz, Int.cast_one]
  have hl : IntervalIntegrable f volume 0 (1/2) :=
    (hg.intervalIntegrable _ _).congr_ae left
  have hr : IntervalIntegrable f volume (1/2) 1 :=
    ((hg.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _).congr_ae right
  change (∫ y in (0 : ℝ)..1, f y) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr,
    ← intervalIntegral.integral_congr_ae_restrict left,
    ← intervalIntegral.integral_congr_ae_restrict right,
    intervalIntegral.integral_comp_sub_right, sub_self,
    show (1/2 : ℝ) - 1 = -1/2 by norm_num, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

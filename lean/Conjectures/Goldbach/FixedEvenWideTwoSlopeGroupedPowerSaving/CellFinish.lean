import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.OscPiece
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.GramFinish
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.FirstError
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.FirstCS
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.CorrSplit
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.CorrDiag

open Finset
noncomputable section
namespace Slope

namespace Data
variable {p : Data}


private theorem shifts_card (hp : p.OK) : (p.shifts.card : ℝ) ≤ 2*p.X^77 := by
  have hx : 0 ≤ p.X := (by norm_num : (0:ℝ) ≤ 1000000).trans hp.big
  unfold shifts
  rw [Nat.card_Icc]
  simp only [Nat.add_sub_cancel]
  exact Nat.floor_le (by positivity)

private theorem freq_card (hp : p.OK) : ((freq ⌊p.X^180⌋₊).card:ℝ) ≤ 3*p.X^180 := by
  have hx : 1 ≤ p.X := (by norm_num : (1:ℝ) ≤ 1000000).trans hp.big
  have hcard (H : ℕ) : (freq H).card ≤ 2*H+1 := by
    unfold freq
    refine card_erase_le.trans ?_
    rw [Int.card_Icc]
    omega
  have h := Nat.cast_le (α := ℝ) |>.mpr (hcard ⌊p.X^180⌋₊)
  push_cast at h
  linarith only [h, Nat.floor_le (show 0 ≤ p.X^180 by positivity), one_le_pow₀ (n := 180) hx]

private theorem sum_bnd {ι : Type} {A : Finset ι} {g : ι → ℂ} {K : ℝ}
    (h : ∀ i ∈ A, ‖g i‖ ≤ K) : ‖∑ i ∈ A, g i‖ ≤ A.card * K :=
  (norm_sum_le _ _).trans ((sum_le_sum h).trans_eq (by rw [sum_const, nsmul_eq_mul]))

private theorem budget (hp : p.OK) :
    ‖p.off - ∑ f ∈ p.shifts, ∑ h ∈ freq ⌊p.X^180⌋₊, p.osc f h‖ ≤
      160 * p.X^51066 := by
  have hx : 1 ≤ p.X := (by norm_num : (1:ℝ) ≤ 1000000).trans hp.big
  unfold off osc
  rw [← sum_sub_distrib]
  calc
    _ ≤ p.shifts.card * (p.Y.card * (p.U.card * (20*p.X^20066))) := by
      apply sum_bnd
      intro f hf
      rw [sum_comm (s := freq _), ← sum_sub_distrib]
      apply sum_bnd
      intro y _
      rw [sum_comm (s := freq _), ← sum_sub_distrib]
      apply sum_bnd
      intro u hu
      by_cases hv : p.valid f u y
      · simp only [ite_eq_left hv]
        exact piece_bound hp hf hu hv
      · simp only [ite_eq_right hv, sum_const_zero, sub_zero, norm_zero]
        positivity
    _ ≤ (2*p.X^77) * (2*p.X^20000 * (2*p.X^10923 * (20*p.X^20066))) := by
      gcongr
      · exact shifts_card hp
      · exact hp.Y_card
      · exact hp.U_card
    _ = 160 * (p.X^77 * p.X^20000 * p.X^10923 * p.X^20066) := by ring
    _ = _ := by rw [← pow_add, ← pow_add, ← pow_add]

private theorem off_norm (hp : p.OK) : ‖p.off‖ ≤ 166 * p.X^51066 := by
  have hx : 1 ≤ p.X := (by norm_num : (1:ℝ) ≤ 1000000).trans hp.big
  let z := ∑ f ∈ p.shifts, ∑ h ∈ freq ⌊p.X^180⌋₊, p.osc f h
  have hz : ‖z‖ ≤ 6 * p.X^51066 := by
    calc
      _ ≤ p.shifts.card * (((freq ⌊p.X^180⌋₊).card:ℝ) * p.X^50770) :=
        sum_bnd (fun f _ => sum_bnd (fun _ hh => osc_bound hp f hh))
      _ ≤ 2*p.X^77 * (3*p.X^180 * p.X^50770) := by
        gcongr
        · exact shifts_card hp
        · exact freq_card hp
      _ = 6 * (p.X^77 * p.X^180 * p.X^50770) := by ring
      _ ≤ _ := by
        rw [← pow_add, ← pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) (by norm_num)
  calc
    _ ≤ ‖p.off - z‖ + ‖z‖ := norm_le_norm_sub_add _ _
    _ ≤ 160 * p.X^51066 + 6 * p.X^51066 := add_le_add (budget hp) hz
    _ = _ := by ring

private theorem second_upper (hp : p.OK) : p.second ≤ p.X^51067 := by
  have hx : 1 ≤ p.X := (by norm_num : (1:ℝ) ≤ 1000000).trans hp.big
  calc
    _ ≤ ‖(p.second : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    _ = ‖p.diag + p.off + star p.off‖ := by rw [second_eq hp]
    _ ≤ ‖p.diag‖ + ‖p.off‖ + ‖star p.off‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ p.X^51066 + 166 * p.X^51066 + 166 * p.X^51066 := by
      rw [norm_star]
      exact add_le_add (add_le_add ((diag_bound hp).trans
        (pow_le_pow_right₀ hx (by decide))) (off_norm hp)) (off_norm hp)
    _ = p.X^51066 * 333 := by ring
    _ ≤ p.X^51066 * p.X :=
      mul_le_mul_of_nonneg_left ((by norm_num : (333:ℝ) ≤ 1000000).trans hp.big) (by positivity)
    _ = _ := (pow_succ _ _).symm

/-- The estimate is uniform in the subset of the n interval and in all four weights. -/
theorem total_bound (hp : p.OK) : ‖p.total‖ ≤ p.X^50999 := by
  have hx : 1 ≤ p.X := (by norm_num : (1:ℝ) ≤ 1000000).trans hp.big
  have hc : ‖p.core‖ ≤ p.X^50998 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    calc
      _ ≤ p.X^50926 * p.X^51067 := (core_sq hp).trans
        (mul_le_mul_of_nonneg_left (second_upper hp) (by positivity))
      _ ≤ _ := by
        rw [← pow_add, ← pow_mul]
        exact pow_le_pow_right₀ hx (by decide)
  calc
    _ ≤ ‖p.total - p.core‖ + ‖p.core‖ := norm_le_norm_sub_add _ _
    _ ≤ p.X^50998 + p.X^50998 := add_le_add ((total_core hp).trans (pow_le_pow_right₀ hx (by decide))) hc
    _ = p.X^50998 * 2 := (mul_two _).symm
    _ ≤ p.X^50998 * p.X :=
      mul_le_mul_of_nonneg_left ((by norm_num : (2:ℝ) ≤ 1000000).trans hp.big) (by positivity)
    _ = _ := (pow_succ _ _).symm

end Data
end Slope
end

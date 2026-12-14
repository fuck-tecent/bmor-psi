import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.KernelBounds

noncomputable section

open Set MeasureTheory

namespace AquilaSpline

def gridPt (H j : ℕ) : ℝ := j/H

theorem gridPt_mono {H : ℕ} (hH : 0 < H) : Monotone (gridPt H) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg _)

theorem gridPt_len {H : ℕ} (hH : 0 < H) (j : ℕ) : gridPt H (j+1)-gridPt H j = 1/(H:ℝ) := by
  unfold gridPt
  push_cast
  ring

theorem grid_integral_lower {f : ℝ → ℝ} (hf : Continuous f) (hm : Antitone f)
    {H : ℕ} (hH : 0 < H) {i j : ℕ} (hij : i ≤ j) :
    (1/(H:ℝ))*(∑ k ∈ Finset.Ico i j, f (gridPt H (k+1))) ≤
      ∫ x in gridPt H i..gridPt H j, f x := by
  rw [Finset.mul_sum, ← intervalIntegral.sum_integral_adjacent_intervals_Ico hij
    (fun k _ ↦ hf.intervalIntegrable (gridPt H k) (gridPt H (k+1)))]
  apply Finset.sum_le_sum
  intro k _
  have he := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun _ ↦ f (gridPt H (k+1))) (g := f)
    (gridPt_mono hH (Nat.le_succ k)) intervalIntegrable_const (hf.intervalIntegrable _ _)
    (fun x hx ↦ hm hx.2)
  simpa only [intervalIntegral.integral_const,smul_eq_mul,gridPt_len hH] using he

theorem grid_integral_upper {f : ℝ → ℝ} (hf : Continuous f) (hm : Antitone f)
    {H : ℕ} (hH : 0 < H) {i j : ℕ} (hij : i ≤ j) :
    (∫ x in gridPt H i..gridPt H j, f x) ≤
      (1/(H:ℝ))*(∑ k ∈ Finset.Ico i j, f (gridPt H k)) := by
  rw [Finset.mul_sum, ← intervalIntegral.sum_integral_adjacent_intervals_Ico hij
    (fun k _ ↦ hf.intervalIntegrable (gridPt H k) (gridPt H (k+1)))]
  apply Finset.sum_le_sum
  intro k _
  have he := intervalIntegral.integral_mono_on (μ := volume)
    (f := f) (g := fun _ ↦ f (gridPt H k)) (gridPt_mono hH (Nat.le_succ k))
    (hf.intervalIntegrable _ _) intervalIntegrable_const (fun x hx ↦ hm hx.1)
  simpa only [intervalIntegral.integral_const,smul_eq_mul,gridPt_len hH] using he

def negativeSample (H j : ℕ) : ℝ := cumulative (-(3/4)) (gridPt H j)

theorem negativeSample_initial {H j : ℕ} (hH : 0 < H) (hj : j ≤ H) :
    negativeSample H j = 1 := by
  apply cumulative_initial
  exact (div_le_one (Nat.cast_pos.mpr hH)).mpr (Nat.cast_le.mpr hj)

theorem gridPt_sub_one {H : ℕ} (hH : 0 < H) (n : ℕ) :
    gridPt H (H+n+1)-1 = gridPt H (n+1) := by
  have hh : (H:ℝ) ≠ 0 := (Nat.cast_pos.mpr hH).ne'
  unfold gridPt
  push_cast
  field_simp
  ring

theorem negativeSample_lower {H : ℕ} (hH : 0 < H) (n : ℕ) :
    (∑ k ∈ Finset.Ico 0 (n+1), negativeSample H (k+1)) +
      4*(∑ k ∈ Finset.Ico (n+1) (H+n), negativeSample H (k+1)) ≤
      4*(H+n:ℕ)*negativeSample H (H+n+1) := by
  let G := cumulative (-(3/4))
  have hc : Continuous G := cumulative_continuous _
  have hm : Antitone G := negative_cumulative_anti (by norm_num) (by norm_num)
  have hP : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  have h₁ := grid_integral_lower hc hm hH (Nat.zero_le (n+1))
  have h₂ := grid_integral_lower hc hm hH (show n+1 ≤ H+n+1 by omega)
  have ht : 1 ≤ gridPt H (H+n+1) := by
    rw [gridPt,le_div_iff₀ hP]
    push_cast
    linarith
  have hi := cumulative_identity (3/4) ht
  rw [gridPt_sub_one hH] at hi
  change gridPt H (H+n+1)*G (gridPt H (H+n+1)) =
    (1-3/4)*(∫ x in 0..gridPt H (n+1), G x) + ∫ x in gridPt H (n+1)..gridPt H (H+n+1), G x at hi
  rw [show gridPt H 0 = 0 by simp [gridPt]] at h₁
  rw [Finset.sum_Ico_succ_top (show n+1 ≤ H+n by omega)] at h₂
  change (∑ k ∈ Finset.Ico 0 (n+1), G (gridPt H (k+1))) +
    4*(∑ k ∈ Finset.Ico (n+1) (H+n), G (gridPt H (k+1))) ≤ 4*(H+n:ℕ)*G (gridPt H (H+n+1))
  have hh : (H:ℝ) * gridPt H (H+n+1) = (H+n+1:ℕ) := by unfold gridPt; field_simp
  have h₃ := add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : 0 ≤ (1-3/4:ℝ))) h₂
  rw [← hi] at h₃
  have hh' := mul_le_mul_of_nonneg_left h₃ hP.le
  field_simp at hh'
  push_cast at hh ⊢
  nlinarith only [hh',congrArg (fun z : ℝ ↦ z*G (gridPt H (H+n+1))) hh]

end AquilaSpline

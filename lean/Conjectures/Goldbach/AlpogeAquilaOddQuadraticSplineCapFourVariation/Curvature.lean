import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.GramInteger
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.OrbitSmooth

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace Fit

theorem B2vec_bound : ‖B2vec‖ ≤ 1023081/1000000 := by
  have h := norm_sq_toLp_corr B2_memLp
  change ‖B2vec‖^2 = corrReal B2 0 at h
  have ht := corr_B2_integer (D := 1) (by decide) 0
  rw [gramCurvature_zero_value] at ht
  norm_num at ht
  rw [ht] at h
  nlinarith only [h,norm_nonneg B2vec]

theorem tent_bound (x t : ℝ) (ht : 0 ≤ t) :
    0 ≤ max (x-t) 0+max (x+t) 0-2*max x 0 ∧
    max (x-t) 0+max (x+t) 0-2*max x 0 ≤ t := by
  rcases le_total x (-t) with h | h
  · rw [max_eq_right (by linarith : x-t ≤ 0),max_eq_right (by linarith : x+t ≤ 0),
      max_eq_right (by linarith : x ≤ 0)]
    constructor <;> linarith
  · rw [max_eq_left (by linarith : 0 ≤ x+t)]
    rcases le_total x 0 with hh | hh
    · rw [max_eq_right hh,max_eq_right (by linarith : x-t ≤ 0)]
      constructor <;> linarith
    · rw [max_eq_left hh]
      rcases le_total x t with hh' | hh'
      · rw [max_eq_right (by linarith : x-t ≤ 0)]
        constructor <;> linarith
      · rw [max_eq_left (by linarith : 0 ≤ x-t)]
        constructor <;> linarith

theorem curvature_corr (t : ℝ) (ht : 0 ≤ t) :
    2*(corrReal B2 0-corrReal B2 t) ≤ variationNumber^2*t := by
  have h : 2*(corrReal B2 0-corrReal B2 t) =
      2*corrReal B2 0-corrReal B2 t-corrReal B2 (-t) := by rw [corr_neg]; ring
  rw [h,corr_B2,corr_B2,corr_B2]
  simp only [sub_zero,sub_neg_eq_add]
  unfold variationNumber
  rw [sq,Finset.sum_mul]
  simp_rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  let d := place j-place i
  let k := max (d-t) 0+max (d+t) 0-2*max d 0
  obtain ⟨hk,ht'⟩ := tent_bound d t ht
  change _ ≤ |change i| * |change j| * t
  calc
    _ = (change i*change j)*k := by dsimp [k,d]; ring
    _ ≤ |change i*change j| * k := mul_le_mul_of_nonneg_right (le_abs_self _) hk
    _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht' (by positivity)

theorem curvature_diff_nonneg (t : ℝ) (ht : 0 ≤ t) :
    ‖diffL t B2vec‖ ≤ variationNumber*Real.sqrt t := by
  have hv : 0 ≤ variationNumber := Finset.sum_nonneg (fun i _ ↦ abs_nonneg _)
  have h := norm_sq_toLp_corr (memLp_step B2_memLp t)
  rw [← diffL_eq_step B2_memLp,corr_step_zero B2_memLp] at h
  change ‖diffL t B2vec‖^2 = _ at h
  have hc := curvature_corr t ht
  have hh : (variationNumber*Real.sqrt t)^2 = variationNumber^2*t := by rw [mul_pow,Real.sq_sqrt ht]
  nlinarith only [h,hc,hh,mul_nonneg hv (Real.sqrt_nonneg t),norm_nonneg (diffL t B2vec)]

theorem curvature_exchange (a b : ℝ) :
    ‖translateL a B2vec-translateL b B2vec‖ ≤ variationNumber*Real.sqrt |a-b| := by
  wlog h : a ≤ b generalizing a b
  · rw [norm_sub_rev,abs_sub_comm]
    exact this b a (le_of_not_ge h)
  have he : translateL a B2vec-translateL b B2vec = translateL a (diffL (b-a) B2vec) := by
    rw [diffL,map_sub,← translateL_add]
    rw [show a+(b-a) = b by ring]
  rw [he,translateL_norm,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  exact curvature_diff_nonneg _ (sub_nonneg.mpr h)

end Fit
end AquilaSpline

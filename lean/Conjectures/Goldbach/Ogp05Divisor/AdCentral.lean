import Conjectures.Goldbach.Ogp05Divisor.AdTransfer
import Conjectures.Goldbach.Ogp05Divisor.AdPTail
import Conjectures.Goldbach.Ogp05Divisor.AdPApprox

open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Dv05Aux

lemma tiny_angle {v t A : ℝ} (hv : 1 ≤ v) (ha : 0 < A) (ht : |t| ≤ v^(-3/8:ℝ)) :
    A * |t| * log v + 564/v ≤ (8*A+564)*v^(-1/4:ℝ) := by
  have hv' : 0 < v := by linarith
  have hl : log v ≤ 8 * v^(1/8:ℝ) := by
    linarith [Real.log_le_rpow_div hv'.le (by norm_num : (0:ℝ)<1/8)]
  rw [add_mul]
  apply add_le_add
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left ht ha.le) hl (log_nonneg hv)
      (by positivity)).trans_eq ?_
    rw [show (-1/4:ℝ) = -3/8 + 1/8 by norm_num,Real.rpow_add hv']
    ring
  · rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hv (by norm_num))
      (by norm_num)

theorem central :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, |t| ≤ (V X)^(-3/8:ℝ) →
      ‖total X t - (Real.exp (-(V X)*t^2):ℂ)‖ ≤ C * (V X)^(-1/4:ℝ) := by
  obtain ⟨A,ha,he⟩ := tail
  obtain ⟨B,hb,hf⟩ := approx
  obtain ⟨_,_,hm⟩ := mertens
  have hr := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/8)).comp p_v_lim
  refine ⟨8*A+564+B,by positivity,?_⟩
  filter_upwards [he,hf,hm,p_y_event,eventually_ge_atTop 10000,
    p_v_lim.eventually (eventually_ge_atTop 1),
    hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/200))] with X h₁ h₂ h₃ hy hx hv hu
  intro t ht
  have hr' : V X ^ (-3/8:ℝ) ≤ 1/200 := by rw [neg_div];exact le_of_lt hu
  have h := Sieve.compare hx hv hy.2.2.1 h₃.2 (ht.trans hr')
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (model X t) _).trans
    (add_le_add ?_ (h₂ t ht))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (trunc X t) _).trans
    ((add_le_add (h₁ t) h).trans (tiny_angle hv ha ht))

end Dv05Aux

import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.BaseDirect

-- Adapted from the Goldbach community proof Greaves1982WeightedSieveRoughP2Goldbach.
namespace OriginSieve
open Finset Filter MeasureTheory intervalIntegral
open BuchstabSwitching ChenCore BjsBridge ChenMertens SieveDirect
open scoped BigOperators Classical Topology
noncomputable section

lemma integral_inv_sub_one {s : ℝ} (hs : 2 ≤ s) :
    ∫ t in (2 : ℝ)..s, 1 / (t - 1) = Real.log (s - 1) := by
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) s,
      HasDerivAt (fun x : ℝ => Real.log (x - 1)) (1 / (t - 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le hs] at ht
    have hne : t - 1 ≠ 0 := by linarith [ht.1]
    have h1 := ((hasDerivAt_id t).sub_const 1).log hne
    simpa [one_div] using h1
  have hint : IntervalIntegrable (fun t : ℝ => 1 / (t - 1)) volume 2 s := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hs]
    have hsub : ContinuousOn (fun t : ℝ => t - 1) (Set.Icc 2 s) := continuousOn_id.sub continuousOn_const
    refine continuousOn_const.div hsub ?_
    intro t ht
    have hpos : (0 : ℝ) < t - 1 := by linarith [ht.1]
    exact hpos.ne'
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hlog1 : Real.log ((2 : ℝ) - 1) = 0 := by norm_num
  rw [hval, hlog1, sub_zero]

lemma u_f_eq_log_on_two_four {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    u_f s = Real.log (s - 1) := by
  have hI := u_f_integral_eq (a := 2) le_rfl hs2
  have hf2 : u_f 2 = 0 := u_f_le_two le_rfl
  have hcongr : ∫ t in (2 : ℝ)..s, u_F (t - 1) / (t - 1) = ∫ t in (2 : ℝ)..s, 1 / (t - 1) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hs2] at ht
    rw [u_F_on_zero_three (by linarith [ht.1]) (by linarith [ht.2])]
  rw [hcongr, integral_inv_sub_one hs2] at hI
  linarith

lemma logaux {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1+x) ≤ x*(x+4)/(2*(x+2)) := by
  let r := x/(x+2)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr1 : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h := Real.log_div_le_sum_range_add hr hr1 1
  rw [show (1+r)/(1-r) = 1+x by
    have h1 : 0 < 1-r := by linarith
    rw [div_eq_iff h1.ne']
    dsimp [r]
    field_simp
    ring] at h
  norm_num [sum_range_succ] at h
  have hs : 0 < 1-r^2 := by nlinarith
  have he : x*(x+4)/(2*(x+2)) = 2*r + r^2/(1-r) := by
    have h1 : 0 < 1-r := by linarith
    field_simp
    unfold r
    field_simp
    ring
  rw [he]
  have h2 : 2*(r^3/(1-r^2)) ≤ r^2/(1-r) := by
    have h1 : 0 < 1-r := by linarith
    rw [← mul_div_assoc, div_le_div_iff₀ hs h1]
    nlinarith only [sq_nonneg (r*(1-r))]
  linarith

def env (t : ℝ) := 1 + (t-3)^2 / (2*(t-1))

lemma env_deriv (t : ℝ) (ht : 3 ≤ t) :
    HasDerivAt env ((t-3)*(t+1)/(2*(t-1)^2)) t := by
  have h := (((hasDerivAt_id' t).sub_const 3).pow 2).div
    (((hasDerivAt_id' t).sub_const 1).const_mul 2) (by dsimp; linarith)
  convert! h.const_add 1 using 1
  norm_num
  have : 0 < t-1 := by linarith
  field_simp
  ring

lemma Fbound {s : ℝ} (hs : 3 ≤ s) (hs' : s ≤ 21/5) : u_F s ≤ env s := by
  have hI := u_F_integral_eq (a := 3) (by norm_num) hs
  rw [u_F_on_zero_three (s := 3) (by norm_num) (by norm_num)] at hI
  have h1 : IntervalIntegrable (fun t : ℝ => u_f (t - 1) / (t - 1)) volume 3 s := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hs]
    have hsub : ContinuousOn (fun t : ℝ => t - 1) (Set.Icc 3 s) := continuousOn_id.sub continuousOn_const
    refine (u_f_continuousOn.comp hsub fun t ht => by simp; linarith [ht.1]).div hsub
      fun t ht => ne_of_gt (by linarith [ht.1])
  have h2 : IntervalIntegrable (fun t : ℝ => (t-3)*(t+1)/(2*(t-1)^2)) volume 3 s := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hs]
    refine ContinuousOn.div ((continuousOn_id.sub continuousOn_const).mul (continuousOn_id.add continuousOn_const)) (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)) ?_
    intro t ht
    have : 0 < t-1 := by linarith [ht.1]
    exact ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos this))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := env)
    (fun t ht => env_deriv t (by rw [Set.uIcc_of_le hs] at ht; exact ht.1)) h2
  have hle := intervalIntegral.integral_mono_on hs h1 h2 (by
    intro t ht
    have ht1 : 0 < t-1 := by linarith [ht.1]
    rw [u_f_eq_log_on_two_four (by linarith [ht.1]) (by linarith [ht.2])]
    have h := logaux (x := t-3) (by linarith [ht.1])
    rw [show 1+(t-3) = t-1-1 by ring, show t-3+4 = t+1 by ring,
      show t-3+2 = t-1 by ring] at h
    exact (div_le_div_of_nonneg_right h ht1.le).trans_eq (by field_simp))
  have h3 : env 3 = 1 := by norm_num [env]
  linarith only [h3,he,hle,hI]

end
end OriginSieve

import Conjectures.Goldbach.Ogp12SieveShift.SsRough
import Conjectures.Goldbach.Ogp12SieveShift.SsSPrimeSum
import Conjectures.Goldbach.Ogp12SieveShift.SsSConstants

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open Finset Filter Topology GaussianChen ChenMertens
noncomputable section

set_option maxHeartbeats 600000 in
theorem ss_small_sum {c : ℤ} (hc : c ≠ 0) :
    ∀ᶠ X : ℕ in atTop, (∑ q ∈ ssBlock X (1/56) 0.102,
      ssG c q * (ssWeight X q * (sieveF ((1/8 - ssT X q)*56) + 0.00002))) ≤ 1.64615 := by
  let f := fun t : ℝ => (1-t/0.289) * (sieveF ((1/8-t)*56) + 0.00002)
  have ha : (0:ℝ) < 1/56 := by norm_num
  have hab : (1/56:ℝ) < 0.102 := by norm_num
  have hf : ContinuousOn f (Set.Icc (1/56) 0.102) := by
    have h1 : ContinuousOn (fun t => sieveF ((1/8-t)*56)) (Set.Icc (1/56:ℝ) 0.102) :=
      sieveF_continuousOn.comp (show ContinuousOn (fun t : ℝ => (1/8-t)*56)
        (Set.Icc (1/56) 0.102) by fun_prop) fun t ht => by
          change 1 ≤ (1/8-t)*56
          linarith only [ht.2]
    exact (show ContinuousOn (fun t => 1-t/0.289) (Set.Icc (1/56:ℝ) 0.102) by fun_prop).mul
      (h1.add continuousOn_const)
  have hi : (∫ t in (1/56:ℝ)..0.102, f t / t) < 1.64615 := by
    have hw := ss_integrable ha le_rfl hab.le
    have hk : IntervalIntegrable (fun _ : ℝ => (0.00112:ℝ)) MeasureTheory.volume (1/56) 0.102 :=
      intervalIntegrable_const
    have hm : (∫ t in (1/56:ℝ)..0.102, f t / t) ≤
        ∫ t in (1/56:ℝ)..0.102, ssNumericW t + 0.00112 := by
      apply intervalIntegral.integral_mono_on hab.le (ss_cont_int ha hab hf) (hw.add hk)
      intro t ht
      unfold f ssNumericW ssNumericT
      rw [mul_add, add_div]
      apply add_le_add le_rfl
      rw [div_le_iff₀ (ha.trans_le ht.1),show t/0.289 = 1000*t/289 by ring]
      linarith only [ht.1]
    rw [intervalIntegral.integral_add hw hk, intervalIntegral.integral_const, smul_eq_mul] at hm
    have hm' : (∫ t in (1/56:ℝ)..0.102, ssNumericW t) ≤ 1.646 := ss_weighted_integral
    linarith only [hm,hm']
  exact ((ss_prime_sum ha hab f hf hc).eventually (gt_mem_nhds hi)).mono fun _ h => le_of_lt h

theorem ss_large_sum {c : ℤ} (hc : c ≠ 0) :
    ∀ᶠ X : ℕ in atTop, (∑ q ∈ ssBlock X 0.102 0.289,
      ssG c q * (ssWeight X q * (1.00030/(1/2-2/56-ssT X q)))) ≤ 1.29542 := by
  let f := fun t : ℝ => (1-t/0.289) * (1.00030/(1/2-2/56-t))
  have ha : (0:ℝ) < 0.102 := by norm_num
  have hab : (0.102:ℝ) < 0.289 := by norm_num
  have hf : ContinuousOn f (Set.Icc 0.102 0.289) := by
    have h1 : ContinuousOn (fun t : ℝ => 1.00030/(1/2-2/56-t)) (Set.Icc 0.102 0.289) :=
      continuousOn_const.div (show ContinuousOn (fun t : ℝ => 1/2-2/56-t)
        (Set.Icc 0.102 0.289) by fun_prop) (fun t h => by
          exact (show 0 < 1/2-2/56-t by linarith only [h.2]).ne')
    exact (show ContinuousOn (fun t => 1-t/0.289) (Set.Icc (0.102:ℝ) 0.289) by fun_prop).mul h1
  have hi : (∫ t in (0.102:ℝ)..0.289, f t / t) < 1.29542 := by
    have hh (t : ℝ) : f t / t = 1.00030 * ((1-t/0.289)/(t*(1/2-2/56-t))) := by
      unfold f
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    simp_rw [hh, intervalIntegral.integral_const_mul]
    linarith only [ss_late_integral]
  exact ((ss_prime_sum ha hab f hf hc).eventually (gt_mem_nhds hi)).mono fun _ h => le_of_lt h

theorem ss_large_recip :
    ∀ᶠ X : ℕ in atTop, (∑ q ∈ ssBlock X 0.102 0.289, 1/(q:ℝ)) ≤ 3 := by
  have htop : Tendsto (fun X : ℕ => (X:ℝ)^(0.102:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.102)).comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun X : ℕ => (2*mertensC+1)/Real.log ((X:ℝ)^(0.102:ℝ))) atTop
      (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp htop)
  filter_upwards [htop.eventually (eventually_ge_atTop 2),he.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1)),(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop 1)] with X hA he hx
  have hxa : 0 < (X:ℝ) := by linarith only [hx]
  have hm := ssRecip_diff (S := ssBlock X 0.102 0.289)
    (fun _ h => (ssBlock_mem.mp h).1) hA
    (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (0.102:ℝ) ≤ 0.289))
    (fun _ h => (ssBlock_mem.mp h).2.1) (fun _ h => (ssBlock_mem.mp h).2.2.le)
  have hw (y : ℝ) (hy : 0 < y) :
      Real.log (Real.log ((X:ℝ)^y)) = Real.log y + Real.log (Real.log X) := by
    rw [Real.log_rpow hxa, Real.log_mul hy.ne' (Real.log_pos hx).ne']
  rw [hw 0.289 (by norm_num),hw 0.102 (by norm_num)] at hm
  have hl := Real.log_le_sub_one_of_pos (show (0:ℝ) < 0.289/0.102 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at hl
  linarith only [hm,hl,he]

end
end Conjectures.Goldbach.Ogp12SieveShift_aux

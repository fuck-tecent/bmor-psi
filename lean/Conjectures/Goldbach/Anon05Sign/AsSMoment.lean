import Conjectures.Goldbach.Anon05Sign.AsSKernel
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.ExponentialSums.VinogradovBilinearBounds
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.ExponentialSums.VinogradovLogCoefficients
import Mathlib.Analysis.Complex.ExponentialBounds

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.ExponentialSums.VinogradovLogBilinear (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs; extended here for Taylor expansions in complex directions.
-/

open Real Finset
open LixiangAnalyticNumberTheory.ExponentialSums
namespace Conjectures.Goldbach.Anon05Sign_aux

private theorem asMoment_defect : Real.exp (-20) ≤ 1/1000000 := by
  rw [Real.exp_neg,inv_eq_one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have h := pow_le_pow_left₀ (by norm_num : 0≤(2:ℝ)) Real.exp_one_gt_two.le 20
  rw [←Real.exp_nat_mul] at h
  norm_num at h ⊢
  linarith only [h]

private theorem asMoment_root_bound {C X A T l r s δ c : ℝ} (hc : l≤3*c) (hc2 : c≤l) (hC : 0≤C) (hX : 0≤X)
    (hA : 0≤A) (hAX : A≤X) (hl : 1≤l) (hr : l≤r) (hr' : r≤32*l)
    (hs : s=21*r^2) (hT : 2*l*X≤T) (hδ : δ≤r*(r+1)/2*Real.exp (-20)) :
    (2*(C*r^4)+2*δ*A+2*r*Real.log (3*s)-c*(T/20-Real.log 5840))/(4*s^2) ≤
      (2*C+6000) - X/(10000000000000*l^2) := by
  have hl0 : 0<l := by linarith
  have hr1 : 1≤r := hl.trans hr
  have hr0 : 0<r := by linarith
  have hs0 : 0<s := by rw [hs]; positivity
  have hr4 := pow_le_pow_left₀ hr0.le hr' 4
  have hr2 := pow_le_pow_left₀ hr0.le hr' 2
  have hd₀ := mul_le_mul_of_nonneg_left asMoment_defect (show 0≤r*(r+1)/2 by positivity)
  have hδ' : 2*δ≤l^2/200 := by
    nlinarith only [hδ,hd₀,hr2,mul_le_mul_of_nonneg_left hr1 hr0.le,sq_nonneg l]
  have hd' : 2*δ*A≤l*T/200 := by
    calc _ ≤ l^2/200*A := mul_le_mul_of_nonneg_right hδ' hA
         _ ≤ l^2/200*X := mul_le_mul_of_nonneg_left hAX (by positivity)
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hT hl0.le,mul_nonneg (sq_nonneg l) hX]
  have h34 : r^3≤r^4 := by simpa only [←pow_succ,mul_one] using mul_le_mul_of_nonneg_left hr1 (pow_nonneg hr0.le 3)
  have h14 : r≤r^4 := by simpa only [pow_one] using pow_le_pow_right₀ hr1 (by norm_num : 1≤4)
  have hlogs : 2*r*Real.log (3*s)+c*Real.log 5840 ≤ 6000*r^4 := by
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0<3*s by positivity)) hr0.le
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0<(5840:ℝ) by norm_num)) hl0.le
    rw [hs] at h1 ⊢
    nlinarith only [h1,h2,hr,h34,h14,hr0.le,hl0.le, mul_le_mul_of_nonneg_right hc2 (Real.log_nonneg (by norm_num : (1:ℝ)≤5840))]
  have hrat : X/(10000000000000*l^2) ≤ l*T/(176400*r^4) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hr4 hX,
      mul_le_mul_of_nonneg_left hT (show 0≤l^3 by positivity),mul_nonneg (pow_nonneg hl0.le 4) hX]
  have hT0 : 0≤T := (show 0≤2*l*X by positivity).trans hT
  calc _ ≤ ((2*C+6000)*r^4-l*T/100)/(4*s^2) := by
             apply div_le_div_of_nonneg_right _ (by positivity)
             linarith only [hd',hlogs,mul_le_mul_of_nonneg_right hc hT0,mul_nonneg hl0.le hT0]
       _ = (2*C+6000)/1764 - l*T/(176400*r^4) := by rw [hs]; field_simp; ring
       _ ≤ _ := by linarith only [hrat,hC]

theorem as_bilinear_poly {r s l a : ℕ} {N t C δ : ℝ} {w ξ : ℂ}
    (hN : 0<N) (hX : 100≤Real.log N) (hn : N≤‖w‖) (hu : ‖w‖≤2*N)
    (htξ : t = ‖ξ‖) (hang : ‖w‖/2 ≤ |w.im|)
    (ht : 0<t) (hl : 8≤l) (hlT : 2*l*Real.log N≤Real.log t)
    (hTl : Real.log t≤(2*l+2)*Real.log N)
    (hr : 4*l≤r) (hr' : r≤32*l) (hs : s=21*r^2) (ha : 0<a)
    (haN : Real.log N/3≤Real.log a) (haN' : Real.log a≤Real.log N)
    (hC : 0≤C) (hδ : δ≤(r:ℝ)*(r+1)/2*Real.exp (-20))
    (hJ : vinogradovJ s r a ≤ Real.exp (C*(r:ℝ)^4+
      (2*(s:ℝ)-(r:ℝ)*(r+1)/2+δ)*Real.log a)) :
    ‖vinogradovBilinearSum (Icc 1 (a:ℤ)) (asCoeff r ξ w)‖ ≤
      (a:ℝ)^2*Real.exp ((2*C+6000)-Real.log N/(10000000000000*(l:ℝ)^2)) := by
  classical
  obtain ⟨S,hc,hS⟩ := as_good_window (norm_pos_iff.mp (hN.trans_le hn)) hang ξ hr
  have hr0 : 0<r := by omega
  have hs0 : 0<s := by rw [hs]; positivity
  have hs' : (s:ℝ)=21*(r:ℝ)^2 := by exact_mod_cast hs
  let U := Real.log t/20-Real.log 5840
  have hK (j : Fin r) (hj : j∈S) :
      vinogradovLinearKernel (s*a^(j.val+1)) (asCoeff r ξ w j) ≤
        (2*(s*a^(j.val+1):ℕ)+1:ℝ)^2 * Real.exp (-U) := by
    have hi := hS j hj
    have H := as_kernel_window j hN hX hn hu htξ hi.2.2 ht (by exact_mod_cast hl : (8:ℝ)≤l)
      hlT hTl (by exact_mod_cast (show 3*l≤j.val+1 by omega))
      (by exact_mod_cast (show j.val+1≤4*l by omega)) hs0 ha haN
    apply H.trans_eq
    dsimp only [U]; rw [neg_sub,Real.exp_sub,Real.exp_log (by norm_num),Real.rpow_def_of_pos ht]
    rw [show Real.log t*(-(1/20):ℝ)= -(Real.log t/20) by ring,Real.exp_neg]
    ring
  apply (vinogradovBilinearSum_of_kernel_savings hs0 ha _ S _ δ U hJ hK).trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (sq_nonneg _)
  have hc1 : (l:ℝ)≤3*(S.card:ℝ) := by exact_mod_cast (show l≤3*S.card by omega)
  have hc2 : (S.card:ℝ)≤l := by exact_mod_cast (show S.card≤l by omega)
  exact asMoment_root_bound hc1 hc2 hC (by linarith) (Real.log_nonneg (by exact_mod_cast ha)) haN'
    (by exact_mod_cast (show 1≤l by omega)) (by exact_mod_cast (show l≤r by omega))
    (by exact_mod_cast hr') hs' hlT hδ

end Conjectures.Goldbach.Anon05Sign_aux

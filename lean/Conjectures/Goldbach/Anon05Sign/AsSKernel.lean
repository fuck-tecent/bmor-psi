import Conjectures.Goldbach.Anon05Sign.AsSCoeff
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.ExponentialSums.VinogradovLinearKernels
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.ExponentialSums.VinogradovLogTaylor
import Mathlib.Analysis.Real.Pi.Bounds

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.ExponentialSums.VinogradovLogCoefficients (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs; extended here for Taylor expansions in complex directions.
-/

open Real Finset
open LixiangAnalyticNumberTheory.ExponentialSums
namespace Conjectures.Goldbach.Anon05Sign_aux

private theorem logCoefficient_window {X T l m D V : ℝ} (hX : 100≤X) (hl : 8≤l)
    (hT : 2*l*X≤T) (hT' : T≤(2*l+2)*X) (hm : 3*l≤m) (hm' : m≤4*l)
    (hD : m*X-T≤D) (hD' : D≤14+2*m+m*X-T) (hV : m*X/3≤V) :
    T/10≤V ∧ T/10≤D ∧ D≤2*V-T/10 ∧ D+1≤4*T := by
  have h1 := mul_le_mul_of_nonneg_right hm (by linarith : 0≤X)
  have h2 := mul_le_mul_of_nonneg_right hm' (by linarith : 0≤X)
  have h3 := mul_le_mul_of_nonneg_right hl (by linarith : 0≤X)
  have h4 := mul_le_mul_of_nonneg_right hX (by linarith : 0≤l)
  constructor
  · nlinarith only [hT',hV,h1,h3,hX]
  refine ⟨?_,?_,?_⟩
  · nlinarith only [hT',hD,h1,h3,hX]
  · nlinarith only [hD',hV,hT,h2,hm',h4,hl]
  · nlinarith only [hD',hT,h2,hm',h4,hl]

theorem as_kernel_window {r s a : ℕ} (j : Fin r) {N t l : ℝ} {w ξ : ℂ}
    (hN : 0<N) (hX : 100≤Real.log N) (hn : N≤‖w‖) (hu : ‖w‖≤2*N)
    (htξ : t = ‖ξ‖)
    (hp : ‖asTaylor ξ w (j.val+1)‖ / 8 ≤ |(asTaylor ξ w (j.val+1)).re|)
    (ht : 0<t) (hl : 8≤l) (hlT : 2*l*Real.log N≤Real.log t)
    (hTl : Real.log t ≤(2*l+2)*Real.log N)
    (hm : 3*l≤(j.val+1:ℕ)) (hm' : ((j.val+1:ℕ):ℝ)≤4*l)
    (hs : 1≤s) (ha : 0<a) (haN : Real.log N/3 ≤ Real.log (a:ℝ)) :
    vinogradovLinearKernel (s*a^(j.val+1)) (asCoeff r ξ w j) ≤
      5840*(2*(s*a^(j.val+1):ℕ)+1:ℝ)^2 * t^(-(1/20):ℝ) := by
  let m := j.val+1
  let R := s*a^m
  let L := (2*R+1:ℝ)
  let θ := asCoeff r ξ w j
  let D := Real.log (1/|θ|)
  have hm0 : 0<(m:ℝ) := by dsimp [m]; positivity
  have hL0 : 0<L := by dsimp [L]; positivity
  have hA0 : 0<(a:ℝ) := by exact_mod_cast ha
  obtain ⟨hθ,hD,hD'⟩ := as_coeff_window j hN hn hu (ht.trans_eq htξ) hp
  change 0 < |θ| at hθ
  rw [←htξ] at hD hD'
  have h2log : Real.log (2:ℝ) ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  have hV : (m:ℝ)*Real.log N/3 ≤ Real.log L := by
    have hR : (a:ℝ)^m ≤ L := by
      have ha' : a^m≤R := Nat.le_mul_of_pos_left _ (by omega)
      change _ ≤ 2*(R:ℝ)+1
      have hh : (a:ℝ)^m ≤ (R:ℝ) := by exact_mod_cast ha'
      linarith only [hh,Nat.cast_nonneg (α:=ℝ) R]
    have H := Real.log_le_log (pow_pos hA0 m) hR
    rw [Real.log_pow] at H
    linarith only [H,mul_le_mul_of_nonneg_left haN hm0.le]
  obtain ⟨hv,hd,hd',hlog⟩ := logCoefficient_window hX hl hlT hTl hm hm'
    hD hD' hV
  have hT : 1≤Real.log t := by nlinarith only [hlT,mul_le_mul hX hl (by norm_num) (by linarith)]
  let U := t^(1/10:ℝ)
  have hU0 : 0<U := Real.rpow_pos_of_pos ht _
  have hUlog : Real.log U=Real.log t/10 := by rw [Real.log_rpow ht]; ring
  have hU : 1≤U := (Real.log_le_log_iff one_pos hU0).mp (by rw [Real.log_one,hUlog]; linarith)
  have hz : 0<1/|θ| := by positivity
  have hls : U≤L := (Real.log_le_log_iff hU0 hL0).mp (by rwa [hUlog])
  have huθ : U ≤ 1/|θ| := (Real.log_le_log_iff hU0 hz).mp (by rwa [hUlog])
  have hsmall : |θ|≤1/U := (le_div_iff₀ hU0).mpr (by simpa [mul_comm] using (le_div_iff₀ hθ).mp huθ)
  have hlarge : 1/|θ|≤L^2/U := by
    apply (Real.log_le_log_iff hz (by positivity)).mp
    rw [Real.log_div (by positivity) hU0.ne',Real.log_pow,hUlog]
    exact_mod_cast hd'
  have hlogH : Real.log (2/|θ|) ≤ 4*Real.log t := by
    rw [show 2/|θ|=2*(1/|θ|) by ring,Real.log_mul (by norm_num) hz.ne']
    change Real.log 2+D≤_; linarith only [hlog,h2log]
  have H := vinogradovLinearKernel_saving R hθ hU (by linarith : 1≤4*Real.log t) hls hsmall hlarge hlogH
  have hx := Real.log_le_rpow_div ht.le (by norm_num : (0:ℝ)<1/20)
  change _ ≤ 5840*L^2*t^(-(1/20):ℝ)
  apply H.trans
  change 73*(4*Real.log t)*(L^2/t^(1/10:ℝ)) ≤ _
  rw [show (1/10:ℝ)=1/20+1/20 by norm_num,Real.rpow_add ht,Real.rpow_neg ht.le]
  have hp := Real.rpow_pos_of_pos ht (1/20)
  field_simp
  nlinarith only [hx]

end Conjectures.Goldbach.Anon05Sign_aux

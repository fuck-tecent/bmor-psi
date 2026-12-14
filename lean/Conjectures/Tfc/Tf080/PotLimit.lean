import Conjectures.Tfc.Tf080.Pot

namespace TF080
open Filter Real TF082Q
open scoped Topology

private lemma expRest {e a w : ℕ → ℝ} {A W : ℝ}
    (he : ∀ n, 0<e n) (he0 : Tendsto e atTop (𝓝 0))
    (ha : Tendsto a atTop (𝓝 A)) (hw : Tendsto w atTop (𝓝 W)) (h : A*W^2 = 0) :
    Tendsto (fun n => a n*(exp (e n*w n)-1-e n*w n)/e n^2) atTop (𝓝 0) := by
  have hz := ha.abs.mul (hw.pow 2)
  rw [show |A| *W^2=0 by rw [←abs_of_nonneg (sq_nonneg W),←abs_mul,h,abs_zero]] at hz
  have h0 := (he0.mul hw).abs
  rw [zero_mul,abs_zero] at h0
  apply squeeze_zero_norm' _ hz
  filter_upwards [h0.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (sq_nonneg (e n)),div_le_iff₀ (sq_pos_of_pos (he n))]
  exact (mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_sub_id_le (le_of_lt hn))
    (abs_nonneg (a n))).trans_eq (by ring)

private lemma coef {e t : ℝ} (ht : 0<t) :
    c2 e t*t-c1 e t = e*(-2/3+(ea e t+t^2*eb e t)/2) := by
  unfold c1 c2 ea eb
  field_simp
  ring

set_option maxHeartbeats 800000 in
private lemma expansion {e t x : ℝ} (he : 0<e) (ht : 0<t) (hx : 0<x) :
    (charge e t x-1)/e^2 =
      (-2/3+(ea e t+t^2*eb e t)/2)*(log x+1)+(c1 e t+c2 e t*t^2)*log x +
      c1 e t*(1-e)*(exp (e*(-log x))-1-e*(-log x))/e^2 +
      c2 e t*(1+t*e)*(exp (e*(t*log x))-1-e*(t*log x))/e^2 := by
  rw [charge,rpow_def_of_pos hx,rpow_def_of_pos hx,show log x*(-e)=e*(-log x) by ring,
    show log x*(t*e)=e*(t*log x) by ring]
  field_simp
  linear_combination 6*(csum e ht) + 6*e*(1+log x)*(coef (e:=e) ht)

lemma charge_limit {e t x : ℕ→ℝ} {z : ℝ}
    (he : ∀ n, 0<e n) (ht : ∀ n, 0<t n) (he0 : Tendsto e atTop (𝓝 0))
    (ht0 : Tendsto t atTop (𝓝 0)) (hx : ∀ n, 0<x n) (hz : 0<z) (hxz : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun n => (charge (e n) (t n) (x n)-1)/e n^2) atTop (𝓝 (-2/3*(log z+1))) := by
  have hu : Tendsto (fun n => ea (e n) (t n)) atTop (𝓝 0) := by
    have h := (ht0.div (ht0.const_add 1) (by norm_num)).add
      ((he0.const_mul 2).div ((ht0.const_add 1).const_mul 3) (by norm_num))
    simpa [ea] using h.add ((ht0.mul (he0.pow 2)).div ((ht0.const_add 1).const_mul 3) (by norm_num))
  have hv : Tendsto (fun n => eb (e n) (t n)) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x:=(1:ℝ))).div (ht0.const_add 1) (by norm_num)).sub
      ((he0.const_mul 2).div ((ht0.const_add 1).const_mul 3) (by norm_num))
    simpa [eb] using h.add ((he0.pow 2).div ((ht0.const_add 1).const_mul 3) (by norm_num))
  have ha : Tendsto (fun n => c1 (e n) (t n)) atTop (𝓝 0) := by
    simpa [c1] using (hu.mul (he0.const_sub 2)).div_const 2
  have hb : Tendsto (fun n => c2 (e n) (t n)) atTop (𝓝 1) := by
    simpa [c2] using (hv.mul ((ht0.mul he0).const_add 2)).div_const 2
  have hl := hxz.log hz.ne'
  have h1 := expRest he he0 (ha.mul (he0.const_sub 1)) hl.neg (by norm_num)
  have h2 := expRest he he0 (hb.mul ((ht0.mul he0).const_add 1)) (ht0.mul hl) (by norm_num)
  have h3 := (((hu.add ((ht0.pow 2).mul hv)).div_const 2).const_add (-2/3)).mul (hl.add_const 1)
  have h4 := (ha.add (hb.mul (ht0.pow 2))).mul hl
  simp_rw [expansion (he _) (ht _) (hx _)]
  simpa using ((h3.add h4).add h1).add h2

lemma sec_limit {e t x y : ℕ→ℝ} {z : ℝ}
    (he : ∀ n, 0<e n) (ht : ∀ n, 0<t n) (he0 : Tendsto e atTop (𝓝 0))
    (ht0 : Tendsto t atTop (𝓝 0)) (hx : ∀ n, 0<x n) (hy : ∀ n, 0<y n)
    (hz : 0<z) (hxz : Tendsto x atTop (𝓝 z)) (hyz : Tendsto y atTop (𝓝 z)) :
    Tendsto (fun n => (sec (e n) (t n) (x n) (y n)-1)/e n^2) atTop (𝓝 (-2/3*(log z+1))) := by
  choose u hu hd using fun n => sec_mid (e n) (t n) (hx n) (hy n)
  have hul := tendsto_of_tendsto_of_tendsto_of_le_of_le
    ((hxz.min hyz).trans_eq (by rw [min_self])) ((hxz.max hyz).trans_eq (by rw [max_self]))
    (fun n => (hu n).1) (fun n => (hu n).2)
  simp_rw [hd]
  exact charge_limit he ht he0 ht0 (fun n => (lt_min (hx n) (hy n)).trans_le (hu n).1) hz hul

theorem pot_limit {e t Q m x y : ℕ→ℝ} {F c z : ℝ} (s : ℝ)
    (he : ∀ n, 0<e n) (ht : ∀ n, 0<t n) (he0 : Tendsto e atTop (𝓝 0))
    (ht0 : Tendsto t atTop (𝓝 0)) (hQ : Tendsto (fun n => (Q n-1)/e n^2) atTop (𝓝 F))
    (hm : Tendsto (fun n => (m n-1)/e n^2) atTop (𝓝 c)) (hx : ∀ n, 0<x n) (hy : ∀ n, 0<y n)
    (hz : 0<z) (hxz : Tendsto x atTop (𝓝 z)) (hyz : Tendsto y atTop (𝓝 z)) :
    Tendsto (fun n => pot (e n) (t n) (Q n) (m n) s (x n) (y n)) atTop
      (𝓝 (2*(F-s-2/3*(log z+1)-c))) := by
  have hs := sec_limit he ht he0 ht0 hx hy hz hxz hyz
  have hsec : Tendsto (fun n => sec (e n) (t n) (x n) (y n)) atTop (𝓝 1) := by
    have h := (hs.mul (he0.pow 2)).add_const 1
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at h
    apply h.congr'
    filter_upwards with n
    rw [div_mul_cancel₀ _ (sq_pos_of_pos (he n)).ne',sub_add_cancel]
  have hg : Tendsto (fun n => exp (-(e n^2)*s)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp ((he0.pow 2).neg.mul_const s)
  have hv : Tendsto (fun n => (exp (-(e n^2)*s)-1)/e n^2) atTop (𝓝 (-s)) := by
    have h := (expRest he he0 (tendsto_const_nhds (x:=(1:ℝ))) (he0.neg.mul_const s)
      (by norm_num)).sub_const s
    rw [zero_sub] at h
    apply h.congr'
    filter_upwards with n
    rw [show e n*(-e n*s) = -(e n^2)*s by ring]
    have hi := he n
    field_simp
    ring
  have h := (((((hQ.mul hg).mul hsec).add (hv.mul hsec)).add hs).sub hm).const_mul 2
  rw [mul_one,mul_one,mul_one,neg_div,neg_mul,←sub_eq_add_neg,←sub_eq_add_neg] at h
  apply h.congr'
  filter_upwards with n
  unfold pot
  ring

end TF080

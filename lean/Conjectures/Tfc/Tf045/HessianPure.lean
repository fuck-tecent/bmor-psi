import Mathlib

open Real Filter Set Topology

namespace TF45

theorem secondLog {m H D J M R E Y : ℝ} {B : ℝ → ℝ}
    (hm : 0 < m) (hh : 0 ≤ H)
    (h0 : B 0 = 1) (h1 : HasDerivAt B D 0)
    (h2 : Tendsto (fun t => (B t+B (-t)-2*B 0)/t^2) (𝓝[≠] 0) (𝓝 J))
    (hg : ∀ t, 0 < B t ∧ R*(M+2*t*Y+t^2*E - (1+t^2*H)*M) ≤
      (1+t^2*H)*(2*log (B t)-m*log (1+t^2*H))) :
    R*(E-H*M) ≤ J-D^2-m*H := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ha : Tendsto (fun t => 1+t^2*H) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (((ht.pow 2).mul_const H).const_add 1)
  have hs : Tendsto (fun t => (B t-1)/t) (𝓝[≠] 0) (𝓝 D) := by
    simpa only [zero_add,h0,smul_eq_mul,div_eq_inv_mul] using h1.tendsto_slope_zero
  have hs' : Tendsto (fun t => (B (-t)-1)/t) (𝓝[≠] 0) (𝓝 (-D)) := by
    have hn : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id' (0:ℝ)).neg
    have hn' : HasDerivAt B D (-0) := by simpa using h1
    simpa only [Function.comp_apply,zero_add,neg_zero,h0,mul_neg_one,smul_eq_mul,
      div_eq_inv_mul] using (hn'.comp 0 hn).tendsto_slope_zero
  rw [h0] at h2
  have lim := (ha.mul (h2.add (hs.mul hs'))).sub_const (m*H)
  rw [one_mul,mul_neg,← sq,← sub_eq_add_neg] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have ht0 : t ≠ 0 := ht'
  obtain ⟨hb,hb'⟩ := hg t
  obtain ⟨hc,hc'⟩ := hg (-t)
  rw [neg_sq] at hc'
  have hA : 0 < 1+t^2*H := by positivity
  have hlog := log_le_sub_one_of_pos (mul_pos hb hc)
  rw [log_mul hb.ne' hc.ne'] at hlog
  have hl := mul_le_mul_of_nonneg_left hlog hA.le
  have hl' := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hA)) hA.le
  rw [log_inv,mul_sub,mul_inv_cancel₀ hA.ne'] at hl'
  have ht2 : 0 < t^2 := sq_pos_of_ne_zero ht0
  change _ ≤ (1+t^2*H)*((B t+B (-t)-2*1)/t^2+(B t-1)/t*((B (-t)-1)/t))-m*H
  rw [div_mul_div_comm,← sq,← add_div,← mul_div_assoc,le_sub_iff_add_le,
    le_div_iff₀ ht2]
  linarith only [hb',hc',hl,mul_le_mul_of_nonneg_left hl' hm.le]

end TF45

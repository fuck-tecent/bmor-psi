import Conjectures.TriangleLogSaving.Am114.DiagProof
namespace MEdge
open Real Filter Topology
noncomputable section

theorem chain_bounds {r T L l d y z e c : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/10)
    (ht : 0 < T) (hL : 0 < L) (hl : L ≤ l) (hu : l ≤ L+r*L)
    (hd : |d/l-1| ≤ r) (he : e ≤ r*T*L) (hc : c ≤ r*T*L)
    (hy : |y-T*d| ≤ r*T*d+e) (hz : |z-y| ≤ r*y+c) :
    |z/(T*L)-1| ≤ 9*r := by
  have hrL := mul_le_mul_of_nonneg_right hr1 hL.le
  have hl2 : l ≤ 2*L := by linarith
  have hl0 := hL.trans_le hl
  have hdd : |d-l| ≤ 2*r*L := by
    have h := hd
    rw [div_sub_one hl0.ne',abs_div,abs_of_pos hl0,div_le_iff₀ hl0] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hl2 hr.le).trans_eq (by ring))
  have hdL : |d-L| ≤ 3*r*L := by
    rw [abs_le] at hdd ⊢
    constructor <;> linarith [mul_pos hr hL]
  have hd2 : d ≤ 2*L := by linarith [(abs_le.mp hdL).2]
  have hdy : |y-T*d| ≤ 3*r*T*L := by
    apply hy.trans
    linarith [mul_le_mul_of_nonneg_left hd2 (mul_pos hr ht).le]
  have hyL : |y-T*L| ≤ 6*r*T*L := by
    apply (abs_sub_le y (T*d) (T*L)).trans
    rw [←mul_sub,abs_mul,abs_of_pos ht]
    linarith [mul_le_mul_of_nonneg_left hdL ht.le]
  have hy2 : y ≤ 2*T*L := by
    linarith [mul_pos ht hL,(abs_le.mp hyL).2,mul_le_mul_of_nonneg_right hrL ht.le]
  have hyz : |z-y| ≤ 3*r*T*L := by
    apply hz.trans
    linarith [mul_le_mul_of_nonneg_left hy2 hr.le]
  rw [div_sub_one (mul_pos ht hL).ne',abs_div,abs_of_pos (mul_pos ht hL),
    div_le_iff₀ (mul_pos ht hL)]
  apply (abs_sub_le z y (T*L)).trans
  linarith

theorem lower_cost {δ C r : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hr : 0 < r) :
    ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, x ≤ T*(Real.log T)^(1-δ) →
      C*x ≤ r*T*Real.log T := by
  have htop : Tendsto (fun T => C*((Real.log T)^(-δ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hδ).comp Real.tendsto_log_atTop).const_mul C
  filter_upwards [htop.eventually (gt_mem_nhds hr), eventually_gt_atTop 1] with T ht ht1
  intro x hx
  have hl := Real.log_pos ht1
  have ht0 : 0 < T := by linarith
  apply (mul_le_mul_of_nonneg_left hx hC.le).trans
  rw [sub_eq_add_neg,Real.rpow_add hl,Real.rpow_one]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht.le ht0.le) hl.le)
  ring

theorem log_window {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, T ≤ x → x ≤ T*(Real.log T)^(1-δ) →
      Real.log T ≤ Real.log x ∧ Real.log x ≤ Real.log T+r*Real.log T := by
  have hlim : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hh := (hlim.comp Real.tendsto_log_atTop).eventually (gt_mem_nhds hr)
  filter_upwards [hh,Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1] with T ht hL ht1
  intro x hx hu
  have ht0 : 0 < T := by linarith
  have hl := Real.log_pos ht1
  have he : (Real.log T)^(1-δ) ≤ Real.log T := by
    exact (Real.rpow_le_rpow_of_exponent_le hL (by linarith : 1-δ ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hv := hu.trans (mul_le_mul_of_nonneg_left he ht0.le)
  refine ⟨Real.log_le_log ht0 hx,(Real.log_le_log (ht0.trans_le hx) hv).trans ?_⟩
  rw [Real.log_mul ht0.ne' hl.ne']
  exact add_le_add (le_refl _) ((div_le_iff₀ hl).mp ht.le)

end
end MEdge

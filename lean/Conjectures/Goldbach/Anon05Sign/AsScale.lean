import Conjectures.Goldbach.Anon05Sign.AsAxes
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical ComplexConjugate
noncomputable section
namespace As05


structure Regime (r : ℝ) (ξ : ℂ) : Prop where
  big : 40 ≤ r
  lower : r^1024 ≤ ‖ξ‖
  upper : ‖ξ‖ ≤ exp ((log r)^(1.01:ℝ))
  kernel : ∀ D : ℝ, r ≤ D → KernelAt D

lemma Regime.local_bound {r : ℝ} {ξ : ℂ} (h : Regime r ξ)
    {a : ℕ} (ha : r^17 ≤ (a:ℝ)) (ha' : (a:ℝ) ≤ r^18)
    {w : ℂ} (hw : r^48 ≤ ‖w‖) (hw' : ‖w‖ ≤ r^51)
    (hd : ‖w‖/2 ≤ |w.im|) :
    ‖∑ p ∈ axes a, rot ξ (1 + (p.1:ℂ)*p.2/w)‖ ≤
      (a:ℝ)^2 * exp (-√(log r)) := by
  have hr : 1 ≤ r := by linarith [h.big]
  have hr0 := zero_le_one.trans hr
  have hrw : r ≤ ‖w‖ := (le_self_pow₀ hr (by decide : 48 ≠ (0:ℕ))).trans hw
  have h1 : ‖w‖^18 ≤ ‖ξ‖ := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hw' _).trans (le_trans ?_ h.lower)
    rw [←pow_mul]
    exact pow_le_pow_right₀ hr (by decide)
  have hl := log_le_log (lt_of_lt_of_le zero_lt_one hr) hrw
  have h2 := h.upper.trans (exp_le_exp.mpr (Real.rpow_le_rpow (log_nonneg hr) hl
    (by norm_num : (0:ℝ) ≤ 1.01)))
  have h3 : ‖w‖^(1/3:ℝ) ≤ (a:ℝ) := by
    refine (Real.rpow_le_rpow (norm_nonneg _) hw' (by norm_num : (0:ℝ) ≤ 1/3)).trans
      (le_trans ?_ ha)
    rw [← Real.rpow_natCast_mul hr0, show (↑(51:ℕ):ℝ)*(1/3) = ↑(17:ℕ) by norm_num,
      Real.rpow_natCast]
  have h4 : (a:ℝ) ≤ ‖w‖^(0.375:ℝ) := by
    refine ha'.trans (le_trans ?_ (Real.rpow_le_rpow (by positivity) hw
      (by norm_num : (0:ℝ) ≤ 0.375)))
    rw [← Real.rpow_natCast_mul hr0,show (↑(48:ℕ):ℝ)*0.375 = ↑(18:ℕ) by norm_num,
      Real.rpow_natCast]
  exact (h.kernel ‖w‖ hrw ξ w a h1 h2 le_rfl (by linarith [norm_nonneg w]) hd h3 h4).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (sqrt_le_sqrt hl))) (by positivity))

lemma scale_arith {x y z u v : ℝ}
    (hx : 0 < x) (hy : y ≤ x) (hz : 40*x ≤ z) (hu : u ≤ y)
    (hv : z ≤ u+v) : 12*u ≤ z ∧ y < v ∧ 2*x ≤ v :=
  ⟨by linarith,by linarith,by linarith⟩

set_option maxRecDepth 20000 in
lemma scaled_near {r : ℝ} (hr : 40 ≤ r) {z u k : G}
    (hz : r^2047 ≤ ‖ι z‖) (hz' : ‖ι z‖ ≤ r^2048)
    (hu : ‖ι u‖ ≤ r^2035)
    (hk : r^1998 ≤ ‖ι k‖) (hk' : ‖ι k‖ ≤ 2*r^1998) :
    12 * ‖ι u‖ ≤ ‖ι z‖ ∧ r^2035 < ‖ι (u+z)‖ ∧
    r^48 ≤ ‖ι (u+z) / ι k‖ ∧ ‖ι (u+z) / ι k‖ ≤ r^51 := by
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hk0 : 0 < ‖ι k‖ := lt_of_lt_of_le (by positivity) hk
  have hd : 40*r^2046 ≤ r^2047 :=
    (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ r^2046)).trans_eq (by ring)
  have hu' : r^2035 ≤ r^2046 := pow_le_pow_right₀ hr1 (by decide)
  have hh : ‖ι z‖ ≤ ‖ι u‖ + ‖ι (u+z)‖ := by
    rw [map_add]
    simpa using norm_sub_le (ι u + ι z) (ι u) |>.trans_eq (add_comm _ _)
  have h0 : 0 < r^2046 := pow_pos hr0 _
  obtain ⟨h1,h2,h3⟩ := scale_arith (x:=r^2046) (y:=r^2035) (z:=‖ι z‖) (u:=‖ι u‖) (v:=‖ι (u+z)‖) h0 hu' (hd.trans hz) hu hh
  refine ⟨h1,h2, ?_, ?_⟩
  · rw [norm_div,le_div_iff₀ hk0]
    refine (mul_le_mul_of_nonneg_left hk' (by positivity : (0:ℝ) ≤ r^48)).trans ?_
    rw [show r^48 * (2*r^1998) = 2*r^2046 by ring]
    exact h3
  · rw [norm_div, div_le_iff₀ hk0,map_add]
    have hb : 2*r^2048 ≤ r^51*r^1998 := by
      calc
        _ ≤ r*r^2048 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    refine (norm_add_le _ _).trans (le_trans ?_ (hb.trans
      (mul_le_mul_of_nonneg_left hk (by positivity))))
    have : r^2035 ≤ r^2048 := pow_le_pow_right₀ hr1 (by decide)
    linear_combination hu + this + hz'

end As05

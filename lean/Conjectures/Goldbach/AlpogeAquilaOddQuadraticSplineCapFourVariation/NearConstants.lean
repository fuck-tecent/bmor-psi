import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.KernelBounds

noncomputable section

namespace AquilaSpline

theorem quarter_power_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ b^4) :
    a^(1/4:ℝ) ≤ b := by
  have hc := Real.rpow_le_rpow ha h (by norm_num : 0 ≤ (1/4:ℝ))
  rw [← Real.rpow_natCast b 4,← Real.rpow_mul hb] at hc
  norm_num at hc
  exact hc

theorem shape_growth {z m : ℝ} (hz : 499/1000 ≤ z) (hm : 0 ≤ m) (ht : m ≤ 11/50) :
    z/(z-m) ≤ (1+(8/5)*m)^2 := by
  have hr : 0 < z-m := by linarith
  apply (div_le_iff₀ hr).mpr
  have hc : 0 ≤ (16/5*z-1)+(64/25*z-16/5)*m-(64/25)*m^2 := by
    nlinarith only [hz,hm,ht,mul_nonneg (sub_nonneg.mpr hz) hm,
      mul_nonneg hm (sub_nonneg.mpr ht)]
  nlinarith only [mul_nonneg hm hc]

theorem square_shape_growth {z m w : ℝ} (hz : 499/1000 ≤ z) (hm : 0 ≤ m)
    (ht : m ≤ 11/50) (hw : 0 ≤ w) (hw' : w ≤ 21/5000) :
    (z^2/((z-m)^2-w^2))^(1/4:ℝ) ≤ (1+(8/5)*m)*(4001/4000) := by
  have hr : 0 < z-m := by linarith
  have hw₁ : 64*w ≤ z-m := by linarith
  have hrs : 0 < (z-m)^2-w^2 := by nlinarith [mul_pos (show 0 < z-m-w by linarith) (show 0 < z-m+w by linarith)]
  have hratio : (z-m)^2/((z-m)^2-w^2) ≤ (4001/4000:ℝ)^4 := by
    apply (div_le_iff₀ hrs).mpr
    have := (sq_le_sq₀ (mul_nonneg (by norm_num) hw) hr.le).mpr hw₁
    nlinarith only [this,sq_nonneg (z-m)]
  have hg := shape_growth hz hm ht
  have hsq := (sq_le_sq₀ (div_nonneg (by linarith) hr.le) (sq_nonneg (1+8/5*m))).mpr hg
  apply quarter_power_le (div_nonneg (sq_nonneg _) hrs.le) (by positivity)
  calc
    _ = (z/(z-m))^2*((z-m)^2/((z-m)^2-w^2)) := by field_simp [hr.ne']
    _ ≤ ((1+8/5*m)^2)^2*((4001/4000:ℝ)^4) :=
      mul_le_mul hsq hratio (div_nonneg (sq_nonneg _) hrs.le) (sq_nonneg _)
    _ = _ := by ring

theorem positive_exp_growth {c z m w : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1/1000)
    (hz : 499/1000 ≤ z) (ht : m ≤ 11/50) (hw : w ≤ 21/5000) :
    Real.exp (2*(3/4)*c/(z-m-w-c)) ≤ 1+6*c := by
  have hden : (273/1000:ℝ) ≤ z-m-w-c := by linarith
  have hpos : 0 < z-m-w-c := by linarith
  let x := 2*(3/4)*c/(z-m-w-c)
  have hx0 : 0 ≤ x := div_nonneg (by positivity) hpos.le
  have hx1 : x ≤ (11/2)*c := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith only [hc,mul_le_mul_of_nonneg_left hden hc]
  have hx2 : x < 1 := by linarith
  apply (Real.exp_bound_div_one_sub_of_interval hx0 hx2).trans
  apply (div_le_iff₀ (sub_pos.mpr hx2)).mpr
  have hcx : c*x ≤ (11/2)*(1/1000)*c := by
    nlinarith only [mul_le_mul_of_nonneg_left hx1 hc,mul_le_mul_of_nonneg_left hc' hc]
  nlinarith only [hx1,hcx,hc]

theorem near_upper_linear {c z m w : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1/1000)
    (hz : 499/1000 ≤ z) (hm : 0 ≤ m) (ht : m ≤ 11/50) (hw : 0 ≤ w) (hw' : w ≤ 21/5000) :
    (z^2/((z-m)^2-w^2))^(1-(3/4:ℝ)) *
      Real.exp (2*rate (3/4)*c/(z-m-w-c)) - 1 ≤ 1/2500+(17/2)*c+(8/5)*m := by
  have h₁ := square_shape_growth hz hm ht hw hw'
  have h₂ := positive_exp_growth hc hc' hz ht hw'
  have he : rate (3/4) = 3/4 := by norm_num [rate]
  rw [he,show 1-(3/4:ℝ) = 1/4 by norm_num]
  have h := mul_le_mul h₁ h₂ (Real.exp_pos _).le (by positivity)
  nlinarith only [h,ht,mul_le_mul_of_nonneg_left ht hc,hc]

theorem near_lower_linear {c L : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1/1000) (hL : 137/500 ≤ L) :
    1-((1-c/L)^(3/4:ℝ))^2 ≤ (17/2)*c := by
  have hL0 : 0 < L := by linarith
  have hcL : 0 ≤ c/L := div_nonneg hc hL0.le
  have ht : c/L < 1 := (div_lt_one hL0).mpr (by linarith)
  have hpow := Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr ht)
    (by linarith : 1-c/L ≤ 1) (by norm_num : (3/4:ℝ) ≤ 1)
  rw [Real.rpow_one] at hpow
  have hsq := (sq_le_sq₀ (sub_nonneg.mpr ht.le) (Real.rpow_nonneg (sub_nonneg.mpr ht.le) _)).mpr hpow
  have hquot : c/L ≤ (17/4)*c := by
    apply (div_le_iff₀ hL0).mpr
    nlinarith only [hc,mul_le_mul_of_nonneg_left hL hc]
  nlinarith only [hsq,hquot,sq_nonneg (c/L)]

end AquilaSpline

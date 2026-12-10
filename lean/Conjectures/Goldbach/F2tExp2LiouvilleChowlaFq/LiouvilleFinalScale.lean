import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvillePowerConvert

namespace LiouvilleFinalScale

theorem bound {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (hnm : n ≤ 3*m) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a*Real.log (m:ℝ)/(m:ℝ))^2 + b/(n:ℝ)^2 ≤
      ((3*a)^2 + b/Real.log 2^2)*Real.log (n:ℝ)^2/(n:ℝ)^2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hm.trans hmn
  have hmr : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hlo : Real.log 2 ≤ Real.log (n:ℝ) := Real.log_le_log (by norm_num) hnr
  have H := LiouvillePowerConvert.density hm hmn hnm a ha
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ a*Real.log (m:ℝ)/(m:ℝ)) H 2
  have hsl := pow_le_pow_left₀ hl.le hlo 2
  have hscale := mul_le_mul_of_nonneg_left hsl (div_nonneg hb (sq_nonneg (Real.log 2)))
  rw [div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hl))] at hscale
  calc _ ≤ (3*a*Real.log (n:ℝ)/(n:ℝ))^2 + (b/Real.log 2^2)*Real.log (n:ℝ)^2/(n:ℝ)^2 :=
            by exact add_le_add hs (div_le_div_of_nonneg_right hscale (sq_nonneg _))
       _ = _ := by ring

end LiouvilleFinalScale

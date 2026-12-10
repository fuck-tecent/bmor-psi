import Mathlib
namespace ShortSeparator

-- Log-distance estimate adapted from KcTargetThm113Powers/PowersSharp/PerronBoundary.lean.
private theorem log_ge_relative {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (y-x)/y ≤ Real.log (y/x) := by
  have hy := hx.trans_le hxy
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [inv_div] at h
  exact (by field_simp : (y-x)/y = 1-x/y).trans_le h

theorem log_distance {x y S : ℝ} (hx : 0 < x) (hy : 0 < y) (hxS : x ≤ S) (hyS : y ≤ S) :
    |y-x| ≤ S * |Real.log (y/x)| := by
  by_cases hxy : x ≤ y
  · have h := (div_le_iff₀ hy).mp (log_ge_relative hx hxy)
    have hl : 0 ≤ Real.log (y/x) := Real.log_nonneg ((one_le_div hx).mpr hxy)
    rw [abs_of_nonneg (sub_nonneg.mpr hxy),abs_of_nonneg hl]
    exact h.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hyS hl)
  · have hyx := le_of_not_ge hxy
    have h := (div_le_iff₀ hx).mp (log_ge_relative hy hyx)
    have hl : 0 ≤ Real.log (x/y) := Real.log_nonneg ((one_le_div hy).mpr hyx)
    rw [show y/x=(x/y)⁻¹ by rw [inv_div],Real.log_inv,abs_neg,abs_of_nonneg hl,
      abs_of_nonpos (sub_nonpos.mpr hyx),neg_sub]
    exact h.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hxS hl)

theorem endpoint_error {x y X:ℝ} (hx:0 < x) (hy:0 < y) (hX:0 < X)
    (hxS:x ≤ 17*X) (hyS:y ≤ 17*X) (hg:1/2 ≤ |y-x|) :
    1/(Real.pi*X^3*|Real.log (y/x)|) ≤ 34/X^2 := by
  have h := hg.trans (log_distance hx hy hxS hyS)
  have hp : 0 < |Real.log (y/x)| := by
    by_contra! he
    nlinarith only [h,mul_nonpos_of_nonneg_of_nonpos hX.le he]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have he := mul_le_mul_of_nonneg_left h (sq_nonneg X)
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  nlinarith only [he,mul_le_mul_of_nonneg_right hpi (mul_nonneg (pow_nonneg hX.le 3) hp.le)]

theorem lower_half (n k:ℕ) : (1/2:ℝ) ≤ |(n:ℝ)-((k:ℝ)-1/2)| ∧ (((k:ℝ)-1/2 < n) ↔ k ≤ n) := by
  by_cases h:k ≤ n
  · have h' : (k:ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    exact ⟨by linarith,iff_of_true (by linarith) h⟩
  · have h' : (n:ℝ)+1 ≤ k := by exact_mod_cast (show n+1 ≤ k by omega)
    rw [abs_of_nonpos (by linarith)]
    exact ⟨by linarith,iff_of_false (by linarith) h⟩

theorem upper_half (n k:ℕ) : (1/2:ℝ) ≤ |(n:ℝ)-((k:ℝ)+1/2)| ∧ (((n:ℝ) < (k:ℝ)+1/2) ↔ n ≤ k) := by
  by_cases h:n ≤ k
  · have h' : (n:ℝ) ≤ k := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    exact ⟨by linarith,iff_of_true (by linarith) h⟩
  · have h' : (k:ℝ)+1 ≤ n := by exact_mod_cast (show k+1 ≤ n by omega)
    rw [abs_of_nonneg (by linarith)]
    exact ⟨by linarith,iff_of_false (by linarith) h⟩

theorem log_mass {α β X:ℝ} (hX:2 ≤ X) (ha:1/2 ≤ α) (hb:β ≤ 17*X) (hab:α ≤ β) :
    Real.log (β/α)+2*Real.log (X^3)+2 ≤ 100*Real.log (2*X) := by
  have hx : 0 < X := by linarith
  have ha' : 0 < α := by linarith
  have hr := Real.log_le_log (div_pos (ha'.trans_le hab) ha') (show β/α ≤ (2:ℝ)^6*X by
    apply (div_le_iff₀ ha').mpr
    nlinarith only [hb,hx,mul_le_mul_of_nonneg_left ha hx.le])
  rw [Real.log_mul (by norm_num) hx.ne',Real.log_pow] at hr
  rw [Real.log_mul (by norm_num) hx.ne',Real.log_pow]
  push_cast at *
  linarith [Real.log_two_gt_d9,Real.log_nonneg (show 1 ≤ X by linarith)]
end ShortSeparator
import Mathlib

noncomputable section

open Set MeasureTheory

namespace AquilaSpline

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def chord (a b x : ℝ) (u v : E) : E :=
  ((b-x)/(b-a)) • u + ((x-a)/(b-a)) • v

def quadError (f p : ℝ → E) (K : ℝ) : Prop :=
  ∀ x y, ‖f y - f x - (y-x) • p x‖ ≤ K*(y-x)^2/2

theorem linear_integral_right (C a b : ℝ) :
    (∫ u in a..b, C*(u-a)) = C*(b-a)^2/2 := by
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub]
  · rw [integral_id,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  · exact continuous_id.intervalIntegrable _ _
  · exact continuous_const.intervalIntegrable _ _

theorem linear_integral_left (C a b : ℝ) :
    (∫ u in a..b, C*(b-u)) = C*(b-a)^2/2 := by
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub]
  · rw [integral_id,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  · exact continuous_const.intervalIntegrable _ _
  · exact continuous_id.intervalIntegrable _ _

theorem quadError_of_slope {f p : ℝ → E} {K : ℝ} (hp : Continuous p)
    (hd : ∀ x, HasDerivAt f (p x) x)
    (hK : ∀ u v, ‖p u-p v‖ ≤ K*|u-v|) : quadError f p K := by
  intro x y
  have hi (z : ℝ) : (∫ u in x..z, p u-p x) = f z-f x-(z-x) • p x := by
    rw [intervalIntegral.integral_sub (hp.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
        (hp.intervalIntegrable _ _),intervalIntegral.integral_const]
  rw [← hi]
  rcases le_total x y with h | h
  · rw [← linear_integral_right]
    apply intervalIntegral.norm_integral_le_of_norm_le h _ (by apply Continuous.intervalIntegrable; fun_prop)
    filter_upwards with u hu
    simpa only [abs_of_nonneg (sub_nonneg.mpr hu.1.le)] using hK u x
  · rw [intervalIntegral.integral_symm y x,norm_neg]
    rw [show K*(y-x)^2/2 = K*(x-y)^2/2 by ring,← linear_integral_left]
    apply intervalIntegral.norm_integral_le_of_norm_le h _ (by apply Continuous.intervalIntegrable; fun_prop)
    filter_upwards with u hu
    rw [← abs_of_nonneg (sub_nonneg.mpr hu.2), abs_sub_comm]
    exact hK u x

theorem chord_error {f p : ℝ → E} {a b x K : ℝ} (hq : quadError f p K)
    (hab : a < b) (hx : x ∈ Icc a b) :
    ‖f x-chord a b x (f a) (f b)‖ ≤ K*(x-a)*(b-x)/2 := by
  let u := (b-x)/(b-a)
  let v := (x-a)/(b-a)
  have hpos : 0 < b-a := sub_pos.mpr hab
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.2) hpos.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx.1) hpos.le
  have huv : u+v = 1 := by dsimp [u,v]; field_simp; ring
  have hbalance : u*(a-x)+v*(b-x) = 0 := by dsimp [u,v]; ring
  have hc : chord a b x (f a) (f b)-f x =
      u • (f a-f x-(a-x) • p x) + v • (f b-f x-(b-x) • p x) := by
    change u • f a + v • f b - f x = _
    have hs : u • f x + v • f x = f x := by rw [← add_smul,huv,one_smul]
    have hb : (u*(a-x)) • p x + (v*(b-x)) • p x = 0 := by
      rw [← add_smul,hbalance,zero_smul]
    calc
      _ = u • f a + v • f b - (u • f x + v • f x) -
          ((u*(a-x)) • p x + (v*(b-x)) • p x) := by rw [hs,hb,sub_zero]
      _ = _ := by simp only [smul_sub,smul_smul]; abel
  rw [norm_sub_rev,hc]
  calc
    _ ≤ ‖u • (f a-f x-(a-x) • p x)‖+‖v • (f b-f x-(b-x) • p x)‖ := norm_add_le _ _
    _ ≤ u*(K*(a-x)^2/2)+v*(K*(b-x)^2/2) := by
      simp only [norm_smul,Real.norm_of_nonneg hu,Real.norm_of_nonneg hv]
      exact add_le_add (mul_le_mul_of_nonneg_left (hq x a) hu)
        (mul_le_mul_of_nonneg_left (hq x b) hv)
    _ = _ := by dsimp [u,v]; field_simp; ring

theorem chord_norm_le {f p : ℝ → E} {a b x K : ℝ} (hq : quadError f p K)
    (hab : a < b) (hx : x ∈ Icc a b) :
    ‖f x‖ ≤ (b-x)/(b-a)*‖f a‖+(x-a)/(b-a)*‖f b‖+K*(x-a)*(b-x)/2 := by
  have hu := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hab.le)
  have hv := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le)
  calc
    _ = ‖chord a b x (f a) (f b)+(f x-chord a b x (f a) (f b))‖ := by rw [add_sub_cancel]
    _ ≤ ‖chord a b x (f a) (f b)‖+‖f x-chord a b x (f a) (f b)‖ := norm_add_le _ _
    _ ≤ _ := by
      apply add_le_add _ (chord_error hq hab hx)
      exact (norm_add_le _ _).trans_eq (by simp [norm_smul,Real.norm_of_nonneg hu,Real.norm_of_nonneg hv])

end AquilaSpline

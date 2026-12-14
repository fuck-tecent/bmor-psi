import Mathlib

noncomputable section

open Set MeasureTheory Finset

namespace AquilaSpline
namespace HardFloor

def rootLo : ℝ := 145/1000

def rootHi : ℝ := 791466/1000000

def dustAlpha : ℝ := (4/3)/998

def dustBeta : ℝ := 1/(3*3739)

def dust (z : ℝ) := z^(1/3 : ℝ)*(1-dustAlpha/z)-dustBeta/z

def dustSlope (T : ℝ) := 3*dustBeta/(rootLo*T)

def dustOffset (T : ℝ) := 3*dustAlpha + dustSlope T*(rootLo+T)

def dustCubic (T t : ℝ) := 3*t^3+dustSlope T*t-dustOffset T

def powerInt (T : ℝ) (n : ℕ) := (T^(n+1)-rootLo^(n+1))/(n+1)

def dustMoment (T : ℝ) (n : ℕ) :=
  3*powerInt T (3*n+3)+dustSlope T*powerInt T (3*n+1)-dustOffset T*powerInt T (3*n)

theorem dust_continuous {z : ℝ} (hz : z ≠ 0) : ContinuousAt dust z := by
  unfold dust
  fun_prop (disch := aesop)

theorem dustSubst {t : ℝ} (ht : 0 < t) :
    dust (t^3)*(3*t^2) = 3*t^3-3*dustAlpha-3*dustBeta/t := by
  have h : (t^3)^(1/3 : ℝ) = t := by
    simpa only [one_div, Nat.cast_ofNat] using Real.pow_rpow_inv_natCast ht.le (by decide : (3:ℕ) ≠ 0)
  rw [dust,h]
  field_simp [ht.ne']

theorem dustCubic_nonneg {T t : ℝ} (ht : rootLo ≤ t) (hT : t ≤ T) : 0 ≤ dustCubic T t := by
  have hlo : (0:ℝ) < rootLo := by norm_num [rootLo]
  have hsl : 0 < dustSlope T := div_pos (by norm_num [dustBeta]) (mul_pos hlo (hlo.trans_le (ht.trans hT)))
  have he : dustCubic T rootLo = 3*rootLo^3-3*dustAlpha-3*dustBeta/rootLo := by
    simp only [dustCubic,dustSlope,dustOffset]
    field_simp [hlo.ne',(hlo.trans_le (ht.trans hT)).ne']
    ring
  have hn : 0 ≤ dustCubic T rootLo := by rw [he]; norm_num [rootLo,dustAlpha,dustBeta]
  have hpow := pow_le_pow_left₀ hlo.le ht 3
  dsimp only [dustCubic] at hn ⊢
  nlinarith [mul_nonneg hsl.le (sub_nonneg.mpr ht)]

theorem dustCubic_le {T t : ℝ} (ht : rootLo ≤ t) (hT : t ≤ T) :
    dustCubic T t ≤ dust (t^3)*(3*t^2) := by
  have hlo : (0:ℝ) < rootLo := by norm_num [rootLo]
  have ht' := hlo.trans_le ht
  have hT' := ht'.trans_le hT
  rw [dustSubst ht']
  have hdiv : 1/t ≤ (rootLo+T-t)/(rootLo*T) := by
    apply (div_le_div_iff₀ ht' (mul_pos hlo hT')).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hT)]
  have hb : 0 ≤ 3*dustBeta := by norm_num [dustBeta]
  have hh := mul_le_mul_of_nonneg_left hdiv hb
  dsimp only [dustCubic,dustSlope,dustOffset]
  linear_combination hh

theorem dustMoment_eq (T : ℝ) (n : ℕ) :
    (∫ t in rootLo..T, dustCubic T t*(t^3)^n) = dustMoment T n := by
  have hc (k : ℕ) (b : ℝ) : IntervalIntegrable (fun t : ℝ ↦ b*t^k) volume rootLo T :=
    (continuous_const.mul (continuous_id.pow k)).intervalIntegrable _ _
  have he (t : ℝ) : dustCubic T t*(t^3)^n =
      3*t^(3*n+3)+dustSlope T*t^(3*n+1)-dustOffset T*t^(3*n) := by
    simp only [dustCubic, ← pow_mul, pow_add, pow_one]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub ((hc _ _).add (hc _ _)) (hc _ _),
    intervalIntegral.integral_add (hc _ _) (hc _ _)]
  simp only [intervalIntegral.integral_const_mul, integral_pow, dustMoment, powerInt]

def geoPoly (d : ℕ) (x : ℝ) := ∑ n ∈ range d, x^n

theorem geoPoly_nonneg (d : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ geoPoly d x :=
  Finset.sum_nonneg (fun _ _ ↦ pow_nonneg hx _)

theorem geoPoly_le (d : ℕ) {x : ℝ} (hx : 0 ≤ x) (h : x < 1) : geoPoly d x ≤ 1/(1-x) := by
  apply (le_div_iff₀ (sub_pos.mpr h)).mpr
  have he := geom_sum_mul_neg x d
  dsimp only [geoPoly]
  rw [he]
  linarith [pow_nonneg hx d]

theorem geoPoly_integral (d : ℕ) (T : ℝ) :
    (∫ t in rootLo..T, dustCubic T t*geoPoly d (t^3)) = ∑ n ∈ range d, dustMoment T n := by
  simp_rw [geoPoly, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [dustMoment_eq]
  · intro i _
    apply Continuous.intervalIntegrable
    unfold dustCubic
    fun_prop

theorem first_numeric : (56142781/100000000 : ℝ) ≤ (4/3)*∑ i ∈ range 12, dustMoment rootHi i := by
  norm_num [rootLo, rootHi, dustMoment, dustOffset, dustSlope, dustAlpha, dustBeta, powerInt,
    Finset.sum_range_succ]

theorem first_exclusion_integral : (56142781/100000000 : ℝ) ≤
    (4/3)*∫ z in rootLo^3..rootHi^3, dust z/(1-z) := by
  have hab : rootLo ≤ rootHi := by norm_num [rootLo,rootHi]
  have hlo : (0:ℝ) < rootLo := by norm_num [rootLo]
  have hhi : rootHi^3 < 1 := by norm_num [rootHi]
  have hr {t : ℝ} (ht : t ∈ uIcc rootLo rootHi) : 0 < t ∧ t^3 < 1 := by
    rw [uIcc_of_le hab] at ht
    exact ⟨hlo.trans_le ht.1, (pow_le_pow_left₀ (hlo.trans_le ht.1).le ht.2 3).trans_lt hhi⟩
  have hd (t : ℝ) (_ : t ∈ uIcc rootLo rootHi) : HasDerivAt (fun t : ℝ ↦ t^3) (3*t^2) t := by
    simpa using hasDerivAt_pow 3 t
  have hc : ContinuousOn (fun t : ℝ ↦ 3*t^2) (uIcc rootLo rootHi) := by fun_prop
  have hg : ContinuousOn (fun z ↦ dust z/(1-z)) ((fun t : ℝ ↦ t^3) '' uIcc rootLo rootHi) := by
    rintro z ⟨t,ht,rfl⟩
    have h := hr ht
    exact ((dust_continuous (pow_pos h.1 3).ne').div
      (continuousAt_const.sub continuousAt_id) (sub_pos.mpr h.2).ne').continuousWithinAt
  have hm := intervalIntegral.integral_comp_mul_deriv' hd hc hg
  refine first_numeric.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← geoPoly_integral, ← hm]
  have hbase : Continuous (fun t ↦ dustCubic rootHi t*geoPoly 12 (t^3)) := by
    unfold dustCubic geoPoly
    fun_prop
  apply intervalIntegral.integral_mono_on hab (hbase.intervalIntegrable _ _)
    ((hg.comp (continuous_id.pow 3).continuousOn (mapsTo_image _ _)).mul hc).intervalIntegrable
  intro t ht
  have hu : t ∈ uIcc rootLo rootHi := Icc_subset_uIcc ht
  have h := hr hu
  calc
    _ ≤ dustCubic rootHi t*(1/(1-t^3)) := mul_le_mul_of_nonneg_left
      (geoPoly_le 12 (pow_pos h.1 3).le h.2) (dustCubic_nonneg ht.1 ht.2)
    _ ≤ (dust (t^3)*(3*t^2))*(1/(1-t^3)) := mul_le_mul_of_nonneg_right
      (dustCubic_le ht.1 ht.2) (div_nonneg zero_le_one (sub_pos.mpr h.2).le)
    _ = _ := by dsimp; ring

end HardFloor
end AquilaSpline

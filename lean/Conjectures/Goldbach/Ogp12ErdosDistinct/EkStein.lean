import Mathlib

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_aux
open Real Filter MeasureTheory Topology
noncomputable section

def bell (x : ℝ) := exp (-x^2/2)
def areaLeft (x : ℝ) := ∫ u in Set.Iic x, bell u
def areaAll := √(2*π)
def cdf (x : ℝ) := areaLeft x / areaAll
def cut (t x : ℝ) : ℝ := if x ≤ t then 1 else 0
def stein (t x : ℝ) := (areaLeft (min x t) - areaLeft x * cdf t) / bell x
def cap := areaAll * exp 1 + 1

lemma bell_pos (x : ℝ) : 0 < bell x := exp_pos _
lemma bell_le (x : ℝ) : bell x ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
lemma area_lower : 1 ≤ areaAll := le_sqrt_of_sq_le (by linarith [Real.two_le_pi])
lemma area_pos : 0 < areaAll := zero_lt_one.trans_le area_lower
lemma cap_pos : 0 < cap := by unfold cap; have := area_pos; positivity

lemma bell_alt (x : ℝ) : bell x = exp (-(1/2)*x^2) := by unfold bell; ring_nf
lemma bell_int : Integrable bell := by
  simp_rw [show bell = fun x => exp (-(1/2)*x^2) from funext bell_alt]
  exact integrable_exp_neg_mul_sq (by norm_num)
lemma bell_deriv (x : ℝ) : HasDerivAt bell (-x * bell x) x := by
  convert (((hasDerivAt_id' x).pow 2).neg.div_const 2).exp using 1
  · rfl
  · simp [bell]; ring

lemma area_compl (x : ℝ) : areaLeft x + areaLeft (-x) = areaAll := by
  unfold areaLeft
  rw [← integral_comp_neg_Ioi, show (fun u => bell (-u)) = bell by ext; simp [bell],
    intervalIntegral.integral_Iic_add_Ioi bell_int.integrableOn bell_int.integrableOn]
  simp_rw [bell_alt, integral_gaussian, areaAll, show π / (1/2) = 2*π by ring]

lemma area_nn (x : ℝ) : 0 ≤ areaLeft x := integral_nonneg (fun u => (bell_pos u).le)
lemma area_le (x : ℝ) : areaLeft x ≤ areaAll := by linarith [area_compl x, area_nn (-x)]
lemma cdf_nn (x : ℝ) : 0 ≤ cdf x := div_nonneg (area_nn _) area_pos.le
lemma cdf_le (x : ℝ) : cdf x ≤ 1 := (div_le_one area_pos).mpr (area_le _)
lemma cdf_eq (x : ℝ) : cdf x = ∫ u in Set.Iic x, exp (-u^2/2)/√(2*π) := by
  rw [integral_div]; rfl
lemma area_mono : Monotone areaLeft := fun _ _ h =>
  setIntegral_mono_set bell_int.integrableOn (ae_of_all _ fun u => (bell_pos u).le)
    (ae_of_all _ fun _ hu => hu.trans h)
lemma area_diff (x y : ℝ) : areaLeft y - areaLeft x = ∫ u in x..y, bell u :=
  intervalIntegral.integral_Iic_sub_Iic bell_int.integrableOn bell_int.integrableOn
lemma area_deriv (x : ℝ) : HasDerivAt areaLeft (bell x) x := by
  have hc : Continuous bell := continuous_iff_continuousAt.mpr fun u => (bell_deriv u).continuousAt
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter (hc.continuousAt (x := x))
  convert hd.add_const (areaLeft 0) using 1
  ext y
  exact (sub_eq_iff_eq_add.mp (area_diff 0 y))
lemma cdf_shift {x y : ℝ} (h : x ≤ y) : cdf y - cdf x ≤ y - x := by
  rw [cdf,cdf,← sub_div]
  refine (div_le_self (sub_nonneg.mpr (area_mono h)) area_lower).trans ?_
  rw [area_diff,intervalIntegral.integral_of_le h]
  simpa [Real.volume_real_Ioc_of_le h] using
    (setIntegral_mono_on (μ := volume) (s := Set.Ioc x y) bell_int.integrableOn
      (integrableOn_const (by simp)) measurableSet_Ioc (fun z _ => bell_le z))

lemma mills (x : ℝ) : x * areaLeft (-x) ≤ bell x := by
  have hi : Integrable (fun u => u * bell u) := by
    simp_rw [bell_alt]; exact integrable_mul_exp_neg_mul_sq (by norm_num)
  have ht : Tendsto bell atTop (𝓝 0) := by
    simp_rw [show bell = fun u => exp (-(1/2)*u^2) from funext bell_alt]
    exact tendsto_exp_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by norm_num))
  have hd (u : ℝ) (_ : u ∈ Set.Ici x) : HasDerivAt bell (-(u * bell u)) u := by
    rw [← neg_mul]; exact bell_deriv u
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi.neg.integrableOn ht
  simp only [integral_neg, zero_sub, neg_inj] at hh
  rw [areaLeft, ← integral_comp_neg_Ioi, show (fun u => bell (-u)) = bell by ext; simp [bell],
    ← integral_const_mul, ← hh]
  exact setIntegral_mono_on (bell_int.const_mul _).integrableOn hi.integrableOn measurableSet_Ioi
    (fun u hu => mul_le_mul_of_nonneg_right hu.le (bell_pos u).le)

lemma stein_range (t x : ℝ) : 0 ≤ stein t x ∧ stein t x * bell x ≤ areaLeft (-|x|) := by
  have he : areaLeft x * cdf t = areaLeft t * cdf x := by unfold cdf; ring
  have hh : areaAll * cdf t = areaLeft t := mul_div_cancel₀ _ area_pos.ne'
  have hn : 0 ≤ areaLeft (min x t) - areaLeft x * cdf t := by
    rcases le_total x t with h | h
    · rw [min_eq_left h]; exact sub_nonneg.mpr (mul_le_of_le_one_right (area_nn _) (cdf_le _))
    · rw [min_eq_right h,he]; exact sub_nonneg.mpr (mul_le_of_le_one_right (area_nn _) (cdf_le _))
  unfold stein
  rw [div_mul_cancel₀ _ (bell_pos _).ne']
  refine ⟨div_nonneg hn (bell_pos x).le, ?_⟩
  rcases le_total x 0 with hx | hx
  · rw [abs_of_nonpos hx, neg_neg]
    exact (sub_le_self _ (mul_nonneg (area_nn _) (cdf_nn _))).trans (area_mono (min_le_left ..))
  rw [abs_of_nonneg hx]
  have hc := mul_le_of_le_one_right (area_nn (-x)) (cdf_le t)
  rw [eq_sub_of_add_eq' (area_compl x)] at hc
  rw [sub_mul, hh] at hc
  linarith [area_mono (min_le_right x t),area_compl x]

lemma stein_bounds (t x : ℝ) : |x * stein t x| ≤ 1 ∧ |stein t x| ≤ cap := by
  obtain ⟨hn,hu⟩ := stein_range t x
  have hx : |x| * stein t x ≤ 1 := by
    apply le_of_mul_le_mul_right _ (bell_pos x)
    rw [mul_assoc,one_mul]
    refine (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans ((mills _).trans_eq ?_)
    simp [bell]
  rw [abs_mul,abs_of_nonneg hn]
  refine ⟨hx,?_⟩
  have hp := area_pos
  by_cases ha : 1 ≤ |x|
  · exact ((le_mul_of_one_le_left hn ha).trans hx).trans (by unfold cap; linarith [mul_pos hp (exp_pos 1)])
  have hb : exp (-1) ≤ bell x := exp_le_exp.mpr (by nlinarith [sq_abs x,abs_nonneg x, sq_nonneg x])
  have hh := (mul_le_mul_of_nonneg_left hb hn).trans (hu.trans (area_le _))
  rw [exp_neg, ← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at hh
  unfold cap; linarith

lemma stein_cont (t : ℝ) : Continuous (stein t) := by
  have hc : Continuous areaLeft := continuous_iff_continuousAt.mpr fun x => (area_deriv x).continuousAt
  have hw : Continuous bell := continuous_iff_continuousAt.mpr fun x => (bell_deriv x).continuousAt
  exact ((hc.comp (continuous_id.min continuous_const)).sub (hc.mul continuous_const)).div hw
    fun x => (bell_pos x).ne'

lemma stein_deriv (t x : ℝ) (h : x ≠ t) :
    HasDerivAt (stein t) (x * stein t x + cut t x - cdf t) x := by
  have hd : HasDerivAt (fun u => areaLeft (min u t)) (cut t x * bell x) x := by
    rcases h.lt_or_gt with h | h
    · rw [cut,ite_eq_left h.le,one_mul]
      refine (area_deriv x).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h] with u hu using congrArg areaLeft (min_eq_left hu.le)
    · rw [cut,ite_eq_right (not_le.mpr h),zero_mul]
      refine (hasDerivAt_const x (areaLeft t)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h] with u hu using congrArg areaLeft (min_eq_right hu.le)
  convert (hd.sub ((area_deriv x).mul_const (cdf t))).div (bell_deriv x) (bell_pos x).ne' using 1
  · rfl
  · simp only [stein,Pi.sub_apply]
    have := bell_pos x
    field_simp; ring

lemma cut_mono {x y : ℝ} (t : ℝ) (h : x ≤ y) : cut t y ≤ cut t x := by
  unfold cut; split_ifs <;> linarith

lemma stein_mvt (t : ℝ) {x y l u : ℝ} (h : x < y)
    (hb : ∀ z ∈ Set.Ioo x y, l ≤ z * stein t z + cut t z - cdf t ∧
      z * stein t z + cut t z - cdf t ≤ u) :
    l * (y-x) ≤ stein t y - stein t x ∧ stein t y - stein t x ≤ u * (y-x) := by
  have step (a b : ℝ) (ha : x ≤ a) (hb' : b ≤ y) (hab : a < b) (ht : t ∉ Set.Ioo a b) :
      l * (b-a) ≤ stein t b - stein t a ∧ stein t b - stein t a ≤ u * (b-a) := by
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (stein t)
      (fun z => z * stein t z + cut t z - cdf t) hab (stein_cont t).continuousOn
        fun z hz => stein_deriv t z (by rintro rfl; contradiction)
    have hh := hb z ⟨ha.trans_lt hz.1,hz.2.trans_le hb'⟩
    rw [he,le_div_iff₀ (sub_pos.mpr hab),div_le_iff₀ (sub_pos.mpr hab)] at hh
    exact hh
  by_cases ht : t ∈ Set.Ioo x y
  · have h₁ := step x t le_rfl ht.2.le ht.1 (by simp)
    have h₂ := step t y ht.1.le le_rfl ht.2 (by simp)
    constructor <;> linarith
  exact step x y le_rfl le_rfl h ht

lemma stein_lip (t : ℝ) {x y : ℝ} (h : x < y) : |stein t y - stein t x| ≤ 2*(y-x) := by
  have hb (z : ℝ) (_ : z ∈ Set.Ioo x y) :
      -2 ≤ z * stein t z + cut t z - cdf t ∧ z * stein t z + cut t z - cdf t ≤ 2 := by
    have hz := abs_le.mp (stein_bounds t z).1
    unfold cut; split <;> constructor <;> linarith [cdf_nn t,cdf_le t]
  rw [abs_le]
  have hh := stein_mvt t h hb
  constructor <;> linarith

lemma stein_step (t x : ℝ) {s : ℝ} (hs : 0 < s) :
    let y := x+1/s
    let R := (1/s)*(cap+2*|x|)
    let H := s*(stein t y - stein t x) - x*stein t x
    cut t y - cdf t - R ≤ H ∧ H ≤ cut t x - cdf t + R := by
  intro y R H
  have hxy : x < y := by unfold y; linarith [one_div_pos.mpr hs]
  have hb (z : ℝ) (hz : z ∈ Set.Ioo x y) :
      x*stein t x + cut t y - cdf t - R ≤ z * stein t z + cut t z - cdf t ∧
      z * stein t z + cut t z - cdf t ≤ x*stein t x + cut t x - cdf t + R := by
    have hl : |z-x| ≤ 1/s := by rw [abs_of_pos (sub_pos.mpr hz.1)]; unfold y at hz; linarith [hz.2]
    have hh : |z*stein t z - x*stein t x| ≤ R := by
      rw [show z*stein t z - x*stein t x = (z-x)*stein t z + x*(stein t z-stein t x) by ring]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_mul]
      have hc := (stein_bounds t z).2
      have hd := (stein_lip t hz.1).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hl) (by norm_num))
      refine (add_le_add (mul_le_mul hl hc (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left hd (abs_nonneg _))).trans_eq ?_
      unfold R; ring
    rw [abs_le] at hh
    constructor <;> linarith [cut_mono t hz.1.le,cut_mono t hz.2.le]
  have hm := stein_mvt t hxy hb
  rw [show y-x = 1/s by unfold y; ring,← mul_div_assoc,← mul_div_assoc, mul_one,mul_one,
    div_le_iff₀ hs,le_div_iff₀ hs] at hm
  unfold H; constructor <;> linarith

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_aux

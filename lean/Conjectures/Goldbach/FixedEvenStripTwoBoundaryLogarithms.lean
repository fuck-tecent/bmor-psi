import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Bound

open MeasureTheory Set Filter Real Metric
open scoped Topology
noncomputable section
namespace StripLog

def strip (b : ℝ) := {z : ℂ | -b ≤ z.im ∧ z.im ≤ 0}
def innerStrip (b : ℝ) := {z : ℂ | -b < z.im ∧ z.im < 0}
def pt (x t y : ℝ) := ((x+t : ℝ) : ℂ) - Complex.I * y
def kern (b r t : ℝ) := Real.sin (π*r) / (2*b*(Real.cosh (π*t/b) - Real.cos (π*r)))
def ang (r u : ℝ) := 2 * Real.arctan ((Real.cos (π*r)-u)/Real.sin (π*r))
def cut (r : ℝ) := π - 2*π*r
def arc (b r t : ℝ) := ang r (Real.exp (π*t/b))
def cay (r : ℝ) (z : ℂ) : ℂ := (Real.cos (π*r) : ℂ) -
  Complex.I * (Real.sin (π*r) : ℂ) * ((1-z)/(1+z))
def chart (b r x : ℝ) (z : ℂ) := (x : ℂ) + ((b/π : ℝ) : ℂ) *
  (Complex.log (Complex.I * cay r z) - Complex.I * ((π/2 : ℝ) : ℂ))
def circ (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
def loss (L : ℝ) (n : ℕ) (w : ℂ) := L - Real.log (max (Real.exp (-(n:ℝ))) ‖w‖)

private lemma arc_cut_value {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    2 * Real.arctan (Real.cos (π*r) / Real.sin (π*r)) = cut r := by
  have hlo : 0 < π * r := mul_pos Real.pi_pos hr
  have hhi : π * r < π := mul_lt_of_lt_one_right Real.pi_pos hr'
  have he : Real.tan (π/2 - π*r) = Real.cos (π*r) / Real.sin (π*r) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  rw [← he, Real.arctan_tan (by linarith) (by linarith), cut]
  ring

lemma arc_image {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hr' : r < 1) :
    arc b r '' (Set.univ : Set ℝ) = Ioo (-π) (cut r) := by
  have hs : 0 < Real.sin (π*r) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos hr) (mul_lt_of_lt_one_right Real.pi_pos hr')
  rw [← arc_cut_value hr hr']
  ext y
  constructor
  · rintro ⟨t, _, rfl⟩
    unfold arc ang
    refine ⟨?_, mul_lt_mul_of_pos_left (Real.arctan_strictMono
      (div_lt_div_of_pos_right (sub_lt_self _ (Real.exp_pos _)) hs)) (by norm_num)⟩
    linarith only [Real.neg_pi_div_two_lt_arctan
      ((Real.cos (π*r) - Real.exp (π*t/b)) / Real.sin (π*r))]
  · rintro ⟨hlo, hhi⟩
    have hy : y/2 ∈ Set.range Real.arctan := by
      rw [Real.range_arctan]
      have ha := Real.arctan_lt_pi_div_two (Real.cos (π*r) / Real.sin (π*r))
      exact ⟨by linarith, by linarith⟩
    obtain ⟨z,hz⟩ := hy
    have hz' : z < Real.cos (π*r) / Real.sin (π*r) :=
      Real.arctan_lt_arctan_iff.mp (by linarith)
    let u := Real.cos (π*r) - z * Real.sin (π*r)
    have hu : 0 < u := sub_pos.mpr ((lt_div_iff₀ hs).mp hz')
    refine ⟨b * Real.log u / π, Set.mem_univ _, ?_⟩
    have he : π * (b * Real.log u / π) / b = Real.log u := by
      have hπ := Real.pi_pos
      field_simp
    unfold arc ang
    rw [he, Real.exp_log hu, show Real.cos (π*r) - u = z * Real.sin (π*r) from
      sub_sub_cancel _ _, mul_div_cancel_right₀ _ hs.ne', hz]
    ring

lemma arc_inj {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hr' : r < 1) :
    Function.Injective (arc b r) := by
  have hs : 0 < Real.sin (π*r) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos hr) (mul_lt_of_lt_one_right Real.pi_pos hr')
  suffices StrictAnti (arc b r) from this.injective
  intro x y hxy
  exact mul_lt_mul_of_pos_left (Real.arctan_strictMono (div_lt_div_of_pos_right
    (sub_lt_sub_left (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left hxy Real.pi_pos) hb)) _) hs)) (by norm_num)

lemma arc_flip (b r t : ℝ) : -arc b (1-r) t = ang r (-Real.exp (π*t/b)) := by
  unfold arc ang
  rw [mul_sub, mul_one, Real.cos_pi_sub, Real.sin_pi_sub, ← mul_neg,
    ← Real.arctan_neg, ← neg_div, neg_sub, sub_neg_eq_add, sub_neg_eq_add, add_comm]

private lemma kernel_angles {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    0 < Real.sin (π*r) ∧ Real.cos (π*r) < 1 := by
  have h₀ : 0 < π*r := mul_pos Real.pi_pos hr
  have h₁ : π*r < π := mul_lt_of_lt_one_right Real.pi_pos hr'
  refine ⟨Real.sin_pos_of_pos_of_lt_pi h₀ h₁, ?_⟩
  simpa only [Real.cos_zero] using
    Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) h₁.le h₀

lemma kern_pos {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hr' : r < 1) (t : ℝ) :
    0 < kern b r t := by
  obtain ⟨hs, hc⟩ := kernel_angles hr hr'
  exact div_pos hs (mul_pos (mul_pos (by norm_num) hb)
    (sub_pos.mpr (hc.trans_le (Real.one_le_cosh _))))

lemma arc_deriv {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hr' : r < 1) (t : ℝ) :
    HasDerivAt (arc b r) (-(2*π*kern b r t)) t := by
  obtain ⟨hs, hc⟩ := kernel_angles hr hr'
  have hd : 0 < Real.cosh (π*t/b) - Real.cos (π*r) :=
    sub_pos.mpr (hc.trans_le (Real.one_le_cosh _))
  have ha : 1 + ((Real.cos (π*r) - Real.exp (π*t/b)) / Real.sin (π*r))^2 =
      2*Real.exp (π*t/b)*(Real.cosh (π*t/b) - Real.cos (π*r)) / Real.sin (π*r)^2 := by
    rw [Real.cosh_eq, Real.exp_neg]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq (π*r)]
  have he := (((hasDerivAt_id' t).const_mul π).div_const b).exp
  have hg := (((he.const_sub (Real.cos (π*r))).div_const (Real.sin (π*r))).arctan).const_mul 2
  convert hg using 1
  · rfl
  unfold kern
  rw [ha]
  field_simp

lemma arc_change {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hr' : r < 1) (f : ℝ → ℝ) :
    (∫ θ in Ioo (-π) (cut r), f θ) = 2*π*(∫ t : ℝ, kern b r t * f (arc b r t)) := by
  rw [← arc_image hb hr hr',
    integral_image_eq_integral_abs_deriv_smul (f' := fun t => -(2*π*kern b r t))
      MeasurableSet.univ (fun t _ => (arc_deriv hb hr hr' t).hasDerivWithinAt)
      (arc_inj hb hr hr').injOn f, setIntegral_univ, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [abs_neg, abs_of_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (kern_pos hb hr hr' t)),
    smul_eq_mul, mul_assoc (2*π)]

lemma kern_mass {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hr' : r < 1) :
    Integrable (kern b r) ∧ (∫ t : ℝ, kern b r t) = 1-r := by
  have h := arc_change hb hr hr' (fun _ => 1)
  have hw : cut r - -π = 2*π*(1-r) := by unfold cut; ring
  have hp : 0 < 2 * π := by positivity
  simp only [setIntegral_const, Real.volume_real_Ioo, hw, max_eq_left
    (mul_pos hp (sub_pos.mpr hr')).le, smul_eq_mul, mul_one] at h
  have he : (∫ t : ℝ, kern b r t) = 1-r := mul_left_cancel₀ hp.ne' h.symm
  refine ⟨?_, he⟩
  by_contra hbad
  exact (sub_pos.mpr hr').ne' (he.symm.trans (integral_undef hbad))

lemma cay_neg {r : ℝ} (hr : 0 < r) (hr' : r < 1) {z : ℂ}
    (hz : z ∈ ball (0:ℂ) 1) : (cay r z).im < 0 := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hr)
    (mul_lt_of_lt_one_right Real.pi_pos hr')
  have hn : ‖z‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hz
  have hd : 1 + z ≠ 0 := by
    intro he
    have h : z = -1 := by linear_combination he
    rw [h, norm_neg, norm_one] at hn
    exact lt_irrefl _ hn
  have hsq : z.re*z.re + z.im*z.im < 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hpos : 0 < ((1-z)/(1+z)).re := by
    rw [Complex.div_re, ← add_div]
    refine div_pos ?_ (Complex.normSq_pos.mpr hd)
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im]
    nlinarith
  rw [cay, Complex.sub_im, Complex.ofReal_im, mul_assoc, Complex.I_mul_im,
    Complex.re_ofReal_mul]
  exact sub_neg.mpr (mul_pos hsin hpos)

private lemma cay_halves (t : ℝ) :
    (1 + circ (2*t)) * Complex.exp (-(t:ℂ) * Complex.I) = 2 * (Real.cos t : ℂ) ∧
    (1 - circ (2*t)) * Complex.exp (-(t:ℂ) * Complex.I) =
      -2 * (Real.sin t : ℂ) * Complex.I := by
  have he : circ (2*t) * Complex.exp (-(t:ℂ) * Complex.I) =
      Complex.exp ((t:ℂ) * Complex.I) := by
    rw [circ, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    ring
  rw [add_mul, sub_mul, one_mul, he, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
  constructor <;> ring

lemma cay_denom (r u : ℝ) : 1 + circ (ang r u) ≠ 0 := by
  let a := (Real.cos (π*r)-u)/Real.sin (π*r)
  have h := (cay_halves (Real.arctan a)).1
  intro he
  rw [show 1 + circ (2 * Real.arctan a) = 0 from he, zero_mul] at h
  exact (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr
    (Real.cos_arctan_pos a).ne')) h.symm

private lemma cay_ratio (r u : ℝ) :
    (1 - circ (ang r u)) / (1 + circ (ang r u)) =
      -(((Real.cos (π*r)-u)/Real.sin (π*r) : ℝ) : ℂ) * Complex.I := by
  let a := (Real.cos (π*r)-u)/Real.sin (π*r)
  let t := Real.arctan a
  have ht : (Real.sin t : ℂ) = (a : ℂ) * (Real.cos t : ℂ) := by
    have hh : Real.sin t = a * Real.cos t := by
      apply (div_eq_iff (Real.cos_arctan_pos a).ne').mp
      exact (Real.tan_eq_sin_div_cos t).symm.trans (Real.tan_arctan a)
    rw [hh, Complex.ofReal_mul]
  apply (div_eq_iff (cay_denom r u)).mpr
  apply mul_right_cancel₀ (Complex.exp_ne_zero (-(t:ℂ) * Complex.I))
  change (1 - circ (2*t)) * _ = (-(a : ℂ) * Complex.I * (1 + circ (2*t))) * _
  rw [mul_assoc (-(a:ℂ)*Complex.I), (cay_halves t).1, (cay_halves t).2, ht]
  ring

lemma cay_boundary {r : ℝ} (hr : 0 < r) (hr' : r < 1) (u : ℝ) :
    cay r (circ (ang r u)) = (u : ℂ) := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hr)
    (mul_lt_of_lt_one_right Real.pi_pos hr')
  have hs : (Real.sin (π*r) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin.ne'
  rw [cay, cay_ratio, Complex.ofReal_div, Complex.ofReal_sub]
  rw [show Complex.I * (Real.sin (π*r) : ℂ) *
      (-(((Real.cos (π*r) : ℂ) - u) / Real.sin (π*r)) * Complex.I) =
      -(Complex.I ^ 2) * ((Real.cos (π*r) : ℂ) - u) by field_simp, Complex.I_sq]
  ring

private lemma chart_re_pos {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : 0 < (Complex.I * cay r z).re := by
  simpa only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    neg_pos] using cay_neg hr hr' hz

lemma chart_inside {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hr' : r < 1) (x : ℝ)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : chart b r x z ∈ innerStrip b := by
  have h := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (chart_re_pos hr hr' hz)))
  have hp : 0 < b / π := div_pos hb Real.pi_pos
  have he : b / π * (-π) = -b := by
    rw [mul_neg, div_mul_cancel₀ _ Real.pi_ne_zero]
  change -b < (chart b r x z).im ∧ (chart b r x z).im < 0
  simp only [chart, Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.ofReal_im,
    Complex.ofReal_re, zero_add, zero_mul, add_zero, Complex.I_re, Complex.I_im,
    one_mul, Complex.log_im]
  constructor
  · rw [← he]
    exact mul_lt_mul_of_pos_left (by linarith only [h.1]) hp
  · exact mul_neg_of_pos_of_neg hp (sub_neg.mpr h.2)

lemma chart_diff {b r : ℝ} (_hb : 0 < b) (hr : 0 < r) (hr' : r < 1) (x : ℝ) :
    DifferentiableOn ℂ (chart b r x) (ball (0:ℂ) 1) := by
  intro z hz
  have hs : Complex.I * cay r z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (chart_re_pos hr hr' hz))
  have hd : 1 + z ≠ 0 := by
    intro h
    have he : z = -1 := by linear_combination h
    rw [he, Metric.mem_ball, dist_zero_right, norm_neg, norm_one] at hz
    exact (lt_irrefl _ hz)
  have hc : DifferentiableAt ℂ (fun y => Complex.I * cay r y) z := by
    unfold cay
    fun_prop (disch := assumption)
  have hl := hc.clog hs
  apply DifferentiableAt.differentiableWithinAt
  unfold chart
  exact (differentiableAt_const _).add ((differentiableAt_const _).mul
    (hl.sub (differentiableAt_const _)))

lemma chart_zero {b r : ℝ} (_hb : 0 < b) (hr : 0 < r) (hr' : r < 1) (x : ℝ) :
    chart b r x 0 = pt x 0 (r*b) := by
  have he : Complex.I * cay r 0 =
      Complex.exp (((π/2-π*r : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two_sub]
      simp only [cay, sub_zero, add_zero, div_one, mul_one, Complex.mul_re,
        Complex.mul_im, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, one_mul, zero_add, zero_sub, neg_neg]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two_sub]
      simp only [cay, sub_zero, add_zero, div_one, mul_one, Complex.mul_re,
        Complex.mul_im, Complex.sub_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, one_mul, zero_add]
  have h₁ : -π < (((π/2-π*r : ℝ) : ℂ) * Complex.I).im := by
    simp only [Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re, mul_one,
      mul_zero, add_zero]
    nlinarith [Real.pi_pos]
  have h₂ : (((π/2-π*r : ℝ) : ℂ) * Complex.I).im ≤ π := by
    simp only [Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re, mul_one,
      mul_zero, add_zero]
    nlinarith [Real.pi_pos]
  rw [chart, he, Complex.log_exp h₁ h₂, pt, add_zero]
  push_cast
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

private lemma chart_cont_boundary {b r x u : ℝ} (hr : 0 < r) (hr' : r < 1) (hu : u ≠ 0) :
    ContinuousAt (chart b r x) (circ (ang r u)) := by
  have hc : ContinuousAt (cay r) (circ (ang r u)) := by
    have hd := cay_denom r u
    unfold cay
    fun_prop (disch := exact hd)
  have hmem : Complex.I * cay r (circ (ang r u)) ∈ Complex.slitPlane := by
    rw [cay_boundary hr hr' u]
    exact Or.inr (by simpa [Complex.mul_im] using hu)
  have hi : ContinuousAt (fun z => Complex.I * cay r z) (circ (ang r u)) :=
    continuousAt_const.mul hc
  have hl := hi.clog hmem
  unfold chart
  fun_prop (disch := exact hmem)

lemma chart_upper {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hr' : r < 1) (x t : ℝ) :
    ContinuousAt (chart b r x) (circ (ang r (Real.exp (π*t/b)))) ∧
    chart b r x (circ (ang r (Real.exp (π*t/b)))) = pt x t 0 := by
  refine ⟨chart_cont_boundary hr hr' (Real.exp_pos _).ne', ?_⟩
  rw [chart, cay_boundary hr hr', Complex.log_mul_ofReal _ (Real.exp_pos _) _ Complex.I_ne_zero,
    Real.log_exp, Complex.log_I, pt]
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hp' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

lemma chart_lower {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hr' : r < 1) (x t : ℝ) :
    ContinuousAt (chart b r x) (circ (ang r (-Real.exp (π*t/b)))) ∧
    chart b r x (circ (ang r (-Real.exp (π*t/b)))) = pt x t b := by
  refine ⟨chart_cont_boundary hr hr' (neg_ne_zero.mpr (Real.exp_pos _).ne'), ?_⟩
  rw [chart, cay_boundary hr hr', Complex.ofReal_neg, mul_neg, ← neg_mul,
    Complex.log_mul_ofReal _ (Real.exp_pos _) _ (neg_ne_zero.mpr Complex.I_ne_zero),
    Real.log_exp, Complex.log_neg_I, pt]
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hp' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

private lemma chart_arc_data {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hr' : r < 1) (x : ℝ)
    (θ : ℝ) (hθ : θ ∈ Ioo (-π) (cut r) ∨ θ ∈ Ioo (cut r) π) :
    ContinuousAt (chart b r x) (circ θ) ∧ chart b r x (circ θ) ∈ strip b := by
  rcases hθ with h | h
  · rw [← arc_image hb hr hr'] at h
    obtain ⟨t, _, rfl⟩ := h
    obtain ⟨hc, he⟩ := chart_upper hb hr hr' x t
    refine ⟨hc, ?_⟩
    rw [arc, he]
    simp [pt, strip, hb.le]
  · have h' : -θ ∈ Ioo (-π) (cut (1-r)) := by
      rw [mem_Ioo] at h
      unfold cut at *
      constructor <;> linarith
    rw [← arc_image hb (sub_pos.mpr hr') (sub_lt_self _ hr)] at h'
    obtain ⟨t, _, ht⟩ := h'
    have he : θ = ang r (-Real.exp (π*t/b)) := by
      rw [← arc_flip, ht, neg_neg]
    rw [he]
    obtain ⟨hc, hv⟩ := chart_lower hb hr hr' x t
    refine ⟨hc, ?_⟩
    rw [hv]
    simp [pt, strip, Complex.mul_im, hb.le]

lemma radial {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hr' : r < 1) (x : ℝ)
    {F : ℂ → ℂ} (hf : ContinuousOn F (strip b)) (θ : ℝ)
    (hθ : θ ∈ Ioo (-π) (cut r) ∨ θ ∈ Ioo (cut r) π) :
    Tendsto (fun ρ : ℝ => F (chart b r x (ρ * circ θ))) (𝓝[<] 1)
      (𝓝 (F (chart b r x (circ θ)))) := by
  obtain ⟨hc, hs⟩ := chart_arc_data hb hr hr' x θ hθ
  have hρ : Tendsto (fun ρ : ℝ => (ρ : ℂ) * circ θ) (𝓝[<] 1) (𝓝 (circ θ)) := by
    have h : Continuous (fun ρ : ℝ => (ρ : ℂ) * circ θ) := by fun_prop
    simpa only [Complex.ofReal_one, one_mul] using
      (h.continuousWithinAt (s := Iio 1) (x := 1)).tendsto
  refine (hf _ hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hc.tendsto.comp hρ, ?_⟩)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))] with ρ hρ₁ hρ₀
  have hm : (ρ : ℂ) * circ θ ∈ ball (0:ℂ) 1 := by
    rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show 0 < ρ from hρ₀), circ, Complex.norm_exp]
    simpa only [Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, zero_mul, sub_zero,
      Real.exp_zero, mul_one] using (show ρ < 1 from hρ₁)
  have hm' := chart_inside hb hr hr' x hm
  exact ⟨hm'.1.le, hm'.2.le⟩

lemma loss_nonneg {L : ℝ} (hL : 0 ≤ L) (n : ℕ) {w : ℂ} (h : ‖w‖ ≤ Real.exp L) :
    0 ≤ loss L n w := by
  have hn : -(n : ℝ) ≤ L := (neg_nonpos.mpr (Nat.cast_nonneg _)).trans hL
  have hp : 0 < max (Real.exp (-(n : ℝ))) ‖w‖ :=
    lt_of_lt_of_le (exp_pos _) (le_max_left _ _)
  exact sub_nonneg.mpr ((Real.log_le_log hp (max_le (Real.exp_le_exp.mpr hn) h)).trans_eq
    (Real.log_exp L))

lemma loss_upper (L : ℝ) (n : ℕ) (w : ℂ) : loss L n w ≤ L + n := by
  have h := Real.log_le_log (Real.exp_pos (-(n : ℝ)))
    (le_max_left (Real.exp (-(n : ℝ))) ‖w‖)
  rw [Real.log_exp] at h
  exact (sub_le_sub_left h L).trans_eq (sub_neg_eq_add _ _)

lemma loss_cont (L : ℝ) (n : ℕ) : Continuous (loss L n) := by
  refine continuous_const.sub ((continuous_const.max continuous_norm).log ?_)
  intro w
  exact (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).ne'

lemma loss_int (p : ℝ → ℝ) (f : ℝ → ℂ) (L : ℝ) (n : ℕ) (hL : 0 ≤ L)
    (hp : Integrable p) (hf : Continuous f) (hmax : ∀ t, ‖f t‖ ≤ Real.exp L) :
    Integrable (fun t => p t * loss L n (f t)) := by
  refine hp.mul_bdd (c := L + n) ((loss_cont L n).comp hf).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t =>
    (Real.norm_of_nonneg (loss_nonneg hL n (hmax t))).trans_le (loss_upper L n (f t))

private lemma loss_ae_ne (p : ℝ → ℝ) (f : ℝ → ℂ) (L D : ℝ)
    (hL : 0 ≤ L) (hp : Integrable p) (hp' : ∀ t, 0 < p t)
    (hf : Continuous f) (hmax : ∀ t, ‖f t‖ ≤ Real.exp L)
    (hb : ∀ n : ℕ, (∫ t : ℝ, p t * loss L n (f t)) ≤ D) :
    ∀ᵐ t : ℝ, f t ≠ 0 := by
  let Z := {t : ℝ | f t = 0}
  have hZ : MeasurableSet Z := (isClosed_eq hf continuous_const).measurableSet
  have hi := hp.indicator hZ
  have hz : 0 ≤ Z.indicator p := Set.indicator_nonneg (fun t _ => (hp' t).le)
  have hzero : (∫ t : ℝ, Z.indicator p t) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hz)
    by_contra! hpos
    obtain ⟨n, hn⟩ := exists_nat_gt (D / (∫ t : ℝ, Z.indicator p t))
    apply not_le.mpr ((div_lt_iff₀ hpos).mp hn)
    rw [← integral_const_mul]
    refine le_trans (integral_mono (hi.const_mul (n : ℝ))
      (loss_int p f L n hL hp hf hmax) ?_) (hb n)
    intro t
    dsimp only
    by_cases ht : t ∈ Z
    · rw [Set.indicator_of_mem ht, loss, show f t = 0 from ht, norm_zero,
        max_eq_left (Real.exp_pos _).le, Real.log_exp, sub_neg_eq_add, mul_comm (n : ℝ)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hL) (hp' t).le
    · rw [Set.indicator_of_notMem ht, mul_zero]
      exact mul_nonneg (hp' t).le (loss_nonneg hL n (hmax t))
  filter_upwards [(integral_eq_zero_iff_of_nonneg hz hi).mp hzero] with t ht
  intro he
  rw [Set.indicator_of_mem (show t ∈ Z from he)] at ht
  exact (hp' t).ne' ht

lemma loss_limit (p : ℝ → ℝ) (f : ℝ → ℂ) (L D : ℝ) (hL : 0 ≤ L)
    (hp : Integrable p) (hp' : ∀ t, 0 < p t) (hf : Continuous f)
    (hmax : ∀ t, ‖f t‖ ≤ Real.exp L)
    (hb : ∀ n : ℕ, (∫ t : ℝ, p t * loss L n (f t)) ≤ D) :
    volume {t : ℝ | f t = 0} = 0 ∧ Integrable (fun t => p t * Real.log ‖f t‖) ∧
    Tendsto (fun n : ℕ => ∫ t : ℝ, p t * loss L n (f t)) atTop
      (𝓝 (L * (∫ t : ℝ, p t) - ∫ t : ℝ, p t * Real.log ‖f t‖)) := by
  have hae := loss_ae_ne p f L D hL hp hp' hf hmax hb
  let G := fun (n : ℕ) (t : ℝ) => p t * loss L n (f t)
  let H := fun t : ℝ => L * p t - p t * Real.log ‖f t‖
  have hi (n : ℕ) : Integrable (G n) := loss_int p f L n hL hp hf hmax
  have hnn (n : ℕ) (t : ℝ) : 0 ≤ G n t := mul_nonneg (hp' t).le (loss_nonneg hL n (hmax t))
  have hlim : ∀ᵐ t : ℝ, Tendsto (fun n => G n t) atTop (𝓝 (H t)) := by
    filter_upwards [hae] with t ht
    apply EventuallyEq.tendsto
    have hn : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    filter_upwards [hn.eventually (gt_mem_nhds (norm_pos_iff.mpr ht))] with n h
    dsimp only [G, H, loss]
    rw [max_eq_right (le_of_lt h), mul_sub, mul_comm _ L]
  have hI : Integrable H := by
    refine integrable_of_tendsto hlim (fun n => (hi n).1) ?_
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal D) ENNReal.ofReal_ne_top
      (liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall ?_)))
    intro n
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
    simp_rw [Real.norm_of_nonneg (hnn n _)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hlog : Integrable (fun t => p t * Real.log ‖f t‖) := by
    refine ((hp.const_mul L).sub hI).congr (Eventually.of_forall fun t => ?_)
    exact sub_sub_cancel _ _
  refine ⟨by simpa only [ne_eq, not_not] using ae_iff.mp hae, hlog, ?_⟩
  rw [← integral_const_mul, ← integral_sub (hp.const_mul L) hlog]
  refine tendsto_integral_of_dominated_convergence H (fun n => (hi n).1) hI ?_ hlim
  intro n
  filter_upwards [hae] with t ht
  rw [Real.norm_of_nonneg (hnn n t)]
  dsimp only [H, G, loss]
  rw [mul_comm L, ← mul_sub]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (Real.log_le_log (norm_pos_iff.mpr ht) (le_max_right _ _)) L) (hp' t).le

lemma end_loss (p q : ℝ → ℝ) (f g : ℝ → ℂ) (L y : ℝ) (hL : 0 ≤ L)
    (hp : Integrable p) (hq : Integrable q) (hp' : ∀ t, 0 < p t) (hq' : ∀ t, 0 < q t)
    (hsum : (∫ t : ℝ, p t) + (∫ t : ℝ, q t) = 1) (hf : Continuous f) (hg : Continuous g)
    (hf' : ∀ t, ‖f t‖ ≤ Real.exp L) (hg' : ∀ t, ‖g t‖ ≤ Real.exp L)
    (hbound : ∀ n : ℕ, (∫ t : ℝ, p t * loss L n (f t)) +
      (∫ t : ℝ, q t * loss L n (g t)) ≤ L - y) :
    volume {t : ℝ | f t = 0} = 0 ∧ volume {t : ℝ | g t = 0} = 0 ∧
    Integrable (fun t => p t * Real.log ‖f t‖) ∧
    Integrable (fun t => q t * Real.log ‖g t‖) ∧
    y ≤ (∫ t : ℝ, p t * Real.log ‖f t‖) + ∫ t : ℝ, q t * Real.log ‖g t‖ := by
  have hpn (n : ℕ) : 0 ≤ ∫ t : ℝ, p t * loss L n (f t) :=
    integral_nonneg fun t => mul_nonneg (hp' t).le (loss_nonneg hL n (hf' t))
  have hqn (n : ℕ) : 0 ≤ ∫ t : ℝ, q t * loss L n (g t) :=
    integral_nonneg fun t => mul_nonneg (hq' t).le (loss_nonneg hL n (hg' t))
  obtain ⟨hpf,hif,htf⟩ := loss_limit p f L (L-y) hL hp hp' hf hf'
    (fun n => (le_add_of_nonneg_right (hqn n)).trans (hbound n))
  obtain ⟨hqg,hig,htg⟩ := loss_limit q g L (L-y) hL hq hq' hg hg'
    (fun n => (le_add_of_nonneg_left (hpn n)).trans (hbound n))
  refine ⟨hpf,hqg,hif,hig,?_⟩
  have hlim := le_of_tendsto (htf.add htg) (Eventually.of_forall hbound)
  linarith only [hlim, congrArg (fun t : ℝ => L * t) hsum]

lemma interval_split {r : ℝ} (hr : 0 < r) (hr' : r < 1) (f : ℝ → ℝ)
    (hi : IntegrableOn f (Ioo (-π) π)) :
    (∫ θ in Ioo (-π) π, f θ) =
      (∫ θ in Ioo (-π) (cut r), f θ) + (∫ θ in Ioo (cut r) π, f θ) := by
  have hl : -π ≤ cut r := by
    unfold cut
    linarith [mul_pos Real.pi_pos (sub_pos.mpr hr')]
  have hu : cut r ≤ π := sub_le_self _ (by positivity)
  have h₁ : IntervalIntegrable f volume (-π) (cut r) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hl).mpr
      (hi.mono_set (Ioo_subset_Ioo le_rfl hu))
  have h₂ : IntervalIntegrable f volume (cut r) π :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hu).mpr
      (hi.mono_set (Ioo_subset_Ioo hl le_rfl))
  simpa only [intervalIntegral.integral_of_le (hl.trans hu), intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_of_le hu, integral_Ioc_eq_integral_Ioo] using
    (intervalIntegral.integral_add_adjacent_intervals h₁ h₂).symm

lemma flip_interval (r : ℝ) (f : ℝ → ℝ) :
    (∫ θ in Ioo (cut r) π, f θ) = ∫ θ in Ioo (-π) (cut (1-r)), f (-θ) := by
  have he : cut (1-r) = -cut r := by unfold cut; ring
  rw [he, ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
    ← integral_neg_eq_self _ volume]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  have hh : -θ ∈ Ioo (cut r) π ↔ θ ∈ Ioo (-π) (-cut r) := by
    simp only [mem_Ioo, lt_neg, neg_lt, and_comm]
  simp only [Set.indicator, hh]

private lemma radial_inside {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (θ : ℝ) :
    (ρ : ℂ) * circ θ ∈ ball (0:ℂ) 1 := by
  rw [mem_ball, dist_zero_right, norm_mul, circ, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hρ.le]
  exact hρ'

lemma disk_int {G : ℂ → ℂ} (hg : DifferentiableOn ℂ G (ball (0:ℂ) 1))
    (L : ℝ) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (a d : ℝ) :
    IntegrableOn (fun θ => loss L n (G (ρ * circ θ))) (Ioo a d) := by
  have hz : Continuous (fun θ : ℝ => (ρ : ℂ) * circ θ) := by
    unfold circ
    fun_prop
  have h := (loss_cont L n).comp (hg.continuousOn.comp_continuous hz (radial_inside hρ hρ'))
  exact h.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma disk_dct {G : ℂ → ℂ} (hg : DifferentiableOn ℂ G (ball (0:ℂ) 1)) {L : ℝ}
    (hL : 0 ≤ L) (hM : ∀ z ∈ ball (0:ℂ) 1, ‖G z‖ ≤ Real.exp L) (n : ℕ) (a d : ℝ)
    (hlim : ∀ θ ∈ Ioo a d,
      Tendsto (fun ρ : ℝ => G (ρ * circ θ)) (𝓝[<] 1) (𝓝 (G (circ θ)))) :
    Tendsto (fun ρ : ℝ => ∫ θ in Ioo a d, loss L n (G (ρ * circ θ))) (𝓝[<] 1)
      (𝓝 (∫ θ in Ioo a d, loss L n (G (circ θ)))) := by
  refine tendsto_integral_filter_of_norm_le_const
    (F := fun ρ : ℝ => fun θ => loss L n (G (ρ * circ θ)))
    (f := fun θ => loss L n (G (circ θ))) ?_ ⟨L + n, ?_⟩ ?_
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with ρ hρ
    exact (disk_int hg L n hρ.1 hρ.2 a d).1
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with ρ hρ
    refine Eventually.of_forall fun θ => ?_
    exact (Real.norm_of_nonneg (loss_nonneg hL n (hM _ (radial_inside hρ.1 hρ.2 θ)))).trans_le
      (loss_upper L n _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact ((loss_cont L n).tendsto _).comp (hlim θ hθ)

private lemma disk_lower {H : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (ha : AnalyticOnNhd ℂ H (closedBall (0:ℂ) |ρ|)) (hn : H 0 ≠ 0) :
    Real.log ‖H 0‖ ≤ circleAverage (fun z => Real.log ‖H z‖) 0 ρ := by
  rw [ha.circleAverage_log_norm hn]
  apply le_add_of_nonneg_left
  refine finsum_nonneg fun u => ?_
  by_cases hu : u ∈ closedBall (0:ℂ) |ρ|
  · have hd : (0 : ℤ) ≤ MeromorphicOn.divisor H (closedBall (0:ℂ) |ρ|) u :=
      MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha u
    refine mul_nonneg (by exact_mod_cast hd) ?_
    by_cases hu0 : u = 0
    · simp [hu0]
    have hp : 0 < ‖(0:ℂ) - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hu0))
    rw [← div_eq_mul_inv]
    apply Real.log_nonneg
    rw [le_div_iff₀ hp, one_mul]
    simpa only [mem_closedBall, dist_eq_norm', abs_of_pos hρ] using hu
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu, Int.cast_zero, zero_mul]

private lemma disk_scale (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    Real.log ‖(Real.exp n : ℂ) * z‖ = n + Real.log ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hz), Real.log_exp]

private lemma disk_shift (f : ℂ → ℝ) (ρ : ℝ) :
    circleAverage f 0 ρ = (2*π)⁻¹ * ∫ θ in Ioo (-π) π, f (ρ * circ θ) := by
  rw [circleAverage_eq_integral_add (-π),
    intervalIntegral.integral_comp_add_right (fun θ => f (circleMap 0 ρ θ)),
    zero_add, show (2:ℝ)*π + -π = π by ring,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
    integral_Ioc_eq_integral_Ioo, smul_eq_mul]
  simp only [circleMap, circ, zero_add]

lemma disk_jensen {G : ℂ → ℂ} (hg : DifferentiableOn ℂ G (ball (0:ℂ) 1)) (h0 : G 0 ≠ 0)
    (L : ℝ) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    (∫ θ in Ioo (-π) π, loss L n (G (ρ * circ θ))) ≤ 2*π*(L - Real.log ‖G 0‖) := by
  let H : ℂ → ℂ := fun z => (Real.exp n : ℂ) * G z
  have hs : closedBall (0:ℂ) |ρ| ⊆ ball (0:ℂ) 1 :=
    closedBall_subset_ball (by rwa [abs_of_pos hρ])
  have hd : DifferentiableOn ℂ H (ball (0:ℂ) 1) := hg.const_mul _
  have ha := (hd.analyticOnNhd isOpen_ball).mono hs
  have hn : H 0 ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') h0
  have hlow := disk_lower hρ ha hn
  rw [show Real.log ‖H 0‖ = (n : ℝ) + Real.log ‖G 0‖ from disk_scale n h0] at hlow
  have hi : CircleIntegrable (fun z => Real.log ‖H z‖) 0 ρ :=
    (ha.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hj : CircleIntegrable (fun z => loss L n (G z)) 0 ρ :=
    ((loss_cont L n).comp_continuousOn
      (hg.continuousOn.mono (sphere_subset_closedBall.trans hs))).circleIntegrable'
  have hu : circleAverage (fun z => Real.log ‖H z‖) 0 ρ +
      circleAverage (fun z => loss L n (G z)) 0 ρ ≤ L + n := by
    rw [← circleAverage_add hi hj]
    refine circleAverage_mono_on_of_le_circle (hi.add hj) fun z _ => ?_
    change Real.log ‖(Real.exp n : ℂ) * G z‖ + loss L n (G z) ≤ L + n
    by_cases hz : G z = 0
    · rw [hz, mul_zero, norm_zero, Real.log_zero, zero_add]
      exact loss_upper L n 0
    rw [disk_scale n hz, loss]
    have h := Real.log_le_log (norm_pos_iff.mpr hz)
      (le_max_right (Real.exp (-(n:ℝ))) ‖G z‖)
    linarith
  have hj' : circleAverage (fun z => loss L n (G z)) 0 ρ ≤ L - Real.log ‖G 0‖ := by
    linarith
  rw [disk_shift, inv_mul_le_iff₀ Real.two_pi_pos] at hj'
  exact hj'

lemma boundary_est {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hr' : r < 1) (x : ℝ)
    {F : ℂ → ℂ} (hf : ContinuousOn F (strip b)) (hd : DifferentiableOn ℂ F (innerStrip b))
    {L : ℝ} (hL : 0 ≤ L) (hm : ∀ z ∈ strip b, ‖F z‖ ≤ Real.exp L)
    (h0 : F (pt x 0 (r*b)) ≠ 0) (n : ℕ) :
    (∫ t : ℝ, kern b r t * loss L n (F (pt x t 0))) +
      (∫ t : ℝ, kern b (1-r) t * loss L n (F (pt x t b))) ≤
      L - Real.log ‖F (pt x 0 (r*b))‖ := by
  let G := F ∘ chart b r x
  have hi : MapsTo (chart b r x) (ball (0:ℂ) 1) (innerStrip b) :=
    fun _ hz => chart_inside hb hr hr' x hz
  have hg : DifferentiableOn ℂ G (ball (0:ℂ) 1) := hd.comp (chart_diff hb hr hr' x) hi
  have hM (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : ‖G z‖ ≤ Real.exp L :=
    hm _ ⟨(hi hz).1.le, (hi hz).2.le⟩
  have hzero : G 0 = F (pt x 0 (r*b)) := congrArg F (chart_zero hb hr hr' x)
  have ha := disk_dct hg hL hM n (-π) (cut r)
    (fun θ hθ => radial hb hr hr' x hf θ (Or.inl hθ))
  have hbnd := disk_dct hg hL hM n (cut r) π
    (fun θ hθ => radial hb hr hr' x hf θ (Or.inr hθ))
  have bound : (∫ θ in Ioo (-π) (cut r), loss L n (G (circ θ))) +
      (∫ θ in Ioo (cut r) π, loss L n (G (circ θ))) ≤ 2*π*(L - Real.log ‖G 0‖) := by
    refine le_of_tendsto (ha.add hbnd) ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with ρ hρ
    have h := disk_jensen hg (by rw [hzero]; exact h0) L n hρ.1 hρ.2
    rw [interval_split hr hr' _ (disk_int hg L n hρ.1 hρ.2 _ _)] at h
    exact h
  have hq : 0 < 1-r := by linarith
  have hq' : 1-r < 1 := by linarith
  have ht (t : ℝ) : G (circ (arc b r t)) = F (pt x t 0) :=
    congrArg F (chart_upper hb hr hr' x t).2
  have hu (t : ℝ) : G (circ (-arc b (1-r) t)) = F (pt x t b) := by
    rw [arc_flip]
    exact congrArg F (chart_lower hb hr hr' x t).2
  rw [arc_change hb hr hr', flip_interval, arc_change hb hq hq', hzero] at bound
  simp only [ht, hu, ← mul_add] at bound
  exact le_of_mul_le_mul_left bound (by positivity : (0:ℝ) < 2*π)

lemma pt_strip {b : ℝ} (x t y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ b) :
    pt x t y ∈ strip b := by
  simpa [strip, pt, Complex.mul_im] using And.intro hy' hy

lemma line_cont {b : ℝ} {F : ℂ → ℂ} (hf : ContinuousOn F (strip b))
    (x y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ b) : Continuous (fun t => F (pt x t y)) := by
  have hc : Continuous (fun t => pt x t y) := by
    unfold pt
    fun_prop
  exact hf.comp_continuous hc (fun t => pt_strip x t y hy hy')

end StripLog
end
open StripLog

theorem Conjectures.Goldbach.FixedEvenStripTwoBoundaryLogarithms : (by
  classical
  exact ∀ (b r x : ℝ) (F : ℂ → ℂ), 0 < b → 0 < r → r < 1 →
    let S := {z : ℂ | -b ≤ z.im ∧ z.im ≤ 0}
    let T := {z : ℂ | -b < z.im ∧ z.im < 0}
    ContinuousOn F S → DifferentiableOn ℂ F T →
    (∃ M : ℝ, ∀ z ∈ S, ‖F z‖ ≤ M) →
    let z := fun t y : ℝ => ((x+t : ℝ) : ℂ) - Complex.I * y
    F (z 0 (r*b)) ≠ 0 →
    let P := fun q t : ℝ => Real.sin (Real.pi*q) /
      (2*b*(Real.cosh (Real.pi*t/b) - Real.cos (Real.pi*q)))
    let A := fun t : ℝ => P r t * Real.log ‖F (z t 0)‖
    let B := fun t : ℝ => P (1-r) t * Real.log ‖F (z t b)‖
    MeasureTheory.Integrable (P r) ∧ MeasureTheory.Integrable (P (1-r)) ∧
    (∫ t : ℝ, P r t) = 1-r ∧ (∫ t : ℝ, P (1-r) t) = r ∧
    MeasureTheory.volume {t : ℝ | F (z t 0) = 0} = 0 ∧
    MeasureTheory.volume {t : ℝ | F (z t b) = 0} = 0 ∧
    MeasureTheory.Integrable A ∧ MeasureTheory.Integrable B ∧
    Real.log ‖F (z 0 (r*b))‖ ≤ (∫ t : ℝ, A t) + (∫ t : ℝ, B t)) := by
  classical
  intro b r x F hb hr hr' S T hf hd hM z h0 P A B
  obtain ⟨M, hm⟩ := hM
  let L := max 0 M
  have hL : 0 ≤ L := le_max_left _ _
  have hexp : ∀ w ∈ strip b, ‖F w‖ ≤ Real.exp L := by
    intro w hw
    exact (hm w hw).trans ((le_max_right 0 M).trans (by linarith [Real.add_one_le_exp L]))
  have hq : 0 < 1-r := by linarith
  have hq' : 1-r < 1 := by linarith
  obtain ⟨hp, hpm⟩ := kern_mass hb hr hr'
  obtain ⟨hk, hkm⟩ := kern_mass hb hq hq'
  have hsum : (∫ t : ℝ, kern b r t) + (∫ t : ℝ, kern b (1-r) t) = 1 := by
    rw [hpm, hkm]
    ring
  refine ⟨hp, hk, hpm, hkm.trans (by ring), ?_⟩
  exact end_loss (kern b r) (kern b (1-r)) (fun t => F (pt x t 0)) (fun t => F (pt x t b))
    L (Real.log ‖F (pt x 0 (r*b))‖) hL hp hk (kern_pos hb hr hr') (kern_pos hb hq hq') hsum
    (line_cont hf x 0 le_rfl hb.le) (line_cont hf x b hb.le le_rfl)
    (fun t => hexp _ (pt_strip x t 0 le_rfl hb.le)) (fun t => hexp _ (pt_strip x t b hb.le le_rfl))
    (boundary_est hb hr hr' x hf hd hL hexp h0)

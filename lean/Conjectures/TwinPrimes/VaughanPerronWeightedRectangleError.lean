import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.LinearCombination

/- The contour estimates follow KcTargetCor28Bilinear.Perron and the scalar
   Perron estimates of Taskcec2d8d81f75593ed1335124, adapted in part from
   calr3/ternary-goldbach, copyright 2026 Charlie Reams, Apache-2.0.
   The half-integer specialization is from the verified TwinPrimes module
   VaughanPerronHalfIntegerBound in CGandGameEngineLearner/goldbach-proofs. -/


namespace TwinWeightedRectangleAux

section
open Complex Set MeasureTheory
open scoped BigOperators Interval
noncomputable def rectBoundaryIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
 (∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + d * I)) +
  I * (∫ y : ℝ in c..d, f (b + y * I)) - I * (∫ y : ℝ in c..d, f (a + y * I))
lemma integral_div_affine (u v : ℂ) (a b : ℝ)
  (hpath : ∀ t ∈ [[a, b]], (t : ℂ) * v + u ∈ slitPlane) :
  (∫ t : ℝ in a..b, v / ((t : ℂ) * v + u)) =
   log ((b : ℂ) * v + u) - log ((a : ℂ) * v + u) := by
 have hint : IntervalIntegrable (fun t : ℝ => v / ((t : ℂ) * v + u)) volume a b :=
  (continuousOn_const.div (by fun_prop) fun t ht => slitPlane_ne_zero (hpath t ht)).intervalIntegrable
 refine intervalIntegral.integral_eq_sub_of_hasDerivAt
  (f := fun s : ℝ => log ((s : ℂ) * v + u)) (fun t ht => ?_) hint
 have hreal : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
  have hf : (ofRealCLM : ℝ → ℂ) = (fun s : ℝ => (s : ℂ)) := rfl
  simpa only [hf, ofRealCLM_apply, ofReal_one] using (ofRealCLM.hasDerivAt (x := t))
 have haff : HasDerivAt (fun s : ℝ => (s : ℂ) * v + u) v t := by
  simpa only [one_mul] using (hreal.mul_const v).add_const u
 simpa only [Function.comp_def, smul_eq_mul, div_eq_mul_inv] using
  (hasDerivAt_log (hpath t ht)).scomp t haff
lemma horizontal_inv (p : ℂ) (a b y : ℝ) (hy : y ≠ p.im) :
  (∫ x : ℝ in a..b, ((x : ℂ) + y * I - p)⁻¹) =
   log ((b : ℂ) + y * I - p) - log ((a : ℂ) + y * I - p) := by
 have hs (t : ℝ) : (t : ℂ) * 1 + ((y : ℂ) * I - p) ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  right
  simpa [add_im, sub_im, mul_im] using sub_ne_zero.mpr hy
 simpa only [mul_one, one_div, add_sub_assoc] using
  integral_div_affine ((y : ℂ) * I - p) 1 a b (fun t _ => hs t)
lemma vertical_inv_right (p : ℂ) (x a b : ℝ) (hx : p.re < x) :
  I * (∫ y : ℝ in a..b, ((x : ℂ) + y * I - p)⁻¹) =
   log ((x : ℂ) + b * I - p) - log ((x : ℂ) + a * I - p) := by
 have hs (t : ℝ) : (t : ℂ) * I + ((x : ℂ) - p) ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  left
  simpa [add_re, sub_re, mul_re] using sub_pos.mpr hx
 rw [← intervalIntegral.integral_const_mul]
 simpa only [div_eq_mul_inv, ← add_sub_assoc, add_comm ((x : ℂ))] using
  integral_div_affine ((x : ℂ) - p) I a b (fun t _ => hs t)
lemma vertical_inv_left (p : ℂ) (x a b : ℝ) (hx : x < p.re) :
  I * (∫ y : ℝ in a..b, ((x : ℂ) + y * I - p)⁻¹) =
   log (-((x : ℂ) + b * I - p)) - log (-((x : ℂ) + a * I - p)) := by
 have harg (t : ℝ) : (t : ℂ) * (-I) + (p - (x : ℂ)) = -((x : ℂ) + t * I - p) := by ring
 have hs (t : ℝ) : (t : ℂ) * (-I) + (p - (x : ℂ)) ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  left
  simpa [add_re, sub_re, mul_re, neg_re, neg_im] using sub_pos.mpr hx
 rw [← intervalIntegral.integral_const_mul]
 have h := integral_div_affine (p - (x : ℂ)) (-I) a b (fun t _ => hs t)
 simp only [harg] at h
 simpa only [div_eq_mul_inv, inv_neg, neg_mul, mul_neg, neg_neg] using h
lemma log_sub_log_neg_pos {z : ℂ} (hz : 0 < z.im) :
  log z - log (-z) = (Real.pi : ℂ) * I := by
 apply Complex.ext
 ·simp [sub_re, log_re, mul_re]
 ·simp [sub_im, log_im, mul_im, arg_neg_eq_arg_sub_pi_of_im_pos hz]
lemma log_sub_log_neg_neg {z : ℂ} (hz : z.im < 0) :
  log z - log (-z) = -(Real.pi : ℂ) * I := by
 apply Complex.ext
 ·simp [sub_re, log_re, mul_re, neg_re]
 ·simp [sub_im, log_im, mul_im, arg_neg_eq_arg_add_pi_of_im_neg hz]
theorem rectBoundaryIntegral_inv_sub {a b c d : ℝ} {p : ℂ}
  (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d) :
  rectBoundaryIntegral (fun z => (z - p)⁻¹) a b c d = 2 * (Real.pi : ℂ) * I := by
 have htop : 0 < ((a : ℂ) + d * I - p).im := by
  simpa [add_im, sub_im, mul_im] using sub_pos.mpr hd
 have hbot : ((a : ℂ) + c * I - p).im < 0 := by
  simpa [add_im, sub_im, mul_im] using sub_neg.mpr hc
 unfold rectBoundaryIntegral
 rw [horizontal_inv p a b c hc.ne, horizontal_inv p a b d hd.ne',
  vertical_inv_right p b c d hb, vertical_inv_left p a c d ha]
 calc
  _ = (log ((a : ℂ) + d * I - p) - log (-((a : ℂ) + d * I - p))) -
    (log ((a : ℂ) + c * I - p) - log (-((a : ℂ) + c * I - p))) := by ring
  _ = _ := by rw [log_sub_log_neg_pos htop, log_sub_log_neg_neg hbot]; ring
end

section
open Complex Set MeasureTheory intervalIntegral
open scoped Real Interval
noncomputable def rectInt (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I))
theorem rectInt_inv_sub {z w ρ : ℂ} (h1 : z.re < ρ.re) (h2 : ρ.re < w.re) (h3 : z.im < ρ.im)
    (h4 : ρ.im < w.im) : rectInt (fun s => (s - ρ)⁻¹) z w = 2 * π * I :=
  rectBoundaryIntegral_inv_sub h1 h2 h3 h4
theorem mem_rect_boundary_ne {z w ρ : ℂ} (h1 : z.re < ρ.re) (h2 : ρ.re < w.re) (h3 : z.im < ρ.im)
    (h4 : ρ.im < w.im) :
    (∀ x : ℝ, (x : ℂ) + z.im * I ≠ ρ) ∧ (∀ x : ℝ, (x : ℂ) + w.im * I ≠ ρ) ∧
      (∀ y : ℝ, (w.re : ℂ) + y * I ≠ ρ) ∧ (∀ y : ℝ, (z.re : ℂ) + y * I ≠ ρ) := by
  refine ⟨fun x h => ?_, fun x h => ?_, fun y h => ?_, fun y h => ?_⟩
  · have := congrArg Complex.im h; simp at this; linarith
  · have := congrArg Complex.im h; simp at this; linarith
  · have := congrArg Complex.re h; simp at this; linarith
  · have := congrArg Complex.re h; simp at this; linarith
theorem rectInt_const_mul (c : ℂ) (f : ℂ → ℂ) (z w : ℂ) :
    rectInt (fun s => c * f s) z w = c * rectInt f z w := by
  unfold rectInt
  simp only [intervalIntegral.integral_const_mul, smul_eq_mul]
  ring
theorem rectInt_add_of_integrable {f g : ℂ → ℂ} {z w : ℂ}
    (hf1 : IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) volume z.re w.re)
    (hf2 : IntervalIntegrable (fun x : ℝ => f (x + w.im * I)) volume z.re w.re)
    (hf3 : IntervalIntegrable (fun y : ℝ => f (w.re + y * I)) volume z.im w.im)
    (hf4 : IntervalIntegrable (fun y : ℝ => f (z.re + y * I)) volume z.im w.im)
    (hg1 : IntervalIntegrable (fun x : ℝ => g (x + z.im * I)) volume z.re w.re)
    (hg2 : IntervalIntegrable (fun x : ℝ => g (x + w.im * I)) volume z.re w.re)
    (hg3 : IntervalIntegrable (fun y : ℝ => g (w.re + y * I)) volume z.im w.im)
    (hg4 : IntervalIntegrable (fun y : ℝ => g (z.re + y * I)) volume z.im w.im) :
    rectInt (fun s => f s + g s) z w = rectInt f z w + rectInt g z w := by
  unfold rectInt
  rw [integral_add hf1 hg1, integral_add hf2 hg2, integral_add hf3 hg3, integral_add hf4 hg4]
  simp only [smul_eq_mul]
  ring
theorem rectInt_congr {f g : ℂ → ℂ} {z w : ℂ}
    (h1 : ∀ x : ℝ, f (x + z.im * I) = g (x + z.im * I)) (h2 : ∀ x : ℝ, f (x + w.im * I) = g (x + w.im * I))
    (h3 : ∀ y : ℝ, f (w.re + y * I) = g (w.re + y * I)) (h4 : ∀ y : ℝ, f (z.re + y * I) = g (z.re + y * I)) :
    rectInt f z w = rectInt g z w := by
  unfold rectInt
  simp only [h1, h2, h3, h4]
theorem rect_sides_integrable {f : ℂ → ℂ} {z w : ℂ}
    (hf : ContinuousOn f ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) :
    IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x : ℝ => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y : ℝ => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y : ℝ => f (z.re + y * I)) volume z.im w.im := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ContinuousOn.intervalIntegrable ?_ <;>
    refine hf.comp (by fun_prop) fun t ht => ?_ <;>
    simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add]
  · exact ⟨ht, left_mem_uIcc⟩
  · exact ⟨ht, right_mem_uIcc⟩
  · exact ⟨right_mem_uIcc, ht⟩
  · exact ⟨left_mem_uIcc, ht⟩
theorem rect_sides_integrable_inv {z w ρ : ℂ} (h1 : z.re < ρ.re) (h2 : ρ.re < w.re)
    (h3 : z.im < ρ.im) (h4 : ρ.im < w.im) :
    IntervalIntegrable (fun x : ℝ => ((x + z.im * I : ℂ) - ρ)⁻¹) volume z.re w.re ∧
    IntervalIntegrable (fun x : ℝ => ((x + w.im * I : ℂ) - ρ)⁻¹) volume z.re w.re ∧
    IntervalIntegrable (fun y : ℝ => ((w.re + y * I : ℂ) - ρ)⁻¹) volume z.im w.im ∧
    IntervalIntegrable (fun y : ℝ => ((z.re + y * I : ℂ) - ρ)⁻¹) volume z.im w.im := by
  obtain ⟨b1, b2, b3, b4⟩ := mem_rect_boundary_ne h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ContinuousOn.intervalIntegrable ?_ <;>
    refine ContinuousOn.inv₀ (by fun_prop) fun t _ => sub_ne_zero.2 ?_
  exacts [b1 t, b2 t, b3 t, b4 t]
theorem rectInt_mul_inv_sub {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {z w ρ : ℂ}
    (hsub : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U) (hg : DifferentiableOn ℂ g U)
    (h1 : z.re < ρ.re) (h2 : ρ.re < w.re) (h3 : z.im < ρ.im) (h4 : ρ.im < w.im) :
    rectInt (fun s => g s * (s - ρ)⁻¹) z w = 2 * π * I * g ρ := by
  set R := [[z.re, w.re]] ×ℂ [[z.im, w.im]] with hR
  have hρU : ρ ∈ U := hsub (mem_reProdIm.2 ⟨Set.mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩),
    Set.mem_uIcc.2 (Or.inl ⟨h3.le, h4.le⟩)⟩)
  have hgρ : DifferentiableAt ℂ g ρ := hg.differentiableAt (hU.mem_nhds hρU)
  have hdc : ContinuousOn (dslope g ρ) R := by
    intro s hs
    by_cases hsρ : s = ρ
    · subst hsρ; exact (continuousAt_dslope_same.2 hgρ).continuousWithinAt
    · have hgs : DifferentiableAt ℂ g s := hg.differentiableAt (hU.mem_nhds (hsub hs))
      exact ((differentiableAt_dslope_of_ne hsρ).2 hgs).continuousAt.continuousWithinAt
  have hdd : ∀ s ∈ Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im) \ {ρ},
      DifferentiableAt ℂ (dslope g ρ) s := by
    intro s hs
    have hsR : s ∈ R := ⟨Ioo_subset_Icc_self hs.1.1, Ioo_subset_Icc_self hs.1.2⟩
    have hgs : DifferentiableAt ℂ g s := hg.differentiableAt (hU.mem_nhds (hsub hsR))
    exact (differentiableAt_dslope_of_ne hs.2).2 hgs
  have h0 : rectInt (dslope g ρ) z w = 0 :=
    Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable (dslope g ρ)
      z w {ρ} (countable_singleton ρ) hdc hdd
  obtain ⟨b1, b2, b3, b4⟩ := mem_rect_boundary_ne h1 h2 h3 h4
  have hpt : ∀ s, s ≠ ρ → g s * (s - ρ)⁻¹ = dslope g ρ s + g ρ * (s - ρ)⁻¹ := by
    intro s hs
    rw [dslope_of_ne _ hs, slope_def_field]
    have : s - ρ ≠ 0 := sub_ne_zero.2 hs
    field_simp
    ring
  rw [rectInt_congr (g := fun s => dslope g ρ s + g ρ * (s - ρ)⁻¹)
    (fun x => hpt _ (b1 x)) (fun x => hpt _ (b2 x)) (fun y => hpt _ (b3 y)) (fun y => hpt _ (b4 y))]
  obtain ⟨d1, d2, d3, d4⟩ := rect_sides_integrable hdc
  obtain ⟨i1, i2, i3, i4⟩ := rect_sides_integrable_inv h1 h2 h3 h4
  rw [rectInt_add_of_integrable d1 d2 d3 d4 (i1.const_mul _) (i2.const_mul _) (i3.const_mul _)
    (i4.const_mul _), h0, zero_add, rectInt_const_mul, rectInt_inv_sub h1 h2 h3 h4]
  ring
end

section
open Complex MeasureTheory Set Filter
open scoped Real Interval Topology
noncomputable def expKernel (a : ℝ) (s : ℂ) : ℂ :=
  Complex.exp ((a : ℂ) * s) / s
noncomputable def verticalIntegral (a c T : ℝ) : ℂ :=
  ∫ t : ℝ in (-T)..T, expKernel a ((c : ℂ) + (t : ℂ) * I)
noncomputable def horizontalIntegral (a l r t : ℝ) : ℂ :=
  ∫ σ : ℝ in l..r, expKernel a ((σ : ℂ) + (t : ℂ) * I)
theorem norm_expKernel (a σ t : ℝ) :
    ‖expKernel a ((σ : ℂ) + (t : ℂ) * I)‖ =
      Real.exp (a * σ) / ‖(σ : ℂ) + (t : ℂ) * I‖ := by
  simp [expKernel, Complex.norm_exp]
theorem norm_expKernel_le_height (a σ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ‖expKernel a ((σ : ℂ) + (t : ℂ) * I)‖ ≤ Real.exp (a * σ) / |t| := by
  rw [norm_expKernel]
  apply div_le_div_of_nonneg_left (Real.exp_pos _).le (abs_pos.mpr ht)
  simpa using Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * I)
theorem integral_exp_div_height {a t : ℝ} (ha : a ≠ 0) (ht : t ≠ 0)
    (l r : ℝ) :
    (∫ σ : ℝ in l..r, Real.exp (a * σ) / |t|) =
      (Real.exp (a * r) - Real.exp (a * l)) / (a * |t|) := by
  have hd : ∀ σ ∈ uIcc l r,
      HasDerivAt (fun σ : ℝ => Real.exp (a * σ) / (a * |t|))
        (Real.exp (a * σ) / |t|) σ := by
    intro σ _
    convert (((hasDerivAt_id σ).const_mul a).exp.div_const (a * |t|)) using 1 <;>
      simp only [id_eq, mul_one]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const |t|).intervalIntegrable l r)]
  ring
theorem norm_horizontalIntegral_le_pos {a l r t : ℝ}
    (ha : 0 < a) (hlr : l ≤ r) (ht : t ≠ 0) :
    ‖horizontalIntegral a l r t‖ ≤ Real.exp (a * r) / (a * |t|) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hlr
    (Filter.Eventually.of_forall (fun σ _ => norm_expKernel_le_height a σ ht))
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const |t|).intervalIntegrable l r)
  rw [integral_exp_div_height ha.ne' ht] at h
  exact h.trans (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (a * l)])
    (mul_pos ha (abs_pos.mpr ht)).le)
theorem norm_horizontalIntegral_le_neg {a l r t : ℝ}
    (ha : a < 0) (hlr : l ≤ r) (ht : t ≠ 0) :
    ‖horizontalIntegral a l r t‖ ≤ Real.exp (a * l) / ((-a) * |t|) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hlr
    (Filter.Eventually.of_forall (fun σ _ => norm_expKernel_le_height a σ ht))
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const |t|).intervalIntegrable l r)
  rw [integral_exp_div_height ha.ne ht] at h
  have he : (Real.exp (a * r) - Real.exp (a * l)) / (a * |t|) =
      (Real.exp (a * l) - Real.exp (a * r)) / ((-a) * |t|) := by ring
  rw [he] at h
  exact h.trans (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (a * r)])
    (mul_pos (neg_pos.mpr ha) (abs_pos.mpr ht)).le)
theorem norm_verticalIntegral_le {a c T : ℝ} (hc : c ≠ 0) (hT : 0 ≤ T) :
    ‖verticalIntegral a c T‖ ≤ (2 * T) * (Real.exp (a * c) / |c|) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -T) (b := T) (C := Real.exp (a * c) / |c|)
    (f := fun t : ℝ => expKernel a ((c : ℂ) + (t : ℂ) * I)) (fun t _ => ?_)
  · have he : |T - -T| = 2 * T := by
      rw [abs_of_nonneg (by linarith : 0 ≤ T - -T)]
      ring
    simpa only [verticalIntegral, Real.norm_eq_abs, he, mul_comm] using h
  · rw [norm_expKernel]
    apply div_le_div_of_nonneg_left (Real.exp_pos _).le (abs_pos.mpr hc)
    simpa using Complex.abs_re_le_norm ((c : ℂ) + (t : ℂ) * I)
theorem rectangle_residue (a : ℝ) {l r T : ℝ}
    (hl : l < 0) (hr : 0 < r) (hT : 0 < T) :
    horizontalIntegral a l r (-T) - horizontalIntegral a l r T +
      I * verticalIntegral a r T - I * verticalIntegral a l T = 2 * π * I := by
  have hg : DifferentiableOn ℂ (fun s : ℂ => Complex.exp ((a : ℂ) * s)) univ := by
    exact (((differentiable_const (a : ℂ)).mul differentiable_id).cexp).differentiableOn
  have h := rectInt_mul_inv_sub isOpen_univ
    (z := (l : ℂ) + ((-T : ℝ) : ℂ) * I)
    (w := (r : ℂ) + (T : ℂ) * I) (ρ := 0) (subset_univ _) hg
    (by simpa using hl) (by simpa using hr)
    (by simpa using (neg_neg_of_pos hT)) (by simpa using hT)
  simpa [rectInt, expKernel, horizontalIntegral,
    verticalIntegral, div_eq_mul_inv, smul_eq_mul] using h
theorem rectangle_zero (a : ℝ) {l r T : ℝ}
    (hl : 0 < l) (hlr : l ≤ r) :
    horizontalIntegral a l r (-T) - horizontalIntegral a l r T +
      I * verticalIntegral a r T - I * verticalIntegral a l T = 0 := by
  let z : ℂ := (l : ℂ) + ((-T : ℝ) : ℂ) * I
  let w : ℂ := (r : ℂ) + (T : ℂ) * I
  have hg : DifferentiableOn ℂ (expKernel a) ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
    intro s hs
    have hre : l ≤ s.re := by
      have hs' := (mem_reProdIm.mp hs).1
      simpa [z, w, uIcc_of_le hlr] using (mem_Icc.mp (by
        simpa [z, w, uIcc_of_le hlr] using hs' : s.re ∈ Icc l r)).1
    have hs0 : s ≠ 0 := by
      intro he
      simp [he] at hre
      linarith
    exact ((((differentiable_const (a : ℂ)).mul differentiable_id).cexp.differentiableAt).div
      differentiableAt_id hs0).differentiableWithinAt
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (expKernel a) z w hg
  simpa [z, w, horizontalIntegral, verticalIntegral, smul_eq_mul] using h
theorem norm_vertical_sub_main_le_finite {a c T R : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hT : 0 < T) (hR : 1 ≤ R) :
    ‖verticalIntegral a c T - (2 * π : ℂ)‖ ≤
      (2 * T) * Real.exp ((-a) * R) + 2 * (Real.exp (a * c) / (a * T)) := by
  have hR0 : 0 < R := by linarith
  have hrect := rectangle_residue a (neg_neg_of_pos hR0) hc hT
  have he : I * (verticalIntegral a c T - (2 * π : ℂ)) =
      I * verticalIntegral a (-R) T - horizontalIntegral a (-R) c (-T) +
        horizontalIntegral a (-R) c T := by
    linear_combination hrect
  have hlr : -R ≤ c := by linarith
  have hb := norm_horizontalIntegral_le_pos ha hlr (neg_ne_zero.mpr hT.ne')
  have ht := norm_horizontalIntegral_le_pos ha hlr hT.ne'
  rw [abs_neg, abs_of_pos hT] at hb
  rw [abs_of_pos hT] at ht
  have hv := norm_verticalIntegral_le (a := a) (neg_ne_zero.mpr hR0.ne') hT.le
  rw [abs_neg, abs_of_pos hR0] at hv
  have hve : ‖verticalIntegral a (-R) T‖ ≤ (2 * T) * Real.exp ((-a) * R) := by
    calc
      _ ≤ (2 * T) * (Real.exp (a * -R) / R) := hv
      _ ≤ (2 * T) * Real.exp (a * -R) :=
        mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le hR) (by positivity)
      _ = _ := by congr 2; ring
  calc
    _ = ‖I * (verticalIntegral a c T - (2 * π : ℂ))‖ := by simp
    _ = ‖I * verticalIntegral a (-R) T - horizontalIntegral a (-R) c (-T) +
        horizontalIntegral a (-R) c T‖ := congrArg norm he
    _ ≤ ‖verticalIntegral a (-R) T‖ + ‖horizontalIntegral a (-R) c (-T)‖ +
        ‖horizontalIntegral a (-R) c T‖ := by
      calc
        _ ≤ ‖I * verticalIntegral a (-R) T - horizontalIntegral a (-R) c (-T)‖ +
            ‖horizontalIntegral a (-R) c T‖ := norm_add_le _ _
        _ ≤ (‖I * verticalIntegral a (-R) T‖ + ‖horizontalIntegral a (-R) c (-T)‖) +
            ‖horizontalIntegral a (-R) c T‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ = _ := by simp
    _ ≤ _ := by linarith
theorem norm_vertical_le_finite {a c T R : ℝ}
    (ha : a < 0) (hc : 0 < c) (hT : 0 < T) (hR : 1 ≤ R) (hcR : c ≤ R) :
    ‖verticalIntegral a c T‖ ≤
      (2 * T) * Real.exp (a * R) + 2 * (Real.exp (a * c) / ((-a) * T)) := by
  have hR0 : 0 < R := by linarith
  have hrect := rectangle_zero a hc hcR (T := T)
  have he : I * verticalIntegral a c T =
      horizontalIntegral a c R (-T) - horizontalIntegral a c R T +
        I * verticalIntegral a R T := by
    linear_combination -hrect
  have hb := norm_horizontalIntegral_le_neg ha hcR (neg_ne_zero.mpr hT.ne')
  have ht := norm_horizontalIntegral_le_neg ha hcR hT.ne'
  rw [abs_neg, abs_of_pos hT] at hb
  rw [abs_of_pos hT] at ht
  have hv := norm_verticalIntegral_le (a := a) hR0.ne' hT.le
  rw [abs_of_pos hR0] at hv
  have hve : ‖verticalIntegral a R T‖ ≤ (2 * T) * Real.exp (a * R) :=
    hv.trans (mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le hR) (by positivity))
  calc
    _ = ‖I * verticalIntegral a c T‖ := by simp
    _ = ‖horizontalIntegral a c R (-T) - horizontalIntegral a c R T +
        I * verticalIntegral a R T‖ := congrArg norm he
    _ ≤ ‖horizontalIntegral a c R (-T)‖ + ‖horizontalIntegral a c R T‖ +
        ‖verticalIntegral a R T‖ := by
      calc
        _ ≤ ‖horizontalIntegral a c R (-T) - horizontalIntegral a c R T‖ +
            ‖I * verticalIntegral a R T‖ := norm_add_le _ _
        _ ≤ (‖horizontalIntegral a c R (-T)‖ + ‖horizontalIntegral a c R T‖) +
            ‖I * verticalIntegral a R T‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ = _ := by simp
    _ ≤ _ := by linarith
theorem norm_vertical_sub_main_le {a c T : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hT : 0 < T) :
    ‖verticalIntegral a c T - (2 * π : ℂ)‖ ≤
      2 * (Real.exp (a * c) / (a * T)) := by
  have he : Tendsto (fun R : ℝ => Real.exp ((-a) * R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
  have hl : Tendsto (fun R : ℝ => (2 * T) * Real.exp ((-a) * R) +
      2 * (Real.exp (a * c) / (a * T))) atTop
      (𝓝 (2 * (Real.exp (a * c) / (a * T)))) := by
    simpa only [mul_zero, zero_add] using (he.const_mul (2 * T)).add_const
      (2 * (Real.exp (a * c) / (a * T)))
  exact ge_of_tendsto hl ((eventually_ge_atTop (1 : ℝ)).mono fun R hR =>
    norm_vertical_sub_main_le_finite ha hc hT hR)
theorem norm_vertical_le {a c T : ℝ}
    (ha : a < 0) (hc : 0 < c) (hT : 0 < T) :
    ‖verticalIntegral a c T‖ ≤ 2 * (Real.exp (a * c) / ((-a) * T)) := by
  have he : Tendsto (fun R : ℝ => Real.exp (a * R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)
  have hl : Tendsto (fun R : ℝ => (2 * T) * Real.exp (a * R) +
      2 * (Real.exp (a * c) / ((-a) * T))) atTop
      (𝓝 (2 * (Real.exp (a * c) / ((-a) * T)))) := by
    simpa only [mul_zero, zero_add] using (he.const_mul (2 * T)).add_const
      (2 * (Real.exp (a * c) / ((-a) * T)))
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop c] with R hR hcR
  exact norm_vertical_le_finite ha hc hT hR hcR
noncomputable def scalarPerron (c T y : ℝ) : ℂ :=
  (2 * (π : ℂ))⁻¹ *
    ∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
      ((c : ℂ) + (t : ℂ) * I)
theorem expKernel_log_eq {y : ℝ} (hy : 0 < y) (s : ℂ) :
    expKernel (Real.log y) s = (y : ℂ) ^ s / s := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    ← Complex.ofReal_log hy.le]
  rfl
theorem scalarPerron_eq_exp {y : ℝ} (hy : 0 < y) (c T : ℝ) :
    scalarPerron c T y = (2 * (π : ℂ))⁻¹ * verticalIntegral (Real.log y) c T := by
  simp only [scalarPerron, verticalIntegral, expKernel_log_eq hy]
theorem norm_normalizing_factor : ‖(2 * (π : ℂ))⁻¹‖ = 1 / (2 * π) := by
  rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, inv_eq_one_div]
theorem norm_scalarPerron_sub_one_le {y c T : ℝ}
    (hy : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖scalarPerron c T y - 1‖ ≤ y ^ c / (π * T * Real.log y) := by
  have hy0 : 0 < y := lt_trans zero_lt_one hy
  have hp : (2 * (π : ℂ)) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have he : scalarPerron c T y - 1 = (2 * (π : ℂ))⁻¹ *
      (verticalIntegral (Real.log y) c T - (2 * π : ℂ)) := by
    rw [scalarPerron_eq_exp hy0]
    field_simp
  rw [he, norm_mul, norm_normalizing_factor]
  calc
    _ ≤ (1 / (2 * π)) * (2 * (Real.exp (Real.log y * c) / (Real.log y * T))) :=
      mul_le_mul_of_nonneg_left (norm_vertical_sub_main_le (Real.log_pos hy) hc hT)
        (by positivity)
    _ = _ := by rw [Real.rpow_def_of_pos hy0]; field_simp
theorem norm_scalarPerron_le {y c T : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) (hc : 0 < c) (hT : 0 < T) :
    ‖scalarPerron c T y‖ ≤ y ^ c / (π * T * |Real.log y|) := by
  rw [scalarPerron_eq_exp hy0, norm_mul, norm_normalizing_factor]
  have ha := Real.log_neg hy0 hy1
  calc
    _ ≤ (1 / (2 * π)) * (2 * (Real.exp (Real.log y * c) / ((-Real.log y) * T))) :=
      mul_le_mul_of_nonneg_left (norm_vertical_le ha hc hT) (by positivity)
    _ = _ := by
      rw [Real.rpow_def_of_pos hy0, abs_of_neg ha]
      field_simp
noncomputable def halfStep (y : ℝ) : ℂ :=
  if 1 < y then 1 else if y = 1 then 1 / 2 else 0
theorem norm_scalarPerron_sub_halfStep_le {y c T : ℝ}
    (hy : 0 < y) (hy1 : y ≠ 1) (hc : 0 < c) (hT : 0 < T) :
    ‖scalarPerron c T y - halfStep y‖ ≤ y ^ c / (π * T * |Real.log y|) := by
  rcases lt_or_gt_of_ne hy1 with hlt | hgt
  · simpa [halfStep, not_lt_of_ge hlt.le, hy1] using norm_scalarPerron_le hy hlt hc hT
  · simpa [halfStep, hgt, abs_of_pos (Real.log_pos hgt)] using
      norm_scalarPerron_sub_one_le hgt hc hT
end

theorem main_bound (N k : ℕ) (T X σ : ℝ) (hX : X = (N : ℝ) + 1 / 2) (hσ : σ = 1 / Real.log (N : ℝ))
    (hN : 3 ≤ N) (hk1 : 1 ≤ k) (hk4 : k ≤ 4 * N) (hT : 1 ≤ T) :
    ‖(if k ≤ N then (1 : ℂ) else 0) -
      (1 / (2 * (Real.pi : ℂ))) *
        (∫ t in -T..T,
          Complex.exp (((σ : ℂ) + Complex.I * (t : ℂ)) * (Real.log (X / (k : ℝ)) : ℂ)) /
            ((σ : ℂ) + Complex.I * (t : ℂ)))‖ ≤ 64 * (N : ℝ) / T := by
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk4r : (k : ℝ) ≤ 4 * N := by exact_mod_cast hk4
  have hX0 : 0 < X := by rw [hX]; positivity
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  set y : ℝ := X / (k : ℝ) with hy
  have hy0 : 0 < y := div_pos hX0 (by linarith)
  have hint : (1 / (2 * (Real.pi : ℂ))) *
      (∫ t in -T..T, Complex.exp (((σ : ℂ) + Complex.I * (t : ℂ)) * (Real.log y : ℂ)) /
        ((σ : ℂ) + Complex.I * (t : ℂ))) = scalarPerron σ T y := by
    unfold scalarPerron
    rw [one_div]
    congr 1
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy0.ne'), ← Complex.ofReal_log hy0.le]
    have e1 : ((σ : ℂ) + Complex.I * (t : ℂ)) = ((σ : ℂ) + (t : ℂ) * Complex.I) := by ring
    rw [e1, mul_comm ((σ : ℂ) + (t : ℂ) * Complex.I)]
  rw [hint]
  have hy1 : y ≠ 1 := by
    intro h1
    rw [hy, div_eq_one_iff_eq (by linarith)] at h1
    rw [hX] at h1
    have h2 : (2 : ℝ) * k = 2 * N + 1 := by linarith
    have h3 : 2 * k = 2 * N + 1 := by exact_mod_cast h2
    omega
  have habs : 1 / (8 * (N : ℝ)) ≤ |Real.log y| := by
    by_cases hkN : k ≤ N
    · have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
      have hl := Real.one_sub_inv_le_log_of_pos hy0
      have hinv : y⁻¹ = (k : ℝ) / X := by rw [hy, inv_div]
      have h1 : (k : ℝ) / X ≤ 1 - 1 / (8 * (N : ℝ)) := by
        rw [div_le_iff₀ hX0]
        have e : (1 - 1 / (8 * (N : ℝ))) * X = X - X / (8 * N) := by ring
        rw [e]
        have h2 : X / (8 * N) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity), hX]
          nlinarith
        rw [hX] at h2 ⊢
        linarith
      have := le_abs_self (Real.log y)
      rw [hinv] at hl
      linarith
    · have hkN' : (N : ℝ) + 1 ≤ k := by
        have : N + 1 ≤ k := by omega
        exact_mod_cast this
      have hl := Real.log_le_sub_one_of_pos hy0
      have h1 : y ≤ 1 - 1 / (8 * (N : ℝ)) := by
        rw [hy, div_le_iff₀ (by linarith)]
        have e : (1 - 1 / (8 * (N : ℝ))) * k = k - k / (8 * N) := by ring
        rw [e]
        have h2 : (k : ℝ) / (8 * N) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        rw [hX]
        linarith
      have := neg_abs_le (Real.log y)
      linarith
  have hlogpos : 0 < |Real.log y| := lt_of_lt_of_le (by positivity) habs
  have hstep : (if k ≤ N then (1 : ℂ) else 0) = halfStep y := by
    unfold halfStep
    by_cases hkN : k ≤ N
    · have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
      have hgt : 1 < y := by
        rw [hy, one_lt_div (by linarith), hX]
        linarith
      rw [ite_eq_left hkN, ite_eq_left hgt]
    · have hkN' : (N : ℝ) + 1 ≤ k := by
        have : N + 1 ≤ k := by omega
        exact_mod_cast this
      have hlt : y < 1 := by
        rw [hy, div_lt_one (by linarith), hX]
        linarith
      rw [ite_eq_right hkN, ite_eq_right (not_lt.mpr hlt.le), ite_eq_right hlt.ne]
  rw [hstep, norm_sub_rev]
  refine (norm_scalarPerron_sub_halfStep_le hy0 hy1 hσ0
    (by linarith)).trans ?_
  have hyσ : y ^ σ ≤ 8 := by
    have hyN : y ≤ (N : ℝ) ^ 2 := by
      have h1 : y ≤ X := by
        rw [hy]
        exact div_le_self hX0.le hk1r
      rw [hX] at h1
      nlinarith
    rw [Real.rpow_def_of_pos hy0]
    have h2 : Real.log y ≤ 2 * Real.log N := by
      have := Real.log_le_log hy0 hyN
      rwa [Real.log_pow] at this
    have h3 : Real.log y * σ ≤ 2 := by
      calc Real.log y * σ ≤ 2 * Real.log N * σ := mul_le_mul_of_nonneg_right h2 hσ0.le
        _ = 2 := by rw [hσ]; field_simp
    have h4 : Real.exp 2 ≤ 8 := by
      have h5 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      have h6 := Real.exp_one_lt_d9
      have h7 := Real.exp_pos 1
      rw [h5]
      nlinarith
    calc Real.exp (Real.log y * σ) ≤ Real.exp 2 := Real.exp_le_exp.mpr h3
      _ ≤ 8 := h4
  have hNl : 1 ≤ 8 * (N : ℝ) * |Real.log y| := by
    have h := habs
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hA : 1 ≤ Real.pi * (8 * (N : ℝ) * |Real.log y|) := by
    have := Real.pi_gt_three
    nlinarith
  have hT0 : 0 < T := by linarith
  rw [div_le_div_iff₀ (by positivity) hT0]
  calc y ^ σ * T ≤ 8 * T := by nlinarith
    _ ≤ 8 * T * (Real.pi * (8 * (N : ℝ) * |Real.log y|)) :=
        le_mul_of_one_le_right (by positivity) hA
    _ = 64 * (N : ℝ) * (Real.pi * T * |Real.log y|) := by ring



theorem scalar_estimate : (by
  classical
  exact
    ∃ C : ℝ, 0<C ∧ ∀ N k : ℕ, 3≤N → 1≤k → k≤4*N →
        ∀ T : ℝ, 1≤T →
          let X : ℝ := (N : ℝ)+1/2
          let σ : ℝ := 1/Real.log (N : ℝ)
          ‖(if k≤N then (1 : ℂ) else 0) -
            (1/(2*(Real.pi : ℂ))) *
              (∫ t in -T..T,
                Complex.exp (((σ : ℂ)+Complex.I*(t : ℂ))*(Real.log (X/(k : ℝ)) : ℂ)) /
                  ((σ : ℂ)+Complex.I*(t : ℂ)))‖ ≤ C*(N : ℝ)/T) := by
  refine ⟨64, by norm_num, fun N k hN hk1 hk4 T hT => ?_⟩
  intro X σ
  exact main_bound N k T X σ rfl rfl hN hk1 hk4 hT

end TwinWeightedRectangleAux

open TwinWeightedRectangleAux in
theorem Conjectures.TwinPrimes.VaughanPerronWeightedRectangleError : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ N M R : ℕ, 3 ≤ N → 0 < M → 0 < R → M*R ≤ N →
    ∀ T : ℝ, 1 ≤ T → ∀ a : ℕ → ℕ → ℂ,
    let B := (Finset.Ioc M (2*M)).product (Finset.Ioc R (2*R))
    let X : ℝ := (N : ℝ)+1/2
    let σ : ℝ := 1/Real.log (N : ℝ)
    let kernel := fun (t : ℝ) (b : ℕ × ℕ) =>
      let s := (σ : ℂ)+Complex.I*(t : ℂ)
      Complex.exp (s*(Real.log (X/((b.1*b.2 : ℕ) : ℝ)) : ℂ))/s
    ‖(∑ b ∈ B.filter (fun b => b.1*b.2 ≤ N), a b.1 b.2) -
      (1/(2*(Real.pi : ℂ)))*(∫ t in -T..T, ∑ b ∈ B, a b.1 b.2 * kernel t b)‖ ≤
      C*(N : ℝ)/T*(∑ b ∈ B, ‖a b.1 b.2‖)) := by
  classical
  obtain ⟨C, hC, pointwise⟩ := scalar_estimate
  refine ⟨C, hC, ?_⟩
  intro N M R hN hM hR hMR T hT a B X σ kernel
  let c : ℂ := 1 / (2 * (Real.pi : ℂ))
  let indicator (b : ℕ × ℕ) : ℂ := if b.1 * b.2 ≤ N then 1 else 0
  let J (b : ℕ × ℕ) := ∫ t in -T..T, kernel t b
  have hp (b : ℕ × ℕ) (hb : b ∈ B) :
      ‖indicator b - c * J b‖ ≤ C * (N : ℝ) / T := by
    obtain ⟨hm, hr⟩ := Finset.mem_product.mp hb
    obtain ⟨hm₁, hm₂⟩ := Finset.mem_Ioc.mp hm
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_Ioc.mp hr
    have hk₁ : 1 ≤ b.1 * b.2 := Nat.mul_pos (lt_trans hM hm₁) (lt_trans hR hr₁)
    have hk₂ : b.1 * b.2 ≤ 4 * N := calc
      _ ≤ (2 * M) * (2 * R) := Nat.mul_le_mul hm₂ hr₂
      _ = 4 * (M * R) := by ring
      _ ≤ 4 * N := Nat.mul_le_mul_left _ hMR
    exact pointwise N _ hN hk₁ hk₂ T hT
  have hs : 0 < σ := by
    apply one_div_pos.mpr
    apply Real.log_pos
    exact_mod_cast (show 1 < N by omega)
  have hn (t : ℝ) : (σ : ℂ) + Complex.I * (t : ℂ) ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    simp at hre
    exact hs.ne' hre
  have hi (b : ℕ × ℕ) : Continuous (fun t : ℝ => kernel t b) := by
    dsimp only [kernel]
    have hscont : Continuous (fun t : ℝ => (σ : ℂ) + Complex.I * (t : ℂ)) :=
      continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
    exact (Complex.continuous_exp.comp (hscont.mul continuous_const)).div hscont hn
  have hlin : (∫ t in -T..T, ∑ b ∈ B, a b.1 b.2 * kernel t b) =
      ∑ b ∈ B, a b.1 b.2 * J b := by
    rw [intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_const_mul, J]
    · intro b _
      exact (continuous_const.mul (hi b)).intervalIntegrable _ _
  change ‖_ - c * _‖ ≤ _
  rw [hlin, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have heq (b : ℕ × ℕ) :
      (if b.1 * b.2 ≤ N then a b.1 b.2 else 0) - c * (a b.1 b.2 * J b) =
        a b.1 b.2 * (indicator b - c * J b) := by
    by_cases h : b.1 * b.2 ≤ N <;> simp [indicator, h] <;> ring
  simp only [heq]
  -- The finite triangle bound is adapted from TwistedFiberShiftsKit by ZanyDReam and OpenAI Codex.
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hb
  rw [norm_mul, mul_comm (C * (N : ℝ) / T)]
  exact mul_le_mul_of_nonneg_left (hp b hb) (norm_nonneg _)

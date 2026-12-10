import Mathlib

/- Original component Conjectures.Goldbach.KcTargetCor28Bilinear.Perron.
Source SHA256 ce6e45a1f4c0a0a36c94e1cefb186dc43fa888fb74293b189a2af10aaa2be3f2; Git blob 18edef6989566db132d2c0e9d70b489bec29e210.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# Truncated Perron formula on the line `Re s = 0`

Helper module for `Conjectures.Goldbach.KcTargetCor28Bilinear`.

Portions of the complex analytic estimates below (the rectangle residue computation and the
`c > 0` vertical-line estimates, namespace `KcCor28.PerronAux`) are adapted from
calr3/ternary-goldbach, Copyright 2026 Charlie Reams, Apache-2.0, as already reproduced in the
verified modules `Conjectures.Cuts.Task24493166608cc9fd082eccfc` and
`Conjectures.Cuts.Taskcec2d8d81f75593ed1335124` of CGandGameEngineLearner/goldbach-proofs.

The `c = 0` version is obtained from the `c > 0` one by Cauchy's theorem for the entire
function `g(s) = (e^{ps} - e^{qs}) / s` on the rectangle `[0, c] × [-T, T]`, followed by `c → 0+`.
-/

namespace KcCor28.PerronAux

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
theorem integral_inv_add_imag {c d σ : ℝ} {κ : ℂ}
    (h : ∀ y ∈ [[c, d]], (σ : ℂ) + y * I + κ ∈ slitPlane) :
    ∫ y : ℝ in c..d, ((σ : ℂ) + y * I + κ)⁻¹ =
      -I * (Complex.log (σ + d * I + κ) - Complex.log (σ + c * I + κ)) := by
  have hd : ∀ y ∈ [[c, d]], HasDerivAt (fun y : ℝ => -I * Complex.log ((σ : ℂ) + y * I + κ))
      ((σ : ℂ) + y * I + κ)⁻¹ y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => (σ : ℂ) + y * I + κ) I y := by
      have := ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (σ : ℂ) |>.add_const κ
      simpa using this
    have := (h1.clog_real (h y hy)).const_mul (-I)
    refine this.congr_deriv ?_
    have hne := slitPlane_ne_zero (h y hy)
    field_simp
    rw [I_sq]; ring
  have hc : ContinuousOn (fun y : ℝ => ((σ : ℂ) + y * I + κ)⁻¹) [[c, d]] := by
    refine ContinuousOn.inv₀ (by fun_prop) fun y hy => ?_
    exact slitPlane_ne_zero (h y hy)
  rw [integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring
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
end

section
open Complex MeasureTheory Set Filter
open scoped Real Interval Topology

/-! ### The entire kernel `g(s) = (e^{ps} - e^{qs}) / s` and the `c = 0` Perron estimate -/

/-- The difference of exponentials `s ↦ e^{ps} - e^{qs}`. -/
noncomputable def expDiff (p q : ℝ) (s : ℂ) : ℂ :=
  cexp ((p : ℂ) * s) - cexp ((q : ℂ) * s)

/-- The entire function `(e^{ps} - e^{qs}) / s` (removable singularity filled in). -/
noncomputable def gK (p q : ℝ) : ℂ → ℂ := dslope (expDiff p q) 0

theorem differentiable_expDiff (p q : ℝ) : Differentiable ℂ (expDiff p q) := by
  unfold expDiff
  fun_prop

theorem differentiable_gK (p q : ℝ) : Differentiable ℂ (gK p q) := by
  have h := (differentiableOn_dslope (f := expDiff p q) (s := univ) (c := 0)
    Filter.univ_mem).2 (differentiable_expDiff p q).differentiableOn
  intro z
  exact (h z (mem_univ z)).differentiableAt (Filter.univ_mem)

theorem continuous_gK (p q : ℝ) : Continuous (gK p q) :=
  (differentiable_gK p q).continuous

theorem gK_of_ne (p q : ℝ) {s : ℂ} (hs : s ≠ 0) :
    gK p q s = cexp ((p : ℂ) * s) / s - cexp ((q : ℂ) * s) / s := by
  rw [gK, dslope_of_ne _ hs, slope_def_field]
  simp only [expDiff, mul_zero, Complex.exp_zero, sub_self, sub_zero]
  rw [sub_div]

theorem gK_zero (p q : ℝ) : gK p q 0 = (p : ℂ) - q := by
  rw [gK, dslope_same]
  have hp : HasDerivAt (fun s : ℂ => cexp ((p : ℂ) * s)) (cexp ((p : ℂ) * 0) * ((p : ℂ) * 1)) 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_mul (p : ℂ)).cexp
  have hq : HasDerivAt (fun s : ℂ => cexp ((q : ℂ) * s)) (cexp ((q : ℂ) * 0) * ((q : ℂ) * 1)) 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_mul (q : ℂ)).cexp
  have h : HasDerivAt (fun s : ℂ => cexp ((p : ℂ) * s) - cexp ((q : ℂ) * s))
      (cexp ((p : ℂ) * 0) * ((p : ℂ) * 1) - cexp ((q : ℂ) * 0) * ((q : ℂ) * 1)) 0 := hp.sub hq
  rw [show expDiff p q = fun s : ℂ => cexp ((p : ℂ) * s) - cexp ((q : ℂ) * s) from rfl, h.deriv]
  simp

theorem norm_cexp_ofReal_mul (p : ℝ) (s : ℂ) : ‖cexp ((p : ℂ) * s)‖ = Real.exp (p * s.re) := by
  rw [Complex.norm_exp]
  simp

/-- Vertical-line estimate for `c > 0`, both signs of `p` at once. -/
theorem norm_vertical_sub_ind_le {p c T : ℝ} (hp : p ≠ 0) (hc : 0 < c) (hT : 0 < T) :
    ‖verticalIntegral p c T - (2 * π : ℂ) * (if 0 < p then (1 : ℂ) else 0)‖ ≤
      2 * (Real.exp (|p| * c) / (|p| * T)) := by
  rcases lt_or_gt_of_ne hp with h | h
  · have h1 := norm_vertical_le h hc hT
    rw [if_neg (not_lt.mpr h.le), mul_zero, sub_zero, abs_of_neg h]
    refine h1.trans ?_
    gcongr <;> nlinarith
  · have h1 := norm_vertical_sub_main_le h hc hT
    rw [if_pos h, mul_one, abs_of_pos h]
    exact h1

theorem re_ofReal_add_mul_I (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).re = x := by simp

theorem im_ofReal_add_mul_I (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).im = y := by simp

theorem continuous_expKernel_vertical (p c : ℝ) (hc : 0 < c) :
    Continuous (fun t : ℝ => expKernel p ((c : ℂ) + (t : ℂ) * I)) := by
  unfold expKernel
  have h1 : Continuous (fun t : ℝ => (c : ℂ) + (t : ℂ) * I) := by fun_prop
  refine (Continuous.cexp (continuous_const.mul h1)).div h1 (fun t h => ?_)
  have := congrArg Complex.re h
  rw [re_ofReal_add_mul_I, Complex.zero_re] at this
  linarith

/-- Bound for `g` on a horizontal segment at height `±T`. -/
theorem norm_gK_horizontal_le (p q : ℝ) {c T x y : ℝ} (hT : 0 < T) (hy : |y| = T)
    (hx : x ∈ Set.uIoc 0 c) (hc : 0 < c) :
    ‖gK p q ((x : ℂ) + (y : ℂ) * I)‖ ≤ (Real.exp (|p| * c) + Real.exp (|q| * c)) / T := by
  have hx' : 0 < x ∧ x ≤ c := by
    rw [Set.uIoc_of_le hc.le] at hx
    exact hx
  have hs0 : ((x : ℂ) + (y : ℂ) * I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hnorm : T ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
    have := Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * I)
    simp at this
    linarith
  rw [gK_of_ne p q hs0, ← sub_div, norm_div]
  rw [div_le_div_iff₀ (lt_of_lt_of_le hT hnorm) hT]
  have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
  have e1 : ‖cexp ((p : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖ ≤ Real.exp (|p| * c) := by
    rw [norm_cexp_ofReal_mul, hre]
    refine Real.exp_le_exp.mpr ?_
    calc p * x ≤ |p| * x := by
          exact mul_le_mul_of_nonneg_right (le_abs_self p) hx'.1.le
      _ ≤ |p| * c := mul_le_mul_of_nonneg_left hx'.2 (abs_nonneg p)
  have e2 : ‖cexp ((q : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖ ≤ Real.exp (|q| * c) := by
    rw [norm_cexp_ofReal_mul, hre]
    refine Real.exp_le_exp.mpr ?_
    calc q * x ≤ |q| * x := by
          exact mul_le_mul_of_nonneg_right (le_abs_self q) hx'.1.le
      _ ≤ |q| * c := mul_le_mul_of_nonneg_left hx'.2 (abs_nonneg q)
  have e3 := norm_sub_le (cexp ((p : ℂ) * ((x : ℂ) + (y : ℂ) * I)))
    (cexp ((q : ℂ) * ((x : ℂ) + (y : ℂ) * I)))
  have hpos : 0 ≤ Real.exp (|p| * c) + Real.exp (|q| * c) := by positivity
  nlinarith

/-- The `c > 0` estimate for the integral of `g` along `Re s = 0`. -/
theorem norm_integral_gK_sub_le_aux {p q c T : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hc : 0 < c)
    (hT : 0 < T) :
    ‖(∫ t : ℝ in (-T)..T, gK p q ((t : ℂ) * I)) -
        (2 * π : ℂ) * ((if 0 < p then (1 : ℂ) else 0) - (if 0 < q then (1 : ℂ) else 0))‖ ≤
      2 * (Real.exp (|p| * c) / (|p| * T)) + 2 * (Real.exp (|q| * c) / (|q| * T)) +
        2 * ((Real.exp (|p| * c) + Real.exp (|q| * c)) / T * c) := by
  set z : ℂ := ⟨0, -T⟩ with hz
  set w : ℂ := ⟨c, T⟩ with hw
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (gK p q) z w
    (differentiable_gK p q).differentiableOn
  simp only [hz, hw, smul_eq_mul] at hrect
  -- the right edge
  have hright : (∫ y : ℝ in (-T)..T, gK p q ((c : ℂ) + (y : ℂ) * I)) =
      verticalIntegral p c T - verticalIntegral q c T := by
    unfold verticalIntegral
    rw [← intervalIntegral.integral_sub
      ((continuous_expKernel_vertical p c hc).intervalIntegrable _ _)
      ((continuous_expKernel_vertical q c hc).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    have hs0 : ((c : ℂ) + (t : ℂ) * I) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    rw [gK_of_ne p q hs0]
    rfl
  have hleft : (∫ y : ℝ in (-T)..T, gK p q (((0 : ℝ) : ℂ) + (y : ℂ) * I)) =
      ∫ t : ℝ in (-T)..T, gK p q ((t : ℂ) * I) := by
    simp
  set B := ∫ x : ℝ in (0 : ℝ)..c, gK p q ((x : ℂ) + ((-T : ℝ) : ℂ) * I) with hB
  set U := ∫ x : ℝ in (0 : ℝ)..c, gK p q ((x : ℂ) + (T : ℂ) * I) with hU
  have hBn : ‖B‖ ≤ (Real.exp (|p| * c) + Real.exp (|q| * c)) / T * |c - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx =>
      norm_gK_horizontal_le p q hT (by rw [abs_neg, abs_of_pos hT]) hx hc)
  have hUn : ‖U‖ ≤ (Real.exp (|p| * c) + Real.exp (|q| * c)) / T * |c - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx =>
      norm_gK_horizontal_le p q hT (abs_of_pos hT) hx hc)
  rw [sub_zero, abs_of_pos hc] at hBn hUn
  have hcast0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  have hrect' : B - U + I * (verticalIntegral p c T - verticalIntegral q c T) -
      I * ∫ t : ℝ in (-T)..T, gK p q ((t : ℂ) * I) = 0 := by
    rw [← hright, ← hleft]
    exact hrect
  have hII : I * I + 1 = 0 := by rw [I_mul_I]; ring
  have he : (∫ t : ℝ in (-T)..T, gK p q ((t : ℂ) * I)) -
      (2 * π : ℂ) * ((if 0 < p then (1 : ℂ) else 0) - (if 0 < q then (1 : ℂ) else 0)) =
      (verticalIntegral p c T - (2 * π : ℂ) * (if 0 < p then (1 : ℂ) else 0)) -
        (verticalIntegral q c T - (2 * π : ℂ) * (if 0 < q then (1 : ℂ) else 0)) +
        (-I) * B + I * U := by
    linear_combination I * hrect' +
      ((∫ t : ℝ in (-T)..T, gK p q ((t : ℂ) * I)) - verticalIntegral p c T +
        verticalIntegral q c T) * hII
  rw [he]
  have h1 := norm_vertical_sub_ind_le hp hc hT
  have h2 := norm_vertical_sub_ind_le hq hc hT
  calc _ ≤ ‖verticalIntegral p c T - (2 * π : ℂ) * (if 0 < p then (1 : ℂ) else 0)‖ +
        ‖verticalIntegral q c T - (2 * π : ℂ) * (if 0 < q then (1 : ℂ) else 0)‖ +
        ‖B‖ + ‖U‖ := by
        refine (norm_add_le _ _).trans ?_
        refine add_le_add ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)) ?_
        · simp
        · simp
    _ ≤ _ := by linarith

/-- Truncated Perron estimate on the line `Re s = 0`, obtained by letting `c → 0+`. -/
theorem norm_integral_gK_sub_le {p q T : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hT : 0 < T) :
    ‖(∫ t : ℝ in (-T)..T, gK p q ((t : ℂ) * I)) -
        (2 * π : ℂ) * ((if 0 < p then (1 : ℂ) else 0) - (if 0 < q then (1 : ℂ) else 0))‖ ≤
      2 / (|p| * T) + 2 / (|q| * T) := by
  set E : ℝ → ℝ := fun c => 2 * (Real.exp (|p| * c) / (|p| * T)) +
    2 * (Real.exp (|q| * c) / (|q| * T)) +
      2 * ((Real.exp (|p| * c) + Real.exp (|q| * c)) / T * c) with hE
  have hEc : Continuous E := by
    rw [hE]
    fun_prop
  have hE0 : E 0 = 2 / (|p| * T) + 2 / (|q| * T) := by
    rw [hE]
    simp only [mul_zero, Real.exp_zero]
    ring
  have hlim : Tendsto E (𝓝[>] (0 : ℝ)) (𝓝 (2 / (|p| * T) + 2 / (|q| * T))) := by
    rw [← hE0]
    exact hEc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact norm_integral_gK_sub_le_aux hp hq hc hT

end

end KcCor28.PerronAux

namespace KcCor28

open Complex MeasureTheory Set Filter KcCor28.PerronAux
open scoped Real Interval Topology

/-! ### The Perron kernel on `Re s = 0` -/

noncomputable def perronKernel (α β t : ℝ) : ℂ :=
  if t = 0 then (((Real.log β - Real.log α) / (2 * Real.pi) : ℝ) : ℂ)
  else ((α : ℂ) ^ (-(I * (t : ℂ))) - (β : ℂ) ^ (-(I * (t : ℂ)))) / (2 * (Real.pi : ℂ) * I * (t : ℂ))

theorem cpow_eq_cexp_log {a : ℝ} (ha : 0 < a) (s : ℂ) :
    (a : ℂ) ^ s = cexp ((Real.log a : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'), Complex.ofReal_log ha.le]

theorem perronKernel_mul_cpow {α β y : ℝ} (hα : 0 < α) (hβ : 0 < β) (hy : 0 < y) (t : ℝ) :
    perronKernel α β t * (y : ℂ) ^ (I * (t : ℂ)) =
      (2 * (Real.pi : ℂ))⁻¹ * gK (Real.log y - Real.log α) (Real.log y - Real.log β) ((t : ℂ) * I) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases ht : t = 0
  · subst ht
    simp only [perronKernel, if_true, Complex.ofReal_zero, mul_zero, zero_mul, Complex.cpow_zero,
      mul_one, gK_zero]
    push_cast
    field_simp
    ring
  · have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    have hs0 : (t : ℂ) * I ≠ 0 := mul_ne_zero htc I_ne_zero
    rw [perronKernel, if_neg ht, gK_of_ne _ _ hs0, cpow_eq_cexp_log hα, cpow_eq_cexp_log hβ,
      cpow_eq_cexp_log hy]
    have e1 : cexp (((Real.log y - Real.log α : ℝ) : ℂ) * ((t : ℂ) * I)) =
        cexp ((Real.log α : ℂ) * -(I * (t : ℂ))) * cexp ((Real.log y : ℂ) * (I * (t : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have e2 : cexp (((Real.log y - Real.log β : ℝ) : ℂ) * ((t : ℂ) * I)) =
        cexp ((Real.log β : ℂ) * -(I * (t : ℂ))) * cexp ((Real.log y : ℂ) * (I * (t : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [e1, e2]
    field_simp

theorem perronKernel_eq_gK {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    perronKernel α β t =
      (2 * (Real.pi : ℂ))⁻¹ * gK (Real.log 1 - Real.log α) (Real.log 1 - Real.log β) ((t : ℂ) * I) := by
  have h := perronKernel_mul_cpow hα hβ one_pos t
  rw [Complex.ofReal_one, Complex.one_cpow, mul_one] at h
  exact h

theorem continuous_perronKernel {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    Continuous (perronKernel α β) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have h : perronKernel α β = fun t : ℝ =>
      (2 * (Real.pi : ℂ))⁻¹ * gK (Real.log 1 - Real.log α) (Real.log 1 - Real.log β) ((t : ℂ) * I) :=
    funext (perronKernel_eq_gK hα hβ)
  rw [h]
  have hg := continuous_gK (Real.log 1 - Real.log α) (Real.log 1 - Real.log β)
  fun_prop

theorem log_sub_ne_zero {y a : ℝ} (hy : 0 < y) (ha : 0 < a) (hya : y ≠ a) :
    Real.log y - Real.log a ≠ 0 := by
  intro h
  apply hya
  have : Real.log y = Real.log a := by linarith
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr hy) (Set.mem_Ioi.mpr ha) this

theorem perron_truncated_indicator {α β y T : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hy : 0 < y)
    (hyα : y ≠ α) (hyβ : y ≠ β) (hT : 0 < T) :
    ‖(∫ t in (-T)..T, perronKernel α β t * (y : ℂ) ^ (I * (t : ℂ))) -
        (if α < y ∧ y < β then (1 : ℂ) else 0)‖ ≤
      1 / (Real.pi * T * |Real.log (y / α)|) + 1 / (Real.pi * T * |Real.log (y / β)|) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  set p := Real.log y - Real.log α with hpdef
  set q := Real.log y - Real.log β with hqdef
  have hp : p ≠ 0 := log_sub_ne_zero hy hα hyα
  have hq : q ≠ 0 := log_sub_ne_zero hy hβ hyβ
  have hlp : Real.log (y / α) = p := Real.log_div hy.ne' hα.ne'
  have hlq : Real.log (y / β) = q := Real.log_div hy.ne' hβ.ne'
  rw [hlp, hlq]
  have hint : (∫ t in (-T)..T, perronKernel α β t * (y : ℂ) ^ (I * (t : ℂ))) =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ t in (-T)..T, gK p q ((t : ℂ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun t _ => perronKernel_mul_cpow hα hβ hy t)
  have hpα : (0 < p) ↔ α < y := by
    rw [hpdef, sub_pos]
    exact Real.log_lt_log_iff hα hy
  have hqβ : (0 < q) ↔ β < y := by
    rw [hqdef, sub_pos]
    exact Real.log_lt_log_iff hβ hy
  have hind : (if α < y ∧ y < β then (1 : ℂ) else 0) =
      (if 0 < p then (1 : ℂ) else 0) - (if 0 < q then (1 : ℂ) else 0) := by
    simp only [hpα, hqβ]
    by_cases h1 : α < y
    · by_cases h2 : β < y
      · rw [if_neg (fun h => lt_asymm h.2 h2), if_pos h1, if_pos h2, sub_self]
      · have h3 : y < β := lt_of_le_of_ne (not_lt.mp h2) hyβ
        rw [if_pos ⟨h1, h3⟩, if_pos h1, if_neg h2, sub_zero]
    · have h2 : ¬ β < y := fun h => h1 (lt_of_le_of_lt hαβ h)
      rw [if_neg (fun h => h1 h.1), if_neg h1, if_neg h2, sub_zero]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : (∫ t in (-T)..T, perronKernel α β t * (y : ℂ) ^ (I * (t : ℂ))) -
        (if α < y ∧ y < β then (1 : ℂ) else 0) =
      (2 * (Real.pi : ℂ))⁻¹ * ((∫ t : ℝ in (-T)..T, gK p q ((t : ℂ) * I)) -
        (2 * π : ℂ) * ((if 0 < p then (1 : ℂ) else 0) - (if 0 < q then (1 : ℂ) else 0))) := by
    rw [hint, hind, mul_sub, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hpi), one_mul]
  rw [he, norm_mul]
  have hn : ‖(2 * (Real.pi : ℂ))⁻¹‖ = 1 / (2 * Real.pi) := by
    rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, inv_eq_one_div]
  rw [hn]
  have hb := norm_integral_gK_sub_le hp hq hT
  have hpa : 0 < |p| := abs_pos.mpr hp
  have hqa : 0 < |q| := abs_pos.mpr hq
  calc 1 / (2 * Real.pi) * _ ≤ 1 / (2 * Real.pi) * (2 / (|p| * T) + 2 / (|q| * T)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
        field_simp

theorem norm_cexp_mul_I_sub_le (x y : ℝ) :
    ‖cexp ((x : ℂ) * I) - cexp ((y : ℂ) * I)‖ ≤ |x - y| := by
  have he : cexp ((x : ℂ) * I) - cexp ((y : ℂ) * I) =
      cexp ((y : ℂ) * I) * (cexp (I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq (Real.norm_eq_abs _)

theorem perronKernel_of_ne {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : t ≠ 0) :
    perronKernel α β t =
      (cexp ((-(Real.log α * t) : ℝ) * I) - cexp ((-(Real.log β * t) : ℝ) * I)) /
        (2 * (Real.pi : ℂ) * I * (t : ℂ)) := by
  rw [perronKernel, if_neg ht, cpow_eq_cexp_log hα, cpow_eq_cexp_log hβ]
  congr 3 <;> push_cast <;> ring

theorem norm_denom (t : ℝ) : ‖2 * (Real.pi : ℂ) * I * (t : ℂ)‖ = 2 * Real.pi * |t| := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem norm_perronKernel_le_const {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (t : ℝ) :
    ‖perronKernel α β t‖ ≤ (Real.log β - Real.log α) / (2 * Real.pi) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hL : 0 ≤ Real.log β - Real.log α := sub_nonneg.mpr (Real.log_le_log hα hαβ)
  by_cases ht : t = 0
  · subst ht
    rw [perronKernel, if_pos rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    positivity
  · rw [perronKernel_of_ne hα hβ ht, norm_div, norm_denom]
    have htp : 0 < |t| := abs_pos.mpr ht
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := norm_cexp_mul_I_sub_le (-(Real.log α * t)) (-(Real.log β * t))
    have h2 : |-(Real.log α * t) - -(Real.log β * t)| = (Real.log β - Real.log α) * |t| := by
      rw [show -(Real.log α * t) - -(Real.log β * t) = (Real.log β - Real.log α) * t by ring,
        abs_mul, abs_of_nonneg hL]
    rw [h2] at h1
    have hpi := Real.pi_pos
    calc _ ≤ (Real.log β - Real.log α) * |t| * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring

theorem norm_perronKernel_le_inv {α β t : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (ht : t ≠ 0) :
    ‖perronKernel α β t‖ ≤ 1 / |t| := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  rw [perronKernel_of_ne hα hβ ht, norm_div, norm_denom]
  have htp : 0 < |t| := abs_pos.mpr ht
  rw [div_le_div_iff₀ (by positivity) htp]
  have h1 := norm_sub_le (cexp ((-(Real.log α * t) : ℝ) * I)) (cexp ((-(Real.log β * t) : ℝ) * I))
  rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I] at h1
  have hpi := Real.pi_gt_three
  nlinarith

theorem integral_norm_perronKernel_le {α β T : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hT : 1 ≤ T) :
    ∫ t in (-T)..T, ‖perronKernel α β t‖ ≤ Real.log (β / α) + 2 * Real.log T + 2 := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hL : 0 ≤ Real.log β - Real.log α := sub_nonneg.mpr (Real.log_le_log hα hαβ)
  have hKc : Continuous (fun t => ‖perronKernel α β t‖) :=
    (continuous_perronKernel hα hαβ).norm
  have hI : ∀ a b : ℝ, IntervalIntegrable (fun t => ‖perronKernel α β t‖) volume a b :=
    fun a b => hKc.intervalIntegrable a b
  have hT0 : 0 < T := by linarith
  have hpi := Real.pi_gt_three
  -- middle piece
  have hmid : ∫ t in (-1 : ℝ)..1, ‖perronKernel α β t‖ ≤ Real.log β - Real.log α := by
    have h := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) (hI _ _)
      (intervalIntegrable_const (c := (Real.log β - Real.log α) / (2 * Real.pi)))
      (fun t _ => norm_perronKernel_le_const hα hαβ t)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    refine h.trans ?_
    rw [show ((1 : ℝ) - -1) = 2 by norm_num, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  -- right piece
  have hright : ∫ t in (1 : ℝ)..T, ‖perronKernel α β t‖ ≤ Real.log T := by
    have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 1 T := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ continuousOn_id ?_)
      intro x hx
      rw [Set.uIcc_of_le hT] at hx
      linarith [hx.1]
    have h := intervalIntegral.integral_mono_on hT (hI _ _) hinv (fun t ht => by
      have htp : 0 < t := by linarith [ht.1]
      have := norm_perronKernel_le_inv hα hαβ htp.ne'
      rwa [abs_of_pos htp, one_div] at this)
    rwa [integral_inv_of_pos one_pos hT0, div_one] at h
  -- left piece
  have hleft : ∫ t in (-T)..(-1), ‖perronKernel α β t‖ ≤ Real.log T := by
    have hinv : IntervalIntegrable (fun t : ℝ => -t⁻¹) volume (-T) (-1) := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.neg (ContinuousOn.inv₀ continuousOn_id ?_))
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      linarith [hx.2]
    have h := intervalIntegral.integral_mono_on (by linarith) (hI _ _) hinv (fun t ht => by
      have htn : t < 0 := by linarith [ht.2]
      have := norm_perronKernel_le_inv hα hαβ htn.ne
      rwa [abs_of_neg htn, one_div, inv_neg] at this)
    have h0 : (0 : ℝ) ∉ Set.uIcc (-T) (-1) := by
      rw [Set.uIcc_of_le (by linarith)]
      intro h0
      linarith [h0.2]
    rw [intervalIntegral.integral_neg, integral_inv h0,
      show (-1 : ℝ) / -T = T⁻¹ by field_simp, Real.log_inv, neg_neg] at h
    exact h
  have hsum : ∫ t in (-T)..T, ‖perronKernel α β t‖ =
      (∫ t in (-T)..(-1), ‖perronKernel α β t‖) + (∫ t in (-1 : ℝ)..1, ‖perronKernel α β t‖) +
        ∫ t in (1 : ℝ)..T, ‖perronKernel α β t‖ := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _),
      intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _)]
  rw [hsum, Real.log_div hβ.ne' hα.ne']
  linarith

end KcCor28

end SourcePart001


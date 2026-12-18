import Conjectures.ArxivProblems.KrzyzCoefficients.Part21

/-
Mira and contributors, Krzyz coefficient conjecture.
https://github.com/Mira-Cult/math/tree/7f4b795ce07c9d5318fa052b767281559d46b321/notes/analysis/krzyz/lean

MIT License

Copyright (c) 2026 Mira and the respective contributors

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
associated documentation files (the 'Software'), to deal in the Software without restriction, including
without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the
following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial
portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT
LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO
EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER
IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE
USE OR OTHER DEALINGS IN THE SOFTWARE.
-/

/- Original module Krzyz.ModelBounds. -/
section SourceModelBounds

/-!
# The model estimates for the Abel contour

The inverse radius on the negative axis attains the bound for the
modulus of `w`. Strict monotonicity of `T` then compares all directions
with that radius.
-/

open Set Real

section

noncomputable section
namespace Krzyz.Abel.ModelInverse

variable {X : ℂ → ℂ} (hX : ModelInverse X)

include hX

/-- The inverse equation and the modulus bound give the radial
integral on the closed upper half-plane. -/
theorem v_integral {q : ℂ} (hq : 0 ≤ q.im) :
    v X q = (exp 1 : ℂ) / 2 * z q + ∫ t in (0 : ℝ)..1, w X (radial q t) :=
  radial_integral hX (fun _ hp => hX.w_eq hp) (fun _ hp => hX.norm_w_le hp) hq

theorem norm_w_le_U {q : ℂ} (hq : 0 ≤ q.im) : ‖w X q‖ ≤ U X ‖z q‖ := by
  have hz : ‖z q‖ ∈ Icc (0 : ℝ) 1 := by
    refine ⟨norm_nonneg _, ?_⟩
    rw [z, Complex.norm_exp, Complex.I_mul_re, exp_le_one_iff]
    exact neg_nonpos.mpr hq
  have hw : ‖w X q‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg _, hX.norm_w_le_one hq⟩
  apply (strictMonoOn_T.le_iff_le hw (hX.U_mem hz)).mp
  rw [hX.T_U hz]
  exact hX.T_norm_w_le hq

/-- The two-term exponential majorant and both estimates at π. -/
theorem bounds : Bounds (V X) := by
  have hu : ∀ r ∈ Icc (0 : ℝ) 1, U X r ∈ Icc (0 : ℝ) 1 := fun _ hr => hX.U_mem hr
  have ht : ∀ r ∈ Icc (0 : ℝ) 1, T (U X r) = r := fun _ hr => hX.T_U hr
  exact bounds_V hX (fun _ hq => hX.v_integral hq) (fun _ hq => hX.norm_w_le_U hq)
    (fun _ hr => hX.w_radial_pi hr) (by simp [U]) (continuousOn_u hu ht)
    (monotoneOn_quotient_u hu ht) (convexOn_quotient_u hu ht)
    (fun _ hr => u_eq_mul_quotient ht hr)

/-- Lower comparison with the sine on the first half-period. -/
theorem sine_lower :
    ∀ t ∈ Icc (0 : ℝ) π, exp 1 / 2 * sin t ≤ (Complex.sin (X t)).re :=
  sin_re_lower (fun _ hq => hX.v_integral hq)
    (fun _ hq => intervalIntegrable_w_radial hX hq)
    (fun _ ht _ hr => hX.im_w_radial_nonneg ht hr)

theorem regular_V : DiffContOnCl ℂ (V X) Slit.upper := by
  have hx : DiffContOnCl ℂ X Slit.upper := ⟨hX.primary.1.differentiableOn, hX.cont⟩
  have hc := Complex.differentiable_cos.const_mul (Complex.I * (exp 1 : ℂ))
  exact ((Complex.differentiable_sin.comp_diffContOnCl hx).sub hc.diffContOnCl).sub
    (differentiable_const Complex.I).diffContOnCl

end Krzyz.Abel.ModelInverse
end
end

end SourceModelBounds

/- Original module Krzyz.AbelEstimate. -/
section SourceAbelEstimate

/-!
# The Abel estimate from the two rays and the real contribution

The first piece of the inequality follows by positivity. On the
second piece the linear bound for p suffices. The last piece uses
both rays, with a strict margin 0.14 + 1.76 − 1.89.
-/

open Real Set MeasureTheory
open Krzyz.Profile (R R_pos R_lt_pi)
section
noncomputable section
namespace Krzyz.Abel

variable {s p : ℝ → ℝ} {b : ℝ}

lemma intervalIntegrable_k (hc : Continuous s) (hb : R ≤ b) :
    IntervalIntegrable (fun t => s t * k b t) volume R b := by
  have hd : ContinuousOn (fun t => s t * (b + 4) / (t + 4)) (Icc R b) :=
    (hc.continuousOn.mul continuousOn_const).div (by fun_prop)
      (fun t ht => ne_of_gt (by linarith [R_pos, ht.1]))
  convert! AbelPrefix.intervalIntegrable_div_sqrt_sub hb hd using 1
  ext t
  unfold k
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma J_pos_initial (hs : Continuous s) (hp : Continuous p)
    (hl : R < b) (hr : b ≤ 2 * π)
    (hsp : ∀ t ∈ Ioc R (2 * π), p t < s t) :
    0 < J s p b := by
  rw [J, intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo]
  have hpos (t : ℝ) (ht : t ∈ Ioo R b) : 0 < (s t - p t) * k b t := by
    have he := sub_pos.mpr (hsp t ⟨ht.1, ht.2.le.trans hr⟩)
    have ht₀ := R_pos.trans ht.1
    have hb₀ := R_pos.trans hl
    have hd := sub_pos.mpr ht.2
    unfold k
    positivity
  have hi : IntegrableOn (fun t => (s t - p t) * k b t) (Ioo R b) := by
    have h := intervalIntegrable_iff.mp (intervalIntegrable_k (hs.sub hp) hl.le)
    exact h.mono_set (Ioo_subset_Ioc_self.trans Ioc_subset_uIoc)
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => (hpos t ht).le) hi).mpr ?_
  exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hl)).trans_le
    (measure_mono fun t ht => ⟨(hpos t ht).ne', ht⟩)

theorem J_pos {X : ℂ → ℂ} (hX : ModelInverse X)
    (hs : Continuous s) (hc : Continuous p) (ho : Function.Odd p)
    (hp : Function.Periodic p (2 * π)) (hval : ∀ t : ℝ, (Complex.sin (X t)).re = p t)
    (hu : ∀ t ∈ Icc 0 π, p t ≤ 3/2 * t)
    (hint : (∫ t in R..π, p t) = 1 - log 2)
    (hslo : ∀ t ∈ Ici R, 2/t + 2/t^3 ≤ s t)
    (hat : p R = s R) (hsp : ∀ t ∈ Ioc R (2*π), p t < s t)
    (hb : R < b) : 0 < J s p b := by
  rcases le_total b (2 * π) with h | h
  · exact J_pos_initial hs hc hb h hsp
  have hcomp (t) (ht : t ∈ Icc R π) : p t ≤ s t := by
    rcases ht.1.eq_or_lt with rfl | hR
    · exact hat.le
    exact (hsp t ⟨hR, ht.2.trans (by linarith [pi_pos])⟩).le
  have hj := J_lower h hs.continuousOn hc.continuousOn
    (fun _ ht => hslo _ ht.1) hcomp hint positive_correction_gt
  rcases le_total b 7.5 with he | he
  · have hl : ∀ t ∈ Icc 0 π, exp 1 / 2 * sin t ≤ p t :=
      fun t ht => (hX.sine_lower t ht).trans_eq (hval t)
    have hw := neg_integral_p_short hc ho hp hl hu ⟨h, by linarith⟩
    have hf := (F_two_pi_gt F_eq).trans_le (strictMonoOn_F.monotoneOn
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h)
    linarith
  have hh (t : ℝ) : (V X t).re = p t := by
    simp only [V, Complex.sub_re, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_cos, hval, Complex.ofReal_im, Complex.I_re]
    ring
  have hw := trace_weight_lt hX.regular_V hX.bounds hh he
  have hπ : 2 * π ≤ 7.5 := by linarith [Real.pi_lt_d2]
  have hf := (F_75_gt F_eq).trans_le
    (strictMonoOn_F.monotoneOn hπ h he)
  linarith

end Krzyz.Abel
end
end

end SourceAbelEstimate

/- Original module Krzyz.ProfileAbel. -/
section SourceProfileAbel

/-!
# The two real branches in the Abel integral

On the short interval next to R the derivative argument compares the
two sine traces. After π the periodic trace is nonpositive. This supplies
the sign for the first period, as well as the real-variable hypotheses
in the contour estimate.
-/

open Set Real
open scoped ComplexConjugate
section
noncomputable section
namespace Krzyz.Profile
open Phase

variable {g : Graph atoms 1} (s : g.SlitData (-(π/2)) 0 (π/2) 0)
    {X : ℂ → ℂ} {t b : ℝ}

def primarySine (g : Graph atoms 1) (t : ℝ) := (Complex.sin (g.X₀ t)).re
def slitSine (t : ℝ) := (Complex.sin (s.Z t)).re

theorem L_sine (t : ℝ) :
    L s t = (slitSine s t - primarySine g t) / exp 1 := rfl

lemma primarySine_cont (g : Graph atoms 1) : Continuous (primarySine g) :=
  Complex.continuous_re.comp (Complex.continuous_sin.comp g.X₀_continuous)

lemma slitSine_cont : Continuous (slitSine s) :=
  Complex.continuous_re.comp (Complex.continuous_sin.comp s.continuous_trace)

lemma primarySine_odd (g : Graph atoms 1) : Function.Odd (primarySine g) := by
  intro t
  simp only [primarySine, X₀_odd, Complex.sin_neg, Complex.sin_conj, Complex.neg_re,
    Complex.conj_re]

lemma primarySine_periodic (g : Graph atoms 1) : Function.Periodic (primarySine g) (2 * π) := by
  intro t
  simp only [primarySine, X₀_translate, Complex.sin_add_two_pi]

lemma primarySine_deriv (g : Graph atoms 1) (t : ℝ) :
    HasDerivAt (primarySine g) ((Complex.cos (g.X₀ t)).re - 1) t := by
  have hs := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_sin_X₀ g t)
  simp only [Complex.reCLM_apply, Complex.sub_re, Complex.one_re] at hs
  exact hs

theorem primarySine_upper (g : Graph atoms 1) :
    ∀ t ∈ Icc 0 π, primarySine g t ≤ 3/2 * t := by
  refine Abel.upper_of_deriv_le (primarySine_cont g) (primarySine_odd g)
    (fun t _ => (primarySine_deriv g t).differentiableAt.differentiableWithinAt) ?_
  intro t _
  rw [(primarySine_deriv g t).deriv]
  exact p_slope_le (by rw [g.X₀_value]; exact Complex.ofReal_im t)

lemma slitSine_lower (ht : R ≤ t) : 2/t + 2/t^3 ≤ slitSine s t := by
  rcases ht.eq_or_lt with h | h
  · subst t
    have he : R = π / 2 + cot (π / 4) := by
      have h : cot (π / 4) = 1 := by
        rw [cot_eq_cos_div_sin, cos_pi_div_four, sin_pi_div_four, div_self (by positivity)]
      rw [h]
      unfold R
      ring
    have hv : slitSine s R = sin (π/2) := by
      rw [← slit_χ_right g, slitSine, s.boundary _ ⟨s.order.le, le_rfl⟩,
        Complex.sin_conj, Complex.conj_re, Graph.X₀, g.χ.symm_apply_apply,
        graphPoint, s.arc.zeroRight]
      simp
    rw [hv]
    exact Abel.sin_lower le_rfl (by positivity) le_rfl (by
      rw [show π/2/2 = π/4 by ring]; exact he)
  obtain ⟨hz, hx, he⟩ := Z_right s h
  rw [slitSine, sin_re, hz, Real.cosh_zero, mul_one]
  exact Abel.sin_lower ht hx.1 hx.2.le he

theorem primarySine_integral
    (hgap : ∀ t ∈ Icc R π, (g.X₀ t).im = 0 ∧ (g.X₀ t).re ∈ Icc (π/2) π ∧
      t = (g.X₀ t).re + cot ((g.X₀ t).re / 2)) :
    (∫ t in R..π, primarySine g t) = 1 - log 2 := by
  apply Abel.integral_p (X := fun t => (g.X₀ t).re) (fun _ ht => (hgap _ ht).2.1)
    (fun _ ht => (hgap _ ht).2.2)
  intro t ht
  rw [primarySine, sin_re, (hgap _ ht).1, Real.cosh_zero, mul_one]

lemma sine_at_R : primarySine g R = slitSine s R := by
  have h := L_zero s (t := R) ⟨by linarith [R_pos], le_rfl⟩
  rw [L_sine] at h
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (Real.exp_pos 1).ne')).symm

lemma sine_lt (hX : Abel.ModelInverse X) (htX : ∀ t : ℝ, X t = g.X₀ t)
    (ht : t ∈ Ioc R (2 * π)) : primarySine g t < slitSine s t := by
  rcases le_total t π with h|h
  · have hR : R ≤ 2 * π - R + 3 / 10 := by linarith [R_lt_pi]
    have hp := L_increasing s ⟨le_rfl, hR⟩
      ⟨ht.1.le, by linarith [R_lt_pi]⟩ ht.1
    rw [L_zero s (t := R) ⟨by linarith [R_pos], le_rfl⟩, L_sine] at hp
    exact sub_pos.mp ((div_pos_iff_of_pos_right (exp_pos 1)).mp hp)
  have ht₀ : 0 < t := pi_pos.trans_le h
  have hpos : 0 < slitSine s t :=
    (show 0 < 2/t + 2/t^3 by positivity).trans_le (slitSine_lower s ht.1.le)
  have ht' : 2*π - t ∈ Icc 0 π := ⟨by linarith [ht.2], by linarith⟩
  have hp := hX.sine_lower _ ht'
  rw [htX] at hp
  have ha : 0 ≤ primarySine g (2 * π - t) :=
    (mul_nonneg (by positivity) (sin_nonneg_of_mem_Icc ht')).trans hp
  rw [show 2*π - t = -t + 2*π by ring, primarySine_periodic, primarySine_odd] at ha
  exact (neg_nonneg.mp ha).trans_lt hpos

theorem J_pos (hX : Abel.ModelInverse X) (htX : ∀ t : ℝ, X t = g.X₀ t)
    (hgap : ∀ t ∈ Icc R π, (g.X₀ t).im = 0 ∧ (g.X₀ t).re ∈ Icc (π/2) π ∧
      t = (g.X₀ t).re + cot ((g.X₀ t).re / 2)) (hb : R < b) :
    0 < Abel.J (slitSine s) (primarySine g) b :=
  Abel.J_pos hX (slitSine_cont s) (primarySine_cont g) (primarySine_odd g)
    (primarySine_periodic g) (fun t => by rw [htX]; rfl) (primarySine_upper g)
    (primarySine_integral hgap) (fun _ ht => slitSine_lower s ht)
    (sine_at_R s) (fun _ ht => sine_lt s hX htX ht) hb

theorem abel_positive (hX : Abel.ModelInverse X) (htX : ∀ t : ℝ, X t = g.X₀ t)
    (hgap : ∀ t ∈ Icc R π, (g.X₀ t).im = 0 ∧ (g.X₀ t).re ∈ Icc (π/2) π ∧
      t = (g.X₀ t).re + cot ((g.X₀ t).re / 2)) (hb : R < b) :
    0 < AbelPrefix.transform (fun t => L s t / (t + 4)) R b := by
  have he : Abel.J (slitSine s) (primarySine g) b = ((b + 4) * exp 1) *
      AbelPrefix.transform (fun t => L s t / (t + 4)) R b := by
    rw [Abel.J, AbelPrefix.transform, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [Abel.k, L_sine]
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp
  have hp := J_pos s hX htX hgap hb
  rw [he] at hp
  have hb' := R_pos.trans hb
  exact pos_of_mul_pos_right hp (by positivity)

end Krzyz.Profile
end
end

end SourceProfileAbel

/- Original module Krzyz.Representatives. -/
section SourceRepresentatives

/-!
# One representative per positive component modulo the period

Choose the cut at any zero of
the height. Each node gives exactly one pole in the resulting period.
The corresponding open arcs survive the change of variable by χ and
their integer translates partition the positive set of Im X₀. A zero
may be shared by two adjacent arcs.
-/

open Set
section
noncomputable section
namespace Krzyz.Phase.Graph

variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} (g : Graph a n)

lemma χ_add_zsmul (x : ℝ) (k : ℤ) :
    g.χ (x + k • period n) = g.χ x + k • period n := by
  have hp : Function.Periodic (fun t => g.χ t - t) (period n) := by
    intro t
    simp only [g.translate, add_sub_add_right_eq_sub]
  have he := hp.zsmul k x
  linarith

lemma χ_symm_add_zsmul (q : ℝ) (k : ℤ) :
    g.χ.symm (q + k • period n) = g.χ.symm q + k • period n := by
  apply g.χ.injective
  rw [g.χ.apply_symm_apply, g.χ_add_zsmul, g.χ.apply_symm_apply]

lemma χ_symm_sub_zsmul (q : ℝ) (k : ℤ) :
    g.χ.symm (q - k • period n) = g.χ.symm q - k • period n := by
  simpa only [neg_smul, sub_eq_add_neg] using g.χ_symm_add_zsmul q (-k)

lemma X₀_add_zsmul (q : ℝ) (k : ℤ) :
    g.X₀ (q + k • period n) = g.X₀ q + ↑(k • period n) := by
  simp only [X₀, g.χ_symm_add_zsmul, graphPoint, g.per.zsmul k _, Complex.ofReal_add]
  ring

lemma X₀_im_periodic : Function.Periodic (fun q => (g.X₀ q).im) (period n) := by
  intro q
  have h := g.X₀_add_zsmul q 1
  simp only [one_smul] at h
  simp [h]

/-- Representatives of the physical arcs, anchored at a zero of the height. -/
structure Reps (g : Graph a n) where
  cut : ℝ
  zero : g.w cut = 0
  l : Fin N → ℝ
  u : Fin N → ℝ
  r : Fin N → ℝ
  arc : ∀ i, Arc a n g.w (l i) (u i) (r i)
  node : ∀ i, a.node i * lift n (u i) = 1
  left : ∀ i, cut ≤ l i
  right : ∀ i, r i ≤ cut + period n

lemma exists_zero : ∃ cut, g.w cut = 0 := by
  by_cases h : 0 < g.w 0
  · obtain ⟨l, u, r, ha, -⟩ := g.cover h
    exact ⟨l, ha.zeroLeft⟩
  · exact ⟨0, le_antisymm (not_lt.mp h) (g.nonneg _)⟩

/-- Neither of the two cuts can lie in the interior of a positive arc.
Thus an arbitrary zero may be used, including an isolated zero. -/
theorem exists_reps_at {cut : ℝ} (hz : g.w cut = 0) : ∃ s : g.Reps, s.cut = cut := by
  have hp (i : Fin N) : ∃ l u r : ℝ, Arc a n g.w l u r ∧ a.node i * lift n u = 1 ∧
      cut ≤ l ∧ r ≤ cut + period n := by
    have hu : ‖(a.node i)⁻¹‖ = 1 := by rw [norm_inv, a.unit, inv_one]
    obtain ⟨u, huc, hlift⟩ := exists_lift_Ico g.hn cut hu
    have he : a.node i * lift n u = 1 := by
      rw [hlift, mul_inv_cancel₀]
      exact norm_ne_zero_iff.mp (by rw [a.unit]; exact one_ne_zero)
    obtain ⟨l, r, ha⟩ := g.arc_at (not_regularAt_iff.mpr ⟨i, he⟩)
    refine ⟨l, u, r, ha, he, ?_, ?_⟩
    · exact le_of_not_gt fun h => (ha.positive _ ⟨h, huc.1.trans_lt ha.right⟩).ne' hz
    · exact le_of_not_gt fun h =>
        (ha.positive _ ⟨ha.left.trans huc.2, h⟩).ne' ((g.per cut).trans hz)
  choose l u r ha he hl hr using hp
  exact ⟨⟨cut, hz, l, u, r, ha, he, hl, hr⟩, rfl⟩

theorem nonempty_reps : Nonempty g.Reps := by
  obtain ⟨_, hz⟩ := g.exists_zero
  obtain ⟨s, -⟩ := g.exists_reps_at hz
  exact ⟨s⟩

namespace Reps

variable {g : Graph a n} (s : g.Reps)

def L (i : Fin N) : ℝ := g.χ (s.l i)

def R (i : Fin N) : ℝ := g.χ (s.r i)

def c : ℝ := g.χ s.cut

def pieces (i : Fin N) : Set ℝ := Ioo (s.L i) (s.R i)

lemma L_lt_R (i : Fin N) : s.L i < s.R i :=
  g.χ.strictMono ((s.arc i).left.trans (s.arc i).right)

lemma c_le_L (i : Fin N) : s.c ≤ s.L i := g.χ.monotone (s.left i)

lemma R_le (i : Fin N) : s.R i ≤ s.c + period n := by
  rw [R, c, ← g.translate]
  exact g.χ.monotone (s.right i)

lemma inside (i : Fin N) : s.pieces i ⊆ Ioc s.c (s.c + period n) :=
  fun _ hx => ⟨(s.c_le_L i).trans_lt hx.1, hx.2.le.trans (s.R_le i)⟩

lemma mem_pieces_iff (i : Fin N) (q : ℝ) :
    q ∈ s.pieces i ↔ g.χ.symm q ∈ Ioo (s.l i) (s.r i) := by
  simp only [pieces, L, R, mem_Ioo, OrderIso.lt_symm_apply, OrderIso.symm_apply_lt]

lemma zero_c : (g.X₀ s.c).im = 0 := by
  rw [g.X₀_im, c, g.χ.symm_apply_apply, s.zero]

lemma zero_L (i : Fin N) : (g.X₀ (s.L i)).im = 0 := by
  rw [g.X₀_im, L, g.χ.symm_apply_apply, (s.arc i).zeroLeft]

lemma zero_R (i : Fin N) : (g.X₀ (s.R i)).im = 0 := by
  rw [g.X₀_im, R, g.χ.symm_apply_apply, (s.arc i).zeroRight]

lemma positive {i : Fin N} {q : ℝ} (hq : q ∈ s.pieces i) : 0 < (g.X₀ q).im := by
  rw [g.X₀_im]
  exact (s.arc i).positive _ ((s.mem_pieces_iff i q).mp hq)

lemma u_mem (i : Fin N) : s.u i ∈ Ico s.cut (s.cut + period n) :=
  ⟨(s.left i).trans (s.arc i).left.le, (s.arc i).right.trans_le (s.right i)⟩

lemma u_injective : Function.Injective s.u := by
  intro i j he
  have hi := s.node i
  rw [he] at hi
  exact a.distinct ((inv_eq_of_mul_eq_one_left hi).symm.trans
    (inv_eq_of_mul_eq_one_left (s.node j)))

theorem pairwise : Pairwise (Function.onFun Disjoint s.pieces) := by
  intro i j hne
  refine disjoint_left.mpr fun {q} hi hj => hne (s.u_injective ?_)
  exact ((s.arc i).unique (s.arc j) ((s.mem_pieces_iff i q).mp hi)
    ((s.mem_pieces_iff j q).mp hj)).2.1

/-- Every physical arc is an integer translate of the arc chosen for
the atom at its pole. No ordering of the atoms is assumed. -/
theorem arc_eq_translate {l u r : ℝ} (ha : Arc a n g.w l u r) :
    ∃ (i : Fin N) (k : ℤ), l = s.l i + k • period n ∧
      u = s.u i + k • period n ∧ r = s.r i + k • period n := by
  obtain ⟨i, hi⟩ := not_regularAt_iff.mp ha.pole
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico (period_pos g.hn) u s.cut
  have he : u = s.u i + k • period n := by
    apply sub_eq_iff_eq_add.mp
    apply lift_injOn_Ico g.hn s.cut hk (s.u_mem i)
    exact (((real_lift_periodic g.hn).zsmul k).sub_eq u).trans
      ((inv_eq_of_mul_eq_one_right hi).symm.trans (inv_eq_of_mul_eq_one_right (s.node i)))
  have hb := (s.arc i).translate g.hn g.per k
  rw [← he] at hb
  obtain ⟨hl, hr⟩ := ha.unique_pole hb
  exact ⟨i, k, hl, he, hr⟩

/-- Membership can be checked on the translated physical interval. -/
theorem mem_translate_iff (i : Fin N) (k : ℤ) (q : ℝ) :
    q - k • period n ∈ s.pieces i ↔
      g.χ.symm q ∈ Ioo (s.l i + k • period n) (s.r i + k • period n) := by
  rw [s.mem_pieces_iff, g.χ_symm_sub_zsmul, mem_Ioo, mem_Ioo,
    lt_sub_iff_add_lt, sub_lt_iff_lt_add]

/-- The intervals on the whole inverse-phase line are exactly the translates
of the chosen pieces. -/
theorem positive_iff (q : ℝ) : 0 < (g.X₀ q).im ↔
    ∃ (i : Fin N) (k : ℤ), q - k • period n ∈ s.pieces i := by
  rw [g.X₀_im]
  constructor
  · intro h
    obtain ⟨l, u, r, ha, hm⟩ := g.cover h
    obtain ⟨i, k, hl, -, hr⟩ := s.arc_eq_translate ha
    exact ⟨i, k, (s.mem_translate_iff i k q).mpr (by rw [← hl, ← hr]; exact hm)⟩
  · rintro ⟨i, k, hm⟩
    exact ((s.arc i).translate g.hn g.per k).positive _ ((s.mem_translate_iff i k q).mp hm)

theorem positive_iff_mul (q : ℝ) : 0 < (g.X₀ q).im ↔
    ∃ (i : Fin N) (k : ℤ), q - k * period n ∈ s.pieces i := by
  simpa only [zsmul_eq_mul] using s.positive_iff q

/-- The period determines the shift and the unique pole determines the node. -/
theorem translate_unique {q : ℝ} {i j : Fin N} {k m : ℤ}
    (hi : q - k • period n ∈ s.pieces i) (hj : q - m • period n ∈ s.pieces j) :
    i = j ∧ k = m := by
  have he := (existsUnique_sub_zsmul_mem_Ioc (period_pos g.hn) q s.c).unique
    (s.inside i hi) (s.inside j hj)
  subst m
  exact ⟨of_not_not fun hne => disjoint_left.mp (s.pairwise hne) hi hj, rfl⟩

theorem positive_iff_existsUnique (q : ℝ) : 0 < (g.X₀ q).im ↔
    ∃! b : Fin N × ℤ, q - b.2 • period n ∈ s.pieces b.1 := by
  rw [s.positive_iff]
  constructor
  · rintro ⟨i, k, h⟩
    refine ⟨(i, k), h, fun b hb => ?_⟩
    exact Prod.ext (s.translate_unique hb h).1 (s.translate_unique hb h).2
  · rintro ⟨⟨i, k⟩, h, -⟩
    exact ⟨i, k, h⟩

theorem pairwise_translates : Pairwise (Function.onFun Disjoint
    (fun b : Fin N × ℤ => Ioo (s.L b.1 + b.2 • period n) (s.R b.1 + b.2 • period n))) := by
  intro b b' hne
  refine disjoint_left.mpr fun {q} hb hb' => ?_
  have hp (i : Fin N) (k : ℤ) :
      q ∈ Ioo (s.L i + k • period n) (s.R i + k • period n) ↔ q - k • period n ∈ s.pieces i := by
    rw [pieces, mem_Ioo, mem_Ioo, lt_sub_iff_add_lt, sub_lt_iff_lt_add]
  obtain ⟨hi, hk⟩ := s.translate_unique ((hp b.1 b.2).mp hb) ((hp b'.1 b'.2).mp hb')
  exact hne (Prod.ext hi hk)

/-- Inside the chosen half-open period, only the unshifted pieces occur. -/
theorem positive_iff_of_mem {q : ℝ} (hq : q ∈ Ioc s.c (s.c + period n)) :
    0 < (g.X₀ q).im ↔ ∃ i, q ∈ s.pieces i := by
  constructor
  · intro h
    obtain ⟨i, k, hi⟩ := (s.positive_iff q).mp h
    have he : k = 0 := (existsUnique_sub_zsmul_mem_Ioc (period_pos g.hn) q s.c).unique
      (s.inside i hi) (by simpa using hq)
    exact ⟨i, by simpa [he] using hi⟩
  · rintro ⟨i, hi⟩
    exact s.positive hi

/-- The remainder in the deficit identity is the zero set of the height. -/
theorem remainder_eq :
    Ioc s.c (s.c + period n) \ ⋃ i, s.pieces i =
      {q ∈ Ioc s.c (s.c + period n) | (g.X₀ q).im = 0} := by
  ext q
  simp only [mem_sdiff, mem_iUnion, mem_ofPred_eq]
  refine and_congr_right fun hq => ?_
  rw [← s.positive_iff_of_mem hq, not_lt, g.X₀_im]
  exact ⟨fun h => le_antisymm h (g.nonneg _), fun h => h.le⟩

/-- All exceptional endpoints in (3), including periodic copies. The two
ranges may overlap when the height has isolated zeros. -/
def endpoints : Set ℝ :=
  range (fun b : Fin N × ℤ => s.L b.1 + b.2 • period n) ∪
  range (fun b : Fin N × ℤ => s.R b.1 + b.2 • period n)

theorem countable_endpoints : s.endpoints.Countable :=
  (countable_range _).union (countable_range _)

theorem mem_endpoints_iff (q : ℝ) : q ∈ s.endpoints ↔
    ∃ l u r, Arc a n g.w l u r ∧ (q = g.χ l ∨ q = g.χ r) := by
  constructor
  · rintro (⟨⟨i, k⟩, rfl⟩ | ⟨⟨i, k⟩, rfl⟩)
    · exact ⟨_, _, _, (s.arc i).translate g.hn g.per k, Or.inl (g.χ_add_zsmul _ _).symm⟩
    · exact ⟨_, _, _, (s.arc i).translate g.hn g.per k, Or.inr (g.χ_add_zsmul _ _).symm⟩
  · rintro ⟨l, u, r, ha, he⟩
    obtain ⟨i, k, hl, -, hr⟩ := s.arc_eq_translate ha
    rw [hl, hr, g.χ_add_zsmul, g.χ_add_zsmul] at he
    rcases he with rfl | rfl
    · exact Or.inl ⟨(i, k), rfl⟩
    · exact Or.inr ⟨(i, k), rfl⟩

lemma zero_of_mem_endpoints {q : ℝ} (hq : q ∈ s.endpoints) : (g.X₀ q).im = 0 := by
  rw [g.X₀_im]
  obtain ⟨l, u, r, ha, rfl | rfl⟩ := (s.mem_endpoints_iff q).mp hq
  · rw [g.χ.symm_apply_apply, ha.zeroLeft]
  · rw [g.χ.symm_apply_apply, ha.zeroRight]

end Reps
end Krzyz.Phase.Graph
end
end

end SourceRepresentatives

/- Original module Krzyz.Matching. -/
section SourceMatching

/-!
# Matching primary branches from the positive sets of their traces

The input to the matching argument is equality of the open positivity
sets. The component intervals, including their endpoints, then agree in
the inverse-phase coordinate. Subtracting the two slit branches gives
the analytic data needed by the reflection argument.
-/

open Set Filter Topology Complex
open Krzyz.Slit (upper)

section

noncomputable section
namespace Krzyz.Phase

variable {N n : ℕ} {f X W : ℂ → ℂ} {a : Atoms N f}

/-- Averaging over the roots identifies the model phases on the open upper
half-plane. The computation uses only points of the open unit disk. -/
theorem model_Q_upper (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ upper) :
    Q (modelAtoms hn) n z = Q Profile.atoms 1 z := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have he : lift n z ^ n = lift 1 z := by
    rw [lift, lift, ← exp_nat_mul, Nat.cast_one, div_one]
    congr 1
    field_simp
  have havg := average_kernel hn (lift_disk hn hz)
  rw [he] at havg
  rw [Q, Q, Y, Y]
  congr 2
  rw [Fin.sum_univ_one, Profile.mass_eq, Profile.node_eq, ofReal_one, one_mul]
  simpa only [term, herglotz, modelAtoms, one_mul] using havg

/-- The inverse of the one-atom phase is the primary inverse of the
degree-n model. Its translation law follows from uniqueness after the
phase identification. -/
theorem IsPrimary.model (hW : IsPrimary Profile.atoms 1 W) (hn : 1 ≤ n) :
    IsPrimary (modelAtoms hn) n W := by
  refine ⟨hW.1, ?_⟩
  intro q hq
  obtain ⟨hw, hval, huniq, -⟩ := hW.2 q hq
  refine ⟨hw, (model_Q_upper hn hw).trans hval, ?_, ?_⟩
  · intro z hz he
    exact huniq z hz ((model_Q_upper hn hz).symm.trans he)
  · have hq' : q + (period n : ℂ) ∈ upper := by simpa [upper] using hq
    have hw' : W q + (period n : ℂ) ∈ upper := by simpa [upper] using hw
    apply ((hW.2 _ hq').2.2.1 _ hw' ?_).symm
    rw [← model_Q_upper hn hw', periodic _ hn, model_Q_upper hn hw, hval]

namespace Graph

/-- Assign the trace only outside the open upper half-plane, preserving
the analytic inverse and the period law there. -/
theorem extended_primary (g : Graph a n) (hX : IsPrimary a n X) :
    IsPrimary a n (Slit.extend X g.X₀) := by
  constructor
  · intro q hq
    apply (hX.1 q hq).congr
    filter_upwards [Slit.upper_open.mem_nhds hq] with z hz
    exact (Slit.extend_of_mem X g.X₀ hz).symm
  · intro q hq
    have hq' : q + (period n : ℂ) ∈ upper := by simpa [upper] using hq
    rw [Slit.extend_of_mem _ _ hq, Slit.extend_of_mem _ _ hq']
    exact hX.2 q hq

theorem extended_regular (g : Graph a n) (hX : IsPrimary a n X) :
    DiffContOnCl ℂ (Slit.extend X g.X₀) upper :=
  Slit.diffContOnCl_extend hX.1 (g.X₀_approach hX)

variable {M m : ℕ} {f' : ℂ → ℂ} {d : Atoms M f'} {g : Graph a n} {h : Graph d m}
  {l u r p v q x : ℝ}

private theorem image_positive (ha : Arc a n g.w l u r) (hx : x ∈ Ioo (g.χ l) (g.χ r)) :
    0 < (g.X₀ x).im := by
  rw [g.X₀_im]
  apply ha.positive
  simpa only [mem_Ioo, OrderIso.lt_symm_apply, OrderIso.symm_apply_lt] using hx

private theorem image_included
    (hsame : ∀ t, 0 < (g.X₀ t).im → 0 < (h.X₀ t).im)
    (ha : Arc a n g.w l u r) (hb : Arc d m h.w p v q)
    (hx : x ∈ Ioo (g.χ l) (g.χ r)) (hy : x ∈ Ioo (h.χ p) (h.χ q)) :
    h.χ p ≤ g.χ l ∧ g.χ r ≤ h.χ q := by
  constructor
  · by_contra! hlt
    have hp := hsame _ (image_positive ha ⟨hlt, hy.1.trans hx.2⟩)
    rw [h.X₀_im, h.χ.symm_apply_apply, hb.zeroLeft] at hp
    exact (lt_irrefl _) hp
  · by_contra! hlt
    have hp := hsame _ (image_positive ha ⟨hx.1.trans hy.2, hlt⟩)
    rw [h.X₀_im, h.χ.symm_apply_apply, hb.zeroRight] at hp
    exact (lt_irrefl _) hp

/-- The component intervals coincide. Adjacent components may share an
endpoint, and no relation between the pole positions is needed. -/
theorem image_eq_of_same
    (hsame : ∀ t, 0 < (g.X₀ t).im ↔ 0 < (h.X₀ t).im)
    (ha : Arc a n g.w l u r) (hb : Arc d m h.w p v q)
    (hx : x ∈ Ioo (g.χ l) (g.χ r)) (hy : x ∈ Ioo (h.χ p) (h.χ q)) :
    g.χ l = h.χ p ∧ g.χ r = h.χ q := by
  obtain ⟨h₁, h₂⟩ := image_included (fun t => (hsame t).mp) ha hb hx hy
  obtain ⟨h₃, h₄⟩ := image_included (fun t => (hsame t).mpr) hb ha hy hx
  exact ⟨le_antisymm h₃ h₁, le_antisymm h₂ h₄⟩

private theorem slit_at (g : Graph a n) (hx : 0 < (g.X₀ x).im) :
    ∃ l u r j, Nonempty (g.SlitData l u r j) ∧ x ∈ Ioo (g.χ l) (g.χ r) := by
  rw [g.X₀_im] at hx
  obtain ⟨l, u, r, ha, hin⟩ := g.cover hx
  obtain ⟨j, hj⟩ := not_regularAt_iff.mp ha.pole
  refine ⟨l, u, r, j, ⟨g.slitData ha hj⟩, ?_⟩
  simpa only [mem_Ioo, OrderIso.lt_symm_apply, OrderIso.symm_apply_lt] using hin

private theorem matchingAt
    (hX : IsPrimary a n X) (hW : IsPrimary d m W)
    (hX₀ : ∀ t : ℝ, X t = g.X₀ t) (hW₀ : ∀ t : ℝ, W t = h.X₀ t)
    (hsame : ∀ t, 0 < (g.X₀ t).im ↔ 0 < (h.X₀ t).im) (hx : ((X - W) x).im ≠ 0) :
    ∃ Z, HalfPlane.MatchingAt (X - W) Z x := by
  have hp : 0 < (g.X₀ x).im := by
    by_contra hnp
    have hnq := mt (hsame x).mpr hnp
    have hg : (g.X₀ x).im = 0 := le_antisymm (not_lt.mp hnp) (by rw [g.X₀_im]; exact g.nonneg _)
    have hh : (h.X₀ x).im = 0 := le_antisymm (not_lt.mp hnq) (by rw [h.X₀_im]; exact h.nonneg _)
    exact hx (by rw [Pi.sub_apply, hX₀, hW₀, sub_im, hg, hh, sub_zero])
  obtain ⟨l, u, r, j, ⟨s⟩, hs⟩ := g.slit_at hp
  obtain ⟨p, v, q, i, ⟨s'⟩, hs'⟩ := h.slit_at ((hsame x).mp hp)
  obtain ⟨hl, hr⟩ := image_eq_of_same hsame s.arc s'.arc hs hs'
  refine ⟨s.Z - s'.Z, s.diffContOnCl.sub s'.diffContOnCl, ?_, ?_, ?_,
    (s.germs hX hs).sub (s'.germs hW hs')⟩
  · obtain ⟨B, -, hB⟩ := s.bounded
    obtain ⟨C, -, hC⟩ := s'.bounded
    refine ⟨B + C, fun z hz => (abs_im_le_norm _).trans ?_⟩
    exact (norm_sub_le _ _).trans (add_le_add (hB z (le_of_lt hz)) (hC z (le_of_lt hz)))
  · intro y
    rw [Pi.sub_apply, sub_im, s.im_trace, s'.im_trace, ← hl, ← hr]
    by_cases hy : y ∈ Ioo (g.χ l) (g.χ r)
    · right
      rw [ite_eq_left hy, ite_eq_left hy, Pi.sub_apply, hX₀, hW₀, sub_im]
      ring
    · left
      rw [ite_eq_right hy, ite_eq_right hy, sub_zero]
  · refine ⟨g.χ l, ?_⟩
    rw [Pi.sub_apply, sub_im, s.im_trace, s'.im_trace, ← hl, ← hr]
    simp

/-- Matched branches for graphs whose positive sets agree. Only the
boundary imaginary parts need have the indicated common period. -/
theorem matched_of_same (g : Graph a n) (h : Graph d m)
    (hX : IsPrimary a n X) (hW : IsPrimary d m W)
    (hper : Function.Periodic (fun t => (h.X₀ t).im) (period n))
    (hsame : ∀ t, 0 < (g.X₀ t).im ↔ 0 < (h.X₀ t).im) :
    HalfPlane.Matched (Slit.extend X g.X₀ - Slit.extend W h.X₀) (period n) := by
  refine ⟨period_pos g.hn, ?_, (g.extended_regular hX).sub (h.extended_regular hW), ?_, ?_⟩
  · intro y
    simp only [Pi.sub_apply, sub_im, Slit.extend_ofReal]
    exact congrArg₂ (· - ·) (g.X₀_im_periodic y) (hper y)
  · obtain ⟨B, hB⟩ := g.displacement hX
    obtain ⟨C, hC⟩ := h.displacement hW
    refine ⟨B + C, fun z hz => (abs_im_le_norm _).trans ?_⟩
    rw [Pi.sub_apply, Slit.extend_of_mem _ _ hz, Slit.extend_of_mem _ _ hz,
      ← sub_sub_sub_cancel_right (X z) (W z) z]
    exact (norm_sub_le _ _).trans (add_le_add (hB z hz) (hC z hz))
  · exact fun _ hx => matchingAt (g.extended_primary hX) (h.extended_primary hW)
      (Slit.extend_ofReal _ _) (Slit.extend_ofReal _ _) hsame hx

/-- The analytic matching conclusion of Selected.matchArcs from the equality
of the open positivity sets. Neither the number of atoms nor a separate
pairing of slit endpoints is assumed. -/
theorem matchArcs (g : Graph a n) (h : Graph Profile.atoms 1)
    (hsame : ∀ t, 0 < (g.X₀ t).im ↔ 0 < (h.X₀ t).im) :
    ∃ X W, IsPrimary a n X ∧ IsPrimary (modelAtoms g.hn) n W ∧
      HalfPlane.Matched (X - W) (period n) := by
  obtain ⟨X, hX⟩ := primary a g.hn
  obtain ⟨W, hW⟩ := primary Profile.atoms (show 1 ≤ 1 from le_rfl)
  have hper : Function.Periodic (fun t => (h.X₀ t).im) (period n) := by
    rw [show period n = n * period 1 by simp [period, mul_comm]]
    exact h.X₀_im_periodic.nat_mul n
  exact ⟨_, _, g.extended_primary hX, (h.extended_primary hW).model g.hn,
    g.matched_of_same h hX hW hper hsame⟩

/-- The matched-interval input of §7 forces every selected mass. -/
theorem match_mass_of_same (g : Graph a n) (h : Graph Profile.atoms 1)
    (hsame : ∀ t, 0 < (g.X₀ t).im ↔ 0 < (h.X₀ t).im) :
    ∀ j, a.mass j = 1 / (n : ℝ) := by
  obtain ⟨_, _, hX, hW, hm⟩ := g.matchArcs h hsame
  exact recover_masses g.hn hX hW hm

end Graph
end Krzyz.Phase
end
end

end SourceMatching

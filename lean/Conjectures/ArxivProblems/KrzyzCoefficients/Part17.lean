import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Conjectures.ArxivProblems.KrzyzCoefficients.Part16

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

/- Original module Krzyz.Radial. -/
section SourceRadial

/-!
# The radial variables for the model phase

The variable q is in the closed upper half-plane. Translation by
−i log t with 0 < t ≤ 1 contracts exp(iq) by the factor t.
-/

open Set Complex
section
noncomputable section
namespace Krzyz.Abel

def z (q : ℂ) : ℂ := Complex.exp (I * q)

def w (X : ℂ → ℂ) (q : ℂ) : ℂ := z (X q)

def V (X : ℂ → ℂ) (q : ℂ) : ℂ :=
  Complex.sin (X q) - I * (Real.exp 1 : ℂ) * Complex.cos q - I

def v (X : ℂ → ℂ) (q : ℂ) : ℂ := I * V X q

def radial (q : ℂ) (t : ℝ) : ℂ := q - Real.log t * I

def T (u : ℝ) : ℝ := u * Real.exp ((1 - u) / (1 + u))

def U (X : ℂ → ℂ) (r : ℝ) : ℝ :=
  if r = 0 then 0 else ‖w X (radial (Real.pi : ℂ) r)‖

def quotient (u : ℝ) : ℝ := Real.exp ((u - 1) / (1 + u))

/-- The values of X on the boundary are included in these identities. -/
structure ModelInverse (X : ℂ → ℂ) : Prop where
  primary : Phase.IsPrimary Profile.atoms 1 X
  cont : ContinuousOn X (closure Slit.upper)
  height : ∀ q : ℂ, 0 ≤ q.im → 0 ≤ (X q).im
  value : ∀ q : ℂ, 0 ≤ q.im → Phase.Q Profile.atoms 1 (X q) = q
  regular : ∀ q : ℂ, 0 ≤ q.im → Phase.RegularAt Profile.atoms 1 (X q)
  pi : X (Real.pi : ℂ) = (Real.pi : ℂ)
  arc : ∀ t ∈ Icc (0 : ℝ) Real.pi, (X t).re ∈ Icc 0 Real.pi

end Krzyz.Abel
end
end

end SourceRadial

/- Original module Krzyz.Primitive. -/
section SourcePrimitive

/-!
# The interval primitive formula

Subtract only the real part of the boundary value at `x`, then divide
by the slit root `B`. The new boundary value at `x` is the real number
`-J x / W l r x`, so the boundary Cauchy identity applies to an ordinary
integral. Its interior and exterior parts yield (C). Taking the original
function to be the constant `-i` also gives the unit mass of the density.
-/

open Set MeasureTheory Filter Topology Bornology Asymptotics

section

noncomputable section
namespace Krzyz.Average

variable {l r x : ℝ} {L J : ℝ → ℝ} {C : ℂ → ℂ}

private def datum (L J : ℝ → ℝ) (t : ℝ) : ℂ :=
  (L t : ℂ) - (J t : ℂ) * Complex.I

private lemma weight_ne_zero (hx : x ∈ Ioo l r) : W l r x ≠ 0 :=
  (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))).ne'

private def line (l r x : ℝ) (L J : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((datum L J t - (L x : ℂ)) / B l r t).im / (t - x)

/-- The singularities at the endpoints have order at most one half.
The linear estimate at `x` controls the approach to the real value there. -/
private lemma line_integral (hx : x ∈ Ioo l r) (ha : AnalyticOnNhd ℂ C Slit.upper)
    (hb : ∃ M : ℝ, ∀ z ∈ Slit.upper, ‖C z‖ ≤ M)
    (hlim : ∀ t : ℝ, Tendsto C (𝓝[Slit.upper] (t : ℂ)) (𝓝 (datum L J t)))
    (hpt : (fun z => C z - datum L J x) =O[𝓝[Slit.upper] (x : ℂ)] (fun z => ‖z - x‖)) :
    Integrable (line l r x L J) ∧
      (∫ t, line l r x L J t) = Real.pi * (-J x / W l r x) := by
  let F := fun z : ℂ => (C z - (L x : ℂ)) / B l r z
  let f := fun t : ℝ => (datum L J t - (L x : ℂ)) / B l r t
  have hF : AnalyticOnNhd ℂ F Slit.upper := fun z hz =>
    ((ha z hz).sub analyticAt_const).div (analyticOnNhd_B l r z hz) (B_ne_zero l r hz)
  have hl (t : ℝ) (ht : t ∉ ({l, r} : Finset ℝ)) (_ : t ≠ x) :
      Tendsto F (𝓝[Slit.upper] (t : ℂ)) (𝓝 (f t)) := by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    exact ((hlim t).sub_const _).div (tendsto_B_ofReal l r t) (B_ne_zero_ofReal ht.1 ht.2)
  have he (t : ℝ) (ht : t ∈ ({l, r} : Finset ℝ)) (_ : t ≠ x) :
      ∃ a : ℝ, -1 < a ∧ F =O[𝓝[Slit.upper] (t : ℂ)] (fun z => ‖z - t‖ ^ a) := by
    have hi : (fun z => (B l r z)⁻¹) =O[𝓝 (t : ℂ)] (fun z => ‖z - t‖ ^ (-1 / 2 : ℝ)) := by
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact isBigO_inv_B_left (hx.1.trans hx.2)
      · exact isBigO_inv_B_right (hx.1.trans hx.2)
    refine ⟨-1 / 2, by norm_num, ?_⟩
    have hn := ((hlim t).sub_const (L x : ℂ)).isBigO_one ℝ
    simpa only [F, div_eq_mul_inv, one_mul] using hn.mul (hi.mono nhdsWithin_le_nhds)
  have hd : F =O[cobounded ℂ ⊓ 𝓟 Slit.upper] (fun z => ‖z‖⁻¹) := by
    obtain ⟨M, hM⟩ := hb
    have hC : C =O[cobounded ℂ ⊓ 𝓟 Slit.upper] (fun _ => (1 : ℝ)) := by
      apply IsBigO.of_bound M
      rw [eventually_inf_principal]
      exact Eventually.of_forall fun z hz => by simpa using hM z hz
    have hn := hC.sub (isBigO_const_one ℝ (L x : ℂ) _)
    simpa only [F, div_eq_mul_inv, one_mul] using
      hn.mul ((isBigO_inv_B l r).mono inf_le_left)
  let q : ℝ := -J x / W l r x
  have hq : datum L J x - (L x : ℂ) = (q : ℂ) * B l r x := by
    rw [B_of_mem_Ioo hx, ← mul_assoc, ← Complex.ofReal_mul,
      show q * W l r x = -J x from div_mul_cancel₀ _ (weight_ne_zero hx)]
    simp [datum]
  have hp : (fun z => F z - (q : ℂ)) =O[𝓝[Slit.upper] (x : ℂ)]
      (fun z => ‖z - x‖ ^ (1 : ℝ)) := by
    have hi := (tendsto_B_ofReal l r x).inv₀ (B_ne_zero_ofReal hx.1.ne' hx.2.ne)
    have hn := hpt.sub ((isBigO_B_sub hx).const_mul_left (q : ℂ))
    apply (hn.mul (hi.isBigO_one ℝ)).congr'
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hnum : C z - datum L J x - (q : ℂ) * (B l r z - B l r x) =
          C z - (L x : ℂ) - (q : ℂ) * B l r z := by
        linear_combination -hq
      rw [hnum, ← div_eq_mul_inv, sub_div, mul_div_cancel_right₀ _ (B_ne_zero l r hz)]
    · exact Eventually.of_forall fun z => by simp only [mul_one, Real.rpow_one]
  exact Slit.boundary_cauchy_point (f := f) hF {l, r} hl he hd zero_lt_one hp

private lemma line_inside (x : ℝ) (L J : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo l r) :
    line l r x L J t = -((L t - L x) / ((t - x) * W l r t)) := by
  rw [line, B_of_mem_Ioo ht, div_mul_eq_div_div, Complex.div_I, Complex.neg_im,
    Complex.mul_I_im, Complex.div_ofReal_re, neg_div, div_mul_eq_div_div_swap]
  simp [datum]

/-- On both exterior rays the sign of the trace agrees with `t - x`. -/
private lemma line_outside (hx : x ∈ Ioo l r) (L J : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ outside l r) :
    W l r x / Real.pi * line l r x L J t =
      -(density l r x t * J t) := by
  have hi : (datum L J t - (L x : ℂ)).im = -J t := by
    simp [datum]
  rw [line, B_ofReal (hx.1.trans hx.2).le, traceB, density]
  rcases ht with ht | ht
  · have htx : t < x := lt_trans ht hx.1
    rw [ite_eq_left (show t < l from ht), ← Complex.ofReal_neg, Complex.div_ofReal_im, hi,
      abs_of_pos (sub_pos.mpr htx), ← neg_sub x t]
    simp only [div_eq_mul_inv, mul_inv, inv_neg]
    ring
  · have hxt : x < t := lt_trans hx.2 ht
    rw [ite_eq_right (hx.1.trans hxt).not_gt, ite_eq_left (show r < t from ht),
      Complex.div_ofReal_im, hi, abs_of_neg (sub_neg.mpr hxt), neg_sub]
    simp only [div_eq_mul_inv, mul_inv]
    ring

private lemma split_line (h : Integrable (line l r x L J))
    (hz : (∫ t, line l r x L J t) = Real.pi * (-J x / W l r x)) :
    IntegrableOn (fun t => (L t - L x) / ((t - x) * W l r t)) (Ioo l r) ∧
    (∫ t in outside l r, line l r x L J t) = Real.pi * (-J x / W l r x) +
      (∫ t in Ioo l r, (L t - L x) / ((t - x) * W l r t)) := by
  have he : EqOn (line l r x L J)
      (fun t => -((L t - L x) / ((t - x) * W l r t))) (Ioo l r) :=
    fun _ ht => line_inside x L J ht
  constructor
  · refine h.integrableOn.neg.congr_fun ?_ measurableSet_Ioo
    intro t ht
    rw [Pi.neg_apply, he ht, neg_neg]
  have ho : (Icc l r)ᶜ = outside l r := by
    ext t
    simp only [outside, mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]
  have hs := integral_add_compl (s := Icc l r) measurableSet_Icc h
  rw [ho, integral_Icc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo he,
    integral_neg, hz] at hs
  linarith only [hs]

/-- Formula (C). The only rate of approach required is at the chosen
interior point. No normalization of the exterior density is assumed. -/
theorem primitive (hx : x ∈ Ioo l r) (ha : AnalyticOnNhd ℂ C Slit.upper)
    (hb : ∃ M : ℝ, ∀ z ∈ Slit.upper, ‖C z‖ ≤ M)
    (hlim : ∀ t : ℝ, Tendsto C (𝓝[Slit.upper] (t : ℂ))
      (𝓝 ((L t : ℂ) - (J t : ℂ) * Complex.I)))
    (hpt : (fun z => C z - ((L x : ℂ) - (J x : ℂ) * Complex.I))
      =O[𝓝[Slit.upper] (x : ℂ)] (fun z => ‖z - x‖)) :
    IntegrableOn (fun t => (L t - L x) / ((t - x) * W l r t)) (Ioo l r) ∧
    J x - H l r J x = W l r x / Real.pi *
      (∫ t in Ioo l r, (L t - L x) / ((t - x) * W l r t)) := by
  obtain ⟨hi, hz⟩ := line_integral (L := L) (J := J) hx ha hb hlim hpt
  obtain ⟨hi', he⟩ := split_line hi hz
  have ho : EqOn (fun t => density l r x t * J t)
      (fun t => -(W l r x / Real.pi * line l r x L J t)) (outside l r) := by
    intro t ht
    simp only [line_outside hx L J ht, neg_neg]
  have hm' : MeasurableSet (outside l r) := measurableSet_Iio.union measurableSet_Ioi
  refine ⟨hi', ?_⟩
  rw [H, ite_eq_left hx, setIntegral_congr_fun hm' ho, integral_neg,
    integral_const_mul, he]
  field_simp [weight_ne_zero hx, Real.pi_ne_zero]
  ring

/-- The average is normalized. This is (C) with the constant primitive `-i`. -/
theorem primitive_mass (hx : x ∈ Ioo l r) :
    IntegrableOn (density l r x) (outside l r) ∧
      (∫ t in outside l r, density l r x t) = 1 := by
  have hp := primitive (C := fun _ => -Complex.I) (L := fun _ => 0) (J := fun _ => 1)
    hx (fun _ _ => analyticAt_const) ⟨1, fun _ _ => by simp⟩
    (fun _ => by
      simp only [Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_sub]
      exact tendsto_const_nhds)
    (by
      apply IsBigO.of_bound 0
      exact Eventually.of_forall fun _ => by simp)
  have hm : (∫ t in outside l r, density l r x t) = 1 := by
    have h := hp.2
    simp only [H, ite_eq_left hx, mul_one, sub_self, zero_div, integral_zero,
      mul_zero, sub_eq_zero] at h
    exact h.symm
  refine ⟨?_, hm⟩
  by_contra hn
  exact zero_ne_one ((integral_undef hn).symm.trans hm)

end Krzyz.Average
end
end

end SourcePrimitive

/- Original module Krzyz.ProfilePrimitive. -/
section SourceProfilePrimitive

/-!
# The model primitive for the interval comparison

The two sines have the same real trace over the central slit. Their
real parts cancel there, while the imaginary trace of the slit sine
contributes exactly the restricted model height. The radial bound for V
controls the primary sine after subtracting the growing cosine term.
-/

open Set Filter Topology Complex ComplexConjugate Asymptotics MeasureTheory
open scoped Real

section
noncomputable section
namespace Krzyz.Profile

open Krzyz.Phase
open Krzyz.Slit (upper)
open Krzyz.Average (W H)

variable {g : Graph atoms 1} (s : g.SlitData (-(π / 2)) 0 (π / 2) 0)
  {X : ℂ → ℂ} {l r t x : ℝ}

/-- The real boundary value of the sum of the two model holomorphic functions. -/
def L (t : ℝ) : ℝ :=
  ((sin (s.Z t)).re - (sin (g.X₀ t)).re) / Real.exp 1

theorem hasDerivAt_L (t : ℝ) :
    HasDerivAt (L s) (((cos (s.Z t)).re - (cos (g.X₀ t)).re) / Real.exp 1) t := by
  have hz := reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_sin_Z₀ s t)
  have hx := reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_sin_X₀ g t)
  have h := (hz.sub hx).div_const (Real.exp 1)
  simp only [reCLM_apply, sub_re, sub_sub_sub_cancel_right] at h
  exact h

theorem L_continuous : Continuous (L s) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_L s t).continuousAt

theorem L_zero (ht : t ∈ Icc (-R) R) : L s t = 0 := by
  rw [← slit_χ_left g, ← slit_χ_right g] at ht
  rw [L, s.boundary t ht, sin_conj, conj_re, sub_self, zero_div]

theorem L_right (ht : R < t) :
    L s t = (Real.sin (s.Z t).re - (sin (g.X₀ t)).re) / Real.exp 1 := by
  rw [L, Profile.sin_re, (Z_right s ht).1, Real.cosh_zero, mul_one]

theorem hasDerivAt_L_right (ht : R < t) :
    HasDerivAt (L s) ((Real.cos (s.Z t).re - (cos (g.X₀ t)).re) / Real.exp 1) t := by
  have hd := hasDerivAt_L s t
  rwa [Profile.cos_re, (Z_right s ht).1, Real.cosh_zero, mul_one] at hd

private lemma L_neg_right (ht : R < t) : L s (-t) = -L s t := by
  have he : g.χ.symm (-t) = -g.χ.symm t := by
    apply g.χ.injective
    rw [OrderIso.apply_symm_apply, chi_odd, OrderIso.apply_symm_apply]
  have hx : g.X₀ (-t) = -conj (g.X₀ t) := by
    apply Complex.ext <;> simp [Graph.X₀, he, graphPoint, graph_w_even]
  rw [L, L, Z_neg_right s ht, hx, sin_neg, sin_neg, sin_conj, neg_re, neg_re, conj_re]
  ring

theorem L_odd (t : ℝ) : L s (-t) = -L s t := by
  by_cases hr : R < t
  · exact L_neg_right s hr
  by_cases hl : t < -R
  · simpa only [neg_neg] using (congrArg Neg.neg (L_neg_right s (lt_neg.mp hl))).symm
  rw [L_zero s (t := t) ⟨not_lt.mp hl, not_lt.mp hr⟩,
    L_zero s (t := -t) ⟨neg_le_neg (not_lt.mp hr), neg_le.mp (not_lt.mp hl)⟩, neg_zero]

/-- The restricted height appears with a negative sign from the conjugate branch. -/
theorem sin_Z_height (t : ℝ) :
    (sin (s.Z t)).im / Real.exp 1 = -(Ioo (-R) R).indicator (ψ g) t := by
  by_cases ht : t ∈ Ioo (-R) R
  · rw [indicator_of_mem ht]
    rw [← slit_χ_left g, ← slit_χ_right g] at ht
    rw [s.boundary _ (Ioo_subset_Icc_self ht), sin_conj, conj_im, neg_div, ψ]
  have hi := s.im_trace t
  rw [slit_χ_left, slit_χ_right, ite_eq_right ht] at hi
  rw [indicator_of_notMem ht, Profile.sin_im, hi, Real.sinh_zero, mul_zero, zero_div, neg_zero]

/-! ## The holomorphic sum and its estimates -/

private def joint (X : ℂ → ℂ) (z : ℂ) : ℂ :=
  I * cos z + (sin (s.Z z) - sin (X z)) / (Real.exp 1 : ℂ)

private lemma joint_analytic (hX : IsPrimary atoms 1 X) :
    AnalyticOnNhd ℂ (joint s X) upper :=
  fun z hz => (analyticAt_const.mul Complex.analyticAt_cos).add
    (((sin_Z_analytic s z hz).sub (sin_X_analytic hX z hz)).div_const)

private lemma joint_radial (X : ℂ → ℂ) (z : ℂ) :
    joint s X z = (sin (s.Z z) - Abel.V X z - I) / (Real.exp 1 : ℂ) := by
  have hn : (Real.exp 1 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  rw [joint, Abel.V]
  field_simp
  ring

private lemma majorant_bound {y : ℝ} (hy : 0 ≤ y) :
    Abel.majorant y ≤ |Abel.C| + |Real.exp 1 - 1 - Abel.C| := by
  have h (a u : ℝ) (hu : u ≤ 0) : a * Real.exp u ≤ |a| :=
    (mul_le_mul_of_nonneg_right (le_abs_self a) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg a) (Real.exp_le_one_iff.mpr hu))
  exact add_le_add (h _ _ (neg_nonpos.mpr hy)) (h _ _ (by linarith))

private lemma joint_bound (hv : Abel.Bounds (Abel.V X)) :
    ∃ M : ℝ, ∀ z ∈ upper, ‖joint s X z‖ ≤ M := by
  obtain ⟨B, -, hB⟩ := s.bounded
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) B).exists_bound_of_continuousOn
    Complex.continuous_sin.continuousOn
  refine ⟨(A + (|Abel.C| + |Real.exp 1 - 1 - Abel.C|) + 1) / ‖(Real.exp 1 : ℂ)‖, ?_⟩
  intro z hz
  have hi : 0 ≤ z.im := (show 0 < z.im from hz).le
  have hsin := hA (s.Z z) (by rw [Metric.mem_closedBall, dist_zero_right]; exact hB z hi)
  have hV := (hv.norm z.re z.im hi).trans (majorant_bound hi)
  rw [re_add_im] at hV
  rw [joint_radial, norm_div]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add hsin hV)) norm_I.le)) (norm_nonneg _)

private lemma joint_trace (t : ℝ) :
    I * cos (t : ℂ) + (sin (s.Z t) - sin (g.X₀ t)) / (Real.exp 1 : ℂ) =
      (L s t : ℂ) - (((ψ g t - Real.cos t) + (Ioo (-R) R).indicator (ψ g) t : ℝ) : ℂ) * I := by
  apply Complex.ext
  · rw [add_re, I_mul_re, cos_ofReal_im, div_ofReal_re, sub_re, sub_re, ofReal_re,
      mul_I_re, ofReal_im, L]
    ring
  · rw [add_im, I_mul_im, cos_ofReal_re, div_ofReal_im, sub_im, sub_im, ofReal_im,
      mul_I_im, ofReal_re, sub_div, sin_Z_height]
    unfold ψ
    ring

private lemma joint_limit (hX : IsPrimary atoms 1 X) (t : ℝ) :
    Tendsto (joint s X) (𝓝[upper] (t : ℂ))
      (𝓝 ((L s t : ℂ) - (((ψ g t - Real.cos t) +
        (Ioo (-R) R).indicator (ψ g) t : ℝ) : ℂ) * I)) := by
  rw [← joint_trace s]
  exact (((Complex.continuous_cos.tendsto (t : ℂ)).mono_left nhdsWithin_le_nhds).const_mul I).add
    (((sin_Z_limit s t).sub (sin_X_limit g hX t)).div_const _)

private lemma joint_linear (hX : IsPrimary atoms 1 X) (t : ℝ) :
    (fun z => joint s X z - ((L s t : ℂ) - (((ψ g t - Real.cos t) +
      (Ioo (-R) R).indicator (ψ g) t : ℝ) : ℂ) * I))
      =O[𝓝[upper] (t : ℂ)] (fun z => ‖z - t‖) := by
  rw [← joint_trace s]
  have hc := ((Complex.hasDerivAt_cos (t : ℂ)).isBigO_sub.norm_right.mono
    (nhdsWithin_le_nhds (s := upper))).const_mul_left I
  have hs := ((sin_Z_linear s t).sub (sin_X_linear g hX t)).const_mul_left
    ((Real.exp 1 : ℂ)⁻¹)
  apply (hc.add hs).congr' _ (EventuallyEq.refl _ _)
  filter_upwards with z
  simp only [joint, Graph.SlitData.Z₀]
  ring

/-- Formula (C) on any bounded open interval, with the restricted profile
added to F. The linear estimate holds even at either model endpoint. -/
theorem primitive (hX : IsPrimary atoms 1 X) (hv : Abel.Bounds (Abel.V X))
    (hx : x ∈ Ioo l r) :
    IntegrableOn (fun t => (L s t - L s x) / ((t - x) * W l r t)) (Ioo l r) ∧
    (ψ g x - Real.cos x) + (Ioo (-R) R).indicator (ψ g) x -
      H l r (fun y => (ψ g y - Real.cos y) + (Ioo (-R) R).indicator (ψ g) y) x =
      W l r x / π * (∫ t in Ioo l r, (L s t - L s x) / ((t - x) * W l r t)) :=
  Average.primitive (L := L s)
    (J := fun y => (ψ g y - Real.cos y) + (Ioo (-R) R).indicator (ψ g) y)
    hx (joint_analytic s hX) (joint_bound s hv) (joint_limit s hX) (joint_linear s hX x)

end Krzyz.Profile
end
end

end SourceProfilePrimitive

/- Original module Krzyz.GapEstimates. -/
section SourceGapEstimates

/-!
# Numerical bounds near a model gap in §5

For the height comparison one only needs an upper bound on the displacement
from x to q. For the real root ξ, comparing the cotangent to its elementary
upper bound gives a quadratic inequality on the whole relevant range.
-/

open Set Real
section
noncomputable section
namespace Krzyz.Gap

variable {x y ξ q : ℝ}

/-- Doubling the angle in a lower bound for sin(5/8) gives the cosine bound. -/
lemma cos_five_fourths_lt : cos (5 / 4) < exp (-1) := by
  have hs : 7 / 12 < sin (5 / 8) := by
    linarith [sin_gt_sub_cube (show (0 : ℝ) < 5 / 8 by norm_num)]
  have hc : cos (5 / 4) < 1 / 3 := by
    rw [show (5 / 4 : ℝ) = 2 * (5 / 8) by norm_num, cos_two_mul_eq_one_sub]
    nlinarith [sq_nonneg (sin (5 / 8) - 7 / 12)]
  rw [exp_neg, ← one_div]
  exact hc.trans (one_div_lt_one_div_of_lt (exp_pos 1) exp_one_lt_three)

/-- A point within 3/10 of the right model endpoint has x > 5/4
since the displacement y sin(x) / sinh(y) is at most one. -/
theorem cos_lt_of_near_end (hx : x ∈ Icc 0 (π / 2)) (hy : 0 < y)
    (hq : 1 + π / 2 - 3 / 10 ≤ x + y * sin x / sinh y) :
    cos x < exp (-1) := by
  have hs : y * sin x / sinh y ≤ 1 := by
    rw [div_le_one (sinh_pos_iff.mpr hy)]
    exact (mul_le_of_le_one_right hy.le (sin_le_one x)).trans (self_le_sinh_iff.mpr hy.le)
  have hxl : 5 / 4 < x := by linarith [pi_gt_d2]
  have hxr : x ≤ π := by linarith [hx.2, pi_pos]
  exact (cos_lt_cos_of_nonneg_of_le_pi (by norm_num) hxr hxl).trans cos_five_fourths_lt

/-- The exact algebraic margin at height one is positive since e² > 7. -/
theorem height_one_margin : 3 / 7 < 1 - exp (-1) * cosh 1 := by
  have he : 8 / 3 < exp 1 := by linarith [exp_one_gt_d9]
  have he' : 7 < exp 1 ^ 2 := by nlinarith
  have he0 := exp_pos 1
  rw [cosh_eq, exp_neg]
  field_simp
  linarith

/-- When both height and cosine are bounded by the height-one values,
the derivative contribution from the primary branch exceeds 3/7. -/
theorem primary_margin (hy : y ∈ Icc 0 1) (hx : cos x ≤ exp (-1)) :
    3 / 7 < 1 - cos x * cosh y := by
  have hcy : cosh y ≤ cosh 1 := cosh_le_cosh.mpr (by
    rw [abs_of_nonneg hy.1, abs_one]; exact hy.2)
  exact height_one_margin.trans_le
    (sub_le_sub_left (mul_le_mul hx hcy (cosh_pos _).le (exp_pos _).le) _)

/-- For q ≥ π the real branch solving q = ξ + cot(ξ / 2)
in the first quadrant lies below 9/10. -/
theorem root_lt (hξ : ξ ∈ Ioo 0 (π / 2)) (hq : π ≤ q)
    (he : q = ξ + cot (ξ / 2)) : ξ < 9 / 10 := by
  have h0 := hξ.1
  have ht := lt_tan (half_pos h0) (show ξ / 2 < π / 2 by linarith [hξ.2, pi_pos])
  have hcot : cot (ξ / 2) < 2 / ξ := by
    rw [← tan_inv_eq_cot, show 2 / ξ = (ξ / 2)⁻¹ by field_simp]
    exact (inv_lt_inv₀ ((half_pos h0).trans ht) (half_pos h0)).mpr ht
  by_contra! hge
  have hupper : ξ ≤ 20 / 9 := by linarith [hξ.2, pi_lt_four]
  have hb : ξ + 2 / ξ ≤ 9 / 10 + 20 / 9 := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hge) (sub_nonneg.mpr hupper)]
  linarith [pi_gt_d2]

/-- The contribution from the real branch is bounded by ξ²/2. -/
theorem real_margin (hξ : ξ ∈ Ioo 0 (π / 2)) (hq : π ≤ q)
    (he : q = ξ + cot (ξ / 2)) : 1 - cos ξ < 81 / 200 := by
  have hb := root_lt hξ hq he
  have hs : 0 < sin (ξ / 2) :=
    sin_pos_of_pos_of_lt_pi (half_pos hξ.1) (by linarith [hξ.2, pi_pos])
  have hs' : sin (ξ / 2) < 9 / 20 := by linarith [sin_lt (half_pos hξ.1)]
  have hc := cos_two_mul_eq_one_sub (ξ / 2)
  rw [show 2 * (ξ / 2) = ξ by ring] at hc
  nlinarith

/-- Positivity from the two margins in the short overlap. -/
theorem slope_of_margins (hp : 3 / 7 < 1 - cos x * cosh y)
    (hr : 1 - cos ξ < 81 / 200) :
    0 < (1 - cos x * cosh y) / exp 1 - (1 - cos ξ) / exp 1 :=
  sub_pos.mpr (div_lt_div_of_pos_right (by linarith) (exp_pos _))

/-- In the open gap only the sign of cos ξ is needed. -/
theorem slope_in_gap {A : ℝ} (ha : 1 / exp 1 ≤ A) (hξ : ξ ∈ Ioo 0 (π / 2)) :
    0 < A - (1 - cos ξ) / exp 1 := by
  have hc := cos_pos_of_mem_Ioo (show ξ ∈ Ioo (-(π / 2)) (π / 2) from
    ⟨by linarith [hξ.1, pi_pos], hξ.2⟩)
  exact sub_pos.mpr ((div_lt_div_of_pos_right (sub_lt_self 1 hc) (exp_pos _)).trans_le ha)

end Krzyz.Gap
end
end

end SourceGapEstimates

/- Original module Krzyz.GapProfile. -/
section SourceGapProfile

/-!
# Positive derivative on the short overlap at the far end of a gap

At the reflected point q′ = 2π − q the height equation and the bound
on displacement force y < 1. The primary contribution then dominates
the contribution from the real inverse. Only the indicated equations
for the roots are needed.
-/

open Set Real
section
noncomputable section
namespace Krzyz.Gap

open Krzyz.Profile (shape R)

variable {x y q ξ : ℝ}

/-- A point within 3/10 of the endpoint cannot have height at least one. -/
theorem height_lt_one (hx : x ∈ Icc 0 (π / 2)) (hy : 0 < y) (hxy : cos x = shape y)
    (hq : R - 3 / 10 ≤ x + y * sin x / sinh y) : y < 1 := by
  have hc := cos_lt_of_near_end hx hy hq
  have hs : shape 1 = exp (-1) := by rw [shape, div_one, cosh_sub_sinh]
  by_contra! h
  have hh := Profile.shape_strictMonoOn.monotoneOn (show (1 : ℝ) ∈ Ioi 0 from Set.mem_Ioi.mpr zero_lt_one)
    (show y ∈ Ioi 0 from hy) h
  rw [hs, ← hxy] at hh
  exact hc.not_ge hh

/-- Lower bound for the primary term e A* at the reflected point. -/
theorem primary_near_end (hx : x ∈ Icc 0 (π / 2)) (hy : 0 < y)
    (hxy : cos x = shape y) (hq : R - 3 / 10 ≤ x + y * sin x / sinh y) :
    3 / 7 < 1 - cos x * cosh y :=
  primary_margin ⟨hy.le, (height_lt_one hx hy hxy hq).le⟩ (cos_lt_of_near_end hx hy hq).le

/-- Positivity in the last subinterval in §5, using the scalar root equations. -/
theorem slope_near_end (hq : q ∈ Icc (2 * π - R) (2 * π - R + 3 / 10))
    (hx : x ∈ Icc 0 (π / 2)) (hy : 0 < y)
    (hxy : cos x = shape y) (hcoord : 2 * π - q = x + y * sin x / sinh y)
    (hξ : ξ ∈ Ioo 0 (π / 2)) (hroot : q = ξ + cot (ξ / 2)) :
    0 < (1 - cos x * cosh y) / exp 1 - (1 - cos ξ) / exp 1 := by
  have hnear : R - 3 / 10 ≤ x + y * sin x / sinh y := by rw [← hcoord]; linarith [hq.2]
  have hπ : π ≤ q := by linarith [hq.1, Profile.R_lt_pi]
  exact slope_of_margins (primary_near_end hx hy hxy hnear) (real_margin hξ hπ hroot)

/-- The same bound directly from a primary point z at 2π − q. -/
theorem slope_of_boundary {z : ℂ} (hq : q ∈ Icc (2 * π - R) (2 * π - R + 3 / 10))
    (hx : z.re ∈ Icc 0 (π / 2)) (hy : 0 < z.im)
    (hz : Phase.Q Profile.atoms 1 z = ((2 * π - q : ℝ) : ℂ))
    (hξ : ξ ∈ Ioo 0 (π / 2)) (hroot : q = ξ + cot (ξ / 2)) :
    0 < (1 - (Complex.cos z).re) / exp 1 - (1 - cos ξ) / exp 1 := by
  obtain ⟨hxy, hcoord⟩ := Profile.boundary_coords hy (by rw [hz]; rfl)
  rw [hz, Complex.ofReal_re] at hcoord
  rw [Profile.cos_re]
  exact slope_near_end hq hx hy hxy hcoord hξ hroot

end Krzyz.Gap
end
end

end SourceGapProfile

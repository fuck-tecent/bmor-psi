import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.ArxivProblems.KrzyzCoefficients.Part20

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

/- Original module Krzyz.RadialIntegral. -/
section SourceRadialIntegral

/-!
# Integrating the radial derivative

Along `q - i log t` the exponential coordinate is `t z(q)`. After
subtracting the quadratic term from `t v`, its derivative is exactly
`w`. The inverse equation cancels the apparent pole at the lower
endpoint. The upper endpoint can be on the real boundary.
-/

open Set MeasureTheory Complex Filter Topology

section

noncomputable section
namespace Krzyz.Abel

variable {X : ℂ → ℂ} {q : ℂ} {t : ℝ}

theorem z_radial (q : ℂ) {t : ℝ} (ht : 0 < t) : z (radial q t) = (t : ℂ) * z q := by
  have he : I * radial q t = (Real.log t : ℂ) + I * q := by
    rw [radial]
    linear_combination -(Real.log t : ℂ) * I_sq
  rw [z, he, exp_add, ← ofReal_exp, Real.exp_log ht, z]

theorem radial_mem_upper (hq : 0 ≤ q.im) (ht : t ∈ Ioo 0 1) : radial q t ∈ Slit.upper := by
  change 0 < (radial q t).im
  rw [radial, sub_im, mul_I_im, ofReal_re]
  exact sub_pos.mpr ((Real.log_neg ht.1 ht.2).trans_le hq)

theorem radial_mem_closure_upper (hq : 0 ≤ q.im) (ht : t ∈ Ioc 0 1) :
    radial q t ∈ closure Slit.upper := by
  rw [Slit.upper, closure_setOfPred_lt_im]
  change 0 ≤ (radial q t).im
  rw [radial, sub_im, mul_I_im, ofReal_re]
  exact sub_nonneg.mpr ((Real.log_nonpos ht.1.le ht.2).trans hq)

private lemma continuousOn_radial (q : ℂ) : ContinuousOn (radial q) (Ioc 0 1) := by
  have hl : ContinuousOn Real.log (Ioc 0 1) :=
    continuousOn_id.log fun _ ht => ht.1.ne'
  exact continuousOn_const.sub ((continuous_ofReal.comp_continuousOn hl).mul continuousOn_const)

theorem intervalIntegrable_w_radial (hX : ModelInverse X) (hq : 0 ≤ q.im) :
    IntervalIntegrable (fun t => w X (radial q t)) volume 0 1 := by
  have hx := hX.cont.comp (continuousOn_radial q) (fun _ ht => radial_mem_closure_upper hq ht)
  have hc : ContinuousOn (fun t => w X (radial q t)) (Ioc 0 1) :=
    continuous_exp.comp_continuousOn (continuousOn_const.mul hx)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    (hc.aestronglyMeasurable measurableSet_Ioc) 1 ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
  have hp := radial_mem_closure_upper hq ht
  rw [Slit.upper, closure_setOfPred_lt_im] at hp
  rw [w, z, norm_exp, I_mul_re, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (hX.height _ hp)

private lemma hasDerivAt_V (hX : ModelInverse X) {p : ℂ} (hp : p ∈ Slit.upper) :
    HasDerivAt (V X) (w X p + (Real.exp 1 : ℂ) * z p - v X p) p := by
  have hs := Profile.hasDerivAt_sin_primary hX.primary hp
  have hc := (Complex.hasDerivAt_cos p).const_mul (I * (Real.exp 1 : ℂ))
  refine ((hs.sub hc).sub_const I).congr_deriv ?_
  rw [w, z, z, mul_comm I (X p), mul_comm I p, exp_mul_I, exp_mul_I, v, V]
  linear_combination -(1 + (Real.exp 1 : ℂ) * cos p) * I_sq

private def radialPrimitive (X : ℂ → ℂ) (q : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) * v X (radial q t) - (Real.exp 1 : ℂ) / 2 * z q * (t : ℂ) ^ 2

private lemma hasDerivAt_radialPrimitive (hX : ModelInverse X) (hq : 0 ≤ q.im)
    (ht : t ∈ Ioo 0 1) :
    HasDerivAt (radialPrimitive X q) (w X (radial q t)) t := by
  have hr : HasDerivAt (radial q) (-((t : ℂ)⁻¹ * I)) t := by
    rw [← ofReal_inv]
    exact ((Real.hasDerivAt_log ht.1.ne').ofReal_comp.mul_const I).const_sub q
  have hv : HasDerivAt (fun s => v X (radial q s))
      ((w X (radial q t) + (Real.exp 1 : ℂ) * z (radial q t) - v X (radial q t)) / t) t := by
    refine (((hasDerivAt_V hX (radial_mem_upper hq ht)).comp t hr).const_mul I).congr_deriv ?_
    rw [div_eq_mul_inv]
    linear_combination -(w X (radial q t) + (Real.exp 1 : ℂ) * z (radial q t) -
      v X (radial q t)) * (t : ℂ)⁻¹ * I_sq
  have hi : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  refine ((hi.mul hv).sub ((hi.pow 2).const_mul ((Real.exp 1 : ℂ) / 2 * z q))).congr_deriv ?_
  rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr ht.1.ne'), z_radial q ht.1]
  norm_num
  ring

/-- Isolate the only potentially unbounded terms, the reciprocal
exponentials in the two trigonometric functions. -/
private lemma v_expansion (X : ℂ → ℂ) (p : ℂ) :
    v X p = (w X p - (w X p)⁻¹) / 2 + (Real.exp 1 : ℂ) / 2 * (z p + (z p)⁻¹) + 1 := by
  have hc (a : ℂ) : cos a = (z a + (z a)⁻¹) / 2 := by
    rw [Complex.cos, z, neg_mul, exp_neg, mul_comm I]
  have hv : v X p = w X p - cos (X p) + (Real.exp 1 : ℂ) * cos p + 1 := by
    rw [v, V, w, z, mul_comm I (X p), exp_mul_I]
    linear_combination -(1 + (Real.exp 1 : ℂ) * cos p) * I_sq
  rw [hv, hc, hc, w]
  ring

/-- The inverse equation combines the two reciprocal terms into a
difference of exponentials with a finite limit at the origin. -/
private lemma radialPrimitive_eq
    (hw : ∀ p : ℂ, 0 ≤ p.im →
      w X p = z p * exp (-((1 + w X p) / (1 - w X p))))
    (hq : 0 ≤ q.im) (ht : t ∈ Ioo 0 1) :
    radialPrimitive X q t =
      (t : ℂ) * (1 + w X (radial q t) / 2) +
      ((Real.exp 1 : ℂ) - exp ((1 + w X (radial q t)) / (1 - w X (radial q t)))) /
        (2 * z q) := by
  have hp : 0 < (radial q t).im := radial_mem_upper hq ht
  have he := congrArg Inv.inv (hw _ hp.le)
  rw [mul_inv, exp_neg, inv_inv] at he
  have hz : z q ≠ 0 := exp_ne_zero _
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
  rw [radialPrimitive, v_expansion, he, z_radial q ht.1]
  field_simp
  ring

private lemma tendsto_radialPrimitive_zero
    (hw : ∀ p : ℂ, 0 ≤ p.im →
      w X p = z p * exp (-((1 + w X p) / (1 - w X p))))
    (hbound : ∀ p : ℂ, 0 ≤ p.im → ‖w X p‖ ≤ ‖z p‖) (hq : 0 ≤ q.im) :
    Tendsto (radialPrimitive X q) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hwt : Tendsto (fun t => w X (radial q t)) (𝓝[>] 0) (𝓝 0) := by
    have hb : Tendsto (fun t : ℝ => ‖(t : ℂ) * z q‖) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul, norm_zero] using (ht.mul_const (z q)).norm
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht'
    have hp : 0 < (radial q t).im := radial_mem_upper hq ht'
    rw [← z_radial q ht'.1]
    exact hbound _ hp.le
  have h1 := ht.mul ((hwt.div_const 2).const_add 1)
  have he := ((hwt.const_add 1).div (hwt.const_sub 1) (by simp)).cexp
  have h2 := (he.const_sub (Real.exp 1 : ℂ)).div_const (2 * z q)
  have h := h1.add h2
  simp only [zero_div, add_zero, sub_zero, div_one, zero_mul, ofReal_exp,
    ofReal_one, sub_self, Pi.div_apply] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht'
  simpa only [ofReal_exp, ofReal_one] using (radialPrimitive_eq hw hq ht').symm

private lemma tendsto_radialPrimitive_one (hX : ModelInverse X) (hq : 0 ≤ q.im) :
    Tendsto (radialPrimitive X q) (𝓝[<] 1) (𝓝 (radialPrimitive X q 1)) := by
  have hr := continuousOn_radial q
  have hx : ContinuousOn (fun t => X (radial q t)) (Ioc 0 1) :=
    hX.cont.comp hr (fun _ ht => radial_mem_closure_upper hq ht)
  have hc : ContinuousOn (radialPrimitive X q) (Ioc 0 1) := by
    have ht : ContinuousOn (fun t : ℝ => (t : ℂ)) (Ioc 0 1) := continuous_ofReal.continuousOn
    have hs := continuous_sin.comp_continuousOn hx
    have hv : ContinuousOn (fun t => v X (radial q t)) (Ioc 0 1) :=
      continuousOn_const.mul ((hs.sub (continuousOn_const.mul
        (continuous_cos.comp_continuousOn hr))).sub continuousOn_const)
    exact (ht.mul hv).sub (continuousOn_const.mul (ht.pow 2))
  refine (hc 1 ⟨zero_lt_one, le_rfl⟩).tendsto.mono_left ?_
  exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
    (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Ioc_self))

/-- Radial representation of the model function, valid up to the real
boundary. The identity at `t = 0` uses a right limit, so the convention
for `Real.log 0` has no effect. -/
theorem radial_integral (hX : ModelInverse X)
    (hw : ∀ p : ℂ, 0 ≤ p.im →
      w X p = z p * exp (-((1 + w X p) / (1 - w X p))))
    (hbound : ∀ p : ℂ, 0 ≤ p.im → ‖w X p‖ ≤ ‖z p‖) (hq : 0 ≤ q.im) :
    v X q = (Real.exp 1 : ℂ) / 2 * z q + ∫ t in (0 : ℝ)..1, w X (radial q t) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun _ ht => hasDerivAt_radialPrimitive hX hq ht) (intervalIntegrable_w_radial hX hq)
    (tendsto_radialPrimitive_zero hw hbound hq) (tendsto_radialPrimitive_one hX hq)
  rw [h, sub_zero]
  simp [radialPrimitive, radial]

end Krzyz.Abel
end
end

end SourceRadialIntegral

/- Original module Krzyz.RatioConvex. -/
section SourceRatioConvex

/-!
# Convexity of the radial quotient

This verifies convexity in the estimate for the positive contribution
to the Abel integral. We work with any right inverse of T on [0, 1].
The expression quotient (u r) extends u r / r through the origin.
-/

open Set Filter Real
open scoped Topology
section
noncomputable section
namespace Krzyz.Abel

private theorem exp_eq_quotient_inv (x : ℝ) :
    exp ((1 - x) / (1 + x)) = (quotient x)⁻¹ := by
  rw [quotient, ← Real.exp_neg, ← neg_div, neg_sub]

theorem T_mul_quotient (x : ℝ) : T x * quotient x = x := by
  have hq : quotient x ≠ 0 := Real.exp_ne_zero _
  rw [T, exp_eq_quotient_inv, mul_assoc, inv_mul_cancel₀ hq, mul_one]

theorem hasDerivAt_T {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt T (exp ((1 - x) / (1 + x)) * (1 + x ^ 2) / (1 + x) ^ 2) x := by
  have h := hasDerivAt_id' x
  have hd : 1 + x ≠ 0 := by positivity
  have he := ((h.const_sub 1).fun_div (h.const_add 1) hd).exp
  apply (h.fun_mul he).congr_deriv
  field_simp
  ring

theorem continuousOn_T : ContinuousOn T (Icc 0 1) :=
  fun _ hx => (hasDerivAt_T hx.1).continuousAt.continuousWithinAt

/-- Positivity of the radial derivative gives uniqueness of the inverse radius. -/
theorem strictMonoOn_T : StrictMonoOn T (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) continuousOn_T
  intro x hx
  have hx0 := (interior_subset hx).1
  rw [(hasDerivAt_T hx0).deriv]
  positivity

theorem hasDerivAt_quotient {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt quotient (2 * quotient x / (1 + x) ^ 2) x := by
  have h := hasDerivAt_id' x
  have hd : 1 + x ≠ 0 := by positivity
  apply ((h.sub_const 1).fun_div (h.const_add 1) hd).exp.congr_deriv
  unfold quotient
  ring

theorem continuousOn_quotient : ContinuousOn quotient (Icc 0 1) :=
  fun _ hx => (hasDerivAt_quotient hx.1).continuousAt.continuousWithinAt

/-- In the parameter x, the derivative of the extended ratio with respect
to the radius is increasing. Its derivative has a factor 1 - x. -/
private theorem hasDerivAt_ratioSlope {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y => 2 * quotient y ^ 2 / (1 + y ^ 2))
      (4 * quotient x ^ 2 * (1 - x) * (x ^ 2 + x + 2) /
        ((1 + x) ^ 2 * (1 + x ^ 2) ^ 2)) x := by
  have h := hasDerivAt_quotient hx
  have ha := (h.fun_pow 2).const_mul 2
  have hb := ((hasDerivAt_id' x).fun_pow 2).const_add 1
  have hd : 1 + x ^ 2 ≠ 0 := by positivity
  apply (ha.fun_div hb hd).congr_deriv
  norm_num
  field_simp
  ring

private theorem monotoneOn_ratioSlope :
    MonotoneOn (fun x => 2 * quotient x ^ 2 / (1 + x ^ 2)) (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun x hx => (hasDerivAt_ratioSlope hx.1).continuousAt.continuousWithinAt
  · exact fun x hx =>
      (hasDerivAt_ratioSlope (interior_subset hx).1).differentiableAt.differentiableWithinAt
  intro x hx
  obtain ⟨hx0, hx1⟩ := interior_subset hx
  rw [(hasDerivAt_ratioSlope hx0).deriv]
  have : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  positivity

variable {u : ℝ → ℝ} (hu : ∀ r ∈ Icc (0 : ℝ) 1, u r ∈ Icc 0 1)
    (hT : ∀ r ∈ Icc (0 : ℝ) 1, T (u r) = r)

include hT in
/-- This identity also holds at the origin, without dividing by r. -/
theorem u_eq_mul_quotient {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    u r = r * quotient (u r) := by
  simpa only [hT r hr] using (T_mul_quotient (u r)).symm

include hu hT

theorem strictMonoOn_u : StrictMonoOn u (Icc 0 1) := by
  intro x hx y hy hxy
  apply (strictMonoOn_T.lt_iff_lt (hu x hx) (hu y hy)).mp
  rwa [hT x hx, hT y hy]

/-- Order neighborhoods give continuity also at the two endpoints. -/
theorem continuousOn_u : ContinuousOn u (Icc 0 1) := by
  intro x hx
  apply tendsto_order.mpr
  constructor
  · intro a ha
    rcases lt_or_ge a 0 with ha0 | ha0
    · exact eventually_mem_nhdsWithin.mono fun y hy => ha0.trans_le (hu y hy).1
    have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha0, ha.le.trans (hu x hx).2⟩
    have hax := strictMonoOn_T ha' (hu x hx) ha
    rw [hT x hx] at hax
    have he : ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] x, T a < y :=
      eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hax)
    filter_upwards [he, eventually_mem_nhdsWithin] with y hay hy
    apply (strictMonoOn_T.lt_iff_lt ha' (hu y hy)).mp
    rwa [hT y hy]
  · intro b hb
    rcases lt_or_ge 1 b with hb1 | hb1
    · exact eventually_mem_nhdsWithin.mono fun y hy => lt_of_le_of_lt (hu y hy).2 hb1
    have hb' : b ∈ Icc (0 : ℝ) 1 := ⟨(hu x hx).1.trans hb.le, hb1⟩
    have hxb := strictMonoOn_T (hu x hx) hb' hb
    rw [hT x hx] at hxb
    have he : ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] x, y < T b :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hxb)
    filter_upwards [he, eventually_mem_nhdsWithin] with y hyb hy
    apply (strictMonoOn_T.lt_iff_lt (hu y hy) hb').mp
    rwa [hT y hy]

theorem continuousOn_quotient_u :
    ContinuousOn (fun r => quotient (u r)) (Icc 0 1) :=
  continuousOn_quotient.comp' (continuousOn_u hu hT) (fun x hx => hu x hx)

/-- The derivative in the contour proof, written using the continuous
extension of the ratio so that its monotonicity is immediate. -/
theorem hasDerivAt_quotient_u {r : ℝ} (hr : r ∈ interior (Icc (0 : ℝ) 1)) :
    HasDerivAt (fun t => quotient (u t))
      (2 * quotient (u r) ^ 2 / (1 + u r ^ 2)) r := by
  have hn := mem_interior_iff_mem_nhds.mp hr
  have hx := (hu r (interior_subset hr)).1
  have h := hasDerivAt_T hx
  have hd : exp ((1 - u r) / (1 + u r)) * (1 + u r ^ 2) / (1 + u r) ^ 2 ≠ 0 := by
    positivity
  have hi := h.of_local_left_inverse ((continuousOn_u hu hT).continuousAt hn) hd
    ((eventually_mem_set.mpr hn).mono hT)
  apply ((hasDerivAt_quotient hx).comp r hi).congr_deriv
  rw [exp_eq_quotient_inv]
  have hq : quotient (u r) ≠ 0 := Real.exp_ne_zero _
  field_simp

theorem monotoneOn_quotient_u :
    MonotoneOn (fun r => quotient (u r)) (Icc 0 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (continuousOn_quotient_u hu hT)
    (f' := fun r => 2 * quotient (u r) ^ 2 / (1 + u r ^ 2))
  · exact fun _ hr => (hasDerivAt_quotient_u hu hT hr).hasDerivWithinAt
  · intro r _
    positivity

theorem convexOn_quotient_u :
    ConvexOn ℝ (Icc 0 1) (fun r => quotient (u r)) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (continuousOn_quotient_u hu hT)
  · exact fun _ hr =>
      (hasDerivAt_quotient_u hu hT hr).differentiableAt.differentiableWithinAt
  intro x hx y hy hxy
  rw [(hasDerivAt_quotient_u hu hT hx).deriv, (hasDerivAt_quotient_u hu hT hy).deriv]
  exact monotoneOn_ratioSlope (hu x (interior_subset hx)) (hu y (interior_subset hy))
    ((strictMonoOn_u hu hT).monotoneOn (interior_subset hx) (interior_subset hy) hxy)

end Krzyz.Abel
end
end

end SourceRatioConvex

/- Original module Krzyz.MajorW. -/
section SourceMajorW

/-!
# The modulus and upper half-disk estimates for the inverse

In the contour argument, the model inverse takes values in the closed
upper half-plane. Its exponential solves the disk equation even on the
boundary. The Cayley quotient gives the modulus estimate, sharp on
the negative radius. Its sign on the upper half-disk follows by
continuity along each radius.
-/

open Set Complex
open scoped Real ComplexConjugate

section
noncomputable section
namespace Krzyz.Abel

private lemma cayley_re (a : ℂ) :
    ((1 + a) / (1 - a)).re = (1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2 := by
  rw [div_re, ← add_div, Complex.sq_norm, Complex.sq_norm]
  congr 1
  simp only [add_re, sub_re, add_im, sub_im, one_re, one_im, normSq_apply]
  ring

private lemma cayley_bound {a : ℂ} (ha : ‖a‖ ≤ 1) (hne : a ≠ 1) :
    (1 - ‖a‖) / (1 + ‖a‖) ≤ ((1 + a) / (1 - a)).re := by
  have hp : 0 < ‖1 - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hn : ‖1 - a‖ ≤ 1 + ‖a‖ := by simpa using norm_sub_le 1 a
  rw [cayley_re]
  calc
    _ = (1 - ‖a‖ ^ 2) / (1 + ‖a‖) ^ 2 := by
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_left
      (by nlinarith [norm_nonneg a]) (sq_pos_of_pos hp)
      (pow_le_pow_left₀ hp.le hn 2)

namespace ModelInverse

variable {X : ℂ → ℂ} (hX : ModelInverse X)

include hX

theorem w_ne_one {q : ℂ} (hq : 0 ≤ q.im) : w X q ≠ 1 := by
  simpa only [Profile.node_eq, one_mul, Phase.lift, Nat.cast_one, div_one, w, z]
    using hX.regular q hq 0

/-- The fixed point equation holds also on the unit circle. -/
theorem w_eq {q : ℂ} (hq : 0 ≤ q.im) :
    w X q = z q * Complex.exp (-((1 + w X q) / (1 - w X q))) := by
  have he := hX.value q hq
  simp only [Phase.Q, Phase.Y, Fin.sum_univ_one, Profile.mass_eq,
    ofReal_one, one_mul, Phase.term, Profile.node_eq, herglotz, Phase.lift,
    Nat.cast_one, div_one] at he
  have hi : I * X q = I * q + -((1 + w X q) / (1 - w X q)) := by
    have hj := congrArg (I * ·) he
    rw [mul_sub, ← mul_assoc, I_mul_I, neg_one_mul] at hj
    exact sub_eq_iff_eq_add.mp hj
  exact (congrArg Complex.exp hi).trans (Complex.exp_add _ _)

theorem norm_w_le_one {q : ℂ} (hq : 0 ≤ q.im) : ‖w X q‖ ≤ 1 := by
  rw [w, z, norm_exp, I_mul_re, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (hX.height q hq)

private lemma norm_w_mul {q : ℂ} (hq : 0 ≤ q.im) :
    ‖w X q‖ * Real.exp ((1 + w X q) / (1 - w X q)).re = ‖z q‖ := by
  have hn := congrArg norm (hX.w_eq hq)
  rw [norm_mul, norm_exp, neg_re, Real.exp_neg] at hn
  rw [hn, mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]

theorem T_norm_w_le {q : ℂ} (hq : 0 ≤ q.im) : T ‖w X q‖ ≤ ‖z q‖ := by
  rw [T, ← hX.norm_w_mul hq]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp_of_le
    (cayley_bound (hX.norm_w_le_one hq) (hX.w_ne_one hq))) (norm_nonneg _)

theorem norm_w_le {q : ℂ} (hq : 0 ≤ q.im) : ‖w X q‖ ≤ ‖z q‖ := by
  refine le_trans ?_ (hX.T_norm_w_le hq)
  have hn : 0 ≤ (1 - ‖w X q‖) / (1 + ‖w X q‖) :=
    div_nonneg (sub_nonneg.mpr (hX.norm_w_le_one hq)) (by positivity)
  exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr hn)

omit hX in
private lemma radial_real_upper {t r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    radial (t : ℂ) r ∈ Slit.upper := by
  simpa [Slit.upper, radial] using Real.log_neg hr.1 hr.2

omit hX in
private lemma radial_real_nonneg {t r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    0 ≤ (radial (t : ℂ) r).im := by
  simpa [radial] using Real.log_nonpos hr.1.le hr.2

omit hX in
private lemma norm_z_radial_real (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖z (radial (t : ℂ) r)‖ = r := by
  simp [z, norm_exp, radial, Real.exp_log hr]

/-- The vertical line through π is fixed by reflection in that line. -/
theorem re_X_radial_pi {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    (X (radial (π : ℂ) r)).re = π := by
  rcases hr.2.eq_or_lt with he | hl
  · simp [he, radial, hX.pi]
  let q := radial (π : ℂ) r
  have hq : q ∈ Slit.upper := radial_real_upper ⟨hr.1, hl⟩
  have hrq : q.re = π := by simp [q, radial]
  have hu := hX.primary.2 q hq
  have hp : -conj (X q) + (Phase.period 1 : ℂ) ∈ Slit.upper := by
    simpa [Slit.upper] using hu.1
  have h : Phase.Q Profile.atoms 1 (-conj (X q) + (Phase.period 1 : ℂ)) = q := by
    rw [Phase.periodic _ (by decide), Profile.Q_neg, Phase.conj_Q, hu.2.1]
    apply Complex.ext
    · simp [Phase.period, hrq]
      ring
    · simp
  have he := congrArg Complex.re (hu.2.2.1 _ hp h)
  simp [Phase.period] at he
  change (X q).re = π
  linarith

/-- At a negative radius the inverse exponential is negative real. -/
theorem w_radial_pi {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    w X (radial (π : ℂ) r) = -(U X r : ℂ) := by
  rw [U, ite_eq_right hr.1.ne']
  apply Complex.ext
  · simp [w, z, norm_exp, exp_re, hX.re_X_radial_pi hr]
  · simp [w, z, exp_im, hX.re_X_radial_pi hr]

theorem U_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : U X r ∈ Icc (0 : ℝ) 1 := by
  rcases hr.1.eq_or_lt with he | hp
  · simp [← he, U]
  rw [U, ite_eq_right hp.ne']
  exact ⟨norm_nonneg _, hX.norm_w_le_one (radial_real_nonneg ⟨hp, hr.2⟩)⟩

/-- Equality in the modulus estimate on the negative radius. -/
theorem T_U {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : T (U X r) = r := by
  rcases hr.1.eq_or_lt with he | hp
  · simp [← he, U, T]
  have hi : r ∈ Ioc (0 : ℝ) 1 := ⟨hp, hr.2⟩
  have h := hX.norm_w_mul (q := radial (π : ℂ) r) (radial_real_nonneg hi)
  have hn : ‖w X (radial (π : ℂ) r)‖ = U X r := by rw [U, ite_eq_right hp.ne']
  rw [norm_z_radial_real _ hp, hn, hX.w_radial_pi hi, sub_neg_eq_add, ← sub_eq_add_neg,
    ← ofReal_one, ← ofReal_sub, ← ofReal_add, ← ofReal_div, ofReal_re] at h
  exact h

private lemma im_w_of_real {t : ℝ} (ht : t ∈ Icc (0 : ℝ) π) :
    0 ≤ (w X (t : ℂ)).im := by
  rw [w, z, exp_im, I_mul_im]
  exact mul_nonneg (Real.exp_nonneg _) (Real.sin_nonneg_of_mem_Icc (hX.arc t ht))

/-- A real value of the inverse exponential forces the original
exponential to be real, which excludes the open upper semicircle. -/
theorem im_w_radial_ne_zero {t r : ℝ} (ht : t ∈ Ioo (0 : ℝ) π)
    (hr : r ∈ Ioc (0 : ℝ) 1) : (w X (radial t r)).im ≠ 0 := by
  let q := radial (t : ℂ) r
  have hq : 0 ≤ q.im := radial_real_nonneg hr
  have hrq : q.re = t := by simp [q, radial]
  intro he
  change (w X q).im = 0 at he
  rw [w, z, exp_im, I_mul_im, mul_eq_zero] at he
  have hs := he.resolve_left (Real.exp_pos _).ne'
  have hv := Profile.Q_re (X q)
  rw [hX.value q hq, hrq, hs, zero_div, add_zero] at hv
  exact (Real.sin_pos_of_mem_Ioo ht).ne' (hv.symm ▸ hs)

private lemma im_w_radial_zero_angle {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (w X (radial (0 : ℂ) r)).im = 0 := by
  let q := radial (0 : ℂ) r
  have hq : q ∈ Slit.upper := by simpa [q] using radial_real_upper (t := 0) hr
  have hrq : q.re = 0 := by simp [q, radial]
  have hu := hX.primary.2 q hq
  have hp : -conj (X q) ∈ Slit.upper := by simpa [Slit.upper] using hu.1
  have h : Phase.Q Profile.atoms 1 (-conj (X q)) = q := by
    rw [Profile.Q_neg, Phase.conj_Q, hu.2.1]
    exact Complex.ext (by simp [hrq]) (by simp)
  have he := congrArg Complex.re (hu.2.2.1 _ hp h)
  simp only [neg_re, conj_re] at he
  have hrx : (X q).re = 0 := by linarith
  change (w X q).im = 0
  simp [w, z, exp_im, hrx]

/-- The inverse exponential preserves the upper half of the closed
disk along every nonzero radius. -/
theorem im_w_radial_nonneg {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) π)
    (hr : r ∈ Ioc (0 : ℝ) 1) : 0 ≤ (w X (radial t r)).im := by
  rcases hr.2.eq_or_lt with he | hl
  · simpa [he, radial] using hX.im_w_of_real ht
  rcases ht.1.eq_or_lt with he | hp
  · rw [← he, ofReal_zero, hX.im_w_radial_zero_angle ⟨hr.1, hl⟩]
  rcases ht.2.eq_or_lt with he | ht'
  · rw [he, hX.w_radial_pi hr]
    simp
  have hlog : ContinuousOn Real.log (Icc r 1) :=
    Real.continuousOn_log.mono fun _ hs => (hr.1.trans_le hs.1).ne'
  have hg : ContinuousOn (radial t) (Icc r 1) :=
    continuousOn_const.sub ((continuous_ofReal.comp_continuousOn hlog).mul continuousOn_const)
  have hm : MapsTo (radial t) (Icc r 1) (closure Slit.upper) := by
    intro s hs
    rw [Slit.upper, closure_setOfPred_lt_im]
    exact radial_real_nonneg ⟨hr.1.trans_le hs.1, hs.2⟩
  have hc : ContinuousOn (fun s => (w X (radial t s)).im) (Icc r 1) :=
    continuous_im.comp_continuousOn
      (continuous_exp.comp_continuousOn (continuousOn_const.mul (hX.cont.comp hg hm)))
  have h1 : 0 ≤ (w X (radial t 1)).im := by
    simpa [radial] using hX.im_w_of_real ht
  by_contra! hn
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc hr.2 hc
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hn.le, h1⟩)
  exact hX.im_w_radial_ne_zero ⟨hp, ht'⟩ ⟨hr.1.trans_le hs.1, hs.2⟩ he

end ModelInverse
end Krzyz.Abel
end
end

end SourceMajorW

/- Original module Krzyz.VBounds. -/
section SourceVBounds

/-!
# Radial bounds for the model contour

We prove the three estimates in (3) of the Abel argument and the sine
comparison on the first half period. On the ray through π the integral
of the nonnegative radial majorant is known exactly at radius one.
Monotonicity and the chord inequality for the quotient bound its value
at smaller radii.
-/

open Set MeasureTheory Real
open Complex (I)

section
noncomputable section
namespace Krzyz.Abel

variable {X : ℂ → ℂ}

private lemma radius_mem (y : ℝ) (hy : 0 ≤ y) : exp (-y) ∈ Ioc (0 : ℝ) 1 :=
  ⟨exp_pos _, exp_le_one_iff.mpr (neg_nonpos.mpr hy)⟩

private lemma radius_product {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : r * t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hr.1 ht.1, (mul_le_of_le_one_left ht.1 hr.2).trans ht.2⟩

private lemma radial_upper {q : ℂ} (hq : 0 ≤ q.im) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) : 0 ≤ (radial q t).im := by
  rw [radial, Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re]
  exact sub_nonneg.mpr ((log_nonpos ht.1.le ht.2).trans hq)

private lemma radius_radial (q : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖z (radial q t)‖ = exp (-q.im) * t := by
  rw [z, Complex.norm_exp, Complex.I_mul_re, radial, Complex.sub_im,
    Complex.mul_I_im, Complex.ofReal_re, neg_sub, sub_eq_add_neg, add_comm, exp_add, exp_log ht]

private lemma pi_radial (y : ℝ) {t : ℝ} (ht : 0 < t) :
    radial ((π : ℂ) + y * I) t = radial (π : ℂ) (exp (-y) * t) := by
  rw [radial, radial, log_mul (exp_pos _).ne' ht.ne', log_exp,
    Complex.ofReal_add, Complex.ofReal_neg]
  ring

private lemma z_pi_height (y : ℝ) :
    z ((π : ℂ) + y * I) = -(exp (-y) : ℂ) := by
  rw [z, mul_add, mul_comm I (π : ℂ), ← mul_assoc, mul_comm I (y : ℂ),
    mul_assoc, Complex.I_mul_I, mul_neg_one, Complex.exp_add,
    Complex.exp_pi_mul_I, Complex.ofReal_exp, Complex.ofReal_neg, neg_one_mul]

private lemma upper_height (x y : ℝ) (hy : 0 ≤ y) :
    0 ≤ ((x : ℂ) + y * I).im := by simp [hy]

section Ray

variable
    (hv : ∀ q : ℂ, 0 ≤ q.im → v X q = (Real.exp 1 : ℂ) / 2 * z q +
      ∫ t in (0 : ℝ)..1, w X (radial q t))
    (hwπ : ∀ t ∈ Ioc (0 : ℝ) 1, w X (radial (π : ℂ) t) = -(U X t : ℂ))

include hv hwπ in
private lemma v_pi_height (y : ℝ) (hy : 0 ≤ y) :
    v X ((π : ℂ) + y * I) =
      -↑(exp 1 / 2 * exp (-y) + ∫ t in (0 : ℝ)..1, U X (exp (-y) * t)) := by
  have heq : (∫ t in (0 : ℝ)..1, w X (radial ((π : ℂ) + y * I) t)) =
      ∫ t in (0 : ℝ)..1, -(U X (exp (-y) * t) : ℂ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    dsimp only
    rw [pi_radial y ht.1]
    have hr := radius_mem y hy
    exact hwπ _ ⟨mul_pos hr.1 ht.1, (mul_le_of_le_one_left ht.1.le hr.2).trans ht.2.le⟩
  rw [hv _ (upper_height π y hy), z_pi_height, heq,
    intervalIntegral.integral_neg, intervalIntegral.integral_ofReal,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

include hv hwπ in
private lemma integral_U (hX : ModelInverse X) :
    (∫ t in (0 : ℝ)..1, U X t) = exp 1 / 2 - 1 := by
  have heq := v_pi_height hv hwπ 0 le_rfl
  simp only [Complex.ofReal_zero, zero_mul, add_zero, neg_zero, exp_zero, mul_one,
    one_mul, v, V, hX.pi, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    sin_pi, cos_pi, Complex.ofReal_neg, Complex.ofReal_one, zero_sub] at heq
  have hr := congrArg Complex.re heq
  simp only [mul_neg_one, neg_neg, Complex.I_mul_re, Complex.sub_im,
    Complex.I_mul_im, Complex.I_im, Complex.ofReal_re, Complex.neg_re] at hr
  linarith

end Ray

private lemma radial_U_integrable (hc : ContinuousOn (U X) (Icc 0 1))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t => U X (r * t)) volume 0 1 :=
  ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    (hc.comp (continuousOn_id.const_mul r) (fun _ ht => radius_product hr ht))

private lemma radial_U_lower (hU0 : U X 0 = 0)
    (hc : ContinuousOn (U X) (Icc 0 1))
    (hm : MonotoneOn (fun r => quotient (U X r)) (Icc 0 1))
    (hid : ∀ r ∈ Icc (0 : ℝ) 1, U X r = r * quotient (U X r))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    C * r ≤ exp 1 / 2 * r + ∫ t in (0 : ℝ)..1, U X (r * t) := by
  have hstep : ∀ t ∈ Icc (0 : ℝ) 1, r * exp (-1) * t ≤ U X (r * t) := by
    intro t ht
    have hrt := radius_product hr ht
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h := hm h0 hrt hrt.1
    simp only [hU0, quotient, zero_sub, add_zero, div_one] at h
    rw [hid _ hrt, mul_right_comm]
    exact mul_le_mul_of_nonneg_left h hrt.1
  have hi : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have hle := intervalIntegral.integral_mono_on zero_le_one
    (hi.const_mul (r * exp (-1))) (radial_U_integrable hc hr) hstep
  rw [intervalIntegral.integral_const_mul, integral_id] at hle
  rw [C, cosh_eq]
  linarith

private lemma radial_U_upper (hU0 : U X 0 = 0)
    (hc : ContinuousOn (U X) (Icc 0 1))
    (hcv : ConvexOn ℝ (Icc 0 1) (fun r => quotient (U X r)))
    (hid : ∀ r ∈ Icc (0 : ℝ) 1, U X r = r * quotient (U X r))
    (h1 : (∫ t in (0 : ℝ)..1, U X t) = exp 1 / 2 - 1)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    exp 1 / 2 * r + (∫ t in (0 : ℝ)..1, U X (r * t)) ≤
      C * r + (exp 1 - 1 - C) * r ^ 2 := by
  have hstep : ∀ t ∈ Icc (0 : ℝ) 1,
      U X (r * t) ≤ r * (1 - r) * exp (-1) * t + r ^ 2 * U X t := by
    intro t ht
    have hrt := radius_product hr ht
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h := hcv.2 h0 ht (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)
    simp only [smul_eq_mul, mul_zero, zero_add, hU0, quotient,
      zero_sub, add_zero, div_one] at h
    rw [hid _ hrt]
    refine (mul_le_mul_of_nonneg_left h hrt.1).trans_eq ?_
    conv_rhs => rw [hid _ ht, quotient]
    ring
  have hi : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have ha := hi.const_mul (r * (1 - r) * exp (-1))
  have hb := (hc.intervalIntegrable_of_Icc zero_le_one (μ := volume)).const_mul (r ^ 2)
  have hle := intervalIntegral.integral_mono_on zero_le_one
    (radial_U_integrable hc hr) (ha.add hb) hstep
  rw [intervalIntegral.integral_add ha hb, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, h1] at hle
  rw [C, cosh_eq]
  linarith

/-- The norm bound with two exponential terms and the one-sided estimates on the ray through π. -/
theorem bounds_V (hX : ModelInverse X)
    (hv : ∀ q : ℂ, 0 ≤ q.im → v X q = (Real.exp 1 : ℂ) / 2 * z q +
      ∫ t in (0 : ℝ)..1, w X (radial q t))
    (hw : ∀ q : ℂ, 0 ≤ q.im → ‖w X q‖ ≤ U X ‖z q‖)
    (hwπ : ∀ t ∈ Ioc (0 : ℝ) 1, w X (radial (π : ℂ) t) = -(U X t : ℂ))
    (hU0 : U X 0 = 0)
    (hc : ContinuousOn (U X) (Icc 0 1))
    (hm : MonotoneOn (fun r => quotient (U X r)) (Icc 0 1))
    (hcv : ConvexOn ℝ (Icc 0 1) (fun r => quotient (U X r)))
    (hid : ∀ r ∈ Icc (0 : ℝ) 1, U X r = r * quotient (U X r)) :
    Bounds (V X) := by
  constructor
  · intro x y hy
    let q : ℂ := (x : ℂ) + y * I
    have hq : 0 ≤ q.im := upper_height x y hy
    have him : q.im = y := by simp [q]
    have hr : exp (-y) ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (radius_mem y hy)
    have hnorm : ‖(exp 1 : ℂ) / 2 * z q‖ = exp 1 / 2 * exp (-y) := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le,
        z, Complex.norm_exp, Complex.I_mul_re, him]
      simp
    have hle : ‖∫ t in (0 : ℝ)..1, w X (radial q t)‖ ≤
        ∫ t in (0 : ℝ)..1, U X (exp (-y) * t) := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
        (radial_U_integrable hc hr)
      apply Filter.Eventually.of_forall
      intro t ht
      have h := hw _ (radial_upper hq ht)
      rw [radius_radial q ht.1, him] at h
      exact h
    have he : exp (-2 * y) = exp (-y) ^ 2 := by
      rw [sq, ← exp_add]
      congr 1
      ring
    change ‖V X q‖ ≤ majorant y
    have hV : ‖V X q‖ = ‖v X q‖ := by rw [v, norm_mul, Complex.norm_I, one_mul]
    rw [hV, hv _ hq, majorant, he]
    exact (norm_add_le _ _).trans ((add_le_add hnorm.le hle).trans
      (radial_U_upper hU0 hc hcv hid (integral_U hv hwπ hX) hr))
  · intro y hy
    have h := congrArg Complex.im (v_pi_height hv hwπ y hy)
    simpa only [v, Complex.I_mul_im, Complex.neg_im, Complex.ofReal_im, neg_zero] using h
  · intro y hy
    have h := congrArg Complex.re (v_pi_height hv hwπ y hy)
    simp only [v, Complex.I_mul_re, Complex.neg_re, Complex.ofReal_re, neg_inj] at h
    rw [h]
    exact radial_U_lower hU0 hc hm hid (Ioc_subset_Icc_self (radius_mem y hy))

/-- The imaginary part of the radial integral is nonnegative on the upper semicircle. -/
theorem sin_re_lower
    (hv : ∀ q : ℂ, 0 ≤ q.im → v X q = (Real.exp 1 : ℂ) / 2 * z q +
      ∫ t in (0 : ℝ)..1, w X (radial q t))
    (hint : ∀ q : ℂ, 0 ≤ q.im →
      IntervalIntegrable (fun t : ℝ => w X (radial q t)) volume 0 1)
    (hwim : ∀ t ∈ Icc (0 : ℝ) π, ∀ r ∈ Ioc (0 : ℝ) 1,
      0 ≤ (w X (radial t r)).im) :
    ∀ t ∈ Icc (0 : ℝ) π, exp 1 / 2 * sin t ≤ (Complex.sin (X t)).re := by
  intro t ht
  have ht0 : 0 ≤ (t : ℂ).im := by simp
  have hn : 0 ≤ (∫ r in (0 : ℝ)..1, w X (radial t r)).im := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hcomm : (∫ r in Ioc (0 : ℝ) 1, (w X (radial t r)).im) =
        (∫ r in Ioc (0 : ℝ) 1, w X (radial t r)).im := integral_im (hint t ht0).1
    rw [← hcomm]
    apply integral_nonneg_of_ae
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall
      (fun r hr => hwim t ht r hr))
  have hvim : (v X t).im = (Complex.sin (X t)).re := by
    rw [v, Complex.I_mul_im, V, Complex.sub_re, Complex.sub_re,
      ← Complex.ofReal_cos, mul_assoc, ← Complex.ofReal_mul, Complex.I_mul_re,
      Complex.ofReal_im, neg_zero, sub_zero, Complex.I_re, sub_zero]
  have hz : ((exp 1 : ℂ) / 2 * z t).im = exp 1 / 2 * sin t := by
    rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_div, Complex.mul_im,
      Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re, z, Complex.exp_im,
      Complex.I_mul_re, Complex.I_mul_im, Complex.ofReal_im, neg_zero, exp_zero,
      one_mul, Complex.ofReal_re]
  rw [← hvim, hv t ht0, Complex.add_im, hz]
  exact le_add_of_nonneg_right hn

end Krzyz.Abel
end
end

end SourceVBounds

/- Original module Krzyz.ModelMean. -/
section SourceModelMean

/-! The zero Fourier mode of the model remainder. -/

open Set Filter Topology Complex MeasureTheory
open scoped Interval
open Krzyz.Slit (upper)
section
noncomputable section
namespace Krzyz.Abel

private theorem horizontal_mean_eq (F : ℂ → ℂ)
    (hd : DiffContOnCl ℂ F upper) (p : ℝ)
    (hper : ∀ q ∈ closure upper, F (q + p) = F q)
    (Y : ℝ) (hY : 0 ≤ Y) :
    (∫ t : ℝ in (0 : ℝ)..p, F (t : ℂ)) =
      ∫ t : ℝ in (0 : ℝ)..p, F ((t : ℂ) + (Y : ℂ) * I) := by
  have hclosed : (⟨(0 : ℝ), 0⟩ : ℂ) ∈ closure upper := by
    rw [upper, closure_setOfPred_lt_im]
    simp
  have hbox : ([[((0 : ℂ)).re, (((p : ℂ) + (Y : ℂ) * I)).re]] ×ℂ
      [[((0 : ℂ)).im, (((p : ℂ) + (Y : ℂ) * I)).im]]) ⊆ closure upper := by
    intro q hq
    rw [upper, closure_setOfPred_lt_im]
    have hv : q.im ∈ uIcc (0 : ℝ) Y := by simpa using hq.2
    rw [uIcc_of_le hY] at hv
    exact hv.1
  have hrect := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    F (0 : ℂ) ((p : ℂ) + (Y : ℂ) * I)
    (hd.continuousOn.mono hbox) (hd.differentiableOn.mono (by
      intro q hq
      change 0 < q.im
      have hv : q.im ∈ Ioo (min (0 : ℝ) Y) (max (0 : ℝ) Y) := by
        simpa using hq.2
      simpa [min_eq_left hY] using hv.1))
  have hside : (∫ y : ℝ in (0 : ℝ)..Y, F ((p : ℂ) + (y : ℂ) * I)) =
      ∫ y : ℝ in (0 : ℝ)..Y, F ((0 : ℂ) + (y : ℂ) * I) := by
    apply intervalIntegral.integral_congr
    intro y hy
    have hy0 : 0 ≤ y := (by simpa [uIcc_of_le hY] using hy : y ∈ Icc (0 : ℝ) Y).1
    have hq : (y : ℂ) * I ∈ closure upper := by
      rw [upper, closure_setOfPred_lt_im]
      simpa using hy0
    simpa [add_comm] using hper ((y : ℂ) * I) hq
  have hrect' :
      (∫ t : ℝ in (0 : ℝ)..p, F (t : ℂ)) -
      (∫ t : ℝ in (0 : ℝ)..p, F ((t : ℂ) + (Y : ℂ) * I)) +
      I * (∫ y : ℝ in (0 : ℝ)..Y, F ((p : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ in (0 : ℝ)..Y, F ((0 : ℂ) + (y : ℂ) * I)) = 0 := by
    simpa [smul_eq_mul] using hrect
  rw [hside] at hrect'
  apply sub_eq_zero.mp
  simpa using hrect'

private theorem ModelInverse.diffCont_V {X : ℂ → ℂ} (hm : ModelInverse X) :
    DiffContOnCl ℂ (V X) upper := by
  have hX : DiffContOnCl ℂ X upper :=
    ⟨hm.primary.1.differentiableOn, hm.cont⟩
  have hsin : DiffContOnCl ℂ (fun q => Complex.sin (X q)) upper := by
    have hs : Differentiable ℂ (fun z : ℂ => Complex.sin z) := by fun_prop
    exact hs.comp_diffContOnCl hX
  have hrest : DiffContOnCl ℂ
      (fun q : ℂ => I * (Real.exp 1 : ℂ) * Complex.cos q + I) upper := by
    have hd : Differentiable ℂ
        (fun q : ℂ => I * (Real.exp 1 : ℂ) * Complex.cos q + I) := by fun_prop
    exact hd.diffContOnCl
  convert hsin.sub hrest using 1
  ext q
  simp only [Pi.sub_apply, V]
  ring

private theorem ModelInverse.periodic_X_closed {X : ℂ → ℂ} (hm : ModelInverse X) :
    ∀ q ∈ closure upper,
      X (q + (Phase.period 1 : ℂ)) = X q + (Phase.period 1 : ℂ) := by
  have hsub : ∀ q ∈ closure upper, q + (Phase.period 1 : ℂ) ∈ closure upper := by
    intro q hq
    rw [upper, closure_setOfPred_lt_im] at hq ⊢
    simpa using hq
  have hEq : Set.EqOn (fun q : ℂ => X (q + (Phase.period 1 : ℂ)))
      (fun q => X q + (Phase.period 1 : ℂ)) upper := by
    intro q hq
    exact (hm.primary.2 q hq).2.2.2
  have hc₁ : ContinuousOn (fun q : ℂ => X (q + (Phase.period 1 : ℂ)))
      (closure upper) :=
    hm.cont.comp (continuous_id.add_const _).continuousOn hsub
  have hc₂ : ContinuousOn (fun q : ℂ => X q + (Phase.period 1 : ℂ))
      (closure upper) := hm.cont.add continuousOn_const
  exact hEq.of_subset_closure hc₁ hc₂ subset_closure subset_rfl

private theorem ModelInverse.periodic_V_closed {X : ℂ → ℂ} (hm : ModelInverse X) :
    ∀ q ∈ closure upper,
      V X (q + (Phase.period 1 : ℂ)) = V X q := by
  intro q hq
  have hX := hm.periodic_X_closed q hq
  unfold V
  rw [hX]
  simp [Phase.period, Complex.sin_add_two_pi, Complex.cos_add_two_pi]

private theorem majorant_tendsto_zero : Tendsto majorant atTop (𝓝 0) := by
  have h₁ : Tendsto (fun y : ℝ => Real.exp (-y)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have h₂ : Tendsto (fun y : ℝ => Real.exp (-(2 * y))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr tendsto_id)
  have h := (h₁.const_mul C).add (h₂.const_mul (Real.exp 1 - 1 - C))
  have h' : Tendsto (fun y : ℝ => C * Real.exp (-y) +
      (Real.exp 1 - 1 - C) * Real.exp (-(2*y))) atTop (𝓝 0) := by
    simpa using h
  change Tendsto (fun y : ℝ => C * Real.exp (-y) +
    (Real.exp 1 - 1 - C) * Real.exp (-2*y)) atTop (𝓝 0)
  convert h' using 1
  funext y
  congr 2
  ring_nf

/-- The holomorphic model remainder has zero average on a boundary period. -/
theorem ModelInverse.mean_V_zero {X : ℂ → ℂ} (hm : ModelInverse X)
    (hb : Bounds (V X)) :
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi, V X (t : ℂ)) = 0 := by
  let p : ℝ := Phase.period 1
  have hEq (Y : ℝ) (hY : 0 ≤ Y) :
      (∫ t : ℝ in (0 : ℝ)..p, V X (t : ℂ)) =
        ∫ t : ℝ in (0 : ℝ)..p, V X ((t : ℂ) + (Y : ℂ) * I) :=
    horizontal_mean_eq (V X) hm.diffCont_V p hm.periodic_V_closed Y hY
  have hBound (Y : ℝ) (hY : 0 ≤ Y) :
      ‖∫ t : ℝ in (0 : ℝ)..p, V X (t : ℂ)‖ ≤ majorant Y * |p| := by
    rw [hEq Y hY]
    simpa only [sub_zero] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := p) (fun t _ => hb.norm t Y hY))
  have hlim : Tendsto (fun Y : ℝ => majorant Y * |p|) atTop (𝓝 0) := by
    simpa using majorant_tendsto_zero.mul_const |p|
  have hle : ‖∫ t : ℝ in (0 : ℝ)..p, V X (t : ℂ)‖ ≤ 0 :=
    ge_of_tendsto hlim ((eventually_ge_atTop (0 : ℝ)).mono fun Y hY => hBound Y hY)
  have hz : (∫ t : ℝ in (0 : ℝ)..p, V X (t : ℂ)) = 0 :=
    norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  simpa only [p, Phase.period, Nat.cast_one, mul_one] using hz

/-- The explicit mean of the model boundary height. -/
theorem ModelInverse.sine_mean {X : ℂ → ℂ} (hm : ModelInverse X)
    (hb : Bounds (V X)) :
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      (Complex.sin (X t)).im / Real.exp 1 - Real.cos t) =
      2 * Real.pi / Real.exp 1 := by
  let p : ℝ := 2 * Real.pi
  have hclose (t : ℝ) : (t : ℂ) ∈ closure upper := by
    rw [upper, closure_setOfPred_lt_im]
    simp
  have hc : Continuous (fun t : ℝ => V X (t : ℂ)) := by
    exact hm.diffCont_V.continuousOn.comp_continuous continuous_ofReal hclose
  have hInt : IntervalIntegrable (fun t : ℝ => V X (t : ℂ)) volume 0 p :=
    hc.intervalIntegrable 0 p
  have hIm : IntervalIntegrable (fun t : ℝ => (V X (t : ℂ)).im) volume 0 p :=
    (Complex.continuous_im.comp hc).intervalIntegrable 0 p
  have hIm0 : (∫ t : ℝ in (0 : ℝ)..p, (V X (t : ℂ)).im) = 0 := by
    have he := intervalIntegral.intervalIntegral_im hInt
    simp only [RCLike.im_eq_complex_im] at he
    rw [he, hm.mean_V_zero hb]
    rfl
  have hpoint (t : ℝ) :
      (Complex.sin (X t)).im / Real.exp 1 - Real.cos t =
        (V X (t : ℂ)).im * (Real.exp 1)⁻¹ + (Real.exp 1)⁻¹ := by
    have he : (V X (t : ℂ)).im =
        (Complex.sin (X t)).im - Real.exp 1 * Real.cos t - 1 := by
      simp only [V, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re,
        Complex.cos_ofReal_im, zero_mul, one_mul, zero_add]
      ring
    rw [he]
    field_simp [Real.exp_ne_zero]
    ring
  calc
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      (Complex.sin (X t)).im / Real.exp 1 - Real.cos t) =
      ∫ t : ℝ in (0 : ℝ)..p,
        (V X (t : ℂ)).im * (Real.exp 1)⁻¹ + (Real.exp 1)⁻¹ := by
        congr 1
        funext t
        exact hpoint t
    _ = (∫ t : ℝ in (0 : ℝ)..p, (V X (t : ℂ)).im) *
        (Real.exp 1)⁻¹ + (∫ _t : ℝ in (0 : ℝ)..p, (Real.exp 1)⁻¹) := by
        rw [intervalIntegral.integral_add (hIm.mul_const _) intervalIntegrable_const,
          intervalIntegral.integral_mul_const]
    _ = 2 * Real.pi / Real.exp 1 := by
      rw [hIm0, intervalIntegral.integral_const]
      simp [p, div_eq_mul_inv]

end Krzyz.Abel
end
end

end SourceModelMean

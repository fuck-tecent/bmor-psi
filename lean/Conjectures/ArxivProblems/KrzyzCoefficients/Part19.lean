import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Conjectures.ArxivProblems.KrzyzCoefficients.Part18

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

/- Original module Krzyz.RayPi. -/
section SourceRayPi

/-!
# Lower bound at π for the contour proof of the Abel estimate

The uniform quadratic minorant integrates to 161/150. The upper-half-plane
hypotheses enter only through the boundary estimates and ray integrability.
-/

open Set MeasureTheory Real
section
noncomputable section
namespace Krzyz.Abel

namespace RayPi

/-- A common minorant for the negative real part of the integrand at π. -/
def minorant (y : ℝ) : ℝ := 23 / 20 * (exp (-y) - 1 / 30 * (exp (-y) * y ^ 2))

private lemma second_moment :
    (∫ y : ℝ in Ioi 0, exp (-y) * y ^ 2) = 2 := by
  have h := Gamma_eq_integral (show (0 : ℝ) < (↑(2 : ℕ) : ℝ) + 1 by norm_num)
  rw [Gamma_nat_eq_factorial, add_sub_cancel_right] at h
  simp_rw [rpow_natCast] at h
  norm_num [Nat.factorial] at h
  exact h.symm

lemma minorant_integral :
    IntegrableOn minorant (Ioi 0) ∧ (∫ y in Ioi 0, minorant y) = 161 / 150 := by
  have h₂ : Integrable (fun y : ℝ => exp (-y) * y ^ 2) (volume.restrict (Ioi 0)) := by
    by_contra h
    have he := second_moment
    rw [integral_undef h] at he
    norm_num at he
  have h₁ : Integrable (fun y : ℝ => exp (-y)) (volume.restrict (Ioi 0)) :=
    integrableOn_exp_neg_Ioi 0
  refine ⟨(h₁.sub (h₂.const_mul (1 / 30 : ℝ))).const_mul _, ?_⟩
  unfold minorant
  rw [integral_const_mul, integral_sub h₁ (h₂.const_mul (1 / 30 : ℝ)),
    integral_const_mul, integral_exp_neg_Ioi_zero, second_moment]
  norm_num

lemma minorant_le {V : ℂ → ℂ} {b y : ℝ} (hv : Bounds V) (hb : 7.5 ≤ b) (hy : 0 ≤ y) :
    minorant y ≤ -(V ((π : ℂ) + y * Complex.I) * kernel b ((π : ℂ) + y * Complex.I) *
      Complex.I).re := by
  obtain ⟨hk, hbound⟩ := kernel_lower hb y
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, hv.re y hy,
    mul_zero, zero_mul, mul_one, zero_sub, zero_add, neg_neg]
  calc
    _ = exp (-y) * (23 / 20 * (1 - y ^ 2 / 30)) := by unfold minorant; ring
    _ ≤ exp (-y) * (C * (kernel b ((π : ℂ) + y * Complex.I)).re) :=
      mul_le_mul_of_nonneg_left hbound (exp_pos _).le
    _ = C * exp (-y) * (kernel b ((π : ℂ) + y * Complex.I)).re := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hv.im y hy) hk

end RayPi

/-- Contribution of the upward ray through π for all b ≥ 7.5. -/
theorem ray_pi_lower {V : ℂ → ℂ} {b : ℝ} (hv : Bounds V) (hb : 7.5 ≤ b)
    (hi : IntegrableOn (fun y : ℝ => V ((π : ℂ) + y * Complex.I) *
      kernel b ((π : ℂ) + y * Complex.I) * Complex.I) (Ioi (0 : ℝ))) :
    1.07 < -(ray V b π).re := by
  obtain ⟨hm, he⟩ := RayPi.minorant_integral
  unfold ray
  rw [← RCLike.re_eq_complex_re, ← integral_re hi, ← integral_neg]
  exact lt_of_lt_of_le (by rw [he]; norm_num : (1.07 : ℝ) < ∫ y in Ioi 0, RayPi.minorant y)
    (integral_mono_ae hm hi.re.neg ((ae_restrict_mem measurableSet_Ioi).mono
      fun _ hy => RayPi.minorant_le hv hb (le_of_lt hy)))

end Krzyz.Abel
end
end

end SourceRayPi

/- Original module Krzyz.RayCombination. -/
section SourceRayCombination

/-! # The combined bound on both rays in the Abel estimate -/

open Real MeasureTheory
section
noncomputable section
namespace Krzyz.Abel

variable {V : ℂ → ℂ} {b : ℝ}

/-- The bound at π using the regularity needed for contour deformation. -/
theorem ray_pi_lower_of_diff (ha : DiffContOnCl ℂ V Slit.upper) (hv : Bounds V)
    (hb : 7.5 ≤ b) : 1.07 < -(ray V b π).re :=
  ray_pi_lower hv hb (integrable_ray ha hv (by linarith : 0 ≤ b) pi_pos.le)

/-- The b ray is subtracted in the orientation of the deformed interval. -/
theorem trace_weight_lt {p : ℝ → ℝ} (ha : DiffContOnCl ℂ V Slit.upper) (hv : Bounds V)
    (hp : ∀ t : ℝ, (V t).re = p t) (hb : 7.5 ≤ b) :
    (∫ t in π..b, p t * k b t) < 1.89 := by
  rw [ray_deform ha hv hp hb, Complex.sub_re]
  have hr := (Complex.abs_re_le_norm (ray V b b)).trans_lt (norm_ray_self_lt hv b)
  linarith [(abs_lt.mp hr).1, ray_pi_lower_of_diff ha hv hb]

end Krzyz.Abel
end
end

end SourceRayCombination

/- Original module Krzyz.Weighted. -/
section SourceWeighted

/-!
# Weighted positivity from positivity of initial integrals

This file isolates the real-variable implication used for the weighted-tail
comparison in the inverse-phase argument.  No claim about the coefficient
problem or the Abel identity is made here.
-/

section
noncomputable section

open MeasureTheory Set

namespace Krzyz.Weighted

/-- The extra weight used on the right tail in §5 of the inverse-phase
manuscript. -/
def tailWeight (x l t : ℝ) : ℝ := (t + 4) / ((t - x) * Real.sqrt (t - l))

/-- A positive weight with nonpositive derivative preserves strict positivity
of an integrable function whose interval prefixes are nonnegative and whose
total integral is strictly positive.  Absolute continuity allows the density
to be merely integrable (and thus to have an integrable endpoint singularity).
-/
theorem integral_pos_of_nonneg_prefix
    {R b : ℝ} (hRb : R < b) {g w : ℝ → ℝ}
    (hg : IntervalIntegrable g volume R b)
    (hprefix : ∀ t ∈ Icc R b, 0 ≤ ∫ s in R..t, g s)
    (htotal : 0 < ∫ s in R..b, g s)
    (hw : AbsolutelyContinuousOnInterval w R b)
    (hw_pos : ∀ t ∈ Icc R b, 0 < w t)
    (hw_deriv : ∀ t ∈ Icc R b, deriv w t ≤ 0) :
    0 < ∫ t in R..b, g t * w t := by
  let G : ℝ → ℝ := fun t ↦ ∫ s in R..t, g s
  have hG : AbsolutelyContinuousOnInterval G R b := by
    simpa [G] using hg.absolutelyContinuousOnInterval_intervalIntegral
      (c := R) (by
        rw [uIcc_of_le hRb.le]
        exact ⟨le_rfl, hRb.le⟩)
  have hG_deriv : ∀ᵐ t ∂volume, t ∈ uIoc R b → deriv G t = g t := by
    filter_upwards [hg.ae_hasDerivAt_integral] with t ht
    intro htI
    have hder : HasDerivAt G (g t) t := by
      simpa [G] using ht (uIoc_subset_uIcc htI) R (by
        rw [uIcc_of_le hRb.le]
        exact ⟨le_rfl, hRb.le⟩)
    exact hder.deriv
  have hparts := hw.integral_mul_deriv_eq_deriv_mul hG
  have hmain :
      (∫ t in R..b, g t * w t) =
        w b * (∫ t in R..b, g t) - ∫ t in R..b, deriv w t * G t := by
    calc
      (∫ t in R..b, g t * w t) = ∫ t in R..b, w t * deriv G t := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hG_deriv] with t ht
        intro htI
        rw [ht htI]
        ring
      _ = w b * G b - w R * G R - ∫ t in R..b, deriv w t * G t := hparts
      _ = w b * (∫ t in R..b, g t) - ∫ t in R..b, deriv w t * G t := by
        simp [G, intervalIntegral.integral_same]
  have hweighted_prefix_nonpos :
      (∫ t in R..b, deriv w t * G t) ≤ 0 := by
    have hneg : 0 ≤ ∫ t in R..b, -(deriv w t * G t) := by
      apply intervalIntegral.integral_nonneg hRb.le
      intro t ht
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (hw_deriv t ht) (hprefix t ht))
    exact neg_nonneg.mp (by simpa only [intervalIntegral.integral_neg] using hneg)
  have hendpoint : 0 < w b * (∫ t in R..b, g t) :=
    mul_pos (hw_pos b ⟨hRb.le, le_rfl⟩) htotal
  rw [hmain]
  linarith

lemma tailWeight_deriv_neg {l x t : ℝ} (hlx : l < x) (hx4 : -4 ≤ x) (hxt : x < t) :
    deriv (tailWeight x l) t < 0 := by
  have htl := sub_pos.mpr (hlx.trans hxt)
  have hs := Real.sqrt_pos.mpr htl
  have htx := sub_pos.mpr hxt
  have hd := hasDerivAt_id' t
  have hs' := ((hd.sub_const l).sqrt htl.ne')
  have hn := (hd.add_const 4).fun_div
    ((hd.sub_const x).fun_mul hs') (mul_pos htx hs).ne'
  unfold tailWeight
  rw [hn.deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (mul_pos htx hs))
  have hp : 0 < (t + 4) * ((t - x) * (1 / (2 * Real.sqrt (t - l)))) :=
    mul_pos (by linarith) (mul_pos htx (by positivity))
  have hq : 0 ≤ (x + 4) * Real.sqrt (t - l) := mul_nonneg (by linarith) hs.le
  linarith

/-- The weight used after (D) has all its required properties even at x = −4. -/
theorem tailWeight_integral_pos
    {l x R b : ℝ} (hlx : l < x) (hx4 : -4 ≤ x) (hxR : x < R) (hRb : R < b)
    {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume R b)
    (hprefix : ∀ t ∈ Icc R b, 0 ≤ ∫ s in R..t, g s)
    (htotal : 0 < ∫ s in R..b, g s) :
    0 < ∫ t in R..b, g t * tailWeight x l t := by
  have hxt {t : ℝ} (ht : t ∈ Icc R b) : x < t := hxR.trans_le ht.1
  have htl {t : ℝ} (ht : t ∈ Icc R b) : 0 < t - l := sub_pos.mpr (hlx.trans (hxt ht))
  have hden {t : ℝ} (ht : t ∈ Icc R b) : 0 < (t - x) * Real.sqrt (t - l) :=
    mul_pos (sub_pos.mpr (hxt ht)) (Real.sqrt_pos.mpr (htl ht))
  apply integral_pos_of_nonneg_prefix hRb hg hprefix htotal
  · apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le hRb.le]
    unfold tailWeight
    exact (contDiffOn_id.add contDiffOn_const).div
      ((contDiffOn_id.sub contDiffOn_const).mul
        ((contDiffOn_id.sub contDiffOn_const).sqrt fun _ ht => (htl ht).ne'))
      fun _ ht => (hden ht).ne'
  · exact fun t ht => div_pos (by linarith [hxt ht]) (hden ht)
  · exact fun t ht => (tailWeight_deriv_neg hlx hx4 (hxt ht)).le

end Krzyz.Weighted
end
end

end SourceWeighted

/- Original module Krzyz.KernelIntegral. -/
section SourceKernelIntegral

section
noncomputable section

open Set MeasureTheory intervalIntegral Real

namespace Krzyz.AbelPrefix

lemma integral_rational_kernel {A C : ℝ} (hA : 0 < A) (hC : 0 < C) :
    (∫ z in (-1 : ℝ)..1,
      2 / (((A + C) / 2) * (1 + z ^ 2) - (A - C) * z)) =
        π / Real.sqrt (A * C) := by
  let m : ℝ := (A + C) / 2
  let q : ℝ := Real.sqrt (A * C) / m
  let h : ℝ := (A - C) / (A + C)
  have hm : 0 < m := by dsimp [m]; linarith
  have hq : 0 < q := div_pos (Real.sqrt_pos.mpr (mul_pos hA hC)) hm
  have hAplusC : A + C ≠ 0 := ne_of_gt (add_pos hA hC)
  have hden : m ^ 2 - ((A - C) / 2) ^ 2 = A * C := by
    dsimp [m]
    ring
  have hcomp : ∀ z : ℝ,
      m * (1 + z ^ 2) - (A - C) * z = m * ((z - h) ^ 2 + q ^ 2) := by
    intro z
    dsimp [m, q, h]
    have hsq : (Real.sqrt (A * C)) ^ 2 = A * C := sq_sqrt (le_of_lt (mul_pos hA hC))
    field_simp
    nlinarith [hden, hsq]
  have hshift := (integral_inv_sq_add_sq (a := (-1 : ℝ) - h) (b := 1 - h) hq.ne')
  have hscale : (∫ z in (-1 : ℝ)..1, 2 / (m * ((z - h)^2 + q^2))) =
      2 / m * (q⁻¹ * (arctan ((1 - h) / q) - arctan ((-1 - h) / q))) := by
    rw [show (fun z : ℝ => 2 / (m * ((z - h)^2 + q^2)) : ℝ → ℝ) =
      (fun z => (2 / m) * ((z - h)^2 + q^2)⁻¹) by funext z; field_simp]
    rw [intervalIntegral.integral_const_mul]
    have htrans : (∫ z in (-1 : ℝ)..1, ((z - h)^2 + q^2)⁻¹) =
        ∫ y in (-1 : ℝ) - h..1 - h, (y ^ 2 + q ^ 2)⁻¹ := by
      exact integral_comp_sub_right (a := (-1 : ℝ)) (b := 1)
        (f := fun y : ℝ => (y ^ 2 + q ^ 2)⁻¹) h
    rw [htrans]
    have hs := congrArg (fun x : ℝ => (2 / m) * x) hshift
    simpa [add_comm] using hs
  have hrat : (∫ z in (-1 : ℝ)..1,
      2 / (m * (1 + z ^ 2) - (A - C) * z)) =
        2 / m * (q⁻¹ * (arctan ((1 - h) / q) - arctan ((-1 - h) / q))) := by
    calc
      (∫ z in (-1 : ℝ)..1, 2 / (m * (1 + z ^ 2) - (A - C) * z)) =
          ∫ z in (-1 : ℝ)..1, 2 / (m * ((z - h) ^ 2 + q ^ 2)) := by
            apply intervalIntegral.integral_congr_ae
            filter_upwards [] with z hz
            rw [hcomp z]
      _ = 2 / m * (q⁻¹ * (arctan ((1 - h) / q) - arctan ((-1 - h) / q))) := hscale
  have hratios : (1 - h) / q = Real.sqrt (C / A) ∧
      (-1 - h) / q = -Real.sqrt (A / C) := by
    have hsqrtAC : Real.sqrt (A * C) = Real.sqrt A * Real.sqrt C :=
      Real.sqrt_mul (le_of_lt hA) C
    constructor
    · dsimp [m, q, h]
      rw [Real.sqrt_div (le_of_lt hC) A, hsqrtAC]
      field_simp [hA.ne', hC.ne', hAplusC]
      nlinarith [sq_sqrt (le_of_lt hA), sq_sqrt (le_of_lt hC)]
    · dsimp [m, q, h]
      rw [Real.sqrt_div (le_of_lt hA) C, hsqrtAC]
      field_simp [hA.ne', hC.ne', hAplusC]
      nlinarith [sq_sqrt (le_of_lt hA), sq_sqrt (le_of_lt hC)]
  have hangle : arctan ((1 - h) / q) - arctan ((-1 - h) / q) = π / 2 := by
    rw [hratios.1, hratios.2, arctan_neg]
    have hroot : Real.sqrt (C / A) = (Real.sqrt (A / C))⁻¹ := by
      rw [Real.sqrt_div (le_of_lt hC) A, Real.sqrt_div (le_of_lt hA) C]
      field_simp [hA.ne', hC.ne']
    rw [hroot, arctan_inv_of_pos (Real.sqrt_pos.mpr (div_pos hA hC))]
    ring
  rw [hrat, hangle]
  dsimp [m, q]
  field_simp

lemma intervalIntegrable_kernel {t d b : ℝ} (htd : t < d) (hdb : d < b) :
    IntervalIntegrable
      (fun u : ℝ => 1 / ((b - u) * Real.sqrt (u - t) * Real.sqrt (d - u)))
      volume t d := by
  let r : ℝ := (d - t) / 2
  let c : ℝ := (t + d) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hbt : t < b := lt_trans htd hdb
  have hCheb := Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv
  have hscale : IntervalIntegrable
      (fun y : ℝ => Real.sqrt (1 - (y / r) ^ 2)⁻¹) volume (-r) r := by
    have := hCheb.comp_mul_left (c := r⁻¹)
    simpa [div_eq_mul_inv, inv_inv, hr.ne', mul_comm] using this
  have hshift : IntervalIntegrable
      (fun u : ℝ => Real.sqrt (1 - ((u - c) / r) ^ 2)⁻¹) volume t d := by
    have := hscale.comp_add_right (-c)
    have hc1 : c - r = t := by dsimp [c, r]; ring
    have hc2 : r + c = d := by dsimp [c, r]; ring
    rw [show t = c - r by rw [hc1], show d = r + c by rw [hc2]]
    simpa [sub_eq_add_neg, add_comm] using this
  have hcont : ContinuousOn (fun u : ℝ => (1 / r) * (b - u)⁻¹) (Set.uIcc t d) := by
    apply ContinuousOn.mul continuousOn_const
    apply (continuousOn_const.sub continuousOn_id).inv₀
    intro u hu
    have hucc : u ∈ Set.Icc t d := by
      simpa [Set.uIcc_of_le htd.le] using hu
    have hud : u ≤ d := hucc.2
    have hbu : 0 < b - u := by linarith
    exact ne_of_gt hbu
  have hmul := hshift.continuousOn_mul hcont
  apply hmul.congr_uIoo
  intro u hu
  have hu' : u ∈ Set.Ioo t d := by
    simpa [Set.uIoo_of_le htd.le] using hu
  have hut : t < u := hu'.1
  have huSub : 0 < u - t := sub_pos.mpr hut
  have hsqrt : Real.sqrt (u - t) * Real.sqrt (d - u) =
      r * Real.sqrt (1 - ((u - c) / r) ^ 2) := by
    have hsqrt_mul : Real.sqrt (u - t) * Real.sqrt (d - u) =
        Real.sqrt ((u - t) * (d - u)) := by
      rw [← Real.sqrt_mul (le_of_lt huSub)]
    have harg : (u - t) * (d - u) = r ^ 2 * (1 - ((u - c) / r) ^ 2) := by
      dsimp [r, c]
      field_simp
      ring
    rw [hsqrt_mul, harg, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs,
      abs_of_pos hr]
  change (1 / r * (b - u)⁻¹ * Real.sqrt (1 - ((u - c) / r) ^ 2)⁻¹) =
    1 / ((b - u) * Real.sqrt (u - t) * Real.sqrt (d - u))
  conv_rhs => rw [mul_assoc]
  rw [hsqrt]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

lemma integral_arcsine_kernel {m r : ℝ} (hr : 0 < r) (hmr : r < m) :
    (∫ x in (-1 : ℝ)..1, (m - r * x)⁻¹ * Real.sqrt (1 - x ^ 2)⁻¹) =
      ∫ z in (-1 : ℝ)..1, 2 / (m * (1 + z ^ 2) - 2 * r * z) := by
  let φ : ℝ → ℝ := fun z => 2 * z / (1 + z ^ 2)
  let g : ℝ → ℝ := fun x => (m - r * x)⁻¹ * Real.sqrt (1 - x ^ 2)⁻¹
  let q : ℝ → ℝ := fun z => 2 / (m * (1 + z ^ 2) - 2 * r * z)
  have hdenx : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < m - r * x := by
    intro x hx
    have hx1 : x ≤ 1 := hx.2
    nlinarith
  have hdencont0 : ContinuousOn (fun x : ℝ => (m - r * x)⁻¹) (Set.Icc (-1 : ℝ) 1) := by
    apply (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).inv₀
    intro x hx
    exact ne_of_gt (hdenx x hx)
  have hdencont : ContinuousOn (fun x : ℝ => (m - r * x)⁻¹) (Set.uIcc (-1 : ℝ) 1) := by
    apply hdencont0.mono
    simp
  have hcheb := Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv
  have hgint0 : IntervalIntegrable
      (fun x : ℝ => Real.sqrt (1 - x ^ 2)⁻¹ * (m - r * x)⁻¹) volume (-1) 1 := by
    simpa [mul_comm] using hcheb.continuousOn_mul hdencont
  have hgint : IntervalIntegrable g volume (-1) 1 := by
    simpa [g, mul_comm] using hgint0
  have hgcc : IntegrableOn g (Set.Icc (-1 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hgint
  have hgcont : ContinuousOn g (Set.Ioo (-1 : ℝ) 1) := by
    have hrootcont : ContinuousOn
        (fun x : ℝ => Real.sqrt (1 - x ^ 2)⁻¹) (Set.Ioo (-1 : ℝ) 1) := by
      have hbase : ContinuousOn (fun x : ℝ => Real.sqrt (1 - x ^ 2))
          (Set.Ioo (-1 : ℝ) 1) := by fun_prop
      have hinv := hbase.inv₀ (by
        intro x hx
        have : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        exact (Real.sqrt_pos.mpr this).ne')
      convert hinv using 1
      ext x
      exact Real.sqrt_inv (1 - x ^ 2)
    have hleft : ContinuousOn (fun x : ℝ => (m - r * x)⁻¹) (Set.Ioo (-1 : ℝ) 1) :=
      hdencont0.mono Set.Ioo_subset_Icc_self
    exact hleft.mul hrootcont
  have hphi_cc : ∀ z ∈ Set.Icc (-1 : ℝ) 1, φ z ∈ Set.Icc (-1 : ℝ) 1 := by
    intro z hz
    have hden : 0 < 1 + z ^ 2 := by positivity
    constructor
    · rw [le_div_iff₀ hden]
      nlinarith [sq_nonneg (z + 1)]
    · rw [div_le_iff₀ hden]
      nlinarith [sq_nonneg (z - 1)]
  have hphi_oo : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, φ z ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro z hz
    have hden : 0 < 1 + z ^ 2 := by positivity
    constructor
    · rw [lt_div_iff₀ hden]
      have hzp : 0 < z + 1 := by linarith [hz.1]
      have hsq : 0 < (z + 1) ^ 2 := by positivity
      nlinarith
    · rw [div_lt_iff₀ hden]
      have hzm : z - 1 < 0 := by linarith [hz.2]
      have hsq : 0 < (z - 1) ^ 2 := by nlinarith [sq_nonneg (z - 1)]
      nlinarith
  have hderiv (z : ℝ) : HasDerivAt φ (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2) z := by
    have hn : HasDerivAt (fun x : ℝ => 2 * x) 2 z := by
      simpa using (hasDerivAt_id z).const_mul 2
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * z) z := by
      change HasDerivAt (id ^ 2) (2 * z) z
      convert (hasDerivAt_id z).pow 2 using 1; simp [pow_one, mul_one]
    have hd : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * z) z := by
      simpa [add_comm] using hp.const_add 1
    have h := hn.div hd (by positivity)
    change HasDerivAt (fun x : ℝ => 2 * x / (1 + x ^ 2))
      (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2) z
    convert h using 1; ring
  have hderiv_nonneg : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      0 ≤ 2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2 := by
    intro z hz
    have : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    positivity
  have hpoint : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      q z = (g ∘ φ) z * (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2) := by
    intro z hzo
    have hphi : φ z ∈ Set.Ioo (-1 : ℝ) 1 := hphi_oo z hzo
    have harg : 1 - φ z ^ 2 = ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 := by
      change 1 - (2 * z / (1 + z ^ 2)) ^ 2 =
        ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2
      have hden : 1 + z ^ 2 ≠ 0 := by positivity
      field_simp [hden]
      ring
    have hfactor : 0 < (1 - z ^ 2) / (1 + z ^ 2) := by
      have hzsq : 0 < 1 - z ^ 2 := by nlinarith [hzo.1, hzo.2]
      positivity
    have hsqrt : Real.sqrt (1 - φ z ^ 2) = (1 - z ^ 2) / (1 + z ^ 2) := by
      rw [harg, Real.sqrt_sq_eq_abs, abs_of_pos hfactor]
    have hsqrt_inv : Real.sqrt ((1 - φ z ^ 2)⁻¹) =
        ((1 - z ^ 2) / (1 + z ^ 2))⁻¹ := by
      rw [Real.sqrt_inv, hsqrt]
    have hnum : 1 - z ^ 2 ≠ 0 := ne_of_gt (by nlinarith [hzo.1, hzo.2])
    have hden : 1 + z ^ 2 ≠ 0 := by positivity
    have hdenφ : m - r * φ z ≠ 0 := ne_of_gt (by
      have hφcc : φ z ∈ Set.Icc (-1 : ℝ) 1 := Set.mem_Icc_of_Ioo hphi
      exact hdenx (φ z) hφcc)
    change q z = (g (φ z)) * (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2)
    dsimp only [g]
    rw [hsqrt_inv]
    dsimp [q, φ]
    field_simp [hdenφ, hnum, hden]
  have hcomp_interval : IntervalIntegrable (fun z => (g ∘ φ) z * (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2))
      volume (-1) 1 := by
    have hqcont : ContinuousOn q (Set.Icc (-1 : ℝ) 1) := by
      have hDcont : ContinuousOn (fun z : ℝ => m * (1 + z ^ 2) - 2 * r * z)
          (Set.Icc (-1 : ℝ) 1) := by fun_prop
      have hDpos : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
          0 < m * (1 + z ^ 2) - 2 * r * z := by
        intro z hz
        have hmr0 : 0 < m - r := sub_pos.mpr hmr
        nlinarith [sq_nonneg (m * z - r)]
      change ContinuousOn (fun z : ℝ => 2 / (m * (1 + z ^ 2) - 2 * r * z))
        (Set.Icc (-1 : ℝ) 1)
      exact continuousOn_const.div hDcont (fun z hz => ne_of_gt (hDpos z hz))
    have hqint : IntegrableOn q (Set.Icc (-1 : ℝ) 1) volume :=
      hqcont.integrableOn_compact isCompact_Icc
    have hqinterval : IntervalIntegrable q volume (-1) 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hqint
    apply hqinterval.congr_uIoo
    intro z hz
    have hzo : z ∈ Set.Ioo (-1 : ℝ) 1 := by
      simpa [Set.uIoo_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hz
    exact hpoint z hzo
  have hcomp_int : IntegrableOn
      (fun z => (g ∘ φ) z * (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2))
      (Set.uIcc (-1 : ℝ) 1) volume :=
    (intervalIntegrable_iff' (f := fun z => (g ∘ φ) z *
      (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2)) (a := (-1 : ℝ)) (b := 1)
      (μ := volume)).mp hcomp_interval
  have hderiv_has : ∀ z ∈ Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1),
      HasDerivWithinAt φ (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2) (Set.Ioi z) z := by
    intro z hz
    have hz' : z ∈ Set.Ioo (-1 : ℝ) 1 := by simpa using hz
    exact (hderiv z).hasDerivWithinAt
  have hcont_phi : ContinuousOn φ (Set.uIcc (-1 : ℝ) 1) := by
    change ContinuousOn (fun z : ℝ => 2 * z / (1 + z ^ 2)) (Set.uIcc (-1 : ℝ) 1)
    apply (continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.add (continuousOn_id.pow 2))
    intro z hz
    have hpos : 0 < 1 + z ^ 2 := by positivity
    exact ne_of_gt hpos
  have hg_cont_image : ContinuousOn g (φ '' Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1)) := by
    simpa [min_eq_left (by norm_num : (-1 : ℝ) ≤ 1),
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)] using
        hgcont.mono (Set.image_subset_iff.mpr hphi_oo)
  have hphi_uicc : ∀ z ∈ Set.uIcc (-1 : ℝ) 1, φ z ∈ Set.Icc (-1 : ℝ) 1 := by
    intro z hz
    have hz' : z ∈ Set.Icc (-1 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hz
    exact hphi_cc z hz'
  have hg_int_image : IntegrableOn g (φ '' Set.uIcc (-1 : ℝ) 1) volume :=
    hgcc.mono_set (Set.image_subset_iff.mpr hphi_uicc)
  have hchange := intervalIntegral.integral_comp_mul_deriv'''
    (a := (-1 : ℝ)) (b := 1) (f := φ)
    (f' := fun z => 2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2) (g := g)
    hcont_phi hderiv_has hg_cont_image hg_int_image hcomp_int
  have hphi_endpoints : φ (-1) = -1 ∧ φ 1 = 1 := by
    constructor <;> norm_num [φ]
  rw [hphi_endpoints.1, hphi_endpoints.2] at hchange
  calc
    (∫ x in (-1 : ℝ)..1, g x) = ∫ z in (-1 : ℝ)..1,
        (g ∘ φ) z * (2 * (1 - z ^ 2) / (1 + z ^ 2) ^ 2) := hchange.symm
    _ = ∫ z in (-1 : ℝ)..1, q z := by
      apply intervalIntegral.integral_congr_uIoo
      intro z hz
      have hz' : z ∈ Set.Ioo (-1 : ℝ) 1 := by
        simpa [Set.uIoo_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hz
      exact (hpoint z hz').symm

lemma integral_arcsine_kernel_eval {m r : ℝ} (hr : 0 < r) (hmr : r < m) :
    (∫ x in (-1 : ℝ)..1, (m - r * x)⁻¹ * Real.sqrt (1 - x ^ 2)⁻¹) =
      π / Real.sqrt ((m + r) * (m - r)) := by
  have hA : 0 < m + r := by linarith
  have hC : 0 < m - r := sub_pos.mpr hmr
  have hrat := integral_rational_kernel hA hC
  have hden (z : ℝ) :
      ((m + r + (m - r)) / 2) * (1 + z ^ 2) - (m + r - (m - r)) * z =
        m * (1 + z ^ 2) - 2 * r * z := by ring
  calc
    (∫ x in (-1 : ℝ)..1, (m - r * x)⁻¹ * Real.sqrt (1 - x ^ 2)⁻¹) =
        ∫ z in (-1 : ℝ)..1, 2 / (m * (1 + z ^ 2) - 2 * r * z) :=
      integral_arcsine_kernel hr hmr
    _ = ∫ z in (-1 : ℝ)..1,
        2 / (((m + r + (m - r)) / 2) * (1 + z ^ 2) - (m + r - (m - r)) * z) := by
      apply intervalIntegral.integral_congr_uIoo
      intro z hz
      change 2 / (m * (1 + z ^ 2) - 2 * r * z) =
        2 / (((m + r + (m - r)) / 2) * (1 + z ^ 2) -
          (m + r - (m - r)) * z)
      rw [← hden z]
    _ = π / Real.sqrt ((m + r) * (m - r)) := by
      exact hrat

end Krzyz.AbelPrefix
end
end

end SourceKernelIntegral

/- Original module Krzyz.AbelPrefix. -/
section SourceAbelPrefix

section
noncomputable section

open MeasureTheory Set
open scoped Topology

namespace Krzyz.AbelPrefix

/-- The initial Abel integral of `p`, based at `R`. -/
def transform (p : ℝ → ℝ) (R u : ℝ) : ℝ :=
  ∫ t in R..u, p t / Real.sqrt (u - t)

/-- The arcsine kernel in the Fubini representation of the Abel transform. -/
def kernel (t d b : ℝ) : ℝ :=
  ∫ u in t..d, 1 / ((b - u) * Real.sqrt (u - t) * Real.sqrt (d - u))

/-- A continuous extension device for functions that are only specified to be continuous
on the compact interval under consideration. -/
def clip (R b t : ℝ) : ℝ := max R (min b t)

/-- The fixed-rectangle integrand used to swap the two triangular integrals.  The real square root
is zero when its argument is nonpositive, so this formula vanishes off the triangle `t < u < d`.
-/
def swapKernel (d b u t : ℝ) : ℝ :=
  1 / ((b - u) * Real.sqrt (u - t) * Real.sqrt (d - u))

def swapIntegrand (p : ℝ → ℝ) (R d b u t : ℝ) : ℝ :=
  p (clip R b t) * swapKernel d b u t

lemma swapIntegrand_factor {R d b u t : ℝ} (p : ℝ → ℝ) :
    swapIntegrand p R d b u t =
      (1 / ((b - u) * Real.sqrt (d - u))) *
        (p (clip R b t) / Real.sqrt (u - t)) := by
  simp [swapIntegrand, swapKernel, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

lemma clip_eq {R b t : ℝ} (ht : t ∈ Icc R b) : clip R b t = t := by
  rcases ht with ⟨hRt, htb⟩
  simp [clip, min_eq_right htb, max_eq_right hRt]

lemma continuous_clip (R b : ℝ) : Continuous (clip R b) := by
  change Continuous (fun t => max R (min b t))
  exact continuous_const.max (continuous_const.min continuous_id)

lemma continuous_clipped {R b : ℝ} (hRb : R ≤ b) {p : ℝ → ℝ}
    (hp : ContinuousOn p (Icc R b)) : Continuous (fun t => p (clip R b t)) := by
  have hmap : MapsTo (clip R b) univ (Icc R b) := by
    intro t _
    exact ⟨le_max_left _ _, max_le hRb (min_le_left _ _)⟩
  exact continuousOn_univ.mp (hp.comp (continuous_clip R b).continuousOn hmap)

lemma transform_clip_eq {R u b : ℝ} (hRu : R ≤ u) (hub : u ≤ b)
    (p : ℝ → ℝ) :
    transform (fun t => p (clip R b t)) R u = transform p R u := by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc R u := by
    rw [uIcc_of_le hRu] at ht
    exact ht
  have htb : t ∈ Icc R b := ⟨ht'.1, ht'.2.trans hub⟩
  change p (clip R b t) / Real.sqrt (u - t) = p t / Real.sqrt (u - t)
  rw [clip_eq htb]

lemma integral_swapIntegrand_left {R d b u : ℝ} (hRu : R ≤ u) (hud : u ≤ d)
    (hdb : d ≤ b) {p : ℝ → ℝ} :
    (∫ t in R..d, swapIntegrand p R d b u t) =
      (1 / ((b - u) * Real.sqrt (d - u))) * transform p R u := by
  have hub : u ≤ b := le_trans hud hdb
  have hEq : EqOn
      (fun t => p (clip R b t) / Real.sqrt (u - t))
      (indicator {t : ℝ | t ≤ u} (fun t => p (clip R b t) / Real.sqrt (u - t)))
      (uIcc R d) := by
    intro t ht
    by_cases htu : t ≤ u
    · simp [htu]
    · have hs : Real.sqrt (u - t) = 0 :=
        Real.sqrt_eq_zero_of_nonpos (by linarith)
      simp [htu, hs]
  calc
    (∫ t in R..d, swapIntegrand p R d b u t) =
        ∫ t in R..d, (1 / ((b - u) * Real.sqrt (d - u))) *
          (p (clip R b t) / Real.sqrt (u - t)) := by
            apply intervalIntegral.integral_congr
            intro t ht
            exact swapIntegrand_factor p
    _ = (1 / ((b - u) * Real.sqrt (d - u))) *
          (∫ t in R..d, p (clip R b t) / Real.sqrt (u - t)) :=
            by rw [intervalIntegral.integral_const_mul]
    _ = (1 / ((b - u) * Real.sqrt (d - u))) *
          (∫ t in R..u, p (clip R b t) / Real.sqrt (u - t)) := by
            rw [intervalIntegral.integral_congr hEq,
              intervalIntegral.integral_indicator ⟨hRu, hud⟩]
    _ = (1 / ((b - u) * Real.sqrt (d - u))) * transform p R u := by
          change (1 / ((b - u) * Real.sqrt (d - u))) *
            transform (fun t => p (clip R b t)) R u = _
          rw [transform_clip_eq hRu hub p]

lemma intervalIntegrable_swapIntegrand_right {R d b t : ℝ} (hRt : R ≤ t)
    (htd : t < d) (hdb : d < b) {p : ℝ → ℝ} :
    IntervalIntegrable (fun u => swapIntegrand p R d b u t) volume R d := by
  have hzero : EqOn (fun u => swapIntegrand p R d b u t) (fun _ => 0) (uIoc R t) := by
    intro u hu
    have hut : u ≤ t := by
      rw [uIoc_of_le hRt] at hu
      exact hu.2
    have hs : Real.sqrt (u - t) = 0 := Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hut)
    simp [swapIntegrand, swapKernel, hs]
  have hleft : IntervalIntegrable (fun u => swapIntegrand p R d b u t) volume R t := by
    exact (intervalIntegrable_congr hzero).2 (by simp)
  have hright := intervalIntegrable_kernel htd hdb
  have hright' : IntervalIntegrable (fun u => swapIntegrand p R d b u t) volume t d := by
    simpa [swapIntegrand, swapKernel] using hright.const_mul (p (clip R b t))
  exact hleft.trans hright'

lemma integral_swapIntegrand_right {R d b t : ℝ} (hRt : R ≤ t)
    (htd : t < d) (hdb : d < b) {p : ℝ → ℝ} :
    (∫ u in R..d, swapIntegrand p R d b u t) =
      p (clip R b t) * kernel t d b := by
  have hzero : EqOn (fun u => swapIntegrand p R d b u t) (fun _ => 0) (uIoc R t) := by
    intro u hu
    have hut : u ≤ t := by
      rw [uIoc_of_le hRt] at hu
      exact hu.2
    have hs : Real.sqrt (u - t) = 0 := Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hut)
    simp [swapIntegrand, swapKernel, hs]
  have hleft : IntervalIntegrable (fun u => swapIntegrand p R d b u t) volume R t := by
    exact (intervalIntegrable_congr hzero).2 (by simp)
  have hright := intervalIntegrable_kernel htd hdb
  have hright' : IntervalIntegrable (fun u => swapIntegrand p R d b u t) volume t d := by
    simpa [swapIntegrand, swapKernel] using hright.const_mul (p (clip R b t))
  have hsum := intervalIntegral.integral_add_adjacent_intervals hleft hright'
  have hleft_int : (∫ u in R..t, swapIntegrand p R d b u t) = 0 := by
    calc
      (∫ u in R..t, swapIntegrand p R d b u t) = ∫ _u in R..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        have hut : u ≤ t := by
          rw [uIcc_of_le hRt] at hu
          exact hu.2
        have hs : Real.sqrt (u - t) = 0 := Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hut)
        simp [swapIntegrand, swapKernel, hs]
      _ = 0 := by simp
  have hright_int : (∫ u in t..d, swapIntegrand p R d b u t) =
      p (clip R b t) * kernel t d b := by
    calc
      (∫ u in t..d, swapIntegrand p R d b u t) =
          ∫ u in t..d, p (clip R b t) *
            (1 / ((b - u) * Real.sqrt (u - t) * Real.sqrt (d - u))) := by
              apply intervalIntegral.integral_congr
              intro u hu
              rfl
      _ = p (clip R b t) *
            (∫ u in t..d, 1 / ((b - u) * Real.sqrt (u - t) * Real.sqrt (d - u))) :=
              by rw [intervalIntegral.integral_const_mul]
      _ = p (clip R b t) * kernel t d b := rfl
  simpa [hleft_int, hright_int] using hsum.symm

lemma norm_swapIntegrand {R d b t u : ℝ} (hud : u ≤ d)
    (hdb : d ≤ b) {p : ℝ → ℝ} :
    ‖swapIntegrand p R d b u t‖ =
      |p (clip R b t)| * swapKernel d b u t := by
  have hden : 0 ≤ (b-u) * Real.sqrt (u-t) * Real.sqrt (d-u) := by
    have hbu : 0 ≤ b-u := by linarith
    exact mul_nonneg (mul_nonneg hbu (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hk : 0 ≤ swapKernel d b u t := by
    change 0 ≤ 1 / ((b-u) * Real.sqrt (u-t) * Real.sqrt (d-u))
    exact div_nonneg (by norm_num) hden
  simp [swapIntegrand, Real.norm_eq_abs, abs_of_nonneg hk]

lemma integral_norm_swapIntegrand_right {R d b t : ℝ} (hRt : R ≤ t)
    (htd : t < d) (hdb : d < b) {p : ℝ → ℝ} :
    (∫ u in R..d, ‖swapIntegrand p R d b u t‖) =
      |p (clip R b t)| * kernel t d b := by
  have hleft : IntervalIntegrable (fun u => ‖swapIntegrand p R d b u t‖) volume R t := by
    have heq : EqOn (fun u => ‖swapIntegrand p R d b u t‖) (fun _ => 0) (uIoc R t) := by
      intro u hu
      have hut : u ≤ t := by
        rw [uIoc_of_le hRt] at hu
        exact hu.2
      have hs : Real.sqrt (u - t) = 0 :=
        Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hut)
      simp [swapIntegrand, swapKernel, hs]
    exact (intervalIntegrable_congr heq).2 (by simp)
  have hright₀ := intervalIntegrable_kernel htd hdb
  have hright : IntervalIntegrable (fun u => ‖swapIntegrand p R d b u t‖) volume t d := by
    have heq : EqOn (fun u => ‖swapIntegrand p R d b u t‖)
        (fun u => |p (clip R b t)| * swapKernel d b u t) (uIoo t d) := by
      intro u hu
      have hu' : u ∈ Ioo t d := by
        simpa [uIoo_of_le htd.le] using hu
      exact norm_swapIntegrand hu'.2.le hdb.le
    exact (intervalIntegrable_congr_uIoo heq).mpr (hright₀.const_mul _)
  have hsum := intervalIntegral.integral_add_adjacent_intervals hleft hright
  have hleft_int : (∫ u in R..t, ‖swapIntegrand p R d b u t‖) = 0 := by
    calc
      (∫ u in R..t, ‖swapIntegrand p R d b u t‖) = ∫ _u in R..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        have hut : u ≤ t := by
          rw [uIcc_of_le hRt] at hu
          exact hu.2
        have hs : Real.sqrt (u - t) = 0 := Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hut)
        simp [swapIntegrand, swapKernel, hs]
      _ = 0 := by simp
  have hright_int : (∫ u in t..d, ‖swapIntegrand p R d b u t‖) =
      |p (clip R b t)| * kernel t d b := by
    calc
      (∫ u in t..d, ‖swapIntegrand p R d b u t‖) =
          ∫ u in t..d, |p (clip R b t)| *
            (1 / ((b - u) * Real.sqrt (u - t) * Real.sqrt (d - u))) := by
              apply intervalIntegral.integral_congr
              intro u hu
              have hu' : u ∈ Icc t d := by
                rw [uIcc_of_le htd.le] at hu
                exact hu
              exact norm_swapIntegrand hu'.2 hdb.le
      _ = |p (clip R b t)| *
            (∫ u in t..d, 1 / ((b - u) * Real.sqrt (u - t) * Real.sqrt (d - u))) := by
              rw [intervalIntegral.integral_const_mul]
      _ = |p (clip R b t)| * kernel t d b := rfl
  calc
    (∫ u in R..d, ‖swapIntegrand p R d b u t‖) =
        (∫ u in R..t, ‖swapIntegrand p R d b u t‖) +
          (∫ u in t..d, ‖swapIntegrand p R d b u t‖) := hsum.symm
    _ = 0 + |p (clip R b t)| * kernel t d b := by rw [hleft_int, hright_int]
    _ = |p (clip R b t)| * kernel t d b := by ring

lemma intervalIntegrable_inv_sqrt_sub {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.sqrt (b - t)) volume a b := by
  have hp : IntervalIntegrable (fun x : ℝ => x ^ (-1 / 2 : ℝ)) volume 0 (b - a) := by
    apply intervalIntegral.intervalIntegrable_rpow'
    norm_num
  have hc := hp.comp_sub_left b
  have hEq : EqOn (fun t : ℝ => 1 / Real.sqrt (b - t))
      (fun t => (b - t) ^ (-1 / 2 : ℝ)) (uIoc a b) := by
    intro t ht
    rw [uIoc_of_le hab] at ht
    have hbt : 0 ≤ b - t := sub_nonneg.mpr ht.2
    change 1 / Real.sqrt (b - t) = (b - t) ^ (-1 / 2 : ℝ)
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, one_mul]
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hbt (1 / 2 : ℝ)]
  have hc' : IntervalIntegrable (fun x => (b - x) ^ (-1 / 2 : ℝ)) volume a b := by
    convert hc.symm using 1 <;> ring
  exact (intervalIntegrable_congr hEq).mpr hc'

lemma intervalIntegrable_div_sqrt_sub {R b : ℝ} (hRb : R ≤ b)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc R b)) :
    IntervalIntegrable (fun t => p t / Real.sqrt (b - t)) volume R b := by
  have hq := intervalIntegrable_inv_sqrt_sub hRb
  have hp' : ContinuousOn p (uIcc R b) := by
    simpa [uIcc_of_le hRb] using hp
  have hmul : IntervalIntegrable (fun t => (1 / Real.sqrt (b - t)) * p t) volume R b :=
    hq.mul_continuousOn hp'
  simpa [div_eq_mul_inv, mul_comm] using hmul

lemma integral_kernel {t d b : ℝ} (htd : t < d) (hdb : d < b) :
    kernel t d b = Real.pi / Real.sqrt ((b-t) * (b-d)) := by
  let r : ℝ := (d-t)/2
  let c : ℝ := (t+d)/2
  let m : ℝ := b-c
  let f : ℝ → ℝ := fun x => c + r*x
  let g : ℝ → ℝ := fun u => 1 / ((b-u) * Real.sqrt (u-t) * Real.sqrt (d-u))
  let gn : ℝ → ℝ := fun x => (m-r*x)⁻¹ * Real.sqrt (1-x^2)⁻¹
  have hr : 0 < r := by dsimp [r]; linarith
  have hmr : r < m := by dsimp [r, m, c]; linarith
  have hf_cont : ContinuousOn f (uIcc (-1:ℝ) 1) := by
    change ContinuousOn (fun x : ℝ => c + r*x) (uIcc (-1:ℝ) 1)
    fun_prop
  have hf_deriv : ∀ x ∈ Ioo (-1:ℝ) 1,
      HasDerivWithinAt f r (Ioi x) x := by
    intro x hx
    have h : HasDerivAt f r x := by
      change HasDerivAt (fun y => c + r*y) r x
      convert (hasDerivAt_const x c).add ((hasDerivAt_id x).const_mul r) using 1
      · funext y
        simp
      · simp
    exact h.hasDerivWithinAt
  have hden_pos : ∀ x ∈ Icc (-1:ℝ) 1, 0 < m-r*x := by
    intro x hx
    have hxm : x ≤ 1 := hx.2
    have hrx : r*x ≤ r*1 := mul_le_mul_of_nonneg_left hxm hr.le
    nlinarith [hmr]
  have hden_cont : ContinuousOn (fun x : ℝ => (m-r*x)⁻¹) (Icc (-1:ℝ) 1) := by
    apply (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).inv₀
    intro x hx
    exact ne_of_gt (hden_pos x hx)
  have hcheb := Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv
  have hnormInt : IntervalIntegrable gn volume (-1) 1 := by
    have hden_cont' : ContinuousOn (fun x : ℝ => (m-r*x)⁻¹) (uIcc (-1:ℝ) 1) := by
      simpa [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using hden_cont
    have htmp : IntervalIntegrable
        (fun x : ℝ => Real.sqrt (1-x^2)⁻¹ * (m-r*x)⁻¹) volume (-1) 1 :=
      hcheb.mul_continuousOn hden_cont'
    simpa [gn, mul_comm] using htmp
  have hnormOn : IntegrableOn gn (Icc (-1:ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hnormInt
  have hgenInt : IntervalIntegrable g volume t d := intervalIntegrable_kernel htd hdb
  have hgenOn : IntegrableOn g (Icc t d) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htd.le).mp hgenInt
  have himage : f '' Icc (-1:ℝ) 1 = Icc t d := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      constructor <;> dsimp [f,c,r] <;> nlinarith [hx.1,hx.2]
    · intro hu
      refine ⟨(u-c)/r, ?_, ?_⟩
      · constructor
        · rw [le_div_iff₀ hr]
          dsimp [c,r]
          nlinarith [hu.1, htd]
        · rw [div_le_iff₀ hr]
          dsimp [c,r]
          nlinarith [hu.2, htd]
      · dsimp [f]
        field_simp
        ring
  have hgenOn' : IntegrableOn g (f '' Icc (-1:ℝ) 1) volume := by
    rwa [himage]
  have hgen_cont : ContinuousOn g (f '' Ioo (-1:ℝ) 1) := by
    have himage_open : f '' Ioo (-1:ℝ) 1 ⊆ Ioo t d := by
      rintro u ⟨x, hx, rfl⟩
      constructor <;> dsimp [f,c,r] <;> nlinarith [hx.1,hx.2]
    have hgcont : ContinuousOn g (Ioo t d) := by
      have hsqrt1 : ContinuousOn (fun u : ℝ => Real.sqrt (u-t)) (Ioo t d) := by
        have harg : ContinuousOn (fun u : ℝ => u-t) (Ioo t d) := by fun_prop
        exact harg.sqrt
      have hsqrt2 : ContinuousOn (fun u : ℝ => Real.sqrt (d-u)) (Ioo t d) := by
        have harg : ContinuousOn (fun u : ℝ => d-u) (Ioo t d) := by fun_prop
        exact harg.sqrt
      have hbu : ContinuousOn (fun u : ℝ => b-u) (Ioo t d) := by fun_prop
      have hdenom : ContinuousOn
          (fun u => (b-u) * (Real.sqrt (u-t) * Real.sqrt (d-u))) (Ioo t d) :=
        hbu.mul (hsqrt1.mul hsqrt2)
      have hginv : ContinuousOn
          (fun u => 1 / ((b-u) * (Real.sqrt (u-t) * Real.sqrt (d-u)))) (Ioo t d) := by
        apply continuousOn_const.div hdenom
        intro u hu
        apply ne_of_gt
        have : 0 < b-u := by linarith [hu.2]
        exact mul_pos this (mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr hu.1))
          (Real.sqrt_pos.mpr (sub_pos.mpr hu.2)))
      have heq : (fun u => 1 / ((b-u) * (Real.sqrt (u-t) * Real.sqrt (d-u)))) = g := by
        funext u
        simp only [g]
        congr 1
        ring
      rw [← heq]
      exact hginv
    exact hgcont.mono himage_open
  have hcomp : ∀ x ∈ Icc (-1:ℝ) 1,
      (g ∘ f) x * r = gn x := by
    intro x hx
    by_cases hx1 : x = -1 ∨ x = 1
    · rcases hx1 with hxm | hxp
      · subst x
        have hfr : f (-1) = t := by dsimp [f,c,r]; ring
        change (1 / ((b-f (-1)) * Real.sqrt (f (-1)-t) * Real.sqrt (d-f (-1)))) * r = _
        rw [hfr]
        norm_num [gn, f, c, r, m, Real.sqrt_zero]
      · subst x
        have hfr : f 1 = d := by dsimp [f,c,r]; ring
        change (1 / ((b-f 1) * Real.sqrt (f 1-t) * Real.sqrt (d-f 1))) * r = _
        rw [hfr]
        norm_num [gn, f, c, r, m, Real.sqrt_zero]
    · have hxoo : x ∈ Ioo (-1:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (by
        intro heq; exact hx1 (Or.inl heq.symm)), lt_of_le_of_ne hx.2 (by
        intro heq; exact hx1 (Or.inr heq))⟩
      have harg : (f x-t)*(d-f x) = r^2*(1-x^2) := by
        dsimp [f,c,r]
        ring
      have hfx : t < f x := by
        dsimp [f,c,r]
        nlinarith [hr, hxoo.1]
      have hroot : Real.sqrt (f x-t) * Real.sqrt (d-f x) = r * Real.sqrt (1-x^2) := by
        have hleft : Real.sqrt (f x-t) * Real.sqrt (d-f x) =
            Real.sqrt ((f x-t)*(d-f x)) := by
          rw [← Real.sqrt_mul (le_of_lt (sub_pos.mpr hfx))]
        rw [hleft,harg,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq_eq_abs,abs_of_pos hr]
      have hbu : b-f x = m-r*x := by dsimp [f,m,c,r]; ring
      change (1 / ((b - f x) * Real.sqrt (f x - t) * Real.sqrt (d - f x))) * r =
        (m-r*x)⁻¹ * Real.sqrt (1-x^2)⁻¹
      have hdenprod : (m-r*x) * Real.sqrt (f x-t) * Real.sqrt (d-f x) =
          (m-r*x) * (r * Real.sqrt (1-x^2)) := by
        calc
          (m-r*x) * Real.sqrt (f x-t) * Real.sqrt (d-f x) =
              (m-r*x) * (Real.sqrt (f x-t) * Real.sqrt (d-f x)) := by ring
          _ = (m-r*x) * (r * Real.sqrt (1-x^2)) := by rw [hroot]
      rw [hbu, hdenprod]
      have hrroot : Real.sqrt (1-x^2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by nlinarith [hxoo.1,hxoo.2])).ne'
      have hrne : r ≠ 0 := hr.ne'
      rw [Real.sqrt_inv]
      field_simp [hrne,hrroot]
  have hcomp_int : IntegrableOn (fun x => (g ∘ f) x * r) (Icc (-1:ℝ) 1) volume := by
    have heq : (fun x => (g ∘ f) x * r) =ᵐ[volume.restrict (Icc (-1:ℝ) 1)] gn := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact hcomp x hx
    exact (integrableOn_congr_fun_ae heq).2 hnormOn
  have hcomp_int' : IntegrableOn (fun x => (g ∘ f) x * r) (uIcc (-1:ℝ) 1) volume := by
    simpa [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using hcomp_int
  have hgenOn'' : IntegrableOn g (f '' uIcc (-1:ℝ) 1) volume := by
    simpa [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using hgenOn'
  have hgen_cont' : ContinuousOn g
      (f '' Ioo (min (-1:ℝ) 1) (max (-1:ℝ) 1)) := by
    simpa using hgen_cont
  have hf_deriv' : ∀ x ∈ Ioo (min (-1:ℝ) 1) (max (-1:ℝ) 1),
      HasDerivWithinAt f r (Ioi x) x := by simpa using hf_deriv
  have hsub := intervalIntegral.integral_comp_mul_deriv''' hf_cont hf_deriv' hgen_cont'
      hgenOn'' hcomp_int'
  have hend : f (-1) = t ∧ f 1 = d := by
    constructor <;> dsimp [f,c,r] <;> ring
  calc
    kernel t d b = ∫ u in t..d, g u := rfl
    _ = ∫ x in (-1:ℝ)..1, (g ∘ f) x * r := by
      simpa [hend.1, hend.2] using hsub.symm
    _ = ∫ x in (-1:ℝ)..1, gn x := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro x hx
      have hx' : x ∈ Ioo (-1:ℝ) 1 := hx
      exact hcomp x (Set.mem_Icc_of_Ioo hx')
    _ = Real.pi / Real.sqrt ((m+r)*(m-r)) := integral_arcsine_kernel_eval hr hmr
    _ = Real.pi / Real.sqrt ((b-t)*(b-d)) := by
      have hp1 : m+r = b-t := by dsimp [m,c,r]; ring
      have hp2 : m-r = b-d := by dsimp [m,c,r]; ring
      rw [hp1,hp2]

lemma kernel_eq {t d b : ℝ} (htd : t < d) (hdb : d < b) :
    kernel t d b = Real.pi / (Real.sqrt (b-t) * Real.sqrt (b-d)) := by
  rw [integral_kernel htd hdb,
    Real.sqrt_mul (le_of_lt (sub_pos.mpr (lt_trans htd hdb)))]

lemma intervalIntegrable_transform {R u b : ℝ} (hRu : R ≤ u) (hub : u ≤ b)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc R b)) :
    IntervalIntegrable (fun t => p t / Real.sqrt (u - t)) volume R u := by
  apply intervalIntegrable_div_sqrt_sub hRu
  exact hp.mono (Icc_subset_Icc le_rfl hub)

lemma integral_restrict_interval {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x, f x ∂volume.restrict (uIoc a b)) = ∫ x in a..b, f x := by
  rw [uIoc_of_le hab]
  rw [← intervalIntegral.integral_of_le hab]

lemma integrable_swap_rectangle {R d b : ℝ} (hRd : R < d) (hdb : d < b)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc R b))
    (hkernel : ∀ t ∈ Ioo R d,
      kernel t d b = Real.pi / (Real.sqrt (b - t) * Real.sqrt (b - d))) :
    Integrable (Function.uncurry (swapIntegrand p R d b))
      ((volume.restrict (uIoc R d)).prod (volume.restrict (uIoc R d))) := by
  let q : ℝ → ℝ := fun t => p (clip R b t)
  let μ : Measure ℝ := volume.restrict (uIoc R d)
  let ν : Measure ℝ := volume.restrict (uIoc R d)
  have hq : Continuous q := by
    simpa [q] using continuous_clipped (R := R) (b := b) (le_trans hRd.le hdb.le) hp
  have hFmeas : Measurable (Function.uncurry (swapIntegrand p R d b)) := by
    have hqmeas : Measurable q := hq.measurable
    have hkmeas : Measurable (fun z : ℝ × ℝ => swapKernel d b z.1 z.2) := by
      fun_prop [swapKernel]
    change Measurable (fun z : ℝ × ℝ => swapIntegrand p R d b z.1 z.2)
    have hqpair : Measurable (fun z : ℝ × ℝ => q z.2) := hqmeas.comp measurable_snd
    change Measurable ((fun z : ℝ × ℝ => q z.2) *
      (fun z : ℝ × ℝ => swapKernel d b z.1 z.2))
    simpa [swapIntegrand, q] using hqpair.mul hkmeas
  have hsec : ∀ t ∈ Ioc R d,
      IntervalIntegrable (fun u => swapIntegrand p R d b u t) volume R d := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with htd | htd
    · exact intervalIntegrable_swapIntegrand_right (le_of_lt ht.1) htd hdb
    · subst t
      have hzero : EqOn (fun u => swapIntegrand p R d b u d) (fun _ => 0) (uIoc R d) := by
        intro u hu
        have hud : u ≤ d := by
          rw [uIoc_of_le hRd.le] at hu
          exact hu.2
        have hs : Real.sqrt (u - d) = 0 :=
          Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hud)
        simp [swapIntegrand, swapKernel, hs]
      exact (intervalIntegrable_congr hzero).2 (by simp)
  have hNormInt : IntervalIntegrable
      (fun t => ∫ u, ‖swapIntegrand p R d b u t‖ ∂μ) volume R d := by
    have hbaseC : ContinuousOn (fun t => |q t| / Real.sqrt (b - t)) (Icc R d) := by
      have hn : ContinuousOn (fun t => |q t|) (Icc R d) :=
        (continuous_abs.comp hq).continuousOn
      have hd : ContinuousOn (fun t => Real.sqrt (b - t)) (Icc R d) :=
        (Real.continuous_sqrt.comp (by fun_prop : Continuous fun t : ℝ => b - t)).continuousOn
      apply hn.div hd
      intro t ht
      exact (Real.sqrt_pos.mpr (sub_pos.mpr (by linarith [ht.2]))).ne'
    have hbase : IntervalIntegrable (fun t => |q t| / Real.sqrt (b - t)) volume R d :=
      hbaseC.intervalIntegrable_of_Icc hRd.le
    let c : ℝ := Real.pi / Real.sqrt (b - d)
    have hscaled : IntervalIntegrable (fun t => c * (|q t| / Real.sqrt (b - t))) volume R d :=
      hbase.const_mul c
    have hEq : (fun t => ∫ u, ‖swapIntegrand p R d b u t‖ ∂μ) =ᵐ[volume.restrict (uIoc R d)]
        (fun t => c * (|q t| / Real.sqrt (b - t))) := by
      rw [uIoc_of_le hRd.le]
      refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with t ht
      have hRt : R ≤ t := le_of_lt ht.1
      have htd : t < d := ht.2
      have hqt : q t = p t := by
        dsimp [q]
        rw [clip_eq ⟨hRt, le_trans (le_of_lt htd) hdb.le⟩]
      calc
        (∫ u, ‖swapIntegrand p R d b u t‖ ∂μ) =
            ∫ u in R..d, ‖swapIntegrand p R d b u t‖ := by
              rw [integral_restrict_interval hRd.le]
        _ = |p (clip R b t)| * kernel t d b :=
              integral_norm_swapIntegrand_right hRt htd hdb
        _ = c * (|q t| / Real.sqrt (b - t)) := by
              rw [hkernel t ht]
              rw [clip_eq ⟨hRt, le_trans (le_of_lt htd) hdb.le⟩]
              have hbt : 0 < b - t := by linarith
              have hbd : 0 < b - d := by linarith
              have hsbt : Real.sqrt (b - t) ≠ 0 := (Real.sqrt_pos.mpr hbt).ne'
              have hsbd : Real.sqrt (b - d) ≠ 0 := (Real.sqrt_pos.mpr hbd).ne'
              dsimp [c]
              rw [hqt]
              field_simp [hsbt, hsbd]
    exact (intervalIntegrable_congr_ae hEq).mpr hscaled
  have hFprod : Integrable (Function.uncurry (swapIntegrand p R d b)) (μ.prod ν) := by
    apply (integrable_prod_iff' (hFmeas.aestronglyMeasurable)).2
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      have ht' : t ∈ Ioc R d := by simpa [uIoc_of_le hRd.le] using ht
      have htInt := hsec t ht'
      have htOn := (intervalIntegrable_iff_integrableOn_Ioc_of_le hRd.le).mp htInt
      change Integrable (fun u => swapIntegrand p R d b u t)
        (volume.restrict (uIoc R d))
      rw [uIoc_of_le hRd.le]
      exact htOn
    · change IntegrableOn
        (fun t => ∫ u, ‖swapIntegrand p R d b u t‖ ∂μ) (uIoc R d) volume
      rw [uIoc_of_le hRd.le]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hRd.le).mp hNormInt
  exact hFprod

lemma abel_fubini_identity {R d b : ℝ} (hRd : R < d) (hdb : d < b)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc R b))
    (hkernel : ∀ t ∈ Ioo R d,
      kernel t d b = Real.pi / (Real.sqrt (b - t) * Real.sqrt (b - d))) :
    (∫ u in R..d, transform p R u / ((b - u) * Real.sqrt (d - u))) =
      (Real.pi / Real.sqrt (b - d)) *
        (∫ t in R..d, p t / Real.sqrt (b - t)) := by
  let F : ℝ → ℝ → ℝ := fun u t => swapIntegrand p R d b u t
  let μ : Measure ℝ := volume.restrict (uIoc R d)
  let ν : Measure ℝ := volume.restrict (uIoc R d)
  have hF := integrable_swap_rectangle hRd hdb hp hkernel
  have hF_on : IntegrableOn (Function.uncurry F) (uIoc R d ×ˢ uIoc R d)
      (volume.prod volume) := by
    change Integrable (Function.uncurry F)
      ((volume.prod volume).restrict (uIoc R d ×ˢ uIoc R d))
    rw [← Measure.prod_restrict]
    exact hF
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap (F := F) hF_on
  have hleftEq : EqOn (fun u => ∫ t in R..d, F u t)
      (fun u => transform p R u / ((b - u) * Real.sqrt (d - u))) (Ioo R d) := by
    intro u hu
    have hsec := integral_swapIntegrand_left (le_of_lt hu.1) (le_of_lt hu.2) hdb.le (p := p)
    change (∫ t in R..d, swapIntegrand p R d b u t) = _ at hsec
    calc
      (∫ t in R..d, F u t) = (∫ t in R..d, swapIntegrand p R d b u t) := by rfl
      _ = (1 / ((b-u) * Real.sqrt (d-u))) * transform p R u := hsec
      _ = transform p R u / ((b-u) * Real.sqrt (d-u)) := by
        simp [div_eq_mul_inv, mul_comm]
  have hrightEq : EqOn (fun t => ∫ u in R..d, F u t)
      (fun t => (Real.pi / Real.sqrt (b-d)) * (p t / Real.sqrt (b-t)))
      (Ioo R d) := by
    intro t ht
    have hRt : R ≤ t := le_of_lt ht.1
    have htd : t < d := ht.2
    have hclip : clip R b t = t := clip_eq ⟨hRt, le_trans (le_of_lt htd) hdb.le⟩
    have hsec := integral_swapIntegrand_right hRt htd hdb (p := p)
    calc
      (∫ u in R..d, F u t) = (∫ u in R..d, swapIntegrand p R d b u t) := by rfl
      _ = p (clip R b t) * kernel t d b := hsec
      _ = (Real.pi / Real.sqrt (b-d)) * (p t / Real.sqrt (b-t)) := by
        rw [hclip, hkernel t ht]
        have hbt : 0 < b-t := by linarith
        have hbd : 0 < b-d := by linarith
        have hsbt : Real.sqrt (b-t) ≠ 0 := (Real.sqrt_pos.mpr hbt).ne'
        have hsbd : Real.sqrt (b-d) ≠ 0 := (Real.sqrt_pos.mpr hbd).ne'
        field_simp [hsbt, hsbd]
  calc
    (∫ u in R..d, transform p R u / ((b-u) * Real.sqrt (d-u))) =
        ∫ u in R..d, ∫ t in R..d, F u t :=
          (intervalIntegral.integral_congr_Ioo_of_le hRd.le hleftEq).symm
    _ = ∫ t in R..d, ∫ u in R..d, F u t := hswap
    _ = ∫ t in R..d, (Real.pi / Real.sqrt (b-d)) * (p t / Real.sqrt (b-t)) :=
          intervalIntegral.integral_congr_Ioo_of_le hRd.le hrightEq
    _ = (Real.pi / Real.sqrt (b-d)) * (∫ t in R..d, p t / Real.sqrt (b-t)) := by
          rw [intervalIntegral.integral_const_mul]

lemma intervalIntegrable_abel_weight {R d b : ℝ} (hRd : R < d) (hdb : d < b)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc R b))
    (hkernel : ∀ t ∈ Ioo R d,
      kernel t d b = Real.pi / (Real.sqrt (b - t) * Real.sqrt (b - d))) :
    IntervalIntegrable (fun u => transform p R u / ((b-u) * Real.sqrt (d-u))) volume R d := by
  let F : ℝ → ℝ → ℝ := fun u t => swapIntegrand p R d b u t
  let μ : Measure ℝ := volume.restrict (uIoc R d)
  let ν : Measure ℝ := volume.restrict (uIoc R d)
  have hF := integrable_swap_rectangle hRd hdb hp hkernel
  have hsection : Integrable (fun u => ∫ t, F u t ∂ν) μ := hF.integral_prod_left
  have hsectionOn : IntegrableOn (fun u => ∫ t, F u t ∂ν) (uIoc R d) volume := by
    change Integrable (fun u => ∫ t, F u t ∂ν) (volume.restrict (uIoc R d))
    exact hsection
  have hsectionI : IntervalIntegrable (fun u => ∫ t, F u t ∂ν) volume R d := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hRd.le).2
    simpa [uIoc_of_le hRd.le] using hsectionOn
  have hEq : EqOn (fun u => ∫ t, F u t ∂ν)
      (fun u => transform p R u / ((b-u) * Real.sqrt (d-u))) (uIoo R d) := by
    intro u hu
    have hu' : u ∈ Ioo R d := by simpa [uIoo_of_le hRd.le] using hu
    have hsec := integral_swapIntegrand_left (le_of_lt hu'.1) (le_of_lt hu'.2) hdb.le (p := p)
    calc
      (∫ t, F u t ∂ν) = (∫ t in R..d, F u t) := integral_restrict_interval hRd.le _
      _ = (∫ t in R..d, swapIntegrand p R d b u t) := by rfl
      _ = (1 / ((b-u) * Real.sqrt (d-u))) * transform p R u := hsec
      _ = transform p R u / ((b-u) * Real.sqrt (d-u)) := by
        simp [div_eq_mul_inv, mul_comm]
  have hsectionI' : IntervalIntegrable
      (fun u => transform p R u / ((b-u) * Real.sqrt (d-u))) volume R d :=
    (intervalIntegrable_congr_uIoo hEq).mp hsectionI
  exact hsectionI'

lemma weighted_prefix_pos_of_kernel {R d b : ℝ} (hRd : R < d) (hdb : d < b)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc R b))
    (hB : ∀ u ∈ Ioc R b, 0 < transform p R u)
    (hkernel : ∀ t ∈ Ioo R d,
      kernel t d b = Real.pi / (Real.sqrt (b - t) * Real.sqrt (b - d))) :
    0 < ∫ t in R..d, p t / Real.sqrt (b-t) := by
  have hweightInt := intervalIntegrable_abel_weight hRd hdb hp hkernel
  have hleft : 0 < ∫ u in R..d, transform p R u / ((b-u) * Real.sqrt (d-u)) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hweightInt (by
      intro u hu
      have hRd' : R < u := hu.1
      have hud : u < d := hu.2
      have huB : u ∈ Ioc R b := ⟨hRd', (le_of_lt hud).trans hdb.le⟩
      have hbu : 0 < b-u := by linarith
      have hdu : 0 < d-u := sub_pos.mpr hud
      exact div_pos (hB u huB) (mul_pos hbu (Real.sqrt_pos.mpr hdu))) hRd
  have hid := abel_fubini_identity hRd hdb hp hkernel
  have hc : 0 < Real.pi / Real.sqrt (b-d) :=
    div_pos Real.pi_pos (Real.sqrt_pos.mpr (sub_pos.mpr hdb))
  have hmul : 0 < (Real.pi / Real.sqrt (b-d)) *
      (∫ t in R..d, p t / Real.sqrt (b-t)) := by
    rw [← hid]
    exact hleft
  by_contra hnot
  have hnonpos : (∫ t in R..d, p t / Real.sqrt (b-t)) ≤ 0 := le_of_not_gt hnot
  have := mul_nonpos_of_nonneg_of_nonpos hc.le hnonpos
  linarith

lemma weighted_prefix_pos_of_kernel_all {R b : ℝ} (hRb : R < b)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc R b))
    (hB : ∀ u ∈ Ioc R b, 0 < transform p R u)
    (hkernel : ∀ {d t : ℝ}, R < t → t < d → d < b →
      kernel t d b = Real.pi / (Real.sqrt (b - t) * Real.sqrt (b - d)))
    {d : ℝ} (hd : d ∈ Ioc R b) :
    0 < ∫ t in R..d, p t / Real.sqrt (b-t) := by
  rcases lt_or_eq_of_le hd.2 with hdb | hdb
  · exact weighted_prefix_pos_of_kernel hd.1 hdb hp hB
      (fun t ht => hkernel (d := d) (t := t) ht.1 ht.2 hdb)
  · subst d
    simpa [transform] using hB b ⟨hRb, le_rfl⟩

lemma weighted_prefix_nonneg_of_kernel_all {R b : ℝ} (hRb : R < b)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc R b))
    (hB : ∀ u ∈ Ioc R b, 0 < transform p R u)
    (hkernel : ∀ {d t : ℝ}, R < t → t < d → d < b →
      kernel t d b = Real.pi / (Real.sqrt (b - t) * Real.sqrt (b - d)))
    {d : ℝ} (hd : d ∈ Icc R b) :
    0 ≤ ∫ t in R..d, p t / Real.sqrt (b-t) := by
  by_cases hRd : d = R
  · subst d
    simp
  · have hRd' : R < d := lt_of_le_of_ne hd.1 (Ne.symm hRd)
    exact (weighted_prefix_pos_of_kernel_all hRb hp hB hkernel ⟨hRd', hd.2⟩).le

/-- Abel's second transform: strict positivity of every initial Abel integral implies strict positivity
after weighting by the fixed endpoint kernel. -/
theorem weighted_prefix_pos {R b : ℝ} (hRb : R < b)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc R b))
    (hB : ∀ u ∈ Ioc R b, 0 < transform p R u)
    {d : ℝ} (hd : d ∈ Ioc R b) :
    0 < ∫ t in R..d, p t / Real.sqrt (b-t) := by
  apply weighted_prefix_pos_of_kernel_all hRb hp hB
  · intro D t hRt ht hDb
    exact kernel_eq ht hDb
  · exact hd

/-- Nonnegative form of Abel's second transform, including the zero length endpoint. -/
theorem weighted_prefix_nonneg {R b : ℝ} (hRb : R < b)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc R b))
    (hB : ∀ u ∈ Ioc R b, 0 < transform p R u)
    {d : ℝ} (hd : d ∈ Icc R b) :
    0 ≤ ∫ t in R..d, p t / Real.sqrt (b-t) := by
  apply weighted_prefix_nonneg_of_kernel_all hRb hp hB
  · intro D t hRt ht hDb
    exact kernel_eq ht hDb
  · exact hd

end Krzyz.AbelPrefix
end
end

end SourceAbelPrefix

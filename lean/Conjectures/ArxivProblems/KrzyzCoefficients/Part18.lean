import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Monotone.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Conjectures.ArxivProblems.KrzyzCoefficients.Part17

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

/- Original module Krzyz.GapMonotone. -/
section SourceGapMonotone

/-!
# The monotonicity interval used in the comparison of §5

The derivative is tested separately in the open gap and its right-hand
continuation. The two strict monotonicity results glue by continuity, so
no derivative at the meeting point is needed.
-/

open Set Real
section
noncomputable section
namespace Krzyz.Gap

open Krzyz.Profile (R)

variable {L : ℝ → ℝ}

/-- Strict increase from the model endpoint through the gap and for a
further 3/10. The first derivative formula uses the lower bound on A*.
The second uses the primary point reflected about π. -/
theorem strictMonoOn_of_branches
    (hc : ContinuousOn L (Icc R (2 * π - R + 3 / 10)))
    (hgap : ∀ q ∈ Ioo R (2 * π - R), ∃ A ξ : ℝ, 1 / exp 1 ≤ A ∧
      ξ ∈ Ioo 0 (π / 2) ∧ deriv L q = A - (1 - cos ξ) / exp 1)
    (hnext : ∀ q ∈ Ioo (2 * π - R) (2 * π - R + 3 / 10), ∃ (z : ℂ) (ξ : ℝ),
      z.re ∈ Icc 0 (π / 2) ∧ 0 < z.im ∧ Phase.Q Profile.atoms 1 z = ((2 * π - q : ℝ) : ℂ) ∧
      ξ ∈ Ioo 0 (π / 2) ∧ q = ξ + cot (ξ / 2) ∧
      deriv L q = (1 - (Complex.cos z).re) / exp 1 - (1 - cos ξ) / exp 1) :
    StrictMonoOn L (Icc R (2 * π - R + 3 / 10)) := by
  have ha : R ≤ 2 * π - R := by linarith [Profile.R_lt_pi]
  have hb : 2 * π - R ≤ 2 * π - R + 3 / 10 := by linarith
  have h₁ : StrictMonoOn L (Icc R (2 * π - R)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono (Icc_subset_Icc_right hb))
    rw [interior_Icc]
    intro q hq
    obtain ⟨_, _, hA, hξ, he⟩ := hgap q hq
    rw [he]
    exact slope_in_gap hA hξ
  have h₂ : StrictMonoOn L (Icc (2 * π - R) (2 * π - R + 3 / 10)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono (Icc_subset_Icc_left ha))
    rw [interior_Icc]
    intro q hq
    obtain ⟨_, _, hx, hy, hz, hξ, hroot, he⟩ := hnext q hq
    rw [he]
    exact slope_of_boundary (Ioo_subset_Icc_self hq) hx hy hz hξ hroot
  rw [← Icc_union_Icc_eq_Icc ha hb]
  exact h₁.union h₂ (isGreatest_Icc ha) (isLeast_Icc hb)

/-- Extend by the zero portion on the central model interval. -/
theorem monotoneOn_of_flat
    (hflat : ∀ q ∈ Icc (-R) R, L q = 0)
    (hinc : StrictMonoOn L (Icc R (2 * π - R + 3 / 10))) :
    MonotoneOn L (Icc (-R) (2 * π - R + 3 / 10)) := by
  have ha : -R ≤ R := by linarith [Profile.R_pos]
  have hb : R ≤ 2 * π - R + 3 / 10 := by linarith [Profile.R_lt_pi]
  have h₁ : MonotoneOn L (Icc (-R) R) := by
    intro x hx y hy _
    rw [hflat x hx, hflat y hy]
  rw [← Icc_union_Icc_eq_Icc ha hb]
  exact h₁.union_right hinc.monotoneOn (isGreatest_Icc ha) (isLeast_Icc hb)

/-- Positivity on the gap for the remaining left-tail term. -/
theorem positive_in_gap {x : ℝ} (hflat : L R = 0)
    (hinc : StrictMonoOn L (Icc R (2 * π - R + 3 / 10))) (hx : x ∈ Ioc R (2 * π - R)) :
    0 < L x := by
  have hb : R ≤ 2 * π - R + 3 / 10 := by linarith [Profile.R_lt_pi]
  rw [← hflat]
  exact hinc ⟨le_rfl, hb⟩ ⟨hx.1.le, by linarith [hx.2]⟩ hx.1

end Krzyz.Gap
end
end

end SourceGapMonotone

/- Original module Krzyz.ProfileMonotone. -/
section SourceProfileMonotone

/-!
# Increase of the model primitive through and beyond the gap

In the gap the real coordinate of the primary trace lies where cosine
is nonpositive. For the short continuation reflect the primary point
about π and use its boundary equation in the central interval. The
exterior root is supplied in both cases by the same slit branch.
-/

open Set Real
section
noncomputable section
namespace Krzyz.Profile

open Krzyz.Phase

variable {g : Graph atoms 1} {q : ℝ}

private lemma cos_primary_reflected (g : Graph atoms 1) (q : ℝ) :
    (Complex.cos (g.X₀ (2 * π - q))).re = (Complex.cos (g.X₀ q)).re := by
  rw [show 2 * π - q = -q + 2 * π by ring, X₀_translate, Complex.cos_add_two_pi, X₀_odd,
    Complex.cos_neg, Complex.cos_conj, Complex.conj_re]

private lemma cos_primary_half_gap (g : Graph atoms 1) (hq : q ∈ Icc R π) :
    (Complex.cos (g.X₀ q)).re ≤ 0 := by
  have hleft : π / 2 ≤ g.χ.symm q := by
    apply g.χ.le_iff_le.mp
    rw [chi_pos_endpoint, OrderIso.apply_symm_apply]
    exact hq.1
  have hright : g.χ.symm q ≤ π := by
    apply g.χ.le_iff_le.mp
    rw [chi_pi, OrderIso.apply_symm_apply]
    exact hq.2
  have hc : cos (g.χ.symm q) ≤ 0 :=
    cos_nonpos_of_pi_div_two_le_of_le hleft (by linarith [pi_pos])
  have heq : (g.X₀ q).re = g.χ.symm q := by simp [Graph.X₀, graphPoint]
  rw [Profile.cos_re, heq]
  exact mul_nonpos_of_nonpos_of_nonneg hc (cosh_pos _).le

private lemma cos_primary_gap (g : Graph atoms 1) (hq : q ∈ Ioo R (2 * π - R)) :
    (Complex.cos (g.X₀ q)).re ≤ 0 := by
  rcases le_total q π with h | h
  · exact cos_primary_half_gap g ⟨hq.1.le, h⟩
  rw [← cos_primary_reflected g q]
  exact cos_primary_half_gap g ⟨by linarith [hq.2], by linarith⟩

private lemma primary_near_endpoint (g : Graph atoms 1)
    (hq : q ∈ Ioo (2 * π - R) (2 * π - R + 3 / 10)) :
    (g.X₀ (2 * π - q)).re ∈ Icc 0 (π / 2) ∧ 0 < (g.X₀ (2 * π - q)).im := by
  have hu : 2 * π - q < R := by linarith [hq.1]
  have hl : 0 < 2 * π - q := by
    have hr : 3 / 10 < R := by unfold R; linarith [pi_pos]
    linarith [hq.2]
  have hz : g.χ 0 = 0 := by
    have h := chi_odd g 0
    rw [neg_zero] at h
    linarith
  constructor
  · have heq : (g.X₀ (2 * π - q)).re = g.χ.symm (2 * π - q) := by
      simp [Graph.X₀, graphPoint]
    rw [heq]
    constructor
    · apply g.χ.le_iff_le.mp
      rw [hz, OrderIso.apply_symm_apply]
      exact hl.le
    · apply g.χ.le_iff_le.mp
      rw [chi_pos_endpoint, OrderIso.apply_symm_apply]
      exact hu.le
  · apply (X₀_im_pos_iff g _).mpr
    refine ⟨0, ?_⟩
    rw [Int.cast_zero, zero_mul, sub_zero]
    exact ⟨by linarith [R_pos], hu⟩

variable (s : g.SlitData (-(π / 2)) 0 (π / 2) 0)

private lemma derivative_right (hq : R < q) :
    deriv (L s) q = (1 - (Complex.cos (g.X₀ q)).re) / exp 1 -
      (1 - cos (s.Z q).re) / exp 1 := by
  rw [(hasDerivAt_L_right s hq).deriv]
  ring

/-- The exact monotonicity input to the model comparison test. -/
theorem L_increasing : StrictMonoOn (L s) (Icc R (2 * π - R + 3 / 10)) := by
  apply Gap.strictMonoOn_of_branches (L_continuous s).continuousOn
  · intro q hq
    refine ⟨(1 - (Complex.cos (g.X₀ q)).re) / exp 1, (s.Z q).re, ?_,
      (Z_right s hq.1).2.1, derivative_right s hq.1⟩
    exact div_le_div_of_nonneg_right (by linarith [cos_primary_gap g hq]) (exp_pos _).le
  · intro q hq
    have hr : R < q := by linarith [hq.1, R_lt_pi]
    obtain ⟨hrx, hix⟩ := primary_near_endpoint g hq
    obtain ⟨_, hξ, hroot⟩ := Z_right s hr
    refine ⟨g.X₀ (2 * π - q), (s.Z q).re, hrx, hix, g.X₀_value _, hξ, hroot, ?_⟩
    rw [cos_primary_reflected, derivative_right s hr]

end Krzyz.Profile
end
end

end SourceProfileMonotone

/- Original module Krzyz.RayBound. -/
section SourceRayBound

/-!
# Upper bound for the Abel ray at its right endpoint

The linear factor of the kernel has modulus at most one on this ray.
The remaining Laplace integrals have parameter one half and are
evaluated by the Gamma integral.
-/

open Set MeasureTheory Real

section

noncomputable section
namespace Krzyz.Abel

private lemma laplace_half {c : ℝ} (hc : 0 < c) :
    (∫ y in Ioi (0 : ℝ), exp (-(c * y)) / √y) = √π / √c := by
  calc
    _ = ∫ y in Ioi (0 : ℝ), y ^ ((1 : ℝ) / 2 - 1) * exp (-(c * y)) := by
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro y hy
      dsimp only
      rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num,
        Real.rpow_neg (mem_Ioi.mp hy).le, ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_comm]
    _ = _ := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hc, Real.Gamma_one_half_eq,
        ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one]
      ring

private lemma integrable_laplace_half {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : ℝ => exp (-(c * y)) / √y) (Ioi 0) := by
  by_contra hn
  have hz := (integral_undef hn).symm.trans (laplace_half hc)
  exact (div_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr hc)).ne hz

private lemma majorant_div_sqrt (y : ℝ) :
    majorant y / √y = C * (exp (-(1 * y)) / √y) +
      (exp 1 - 1 - C) * (exp (-(2 * y)) / √y) := by
  rw [majorant, add_div, mul_div_assoc, mul_div_assoc, one_mul, neg_mul]

theorem integrable_majorant_div_sqrt :
    IntegrableOn (fun y : ℝ => majorant y / √y) (Ioi 0) := by
  simp_rw [majorant_div_sqrt]
  exact ((integrable_laplace_half zero_lt_one).integrable.const_mul C).add
    ((integrable_laplace_half zero_lt_two).integrable.const_mul (exp 1 - 1 - C))

theorem integral_majorant_div_sqrt :
    (∫ y in Ioi (0 : ℝ), majorant y / √y) = √π * (C + (exp 1 - 1 - C) / √2) := by
  simp_rw [majorant_div_sqrt]
  rw [integral_add ((integrable_laplace_half zero_lt_one).integrable.const_mul C)
    ((integrable_laplace_half zero_lt_two).integrable.const_mul (exp 1 - 1 - C)),
    integral_const_mul, integral_const_mul, laplace_half zero_lt_one,
    laplace_half zero_lt_two, Real.sqrt_one]
  ring

private lemma majorant_mass_lt : √π * (C + (exp 1 - 1 - C) / √2) < 2.96 := by
  have hp : √π ≤ 1.773 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, Real.pi_lt_d4.le.trans (by norm_num)⟩
  have ht : (1.414 : ℝ) ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hc : C ≤ 1.544 := by
    rw [C, cosh_eq]
    linarith only [exp_one_lt_d9, exp_neg_one_lt_d9]
  have hd : exp 1 - 1 - C ≤ 0.176 := by
    rw [C, cosh_eq]
    linarith only [exp_one_lt_d9, exp_neg_one_gt_d9]
  have hdiv : (exp 1 - 1 - C) / √2 ≤ 0.176 / 1.414 :=
    div_le_div₀ (by norm_num) hd (by norm_num) ht
  calc
    _ ≤ √π * (1.544 + 0.176 / 1.414) :=
      mul_le_mul_of_nonneg_left (add_le_add hc hdiv) (Real.sqrt_nonneg _)
    _ ≤ 1.773 * (1.544 + 0.176 / 1.414) :=
      mul_le_mul_of_nonneg_right hp (by norm_num)
    _ < 2.96 := by norm_num

/-- Every point above the endpoint has a linear denominator at least
as large in norm as the numerator, even for negative endpoints. -/
theorem norm_kernel_self_le (b : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ‖kernel b ((b : ℂ) + y * Complex.I)‖ ≤ 1 / √y := by
  have h : ‖(b : ℂ) + 4‖ ≤ ‖(b : ℂ) + y * Complex.I + 4‖ := by
    rw [show (b : ℂ) + 4 = ((b + 4 : ℝ) : ℂ) by simp, Complex.norm_real, Real.norm_eq_abs]
    simpa using Complex.abs_re_le_norm ((b : ℂ) + y * Complex.I + 4)
  have hs : ‖((b : ℂ) - ((b : ℂ) + y * Complex.I)) ^ (1 / 2 : ℂ)‖ = √y := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_real, ← Real.sqrt_eq_rpow, sub_add_cancel_left,
      norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hy]
  rw [kernel, norm_div, norm_mul, hs, div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right (div_le_one_of_le₀ h (norm_nonneg _)) (Real.sqrt_nonneg _)

/-- The bound holds for every real endpoint. Only the norm estimate in
`Bounds` is used. -/
theorem norm_ray_self_lt {V : ℂ → ℂ} (hv : Bounds V) (b : ℝ) :
    ‖ray V b b‖ < 2.96 := by
  refine lt_of_le_of_lt (b := ∫ y in Ioi (0 : ℝ), majorant y / √y) ?_
    (integral_majorant_div_sqrt.trans_lt majorant_mass_lt)
  apply norm_integral_le_of_norm_le integrable_majorant_div_sqrt.integrable
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_
  have hm := hv.norm b y (mem_Ioi.mp hy).le
  rw [norm_mul, Complex.norm_I, mul_one, norm_mul]
  exact (mul_le_mul hm (norm_kernel_self_le b (mem_Ioi.mp hy).le)
    (norm_nonneg _) ((norm_nonneg _).trans hm)).trans_eq (by rw [← mul_div_assoc, mul_one])

theorem re_ray_self_lt {V : ℂ → ℂ} (hv : Bounds V) (b : ℝ) :
    (ray V b b).re < 2.96 :=
  (Complex.re_le_norm _).trans_lt (norm_ray_self_lt hv b)

end Krzyz.Abel
end
end

end SourceRayBound

/- Original module Krzyz.RayDeform. -/
section SourceRayDeform

/-!
# Deforming the Abel integral to two vertical rays

Use a rectangle whose base is a positive distance above the real
axis. First let the top tend to infinity. The two remaining vertical
integrals converge absolutely down to height zero, and the horizontal
integral has an integrable inverse square-root singularity at b.
-/

open Set MeasureTheory Filter Topology Asymptotics Complex
open scoped Real

section
noncomputable section
namespace Krzyz.Abel
open Krzyz.Slit (upper)

variable {V : ℂ → ℂ} {b x y : ℝ}

private lemma shift_ne_zero {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) + 4 ≠ 0 := by
  rw [← ofReal_ofNat 4, ← ofReal_add]
  exact ofReal_ne_zero.mpr (by positivity)

set_option maxHeartbeats 1000000 in
private lemma kernel_diff {z : ℂ} (hz : z + 4 ≠ 0) (hs : (b : ℂ) - z ∈ slitPlane) :
    DifferentiableAt ℂ (kernel b) z := by
  have hd : DifferentiableAt ℂ (fun w : ℂ => ((b : ℂ) - w) ^ (1 / 2 : ℂ)) z :=
    (differentiableAt_id.const_sub (b : ℂ)).cpow_const hs
  exact (differentiableAt_const _).div ((differentiableAt_id.add_const 4).mul hd)
    (mul_ne_zero hz (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hs))))

private lemma kernel_upper (b : ℝ) : DifferentiableOn ℂ (kernel b) upper := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply kernel_diff
  · intro he
    exact (show 0 < z.im from hz).ne' (by simpa using congrArg im he)
  · apply mem_slitPlane_iff.mpr
    exact Or.inr (by simpa using (show 0 < z.im from hz).ne')

/-- The principal power is positive on the open base interval. -/
lemma kernel_ofReal {t : ℝ} (ht : t ≤ b) : kernel b t = k b t := by
  rw [kernel, k, Real.sqrt_eq_rpow, ofReal_div, ofReal_mul,
    ofReal_cpow (sub_nonneg.mpr ht)]
  push_cast
  rfl

private lemma norm_kernel (hb : 0 ≤ b) (z : ℂ) :
    ‖kernel b z‖ = (b + 4) / (‖z + 4‖ * Real.sqrt ‖z - b‖) := by
  rw [kernel, norm_div, norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    norm_cpow_real, ← Real.sqrt_eq_rpow, norm_sub_rev (b : ℂ) z,
    show (b : ℂ) + 4 = ((b + 4 : ℝ) : ℂ) by simp, norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ b + 4)]

/-- A common upper bound for all vertical lines to the right of zero. -/
theorem norm_kernel_le (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 < y) :
    ‖kernel b ((x : ℂ) + y * I)‖ ≤ (b + 4) / Real.sqrt y := by
  have h₁ : 1 ≤ ‖(x : ℂ) + y * I + 4‖ := by
    apply le_trans _ (re_le_norm _)
    simp
    linarith
  have h₂ : y ≤ ‖(x : ℂ) + y * I - b‖ := by
    simpa using im_le_norm ((x : ℂ) + y * I - b)
  rw [norm_kernel hb]
  exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hy)
    ((Real.sqrt_le_sqrt h₂).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) h₁))

private def product (V : ℂ → ℂ) (b : ℝ) (z : ℂ) := V z * kernel b z

private lemma product_diff (ha : DiffContOnCl ℂ V upper) (b : ℝ) :
    DifferentiableOn ℂ (product V b) upper :=
  ha.differentiableOn.mul (kernel_upper b)

private lemma product_bound (hv : Bounds V) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 < y) :
    ‖product V b ((x : ℂ) + y * I)‖ ≤ majorant y * ((b + 4) / Real.sqrt y) := by
  have he := hv.norm x y hy.le
  rw [product, norm_mul]
  exact mul_le_mul he (norm_kernel_le hb hx hy) (norm_nonneg _) ((norm_nonneg _).trans he)

/-- In particular, the integrals defining both rays at π and b are
absolutely convergent at zero and at infinity. -/
theorem integrable_ray (ha : DiffContOnCl ℂ V upper) (hv : Bounds V)
    (hb : 0 ≤ b) (hx : 0 ≤ x) :
    IntegrableOn (fun y : ℝ => V ((x : ℂ) + y * I) * kernel b ((x : ℂ) + y * I) * I)
      (Ioi (0 : ℝ)) := by
  have hc : ContinuousOn (fun y : ℝ => product V b ((x : ℂ) + y * I)) (Ioi 0) := by
    apply (product_diff ha b).continuousOn.comp
      (f := fun y : ℝ => (x : ℂ) + y * I) (by fun_prop)
    intro y hy
    simpa [upper] using hy
  refine Integrable.mono' (integrable_majorant_div_sqrt.integrable.const_mul (b + 4))
    ((hc.mul continuousOn_const).aestronglyMeasurable measurableSet_Ioi) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_
  rw [norm_mul, norm_I, mul_one]
  exact (product_bound hv hb hx hy).trans_eq (by ring)

private lemma tends_majorant : Tendsto majorant atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr tendsto_id)
  unfold majorant
  simpa only [mul_zero, add_zero] using!
    (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C).add (h.const_mul (Real.exp 1 - 1 - C))

private def horizontal (V : ℂ → ℂ) (b Y : ℝ) : ℂ :=
  ∫ t in π..b, product V b (t + Y * I)

private lemma top_limit (hv : Bounds V) (hb : π ≤ b) :
    Tendsto (horizontal V b) atTop (𝓝 0) := by
  have hb₀ := Real.pi_pos.le.trans hb
  have he : Tendsto (fun Y => majorant Y * (b + 4) * |b - π|) atTop (𝓝 0) := by
    simpa using (tends_majorant.mul_const (b + 4)).mul_const |b - π|
  apply squeeze_zero_norm' _ he
  filter_upwards [eventually_ge_atTop 1] with Y hY
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le hb] at hx
  have hx₀ := Real.pi_pos.le.trans hx.1.le
  have hy := zero_lt_one.trans_le hY
  have hm := (norm_nonneg _).trans (hv.norm x Y hy.le)
  exact (product_bound hv hb₀ hx₀ hy).trans (mul_le_mul_of_nonneg_left
    (div_le_self (by positivity) (Real.one_le_sqrt.mpr hY)) hm)

private lemma v_limit (ha : DiffContOnCl ℂ V upper) (t : ℝ) :
    Tendsto V (𝓝[upper] (t : ℂ)) (𝓝 (V t)) := by
  have hm : (t : ℂ) ∈ closure upper := by
    rw [upper, closure_setOfPred_lt_im]
    exact le_of_eq (ofReal_im t).symm
  exact ((ha.continuousOn _ hm).mono subset_closure).tendsto

private lemma product_end (ha : DiffContOnCl ℂ V upper) (hb : 0 ≤ b) :
    product V b =O[𝓝[upper] (b : ℂ)] (fun z => ‖z - b‖ ^ (-1 / 2 : ℝ)) := by
  have h : kernel b =O[𝓝 (b : ℂ)] (fun z => ‖z - b‖ ^ (-1 / 2 : ℝ)) := by
    have hc : ContinuousAt (fun z : ℂ => (b + 4) / ‖z + 4‖) b :=
      continuousAt_const.div ((continuousAt_id.add_const 4).norm)
        (norm_ne_zero_iff.mpr (shift_ne_zero hb))
    apply IsBigO.of_norm_left
    apply ((hc.tendsto.isBigO_one ℝ).mul
      (isBigO_refl (fun z : ℂ => ‖z - b‖ ^ (-1 / 2 : ℝ)) _)).congr
    · intro z
      rw [norm_kernel hb, div_mul_eq_div_div, Real.sqrt_eq_rpow, neg_div,
        Real.rpow_neg (norm_nonneg _), ← div_eq_mul_inv]
    · intro z
      rw [one_mul]
  simpa only [one_mul] using!
    ((v_limit ha b).isBigO_one ℝ).mul (h.mono nhdsWithin_le_nhds)

/-- Moving the base down to the real segment. There is only one
exception to pointwise continuity of the integrand, at b. -/
private lemma base_limit (ha : DiffContOnCl ℂ V upper) (hb : π ≤ b) :
    IntervalIntegrable (fun t : ℝ => V t * (k b t : ℂ)) volume π b ∧
      Tendsto (horizontal V b) (𝓝[>] 0) (𝓝 (∫ t : ℝ in π..b, V t * (k b t : ℂ))) := by
  apply Slit.line_limit_interval (product_diff ha b).continuousOn {b} π b
  · intro t ht hn
    rw [uIcc_of_le hb] at ht
    rw [Finset.mem_singleton] at hn
    have hs : (b : ℂ) - t ∈ slitPlane := by
      apply mem_slitPlane_iff.mpr
      left
      rw [sub_re, ofReal_re, ofReal_re]
      exact sub_pos.mpr (ht.2.lt_of_ne hn)
    have hk := kernel_diff (shift_ne_zero (Real.pi_pos.le.trans ht.1)) hs
    rw [← kernel_ofReal ht.2]
    exact (v_limit ha t).mul hk.continuousAt.continuousWithinAt.tendsto
  · intro t _ hm
    rw [Finset.mem_singleton] at hm
    subst t
    exact ⟨-1 / 2, by norm_num, product_end ha (Real.pi_pos.le.trans hb)⟩

private def vertical (V : ℂ → ℂ) (b x y : ℝ) : ℂ :=
  product V b ((x : ℂ) + y * I) * I

/-- Bottom equals top plus the left upward integral minus the right
upward integral. The closed rectangle is contained in the open half-plane. -/
private lemma rectangle (ha : DiffContOnCl ℂ V upper) (b : ℝ) (hy : 0 < y)
    {Y : ℝ} (hY : y ≤ Y) :
    horizontal V b y = horizontal V b Y +
      ((∫ u in y..Y, vertical V b π u) - ∫ u in y..Y, vertical V b b u) := by
  have hc := integral_boundary_rect_eq_zero_of_differentiableOn (product V b)
    (⟨π, y⟩ : ℂ) (⟨b, Y⟩ : ℂ) ((product_diff ha b).mono (by
      intro z hz
      have hi : z.im ∈ uIcc y Y := hz.2
      rw [uIcc_of_le hY] at hi
      exact hy.trans_le hi.1))
  unfold horizontal vertical
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  simp only [smul_eq_mul] at hc
  linear_combination hc

private lemma raised_base (ha : DiffContOnCl ℂ V upper) (hv : Bounds V)
    (hb : π ≤ b) (hy : 0 < y) :
    horizontal V b y =
      (∫ u in Ioi y, vertical V b π u) - ∫ u in Ioi y, vertical V b b u := by
  have hb₀ := Real.pi_pos.le.trans hb
  have side (x : ℝ) (hx : 0 ≤ x) :
      Tendsto (fun Y : ℝ => ∫ u in y..Y, vertical V b x u) atTop
        (𝓝 (∫ u in Ioi y, vertical V b x u)) := by
    have hi : IntegrableOn (vertical V b x) (Ioi 0) := integrable_ray ha hv hb₀ hx
    exact intervalIntegral_tendsto_integral_Ioi y
      (hi.mono_set (Ioi_subset_Ioi hy.le)) tendsto_id
  have hh := (top_limit hv hb).add ((side π Real.pi_pos.le).sub (side b hb₀))
  rw [zero_add] at hh
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hh
  filter_upwards [eventually_ge_atTop y] with Y hY
  exact rectangle ha b hy hY

/-- The complex deformation is valid for every endpoint b ≥ π.
The square-root weight on the real interval is the positive one. -/
theorem complex_ray_deform (ha : DiffContOnCl ℂ V upper) (hv : Bounds V)
    (hb : π ≤ b) :
    (∫ t : ℝ in π..b, V t * (k b t : ℂ)) = ray V b π - ray V b b := by
  have hb₀ := Real.pi_pos.le.trans hb
  have side (x : ℝ) (hx : 0 ≤ x) :
      Tendsto (fun y => ∫ u in Ioi y, vertical V b x u) (𝓝[>] 0) (𝓝 (ray V b x)) := by
    have hi : IntegrableOn (vertical V b x) (Ioi 0) := integrable_ray ha hv hb₀ hx
    exact (hi.continuousWithinAt_Ici_primitive_Ioi.mono Ioi_subset_Ici_self).tendsto
  apply tendsto_nhds_unique_of_eventuallyEq (base_limit ha hb).2
    ((side π Real.pi_pos.le).sub (side b hb₀))
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact raised_base ha hv hb hy

theorem intervalIntegrable_trace_weight (ha : DiffContOnCl ℂ V upper) {p : ℝ → ℝ}
    (hp : ∀ t : ℝ, (V t).re = p t) (hb : π ≤ b) :
    IntervalIntegrable (fun t => p t * k b t) volume π b := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp (base_limit ha hb).1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  simpa [IntegrableOn, RCLike.re_eq_complex_re, hp] using hi.integrable.re

/-- The identity used for the last range of the Abel estimate. -/
theorem ray_deform {p : ℝ → ℝ} (ha : DiffContOnCl ℂ V upper) (hv : Bounds V)
    (hp : ∀ t : ℝ, (V t).re = p t) (hb : 7.5 ≤ b) :
    (∫ t in π..b, p t * k b t) = (ray V b π - ray V b b).re := by
  have hπ : π ≤ b := by linarith [Real.pi_lt_four]
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hπ).mp (base_limit ha hπ).1
  rw [← complex_ray_deform ha hv hπ, intervalIntegral.integral_of_le hπ,
    intervalIntegral.integral_of_le hπ]
  simpa [RCLike.re_eq_complex_re, hp] using integral_re hi.integrable

end Krzyz.Abel
end
end

end SourceRayDeform

/- Original module Krzyz.RayPiKernel. -/
section SourceRayPiKernel

/-!
# Real part of the Abel kernel on the vertical ray at π

Write a − i d for the principal square root of D − i y, with
D = b − π, and s for its modulus. The estimate h a + y d ≥ h s
for h = π + 4 replaces the tangent comparison in the contour proof.
-/

open Set Real
section
noncomputable section
namespace Krzyz.Abel.RayPi

variable {h D y a d s : ℝ}

private lemma angular_bound (hD : h ≤ 4 * D)
    (ha : 0 ≤ a) (hs : 0 < s) (hsq : s ^ 2 = a ^ 2 + d ^ 2)
    (hre : a ^ 2 - d ^ 2 = D) (him : 2 * a * d = y) :
    h * s ≤ h * a + y * d := by
  have hsa : a ≤ s := le_of_sq_le_sq (by nlinarith [sq_nonneg d]) hs.le
  have hbound : h ≤ 2 * a * (s + a) := by
    nlinarith [mul_le_mul_of_nonneg_left hsa ha, sq_nonneg d]
  have hs0 : 0 < s + a := by positivity
  apply (mul_le_mul_iff_left₀ hs0).mp
  calc
    _ = (s + a) * (h * a) + h * d ^ 2 := by rw [← mul_assoc]; nlinarith only [congrArg (h * ·) hsq]
    _ ≤ (s + a) * (h * a) + 2 * a * (s + a) * d ^ 2 := add_le_add_right (mul_le_mul_of_nonneg_right hbound (sq_nonneg d)) _
    _ = _ := by rw [← him]; ring

/-- Loss from the distance to the vertical line through b. -/
private lemma root_loss (hD : 0 < D) (hb : 75 ≤ 4 * D ^ 2)
    (hs : 0 < s) (hsq : s ^ 2 = a ^ 2 + d ^ 2)
    (hre : a ^ 2 - d ^ 2 = D) (him : 2 * a * d = y) :
    1 - √D / s ≤ y ^ 2 / 75 := by
  have hr := sqrt_pos.mpr hD
  have hr2 := sq_sqrt hD.le
  have hrs : √D ≤ s := le_of_sq_le_sq (by nlinarith [sq_nonneg d]) hs.le
  have haux : (s - √D) * √D ≤ d ^ 2 := by nlinarith [sq_nonneg (s - √D)]
  have hbound : 75 ≤ 4 * a ^ 2 * D := by
    nlinarith [mul_le_mul_of_nonneg_right (show D ≤ a ^ 2 by nlinarith [sq_nonneg d]) hD.le]
  calc
    _ = (s - √D) / s := by rw [sub_div, div_self hs.ne']
    _ ≤ d ^ 2 / D := by
      apply (div_le_div_iff₀ hs hD).mpr
      calc
        _ = (s - √D) * √D * √D := by rw [mul_assoc, ← pow_two, hr2]
        _ ≤ d ^ 2 * √D := mul_le_mul_of_nonneg_right haux hr.le
        _ ≤ d ^ 2 * s := mul_le_mul_of_nonneg_left hrs (sq_nonneg _)
    _ ≤ _ := by
      apply (div_le_div_iff₀ hD (by norm_num : (0 : ℝ) < 75)).mpr
      rw [← him]
      nlinarith only [mul_le_mul_of_nonneg_right hbound (sq_nonneg d)]

private lemma line_loss (hh : 50 ≤ h ^ 2) (y : ℝ) :
    1 - h ^ 2 / (h ^ 2 + y ^ 2) ≤ y ^ 2 / 50 := by
  have hs : 50 ≤ h ^ 2 + y ^ 2 := by linarith [sq_nonneg y]
  have hp : 0 < h ^ 2 + y ^ 2 := by linarith
  calc
    _ = y ^ 2 / (h ^ 2 + y ^ 2) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hs

/-- The two loss bounds can be added because both ratios are at most one. -/
private lemma factor_bound (hh : 50 ≤ h ^ 2) (hD : 0 < D) (hb : 75 ≤ 4 * D ^ 2)
    (hs : 0 < s) (hsq : s ^ 2 = a ^ 2 + d ^ 2)
    (hre : a ^ 2 - d ^ 2 = D) (him : 2 * a * d = y) :
    1 - y ^ 2 / 30 ≤ h ^ 2 / (h ^ 2 + y ^ 2) * (√D / s) := by
  have hl : 0 ≤ 1 - h ^ 2 / (h ^ 2 + y ^ 2) :=
    sub_nonneg.mpr ((div_le_one (by linarith [sq_nonneg y])).mpr (by linarith [sq_nonneg y]))
  have hr : 0 ≤ 1 - √D / s :=
    sub_nonneg.mpr ((div_le_one hs).mpr (le_of_sq_le_sq
      (by rw [sq_sqrt hD.le]; nlinarith [sq_nonneg d]) hs.le))
  nlinarith only [line_loss hh y, root_loss hD hb hs hsq hre him, mul_nonneg hl hr]

private lemma cosh_lower : 77 / 50 ≤ C := by
  have he : (2.718 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have hi : (0.367 : ℝ) ≤ (exp 1)⁻¹ := by
    rw [← one_div, le_div_iff₀ (exp_pos _)]
    linarith [exp_one_lt_d9]
  rw [C, cosh_eq, exp_neg]
  linarith

/-- A common lower bound for the positive prefactor uses D + h ≥ 2√D√h. -/
private lemma prefactor (hD : 0 < D) (hh : 0 < h) (hb : h ≤ 7.15) :
    23 / 20 ≤ C * (D + h) / (h * √D) := by
  have hd := sqrt_pos.mpr hD
  have hr := sqrt_pos.mpr hh
  have hs : √h ≤ 107 / 40 := (sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  have hconst : 23 / 20 * √h ≤ 2 * C := by linarith [cosh_lower]
  have hmean : 2 * √h * √D ≤ D + h := by
    nlinarith [sq_nonneg (√h - √D), sq_sqrt hh.le, sq_sqrt hD.le]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = 23 / 20 * √h * (√h * √D) := by
      linarith only [congrArg (fun t => t * √D) (sq_sqrt hh.le)]
    _ ≤ 2 * C * (√h * √D) := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = C * (2 * √h * √D) := by ring
    _ ≤ C * (D + h) := mul_le_mul_of_nonneg_left hmean (cosh_pos 1).le

private lemma real_bound (hh : 0 < h) (hD : 0 < D) (hwidth : h ≤ 4 * D)
    (hh2 : 50 ≤ h ^ 2) (hD2 : 75 ≤ 4 * D ^ 2) (hhigh : h ≤ 7.15)
    (ha : 0 ≤ a) (hs : 0 < s) (hsq : s ^ 2 = a ^ 2 + d ^ 2)
    (hre : a ^ 2 - d ^ 2 = D) (him : 2 * a * d = y) :
    0 ≤ (D + h) * (h * a + y * d) / ((h ^ 2 + y ^ 2) * s ^ 2) ∧
    23 / 20 * (1 - y ^ 2 / 30) ≤ C * ((D + h) * (h * a + y * d) /
      ((h ^ 2 + y ^ 2) * s ^ 2)) := by
  have hangle := angular_bound hwidth ha hs hsq hre him
  have hn : 0 ≤ h * a + y * d := (mul_pos hh hs).le.trans hangle
  have hr := sqrt_pos.mpr hD
  have hc : 0 < C := cosh_pos 1
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 23 / 20 * (h ^ 2 / (h ^ 2 + y ^ 2) * (√D / s)) :=
      mul_le_mul_of_nonneg_left (factor_bound hh2 hD hD2 hs hsq hre him) (by norm_num)
    _ ≤ C * (D + h) / (h * √D) * (h ^ 2 / (h ^ 2 + y ^ 2) * (√D / s)) :=
      mul_le_mul_of_nonneg_right (prefactor hD hh hhigh) (by positivity)
    _ = C * ((D + h) * (h * s) / ((h ^ 2 + y ^ 2) * s ^ 2)) := by field_simp
    _ ≤ _ := by gcongr

private lemma widths {b : ℝ} (hb : 7.5 ≤ b) :
    0 < π + 4 ∧ 0 < b - π ∧ π + 4 ≤ 4 * (b - π) ∧
    50 ≤ (π + 4) ^ 2 ∧ 75 ≤ 4 * (b - π) ^ 2 ∧ π + 4 ≤ 7.15 := by
  have ha := pi_lt_d2
  have hd : 4.35 ≤ b - π := by linarith
  have hp := pi_gt_d2
  exact ⟨by linarith, by linarith, by linarith, by nlinarith, by nlinarith, by linarith⟩

/-- Real-part lower bound with a uniform quadratic loss for every b ≥ 7.5. -/
theorem kernel_lower {b : ℝ} (hb : 7.5 ≤ b) (y : ℝ) :
    0 ≤ (kernel b ((π : ℂ) + y * Complex.I)).re ∧
    23 / 20 * (1 - y ^ 2 / 30) ≤ C * (kernel b ((π : ℂ) + y * Complex.I)).re := by
  let z := ((b : ℂ) - ((π : ℂ) + y * Complex.I)) ^ (1 / 2 : ℂ)
  have hz : z ^ 2 = (b : ℂ) - ((π : ℂ) + y * Complex.I) := by
    unfold z
    rw [← Complex.cpow_mul_nat]
    norm_num
  have ha : 0 ≤ z.re := by
    unfold z
    rw [one_div, Complex.cpow_inv_two_re]
    exact sqrt_nonneg _
  have hre : z.re ^ 2 - (-z.im) ^ 2 = b - π := by
    have h := congrArg Complex.re hz
    simp [pow_two, Complex.mul_re] at h
    linarith
  have him : 2 * z.re * (-z.im) = y := by
    have h := congrArg Complex.im hz
    simp [pow_two, Complex.mul_im] at h
    linarith
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + (-z.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  obtain ⟨hh, hD, hwidth, hh2, hD2, hhigh⟩ := widths hb
  have hs : 0 < ‖z‖ := norm_pos_iff.mpr (by
    intro he
    rw [he] at hre
    simp at hre
    linarith)
  have heq : (kernel b ((π : ℂ) + y * Complex.I)).re =
      (b - π + (π + 4)) * ((π + 4) * z.re + y * (-z.im)) /
        (((π + 4) ^ 2 + y ^ 2) * ‖z‖ ^ 2) := by
    change (((b : ℂ) + 4) / ((((π : ℂ) + y * Complex.I) + 4) * z)).re = _
    rw [Complex.div_re, Complex.normSq_mul, Complex.normSq_eq_norm_sq z,
      Complex.normSq_apply]
    norm_num [Complex.mul_re, Complex.mul_im]
    ring
  rw [heq]
  exact real_bound hh hD hwidth hh2 hD2 hhigh ha hs hsq hre him

end Krzyz.Abel.RayPi
end
end

end SourceRayPiKernel

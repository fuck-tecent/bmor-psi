import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Conjectures.ArxivProblems.KrzyzCoefficients.Part15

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

/- Original module Krzyz.Profile. -/
section SourceProfile

/-!
# The one-atom phase for the model profile

Section 4 of the inverse phase argument uses the unit mass at angle zero.
We compute its critical points and the image of the central interval's
endpoints. The derivative of the sine of a local inverse involves no
division by a cosine, including arbitrarily near a critical value.
-/

open Complex Filter Topology Set
open scoped Real

section
noncomputable section
namespace Krzyz.Profile

open Krzyz.Phase
open Krzyz.Slit (upper upper_open)

/-- The model of period `2π`, with a single atom of mass one. -/
abbrev atoms : Atoms 1 (exampleFn 1) := modelAtoms (by decide)

/-- Half the length of the image interval in §4. -/
def R : ℝ := 1 + π / 2

theorem R_pos : 0 < R := by unfold R; positivity

theorem R_lt_pi : R < π := by unfold R; linarith [Real.pi_gt_three]

lemma node_eq (j : Fin 1) : atoms.node j = 1 := by
  simpa [atoms, modelAtoms] using root_pow (n := 1) (by decide) j

lemma mass_eq (j : Fin 1) : atoms.mass j = 1 := by
  simp [atoms, modelAtoms]

/-- Both sides use totalized division. For derivatives we require regularity. -/
theorem Y_eq (z : ℂ) : Y atoms 1 z = -cot (z / 2) := by
  simp only [Y, Fin.sum_univ_one, mass_eq, ofReal_one, one_mul, node_eq, term, herglotz,
    Phase.lift, Nat.cast_one, div_one]
  rw [cot_eq_exp_ratio, show 2 * I * (z / 2) = I * z by ring, div_mul_eq_div_div,
    div_I, add_comm _ (1 : ℂ)]
  ring

theorem Q_eq (z : ℂ) : Q atoms 1 z = z + cot (z / 2) := by
  rw [Q, Y_eq, sub_neg_eq_add]

theorem Q_neg (z : ℂ) : Q atoms 1 (-z) = -Q atoms 1 z := by
  rw [Q_eq, Q_eq, neg_div, cot, cot, cos_neg, sin_neg, div_neg]
  ring

theorem pole_iff (z : ℂ) :
    ¬ RegularAt atoms 1 z ↔ ∃ k : ℤ, (k : ℂ) * (2 * π) = z := by
  simp only [RegularAt, node_eq, one_mul, Phase.lift, Nat.cast_one, div_one,
    forall_const, Ne, not_not, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, mul_right_cancel₀ I_ne_zero (by rw [mul_comm z I, hk]; ring)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

theorem regular_iff (z : ℂ) : RegularAt atoms 1 z ↔ cos z ≠ 1 := by
  rw [Ne, Complex.cos_eq_one_iff, ← pole_iff, not_not]

theorem regular_real_iff (x : ℝ) : RegularAt atoms 1 x ↔ Real.cos x ≠ 1 := by
  rw [regular_iff, ← ofReal_cos, ← ofReal_one, Ne, ofReal_inj]

theorem pole_real_iff (x : ℝ) :
    ¬ RegularAt atoms 1 x ↔ ∃ k : ℤ, (k : ℝ) * (2 * π) = x := by
  rw [regular_real_iff, not_ne_iff, Real.cos_eq_one_iff]

lemma slope_eq (w : ℂ) : Phase.slope atoms 1 w = -2 * w / (1 - w) ^ 2 - 1 := by
  simp only [Phase.slope, Fin.sum_univ_one, node_eq, one_mul, mass_eq, ofReal_one, Nat.cast_one]

/-- The zero condition on the rational slope from §1 holds for the model. -/
theorem slope_roots (w : ℂ) (h : Phase.slope atoms 1 w = 0) : ‖w‖ = 1 := by
  rw [slope_eq, sub_eq_zero] at h
  have hw : 1 - w ≠ 0 := by
    intro he
    simp [he] at h
  have hsq : w ^ 2 = -1 := by
    have he := (div_eq_iff (pow_ne_zero 2 hw)).mp h
    linear_combination -he
  have he := congrArg norm hsq
  rw [norm_pow, norm_neg, norm_one] at he
  nlinarith [norm_nonneg w]

theorem nonreal_slope_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    Phase.slope atoms 1 (Phase.lift 1 z) ≠ 0 :=
  fun h => lift_norm_ne_one (by decide : 1 ≤ 1) hz (slope_roots _ h)

theorem nonreal_Q_deriv_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    deriv (Q atoms 1) z ≠ 0 :=
  nonreal_deriv_ne_zero atoms (by decide) slope_roots hz

private lemma cos_mul_lift (z : ℂ) :
    cos z * (2 * Phase.lift 1 z) = (Phase.lift 1 z) ^ 2 + 1 := by
  simp only [Phase.lift, Nat.cast_one, div_one, mul_comm I z, Complex.cos, neg_mul, exp_neg]
  field_simp

theorem slope_lift_eq {z : ℂ} (hz : RegularAt atoms 1 z) :
    Phase.slope atoms 1 (Phase.lift 1 z) = cos z / (1 - cos z) := by
  have hden : 1 - Phase.lift 1 z ≠ 0 := sub_ne_zero.mpr
    (show Phase.lift 1 z ≠ 1 by simpa only [node_eq, one_mul] using hz 0).symm
  have hc := sub_ne_zero.mpr ((regular_iff z).mp hz).symm
  rw [slope_eq]
  field_simp
  linear_combination cos_mul_lift z

theorem hasDerivAt_Q_model {z : ℂ} (hz : RegularAt atoms 1 z) :
    HasDerivAt (Q atoms 1) (-cos z / (1 - cos z)) z := by
  simpa only [slope_lift_eq hz, Nat.cast_one, div_one, neg_div] using
    hasDerivAt_Q atoms (by decide : 1 ≤ 1) hz

/-! ## The physical interval and its endpoints -/

theorem realSlope_eq {x : ℝ} (hx : RegularAt atoms 1 x) :
    realSlope atoms 1 x = Real.cos x / (1 - Real.cos x) := by
  apply ofReal_injective
  rw [ofReal_realSlope atoms hx, slope_lift_eq hx]
  push_cast
  rfl

lemma denom_pos {x : ℝ} (hx : RegularAt atoms 1 x) : 0 < 1 - Real.cos x :=
  sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one x) ((regular_real_iff x).mp hx))

theorem realSlope_pos_iff {x : ℝ} (hx : RegularAt atoms 1 x) :
    0 < realSlope atoms 1 x ↔ 0 < Real.cos x := by
  rw [realSlope_eq hx, lt_div_iff₀ (denom_pos hx), zero_mul]

theorem realSlope_neg_iff {x : ℝ} (hx : RegularAt atoms 1 x) :
    realSlope atoms 1 x < 0 ↔ Real.cos x < 0 := by
  rw [realSlope_eq hx, div_lt_iff₀ (denom_pos hx), zero_mul]

theorem realSlope_zero_iff {x : ℝ} (hx : RegularAt atoms 1 x) :
    realSlope atoms 1 x = 0 ↔ Real.cos x = 0 := by
  rw [realSlope_eq hx, div_eq_iff (denom_pos hx).ne', zero_mul]

/-- In the manuscript the poles count as part of `{s > 1}`. -/
theorem active_iff (x : ℝ) :
    (¬ RegularAt atoms 1 x ∨ 0 < realSlope atoms 1 x) ↔ 0 < Real.cos x := by
  by_cases hx : RegularAt atoms 1 x
  · rw [realSlope_pos_iff hx, or_iff_right (not_not.mpr hx)]
  · have hc : Real.cos x = 1 := not_ne_iff.mp (mt (regular_real_iff x).mpr hx)
    simp [hx, hc]

theorem active_central {x : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2)) :
    ¬ RegularAt atoms 1 x ∨ 0 < realSlope atoms 1 x :=
  (active_iff x).mpr (Real.cos_pos_of_mem_Ioo hx)

/-- Every positive physical interval is a translate of the central one. -/
theorem active_iff_translate (x : ℝ) :
    (¬ RegularAt atoms 1 x ∨ 0 < realSlope atoms 1 x) ↔
      ∃ k : ℤ, x - k * (2 * π) ∈ Ioo (-(π / 2)) (π / 2) := by
  rw [active_iff]
  constructor
  · intro hp
    obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico
      (show 0 < 2 * π by positivity) x (-(π / 2))
    rw [zsmul_eq_mul] at hk
    rw [← Real.cos_sub_int_mul_two_pi x k] at hp
    refine ⟨k, lt_of_le_of_ne hk.1 ?_, ?_⟩
    · intro he
      rw [← he, Real.cos_neg, Real.cos_pi_div_two] at hp
      exact (lt_irrefl _ hp)
    · by_contra! he
      exact hp.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le he (by linarith [hk.2]))
  · rintro ⟨k, hk⟩
    rw [← Real.cos_sub_int_mul_two_pi x k]
    exact Real.cos_pos_of_mem_Ioo hk

theorem pole_zero : ¬ RegularAt atoms 1 0 := by
  simp [regular_iff]

theorem pole_zero_node : atoms.node 0 * Phase.lift 1 0 = 1 := by
  simp [node_eq, Phase.lift]

theorem regular_central_iff {x : ℝ} (hx : x ∈ Icc (-(π / 2)) (π / 2)) :
    RegularAt atoms 1 x ↔ x ≠ 0 := by
  rw [regular_real_iff, Ne, Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2, Real.pi_pos])]

theorem one_pole :
    ∃! x : ℝ, x ∈ Ioo (-(π / 2)) (π / 2) ∧ ¬ RegularAt atoms 1 x := by
  have hp : 0 < π / 2 := by positivity
  refine ⟨0, ⟨⟨neg_lt_zero.mpr hp, hp⟩, by simpa using pole_zero⟩, ?_⟩
  rintro x ⟨hx, hn⟩
  exact not_ne_iff.mp (mt (regular_central_iff (Ioo_subset_Icc_self hx)).mpr hn)

theorem regular_pi_div_two : RegularAt atoms 1 ((π / 2 : ℝ) : ℂ) := by
  simp [regular_iff]

theorem regular_neg_pi_div_two : RegularAt atoms 1 ((-(π / 2) : ℝ) : ℂ) := by
  simp [regular_iff]

theorem realSlope_pi_div_two : realSlope atoms 1 (π / 2) = 0 := by
  exact (realSlope_zero_iff regular_pi_div_two).mpr Real.cos_pi_div_two

theorem realSlope_neg_pi_div_two : realSlope atoms 1 (-(π / 2)) = 0 := by
  rw [realSlope_zero_iff regular_neg_pi_div_two, Real.cos_neg, Real.cos_pi_div_two]

theorem Q_pi_div_two : Q atoms 1 ((π / 2 : ℝ) : ℂ) = R := by
  have ht : Real.cot (π / 4) = 1 := by
    rw [← Real.tan_inv_eq_cot, Real.tan_pi_div_four, inv_one]
  rw [Q_eq, show (((π / 2 : ℝ) : ℂ) / 2) = ((π / 4 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cot, ht, R]
  push_cast
  ring

theorem Q_neg_pi_div_two : Q atoms 1 ((-(π / 2) : ℝ) : ℂ) = -(R : ℂ) := by
  rw [ofReal_neg, Q_neg, Q_pi_div_two]

/-! ## Differentiation along either inverse branch -/

/-- Differentiating `Q ∘ X = id` gives the derivative of `sin ∘ X`
directly. This applies both to the primary inverse and to a local
inverse over the slit plane. -/
theorem hasDerivAt_sin_inverse {X : ℂ → ℂ} {q : ℂ}
    (hX : DifferentiableAt ℂ X q) (hz : RegularAt atoms 1 (X q))
    (hinv : Q atoms 1 ∘ X =ᶠ[𝓝 q] id) :
    HasDerivAt (sin ∘ X) (cos (X q) - 1) q := by
  have h := (((hasDerivAt_Q_model hz).comp q hX.hasDerivAt).congr_of_eventuallyEq
    hinv.symm).unique (hasDerivAt_id q)
  rw [div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.mpr ((regular_iff _).mp hz).symm),
    one_mul, neg_mul] at h
  have he : cos (X q) * deriv X q = cos (X q) - 1 := by linear_combination -h
  rw [← he]
  exact (Complex.hasDerivAt_sin (X q)).comp q hX.hasDerivAt

theorem hasDerivAt_sin_primary {X : ℂ → ℂ} (hX : IsPrimary atoms 1 X)
    {q : ℂ} (hq : q ∈ upper) :
    HasDerivAt (sin ∘ X) (cos (X q) - 1) q := by
  refine hasDerivAt_sin_inverse (hX.1 q hq).differentiableAt
    (regular_nonreal atoms (by decide) (ne_of_gt (hX.2 q hq).1)) ?_
  filter_upwards [upper_open.mem_nhds hq] with w hw using (hX.2 w hw).2.1

/-! ## Real coordinates on the boundary graph -/

theorem sin_re (z : ℂ) : (sin z).re = Real.sin z.re * Real.cosh z.im := by
  rw [Complex.sin_eq]
  simp [sin_ofReal_re]

theorem sin_im (z : ℂ) : (sin z).im = Real.cos z.re * Real.sinh z.im := by
  rw [Complex.sin_eq]
  simp [cos_ofReal_re, sinh_ofReal_re]

theorem cos_re (z : ℂ) : (cos z).re = Real.cos z.re * Real.cosh z.im := by
  rw [Complex.cos_eq]
  simp [cos_ofReal_re]

theorem cos_im (z : ℂ) : (cos z).im = -(Real.sin z.re * Real.sinh z.im) := by
  rw [Complex.cos_eq]
  simp [sin_ofReal_re, sinh_ofReal_re]

private lemma twice_normSq_sin (z : ℂ) :
    2 * normSq (sin z) = Real.cosh (2 * z.im) - Real.cos (2 * z.re) := by
  rw [normSq_apply, sin_re, sin_im, Real.cosh_two_mul, Real.cos_two_mul,
    Real.cosh_sq, Real.cos_sq']
  linear_combination
    2 * Real.sin z.re ^ 2 * Real.cosh_sq_sub_sinh_sq z.im +
    2 * Real.sinh z.im ^ 2 * Real.sin_sq_add_cos_sq z.re

private lemma cot_re (z : ℂ) :
    (cot z).re = Real.sin (2 * z.re) / (Real.cosh (2 * z.im) - Real.cos (2 * z.re)) := by
  rw [cot, div_re, ← add_div, ← mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    twice_normSq_sin, sin_re, sin_im, cos_re, cos_im, Real.sin_two_mul]
  congr 1
  linear_combination 2 * Real.sin z.re * Real.cos z.re * Real.cosh_sq_sub_sinh_sq z.im

private lemma cot_im (z : ℂ) :
    (cot z).im = -Real.sinh (2 * z.im) / (Real.cosh (2 * z.im) - Real.cos (2 * z.re)) := by
  rw [cot, div_im, ← sub_div, ← mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    twice_normSq_sin, sin_re, sin_im, cos_re, cos_im, Real.sinh_two_mul]
  congr 1
  linear_combination -2 * Real.sinh z.im * Real.cosh z.im * Real.sin_sq_add_cos_sq z.re

theorem Q_re (z : ℂ) :
    (Q atoms 1 z).re = z.re + Real.sin z.re / (Real.cosh z.im - Real.cos z.re) := by
  rw [Q_eq, add_re, cot_re]
  simp [← ofReal_ofNat, div_ofReal_re, div_ofReal_im, two_mul, add_halves]

theorem Q_im (z : ℂ) :
    (Q atoms 1 z).im = z.im - Real.sinh z.im / (Real.cosh z.im - Real.cos z.re) := by
  rw [Q_eq, add_im, cot_im, neg_div, ← sub_eq_add_neg]
  simp [← ofReal_ofNat, div_ofReal_re, div_ofReal_im, two_mul, add_halves]

/-- The height equation in §4, characterized by the reality of the image. -/
theorem Q_im_zero_iff {z : ℂ} (hy : 0 < z.im) :
    (Q atoms 1 z).im = 0 ↔ Real.cos z.re = Real.cosh z.im - Real.sinh z.im / z.im := by
  have hd := (sub_pos.mpr ((Real.cos_le_one z.re).trans_lt
    (Real.one_lt_cosh.mpr hy.ne'))).ne'
  rw [Q_im, sub_eq_zero, eq_div_iff hd, eq_sub_iff_add_eq, add_comm (Real.cos z.re),
    ← eq_sub_iff_add_eq, div_eq_iff hy.ne', mul_comm z.im, eq_comm]

theorem boundary_coords {z : ℂ} (hy : 0 < z.im) (hq : (Q atoms 1 z).im = 0) :
    Real.cos z.re = Real.cosh z.im - Real.sinh z.im / z.im ∧
    (Q atoms 1 z).re = z.re + z.im * Real.sin z.re / Real.sinh z.im := by
  have he := (Q_im_zero_iff hy).mp hq
  refine ⟨he, ?_⟩
  rw [Q_re, he, sub_sub_cancel, div_div_eq_mul_div, mul_comm (Real.sin _)]

theorem boundary_eqs {x y : ℝ} (hy : 0 < y)
    (hq : (Q atoms 1 ((x : ℂ) + (y : ℂ) * I)).im = 0) :
    Real.cos x = Real.cosh y - Real.sinh y / y ∧
    (Q atoms 1 ((x : ℂ) + (y : ℂ) * I)).re = x + y * Real.sin x / Real.sinh y := by
  simpa using boundary_coords (by simpa using hy) hq

end Krzyz.Profile
end
end

end SourceProfile

/- Original module Krzyz.ProfileGerms. -/
section SourceProfileGerms

/-!
# Boundary derivatives of both model sines

On either inverse branch the derivative of its sine is the cosine minus
one. This identity on the open half-plane gives finite limits even at
the critical values, without a bound on the inverse derivative there.
We also locate the real inverse on each side of the central slit.
-/

open Set Filter Topology Complex Asymptotics
open scoped Real

section
noncomputable section
namespace Krzyz.Profile

open Krzyz.Phase
open Krzyz.Slit (upper upper_open)

private lemma sin_deriv_limit {Y : ℂ → ℂ} {t : ℝ} {y : ℂ}
    (hd : ∀ q ∈ upper, HasDerivAt (sin ∘ Y) (cos (Y q) - 1) q)
    (hy : Tendsto Y (𝓝[upper] (t : ℂ)) (𝓝 y)) :
    Tendsto (deriv (sin ∘ Y)) (𝓝[upper] (t : ℂ)) (𝓝 (cos y - 1)) := by
  apply (((Complex.continuous_cos.tendsto y).comp hy).sub_const 1).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz using (hd z hz).deriv.symm

/-! ## The primary branch -/

variable (g : Graph atoms 1) {X : ℂ → ℂ}

theorem sin_X_analytic (hX : IsPrimary atoms 1 X) :
    AnalyticOnNhd ℂ (sin ∘ X) upper :=
  fun q hq => Complex.analyticAt_sin.comp (hX.1 q hq)

theorem sin_X_limit (hX : IsPrimary atoms 1 X) (t : ℝ) :
    Tendsto (sin ∘ X) (𝓝[upper] (t : ℂ)) (𝓝 (sin (g.X₀ t))) :=
  (Complex.continuous_sin.tendsto _).comp (g.X₀_approach hX t)

theorem sin_X_deriv_limit (hX : IsPrimary atoms 1 X) (t : ℝ) :
    Tendsto (deriv (sin ∘ X)) (𝓝[upper] (t : ℂ)) (𝓝 (cos (g.X₀ t) - 1)) :=
  sin_deriv_limit (fun _ hq => hasDerivAt_sin_primary hX hq) (g.X₀_approach hX t)

theorem hasDerivAt_sin_X₀ (t : ℝ) :
    HasDerivAt (sin ∘ g.X₀) (cos (g.X₀ t) - 1) t := by
  obtain ⟨X, hX⟩ := primary atoms g.hn
  exact Slit.hasDerivAt_trace (sin_X_analytic hX) (sin_X_limit g hX) t
    (sin_X_deriv_limit g hX t)

theorem sin_X_linear (hX : IsPrimary atoms 1 X) (t : ℝ) :
    (fun z => sin (X z) - sin (g.X₀ t)) =O[𝓝[upper] (t : ℂ)] (fun z => ‖z - t‖) :=
  Slit.isBigO_sub_trace (sin_X_analytic hX) (sin_X_limit g hX) t (sin_X_deriv_limit g hX t)

/-! ## The central slit -/

lemma slit_χ_left : g.χ (-(π / 2)) = -R := by
  have hw := (g.inactive _).mpr ⟨regular_neg_pi_div_two, realSlope_neg_pi_div_two.le⟩
  apply Complex.ofReal_injective
  rw [← g.trace, ofReal_neg R]
  simpa only [graphPoint, hw, ofReal_zero, zero_mul, add_zero] using Q_neg_pi_div_two

lemma slit_χ_right : g.χ (π / 2) = R := by
  have hw := (g.inactive _).mpr ⟨regular_pi_div_two, realSlope_pi_div_two.le⟩
  apply Complex.ofReal_injective
  rw [← g.trace]
  simpa only [graphPoint, hw, ofReal_zero, zero_mul, add_zero] using Q_pi_div_two

variable {g} (s : g.SlitData (-(π / 2)) 0 (π / 2) 0)

theorem Q_Z {q : ℂ} (hq : q ∈ Slit.target (-R) R) : Q atoms 1 (s.Z q) = q := by
  rw [← slit_χ_left g, ← slit_χ_right g] at hq
  have hs := s.solves q hq
  have hne : s.Z q ≠ ((0 : ℝ) : ℂ) :=
    sub_ne_zero.mp ((g.lensData s.arc s.pole).onePole.quotient.den_ne hs)
  exact ((g.lensData s.arc s.pole).onePole.value hne).symm.trans
    ((g.lensData s.arc s.pole).onePole.quotient.value hs)

theorem hasDerivAt_sin_Z {q : ℂ} (hq : q ∈ upper) :
    HasDerivAt (sin ∘ s.Z) (cos (s.Z q) - 1) q := by
  refine hasDerivAt_sin_inverse (s.analytic_upper q hq).differentiableAt
    (regular_nonreal atoms g.hn (s.neg_im_upper hq).ne) ?_
  filter_upwards [upper_open.mem_nhds hq] with z hz
  exact Q_Z s (Slit.mem_target.mpr (Or.inl (ne_of_gt hz)))

theorem sin_Z_analytic : AnalyticOnNhd ℂ (sin ∘ s.Z) upper :=
  fun q hq => Complex.analyticAt_sin.comp (s.analytic_upper q hq)

theorem sin_Z_limit (t : ℝ) :
    Tendsto (sin ∘ s.Z) (𝓝[upper] (t : ℂ)) (𝓝 (sin (s.Z₀ t))) :=
  (Complex.continuous_sin.tendsto _).comp (s.limit t)

theorem sin_Z_deriv_limit (t : ℝ) :
    Tendsto (deriv (sin ∘ s.Z)) (𝓝[upper] (t : ℂ)) (𝓝 (cos (s.Z₀ t) - 1)) :=
  sin_deriv_limit (fun _ hq => hasDerivAt_sin_Z s hq) (s.limit t)

theorem hasDerivAt_sin_Z₀ (t : ℝ) :
    HasDerivAt (sin ∘ s.Z₀) (cos (s.Z₀ t) - 1) t :=
  Slit.hasDerivAt_trace (sin_Z_analytic s) (sin_Z_limit s) t (sin_Z_deriv_limit s t)

theorem sin_Z_linear (t : ℝ) :
    (fun z => sin (s.Z z) - sin (s.Z₀ t)) =O[𝓝[upper] (t : ℂ)] (fun z => ‖z - t‖) :=
  Slit.isBigO_sub_trace (sin_Z_analytic s) (sin_Z_limit s) t (sin_Z_deriv_limit s t)

/-! ## Exterior real coordinates -/

variable {t x : ℝ}

private lemma real_phase (x : ℝ) :
    Q atoms 1 x = ((x + Real.cot (x / 2) : ℝ) : ℂ) := by
  rw [Q_eq, ofReal_add, ofReal_cot, ofReal_div, ofReal_ofNat]

private lemma exterior_solution (ht : t ∈ Average.outside (-R) R)
    (hx : x ∈ Icc (-(π / 2)) (π / 2)) (hne : x ≠ 0) (he : Q atoms 1 x = t) :
    s.Z t = (x : ℂ) := by
  have hq : (t : ℂ) ∈ Slit.target (g.χ (-(π / 2))) (g.χ (π / 2)) := by
    rw [slit_χ_left, slit_χ_right]
    exact Slit.mem_target.mpr (Or.inr ht)
  let d := g.lensData s.arc s.pole
  have hn : (x : ℂ) ≠ ((0 : ℝ) : ℂ) := ofReal_injective.ne hne
  symm
  apply (s.inverse _ hq).2
  refine ⟨d.real_mem hx, (div_eq_iff (show d.onePole.quotient.D x ≠ 0 from
    sub_ne_zero.mpr hn)).mp ?_⟩
  exact (d.onePole.value hn).trans he

/-- The right exterior branch is real and strictly inside the positive
half of the lens. -/
theorem Z_right (ht : R < t) :
    (s.Z t).im = 0 ∧ (s.Z t).re ∈ Ioo 0 (π / 2) ∧
      t = (s.Z t).re + Real.cot ((s.Z t).re / 2) := by
  have hq : (t : ℂ) ∈ Slit.target (-R) R := Slit.mem_target.mpr (Or.inr (Or.inr ht))
  have he := Q_Z s hq
  rw [← slit_χ_left g, ← slit_χ_right g] at hq
  have hi := s.im_real_outside t (Or.inr (show g.χ (π / 2) < t by rwa [slit_χ_right]))
  have hm : s.Z t ∈ lens g.w (-(π / 2)) (π / 2) := (s.solves _ hq).1
  let d := g.lensData s.arc s.pole
  have hx := d.open_of_positive hm.1 ((abs_nonneg _).trans_lt
    (d.strict_height hm (by rwa [he])))
  refine ⟨hi, ⟨?_, hx.2⟩, ?_⟩
  · by_contra! hn
    have hs := Real.sin_nonpos_of_nonpos_of_neg_pi_le hn (by linarith [hx.1, Real.pi_pos])
    have hr := congrArg Complex.re he
    rw [Q_re, ofReal_re, hi, Real.cosh_zero] at hr
    exact (R_pos.trans ht).not_ge (hr ▸ add_nonpos hn
      (div_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr (Real.cos_le_one _))))
  · have hz : ((s.Z t).re : ℂ) = s.Z t := Complex.ext rfl hi.symm
    apply ofReal_injective
    rw [← real_phase, hz, he]

/-- No other real root in the stated range can solve this equation. -/
theorem Z_right_unique (ht : R < t) (hx : x ∈ Ioo 0 (π / 2))
    (he : t = x + Real.cot (x / 2)) : s.Z t = (x : ℂ) :=
  exterior_solution s (Or.inr ht) ⟨(s.arc.left.trans hx.1).le, hx.2.le⟩ hx.1.ne'
    (by rw [real_phase, ← he])

theorem Z_neg_right (ht : R < t) : s.Z (-t : ℝ) = -s.Z t := by
  obtain ⟨hi, hx, -⟩ := Z_right s ht
  have hz : ((s.Z t).re : ℂ) = s.Z t := Complex.ext rfl hi.symm
  have hq := Q_Z s (q := (t : ℂ)) (Slit.mem_target.mpr (Or.inr (Or.inr ht)))
  have hc : -(s.Z t).re ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨(neg_lt_neg hx.2).le, ((neg_lt_zero.mpr hx.1).trans s.arc.right).le⟩
  have he := exterior_solution s (t := -t) (Or.inl (neg_lt_neg ht)) hc
    (neg_ne_zero.mpr hx.1.ne') (by rw [ofReal_neg, Q_neg, hz, hq, ofReal_neg])
  rwa [ofReal_neg (s.Z t).re, hz] at he

theorem Z_left (ht : t < -R) :
    (s.Z t).im = 0 ∧ (s.Z t).re ∈ Ioo (-(π / 2)) 0 ∧
      t = (s.Z t).re + Real.cot ((s.Z t).re / 2) := by
  have h := lt_neg.mp ht
  obtain ⟨hi, hx, -⟩ := Z_right s h
  have hn := Z_neg_right s h
  rw [neg_neg] at hn
  have him : (s.Z t).im = 0 := by rw [hn, neg_im, hi, neg_zero]
  refine ⟨him, ?_, ?_⟩
  · rw [hn, neg_re]
    exact ⟨neg_lt_neg hx.2, neg_lt_zero.mpr hx.1⟩
  · have hz : ((s.Z t).re : ℂ) = s.Z t := Complex.ext rfl him.symm
    apply ofReal_injective
    rw [← real_phase, hz, Q_Z s (Slit.mem_target.mpr (Or.inr (Or.inl ht)))]

end Krzyz.Profile
end
end

end SourceProfileGerms

/- Original module Krzyz.ProfileShape. -/
section SourceProfileShape

/-!
# Shape of the upper arc of the model

The height equation is `cos x = shape y` for positive heights. We
compare values by differentiating after clearing denominators, avoiding
an integral representation and any truncation of a power series.
-/

open Set Real

section
noncomputable section
namespace Krzyz.Profile

open Krzyz.Phase

/-- The right hand side of the model height equation, used only for `y > 0`. -/
def shape (y : ℝ) : ℝ := cosh y - sinh y / y

private lemma pos_of_deriv (f : ℝ → ℝ) (h0 : f 0 = 0) (hc : Continuous f)
    (hd : ∀ t, 0 < t → 0 < deriv f t) {y : ℝ} (hy : 0 < y) : 0 < f y := by
  have hm : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn
    rwa [interior_Ici]
  simpa only [h0] using hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy.le) hy

lemma sinh_lt_mul_cosh {y : ℝ} (hy : 0 < y) : sinh y < y * cosh y := by
  apply sub_pos.mp
  refine pos_of_deriv (fun t => t * cosh t - sinh t) (by simp) (by fun_prop) ?_ hy
  intro t ht
  rw [(((hasDerivAt_id' t).fun_mul (hasDerivAt_cosh t)).fun_sub (hasDerivAt_sinh t)).deriv]
  linarith [mul_pos ht (sinh_pos_iff.mpr ht)]

theorem shape_pos {y : ℝ} (hy : 0 < y) : 0 < shape y := by
  rw [shape, sub_pos, div_lt_iff₀ hy, mul_comm]
  exact sinh_lt_mul_cosh hy

lemma sinh_div_hasDerivAt {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => sinh t / t) ((cosh y * y - sinh y) / y ^ 2) y := by
  simpa only [mul_one] using (hasDerivAt_sinh y).fun_div (hasDerivAt_id' y) hy.ne'

theorem sinh_div_strictMonoOn : StrictMonoOn (fun y : ℝ => sinh y / y) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun y hy => (sinh_div_hasDerivAt hy).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro y hy
    rw [(sinh_div_hasDerivAt hy).deriv, mul_comm (cosh y)]
    exact div_pos (sub_pos.mpr (sinh_lt_mul_cosh hy)) (sq_pos_of_pos hy)

theorem shape_hasDerivAt {y : ℝ} (hy : 0 < y) :
    HasDerivAt shape (sinh y - (cosh y * y - sinh y) / y ^ 2) y :=
  (hasDerivAt_cosh y).fun_sub (sinh_div_hasDerivAt hy)

theorem shape_deriv_pos {y : ℝ} (hy : 0 < y) : 0 < deriv shape y := by
  rw [(shape_hasDerivAt hy).deriv, sub_pos, div_lt_iff₀ (sq_pos_of_pos hy)]
  suffices h : 0 < (y ^ 2 + 1) * sinh y - y * cosh y by linarith
  refine pos_of_deriv (fun t => (t ^ 2 + 1) * sinh t - t * cosh t)
    (by simp) (by fun_prop) ?_ hy
  intro t ht
  have h := (((((hasDerivAt_id' t).fun_pow 2).add_const 1).fun_mul
    (hasDerivAt_sinh t)).fun_sub ((hasDerivAt_id' t).fun_mul (hasDerivAt_cosh t)))
  rw [h.deriv]
  norm_num
  nlinarith [mul_pos ht (sinh_pos_iff.mpr ht), mul_pos (sq_pos_of_pos ht) (cosh_pos t)]

theorem shape_strictMonoOn : StrictMonoOn shape (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun _ hy => (shape_hasDerivAt hy).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun _ hy => shape_deriv_pos hy

/-! ## A bound for the derivative in the contour estimate -/

private lemma twice_cosh_sub_two_lt {y : ℝ} (hy : 0 < y) :
    2 * cosh y - 2 < y * sinh y := by
  apply sub_pos.mp
  refine pos_of_deriv (fun t => t * sinh t - (2 * cosh t - 2)) (by simp) (by fun_prop) ?_ hy
  intro t ht
  rw [(((hasDerivAt_id' t).fun_mul (hasDerivAt_sinh t)).fun_sub
    (((hasDerivAt_cosh t).const_mul 2).sub_const 2)).deriv]
  linarith [sinh_lt_mul_cosh ht]

/-- The error after clearing denominators is positive. Its first derivative
is bounded below by the preceding inequality. -/
theorem sinh_div_lt {y : ℝ} (hy : 0 < y) : sinh y / y < 1 + shape y / 2 := by
  have he : 0 < y * (cosh y + 2) - 3 * sinh y := by
    refine pos_of_deriv (fun t => t * (cosh t + 2) - 3 * sinh t) (by simp) (by fun_prop) ?_ hy
    intro t ht
    rw [(((hasDerivAt_id' t).fun_mul ((hasDerivAt_cosh t).add_const 2)).fun_sub
      ((hasDerivAt_sinh t).const_mul 3)).deriv]
    linarith [twice_cosh_sub_two_lt ht]
  unfold shape
  field_simp
  linarith

theorem sinh_div_le {y : ℝ} (hy : 0 < y) : sinh y / y ≤ 1 + shape y / 2 :=
  (sinh_div_lt hy).le

theorem cosh_lt_of_shape {x y : ℝ} (hy : 0 < y) (hx : cos x = shape y) :
    cosh y < 1 + 3 * cos x / 2 := by
  have hs := sinh_div_lt hy
  unfold shape at hs hx
  linarith

/-- Both the upper and lower arc satisfy the same bound. For a real
preimage we can use `cosh 0 = 1` directly. -/
theorem cosh_lt_of_Q_real {z : ℂ} (hq : (Q atoms 1 z).im = 0) :
    cosh z.im < 5 / 2 := by
  have hu {w : ℂ} (hw : 0 < w.im) (he : (Q atoms 1 w).im = 0) : cosh w.im < 5 / 2 := by
    have hc := cosh_lt_of_shape hw (boundary_coords hw he).1
    linarith [cos_le_one w.re]
  rcases lt_trichotomy z.im 0 with hn | he | hp
  · simpa using hu (w := -z) (by simpa) (by simp [Q_neg, hq])
  · rw [he, cosh_zero]
    norm_num
  · exact hu hp hq

/-- The right hand side of `p' = Re cos X − 1` is bounded above by
`3 / 2` everywhere on the real trace, including its endpoints. -/
theorem p_slope_lt {z : ℂ} (hq : (Q atoms 1 z).im = 0) :
    (Complex.cos z).re - 1 < 3 / 2 := by
  rw [cos_re]
  have hl := mul_le_of_le_one_left (cosh_pos z.im).le (cos_le_one z.re)
  linarith [cosh_lt_of_Q_real hq]

theorem p_slope_le {z : ℂ} (hq : (Q atoms 1 z).im = 0) :
    (Complex.cos z).re - 1 ≤ 3 / 2 :=
  (p_slope_lt hq).le

open Filter Topology in
theorem hasDerivAt_re_sin_inverse {X : ℂ → ℂ} {q : ℝ}
    (hX : DifferentiableAt ℂ X q) (hz : RegularAt atoms 1 (X q))
    (hinv : Q atoms 1 ∘ X =ᶠ[𝓝 (q : ℂ)] id) :
    HasDerivAt (fun t : ℝ => (Complex.sin (X t)).re) ((Complex.cos (X q)).re - 1) q := by
  simpa only [Function.comp_apply, Complex.sub_re, Complex.one_re] using
    (hasDerivAt_sin_inverse hX hz hinv).real_of_complex

open Filter Topology in
theorem deriv_re_sin_le {X : ℂ → ℂ} {q : ℝ}
    (hX : DifferentiableAt ℂ X q) (hz : RegularAt atoms 1 (X q))
    (hinv : Q atoms 1 ∘ X =ᶠ[𝓝 (q : ℂ)] id) :
    deriv (fun t : ℝ => (Complex.sin (X t)).re) q ≤ 3 / 2 := by
  rw [(hasDerivAt_re_sin_inverse hX hz hinv).deriv]
  have hq : Q atoms 1 (X q) = q := hinv.self_of_nhds
  exact p_slope_le (by rw [hq, Complex.ofReal_im])

/-! ## Comparing two points on the right half of the model arc -/

/-- The first point may lie above the origin and the second may be the
right endpoint at height zero. -/
theorem arc_order {z w : ℂ} (hx : 0 ≤ z.re) (hxw : w.re ≤ π / 2) (h : z.re < w.re)
    (hy : 0 < z.im) (hyw : 0 ≤ w.im) (hz : (Q atoms 1 z).im = 0)
    (hw : (Q atoms 1 w).im = 0) :
    w.im < z.im ∧ (Complex.sin w).im < (Complex.sin z).im ∧
      (Complex.cos w).re < (Complex.cos z).re := by
  have hc : cos w.re < cos z.re :=
    cos_lt_cos_of_nonneg_of_le_pi hx (by linarith [pi_pos]) h
  have hcz : 0 < cos z.re := (boundary_coords hy hz).1.symm ▸ shape_pos hy
  have hcw : 0 ≤ cos w.re := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hxw⟩
  have hd : w.im < z.im := by
    rcases hyw.eq_or_lt with he | hp
    · rwa [← he]
    · have he : shape w.im < shape z.im := by
        rw [shape, shape, ← (boundary_coords hp hw).1, ← (boundary_coords hy hz).1]
        exact hc
      exact (shape_strictMonoOn.lt_iff_lt hp hy).mp he
  refine ⟨hd, ?_, ?_⟩
  · rw [sin_im, sin_im]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc.le (sinh_nonneg_iff.mpr hyw))
      (mul_lt_mul_of_pos_left (sinh_strictMono hd) hcz)
  · rw [cos_re, cos_re]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (cosh_strictMonoOn hyw hy.le hd).le hcw)
      (mul_lt_mul_of_pos_right hc (cosh_pos z.im))

/-- The normalized quantities `ψ` and `A_*` of §4 move in opposite
directions along this half of the arc. -/
theorem arc_profile_order {z w : ℂ} (hx : 0 ≤ z.re) (hxw : w.re ≤ π / 2) (h : z.re < w.re)
    (hy : 0 < z.im) (hyw : 0 ≤ w.im) (hz : (Q atoms 1 z).im = 0)
    (hw : (Q atoms 1 w).im = 0) :
    (Complex.sin w).im / exp 1 < (Complex.sin z).im / exp 1 ∧
      (1 - (Complex.cos z).re) / exp 1 < (1 - (Complex.cos w).re) / exp 1 := by
  obtain ⟨_, hs, hc⟩ := arc_order hx hxw h hy hyw hz hw
  exact ⟨div_lt_div_of_pos_right hs (exp_pos _),
    div_lt_div_of_pos_right (sub_lt_sub_left hc _) (exp_pos _)⟩

end Krzyz.Profile
end
end

end SourceProfileShape

/- Original module Krzyz.ProfileOrder. -/
section SourceProfileOrder

section
noncomputable section

open Set Complex
open scoped Real ComplexConjugate

namespace Krzyz.Profile

open Krzyz.Phase

/-- The normalized sine height on the real boundary parameter. -/
def ψ (g : Graph atoms 1) (t : ℝ) : ℝ :=
  (Complex.sin (g.X₀ t)).im / Real.exp 1

private lemma graphPoint_im (w : ℝ → ℝ) (x : ℝ) :
    (graphPoint w x).im = w x := by simp [graphPoint]

private lemma graphPoint_re (w : ℝ → ℝ) (x : ℝ) :
    (graphPoint w x).re = x := by simp [graphPoint]

private lemma graph_w_pos_iff_cos_pos (g : Graph atoms 1) (x : ℝ) :
    0 < g.w x ↔ 0 < Real.cos x := by
  exact (g.active x).trans (active_iff x)

private lemma graph_w_zero_of_cos_nonpos (g : Graph atoms 1) (x : ℝ)
    (hcos : ¬ 0 < Real.cos x) : g.w x = 0 := by
  apply le_antisymm
  · exact not_lt.mp (by rwa [graph_w_pos_iff_cos_pos])
  · exact g.nonneg x

private lemma graph_boundary_shape (g : Graph atoms 1) (x : ℝ)
    (hw : 0 < g.w x) : Real.cos x = Profile.shape (g.w x) := by
  have hq : (Q atoms 1 (graphPoint g.w x)).im = 0 := g.real x
  have hy : 0 < (graphPoint g.w x).im := by rw [graphPoint_im]; exact hw
  simpa [Profile.shape, graphPoint_re, graphPoint_im] using
    (Profile.boundary_coords hy hq).1

/-- The model height graph is even. -/
theorem graph_w_even (g : Graph atoms 1) (x : ℝ) : g.w (-x) = g.w x := by
  by_cases hcos : 0 < Real.cos x
  · have hwx : 0 < g.w x := (graph_w_pos_iff_cos_pos g x).mpr hcos
    have hwn : 0 < g.w (-x) := by
      rw [graph_w_pos_iff_cos_pos, Real.cos_neg]
      exact hcos
    have hxshape := graph_boundary_shape g x hwx
    have hnshape := graph_boundary_shape g (-x) hwn
    have heq : Profile.shape (g.w (-x)) = Profile.shape (g.w x) := by
      calc
        Profile.shape (g.w (-x)) = Real.cos (-x) := hnshape.symm
        _ = Real.cos x := by simp
        _ = Profile.shape (g.w x) := hxshape
    rcases lt_trichotomy (g.w (-x)) (g.w x) with hlt | he | hgt
    · have hs := Profile.shape_strictMonoOn (by simpa using hwn) (by simpa using hwx) hlt
      linarith [heq]
    · exact he
    · have hs := Profile.shape_strictMonoOn (by simpa using hwx) (by simpa using hwn) hgt
      linarith [heq]
  · have hcos' : ¬ 0 < Real.cos (-x) := by simpa [Real.cos_neg] using hcos
    rw [graph_w_zero_of_cos_nonpos g x hcos, graph_w_zero_of_cos_nonpos g (-x) hcos']

private lemma Q_conj (z : ℂ) : Q atoms 1 (conj z) = conj (Q atoms 1 z) := by
  rw [Q_eq, Q_eq]
  rw [← Complex.star_def]
  have hcot : cot (star z / 2) = star (cot (z / 2)) := by
    have harg : star (z / 2) = star z / 2 := by
      change (starRingEnd ℂ) (z / 2) = (starRingEnd ℂ) z / 2
      rw [map_div₀]
      simp only [starRingEnd_apply, star_ofNat]
    calc
      cot (star z / 2) = cot (star (z / 2)) := congrArg cot harg.symm
      _ = star (cot (z / 2)) := cot_conj _
  rw [star_add, hcot]

private lemma graphPoint_reflect (g : Graph atoms 1) (x : ℝ) :
    graphPoint g.w (-x) = -conj (graphPoint g.w x) := by
  apply Complex.ext <;> simp [graphPoint, graph_w_even]

/-- The graph coordinate is odd. -/
theorem chi_odd (g : Graph atoms 1) (x : ℝ) : g.χ (-x) = -g.χ x := by
  have htrace := g.trace x
  have htrace' := g.trace (-x)
  have hQ : Q atoms 1 (graphPoint g.w (-x)) =
      -conj (Q atoms 1 (graphPoint g.w x)) := by
    rw [graphPoint_reflect, Q_neg, Q_conj]
  have hre := congrArg Complex.re htrace'
  rw [hQ] at hre
  simp only [neg_re, conj_re] at hre
  have hxre := congrArg Complex.re htrace
  have hre' : -(Q atoms 1 (graphPoint g.w x)).re = g.χ (-x) := by simpa using hre
  have hxre' : (Q atoms 1 (graphPoint g.w x)).re = g.χ x := by simpa using hxre
  linarith

theorem chi_pos_endpoint (g : Graph atoms 1) : g.χ (π / 2) = R := by
  have hw : g.w (π / 2) = 0 :=
    graph_w_zero_of_cos_nonpos g _ (by simp)
  have hp : graphPoint g.w (π / 2) = ((π / 2 : ℝ) : ℂ) := by
    simp [graphPoint, hw]
  have hq : Q atoms 1 (graphPoint g.w (π / 2)) = R := by
    rw [hp]
    exact Q_pi_div_two
  have ht := congrArg Complex.re (g.trace (π / 2))
  rw [hq] at ht
  exact ht.symm

theorem chi_neg_endpoint (g : Graph atoms 1) : g.χ (-(π / 2)) = -R := by
  calc
    g.χ (-(π / 2)) = -g.χ (π / 2) := chi_odd g _
    _ = -R := by rw [chi_pos_endpoint]

theorem chi_pi (g : Graph atoms 1) : g.χ π = π := by
  have hw : g.w π = 0 := graph_w_zero_of_cos_nonpos g π (by simp)
  have hp : graphPoint g.w π = (π : ℂ) := by simp [graphPoint, hw]
  have hcot : cot ((π : ℂ) / 2) = 0 := by
    have hcos : cos ((π : ℂ) / 2) = 0 := by
      rw [show (π : ℂ) / 2 = ((π / 2 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_cos, Real.cos_pi_div_two]
      simp
    have hsin : sin ((π : ℂ) / 2) = 1 := by
      rw [show (π : ℂ) / 2 = ((π / 2 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_sin, Real.sin_pi_div_two]
      norm_num
    rw [cot, hcos, hsin]
    simp
  have hq : Q atoms 1 (graphPoint g.w π) = (π : ℂ) := by
    rw [hp, Q_eq, hcot]
    simp
  have ht := congrArg Complex.re (g.trace π)
  rw [hq] at ht
  exact ht.symm

private lemma chi_central_mem_iff (g : Graph atoms 1) (x : ℝ) :
    x ∈ Ioo (-(π / 2)) (π / 2) ↔ g.χ x ∈ Ioo (-R) R := by
  constructor
  · intro hx
    constructor
    · have h := g.χ.strictMono hx.1
      rw [chi_neg_endpoint] at h
      exact h
    · have h := g.χ.strictMono hx.2
      rw [chi_pos_endpoint] at h
      exact h
  · intro hx
    rcases hx with ⟨hlo, hhi⟩
    constructor
    · by_contra h
      have hle : x ≤ -(π / 2) := le_of_not_gt h
      have hm := g.χ.monotone hle
      rw [chi_neg_endpoint] at hm
      linarith
    · by_contra h
      have hle : π / 2 ≤ x := le_of_not_gt h
      have hm := g.χ.monotone hle
      rw [chi_pos_endpoint] at hm
      linarith

private lemma chi_sub_period (g : Graph atoms 1) (x : ℝ) (k : ℤ) :
    g.χ (x - k * (2 * π)) = g.χ x - k * (2 * π) := by
  have hper : Function.Periodic (fun t : ℝ => g.χ t - t) (2 * π) := by
    intro t
    have h := g.translate t
    simpa [period] using congrArg (fun y : ℝ => y - (t + 2 * π)) h
  have h := hper.int_mul (-k) x
  have heq : x + (-k : ℤ) * (2 * π) = x - k * (2 * π) := by
    push_cast
    ring
  rw [heq] at h
  linarith

theorem w_positive_iff_translated_interval (g : Graph atoms 1) (x : ℝ) :
    0 < g.w x ↔ ∃ k : ℤ, g.χ x - k * (2 * π) ∈ Ioo (-R) R := by
  have hactive : 0 < g.w x ↔
      ∃ k : ℤ, x - k * (2 * π) ∈ Ioo (-(π / 2)) (π / 2) :=
    (g.active x).trans (active_iff_translate x)
  constructor
  · intro hw
    obtain ⟨k, hk⟩ := hactive.mp hw
    refine ⟨k, ?_⟩
    have hm := (chi_central_mem_iff g (x - k * (2 * π))).mp hk
    rw [chi_sub_period] at hm
    exact hm
  · rintro ⟨k, hk⟩
    apply hactive.mpr
    refine ⟨k, ?_⟩
    apply (chi_central_mem_iff g (x - k * (2 * π))).mpr
    simpa [chi_sub_period] using hk

private lemma chi_symm_odd (g : Graph atoms 1) (t : ℝ) :
    g.χ.symm (-t) = -g.χ.symm t := by
  apply g.χ.injective
  calc
    g.χ (g.χ.symm (-t)) = -t := g.χ.apply_symm_apply _
    _ = g.χ (-g.χ.symm t) := by rw [chi_odd, g.χ.apply_symm_apply]

theorem X₀_odd (g : Graph atoms 1) (t : ℝ) :
    g.X₀ (-t) = -conj (g.X₀ t) := by
  simp only [Graph.X₀, chi_symm_odd]
  exact graphPoint_reflect g _

private lemma chi_symm_translate (g : Graph atoms 1) (t : ℝ) :
    g.χ.symm (t + 2 * π) = g.χ.symm t + 2 * π := by
  apply g.χ.injective
  have htr := g.translate (g.χ.symm t)
  have htr' : g.χ (g.χ.symm t + 2 * π) =
      g.χ (g.χ.symm t) + 2 * π := by simpa [period] using htr
  rw [g.χ.apply_symm_apply, htr']
  simp

theorem X₀_translate (g : Graph atoms 1) (t : ℝ) :
    g.X₀ (t + 2 * π) = g.X₀ t + (2 * π : ℂ) := by
  calc
    g.X₀ (t + 2 * π) = graphPoint g.w (g.χ.symm t + period 1) := by
      simp [Graph.X₀, chi_symm_translate, period]
    _ = graphPoint g.w (g.χ.symm t) + (period 1 : ℂ) :=
      graphPoint_periodic g.w 1 g.per _
    _ = g.X₀ t + (2 * π : ℂ) := by simp [Graph.X₀, period]

theorem X₀_im_pos_iff (g : Graph atoms 1) (t : ℝ) :
    0 < (g.X₀ t).im ↔ ∃ k : ℤ, t - k * (2 * π) ∈ Ioo (-R) R := by
  have him : (g.X₀ t).im = g.w (g.χ.symm t) := by simp [Graph.X₀, graphPoint]
  rw [him, w_positive_iff_translated_interval]
  simp only [g.χ.apply_symm_apply]

private lemma ψ_formula (g : Graph atoms 1) (t : ℝ) :
    ψ g t = Real.cos (g.χ.symm t) * Real.sinh (g.w (g.χ.symm t)) / Real.exp 1 := by
  simp [ψ, Graph.X₀, graphPoint, Profile.sin_im]

private lemma ψ_pos_iff_X₀_im_pos (g : Graph atoms 1) (t : ℝ) :
    0 < ψ g t ↔ 0 < (g.X₀ t).im := by
  have him : (g.X₀ t).im = g.w (g.χ.symm t) := by simp [Graph.X₀, graphPoint]
  rw [him]
  constructor
  · intro hψ
    by_contra hnot
    have hz : g.w (g.χ.symm t) = 0 := by
      apply le_antisymm (not_lt.mp hnot) (g.nonneg _)
    rw [ψ_formula, hz] at hψ
    norm_num at hψ
  · intro hw
    rw [ψ_formula]
    have hc := (graph_w_pos_iff_cos_pos g (g.χ.symm t)).mp hw
    exact div_pos (mul_pos hc (Real.sinh_pos_iff.mpr hw)) (Real.exp_pos _)

theorem ψ_pos_iff_translated_interval (g : Graph atoms 1) (t : ℝ) :
    0 < ψ g t ↔ ∃ k : ℤ, t - k * (2 * π) ∈ Ioo (-R) R :=
  (ψ_pos_iff_X₀_im_pos g t).trans (X₀_im_pos_iff g t)

theorem ψ_nonneg (g : Graph atoms 1) (t : ℝ) : 0 ≤ ψ g t := by
  by_cases hw : 0 < (g.X₀ t).im
  · exact (ψ_pos_iff_X₀_im_pos g t).mpr hw |>.le
  · have hz : g.w (g.χ.symm t) = 0 := by
      have him : (g.X₀ t).im = g.w (g.χ.symm t) := by simp [Graph.X₀, graphPoint]
      rw [him] at hw
      exact le_antisymm (not_lt.mp hw) (g.nonneg _)
    rw [ψ_formula, hz]
    simp

theorem ψ_even (g : Graph atoms 1) (t : ℝ) : ψ g (-t) = ψ g t := by
  unfold ψ
  rw [X₀_odd]
  simp [Complex.sin_neg, Complex.sin_conj]

theorem ψ_continuous (g : Graph atoms 1) : Continuous (ψ g) := by
  unfold ψ
  exact (Complex.continuous_im.comp
    (Complex.continuous_sin.comp g.X₀_continuous)).div_const (Real.exp 1)

theorem ψ_periodic (g : Graph atoms 1) (t : ℝ) : ψ g (t + 2 * π) = ψ g t := by
  unfold ψ
  rw [X₀_translate, Complex.sin_add_two_pi]

theorem central_arc (g : Graph atoms 1) :
    Arc atoms 1 g.w (-(π / 2)) 0 (π / 2) := by
  refine ⟨by have := Real.pi_pos; linarith, by have := Real.pi_pos; linarith,
    pole_zero, ?_, ?_, ?_, ?_⟩
  · exact graph_w_zero_of_cos_nonpos g _ (by simp)
  · exact graph_w_zero_of_cos_nonpos g _ (by simp)
  · intro x hx
    exact (g.active x).mpr (active_central hx)
  · intro x hx hnot
    by_contra hne
    exact hnot ((regular_central_iff hx).mpr hne)

end Krzyz.Profile
end
end

end SourceProfileOrder

/- Original module Krzyz.AbelData. -/
section SourceAbelData

/-!
# Notation for the contour proof of the Abel estimate

The factor b + 4 normalizes the vertical ray through b. The square
root is the principal branch, approached from below in the variable
b - z. The point values at the singular endpoints do not affect the
integrals.
-/

open Set MeasureTheory Real
open Krzyz.Profile (R)
section
noncomputable section
namespace Krzyz.Abel

def k (b t : ℝ) : ℝ := (b + 4) / ((t + 4) * Real.sqrt (b - t))

def kernel (b : ℝ) (z : ℂ) : ℂ :=
  ((b : ℂ) + 4) / ((z + 4) * (((b : ℂ) - z) ^ (1 / 2 : ℂ)))

def J (s p : ℝ → ℝ) (b : ℝ) : ℝ := ∫ t in R..b, (s t - p t) * k b t

def F (b : ℝ) : ℝ := ∫ t in π..b, 2 / t * k b t

def C : ℝ := Real.cosh 1

def majorant (y : ℝ) : ℝ :=
  C * Real.exp (-y) + (Real.exp 1 - 1 - C) * Real.exp (-2*y)

def ray (V : ℂ → ℂ) (b x : ℝ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), V ((x : ℂ) + y * Complex.I) *
    kernel b ((x : ℂ) + y * Complex.I) * Complex.I

/-- The three estimates in (3), including the boundary. -/
structure Bounds (V : ℂ → ℂ) : Prop where
  norm : ∀ x y : ℝ, 0 ≤ y → ‖V ((x : ℂ) + y * Complex.I)‖ ≤ majorant y
  re : ∀ y : ℝ, 0 ≤ y → (V ((π : ℂ) + y * Complex.I)).re = 0
  im : ∀ y : ℝ, 0 ≤ y → C * exp (-y) ≤ (V ((π : ℂ) + y * Complex.I)).im

end Krzyz.Abel
end
end

end SourceAbelData

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Conjectures.ArxivProblems.KrzyzCoefficients.Part22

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

/- Original module Krzyz.ProfileInverse. -/
section SourceProfileInverse

section
noncomputable section

open Set Complex
open scoped Real

namespace Krzyz.Profile

open Krzyz.Phase
open Krzyz.Slit (upper)

/-- The graph boundary trace is the boundary value of an Abel model inverse. -/
theorem exists_model_inverse (g : Graph atoms 1) :
    ∃ X : ℂ → ℂ, Abel.ModelInverse X ∧ ∀ t : ℝ, X t = g.X₀ t := by
  obtain ⟨X, hX⟩ := primary atoms g.hn
  let Y : ℂ → ℂ := Slit.extend X g.X₀
  have hY : Abel.ModelInverse Y := by
    refine ⟨g.extended_primary hX, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Slit.continuousOn_extend hX.1.continuousOn (g.X₀_approach hX)
    · intro q hq
      by_cases hpos : 0 < q.im
      · have hmem : q ∈ upper := by simpa [upper] using hpos
        change 0 ≤ (Slit.extend X g.X₀ q).im
        rw [Slit.extend_of_mem X g.X₀ hmem]
        exact ((hX.2 q hmem).1).le
      · have hzero : q.im = 0 := le_antisymm (le_of_not_gt hpos) hq
        have hreal : q = (q.re : ℂ) := Complex.ext rfl hzero
        change 0 ≤ (Slit.extend X g.X₀ q).im
        rw [hreal, Slit.extend_ofReal]
        simpa [Graph.X₀, graphPoint] using (g.nonneg (g.χ.symm q.re))
    · intro q hq
      by_cases hpos : 0 < q.im
      · have hmem : q ∈ upper := by simpa [upper] using hpos
        change Q atoms 1 (Slit.extend X g.X₀ q) = q
        rw [Slit.extend_of_mem X g.X₀ hmem]
        exact (hX.2 q hmem).2.1
      · have hzero : q.im = 0 := le_antisymm (le_of_not_gt hpos) hq
        have hreal : q = (q.re : ℂ) := Complex.ext rfl hzero
        change Q atoms 1 (Slit.extend X g.X₀ q) = q
        rw [hreal, Slit.extend_ofReal]
        exact g.X₀_value q.re
    · intro q hq
      by_cases hpos : 0 < q.im
      · have hmem : q ∈ upper := by simpa [upper] using hpos
        change RegularAt atoms 1 (Slit.extend X g.X₀ q)
        rw [Slit.extend_of_mem X g.X₀ hmem]
        have hXupper : 0 < (X q).im := by
          simpa [upper] using (hX.2 q hmem).1
        apply regular_nonreal atoms g.hn
        exact ne_of_gt hXupper
      · have hzero : q.im = 0 := le_antisymm (le_of_not_gt hpos) hq
        have hreal : q = (q.re : ℂ) := Complex.ext rfl hzero
        change RegularAt atoms 1 (Slit.extend X g.X₀ q)
        rw [hreal, Slit.extend_ofReal]
        exact g.X₀_regular q.re
    · have hsymm : g.χ.symm π = π := by
        apply g.χ.injective
        rw [g.χ.apply_symm_apply, chi_pi]
      have hreg : RegularAt atoms 1 π :=
        (Profile.regular_real_iff π).mpr (by norm_num [Real.cos_pi])
      have hslope : realSlope atoms 1 π ≤ 0 := by
        have hneg : realSlope atoms 1 π < 0 :=
          (Profile.realSlope_neg_iff hreg).mpr (by simp)
        exact hneg.le
      have hw : g.w π = 0 := (g.inactive π).mpr ⟨hreg, hslope⟩
      change Slit.extend X g.X₀ (π : ℂ) = (π : ℂ)
      rw [Slit.extend_ofReal]
      simp [Graph.X₀, hsymm, graphPoint, hw]
    · intro t ht
      have hzero : g.χ 0 = 0 := by
        have h : g.χ 0 = -g.χ 0 := by simpa using chi_odd g 0
        linarith
      have hleft : 0 ≤ g.χ.symm t := by
        have harg : g.χ 0 ≤ t := by simpa [hzero] using ht.1
        have h := g.χ.symm.monotone harg
        simpa using h
      have hright : g.χ.symm t ≤ π := by
        have harg : t ≤ g.χ π := by simpa [chi_pi] using ht.2
        have h := g.χ.symm.monotone harg
        simpa using h
      change (Slit.extend X g.X₀ t).re ∈ Icc 0 π
      simpa [Slit.extend_ofReal, Graph.X₀, graphPoint] using
        (show g.χ.symm t ∈ Icc 0 π from ⟨hleft, hright⟩)
  exact ⟨Y, hY, fun t => by simp [Y, Slit.extend_ofReal]⟩

/-- On [R, π], the first half of the gap to the right of the central model
interval, the inverse trace is real and satisfies the cotangent equation. -/
theorem X₀_gap (g : Graph atoms 1) {t : ℝ} (ht : t ∈ Icc R π) :
    (g.X₀ t).im = 0 ∧
      (g.X₀ t).re ∈ Icc (π / 2) π ∧
      t = (g.X₀ t).re + Real.cot ((g.X₀ t).re / 2) := by
  have hχ : π / 2 ≤ g.χ.symm t ∧ g.χ.symm t ≤ π := by
    constructor
    · have harg : g.χ (π / 2) ≤ t := by
        simpa [chi_pos_endpoint] using ht.1
      have h := g.χ.symm.monotone harg
      simpa using h
    · have harg : t ≤ g.χ π := by
        simpa [chi_pi] using ht.2
      have h := g.χ.symm.monotone harg
      simpa using h
  have hcos : Real.cos (g.χ.symm t) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hχ.1 (by linarith [hχ.2])
  have hreg : RegularAt atoms 1 (g.χ.symm t) := by
    apply (Profile.regular_real_iff _).mpr
    intro heq
    rw [heq] at hcos
    norm_num at hcos
  have hslope : realSlope atoms 1 (g.χ.symm t) ≤ 0 := by
    by_contra h
    have hpos : 0 < realSlope atoms 1 (g.χ.symm t) := lt_of_not_ge h
    have hcpos := (Profile.realSlope_pos_iff hreg).mp hpos
    linarith
  have hw : g.w (g.χ.symm t) = 0 :=
    (g.inactive (g.χ.symm t)).mpr ⟨hreg, hslope⟩
  have him : (g.X₀ t).im = 0 := by simpa [Graph.X₀_im] using hw
  have hre : (g.X₀ t).re ∈ Icc (π / 2) π := by
    simpa [Graph.X₀, graphPoint] using hχ
  have hreal : g.X₀ t = (g.χ.symm t : ℂ) := Graph.X₀_real g him
  have hval := g.X₀_value t
  rw [hreal, Profile.Q_eq] at hval
  have hrealval := congrArg Complex.re hval
  have harg : (g.χ.symm t : ℂ) / 2 = ((g.χ.symm t / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, ← ofReal_cot] at hrealval
  have hfinal : (g.χ.symm t) + Real.cot (g.χ.symm t / 2) = t := by
    simpa only [add_re, ofReal_re] using hrealval
  refine ⟨him, hre, ?_⟩
  simpa [Graph.X₀, graphPoint] using hfinal.symm

end Krzyz.Profile
end
end

end SourceProfileInverse

/- Original module Krzyz.AverageDensity. -/
section SourceAverageDensity

/-!
# Bounds on the interval density of §5

The logarithmic derivative of the density is the difference between
the logarithmic derivatives of the numerator and of the distance from t.
It is bounded, uniformly for exterior t, by half the sum of the reciprocal
distances to the two ends.
-/

open Set Filter Topology MeasureTheory
section
noncomputable section
namespace Krzyz.Average.Regularity

variable {l r x y t : ℝ}

lemma weight_pos (hx : x ∈ Ioo l r) : 0 < W l r x :=
  Real.sqrt_pos.2 (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))

lemma exterior_pos (hlr : l < r) (ht : t ∈ outside l r) : 0 < S l r t := by
  apply Real.sqrt_pos.2
  rcases ht with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (lt_trans h hlr))
  · exact mul_pos (sub_pos.mpr (lt_trans hlr h)) (sub_pos.mpr h)

lemma separated (hx : x ∈ Ioo l r) (ht : t ∈ outside l r) : x - t ≠ 0 := by
  rcases ht with h | h
  · exact (sub_pos.mpr (lt_trans h hx.1)).ne'
  · exact (sub_neg.mpr (lt_trans hx.2 h)).ne

lemma positive (hx : x ∈ Ioo l r) (ht : t ∈ outside l r) : 0 < density l r x t :=
  div_pos (weight_pos hx) (mul_pos (mul_pos Real.pi_pos (abs_pos.mpr (separated hx ht)))
    (exterior_pos (lt_trans hx.1 hx.2) ht))

lemma ae_exterior : ∀ᵐ t ∂volume.restrict (outside l r), t ∈ outside l r :=
  ae_restrict_mem (measurableSet_Iio.union measurableSet_Ioi)

lemma integrable_of_mass (hm : ∫ t in outside l r, density l r x t = 1) :
    Integrable (density l r x) (volume.restrict (outside l r)) := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans hm)

lemma integrable_mul {F : ℝ → ℝ} {M : ℝ}
    (hm : ∫ t in outside l r, density l r x t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M) :
    Integrable (fun t => density l r x t * F t) (volume.restrict (outside l r)) :=
  (integrable_of_mass hm).mul_bdd (c := M) hF.aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hB t)

/-- Comparing at two interior points only requires controlling the
ratio of their distances from the exterior point. -/
lemma compare_density (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) (ht : t ∈ outside l r)
    {C : ℝ} (hc : |y - t| ≤ C * |x - t|) :
    density l r x t ≤ (W l r x * C / W l r y) * density l r y t := by
  have hπ := Real.pi_pos
  have hs := exterior_pos (lt_trans hx.1 hx.2) ht
  have hxt := abs_pos.mpr (separated hx ht)
  have hyt := abs_pos.mpr (separated hy ht)
  have hwx := weight_pos hx
  have hwy := weight_pos hy
  unfold density
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hc hwx.le]

/-- Position-dependent logarithmic derivative bound. -/
def speed (l r x : ℝ) := (1 / (x - l) + 1 / (r - x)) / 2

/-- Logarithmic derivative of the numerator. -/
def drift (l r x : ℝ) := (1 / (x - l) - 1 / (r - x)) / 2

/-- Logarithmic derivative of the density. -/
def rate (l r x t : ℝ) := drift l r x + 1 / (t - x)

lemma speed_pos (hx : x ∈ Ioo l r) : 0 < speed l r x :=
  half_pos (add_pos (one_div_pos.mpr (sub_pos.mpr hx.1)) (one_div_pos.mpr (sub_pos.mpr hx.2)))

lemma abs_rate_le (hx : x ∈ Ioo l r) (ht : t ∈ outside l r) :
    |rate l r x t| ≤ speed l r x := by
  have ha : 0 < x - l := sub_pos.mpr hx.1
  have hb : 0 < r - x := sub_pos.mpr hx.2
  have h : -(1 / (x - l)) ≤ 1 / (t - x) ∧ 1 / (t - x) ≤ 1 / (r - x) := by
    rcases ht with h | h
    · have hc : x - l ≤ x - t := sub_le_sub_left (le_of_lt h) _
      rw [show t - x = -(x - t) by ring, div_neg]
      exact ⟨neg_le_neg (one_div_le_one_div_of_le ha hc),
        le_trans (neg_nonpos.mpr (one_div_pos.mpr (ha.trans_le hc)).le) (one_div_pos.mpr hb).le⟩
    · have hc : r - x ≤ t - x := sub_le_sub_right (le_of_lt h) _
      exact ⟨le_trans (neg_nonpos.mpr (one_div_pos.mpr ha).le)
        (one_div_pos.mpr (hb.trans_le hc)).le, one_div_le_one_div_of_le hb hc⟩
  unfold rate drift speed
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

lemma weight_derivative (hx : x ∈ Ioo l r) :
    HasDerivAt (W l r) (W l r x * drift l r x) x := by
  have ha := sub_pos.mpr hx.1
  have hb := sub_pos.mpr hx.2
  have d := (((hasDerivAt_id' x).sub_const l).mul
    ((hasDerivAt_id' x).const_sub r)).sqrt (mul_pos ha hb).ne'
  have hw := weight_pos hx
  have hw2 : W l r x ^ 2 = (x - l) * (r - x) := Real.sq_sqrt (mul_pos ha hb).le
  convert! d using 1
  change W l r x * drift l r x = (1 * (r - x) + (x - l) * -1) / (2 * W l r x)
  unfold drift
  field_simp
  rw [hw2]
  ring

private lemma abs_derivative (hne : x - t ≠ 0) :
    HasDerivAt (fun y => |y - t|) (|x - t| / (x - t)) x := by
  rcases lt_or_gt_of_ne hne with h | h
  · have d := (hasDerivAt_abs_neg h).comp x ((hasDerivAt_id' x).sub_const t)
    simpa only [Function.comp_def, abs_of_neg h, neg_div, div_self hne, mul_one] using d
  · have d := (hasDerivAt_abs_pos h).comp x ((hasDerivAt_id' x).sub_const t)
    simpa [Function.comp_def, abs_of_pos h, hne] using d

lemma density_derivative (hx : x ∈ Ioo l r) (ht : t ∈ outside l r) :
    HasDerivAt (fun y => density l r y t) (density l r x t * rate l r x t) x := by
  have hne := separated hx ht
  let D (y : ℝ) := Real.pi * |y - t| * S l r t
  have hd : D x ≠ 0 := (mul_pos (mul_pos Real.pi_pos (abs_pos.mpr hne))
    (exterior_pos (lt_trans hx.1 hx.2) ht)).ne'
  have d : HasDerivAt D (D x / (x - t)) x := by
    convert ((abs_derivative hne).const_mul Real.pi).mul_const (S l r t) using 1
    unfold D
    ring
  convert! (weight_derivative hx).div d hd using 1
  change W l r x / D x * (drift l r x + 1 / (t - x)) =
    (W l r x * drift l r x * D x - W l r x * (D x / (x - t))) / D x ^ 2
  rw [show t - x = -(x - t) by ring]
  field_simp
  ring

end Krzyz.Average.Regularity
end
end

end SourceAverageDensity

/- Original module Krzyz.AverageDifferentiation. -/
section SourceAverageDifferentiation

/-!
# Differentiation of interval averages in §5

A neighborhood of each interior point admits a common integrable
majorant for the differentiated integrands. After differentiation,
use the pointwise sharp bound at the given point, with integrand 1 − F.
-/

open Set Filter Topology MeasureTheory
section
noncomputable section
namespace Krzyz.Average

variable {l r x y t M : ℝ} {F : ℝ → ℝ}

namespace Regularity

private lemma near_exterior
    (hy : |y - x| < min (x - l) (r - x) / 2) (ht : t ∈ outside l r) :
    |x - t| ≤ 2 * |y - t| := by
  have hd : min (x - l) (r - x) ≤ |x - t| := by
    rcases ht with h | h
    · exact (min_le_left _ _).trans ((sub_le_sub_left (le_of_lt h) _).trans (le_abs_self _))
    · rw [abs_sub_comm]
      exact (min_le_right _ _).trans ((sub_le_sub_right (le_of_lt h) _).trans (le_abs_self _))
  rw [abs_sub_comm y x] at hy
  linarith [abs_sub_le x y t]

/-- The neighborhood does not depend on the exterior variable. -/
private def window (l r x : ℝ) := {y | y ∈ Ioo l r ∧
    |y - x| < min (x - l) (r - x) / 2 ∧ W l r y < 2 * W l r x ∧ speed l r y < 2 * speed l r x}

private lemma window_mem (hx : x ∈ Ioo l r) : window l r x ∈ 𝓝 x := by
  have hs : ContinuousAt (speed l r) x := by
    have h1 := (sub_pos.mpr hx.1).ne'
    have h2 := (sub_pos.mpr hx.2).ne'
    unfold speed
    fun_prop (disch := assumption)
  have hw := (weight_derivative hx).continuousAt
  have hd := half_pos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
  filter_upwards [Ioo_mem_nhds hx.1 hx.2, Metric.ball_mem_nhds x hd,
    hw.tendsto.eventually (gt_mem_nhds (show W l r x < 2 * W l r x by linarith [weight_pos hx])),
    hs.tendsto.eventually (gt_mem_nhds (show speed l r x < 2 * speed l r x by
      linarith [speed_pos hx]))] with y hy hdist hw' hs'
  exact ⟨hy, by simpa [Metric.mem_ball, Real.dist_eq] using hdist, hw', hs'⟩

private lemma bound_window (hx : x ∈ Ioo l r) (hy : y ∈ window l r x)
    (ht : t ∈ outside l r) (hB : ∀ t, |F t| ≤ M) :
    ‖density l r y t * rate l r y t * F t‖ ≤ (8 * speed l r x * M) * density l r x t := by
  obtain ⟨hy, hd, hw, hs⟩ := hy
  have hp := positive hx ht
  have hq := positive hy ht
  have hm : 0 ≤ M := (abs_nonneg _).trans (hB t)
  have hs' := speed_pos hx
  have hxy : density l r y t ≤ 4 * density l r x t := by
    refine (compare_density hy hx ht (near_exterior hd ht)).trans ?_
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (weight_pos hx)).mpr (by linarith)) hp.le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hq]
  calc
    _ ≤ (4 * density l r x t) * (2 * speed l r x) * M := by
      gcongr
      · exact (abs_rate_le hy ht).trans hs.le
      · exact hB t
    _ = _ := by ring

lemma derivative_integral (hx : x ∈ Ioo l r) (hm : ∫ t in outside l r, density l r x t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M) :
    HasDerivAt (H l r F) (∫ t in outside l r, density l r x t * rate l r x t * F t) x := by
  have hd (y : ℝ) : Measurable (density l r y) := by unfold density S; fun_prop
  have hr : Measurable (rate l r x) := by unfold rate; fun_prop
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (outside l r))
    (F := fun y t => density l r y t * F t)
    (F' := fun y t => density l r y t * rate l r y t * F t)
    (bound := fun t => (8 * speed l r x * M) * density l r x t)
    (window_mem hx)
    (Eventually.of_forall fun y => ((hd y).mul hF.measurable).aestronglyMeasurable)
    (integrable_mul hm hF hB)
    (((hd x).mul hr).mul hF.measurable).aestronglyMeasurable
    (ae_exterior.mono fun _ ht _ hy => bound_window hx hy ht hB)
    ((integrable_of_mass hm).const_mul _)
    (ae_exterior.mono fun t ht _ hy => (density_derivative hy.1 ht).mul_const (F t))
  apply h.2.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact ite_eq_left hy

variable (hm : ∀ y ∈ Ioo l r, ∫ t in outside l r, density l r y t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
include hm hF hB

lemma const_sub (c : ℝ) :
    H l r (fun t => c - F t) = fun z => c - H l r F z := by
  funext z
  by_cases hz : z ∈ Ioo l r
  · simp only [H, ite_eq_left hz, mul_sub]
    rw [integral_sub ((integrable_of_mass (hm z hz)).mul_const c)
      (integrable_mul (hm z hz) hF hB), integral_mul_const, hm z hz, one_mul]
  · simp [H, hz]

lemma integral_deriv_le (hx : x ∈ Ioo l r) (hpos : ∀ t, 0 ≤ F t) :
    |deriv (H l r F) x| ≤ speed l r x * H l r F x := by
  rw [(derivative_integral hx (hm x hx) hF hB).deriv]
  have hm' := (integrable_mul (hm x hx) hF hB).const_mul (speed l r x)
  have he : ∫ t in outside l r, speed l r x * (density l r x t * F t) =
      speed l r x * H l r F x := by rw [integral_const_mul, H, ite_eq_left hx]
  rw [← he, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hm'
  filter_upwards [ae_exterior] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (positive hx ht), abs_of_nonneg (hpos t)]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_rate_le hx ht) (positive hx ht).le) (hpos t)).trans_eq
    (by ring)

end Regularity

open Regularity

variable (hm : ∀ y ∈ Ioo l r, ∫ t in outside l r, density l r y t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
include hm hF hB

/-- Interior differentiability of the average of a bounded continuous function. -/
theorem H_differentiableAt_of_mass (hx : x ∈ Ioo l r) :
    DifferentiableAt ℝ (H l r F) x :=
  (derivative_integral hx (hm x hx) hF hB).differentiableAt

/-- An upper bound on the boundary data bounds the average everywhere. -/
theorem H_le_of_mass {c : ℝ} (hc : ∀ t, F t ≤ c) (x : ℝ) : H l r F x ≤ c := by
  have he := congrFun (const_sub hm hF hB c) x
  rw [← sub_nonneg, ← he, H]
  split
  · rename_i hx
    exact integral_nonneg_of_ae (ae_exterior.mono fun t ht =>
      mul_nonneg (positive hx ht).le (sub_nonneg.mpr (hc t)))
  · exact sub_nonneg.mpr (hc x)

/-- The derivative estimate at an interior point in a gap of the model intervals. -/
theorem abs_deriv_H_le_of_mass (h1 : ∀ t, F t ≤ 1) (hx : x ∈ Ioo l r) :
    |deriv (H l r F) x| ≤ (1 / (x - l) + 1 / (r - x)) / 2 * (1 - H l r F x) := by
  have hb : ∀ t, |1 - F t| ≤ 1 + M := by
    intro t
    exact (abs_sub _ _).trans (add_le_add (by simp) (hB t))
  have h := integral_deriv_le (F := fun t => 1 - F t) hm (continuous_const.sub hF) hb hx
    (fun t => sub_nonneg.mpr (h1 t))
  have d := ((H_differentiableAt_of_mass hm hF hB hx).hasDerivAt.const_sub (1 : ℝ)).deriv
  rw [const_sub hm hF hB 1, d, abs_neg] at h
  exact h

end Krzyz.Average
end
end

end SourceAverageDifferentiation

/- Original module Krzyz.AverageContinuity. -/
section SourceAverageContinuity

/-!
# Continuity of the interval average at the ends in §5

Away from a fixed neighborhood of an endpoint e the density at x
is bounded by a constant times W(x) times the density at a fixed
interior point. Hence the integral of the boundary oscillation is
small near the endpoint. The interior case follows by differentiation.
-/

open Set Filter Topology MeasureTheory
section
noncomputable section
namespace Krzyz.Average

variable {l r e x y t M ε δ : ℝ} {F : ℝ → ℝ}

namespace Regularity

private lemma weight_zero (hlr : l < r) (he : e ∉ Ioo l r) : W l r e = 0 := by
  apply Real.sqrt_eq_zero_of_nonpos
  by_cases h : e ≤ l
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr (h.trans hlr.le))
  · have hr : r ≤ e := le_of_not_gt fun h' => he ⟨lt_of_not_ge h, h'⟩
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hlr.le.trans hr)) (sub_nonpos.mpr hr)

/-- The distance ratio is bounded uniformly over exterior points away from e. -/
private lemma ratio_away (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) (hδ : 0 < δ)
    (he : |x - e| < δ / 2) (ht : δ ≤ |t - e|) :
    |y - t| ≤ (1 + (r - l) / (δ / 2)) * |x - t| := by
  have hd : δ / 2 ≤ |x - t| := by
    have h := abs_sub_le t x e
    rw [abs_sub_comm t x] at h
    linarith
  have hxy : |y - x| ≤ r - l := abs_le.mpr
    ⟨by linarith [hy.1, hx.2], by linarith [hx.1, hy.2]⟩
  have hrl : 0 < r - l := sub_pos.mpr (lt_trans hx.1 hx.2)
  have hbound := mul_le_mul_of_nonneg_left hd (div_nonneg hrl.le (half_pos hδ).le)
  rw [div_mul_cancel₀ _ (half_pos hδ).ne'] at hbound
  linarith [abs_sub_le y x t]

/-- A pointwise majorant with separate near and far contributions. -/
private lemma oscillation (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) (ht : t ∈ outside l r)
    (hB : ∀ t, |F t| ≤ M) (hε : 0 < ε) (hδ : 0 < δ)
    (hlocal : ∀ t, |t - e| < δ → |F t - F e| < ε) (he : |x - e| < δ / 2) :
    ‖density l r x t * (F e - F t)‖ ≤ ε * density l r x t +
      ((1 + (r - l) / (δ / 2)) / W l r y * (2 * M) * W l r x) * density l r y t := by
  have hp := positive hx ht
  have hq := positive hy ht
  have hw := weight_pos hx
  have hv := weight_pos hy
  have hm := (abs_nonneg (F t)).trans (hB t)
  have hr := sub_pos.mpr (lt_trans hx.1 hx.2)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp, abs_sub_comm (F e)]
  rcases lt_or_ge |t - e| δ with h | h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hlocal t h).le hp.le
  · apply le_add_of_nonneg_of_le (mul_nonneg hε.le hp.le)
    have hd := compare_density hx hy ht (ratio_away hx hy hδ he h)
    have hdiff : |F t - F e| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hB t, hB e])
    calc
      _ ≤ (W l r x * (1 + (r - l) / (δ / 2)) / W l r y * density l r y t) *
          (2 * M) := mul_le_mul hd hdiff (abs_nonneg _) (hp.le.trans hd)
      _ = _ := by ring

variable (hm : ∀ z ∈ Ioo l r, ∫ t in outside l r, density l r z t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
include hm hF hB

private lemma average_oscillation (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r)
    (hε : 0 < ε) (hδ : 0 < δ) (hlocal : ∀ t, |t - e| < δ → |F t - F e| < ε)
    (he : |x - e| < δ / 2) :
    |H l r F x - F e| ≤ ε + (1 + (r - l) / (δ / 2)) / W l r y * (2 * M) * W l r x := by
  let C := (1 + (r - l) / (δ / 2)) / W l r y * (2 * M) * W l r x
  let g (t : ℝ) := ε * density l r x t + C * density l r y t
  have hg : Integrable g (volume.restrict (outside l r)) :=
    ((integrable_of_mass (hm x hx)).const_mul ε).add ((integrable_of_mass (hm y hy)).const_mul C)
  have hi : ∫ t in outside l r, g t = ε + C := by
    unfold g
    rw [integral_add ((integrable_of_mass (hm x hx)).const_mul ε)
      ((integrable_of_mass (hm y hy)).const_mul C), integral_const_mul, integral_const_mul,
      hm x hx, hm y hy, mul_one, mul_one]
  rw [abs_sub_comm, ← congrFun (const_sub hm hF hB (F e)) x, H, ite_eq_left hx, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg ?_).trans_eq hi
  exact ae_exterior.mono fun _ ht => oscillation hx hy ht hB hε hδ hlocal he

/-- Off the open interval, including both endpoints, the average is continuous. -/
lemma continuousAt_exterior (hlr : l < r) (he : e ∉ Ioo l r) : ContinuousAt (H l r F) e := by
  have hy : (l + r) / 2 ∈ Ioo l r := ⟨by linarith, by linarith⟩
  refine Metric.continuousAt_iff.mpr ?_
  intro ε hε
  obtain ⟨δ, hδ, hlocal⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := e)) _ (half_pos hε)
  simp only [Real.dist_eq] at hlocal
  let C := (1 + (r - l) / (δ / 2)) / W l r ((l + r) / 2) * (2 * M)
  have hc : ContinuousAt (fun x => C * W l r x) e := by unfold W; fun_prop
  obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.mp hc _ (half_pos hε)
  simp only [weight_zero hlr he, mul_zero, Real.dist_eq, sub_zero] at hη'
  refine ⟨min (δ / 2) η, lt_min (half_pos hδ) hη, ?_⟩
  intro x hx
  rw [Real.dist_eq] at hx
  obtain ⟨hd, hsmall⟩ := lt_min_iff.mp hx
  have hf : H l r F e = F e := ite_eq_right he
  rw [hf, Real.dist_eq]
  by_cases hin : x ∈ Ioo l r
  · have hav := average_oscillation (e := e) hm hF hB hin hy (half_pos hε) hδ (@hlocal) hd
    have hbound : C * W l r x < ε / 2 := lt_of_le_of_lt (le_abs_self _) (hη' hsmall)
    exact hav.trans_lt (by change ε / 2 + C * W l r x < ε; linarith)
  · rw [H, ite_eq_right hin]
    exact (hlocal (hd.trans (half_lt_self hδ))).trans (half_lt_self hε)

end Regularity

/-- The interval average of any bounded continuous function is continuous on ℝ. -/
theorem H_continuous_of_mass (hm : ∀ z ∈ Ioo l r, ∫ t in outside l r, density l r z t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M) : Continuous (H l r F) := by
  by_cases hlr : l < r
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ Ioo l r
    · exact (H_differentiableAt_of_mass hm hF hB hx).continuousAt
    · exact Regularity.continuousAt_exterior hm hF hB hlr hx
  · have he : H l r F = F := by
      funext x
      exact ite_eq_right (fun hx : x ∈ Ioo l r => hlr (lt_trans hx.1 hx.2))
    exact he.symm ▸ hF

end Krzyz.Average
end
end

end SourceAverageContinuity

/- Original module Krzyz.Minimum. -/
section SourceMinimum

/-! # Applying the average estimate at a negative minimum in a model gap -/

open Set Filter Topology MeasureTheory Real
section
noncomputable section
namespace Krzyz.Average

variable {l r x M : ℝ} {F : ℝ → ℝ}

/-- A strictly positive value of sin x is enough to force a short side. -/
theorem short_side_of_negative_min
    (hm : ∀ z ∈ Ioo l r, ∫ t in outside l r, density l r z t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M) (h1 : ∀ t, F t ≤ 1)
    (hx : x ∈ Ioo l r) (hs : 0 < sin x)
    (hneg : -cos x < H l r F x)
    (hmin : IsLocalMin (fun y => -cos y - H l r F y) x) :
    min (x - l) (r - x) < (1 + cos x) / sin x := by
  have hd := (H_differentiableAt_of_mass hm hF hB hx).hasDerivAt
  have heq : deriv (H l r F) x = sin x := by
    have h := hmin.hasDerivAt_eq_zero ((hasDerivAt_cos x).neg.sub hd)
    linarith
  have hab := abs_deriv_H_le_of_mass hm hF hB h1 hx
  rw [heq, abs_of_pos hs] at hab
  have ha := sub_pos.mpr hx.1
  have hb := sub_pos.mpr hx.2
  let d := min (x - l) (r - x)
  have hpos : 0 < d := lt_min ha hb
  have hrec : (1 / (x - l) + 1 / (r - x)) / 2 ≤ 1 / d := by
    linarith [one_div_le_one_div_of_le hpos (min_le_left _ _),
      one_div_le_one_div_of_le hpos (min_le_right _ _)]
  have hm1 : 0 ≤ 1 - H l r F x := sub_nonneg.mpr (H_le_of_mass hm hF hB h1 x)
  have hsin : sin x < (1 + cos x) / d := by
    refine (hab.trans (mul_le_mul_of_nonneg_right hrec hm1)).trans_lt ?_
    rw [one_div, inv_mul_eq_div]
    exact div_lt_div_of_pos_right (by linarith) hpos
  rw [lt_div_iff₀ hpos, mul_comm] at hsin
  exact (lt_div_iff₀ hs).mpr hsin

private lemma sin_one_lower : (91 : ℝ) / 109 < sin 1 := by
  have hs : 23 / 48 < sin (1 / 2) := by
    linarith [sin_gt_sub_cube (show (0 : ℝ) < 1 / 2 by norm_num)]
  have hc : 1339 / 1536 ≤ cos (1 / 2) := by
    have h := (abs_le.mp (cos_bound (x := 1 / 2) (by norm_num))).1
    norm_num at h
    linarith
  have he := sin_two_mul (1 / 2)
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at he
  have hprod := mul_lt_mul_of_pos_right hs
    (show 0 < cos (1 / 2) by linarith)
  linarith

/-- A bound for the trigonometric ratio in the right half of the gap.
The estimate sin(1) > 91/109 allows the final comparison to be squared. -/
theorem gap_ratio_lt (hr : 1 + π / 2 < x) (hx : x < π) :
    (1 + cos x) / sin x < 3 / 10 := by
  have hcos := cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ 1 + π / 2 by positivity) hx.le hr.le
  rw [cos_add_pi_div_two] at hcos
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < x by linarith [pi_pos]) hx
  have h1 : 0 < 1 + cos x := by
    have h := neg_one_le_cos x
    by_contra! hn
    have heq : cos x = -1 := by linarith
    nlinarith [sin_sq_add_cos_sq x]
  have hn : 91 + 109 * cos x < 0 := by linarith [sin_one_lower]
  have hsquare : (1 + cos x) ^ 2 < (3 / 10 * sin x) ^ 2 := by
    nlinarith [mul_neg_of_pos_of_neg h1 hn, sin_sq_add_cos_sq x]
  rw [div_lt_iff₀ hs]
  nlinarith

variable {ψ : ℝ → ℝ}
variable (hm : ∀ z ∈ Ioo l r, ∫ t in outside l r, density l r z t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
include hm hF hB

/-- A negative value of the comparison is witnessed by a negative local
minimum in the open interval. At the ends the average is exactly F. -/
theorem exists_negative_min (hψ : Continuous ψ) (hp : ∀ y, 0 ≤ ψ y)
    (hneg : F x + ψ x - H l r F x < 0) :
    ∃ z ∈ Ioo l r, F z + ψ z - H l r F z < 0 ∧
      IsLocalMin (fun y => F y + ψ y - H l r F y) z := by
  have inside (y : ℝ) (h : F y + ψ y - H l r F y < 0) : y ∈ Ioo l r := by
    by_contra hy
    rw [H, ite_eq_right hy] at h
    linarith [hp y]
  have hx := inside x hneg
  have hc : Continuous (fun y => F y + ψ y - H l r F y) :=
    (hF.add hψ).sub (H_continuous_of_mass hm hF hB)
  have hx' := Ioo_subset_Icc_self hx
  obtain ⟨z, _, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, hx'⟩ hc.continuousOn
  have hz : F z + ψ z - H l r F z < 0 := lt_of_le_of_lt (hmin hx') hneg
  have hi := inside z hz
  exact ⟨z, hi, hz, hmin.isLocalMin (Icc_mem_nhds hi.1 hi.2)⟩

/-- At a negative minimum in the reduced gap, one end of the interval is
strictly less than 3/10 away. The case x = π is excluded by H F ≤ 1. -/
theorem short_side_of_gap_min (h1 : ∀ t, F t ≤ 1)
    (hx : x ∈ Ioo l r) (hgap : x ∈ Ioc (1 + π / 2) π)
    (hψ : ∀ᶠ y in 𝓝 x, ψ y = 0) (hcos : ∀ᶠ y in 𝓝 x, F y = -cos y)
    (hneg : F x + ψ x - H l r F x < 0)
    (hmin : IsLocalMin (fun y => F y + ψ y - H l r F y) x) :
    min (x - l) (r - x) < 3 / 10 := by
  have ha : -cos x < H l r F x := by
    rw [hψ.self_of_nhds, hcos.self_of_nhds, add_zero] at hneg
    exact sub_neg.mp hneg
  have hπ : x < π := by
    rcases hgap.2.eq_or_lt with he | he
    · rw [he, cos_pi, neg_neg] at ha
      exact False.elim (ha.not_ge (H_le_of_mass hm hF hB h1 π))
    · exact he
  have hs := sin_pos_of_pos_of_lt_pi (lt_trans (by positivity) hgap.1) hπ
  refine (short_side_of_negative_min hm hF hB h1 hx hs ha ?_).trans (gap_ratio_lt hgap.1 hπ)
  apply hmin.congr
  filter_upwards [hψ, hcos] with y hψy hFy
  simp [hψy, hFy]

end Krzyz.Average
end
end

end SourceMinimum

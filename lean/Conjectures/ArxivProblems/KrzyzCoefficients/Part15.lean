import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Conjectures.ArxivProblems.KrzyzCoefficients.Part14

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

/- Original module Krzyz.CauchyPoint. -/
section SourceCauchyPoint

/-!
# A real boundary point with an ordinary Cauchy integral

Subtract the real value q before dividing by z − t. A positive local
Hölder exponent makes the apparent pole integrable. The subtracted
constant is exactly the coefficient needed in the term at infinity.
-/

open Set MeasureTheory Filter Topology Bornology Asymptotics Complex

section
noncomputable section
namespace Krzyz.Slit

variable {F : ℂ → ℂ} {f : ℝ → ℂ} {t q : ℝ}

private lemma ne_real {z : ℂ} (hz : z ∈ upper) (x : ℝ) : z ≠ (x : ℂ) := by
  change 0 < z.im at hz
  exact fun e => hz.ne' (congrArg im e)

private lemma shifted_reciprocal (t : ℝ) :
    (fun z : ℂ => (z - t)⁻¹) =O[cobounded ℂ ⊓ 𝓟 upper] (fun z => ‖z‖⁻¹) := by
  apply IsBigO.of_bound 2
  rw [eventually_inf_principal]
  filter_upwards [eventually_cobounded_le_norm (2 * ‖(t : ℂ)‖)] with z hz
  intro hu
  have hn : z ≠ 0 := by simpa using ne_real hu 0
  have hs := sub_ne_zero.mpr (ne_real hu t)
  rw [norm_inv, Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖⁻¹),
    ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [norm_sub_norm_le z (t : ℂ)]

private lemma point_decay (t q : ℝ)
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 upper] (fun z => ‖z‖⁻¹)) :
    (fun z => (F z - q) / (z - t) - ((-q : ℝ) : ℂ) / z)
      =O[cobounded ℂ ⊓ 𝓟 upper] (fun z => (‖z‖ ^ 2)⁻¹) := by
  have h := (hdecay.sub ((shifted_reciprocal 0).const_mul_left ((q : ℂ) * t))).mul
    (shifted_reciprocal t)
  apply h.congr'
  · rw [EventuallyEq, eventually_inf_principal]
    refine .of_forall fun z hz => ?_
    have hn : z ≠ 0 := by simpa using ne_real hz 0
    have hs := sub_ne_zero.mpr (ne_real hz t)
    rw [ofReal_zero, sub_zero, ofReal_neg]
    field_simp
    ring
  · exact .of_forall fun _ => by simp [sq, mul_inv_rev]

private lemma point_bound {a : ℝ}
    (hb : (fun z => F z - q) =O[𝓝[upper] (t : ℂ)] (fun z => ‖z - t‖ ^ a)) :
    (fun z => (F z - q) / (z - t)) =O[𝓝[upper] (t : ℂ)]
      (fun z => ‖z - t‖ ^ (a - 1)) := by
  have hinv : (fun z : ℂ => (z - t)⁻¹) =O[𝓝[upper] (t : ℂ)] (fun z => ‖z - t‖⁻¹) :=
    (isBigO_refl (fun z : ℂ => (z - t)⁻¹) _).norm_right.congr
      (fun _ => rfl) (fun _ => norm_inv _)
  apply (hb.mul hinv).congr'
  · exact .of_forall fun _ => (div_eq_mul_inv _ _).symm
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne_real hz t))
    rw [Real.rpow_sub_one hn, div_eq_mul_inv]

private lemma exception_bound {x a : ℝ} (q : ℝ) (hx : x ≠ t)
    (hb : F =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a)) :
    (fun z => (F z - q) / (z - t)) =O[𝓝[upper] (x : ℂ)]
      (fun z => ‖z - x‖ ^ min a 0) := by
  have he : (fun z => F z - q) =O[𝓝[upper] (x : ℂ)]
      (fun z => ‖z - x‖ ^ min a 0) := by
    obtain ⟨C, hC, hc⟩ := hb.exists_nonneg
    apply IsBigO.of_bound (C + ‖(q : ℂ)‖)
    filter_upwards [hc.bound, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (x : ℂ) zero_lt_one)] with z he hz hr
    rw [Metric.mem_ball, dist_eq_norm] at hr
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_real hz x))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at he
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), add_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (he.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hp hr.le (min_le_left _ _)) hC))
      (le_mul_of_one_le_right (norm_nonneg _)
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp hr.le (min_le_right _ _))))
  have hi : Tendsto (fun z : ℂ => (z - t)⁻¹) (𝓝[upper] (x : ℂ)) (𝓝 ((x : ℂ) - t)⁻¹) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const (t : ℂ)).inv₀
      (sub_ne_zero.mpr (ofReal_injective.ne hx))
  simpa only [div_eq_mul_inv, mul_one] using he.mul (hi.isBigO_one ℝ)

/-- If F tends to the real value q at t at a positive power rate, the
imaginary trace divided by x − t is absolutely integrable. The finite
exceptional set may include t, and values assigned there are irrelevant. -/
theorem boundary_cauchy_point (ha : AnalyticOnNhd ℂ F upper) (S : Finset ℝ)
    (hlim : ∀ x : ℝ, x ∉ S → x ≠ t → Tendsto F (𝓝[upper] (x : ℂ)) (𝓝 (f x)))
    (hex : ∀ x ∈ S, x ≠ t → ∃ a : ℝ, -1 < a ∧
      F =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a))
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 upper] (fun z => ‖z‖⁻¹))
    {α : ℝ} (hα : 0 < α)
    (hpt : (fun z => F z - q) =O[𝓝[upper] (t : ℂ)] (fun z => ‖z - t‖ ^ α)) :
    Integrable (fun x => (f x).im / (x - t)) ∧
      (∫ x, (f x).im / (x - t)) = Real.pi * q := by
  let H (z : ℂ) := (F z - q) / (z - t)
  let g (x : ℝ) := (f x - q) / ((x : ℂ) - t)
  have hH : AnalyticOnNhd ℂ H upper := by
    intro z hz
    exact ((ha z hz).sub analyticAt_const).div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr (ne_real hz t))
  have hl (x : ℝ) (hx : x ∉ insert t S) :
      Tendsto H (𝓝[upper] (x : ℂ)) (𝓝 (g x)) := by
    rw [Finset.mem_insert, not_or] at hx
    exact ((hlim x hx.2 hx.1).sub_const _).div
      ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const _)
      (sub_ne_zero.mpr (ofReal_injective.ne hx.1))
  have hs (x : ℝ) (hx : x ∈ insert t S) :
      ∃ a : ℝ, -1 < a ∧ H =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a) := by
    by_cases he : x = t
    · rw [he]
      exact ⟨α - 1, by linarith, point_bound hpt⟩
    obtain ⟨a, ha', hb⟩ := hex x ((Finset.mem_insert.mp hx).resolve_left he) he
    exact ⟨min a 0, lt_min ha' (by norm_num), exception_bound q he hb⟩
  have hv := boundary_integral_im (A := -q) hH (insert t S) hl hs (point_decay t q hdecay)
  simpa only [g, ← ofReal_sub, div_ofReal_im, sub_im, ofReal_im, sub_zero,
    neg_mul_neg] using hv

end Krzyz.Slit
end
end

end SourceCauchyPoint

/- Original module Krzyz.Interval. -/
section SourceInterval

/-!
# The square root and interval average in §§5 and 6

In real coordinates the factors for the inside and outside weights
differ by a sign under the square root. The complex function B is
evaluated in the open upper half-plane.
-/

open Set MeasureTheory
section
noncomputable section
namespace Krzyz.Average

def W (l r x : ℝ) := Real.sqrt ((x - l) * (r - x))

def S (l r t : ℝ) := Real.sqrt ((t - l) * (t - r))

def outside (l r : ℝ) := Iio l ∪ Ioi r

def density (l r x t : ℝ) := W l r x / (Real.pi * |x - t| * S l r t)

def H (l r : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Ioo l r then ∫ t in outside l r, density l r x t * F t else F x

def B (l r : ℝ) (z : ℂ) : ℂ :=
  (z - l) ^ (1 / 2 : ℂ) * (z - r) ^ (1 / 2 : ℂ)

def traceB (l r t : ℝ) : ℂ :=
  if t < l then -(S l r t : ℂ)
  else if r < t then (S l r t : ℂ) else (W l r t : ℂ) * Complex.I

end Krzyz.Average
end
end

end SourceInterval

/- Original module Krzyz.SlitRoot. -/
section SourceSlitRoot

/-!
# The normalized square root of the interval polynomial

For the product of two principal square roots in `B`, use the coordinate
formula on the closed upper half-plane to read off the trace. To fix the
sign at infinity, the principal square roots of `z - a` and `z`, for real
`a`, lie in a common closed quadrant. Their quotient has nonnegative real
part, so convergence of its square to one suffices.
-/

open Set Filter Topology Bornology Asymptotics

section

noncomputable section
namespace Krzyz.Average

private def root (z : ℂ) : ℂ := z ^ (1 / 2 : ℂ)

private lemma root_sq (z : ℂ) : root z ^ 2 = z := by
  rw [root, one_div, Complex.cpow_ofNat_inv_pow]

private lemma root_norm (z : ℂ) : ‖root z‖ = √‖z‖ := by
  rw [Real.sqrt_eq_rpow, ← Complex.norm_cpow_real]
  simp [root]

private lemma slit_sub_real {z : ℂ} (hz : z ∈ Slit.upper) (a : ℝ) :
    z - a ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
  simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
    (show 0 < z.im from hz).ne'

theorem analyticOnNhd_B (l r : ℝ) : AnalyticOnNhd ℂ (B l r) Slit.upper := by
  refine DifferentiableOn.analyticOnNhd ?_ Slit.upper_open
  intro z hz
  have hd (a : ℝ) : DifferentiableAt ℂ (fun w : ℂ => root (w - a)) z :=
    (differentiableAt_id.sub_const (a : ℂ)).cpow_const (slit_sub_real hz a)
  exact ((hd l).mul (hd r)).differentiableWithinAt

theorem B_sq (l r : ℝ) (z : ℂ) : B l r z ^ 2 = (z - l) * (z - r) := by
  change (root (z - l) * root (z - r)) ^ 2 = _
  rw [mul_pow, root_sq, root_sq]

theorem B_ne_zero (l r : ℝ) {z : ℂ} (hz : z ∈ Slit.upper) : B l r z ≠ 0 := by
  have hn (a : ℝ) := Complex.slitPlane_ne_zero (slit_sub_real hz a)
  intro h
  exact mul_ne_zero (hn l) (hn r) (by rw [← B_sq, h, sq, zero_mul])

theorem norm_B (l r : ℝ) (z : ℂ) :
    ‖B l r z‖ = √‖z - l‖ * √‖z - r‖ := by
  change ‖root (z - l) * root (z - r)‖ = _
  rw [norm_mul, root_norm, root_norm]

private def upperRoot (z : ℂ) : ℂ :=
  (√((‖z‖ + z.re) / 2) : ℂ) + (√((‖z‖ - z.re) / 2) : ℂ) * Complex.I

private lemma root_eq_upperRoot {z : ℂ} (hz : 0 ≤ z.im) : root z = upperRoot z := by
  rw [root, one_div, ← Complex.re_add_im (z ^ (2⁻¹ : ℂ)), Complex.cpow_inv_two_re,
    Complex.cpow_inv_two_im_eq_sqrt hz]
  rfl

private lemma root_of_nonneg {a : ℝ} (ha : 0 ≤ a) : root a = (√a : ℂ) := by
  rw [root_eq_upperRoot (by simp), upperRoot]
  simp [abs_of_nonneg ha, ← two_mul]

private lemma root_of_nonpos {a : ℝ} (ha : a ≤ 0) : root a = (√(-a) : ℂ) * Complex.I := by
  rw [root_eq_upperRoot (by simp), upperRoot]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos ha, Complex.ofReal_re,
    show (-a - a) / 2 = -a by ring]
  simp

private lemma tendsto_root_sub (a t : ℝ) :
    Tendsto (fun z : ℂ => root (z - a)) (𝓝[Slit.upper] (t : ℂ)) (𝓝 (root (t - a))) := by
  have hc : Continuous (fun z : ℂ => upperRoot (z - a)) := by
    unfold upperRoot
    fun_prop
  rw [root_eq_upperRoot (z := (t : ℂ) - a) (by simp)]
  refine (hc.continuousWithinAt (x := (t : ℂ)) (s := Slit.upper)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (root_eq_upperRoot (z := z - a) (by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      (show 0 < z.im from hz).le)).symm

/-- The actual value at a real argument equals the upper trace, including
the endpoints where both vanish. -/
theorem B_ofReal {l r : ℝ} (hlr : l ≤ r) (t : ℝ) : B l r t = traceB l r t := by
  change root ((t : ℂ) - l) * root ((t : ℂ) - r) = _
  rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, traceB]
  split_ifs with hleft hright
  · have hl := sub_nonpos.mpr hleft.le
    have hr := sub_nonpos.mpr (hleft.le.trans hlr)
    rw [root_of_nonpos hl, root_of_nonpos hr, S, ← neg_mul_neg (t - l) (t - r),
      Real.sqrt_mul (neg_nonneg.mpr hl), Complex.ofReal_mul]
    calc
      _ = ((√(-(t - l)) : ℂ) * (√(-(t - r)) : ℂ)) * Complex.I ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq, mul_neg_one]
  · have hl := sub_nonneg.mpr (hlr.trans hright.le)
    have hr := sub_nonneg.mpr hright.le
    rw [root_of_nonneg hl, root_of_nonneg hr, S, Real.sqrt_mul hl, Complex.ofReal_mul]
  · have hl := sub_nonneg.mpr (le_of_not_gt hleft)
    have hr := sub_nonpos.mpr (le_of_not_gt hright)
    rw [root_of_nonneg hl, root_of_nonpos hr, neg_sub, W, Real.sqrt_mul hl,
      Complex.ofReal_mul, mul_assoc]

theorem tendsto_B_ofReal (l r t : ℝ) :
    Tendsto (B l r) (𝓝[Slit.upper] (t : ℂ)) (𝓝 (B l r t)) :=
  (tendsto_root_sub l t).mul (tendsto_root_sub r t)

theorem tendsto_B {l r : ℝ} (hlr : l ≤ r) (t : ℝ) :
    Tendsto (B l r) (𝓝[Slit.upper] (t : ℂ)) (𝓝 (traceB l r t)) := by
  rw [← B_ofReal hlr]
  exact tendsto_B_ofReal l r t

theorem B_of_mem_Ioo {l r x : ℝ} (hx : x ∈ Ioo l r) :
    B l r x = (W l r x : ℂ) * Complex.I := by
  rw [B_ofReal (hx.1.trans hx.2).le, traceB, ite_eq_right hx.1.not_gt, ite_eq_right hx.2.not_gt]

theorem B_ne_zero_ofReal {l r x : ℝ} (hl : x ≠ l) (hr : x ≠ r) : B l r x ≠ 0 := by
  intro h
  have he := B_sq l r x
  rw [h, sq, zero_mul, eq_comm] at he
  exact mul_ne_zero (sub_ne_zero.mpr (mt Complex.ofReal_inj.mp hl))
    (sub_ne_zero.mpr (mt Complex.ofReal_inj.mp hr)) he

/-- Translating horizontally keeps the principal roots in one closed quadrant. -/
private lemma root_div_re_nonneg (a : ℝ) (z : ℂ) :
    0 ≤ (root (z - a) / root z).re := by
  rw [Complex.div_re, root, root, one_div, Complex.cpow_inv_two_re,
    Complex.cpow_inv_two_re]
  refine add_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (Complex.normSq_nonneg _)) (div_nonneg ?_ (Complex.normSq_nonneg _))
  rcases le_or_gt 0 z.im with hi | hi
  · have hi' : 0 ≤ (z - a).im := by simpa using hi
    rw [Complex.cpow_inv_two_im_eq_sqrt hi', Complex.cpow_inv_two_im_eq_sqrt hi]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hi' : (z - a).im < 0 := by simpa using hi
  rw [Complex.cpow_inv_two_im_eq_neg_sqrt hi', Complex.cpow_inv_two_im_eq_neg_sqrt hi,
    neg_mul_neg]
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private lemma tendsto_root_div (a : ℝ) :
    Tendsto (fun z : ℂ => root (z - a) / root z) (cobounded ℂ) (𝓝 1) := by
  have h : Tendsto (fun z : ℂ => ‖-(a : ℂ) * z⁻¹‖) (cobounded ℂ) (𝓝 0) := by
    simpa using (tendsto_inv₀_cobounded.const_mul (-(a : ℂ))).norm
  apply tendsto_sub_nhds_zero_iff.mp
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
  let q := root (z - a) / root z
  have hq : 1 ≤ ‖q + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.one_re]
    exact le_add_of_nonneg_left (root_div_re_nonneg a z)
  have he : (q - 1) * (q + 1) = -(a : ℂ) * z⁻¹ := by
    rw [show (q - 1) * (q + 1) = q ^ 2 - 1 by ring]
    dsimp [q]
    rw [div_pow, root_sq, root_sq]
    field_simp
    ring
  rw [← he, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) hq

/-- The normalization holds in every direction, including along the real axis. -/
theorem tendsto_B_div (l r : ℝ) :
    Tendsto (fun z : ℂ => B l r z / z) (cobounded ℂ) (𝓝 1) := by
  have h := (tendsto_root_div l).mul (tendsto_root_div r)
  rw [one_mul] at h
  refine h.congr' (Eventually.of_forall fun z => ?_)
  rw [div_mul_div_comm, ← sq, root_sq]
  rfl

theorem tendsto_B_sub_id (l r : ℝ) :
    Tendsto (fun z : ℂ => B l r z - z) (cobounded ℂ) (𝓝 (-((l : ℂ) + r) / 2)) := by
  have hn : Tendsto (fun z : ℂ => (l : ℂ) * r * z⁻¹ - ((l : ℂ) + r))
      (cobounded ℂ) (𝓝 (-((l : ℂ) + r))) := by
    simpa using (tendsto_inv₀_cobounded.const_mul ((l : ℂ) * r)).sub_const ((l : ℂ) + r)
  have hd := (tendsto_B_div l r).add_const 1
  rw [one_add_one_eq_two] at hd
  refine (hn.div hd (by norm_num)).congr' ?_
  filter_upwards [eventually_ne_cobounded (0 : ℂ),
    hd.eventually_ne (show (2 : ℂ) ≠ 0 by norm_num)] with z hz hne
  rw [Pi.div_apply]
  apply (div_eq_iff hne).mpr
  field_simp
  linear_combination -(B_sq l r z)

theorem isBigO_B_sub_id (l r : ℝ) :
    (fun z : ℂ => B l r z - z) =O[cobounded ℂ] (fun _ => (1 : ℝ)) :=
  (tendsto_B_sub_id l r).isBigO_one ℝ

theorem isBigO_inv_B (l r : ℝ) :
    (fun z : ℂ => (B l r z)⁻¹) =O[cobounded ℂ] (fun z => ‖z‖⁻¹) := by
  have h : (fun z : ℂ => (B l r z)⁻¹) =O[cobounded ℂ] (fun z => z⁻¹) := by
    refine isBigO_of_div_tendsto_nhds ?_ (1 : ℂ) ?_
    · filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
      exact fun he => False.elim (inv_ne_zero hz he)
    · change Tendsto (fun z : ℂ => (B l r z)⁻¹ / z⁻¹) (cobounded ℂ) (𝓝 1)
      simpa [div_eq_mul_inv, mul_comm] using (tendsto_B_div l r).inv₀ one_ne_zero
  simpa only [norm_inv] using h.norm_right

/-- At an endpoint only one factor vanishes. The other factor and its
inverse have finite nonzero limiting norms. -/
private lemma endpoint_bounds {a b : ℝ} (hab : a ≠ b) :
    (B a b =O[𝓝 (a : ℂ)] (fun z => ‖z - a‖ ^ (1 / 2 : ℝ))) ∧
    ((fun z => (B a b z)⁻¹) =O[𝓝 (a : ℂ)] (fun z => ‖z - a‖ ^ (-1 / 2 : ℝ))) := by
  have h : Tendsto (fun z : ℂ => √‖z - b‖) (𝓝 (a : ℂ)) (𝓝 (√‖(a : ℂ) - b‖)) :=
    ((tendsto_id.sub_const (b : ℂ)).norm).sqrt
  have hne : √‖(a : ℂ) - b‖ ≠ 0 :=
    (Real.sqrt_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (mt Complex.ofReal_inj.mp hab)))).ne'
  constructor
  · apply IsBigO.of_norm_left
    simp only [norm_B]
    simpa only [Real.sqrt_eq_rpow, mul_one] using
      (isBigO_refl (fun z : ℂ => √‖z - a‖) _).mul (h.isBigO_one ℝ)
  · apply IsBigO.of_norm_left
    simp only [norm_inv, norm_B, mul_inv, neg_div, Real.rpow_neg (norm_nonneg _)]
    simpa only [Real.sqrt_eq_rpow, mul_one] using
      (isBigO_refl (fun z : ℂ => (√‖z - a‖)⁻¹) _).mul ((h.inv₀ hne).isBigO_one ℝ)

theorem B_swap (l r : ℝ) : B l r = B r l := by
  funext z
  exact mul_comm _ _

theorem isBigO_B_left {l r : ℝ} (hlr : l < r) :
    B l r =O[𝓝 (l : ℂ)] (fun z => ‖z - l‖ ^ (1 / 2 : ℝ)) :=
  (endpoint_bounds hlr.ne).1

theorem isBigO_B_right {l r : ℝ} (hlr : l < r) :
    B l r =O[𝓝 (r : ℂ)] (fun z => ‖z - r‖ ^ (1 / 2 : ℝ)) := by
  rw [B_swap]
  exact (endpoint_bounds hlr.ne').1

theorem isBigO_inv_B_left {l r : ℝ} (hlr : l < r) :
    (fun z => (B l r z)⁻¹) =O[𝓝 (l : ℂ)] (fun z => ‖z - l‖ ^ (-1 / 2 : ℝ)) :=
  (endpoint_bounds hlr.ne).2

theorem isBigO_inv_B_right {l r : ℝ} (hlr : l < r) :
    (fun z => (B l r z)⁻¹) =O[𝓝 (r : ℂ)] (fun z => ‖z - r‖ ^ (-1 / 2 : ℝ)) := by
  rw [B_swap]
  exact (endpoint_bounds hlr.ne').2

/-- The difference quotient has a limit along the upper half-plane at
every real point other than the two endpoints. -/
theorem tendsto_B_slope {l r x : ℝ} (hl : x ≠ l) (hr : x ≠ r) :
    Tendsto (fun z : ℂ => (B l r z - B l r x) / (z - x)) (𝓝[Slit.upper] (x : ℂ))
      (𝓝 ((2 * (x : ℂ) - l - r) / (2 * B l r x))) := by
  have hid : Tendsto id (𝓝[Slit.upper] (x : ℂ)) (𝓝 (x : ℂ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hn := ((hid.add_const (x : ℂ)).sub_const (l : ℂ)).sub_const (r : ℂ)
  have hd := (tendsto_B_ofReal l r x).add_const (B l r x)
  rw [← two_mul] at hn hd
  have hne := mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) (B_ne_zero_ofReal hl hr)
  refine (hn.div hd hne).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hd.eventually_ne hne] with z hz hden
  rw [Pi.div_apply, id_eq]
  apply (div_eq_div_iff hden (Complex.slitPlane_ne_zero (slit_sub_real hz x))).mpr
  linear_combination B_sq l r x - B_sq l r z

theorem isBigO_B_sub {l r x : ℝ} (hx : x ∈ Ioo l r) :
    (fun z : ℂ => B l r z - B l r x) =O[𝓝[Slit.upper] (x : ℂ)] (fun z => ‖z - x‖) := by
  apply IsBigO.norm_right
  refine isBigO_of_div_tendsto_nhds ?_ _ (tendsto_B_slope hx.1.ne' hx.2.ne)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact fun he => False.elim (Complex.slitPlane_ne_zero (slit_sub_real hz x) he)

end Krzyz.Average
end
end

end SourceSlitRoot

/- Original module Krzyz.Hilbert. -/
section SourceHilbert

/-!
# Exterior values in the interval identity of §6

Apply the boundary point formula to B h. At either endpoint its growth
exponent is 1/2 − 2/3 = −1/6. The real trace of B outside the interval
has the sign opposite to x − t for every interior x, producing the
negative of the density average. This step does not exchange integrals.
-/

open Set Filter Topology Bornology Asymptotics Complex MeasureTheory

section
noncomputable section
namespace Krzyz.Average
open Krzyz.Slit (upper)

variable {l r t : ℝ} {h : ℂ → ℂ} {h₀ : ℝ → ℂ} {ρ : ℝ → ℝ}

private lemma outside_ne (hlr : l < r) (ht : t ∈ outside l r) :
    t ≠ l ∧ t ≠ r := by
  change t < l ∨ r < t at ht
  exact ht.elim (fun ht => ⟨ht.ne, (ht.trans hlr).ne⟩)
    (fun ht => ⟨(hlr.trans ht).ne', ht.ne'⟩)

private lemma outside_B_im (hlr : l < r) (ht : t ∈ outside l r) :
    (B l r t).im = 0 := by
  rw [B_ofReal hlr.le, traceB]
  change t < l ∨ r < t at ht
  rcases ht with ht | ht
  · simp [ht]
  · simp [ht, (hlr.trans ht).not_gt]

private lemma outside_B_re_ne (hlr : l < r) (ht : t ∈ outside l r) :
    (B l r t).re ≠ 0 := by
  intro he
  obtain ⟨hl, hr⟩ := outside_ne hlr ht
  exact B_ne_zero_ofReal hl hr (Complex.ext he (outside_B_im hlr ht))

/-- The sign of the real square root is fixed separately on the two
components of the exterior. -/
private lemma outside_sign (hlr : l < r) (ht : t ∈ outside l r)
    {x : ℝ} (hx : x ∈ Ioo l r) :
    Real.pi * |x - t| * S l r t = -(Real.pi * (B l r t).re) * (x - t) := by
  rw [B_ofReal hlr.le, traceB]
  change t < l ∨ r < t at ht
  rcases ht with ht | ht
  · rw [ite_eq_left ht, neg_re, ofReal_re, abs_of_pos (sub_pos.mpr (ht.trans hx.1))]
    ring
  · rw [ite_eq_right (hlr.trans ht).not_gt, ite_eq_left ht, ofReal_re,
      abs_of_neg (sub_neg.mpr (hx.2.trans ht))]
    ring

private lemma product_im_zero (hlr : l < r)
    (hreal : ∀ x ∈ outside l r, (h₀ x).im = 0) {x : ℝ} (hx : x ∉ Ioo l r) :
    (B l r x * h₀ x).im = 0 := by
  by_cases ho : x ∈ outside l r
  · simp [mul_im, outside_B_im hlr ho, hreal x ho]
  have he : x = l ∨ x = r := by
    change ¬(x < l ∨ r < x) at ho
    rw [not_or, not_lt, not_lt] at ho
    exact or_iff_not_imp_left.mpr fun hl =>
      (ho.2.eq_or_lt).resolve_right fun hr => hx ⟨ho.1.lt_of_ne (Ne.symm hl), hr⟩
  have hb : B l r x = 0 := by
    rcases he with rfl | rfl <;> simp [B]
  rw [hb, zero_mul, zero_im]

private lemma scaled_density (hlr : l < r) (ht : t ∈ outside l r)
    (hreal : ∀ x ∈ outside l r, (h₀ x).im = 0)
    (hrho : ∀ x ∈ Ioo l r, (h₀ x).re = ρ x) :
    (Ioo l r).indicator (fun x => ρ x * density l r x t) =
      fun x : ℝ => (-(Real.pi * (B l r t).re))⁻¹ * ((B l r x * h₀ x).im / (x - t)) := by
  funext x
  by_cases hx : x ∈ Ioo l r
  · rw [indicator_of_mem hx, density, outside_sign hlr ht hx, B_of_mem_Ioo hx]
    simp only [mul_im, mul_I_re, I_im, mul_one, ofReal_re, ofReal_im, neg_zero, zero_mul,
      zero_add, hrho x hx, div_eq_mul_inv, mul_inv_rev]
    ring
  · rw [indicator_of_notMem hx, product_im_zero hlr hreal hx, zero_div, mul_zero]

private lemma product_decay (l r : ℝ)
    (hdecay : h =O[cobounded ℂ ⊓ 𝓟 upper] (fun z => (‖z‖ ^ 2)⁻¹)) :
    (fun z => B l r z * h z) =O[cobounded ℂ ⊓ 𝓟 upper] (fun z => ‖z‖⁻¹) := by
  have hb : B l r =O[cobounded ℂ] (fun z => ‖z‖) := by
    apply IsBigO.norm_right
    refine isBigO_of_div_tendsto_nhds ?_ 1 (tendsto_B_div l r)
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz using fun he => (hz he).elim
  apply ((hb.mono inf_le_left).mul hdecay).congr_right
  intro z
  by_cases hn : z = 0
  · simp [hn]
  field_simp

private lemma product_end {x : ℝ}
    (hb : B l r =O[𝓝 (x : ℂ)] (fun z => ‖z - x‖ ^ (1 / 2 : ℝ)))
    (hh : h =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ (-2 / 3 : ℝ))) :
    (fun z => B l r z * h z) =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ (-1 / 6 : ℝ)) := by
  apply ((hb.mono nhdsWithin_le_nhds).mul hh).congr_right
  intro z
  rw [← Real.rpow_add' (norm_nonneg _) (by norm_num : (1 / 2 : ℝ) + -2 / 3 ≠ 0)]
  norm_num

private lemma product_at_point (hlr : l < r) (ht : t ∈ outside l r)
    (hreal : (h₀ t).im = 0) (hat : AnalyticAt ℂ h (t : ℂ)) (he : h t = h₀ t) :
    (fun z => B l r z * h z - (((B l r t).re * (h₀ t).re : ℝ) : ℂ))
      =O[𝓝[upper] (t : ℂ)] (fun z => ‖z - t‖ ^ (1 : ℝ)) := by
  obtain ⟨hl, hr⟩ := outside_ne hlr ht
  have hb : (fun z => B l r z - B l r t) =O[𝓝[upper] (t : ℂ)] (fun z => ‖z - t‖) := by
    apply IsBigO.norm_right
    refine isBigO_of_div_tendsto_nhds ?_ _ (tendsto_B_slope hl hr)
    filter_upwards [self_mem_nhdsWithin] with z hz
    intro hz'
    rw [sub_eq_zero.mp hz'] at hz
    exact (lt_irrefl (0 : ℝ) hz).elim
  have hq : (((B l r t).re * (h₀ t).re : ℝ) : ℂ) = B l r t * h t := by
    rw [ofReal_mul, he]
    exact congrArg₂ (· * ·) (Complex.ext rfl (outside_B_im hlr ht).symm)
      (Complex.ext rfl hreal.symm)
  have h₁ := hb.mul ((hat.continuousAt.continuousWithinAt (s := upper)).tendsto.isBigO_one ℝ)
  have h₂ := (hat.differentiableAt.isBigO_sub.norm_right.mono
    (nhdsWithin_le_nhds (s := upper))).const_mul_left (B l r t)
  simp only [Real.rpow_one, hq, mul_one] at h₁ ⊢
  exact (h₁.add h₂).congr_left fun z => by ring

/-- Exterior identity for (5). The values of the boundary function at l
and r are arbitrary. Neither positivity nor global integrability of ρ
is needed for this fixed exterior point. -/
theorem hilbert_exterior (hlr : l < r) (ha : AnalyticOnNhd ℂ h upper)
    (hlim : ∀ x : ℝ, x ≠ l → x ≠ r → Tendsto h (𝓝[upper] (x : ℂ)) (𝓝 (h₀ x)))
    (hreal : ∀ x ∈ outside l r, (h₀ x).im = 0)
    (hrho : ∀ x ∈ Ioo l r, (h₀ x).re = ρ x)
    (hext : ∀ x ∈ outside l r, AnalyticAt ℂ h (x : ℂ) ∧ h x = h₀ x)
    (hdecay : h =O[cobounded ℂ ⊓ 𝓟 upper] (fun z => (‖z‖ ^ 2)⁻¹))
    (hleft : h =O[𝓝[upper] (l : ℂ)] (fun z => ‖z - l‖ ^ (-2 / 3 : ℝ)))
    (hright : h =O[𝓝[upper] (r : ℂ)] (fun z => ‖z - r‖ ^ (-2 / 3 : ℝ)))
    (ht : t ∈ outside l r) :
    IntegrableOn (fun x => ρ x * density l r x t) (Ioo l r) ∧
      (h₀ t).re = -(∫ x in Ioo l r, ρ x * density l r x t) := by
  let F (z : ℂ) := B l r z * h z
  let f (x : ℝ) := B l r x * h₀ x
  have hF : AnalyticOnNhd ℂ F upper := (analyticOnNhd_B l r).mul ha
  have hl (x : ℝ) (hx : x ∉ ({l, r} : Finset ℝ)) (_ : x ≠ t) :
      Tendsto F (𝓝[upper] (x : ℂ)) (𝓝 (f x)) := by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact (tendsto_B_ofReal l r x).mul (hlim x hx.1 hx.2)
  have hs (x : ℝ) (hx : x ∈ ({l, r} : Finset ℝ)) (_ : x ≠ t) :
      ∃ a : ℝ, -1 < a ∧ F =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a) := by
    refine ⟨-1 / 6, by norm_num, ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact product_end (isBigO_B_left hlr) hleft
    · exact product_end (isBigO_B_right hlr) hright
  have hp := product_at_point hlr ht (hreal t ht) (hext t ht).1 (hext t ht).2
  obtain ⟨hi, he⟩ := Slit.boundary_cauchy_point hF {l, r} hl hs
    (product_decay l r hdecay) zero_lt_one hp
  rw [← integrable_indicator_iff measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
    scaled_density hlr ht hreal hrho]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, he]
  have hn := outside_B_re_ne hlr ht
  have hpi := Real.pi_ne_zero
  field_simp

end Krzyz.Average
end
end

end SourceHilbert

/- Original module Krzyz.GraphSlit. -/
section SourceGraphSlit

/-!
# The slit branch attached to a positive component

The inverse is defined on the complement of the closed image interval
and extended to that interval by the conjugate of the primary boundary
value. We use these prescribed values only from the upper half-plane.
The derivative has a separate boundary representative.
-/

open Set Filter Topology Bornology Asymptotics Complex ComplexConjugate MeasureTheory
open Krzyz.Slit (upper)
section
noncomputable section
namespace Krzyz.Phase.Graph

variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {j : Fin N} {l u r t : ℝ}

/-- The analytic inverse off a slit, with its upper-side boundary values
on the slit. The endpoints l, r are in the original graph coordinate. -/
structure SlitData (g : Graph a n) (l u r : ℝ) (j : Fin N) where
  arc : Arc a n g.w l u r
  pole : a.node j * lift n u = 1
  Z : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ Z (Slit.target (g.χ l) (g.χ r))
  inverse : Slit.IsInverse (g.lensData arc pole).onePole.quotient Z (g.χ l) (g.χ r)
  boundary : ∀ t ∈ Icc (g.χ l) (g.χ r), Z t = conj (g.X₀ t)

/-- Choose a branch on the open target and prescribe its values on the
slit. The patch preserves the analytic germ at every point of the target. -/
def slitData (g : Graph a n) (h : Arc a n g.w l u r) (hj : a.node j * lift n u = 1) :
    SlitData g l u r j := by
  classical
  let T := Slit.target (g.χ l) (g.χ r)
  let Y := (g.lensData h hj).geometry.branch.choose
  have ha : AnalyticOnNhd ℂ Y T := (g.lensData h hj).geometry.branch.choose_spec.1
  have hi : Slit.IsInverse (g.lensData h hj).onePole.quotient Y (g.χ l) (g.χ r) :=
    (g.lensData h hj).geometry.branch.choose_spec.2
  let Z (z : ℂ) := if z ∈ T then Y z else conj (g.X₀ z.re)
  have heq (z : ℂ) (hz : z ∈ T) : Z z = Y z := ite_eq_left hz
  refine ⟨h, hj, Z, ?_, ?_, ?_⟩
  · intro z hz
    apply (ha z hz).congr
    filter_upwards [(Slit.isOpen _ _).mem_nhds hz] with q hq using (heq q hq).symm
  · intro z hz
    rw [heq z hz]
    exact hi z hz
  · intro x hx
    have hx' : (x : ℂ) ∉ T := by
      rw [Slit.mem_target, ofReal_im, ofReal_re]
      exact fun h => h.elim (fun he => he rfl) (fun h => h.elim hx.1.not_gt hx.2.not_gt)
    exact ite_eq_right hx'

namespace SlitData

variable {g : Graph a n} (s : SlitData g l u r j)

/-- The upper-side value of the slit branch. -/
def Z₀ (t : ℝ) : ℂ := s.Z t

include s in
lemma order : g.χ l < g.χ r := g.χ.strictMono (s.arc.left.trans s.arc.right)

lemma solves (q : ℂ) (hq : q ∈ Slit.target (g.χ l) (g.χ r)) :
    (g.lensData s.arc s.pole).onePole.quotient.Solves q (s.Z q) :=
  (s.inverse q hq).1

private lemma upper_subset (L R : ℝ) : upper ⊆ Slit.target L R :=
  fun _ hz => Slit.mem_target.mpr (Or.inl (ne_of_gt hz))

lemma analytic_upper : AnalyticOnNhd ℂ s.Z upper := s.analytic.mono (upper_subset _ _)

lemma analytic_deriv : AnalyticOnNhd ℂ (deriv s.Z) upper :=
  fun q hq => (s.analytic_upper q hq).deriv

private lemma mem_target_of_outside (ht : t ∈ Average.outside (g.χ l) (g.χ r)) :
    (t : ℂ) ∈ Slit.target (g.χ l) (g.χ r) :=
  Slit.mem_target.mpr (Or.inr ht)

private lemma solves_conj (q z : ℂ)
    (hz : (g.lensData s.arc s.pole).onePole.quotient.Solves q z) :
    (g.lensData s.arc s.pole).onePole.quotient.Solves (conj q) (conj z) := by
  let p := (g.lensData s.arc s.pole).onePole.quotient
  have hm : z ∈ lens g.w l r := hz.1
  have hc : conj z ∈ lens g.w l r :=
    ⟨hm.1, by simpa only [conj_im, abs_neg, conj_re] using hm.2⟩
  have hne : p.D (conj z) ≠ 0 := by
    change conj z - (u : ℂ) ≠ 0
    have he : z - (u : ℂ) ≠ 0 := p.den_ne hz
    simpa only [map_sub, conj_ofReal] using ((map_ne_zero (conj : ℂ →+* ℂ)).mpr he)
  refine ⟨hc, (div_eq_iff hne).mp ?_⟩
  change (g.lensData s.arc s.pole).onePole.quotient.Q (conj z) = conj q
  rw [OnePole.reflection, QuotientOn.value _ hz]

theorem real_outside (t : ℝ) (ht : t ∈ Average.outside (g.χ l) (g.χ r)) :
    (s.Z t).im = 0 ∧ (deriv s.Z t).im = 0 :=
  Slit.real_outside s.inverse s.solves_conj (mem_target_of_outside ht)

/-- Boundary derivative. At the two endpoints its assigned values do not
enter the integrals. -/
def h₀ (t : ℝ) : ℂ :=
  if t ∈ Ioo (g.χ l) (g.χ r) then conj (g.D t) else deriv s.Z t

lemma h₀_re (t : ℝ) (ht : t ∈ Ioo (g.χ l) (g.χ r)) : (s.h₀ t).re = g.ρ t := by
  rw [h₀, ite_eq_left ht, conj_re, ρ]

lemma h₀_exterior (t : ℝ) (ht : t ∈ Average.outside (g.χ l) (g.χ r)) :
    AnalyticAt ℂ (deriv s.Z) (t : ℂ) ∧ deriv s.Z t = s.h₀ t := by
  have hn : t ∉ Ioo (g.χ l) (g.χ r) :=
    fun h => ht.elim h.1.not_gt h.2.not_gt
  exact ⟨(s.analytic _ (mem_target_of_outside ht)).deriv, (ite_eq_right hn).symm⟩

lemma h₀_real (t : ℝ) (ht : t ∈ Average.outside (g.χ l) (g.χ r)) : (s.h₀ t).im = 0 := by
  rw [← (s.h₀_exterior t ht).2]
  exact (s.real_outside t ht).2

private lemma inside (ht : t ∈ Ioo (g.χ l) (g.χ r)) : g.χ.symm t ∈ Ioo l r := by
  simpa using And.intro (g.χ.symm.strictMono ht.1) (g.χ.symm.strictMono ht.2)

/-- Equation (2) at an interior point of the slit. The derivative of
the primary branch at this regular boundary value identifies the
derivative supplied by local continuation. -/
theorem traces (ht : t ∈ Ioo (g.χ l) (g.χ r)) :
    Tendsto s.Z (𝓝[upper] (t : ℂ)) (𝓝 (conj (g.X₀ t))) ∧
    Tendsto (deriv s.Z) (𝓝[upper] (t : ℂ)) (𝓝 (conj (g.D t))) := by
  have hx := inside ht
  have hpos : 0 < (g.X₀ t).im := by rw [g.X₀_im]; exact s.arc.positive _ hx
  obtain ⟨X, hX⟩ := primary a g.hn
  obtain ⟨D, -, -, hd, hz, hdz⟩ := (g.lensData s.arc s.pole).onePole.traces hX s.inverse
    (z := g.X₀ t) hpos (g.X₀_value t) ((g.lensData s.arc s.pole).side hx)
  let : NeBot (𝓝[upper] (t : ℂ)) := mem_closure_iff_nhdsWithin_neBot.mp (HalfPlane.real_mem _)
  have he : D = g.D t := tendsto_nhds_unique hd (g.derivative_limit hX (g.regular_above hpos))
  exact ⟨hz, he ▸ hdz⟩

/-- At a source endpoint the quotient is regular as a function, but
its first derivative vanishes. The full estimate holds off the slit. -/
theorem endpoint_bounds {x : ℝ} (hx : x ∈ ({l,r} : Set ℝ)) :
    (fun z => s.Z z - (x : ℂ)) =O[𝓝[Slit.target (g.χ l) (g.χ r)] (g.χ x : ℂ)]
      (fun z => ‖z - g.χ x‖ ^ (1 / 3 : ℝ)) ∧
    deriv s.Z =O[𝓝[Slit.target (g.χ l) (g.χ r)] (g.χ x : ℂ)]
      (fun z => ‖z - g.χ x‖ ^ (-2 / 3 : ℝ)) := by
  have hg := (g.lensData s.arc s.pole).geometry
  have h := hg.bounds s.analytic s.solves hx (g.contact s.arc s.pole hx)
  have he : (g.lensData s.arc s.pole).onePole.quotient.Q x = (g.χ x : ℂ) := by
    rcases hx with rfl | hx
    · exact hg.atLeft
    obtain rfl : x = r := hx
    exact hg.atRight
  rwa [he] at h

lemma left_bound :
    deriv s.Z =O[𝓝[upper] (g.χ l : ℂ)] (fun z => ‖z - g.χ l‖ ^ (-2 / 3 : ℝ)) :=
  (s.endpoint_bounds (x := l) (by simp)).2.mono (nhdsWithin_mono _ (upper_subset _ _))

lemma right_bound :
    deriv s.Z =O[𝓝[upper] (g.χ r : ℂ)] (fun z => ‖z - g.χ r‖ ^ (-2 / 3 : ℝ)) :=
  (s.endpoint_bounds (x := r) (by simp)).2.mono (nhdsWithin_mono _ (upper_subset _ _))

lemma endpoint {x : ℝ} (hx : x ∈ ({l, r} : Set ℝ)) : s.Z (g.χ x) = (x : ℂ) := by
  have hh : g.χ x ∈ Icc (g.χ l) (g.χ r) ∧ g.w x = 0 := by
    rcases hx with rfl | hx
    · exact ⟨⟨le_rfl, s.order.le⟩, s.arc.zeroLeft⟩
    obtain rfl : x = r := hx
    exact ⟨⟨s.order.le, le_rfl⟩, s.arc.zeroRight⟩
  rw [s.boundary _ hh.1]
  simp [X₀, graphPoint, hh.2]

lemma endpoint_limit {x : ℝ} (hx : x ∈ ({l, r} : Set ℝ)) :
    Tendsto s.Z (𝓝[upper] (g.χ x : ℂ)) (𝓝 (s.Z (g.χ x))) := by
  rw [s.endpoint hx, ← tendsto_sub_nhds_zero_iff]
  apply ((s.endpoint_bounds hx).1.mono (nhdsWithin_mono _ (upper_subset _ _))).trans_tendsto
  have hc : Continuous (fun z : ℂ => ‖z - (g.χ x : ℂ)‖ ^ (1 / 3 : ℝ)) :=
    (continuous_id.sub continuous_const).norm.rpow_const (fun _ => Or.inr (by norm_num))
  simpa [Real.zero_rpow] using
    (hc.tendsto (g.χ x : ℂ)).mono_left (nhdsWithin_le_nhds (s := upper))

theorem limit (t : ℝ) : Tendsto s.Z (𝓝[upper] (t : ℂ)) (𝓝 (s.Z₀ t)) := by
  by_cases ht : t ∈ Average.outside (g.χ l) (g.χ r)
  · exact (s.analytic _ (mem_target_of_outside ht)).continuousAt.continuousWithinAt
  change ¬ (t < g.χ l ∨ g.χ r < t) at ht
  rw [not_or, not_lt, not_lt] at ht
  rcases ht.1.eq_or_lt with he | hl
  · subst t
    exact s.endpoint_limit (x := l) (by simp)
  rcases ht.2.eq_or_lt with he | hr
  · subst t
    exact s.endpoint_limit (x := r) (by simp)
  rw [Z₀, s.boundary _ ht]
  exact (s.traces ⟨hl, hr⟩).1

theorem deriv_limit (t : ℝ) (hl : t ≠ g.χ l) (hr : t ≠ g.χ r) :
    Tendsto (deriv s.Z) (𝓝[upper] (t : ℂ)) (𝓝 (s.h₀ t)) := by
  by_cases ht : t ∈ Average.outside (g.χ l) (g.χ r)
  · obtain ⟨ha, he⟩ := s.h₀_exterior t ht
    rw [← he]
    exact ha.continuousAt.continuousWithinAt
  change ¬ (t < g.χ l ∨ g.χ r < t) at ht
  rw [not_or, not_lt, not_lt] at ht
  have ho : t ∈ Ioo (g.χ l) (g.χ r) := ⟨ht.1.lt_of_ne hl.symm, ht.2.lt_of_ne hr⟩
  rw [h₀, ite_eq_left ho]
  exact (s.traces ho).2

theorem continuous_closure : ContinuousOn s.Z (closure upper) := by
  apply (Slit.continuousOn_extend s.analytic_upper.continuousOn s.limit).congr
  intro z hz
  by_cases hu : z ∈ upper
  · exact (Slit.extend_of_mem s.Z s.Z₀ hu).symm
  rw [upper, closure_setOfPred_lt_im] at hz
  have he : z = (z.re : ℂ) := Complex.ext rfl (le_antisymm (le_of_not_gt hu) hz)
  rw [he, Slit.extend_ofReal]
  rfl

theorem continuous : ContinuousOn s.Z {z : ℂ | 0 ≤ z.im} := by
  simpa only [upper, closure_setOfPred_lt_im] using s.continuous_closure

theorem diffContOnCl : DiffContOnCl ℂ s.Z upper :=
  ⟨s.analytic_upper.differentiableOn, s.continuous_closure⟩

theorem continuous_trace : Continuous s.Z₀ := Slit.continuous_trace s.analytic_upper s.limit

theorem hasDerivAt_trace (hl : t ≠ g.χ l) (hr : t ≠ g.χ r) :
    HasDerivAt s.Z₀ (s.h₀ t) t :=
  Slit.hasDerivAt_trace s.analytic_upper s.limit t (s.deriv_limit t hl hr)

/-- Conjugate analytic continuations for the two branches over the
open interval, as used in the equality case. -/
theorem germs {X : ℂ → ℂ} (hX : IsPrimary a n X) (ht : t ∈ Ioo (g.χ l) (g.χ r)) :
    ConjugateGerms X s.Z t := by
  have hx := inside ht
  have hpos : 0 < (g.X₀ t).im := by rw [g.X₀_im]; exact s.arc.positive _ hx
  exact (g.lensData s.arc s.pole).onePole.germs hX s.inverse
    (z := g.X₀ t) hpos (g.X₀_value t) ((g.lensData s.arc s.pole).side hx)

lemma im_real_outside (t : ℝ) (ht : t ∈ Average.outside (g.χ l) (g.χ r)) :
    (s.Z t).im = 0 := (s.real_outside t ht).1

/-- In the translated boundary sum an endpoint contributes zero, including
when two adjacent slits meet there. -/
theorem im_trace (t : ℝ) :
    (s.Z t).im = if t ∈ Ioo (g.χ l) (g.χ r) then -(g.X₀ t).im else 0 := by
  by_cases ht : t ∈ Ioo (g.χ l) (g.χ r)
  · rw [ite_eq_left ht, s.boundary t (Ioo_subset_Icc_self ht), conj_im]
  rw [ite_eq_right ht]
  by_cases ho : t ∈ Average.outside (g.χ l) (g.χ r)
  · exact s.im_real_outside t ho
  change ¬ (t < g.χ l ∨ g.χ r < t) at ho
  rw [not_or, not_lt, not_lt] at ho
  rcases ho.1.eq_or_lt with he | hl
  · subst t
    rw [s.endpoint (x := l) (by simp), ofReal_im]
  have he := ho.2.eq_of_not_lt (fun hr => ht ⟨hl, hr⟩)
  rw [he, s.endpoint (x := r) (by simp), ofReal_im]

lemma neg_im (t : ℝ) (ht : t ∈ Ioo (g.χ l) (g.χ r)) : (s.Z t).im < 0 := by
  rw [s.im_trace, ite_eq_left ht, neg_lt_zero, g.X₀_im]
  exact s.arc.positive _ (inside ht)

lemma im_nonpos (t : ℝ) : (s.Z t).im ≤ 0 := by
  by_cases ht : t ∈ Ioo (g.χ l) (g.χ r)
  · exact (s.neg_im t ht).le
  rw [s.im_trace, ite_eq_right ht]

theorem neg_im_upper {q : ℂ} (hq : q ∈ upper) : (s.Z q).im < 0 := by
  have hs := s.solves q (upper_subset _ _ hq)
  have hm : s.Z q ∈ lens g.w l r := hs.1
  have hne : s.Z q ≠ (u : ℂ) :=
    sub_ne_zero.mp ((g.lensData s.arc s.pole).onePole.quotient.den_ne hs)
  have he : Q a n (s.Z q) = q :=
    ((g.lensData s.arc s.pole).onePole.value hne).symm.trans
      ((g.lensData s.arc s.pole).onePole.quotient.value hs)
  have hp : 0 < (Q a n (s.Z q)).im := he.symm ▸ (show 0 < q.im from hq)
  rcases lt_trichotomy (s.Z q).im 0 with hn | hz | hpos
  · exact hn
  · have hi : (Q a n (s.Z q)).im = 0 := by
      apply conj_eq_iff_im.mp
      rw [← conj_Q, conj_eq_iff_im.mpr hz]
    exact (hp.ne' hi).elim
  · exact (((le_abs_self _).trans hm.2).not_gt ((g.sign _ hpos).1.mp hp)).elim

theorem bounded : ∃ B > 0, ∀ q : ℂ, 0 ≤ q.im → ‖s.Z q‖ ≤ B :=
  Slit.bounded_closed_upper s.solves s.continuous

theorem expansion :
    (fun q => s.Z q - (u : ℂ) - 2 * n * (a.mass j : ℂ) / q) =O[cobounded ℂ]
      (fun q : ℂ => (‖q‖ ^ 2)⁻¹) :=
  (g.lensData s.arc s.pole).onePole.expansion s.solves

theorem derivative_decay :
    deriv s.Z =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹) :=
  (g.lensData s.arc s.pole).onePole.derivative_decay s.analytic s.solves

theorem bounds_with_deriv :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ q : ℂ, R ≤ ‖q‖ →
      DifferentiableAt ℂ s.Z q ∧
      ‖s.Z q - (u : ℂ) - ((2 * n * a.mass j : ℝ) : ℂ) / q‖ ≤ C / ‖q‖ ^ 2 ∧
      ‖deriv s.Z q‖ ≤ C / ‖q‖ ^ 2 ∧
      |(s.Z q).im| ≤ C * (|q.im| + 1) / ‖q‖ ^ 2 :=
  (g.lensData s.arc s.pole).onePole.bounds_with_deriv s.analytic s.solves

/-- On each open slit the density for the exterior Cauchy formula is
exactly the real part of the primary derivative. -/
theorem hilbert (ht : t ∈ Average.outside (g.χ l) (g.χ r)) :
    IntegrableOn (fun x => g.ρ x * Average.density (g.χ l) (g.χ r) x t)
      (Ioo (g.χ l) (g.χ r)) ∧
    (s.h₀ t).re = -(∫ x in Ioo (g.χ l) (g.χ r),
      g.ρ x * Average.density (g.χ l) (g.χ r) x t) :=
  Average.hilbert_exterior s.order s.analytic_deriv s.deriv_limit s.h₀_real s.h₀_re
    s.h₀_exterior (s.derivative_decay.mono inf_le_left) s.left_bound s.right_bound ht

theorem integrable : Integrable s.h₀ := by
  apply (Slit.line_limit s.analytic_deriv.continuousOn {g.χ l, g.χ r} (f := s.h₀) ?_ ?_
    (s.derivative_decay.mono inf_le_left)).1
  · intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact s.deriv_limit x hx.1 hx.2
  · intro x hx
    refine ⟨-2 / 3, by norm_num, ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact s.left_bound
    · exact s.right_bound

end SlitData
end Krzyz.Phase.Graph
end
end

end SourceGraphSlit

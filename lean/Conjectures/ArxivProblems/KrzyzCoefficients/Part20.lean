import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Conjectures.ArxivProblems.KrzyzCoefficients.Part19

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

/- Original module Krzyz.AbelLower. -/
section SourceAbelLower

/-!
# Positive contributions to the Abel integral

We retain the correction term up to twice the first half-period and use
different constant lower bounds for the kernel on the two intervals.
-/

section
noncomputable section

open Set Real MeasureTheory
open Krzyz.Profile (R R_pos R_lt_pi)

namespace Krzyz.Abel

/-- The geometric mean bound on the kernel is used strictly below its
singular endpoint. -/
private lemma kernel_bound {t u b : ℝ} (ht : 0 < t) (htu : t ≤ u) (htb : t < b) :
    2 / √(u + 4) ≤ k b t := by
  have hx : 0 < t + 4 := by positivity
  have hy : 0 < b - t := sub_pos.mpr htb
  have ham : 2 * √(t + 4) * √(b - t) ≤ b + 4 := by
    nlinarith only [sq_nonneg (√(t + 4) - √(b - t)), sq_sqrt hx.le, sq_sqrt hy.le]
  calc
    2 / √(u + 4) ≤ 2 / √(t + 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (sqrt_le_sqrt (add_le_add_left htu 4))
    _ ≤ k b t := by
      unfold k
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      calc
        2 * ((t + 4) * √(b - t)) =
            2 * √(t + 4) * √(b - t) * √(t + 4) := by
              rw [show 2 * √(t + 4) * √(b - t) * √(t + 4) =
                2 * ((√(t + 4))^2 * √(b - t)) by ring, sq_sqrt hx.le]
        _ ≤ _ := mul_le_mul_of_nonneg_right ham (by positivity)

/-- Absorb the regular factor of the kernel into the continuous data. -/
private lemma weighted_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable (fun t => f t * k b t) volume a b := by
  have hc : ContinuousOn (fun t => f t * ((b + 4) / (t + 4))) (Icc a b) := by
    apply hf.mul
    refine continuousOn_const.div (continuousOn_id.add continuousOn_const) ?_
    intro t ht
    have ht' : 0 < t := ha.trans_le ht.1
    change t + 4 ≠ 0
    positivity
  simpa only [k, div_mul_eq_div_div, mul_div_assoc] using
    AbelPrefix.intervalIntegrable_div_sqrt_sub hab hc

private lemma cont_main {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => 2 / t) (Icc a b) := by
  exact continuousOn_const.div continuousOn_id (fun _ ht => (ha.trans_le ht.1).ne')

private lemma cont_correction {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => 2 / t^3) (Icc a b) := by
  exact continuousOn_const.div (continuousOn_id.pow 3)
    (fun _ ht => (pow_pos (ha.trans_le ht.1) 3).ne')

private lemma integral_main :
    (∫ t in R..π, 2 / t) = 2 * log (π / R) := by
  simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul,
    integral_inv_of_pos R_pos pi_pos]

private lemma integral_correction :
    (∫ t in R..(2*π), 2 / t^3) = 1 / R^2 - 1 / (4 * π^2) := by
  have h := integral_zpow (a := R) (b := 2*π) (n := -3)
    (Or.inr ⟨by norm_num, notMem_uIcc_of_lt R_pos (by positivity)⟩)
  norm_num [zpow_neg] at h
  simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul, h]
  ring

/-- Use the sign of s - p before applying the pointwise lower bound on s.
The correction has a smaller weight that can also be used after π. -/
private lemma early_gain {b : ℝ} {s p : ℝ → ℝ}
    (hb : 2 * π ≤ b)
    (hs : ContinuousOn s (Icc R b)) (hp : ContinuousOn p (Icc R b))
    (hslo : ∀ t ∈ Icc R b, 2 / t + 2 / t^3 ≤ s t)
    (hp_le : ∀ t ∈ Icc R π, p t ≤ s t)
    (hpint : (∫ t in R..π, p t) = 1 - log 2) :
    2 / √(π + 4) * (2 * log (π / R) - 1 + log 2) +
      2 / √(2*π + 4) * (∫ t in R..π, 2 / t^3) ≤
        ∫ t in R..π, (s t - p t) * k b t := by
  have hπ : π < 2 * π := by linarith [pi_pos]
  have hπb : π ≤ b := hπ.le.trans hb
  have hr : R ≤ π := R_lt_pi.le
  have hsub : Icc R π ⊆ Icc R b := Icc_subset_Icc le_rfl hπb
  have hmain : IntervalIntegrable (fun t : ℝ => 2 / t) volume R π :=
    (cont_main R_pos).intervalIntegrable_of_Icc hr
  have hcorr : IntervalIntegrable (fun t : ℝ => 2 / t^3) volume R π :=
    (cont_correction R_pos).intervalIntegrable_of_Icc hr
  have hpi : IntervalIntegrable p volume R π :=
    (hp.mono hsub).intervalIntegrable_of_Icc hr
  have hi : IntervalIntegrable (fun t => (s t - p t) * k b t) volume R π :=
    (weighted_integrable R_pos (hr.trans hπb) (hs.sub hp)).mono_set (by
      rw [uIcc_of_le hr, uIcc_of_le (hr.trans hπb)]
      exact hsub)
  let A := 2 / √(π + 4)
  let B := 2 / √(2*π + 4)
  have hA : 0 ≤ A := by unfold A; positivity
  have hAB : B ≤ A := div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (sqrt_le_sqrt (add_le_add_left hπ.le 4))
  have h := intervalIntegral.integral_mono_on hr
    (((hmain.sub hpi).const_mul A).add (hcorr.const_mul B)) hi (by
      intro t ht
      have ht0 : 0 < t := R_pos.trans_le ht.1
      have hk : A ≤ k b t := kernel_bound ht0 ht.2 (ht.2.trans_lt (hπ.trans_le hb))
      calc
        A * (2 / t - p t) + B * (2 / t^3) ≤
            A * (2 / t - p t) + A * (2 / t^3) := add_le_add_right (mul_le_mul_of_nonneg_right hAB (by positivity)) _
        _ = A * (2 / t + 2 / t^3 - p t) := by ring
        _ ≤ A * (s t - p t) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right (hslo t (hsub ht)) _) hA
        _ ≤ k b t * (s t - p t) :=
          mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr (hp_le t ht))
        _ = _ := mul_comm _ _)
  rw [intervalIntegral.integral_add ((hmain.sub hpi).const_mul A) (hcorr.const_mul B),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hmain hpi, integral_main, hpint,
    show 2 * log (π / R) - (1 - log 2) = 2 * log (π / R) - 1 + log 2 by ring] at h
  exact h

/-- On the second interval we discard the nonnegative tail beyond twice π.
The pointwise comparison is on the open interval, so b = 2π is allowed. -/
private lemma late_gain {b : ℝ} {s : ℝ → ℝ}
    (hb : 2 * π ≤ b) (hs : ContinuousOn s (Icc π b))
    (hslo : ∀ t ∈ Icc π b, 2 / t + 2 / t^3 ≤ s t) :
    2 / √(2*π + 4) * (∫ t in π..(2*π), 2 / t^3) ≤
      (∫ t in π..b, s t * k b t) - F b := by
  have hπ : π ≤ 2 * π := by linarith [pi_pos]
  have hπb := hπ.trans hb
  let B := 2 / √(2*π + 4)
  let f := fun t => (s t - 2 / t) * k b t
  have hi : IntervalIntegrable f volume π b :=
    weighted_integrable pi_pos hπb (hs.sub (cont_main pi_pos))
  have hi' : IntervalIntegrable f volume π (2*π) := hi.mono_set (by
    rw [uIcc_of_le hπ, uIcc_of_le hπb]
    exact Icc_subset_Icc le_rfl hb)
  have hcorr : IntervalIntegrable (fun t : ℝ => 2 / t^3) volume π (2*π) :=
    (cont_correction pi_pos).intervalIntegrable_of_Icc hπ
  have hk (t : ℝ) (ht : 0 < t) : 0 ≤ k b t := by
    have hb0 : 0 < b := pi_pos.trans_le hπb
    unfold k
    positivity
  have hpoint (t : ℝ) (ht : t ∈ Icc π b) : 2 / t^3 ≤ s t - 2 / t := by
    exact le_sub_iff_add_le'.mpr (hslo t ht)
  calc
    B * (∫ t in π..(2*π), 2 / t^3) =
        ∫ t in π..(2*π), B * (2 / t^3) :=
      (intervalIntegral.integral_const_mul B (fun t => 2 / t^3)).symm
    _ ≤ ∫ t in π..(2*π), f t := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hπ (hcorr.const_mul B) hi'
      intro t ht
      have ht0 : 0 < t := pi_pos.trans ht.1
      have ht' : t ∈ Icc π b := ⟨ht.1.le, ht.2.le.trans hb⟩
      have hB : B ≤ k b t := kernel_bound ht0 ht.2.le (ht.2.trans_le hb)
      calc
        B * (2 / t^3) ≤ k b t * (s t - 2 / t) :=
          mul_le_mul hB (hpoint t ht') (by positivity) (hk t ht0)
        _ = f t := mul_comm _ _
    _ ≤ ∫ t in π..b, f t := by
      apply intervalIntegral.integral_mono_interval le_rfl hπ hb _ hi
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := pi_pos.trans ht.1
      exact mul_nonneg ((show 0 ≤ 2 / t^3 by positivity).trans
        (hpoint t ⟨ht.1.le, ht.2⟩)) (hk t ht0)
    _ = _ := by
      unfold f F
      simp_rw [sub_mul]
      exact intervalIntegral.integral_sub (weighted_integrable pi_pos hπb hs)
        (weighted_integrable pi_pos hπb (cont_main pi_pos))

/-- Equation (2) of the Abel contour argument. The only numerical input
is the lower bound on the two explicit elementary integrals. -/
theorem J_lower {b : ℝ} {s p : ℝ → ℝ}
    (hb : 2 * π ≤ b)
    (hs : ContinuousOn s (Icc R b)) (hp : ContinuousOn p (Icc R b))
    (hslo : ∀ t ∈ Icc R b, 2 / t + 2 / t^3 ≤ s t)
    (hp_le : ∀ t ∈ Icc R π, p t ≤ s t)
    (hpint : (∫ t in R..π, p t) = 1 - log 2)
    (hnum : 0.14 < 2 / √(π + 4) * (2 * log (π / R) - 1 + log 2) +
      2 / √(2*π + 4) * (1 / R^2 - 1 / (4 * π^2))) :
    0.14 + F b - (∫ t in π..b, p t * k b t) < J s p b := by
  have hπ : π ≤ 2 * π := by linarith [pi_pos]
  have hπb := hπ.trans hb
  have hr := R_lt_pi.le
  have hrb := hr.trans hπb
  have hsub : Icc π b ⊆ Icc R b := Icc_subset_Icc hr le_rfl
  have hs' := hs.mono hsub
  have hp' := hp.mono hsub
  have hc₁ : IntervalIntegrable (fun t : ℝ => 2 / t^3) volume R π :=
    (cont_correction R_pos).intervalIntegrable_of_Icc hr
  have hc₂ : IntervalIntegrable (fun t : ℝ => 2 / t^3) volume π (2*π) :=
    (cont_correction pi_pos).intervalIntegrable_of_Icc hπ
  have gain := add_le_add (early_gain hb hs hp hslo hp_le hpint)
    (late_gain hb hs' (fun t ht => hslo t (hsub ht)))
  rw [add_assoc, ← mul_add, intervalIntegral.integral_add_adjacent_intervals hc₁ hc₂,
    integral_correction] at gain
  have total := hnum.trans_le gain
  have hi₁ : IntervalIntegrable (fun t => (s t - p t) * k b t) volume R π :=
    (weighted_integrable R_pos hrb (hs.sub hp)).mono_set (by
      rw [uIcc_of_le hr, uIcc_of_le hrb]
      exact Icc_subset_Icc le_rfl hπb)
  have hi₂ : IntervalIntegrable (fun t => (s t - p t) * k b t) volume π b :=
    weighted_integrable pi_pos hπb (hs'.sub hp')
  have split :
      (∫ t in π..b, (s t - p t) * k b t) =
      (∫ t in π..b, s t * k b t) - (∫ t in π..b, p t * k b t) := by
    simp_rw [sub_mul]
    exact intervalIntegral.integral_sub (weighted_integrable pi_pos hπb hs')
      (weighted_integrable pi_pos hπb hp')
  unfold J
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, split]
  linarith only [total]

end Krzyz.Abel
end
end

end SourceAbelLower

/- Original module Krzyz.AbelF. -/
section SourceAbelF

/-!
# Closed form and monotonicity of the positive Abel contribution

For the integral F giving the positive contribution in the contour estimate,
we integrate both terms of the fraction decomposition using continuous primitives with
nonnegative derivative in the open interval. To prove strict increase we
differentiate the resulting expression in b and compare the two integrals.
-/

open Set MeasureTheory Real

section

noncomputable section
namespace Krzyz.Abel

/-- Real inverse hyperbolic tangent, used on the open unit interval. -/
def atanh (x : ℝ) : ℝ := Real.log ((1 + x) / (1 - x)) / 2

variable {b c t : ℝ}

private def part (b c t : ℝ) := 1 / (2 * (t + c) * √(b - t))

private def A (b c t : ℝ) :=
  (log (√(b + c) + √(b - t)) - log (√(t + c))) / √(b + c)

private theorem hasDerivAt_neg_A (hc : 0 ≤ c) (ht : t ∈ Ioo π b) :
    HasDerivAt (fun x => -A b c x) (part b c t) t := by
  have ht' := lt_trans pi_pos ht.1
  have hbc : 0 < b + c := by linarith [ht.2]
  have htc : 0 < t + c := by linarith
  have hbt := sub_pos.mpr ht.2
  have hd : 0 < √(b + c) := sqrt_pos.mpr hbc
  have hu : 0 < √(t + c) := sqrt_pos.mpr htc
  have hs : 0 < √(b - t) := sqrt_pos.mpr hbt
  have hf := (((hasDerivAt_id' t).const_sub b).sqrt hbt.ne').const_add (√(b + c))
  have hg := ((hasDerivAt_id' t).add_const c).sqrt htc.ne'
  have hlog := (hf.log (add_pos hd hs).ne').sub (hg.log hu.ne')
  convert (hlog.div_const (√(b + c))).neg using 1
  · rfl
  unfold part
  field_simp
  rw [sq_sqrt htc.le]
  nlinarith [sq_sqrt hbc.le, sq_sqrt hbt.le]

private theorem part_integral (hb : π ≤ b) (hc : 0 ≤ c) :
    IntervalIntegrable (part b c) volume π b ∧
    (∫ t in π..b, part b c t) = A b c π := by
  have hbc : 0 < b + c := by linarith [pi_pos]
  have hf : ContinuousOn (fun t => -A b c t) (Icc π b) := by
    have h₁ : ContinuousOn (fun t => √(b + c) + √(b - t)) (Icc π b) :=
      continuousOn_const.add (continuousOn_const.sub continuousOn_id).sqrt
    have h₂ : ContinuousOn (fun t => √(t + c)) (Icc π b) :=
      (continuousOn_id.add continuousOn_const).sqrt
    refine (((h₁.log ?_).sub (h₂.log ?_)).div_const _).neg
    · intro t _
      exact (add_pos_of_pos_of_nonneg (sqrt_pos.mpr hbc) (sqrt_nonneg _)).ne'
    · intro t ht
      exact (sqrt_pos.mpr (show 0 < t + c by linarith [ht.1, pi_pos])).ne'
  have hd := fun t (ht : t ∈ Ioo π b) => hasDerivAt_neg_A hc ht
  have hi : IntervalIntegrable (part b c) volume π b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
    apply intervalIntegral.integrableOn_deriv_of_nonneg hf hd
    intro t ht
    have ht' := lt_trans pi_pos ht.1
    unfold part
    positivity
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hf hd hi]
  simp [A]

private theorem parts (hb : π ≤ b) :
    EqOn (fun t => 2 / t * k b t)
      (fun t => (b + 4) * (part b 0 t - part b 4 t)) (uIcc π b) := by
  rw [uIcc_of_le hb]
  intro t ht
  have ht' := lt_of_lt_of_le pi_pos ht.1
  rcases ht.2.eq_or_lt with rfl | htb
  · simp [part, k]
  · have hs := sqrt_pos.mpr (sub_pos.mpr htb)
    simp only [part, k, add_zero]
    field_simp
    ring

/-- The square root singularity at the right endpoint is integrable. -/
theorem intervalIntegrable_F (hb : π ≤ b) :
    IntervalIntegrable (fun t => 2 / t * k b t) volume π b := by
  have h := ((part_integral hb (c := 0) le_rfl).1.sub
    (part_integral hb (c := 4) (by norm_num)).1).const_mul (b + 4)
  exact h.congr ((parts hb).symm.mono uIoc_subset_uIcc)

private theorem F_A (hb : π ≤ b) : F b = (b + 4) * (A b 0 π - A b 4 π) := by
  obtain ⟨hi, hi'⟩ := part_integral hb (c := 0) le_rfl
  obtain ⟨hj, hj'⟩ := part_integral hb (c := 4) (by norm_num)
  rw [F, intervalIntegral.integral_congr (parts hb), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hi hj, hi', hj']

private theorem A_atanh (hb : π ≤ b) (hc : 0 ≤ c) :
    A b c π = atanh (√((b - π) / (b + c))) / √(b + c) := by
  have hbc : 0 < b + c := by linarith [pi_pos]
  have hpc : 0 < π + c := by linarith [pi_pos]
  have hbp := sub_nonneg.mpr hb
  have hd := sqrt_pos.mpr hbc
  have hu := sqrt_pos.mpr hpc
  have hpos := add_pos_of_pos_of_nonneg hd (sqrt_nonneg (b - π))
  have hlt : √(b - π) < √(b + c) := sqrt_lt_sqrt hbp (by linarith)
  have hlt' : √(b - π) / √(b + c) < 1 := (div_lt_one hd).mpr hlt
  have hsq : (1 + √(b - π) / √(b + c)) / (1 - √(b - π) / √(b + c)) =
      ((√(b + c) + √(b - π)) / √(π + c)) ^ 2 := by
    have hn := sub_pos.mpr hlt'
    field_simp
    nlinarith [sq_sqrt hpc.le, sq_sqrt hbc.le, sq_sqrt hbp]
  unfold A atanh
  rw [sqrt_div hbp, hsq, log_pow, log_div hpos.ne' hu.ne']
  push_cast
  ring

/-- Closed form of the Abel contribution, used for the two numerical bounds. -/
theorem F_eq (hb : 2 * π ≤ b) :
    F b = (b + 4) * (atanh (√(1 - π / b)) / √b -
      atanh (√((b - π) / (b + 4))) / √(b + 4)) := by
  have hp : π ≤ b := by linarith [pi_pos]
  have hb' : 0 < b := lt_of_lt_of_le pi_pos hp
  rw [F_A hp, A_atanh hp (c := 0) le_rfl, A_atanh hp (c := 4) (by norm_num), add_zero, sub_div, div_self hb'.ne']

private theorem hasDerivAt_A (hb : π < b) (hc : 0 ≤ c) :
    HasDerivAt (fun y => A y c π) ((1 / √(b - π) - A b c π) / (2 * (b + c))) b := by
  have hbc : 0 < b + c := by linarith [pi_pos]
  have hbp := sub_pos.mpr hb
  have hd := sqrt_pos.mpr hbc
  have hs := sqrt_pos.mpr hbp
  have h₁ := ((hasDerivAt_id' b).add_const c).sqrt hbc.ne'
  have h₂ := ((hasDerivAt_id' b).sub_const π).sqrt hbp.ne'
  have hlog := ((h₁.add h₂).log (add_pos hd hs).ne').sub_const (log (√(π + c)))
  convert hlog.div h₁ hd.ne' using 1
  · rfl
  simp only [Pi.add_apply, A]
  field_simp
  rw [sq_sqrt hbc.le]
  ring

private theorem compare (hb : π < b) : (b + 4) * A b 4 π ≤ b * A b 0 π := by
  obtain ⟨hi, hi'⟩ := part_integral hb.le (c := 0) le_rfl
  obtain ⟨hj, hj'⟩ := part_integral hb.le (c := 4) (by norm_num)
  rw [← hi', ← hj', ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hb.le (hj.const_mul _) (hi.const_mul _)
  intro t ht
  have ht' := lt_of_lt_of_le pi_pos ht.1
  rcases ht.2.eq_or_lt with rfl | htb
  · simp [part]
  · have hs := sqrt_pos.mpr (sub_pos.mpr htb)
    simp only [part, add_zero]
    field_simp
    linarith

/-- A coarse logarithmic estimate suffices for the sign of the derivative. -/
private theorem A_bound (hb : π < b) : 4 * √(b - π) * A b 0 π < b + 4 := by
  have hb' := lt_trans pi_pos hb
  have hd := sqrt_pos.mpr hb'
  have hs := sqrt_pos.mpr (sub_pos.mpr hb)
  have hp := sqrt_pos.mpr pi_pos
  have hd' : √(b - π) < √b := sqrt_lt_sqrt (sub_nonneg.mpr hb.le) (by linarith [pi_pos])
  have hlog := log_le_sub_one_of_pos (div_pos (add_pos hd hs) hp)
  have hlog' : log ((√b + √(b - π)) / √π) < (b + 4) / 4 := by
    apply hlog.trans_lt
    have hp' : 3 / 2 < √π := (lt_sqrt (by norm_num)).mpr (by linarith [pi_gt_three])
    have h : 8 * √b < (b + 8) * √π := by
      have H := mul_lt_mul_of_pos_left hp' (show 0 < b + 8 by linarith)
      nlinarith [sq_nonneg (√b - 8 / 3), sq_sqrt hb'.le]
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hp]
    linarith
  simp only [A, add_zero]
  rw [← log_div (add_pos hd hs).ne' hp.ne', ← mul_div_assoc, div_lt_iff₀ hd]
  calc
    _ < 4 * √(b - π) * ((b + 4) / 4) :=
      mul_lt_mul_of_pos_left hlog' (by positivity)
    _ = (b + 4) * √(b - π) := by ring
    _ < _ := mul_lt_mul_of_pos_left hd' (by positivity)

theorem deriv_F_pos (hb : π < b) : 0 < deriv F b := by
  have hb' := lt_trans pi_pos hb
  have hs := sqrt_pos.mpr (sub_pos.mpr hb)
  have h₀ := hasDerivAt_A hb (c := 0) le_rfl
  have h₄ := hasDerivAt_A hb (c := 4) (by norm_num)
  have hd := ((hasDerivAt_id' b).add_const 4).mul (h₀.sub h₄)
  have hd' := hd.congr_of_eventuallyEq (f₁ := F) (by
    filter_upwards [lt_mem_nhds hb] with y hy
    exact F_A hy.le)
  rw [hd'.deriv]
  calc
    0 < 2 * (b + 4 - 4 * √(b - π) * A b 0 π) / (b * (b + 4) * √(b - π)) +
        (b * A b 0 π - (b + 4) * A b 4 π) / (2 * (b + 4)) := add_pos_of_pos_of_nonneg
        (div_pos (mul_pos (by norm_num) (sub_pos.mpr (A_bound hb))) (by positivity))
        (div_nonneg (sub_nonneg.mpr (compare hb)) (by positivity))
    _ = _ := by
      simp only [Pi.sub_apply, add_zero]
      field_simp
      ring

/-- Strict increase on the full range needed for the two endpoint bounds. -/
theorem strictMonoOn_F : StrictMonoOn F (Ici (2 * π)) := by
  have hpos : ∀ b ∈ Ici (2 * π), 0 < deriv F b := by
    intro b hb
    exact deriv_F_pos (lt_of_lt_of_le (show π < 2 * π by linarith [pi_pos]) hb)
  refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
  · intro b hb
    exact (differentiableAt_of_deriv_ne_zero (hpos b hb).ne').continuousAt.continuousWithinAt
  · exact fun b hb => hpos b (interior_subset hb)

end Krzyz.Abel
end
end

end SourceAbelF

/- Original module Krzyz.AbelNumerics. -/
section SourceAbelNumerics

/-!
# Numerical lower bounds in the Abel contour estimate

The positive contributions in the contour argument use a logarithmic
closed form at two values of b. We only assume that identity for the
bounds on F. All decimals below are exact rationals. Comparisons of
logarithms are reduced to estimates on the exponential series.
-/

open Real
open Krzyz.Profile (R R_pos)
section
noncomputable section
namespace Krzyz.Abel

private lemma exp_two_upper : exp 2 < 7.38906 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
  exact (mul_self_lt_mul_self (exp_pos 1).le exp_one_lt_d9).trans (by norm_num)

/-- Lower comparison for the first logarithm at 2π. -/
private lemma exp_lower_arg_two_pi :
    exp (0.8813 * 2) < (1 + 0.7071) / (1 - 0.7071) := by
  rw [show (0.8813 : ℝ) * 2 = 2 - 0.2374 by norm_num, exp_sub, div_lt_iff₀ (exp_pos _)]
  refine exp_two_upper.trans_le ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_exp_of_nonneg (x := 0.2374) (by norm_num) 5) (by norm_num))
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Upper comparison for the second logarithm at 2π. -/
private lemma exp_upper_arg_two_pi :
    (1 + 0.5528) / (1 - 0.5528) < exp (0.6225 * 2) := by
  rw [show (0.6225 : ℝ) * 2 = 1 + 0.245 by norm_num, exp_add]
  refine lt_of_lt_of_le ?_ (mul_le_mul exp_one_gt_d9.le
    (sum_le_exp_of_nonneg (x := 0.245) (by norm_num) 5) (by positivity) (exp_pos _).le)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Lower comparison for the first logarithm at 7.5. -/
private lemma exp_lower_arg_75 :
    exp (1.0016 * 2) < (1 + 0.7623) / (1 - 0.7623) := by
  rw [show (1.0016 : ℝ) * 2 = 2 + 0.0032 by norm_num, exp_add]
  refine lt_of_le_of_lt (mul_le_mul exp_two_upper.le
    (exp_bound_div_one_sub_of_interval (x := 0.0032) (by norm_num) (by norm_num))
    (exp_pos _).le (by norm_num)) ?_
  norm_num

/-- Upper comparison for the second logarithm at 7.5. -/
private lemma exp_upper_arg_75 :
    (1 + 0.61564) / (1 - 0.61564) < exp (0.7180 * 2) := by
  rw [show (0.7180 : ℝ) * 2 = 1 + 0.436 by norm_num, exp_add]
  refine lt_of_lt_of_le ?_ (mul_le_mul exp_one_gt_d9.le
    (sum_le_exp_of_nonneg (x := 0.436) (by norm_num) 6) (by positivity) (exp_pos _).le)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma lower_term {x b u c d : ℝ} (hc : 0 ≤ c)
    (hxu : u ≤ √x) (hx : √x < 1) (hb : 0 < b) (hd : √b ≤ d)
    (he : exp (c * 2) < (1 + u) / (1 - u)) :
    c / d < log ((1 + √x) / (1 - √x)) / 2 / √b := by
  have hx' := sub_pos.mpr hx
  have h : c < log ((1 + √x) / (1 - √x)) / 2 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), lt_log_iff_exp_lt (by positivity)]
    exact he.trans_le (div_le_div₀ (by positivity) (by linarith) hx' (by linarith))
  exact div_lt_div₀ h hd (hc.trans h.le) (sqrt_pos_of_pos hb)

private lemma upper_term {x b v c d : ℝ} (hv : v < 1) (hc : 0 ≤ c)
    (hxv : √x ≤ v) (hd : 0 < d) (hb : d ≤ √b)
    (he : (1 + v) / (1 - v) < exp (c * 2)) :
    log ((1 + √x) / (1 - √x)) / 2 / √b < c / d := by
  have hx' := sub_pos.mpr (hxv.trans_lt hv)
  have h : log ((1 + √x) / (1 - √x)) / 2 < c := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), log_lt_iff_lt_exp (by positivity)]
    exact lt_of_le_of_lt (div_le_div₀ (by linarith [sqrt_nonneg x])
      (by linarith) (sub_pos.mpr hv) (by linarith)) he
  exact div_lt_div₀ h hb hc hd

section ClosedForm

variable (hF : ∀ {b : ℝ}, 2 * π ≤ b → F b = (b + 4) *
  (log ((1 + √(1 - π / b)) / (1 - √(1 - π / b))) / 2 / √b -
    log ((1 + √((b - π) / (b + 4))) / (1 - √((b - π) / (b + 4)))) / 2 / √(b + 4)))

include hF

/-- The explicit rational estimate before rounding down to 1.6. -/
theorem F_two_pi_numeric :
    10.28 * (0.8813 / 2.5067 - 0.6225 / 3.2067) < F (2 * π) := by
  have hu : 1 - π / (2 * π) = 1 / 2 := by field_simp; ring
  rw [hF le_rfl, hu, show 2 * π - π = π by ring]
  have hs : √(2 * π) ≤ 2.5067 := by
    rw [sqrt_le_iff]
    exact ⟨by norm_num, by linarith [pi_lt_d4]⟩
  have ht : 3.2067 ≤ √(2 * π + 4) := by
    rw [le_sqrt (by norm_num) (by positivity)]
    linarith [pi_gt_d4]
  have hv : √(π / (2 * π + 4)) ≤ 0.5528 := by
    rw [sqrt_le_iff, div_le_iff₀ (by positivity)]
    exact ⟨by norm_num, by linarith [pi_lt_d4]⟩
  have hx : 0.7071 ≤ √(1 / 2) := by
    rw [le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h₁ := lower_term (by norm_num) hx ((sqrt_lt' (by norm_num)).mpr (by norm_num))
    (by positivity) hs exp_lower_arg_two_pi
  have h₂ := upper_term (by norm_num) (by norm_num) hv (by norm_num) ht exp_upper_arg_two_pi
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (show 10.28 ≤ 2 * π + 4 by linarith [pi_gt_d2]) (by norm_num))
    (mul_lt_mul_of_pos_left (sub_lt_sub h₁ h₂) (by positivity))

theorem F_two_pi_gt : 1.6 < F (2 * π) :=
  lt_trans (by norm_num) (F_two_pi_numeric hF)

/-- The explicit rational estimate before rounding down to 1.76. -/
theorem F_75_numeric :
    11.5 * (1.0016 / 2.7387 - 0.7180 / 3.3911) < F 7.5 := by
  rw [hF (by linarith [pi_lt_d2]), show (7.5 : ℝ) + 4 = 11.5 by norm_num]
  have hs : √(7.5) ≤ 2.7387 := by rw [sqrt_le_iff]; norm_num
  have ht : 3.3911 ≤ √(11.5) := by
    rw [le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hv : √((7.5 - π) / 11.5) ≤ 0.61564 := by
    rw [sqrt_le_iff, div_le_iff₀ (by norm_num)]
    exact ⟨by norm_num, by linarith [pi_gt_d4]⟩
  have hπ : π / 7.5 ≤ 0.41888 := by
    rw [div_le_iff₀ (by norm_num)]
    linarith [pi_lt_d4]
  have hx : 0.7623 ≤ √(1 - π / 7.5) := by
    rw [le_sqrt (by norm_num) (by linarith only [hπ])]
    linarith only [hπ]
  have hu : √(1 - π / 7.5) < 1 := by
    rw [sqrt_lt' (by norm_num)]
    linarith only [show 0 < π / 7.5 by positivity]
  have h₁ := lower_term (by norm_num) hx hu (by norm_num) hs exp_lower_arg_75
  have h₂ := upper_term (by norm_num) (by norm_num) hv (by norm_num) ht exp_upper_arg_75
  exact mul_lt_mul_of_pos_left (sub_lt_sub h₁ h₂) (by norm_num)

theorem F_75_gt : 1.76 < F 7.5 :=
  lt_trans (by norm_num) (F_75_numeric hF)

end ClosedForm

private lemma log_pi_div_R : 0.2 < log (π / R) := by
  rw [lt_log_iff_exp_lt (div_pos pi_pos R_pos)]
  refine lt_trans (b := 1.222) ?_ ?_
  · refine lt_of_le_of_lt (exp_bound' (by norm_num) (by norm_num) (n := 4) (by norm_num)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · rw [lt_div_iff₀ R_pos, R]
    linarith [pi_gt_d4]

/-- A lower bound for the part on [R,π] and the correction on [π,2π].
This estimate does not require the closed form for F. -/
theorem positive_correction_gt :
    0.14 < 2 / √(π + 4) * (2 * log (π / R) - 1 + log 2) +
      2 / √(2 * π + 4) * (1 / R ^ 2 - 1 / (4 * π ^ 2)) := by
  have hs : 2 / 2.68 < 2 / √(π + 4) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    rw [sqrt_lt' (by norm_num)]
    linarith [pi_lt_d2]
  have ht : 2 / 3.21 < 2 / √(2 * π + 4) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    rw [sqrt_lt' (by norm_num)]
    linarith [pi_lt_d4]
  have hlog : 0.093 < 2 * log (π / R) - 1 + log 2 := by
    linarith [log_pi_div_R, log_two_gt_d9]
  have hR : R ^ 2 < 2.571 ^ 2 := by
    rw [sq, sq]
    exact mul_self_lt_mul_self R_pos.le (by unfold R; linarith [pi_lt_d4])
  have hπ : 4 * 3.14 ^ 2 < 4 * π ^ 2 := by
    rw [sq, sq]
    exact mul_lt_mul_of_pos_left (mul_self_lt_mul_self (by norm_num) pi_gt_d2) (by norm_num)
  have hcorr : 0.125 < 1 / R ^ 2 - 1 / (4 * π ^ 2) := by
    exact lt_trans (by norm_num) (sub_lt_sub
      (one_div_lt_one_div_of_lt (pow_pos R_pos 2) hR)
      (one_div_lt_one_div_of_lt (by norm_num) hπ))
  exact lt_trans (by norm_num) (add_lt_add
    (mul_lt_mul hs hlog.le (by norm_num) (by positivity))
    (mul_lt_mul ht hcorr.le (by norm_num) (by positivity)))

end Krzyz.Abel
end
end

end SourceAbelNumerics

/- Original module Krzyz.AbelShort. -/
section SourceAbelShort

/-! # The first part of the next period

For `2π ≤ b ≤ 15/2`, the half-period preceding `2π` contributes more than
two to the integral of `-p k`. The loss after `2π` is less than `31/10`.
We keep the endpoint singularity in the integrable factor `1 / √(b - t)`.
-/

open Set Real MeasureTheory intervalIntegral
section
noncomputable section
namespace Krzyz.Abel

variable {p : ℝ → ℝ} {a b d : ℝ}

/-- The upper tangent estimate needed on the short final interval. -/
theorem upper_of_deriv_le (hc : Continuous p) (ho : Function.Odd p)
    (hd : DifferentiableOn ℝ p (Ioo 0 π)) (hbound : ∀ t ∈ Ioo 0 π, deriv p t ≤ 3 / 2) :
    ∀ t ∈ Icc 0 π, p t ≤ 3 / 2 * t := by
  have hz : p 0 = 0 := by
    have he := ho 0
    rw [neg_zero] at he
    linarith
  intro t ht
  rcases ht.1.eq_or_lt with he | ht0
  · simp [← he, hz]
  have hsub : Ioo 0 t ⊆ Ioo 0 π := Ioo_subset_Ioo le_rfl ht.2
  obtain ⟨u, hu, hu'⟩ := exists_deriv_eq_slope p ht0 hc.continuousOn (hd.mono hsub)
  have h := hbound u (hsub hu)
  rwa [hu', hz, sub_zero, sub_zero, div_le_iff₀ ht0] at h

private theorem integrable_div_sqrt_sub {f : ℝ → ℝ}
    (had : a ≤ d) (hdb : d ≤ b) (hf : ContinuousOn f (Icc a d)) :
    IntervalIntegrable (fun t => f t / √(b - t)) volume a d := by
  have hi := (intervalIntegrable_rpow' (a := b - a) (b := b - d)
    (show -1 < -(1 / 2 : ℝ) by norm_num)).comp_sub_left b
  simp only [sub_sub_cancel] at hi
  have hf' : ContinuousOn f (uIcc a d) := by rwa [uIcc_of_le had]
  refine IntervalIntegrable.congr ?_ (hi.continuousOn_mul hf')
  intro t ht
  rw [uIoc_of_le had] at ht
  simp only [rpow_neg (sub_nonneg.mpr (ht.2.trans hdb)), sqrt_eq_rpow, div_eq_mul_inv]

private theorem integrable_mul_k (hc : Continuous p) (ha : 0 ≤ a) (had : a ≤ d) (hdb : d ≤ b) :
    IntervalIntegrable (fun t => p t * k b t) volume a d := by
  have hf : ContinuousOn (fun t => p t * ((b + 4) / (t + 4))) (Icc a d) := by
    have hden : ContinuousOn (fun t : ℝ => t + 4) (Icc a d) :=
      (continuous_id.add continuous_const).continuousOn
    have hne : ∀ t ∈ Icc a d, t + 4 ≠ 0 := by
      intro t ht
      linarith [ht.1]
    exact hc.continuousOn.mul (continuousOn_const.div hden hne)
  simpa only [k, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using
    integrable_div_sqrt_sub had hdb hf

/-- A cubic bound for the denominator on the short range.
For `u = √(b - t) ≥ 4/3`, use
`4(b+4) - 3(t+4)u = (8-b)(3u-4) + 3(u-2)^2(u+4)`. -/
private theorem three_quarters_le_k {t : ℝ} (ht : 0 ≤ t) (htb : t < b) (hb : b ≤ 8) :
    3 / 4 ≤ k b t := by
  let u := √(b - t)
  have hu : 0 < u := sqrt_pos.2 (sub_pos.mpr htb)
  have hs : u ^ 2 = b - t := sq_sqrt (sub_nonneg.mpr htb.le)
  unfold k
  rw [le_div_iff₀ (mul_pos (by linarith) hu)]
  change 3 / 4 * ((t + 4) * u) ≤ b + 4
  rcases le_total u (4 / 3) with h | h
  · linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ t + 4 by linarith)]
  · have h₁ : 0 ≤ (8 - b) * (3 * u - 4) := mul_nonneg (by linarith) (by linarith)
    have h₂ : 0 ≤ (u - 2) ^ 2 * (u + 4) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith only [h₁, h₂, congrArg (fun z => z * u) hs]

private theorem first_half_bound (hc : Continuous p) (ho : Function.Odd p)
    (hp : Function.Periodic p (2 * π))
    (hlow : ∀ t ∈ Icc 0 π, exp 1 / 2 * sin t ≤ p t)
    (hb : b ∈ Icc (2 * π) (15 / 2)) :
    (∫ t in π..2 * π, p t * k b t) < -2 := by
  have hπ : π ≤ 2 * π := by linarith [pi_pos]
  have hsin : IntervalIntegrable (fun t => 3 / 4 * (exp 1 / 2) * sin t) volume π (2 * π) :=
    (continuous_const.mul continuous_sin).intervalIntegrable _ _
  have h := integrable_mul_k hc pi_pos.le hπ hb.1
  refine lt_of_le_of_lt (integral_mono_on_of_le_Ioo hπ h hsin ?_) ?_
  · intro t ht
    have hu : 2 * π - t ∈ Icc 0 π := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hl := hlow _ hu
    have hz : 0 ≤ p (2 * π - t) :=
      (mul_nonneg (by positivity) (sin_nonneg_of_mem_Icc hu)).trans hl
    rw [hp.sub_eq', ho t, sin_two_pi_sub] at hl
    rw [hp.sub_eq', ho t] at hz
    have hk := three_quarters_le_k (pi_pos.le.trans ht.1.le)
      (ht.2.trans_le hb.1) (by linarith [hb.2])
    linarith only [hl, mul_le_mul_of_nonpos_left hk (neg_nonneg.mp hz)]
  · rw [intervalIntegral.integral_const_mul, integral_sin, cos_pi, cos_two_pi]
    linarith [exp_one_gt_d9]

private theorem integral_linear_div_sqrt (hab : a ≤ b) :
    (∫ t in a..b, (t - a) / √(b - t)) = 4 / 3 * (b - a) * √(b - a) := by
  let g : ℝ → ℝ := fun t => 2 / 3 * (3 * a - 2 * b - t) * √(b - t)
  have hc : ContinuousOn g (Icc a b) := by unfold g; fun_prop
  have hi : IntervalIntegrable (fun t => (t - a) / √(b - t)) volume a b :=
    integrable_div_sqrt_sub hab le_rfl (by fun_prop)
  have hd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt g ((t - a) / √(b - t)) t := by
    have hbt : 0 < b - t := sub_pos.mpr ht.2
    have hs : 0 < √(b - t) := sqrt_pos.mpr hbt
    have h₁ : HasDerivAt (fun x => 3 * a - 2 * b - x) (-1) t :=
      (hasDerivAt_id' t).const_sub _
    have h₂ : HasDerivAt (fun x => b - x) (-1) t := (hasDerivAt_id' t).const_sub _
    have h := (h₁.const_mul (2 / 3 : ℝ)).mul (h₂.sqrt hbt.ne')
    convert h using 1
    field_simp
    nlinarith [sq_sqrt hbt.le]
  rw [integral_eq_sub_of_hasDerivAt_of_le hab hc hd hi]
  simp only [g, sub_self, sqrt_zero]
  ring

private theorem final_point_bound (hp : Function.Periodic p (2 * π))
    (hup : ∀ t ∈ Icc 0 π, p t ≤ 3 / 2 * t) (hb : b ≤ 15 / 2)
    {t : ℝ} (ht : t ∈ Ioo (2 * π) b) :
    p t * k b t ≤ 27 / 16 * ((t - 2 * π) / √(b - t)) := by
  have hu : t - 2 * π ∈ Icc 0 π :=
    ⟨sub_nonneg.mpr ht.1.le, by linarith [pi_gt_three, ht.2]⟩
  have h := hup _ hu
  rw [hp.sub_eq] at h
  have ht0 : 0 < t := two_pi_pos.trans ht.1
  have hb0 : 0 < b := ht0.trans ht.2
  have hk : (b + 4) / (t + 4) ≤ 9 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [pi_gt_d2, ht.1]
  calc
    p t * k b t = (p t * ((b + 4) / (t + 4))) / √(b - t) := by
      simp only [k, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm]
    _ ≤ (3 / 2 * (t - 2 * π) * (9 / 8)) / √(b - t) :=
      div_le_div_of_nonneg_right
        (mul_le_mul h hk (by positivity) (mul_nonneg (by norm_num) hu.1)) (sqrt_nonneg _)
    _ = _ := by ring

private theorem final_half_bound (hc : Continuous p) (hp : Function.Periodic p (2 * π))
    (hup : ∀ t ∈ Icc 0 π, p t ≤ 3 / 2 * t) (hb : b ∈ Icc (2 * π) (15 / 2)) :
    (∫ t in 2 * π..b, p t * k b t) < 31 / 10 := by
  have h := integrable_mul_k hc two_pi_pos.le hb.1 le_rfl
  have hi : IntervalIntegrable (fun t => (t - 2 * π) / √(b - t)) volume (2 * π) b :=
    integrable_div_sqrt_sub hb.1 le_rfl (by fun_prop)
  refine lt_of_le_of_lt (integral_mono_on_of_le_Ioo hb.1 h (hi.const_mul (27 / 16))
    (fun _ ht => final_point_bound hp hup hb.2 ht)) ?_
  rw [intervalIntegral.integral_const_mul, integral_linear_div_sqrt hb.1]
  have hd : b - 2 * π ≤ 11 / 9 := by linarith [pi_gt_d2, hb.2]
  have hs : √(b - 2 * π) ≤ 10 / 9 := by
    rw [sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  linarith only [mul_le_mul hd hs (sqrt_nonneg _) (by norm_num)]

/-- The short-range bound in the contour estimate. It requires only the
pointwise sine and linear bounds on the first half-period. -/
theorem neg_integral_p_short (hc : Continuous p) (ho : Function.Odd p)
    (hp : Function.Periodic p (2 * π))
    (hlow : ∀ t ∈ Icc 0 π, exp 1 / 2 * sin t ≤ p t)
    (hup : ∀ t ∈ Icc 0 π, p t ≤ 3 / 2 * t)
    (hb : b ∈ Icc (2 * π) (15 / 2)) :
    -(11 / 10 : ℝ) < -(∫ t in π..b, p t * k b t) := by
  have hi := integrable_mul_k hc pi_pos.le (show π ≤ 2 * π by linarith [pi_pos]) hb.1
  have hj := integrable_mul_k hc two_pi_pos.le hb.1 le_rfl
  rw [← integral_add_adjacent_intervals hi hj]
  linarith only [first_half_bound hc ho hp hlow hb, final_half_bound hc hp hup hb]

end Krzyz.Abel
end
end

end SourceAbelShort

/- Original module Krzyz.AbelSine. -/
section SourceAbelSine

/-!
# The real sine estimates in the Abel contour argument

The small inverse branch satisfies a lower bound on its sine.
On the large branch the integral from the right endpoint of the
model interval to π has a closed form. We change variables in the
forward direction so that no inverse derivative at the endpoint
is needed.
-/

open Set MeasureTheory Real
open Krzyz.Profile (R R_pos R_lt_pi)
section
noncomputable section
namespace Krzyz.Abel

/-! ## Lower bound along the small branch -/

/-- The comparison with the cotangent after multiplication by `sin x`.
The resulting function extends smoothly through zero. -/
lemma sin_comparison {x : ℝ} (hx : 0 < x) (hπ : x ≤ π / 2) :
    0 < (x ^ 2 - 2) * sin x + 2 * x * cos x := by
  let f (y : ℝ) := (y ^ 2 - 2) * sin y + 2 * y * cos y
  have hd (y : ℝ) : HasDerivAt f (y ^ 2 * cos y) y := by
    have h := hasDerivAt_id' y
    convert ((((h.fun_pow 2).sub_const 2).fun_mul (hasDerivAt_sin y)).fun_add
      ((h.const_mul 2).fun_mul (hasDerivAt_cos y))) using 1
    norm_num
    ring
  have hm : StrictMonoOn f (Icc 0 (π / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y _ =>
      (hd y).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro y hy
    rw [(hd y).deriv]
    exact mul_pos (sq_pos_of_pos hy.1)
      (cos_pos_of_mem_Ioo ⟨by linarith [hy.1, pi_pos], hy.2⟩)
  have h0 : f 0 = 0 := by simp [f]
  exact h0 ▸ hm (left_mem_Icc.mpr (by positivity)) (show x ∈ Icc 0 (π / 2) from ⟨hx.le, hπ⟩) hx

lemma cot_half_mul_sin {x : ℝ} (hx : 0 < x) (hπ : x ≤ π) :
    cot (x / 2) * sin x = 1 + cos x := by
  have hs := (sin_pos_of_pos_of_lt_pi (show 0 < x / 2 by positivity)
    (by linarith [pi_pos])).ne'
  have h : 2 * (x / 2) = x := by ring
  have hd := sin_two_mul (x / 2)
  have hc := cos_two_mul (x / 2)
  rw [h] at hd hc
  rw [cot_eq_cos_div_sin, hd, hc]
  field_simp
  ring

theorem sin_lower_strict {t ξ : ℝ} (ht : R ≤ t) (hξ : 0 < ξ) (hπ : ξ ≤ π / 2)
    (he : t = ξ + cot (ξ / 2)) : 2 / t + 2 / t ^ 3 < sin ξ := by
  have ht0 := R_pos.trans_le ht
  have hs := sin_pos_of_pos_of_lt_pi hξ (by linarith [pi_pos])
  have hts : t * sin ξ = ξ * sin ξ + (1 + cos ξ) := by
    rw [he, add_mul, cot_half_mul_sin hξ (by linarith [pi_pos])]
  have hid : (t * (t * sin ξ - 2) - sin ξ) * sin ξ =
      ((ξ ^ 2 - 2) * sin ξ + 2 * ξ * cos ξ) * sin ξ := by
    linear_combination
      (t * sin ξ + ξ * sin ξ - 1 + cos ξ) * hts + sin_sq_add_cos_sq ξ
  have hbound : sin ξ < t * (t * sin ξ - 2) := by
    apply sub_pos.mp
    apply pos_of_mul_pos_left _ hs.le
    rw [hid]
    exact mul_pos (sin_comparison hξ hπ) hs
  have htwo : 2 < t * sin ξ := by
    exact sub_pos.mp (pos_of_mul_pos_right (hs.trans hbound) ht0.le)
  have h := htwo.trans (mul_lt_mul_of_pos_left hbound ht0)
  field_simp
  linarith

theorem sin_lower {t ξ : ℝ} (ht : R ≤ t) (hξ : 0 < ξ) (hπ : ξ ≤ π / 2)
    (he : t = ξ + cot (ξ / 2)) : 2 / t + 2 / t ^ 3 ≤ sin ξ :=
  (sin_lower_strict ht hξ hπ he).le

/-! ## The forward phase and its large branch -/

/-- The real phase on each of the two branches. -/
def realPhase (x : ℝ) : ℝ := x + cot (x / 2)

theorem Q_ofReal (x : ℝ) : Phase.Q Profile.atoms 1 x = (realPhase x : ℂ) := by
  rw [Profile.Q_eq, realPhase]
  push_cast
  rfl

theorem realPhase_half_pi : realPhase (π / 2) = R := by
  apply Complex.ofReal_injective
  rw [← Q_ofReal, Profile.Q_pi_div_two]

theorem realPhase_pi : realPhase π = π := by
  simp [realPhase, cot_eq_cos_div_sin]

theorem hasDerivAt_realPhase {x : ℝ} (hx : cos x ≠ 1) :
    HasDerivAt realPhase (-cos x / (1 - cos x)) x := by
  have h := (Profile.hasDerivAt_Q_model ((Profile.regular_real_iff x).mpr hx)).real_of_complex
  have he : -Complex.cos x / (1 - Complex.cos x) = ((-cos x / (1 - cos x) : ℝ) : ℂ) := by
    push_cast
    rfl
  simpa only [he, Q_ofReal, Complex.ofReal_re] using h

private lemma cos_nonpos_on_large {x : ℝ} (hx : x ∈ Icc (π / 2) π) : cos x ≤ 0 :=
  cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [hx.2, pi_pos])

private lemma large_deriv {x : ℝ} (hx : x ∈ Icc (π / 2) π) :
    HasDerivAt realPhase (-cos x / (1 - cos x)) x :=
  hasDerivAt_realPhase (by linarith [cos_nonpos_on_large hx])

theorem realPhase_strictMonoOn : StrictMonoOn realPhase (Icc (π / 2) π) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x hx => (large_deriv hx).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro x hx
  have hc := cos_neg_of_pi_div_two_lt_of_lt hx.1 (by linarith [hx.2, pi_pos])
  rw [(large_deriv (Ioo_subset_Icc_self hx)).deriv]
  exact div_pos (neg_pos.mpr hc) (by linarith)

theorem realPhase_mapsTo : MapsTo realPhase (Icc (π / 2) π) (Icc R π) := by
  intro x hx
  have h := realPhase_strictMonoOn.monotoneOn
  have hπ : π / 2 ≤ π := by linarith [pi_pos]
  exact ⟨realPhase_half_pi ▸ h (left_mem_Icc.mpr hπ) hx hx.1,
    realPhase_pi ▸ h hx (right_mem_Icc.mpr hπ) hx.2⟩

/-! ## The integral over the large branch -/

private def primitive (x : ℝ) : ℝ := -cos x - log (1 - cos x)

private lemma primitive_deriv {x : ℝ} (hx : x ∈ Icc (π / 2) π) :
    HasDerivAt primitive (sin x * (-cos x / (1 - cos x))) x := by
  have hc : 1 - cos x ≠ 0 := by linarith [cos_nonpos_on_large hx]
  have h := hasDerivAt_cos x
  convert h.neg.fun_sub ((h.const_sub 1).log hc) using 1
  · rfl
  field_simp
  ring

private lemma integral_primitive :
    (∫ x in π / 2..π, sin x * (-cos x / (1 - cos x))) = 1 - log 2 := by
  have hπ : π / 2 ≤ π := by linarith [pi_pos]
  have hcont : ContinuousOn (fun x : ℝ => sin x * (-cos x / (1 - cos x))) (Icc (π / 2) π) :=
    continuous_sin.continuousOn.mul
      (continuous_cos.neg.continuousOn.div (continuous_const.sub continuous_cos).continuousOn
        (fun _ hx => by linarith [cos_nonpos_on_large hx]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := primitive) (fun _ hx => primitive_deriv (by rwa [uIcc_of_le hπ] at hx))
    (hcont.intervalIntegrable_of_Icc hπ)]
  simp [primitive, show (1 : ℝ) + 1 = 2 by norm_num]

/-- The change of variables only needs the values of `p` on the
parametrized interval. The phase derivative vanishes at its left
endpoint, which poses no problem for forward substitution. -/
theorem integral_p_of_phase {p : ℝ → ℝ}
    (hp : ∀ x ∈ Icc (π / 2) π, p (x + cot (x / 2)) = sin x) :
    (∫ t in R..π, p t) = 1 - log 2 := by
  have hπ : π / 2 ≤ π := by linarith [pi_pos]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := π / 2) (b := π) (f := realPhase)
    (f' := fun x => -cos x / (1 - cos x)) (g := p)
    (by
      rw [uIcc_of_le hπ]
      exact fun x hx => (large_deriv hx).continuousAt.continuousWithinAt)
    (by
      rw [min_eq_left hπ, max_eq_right hπ]
      exact fun _ hx => large_deriv (Ioo_subset_Icc_self hx))
    (by
      rw [min_eq_left hπ, max_eq_right hπ]
      intro x hx
      have hc := cos_nonpos_on_large (Ioo_subset_Icc_self hx)
      exact div_nonneg (neg_nonneg.mpr hc) (by linarith))
  rw [realPhase_half_pi, realPhase_pi] at hsub
  rw [← hsub, ← integral_primitive]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hπ]
  intro x hx
  simp only [Function.comp_apply, realPhase, hp x hx]

/-- If `X` is the right inverse in the large interval, its values are
forced by strict monotonicity there. -/
theorem integral_sin {X : ℝ → ℝ} (hX : MapsTo X (Icc R π) (Icc (π / 2) π))
    (he : ∀ t ∈ Icc R π, t = X t + cot (X t / 2)) :
    (∫ t in R..π, sin (X t)) = 1 - log 2 := by
  apply integral_p_of_phase
  intro x hx
  have hm := realPhase_mapsTo hx
  have hinv : X (realPhase x) = x :=
    realPhase_strictMonoOn.injOn (hX hm) hx (he _ hm).symm
  exact congrArg sin hinv

theorem integral_p {p X : ℝ → ℝ} (hX : MapsTo X (Icc R π) (Icc (π / 2) π))
    (he : ∀ t ∈ Icc R π, t = X t + cot (X t / 2))
    (hp : EqOn p (fun t => sin (X t)) (Icc R π)) :
    (∫ t in R..π, p t) = 1 - log 2 := by
  rw [intervalIntegral.integral_congr (show EqOn p (fun t => sin (X t)) (uIcc R π) by
    rwa [uIcc_of_le R_lt_pi.le]), integral_sin hX he]

theorem intervalIntegrable_p {p X : ℝ → ℝ} (hX : MapsTo X (Icc R π) (Icc (π / 2) π))
    (he : ∀ t ∈ Icc R π, t = X t + cot (X t / 2))
    (hp : EqOn p (fun t => sin (X t)) (Icc R π)) :
    IntervalIntegrable p volume R π := by
  apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
  rw [integral_p hX he hp]
  have hl := log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)
  exact ne_of_gt (by linarith)

end Krzyz.Abel
end
end

end SourceAbelSine

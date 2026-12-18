import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic
import Conjectures.ArxivProblems.KrzyzCoefficients.Part27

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

/- Original module Krzyz.GraphHeight. -/
section SourceGraphHeight

open Filter Topology Set Complex
open scoped ComplexConjugate
section
noncomputable section

namespace Krzyz.Height

/-- A strictly decreasing positive-height profile that is eventually above
one at the boundary and decays to zero has exactly one positive crossing. -/
theorem existsUnique_positive_level_one {R : ℝ → ℝ}
    (hcont : ∀ y, 0 < y → ContinuousAt R y)
    (hanti : StrictAntiOn R (Ioi 0))
    (hnear : ∀ᶠ y in 𝓝[>] (0 : ℝ), 1 < R y)
    (hinf : Tendsto R atTop (𝓝 0)) :
    ∃! y : ℝ, 0 < y ∧ R y = 1 := by
  obtain ⟨y₀, hy₀, hy₀pos⟩ := (hnear.and self_mem_nhdsWithin).exists
  have hfar : ∀ᶠ y in atTop, R y < 1 := hinf.eventually_lt_const (by norm_num)
  obtain ⟨y₁, hy₁, hy₁pos⟩ := (hfar.and (eventually_gt_atTop y₀)).exists
  have hy₀pos' : 0 < y₀ := mem_Ioi.mp hy₀pos
  have hy₀₁ : y₀ < y₁ := hy₁pos
  have hcontOn : ContinuousOn R (Icc y₀ y₁) := by
    intro y hy
    exact (hcont y (lt_of_lt_of_le hy₀pos' hy.1)).continuousWithinAt
  have hval : 1 ∈ Icc (R y₁) (R y₀) := ⟨le_of_lt hy₁, le_of_lt hy₀⟩
  obtain ⟨y, hyIcc, hyval⟩ := (intermediate_value_Icc' hy₀₁.le hcontOn) hval
  have hypos : 0 < y := lt_of_lt_of_le hy₀pos' hyIcc.1
  refine ⟨y, ⟨hypos, hyval⟩, ?_⟩
  intro z hz
  rcases hz with ⟨hzpos, hzval⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstrict := hanti (mem_Ioi.mpr hzpos) (mem_Ioi.mpr hypos) hlt
    rw [hyval, hzval] at hstrict
    linarith
  · have hstrict := hanti (mem_Ioi.mpr hypos) (mem_Ioi.mpr hzpos) hgt
    rw [hzval, hyval] at hstrict
    linarith

/-- A finite boundary limit above one provides the eventual sign needed by
`existsUnique_positive_level_one`. -/
theorem existsUnique_positive_level_one_of_limit {R : ℝ → ℝ} {L : ℝ}
    (hcont : ∀ y, 0 < y → ContinuousAt R y)
    (hanti : StrictAntiOn R (Ioi 0))
    (hzero : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 L)) (hL : 1 < L)
    (hinf : Tendsto R atTop (𝓝 0)) :
    ∃! y : ℝ, 0 < y ∧ R y = 1 :=
  existsUnique_positive_level_one hcont hanti (hzero.eventually_const_lt hL) hinf

/-- A strictly decreasing profile lies strictly below its right boundary
limit at every positive argument. -/
theorem strictAnti_lt_of_nhdsGT_limit {R : ℝ → ℝ} {L y : ℝ}
    (hanti : StrictAntiOn R (Ioi 0))
    (hzero : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 L)) (hy : 0 < y) : R y < L := by
  let z := y / 2
  have hz : 0 < z := by dsimp [z]; positivity
  have hzy : z < y := by dsimp [z]; linarith
  have hzle : R z ≤ L := by
    by_contra hnle
    have hLz : L < R z := lt_of_not_ge hnle
    let m := (L + R z) / 2
    have hLm : L < m := by dsimp [m]; linarith
    have hmz : m < R z := by dsimp [m]; linarith
    have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), R t < m := hzero.eventually_lt_const hLm
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < z :=
      (eventually_lt_nhds hz).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ⟨hRt, htz⟩, htpos⟩ := (hnear.and hsmall).and self_mem_nhdsWithin |>.exists
    have hdec := hanti (mem_Ioi.mpr htpos) (mem_Ioi.mpr hz) htz
    linarith
  have hdec := hanti (mem_Ioi.mpr hz) (mem_Ioi.mpr hy) hzy
  exact lt_of_lt_of_le hdec hzle

/-- At a positive level-one crossing, strict decrease exactly determines the
signs on either side. -/
theorem strictAnti_level_one_signs {R : ℝ → ℝ} {w : ℝ}
    (hanti : StrictAntiOn R (Ioi 0)) (hw : 0 < w) (hroot : R w = 1) :
    ∀ y, 0 < y → (R y < 1 ↔ w < y) ∧ (1 < R y ↔ y < w) := by
  intro y hy
  constructor
  · constructor
    · intro hRy
      by_contra hnot
      have hyw : y ≤ w := le_of_not_gt hnot
      rcases lt_or_eq_of_le hyw with hlt | heq
      · have hdec := hanti (mem_Ioi.mpr hy) (mem_Ioi.mpr hw) hlt
        rw [hroot] at hdec
        linarith
      · rw [heq, hroot] at hRy
        linarith
    · intro hwy
      have hdec := hanti (mem_Ioi.mpr hw) (mem_Ioi.mpr hy) hwy
      rw [hroot] at hdec
      exact hdec
  · constructor
    · intro hRy
      by_contra hnot
      have hwy : w ≤ y := le_of_not_gt hnot
      rcases lt_or_eq_of_le hwy with hlt | heq
      · have hdec := hanti (mem_Ioi.mpr hw) (mem_Ioi.mpr hy) hlt
        rw [hroot] at hdec
        linarith
      · rw [← heq, hroot] at hRy
        linarith
    · intro hyw
      have hdec := hanti (mem_Ioi.mpr hy) (mem_Ioi.mpr hw) hyw
      rw [hroot] at hdec
      exact hdec

end Krzyz.Height

namespace Krzyz.Phase

variable {n N : ℕ} {f : ℂ → ℂ}

/-- The normalized imaginary part along a vertical line. -/
def verticalRatio (a : Atoms N f) (n : ℕ) (x y : ℝ) : ℝ :=
  (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y

private lemma cayley_re_graph (w : ℂ) :
    ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, div_re]
  simp only [one_re, one_im, sub_re, add_re, sub_im, add_im, normSq_apply]
  ring

private lemma term_re_real_axis {n : ℕ} {v : ℂ} (hv : ‖v‖ = 1) (x : ℝ) :
    (term n v (x : ℂ)).re = 0 := by
  rw [term, herglotz, cayley_re_graph]
  have hw : ‖v * lift n (x : ℂ)‖ = 1 := by
    rw [norm_mul, hv, lift_norm]
    simp
  rw [hw]
  norm_num

/-- The phase is real on the real axis, including its canonical values at
boundary poles. -/
theorem Y_im_real_axis_eq_zero {n N : ℕ} {f : ℂ → ℂ}
    (a : Atoms N f) (x : ℝ) : (Y a n (x : ℂ)).im = 0 := by
  rw [Y, I_mul_im, re_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Complex.mul_re]
  simp only [ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [term_re_real_axis (a.unit j) x]
  simp

private lemma q_im_eq_height_mul_ratio {n N : ℕ} {f : ℂ → ℂ}
    (a : Atoms N f) (x y : ℝ) (hy : 0 < y) :
    (Q a n ((x : ℂ) + (y : ℂ) * I)).im =
      y * (1 - verticalRatio a n x y) := by
  have hY : (Y a n ((x : ℂ) + (y : ℂ) * I)).im =
      y * ((Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) := by
    field_simp [ne_of_gt hy]
  rw [Q]
  simp only [sub_im, ofReal_im, add_im, mul_im, ofReal_re, I_re, I_im,
    zero_mul, mul_one]
  rw [hY]
  simp [verticalRatio]
  ring

private lemma slope_term_re_of_unit {r : ℂ} (hr : ‖r‖ = 1) (hreg : r ≠ 1) :
    (-2 * r / (1 - r) ^ 2).re = 1 / (1 - r.re) := by
  have hnorm : r.re ^ 2 + r.im ^ 2 = 1 := by
    have hs := Complex.normSq_eq_norm_sq r
    rw [hr] at hs
    have hs' : r.re * r.re + r.im * r.im = 1 := by simpa [Complex.normSq_apply] using hs
    nlinarith [hs']
  have hidentity : (1 - r) ^ 2 = -2 * r * (1 - r.re) := by
    apply Complex.ext
    · simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, one_re, one_im, ofReal_re, ofReal_im]
      nlinarith [hnorm]
    · simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, one_re, one_im, ofReal_re, ofReal_im]
      nlinarith [hnorm]
  have hc : 1 - r.re ≠ 0 := by
    intro hh
    have him : r.im = 0 := by nlinarith [hnorm]
    have hre : r.re = 1 := by linarith
    apply hreg
    apply Complex.ext <;> simp [hre, him]
  have hd : (1 - r) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hreg))
  have hval : -2 * r / (1 - r) ^ 2 = (1 / (1 - r.re) : ℂ) := by
    rw [hidentity]
    have hr0 : r ≠ 0 := by intro h; simp [h] at hr
    have hcC : (1 - (r.re : ℂ)) ≠ 0 := by exact_mod_cast hc
    field_simp [hr0, hcC]
  have hrhs : (1 / (1 - (r.re : ℂ)) : ℂ) = ((1 / (1 - r.re) : ℝ) : ℂ) := by
    push_cast
    rfl
  have hRe := congrArg Complex.re hval
  rw [hrhs, Complex.ofReal_re] at hRe
  exact hRe

private lemma re_lt_one_of_unit_ne_one {r : ℂ} (hr : ‖r‖ = 1) (h : r ≠ 1) : r.re < 1 := by
  have habs := Complex.abs_re_le_norm r
  rw [hr] at habs
  have hre : r.re ≤ 1 := (abs_le.mp habs).2
  by_contra hnlt
  have hre' : r.re = 1 := le_antisymm hre (le_of_not_gt hnlt)
  have hnorm : r.re ^ 2 + r.im ^ 2 = 1 := by
    have hs := Complex.normSq_eq_norm_sq r
    rw [hr] at hs
    have hs' : r.re * r.re + r.im * r.im = 1 := by simpa [Complex.normSq_apply] using hs
    nlinarith [hs']
  have him : r.im = 0 := by rw [hre'] at hnorm; nlinarith [hnorm]
  apply h
  apply Complex.ext <;> simp [hre', him]

/-- The regular boundary quotient equals one plus the normalized real
derivative of the phase. -/
theorem vertical_boundary_ratio_eq_slope {n N : ℕ} {f : ℂ → ℂ} (hn : 1 ≤ n)
    (a : Atoms N f) (x : ℝ) (hreg : RegularAt a n (x : ℂ)) :
    (∑ j : Fin N, a.mass j *
      (1 / ((n : ℝ) * (1 - (a.node j * lift n (x : ℂ)).re)))) =
      1 + (slope a n (lift n (x : ℂ))).re / n := by
  have hunit (j : Fin N) : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
    rw [norm_mul, a.unit, lift_norm]
    simp
  have hc (j : Fin N) : (a.node j * lift n (x : ℂ)).re < 1 :=
    re_lt_one_of_unit_ne_one (hunit j) (hreg j)
  have hslope : (slope a n (lift n (x : ℂ))).re =
      (∑ j : Fin N, a.mass j *
        (1 / (1 - (a.node j * lift n (x : ℂ)).re))) - n := by
    unfold slope
    rw [sub_re, re_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rw [slope_term_re_of_unit (hunit j) (hreg j)]
  have hcomm (j : Fin N) :
      (a.node j * lift n (x : ℂ)).re = (lift n (x : ℂ) * a.node j).re := by
    rw [Complex.mul_re, Complex.mul_re]
    ring
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  calc
    _ = (∑ j : Fin N, a.mass j *
        (1 / (1 - (a.node j * lift n (x : ℂ)).re))) / n := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      have hden : 1 - (a.node j * lift n (x : ℂ)).re ≠ 0 :=
        ne_of_gt (by linarith [hc j])
      field_simp [hn0, hden]
    _ = 1 + (slope a n (lift n (x : ℂ))).re / n := by
      rw [hslope]
      simp_rw [hcomm]
      field_simp [hn0]
      ring

/-- At a regular boundary point, the limit is determined by `slope`. -/
theorem vertical_ratio_tendsto_boundary_of_regular {n N : ℕ} {f : ℂ → ℂ}
    (hn : 1 ≤ n) (a : Atoms N f) (x : ℝ) (hreg : RegularAt a n (x : ℂ)) :
    Tendsto (verticalRatio a n x) (𝓝[>] (0 : ℝ))
      (𝓝 (1 + (slope a n (lift n (x : ℂ))).re / n)) := by
  have hc (j : Fin N) : (a.node j * lift n (x : ℂ)).re < 1 := by
    have hunit : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
      rw [norm_mul, a.unit, lift_norm]
      simp
    exact re_lt_one_of_unit_ne_one hunit (hreg j)
  have h := vertical_ratio_tendsto_boundary hn a x hc
  rw [vertical_boundary_ratio_eq_slope hn a x hreg] at h
  change Tendsto (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y)
    (𝓝[>] (0 : ℝ)) _
  exact h

/-- A boundary pole makes the full atomic vertical quotient diverge. -/
theorem vertical_ratio_tendsto_atTop_of_pole {n N : ℕ} {f : ℂ → ℂ}
    (hn : 1 ≤ n) (a : Atoms N f) (x : ℝ)
    (hpole : ¬ RegularAt a n (x : ℂ)) :
    Tendsto (verticalRatio a n x) (𝓝[>] (0 : ℝ)) atTop := by
  obtain ⟨j, hj⟩ : ∃ j : Fin N, a.node j * lift n (x : ℂ) = 1 := by
    by_contra h
    apply hpole
    intro k
    exact fun hk => h ⟨k, hk⟩
  have hnorm (k : Fin N) : ‖a.node k * lift n (x : ℂ)‖ = 1 := by
    rw [norm_mul, a.unit, lift_norm]
    simp
  have hc_le (k : Fin N) : -1 ≤ (a.node k * lift n (x : ℂ)).re ∧
      (a.node k * lift n (x : ℂ)).re ≤ 1 := by
    have habs := Complex.abs_re_le_norm (a.node k * lift n (x : ℂ))
    rw [hnorm k] at habs
    exact abs_le.mp habs
  have hnReal : (0 : ℝ) < n := by positivity
  have hjmass : 0 < a.mass j := a.positive j
  have hterm : Tendsto (fun y : ℝ => a.mass j * Krzyz.Height.scaledKernel (n : ℝ) y 1)
      (𝓝[>] (0 : ℝ)) atTop :=
    Tendsto.const_mul_atTop hjmass (scaledKernel_tendsto_atTop_nhdsGT_zero hnReal)
  have hlower : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ),
      a.mass j * Krzyz.Height.scaledKernel (n : ℝ) y 1 ≤
        Krzyz.Height.weightedRatio Finset.univ a.mass
          (fun k => (a.node k * lift n (x : ℂ)).re) (n : ℝ) y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hypos : 0 < y := Set.mem_Ioi.mp hy
    have hcj : (a.node j * lift n (x : ℂ)).re = 1 := by rw [hj]; simp
    have hnonneg (k : Fin N) : 0 ≤ a.mass k *
        Krzyz.Height.scaledKernel (n : ℝ) y ((a.node k * lift n (x : ℂ)).re) := by
      rw [Krzyz.Height.scaledKernel_eq hnReal]
      have hb : 0 < y / n := div_pos hypos hnReal
      have hden : 0 < y * (Real.cosh (y / n) - (a.node k * lift n (x : ℂ)).re) :=
        mul_pos hypos (by linarith [(Real.one_lt_cosh).2 hb.ne', (hc_le k).2])
      exact mul_nonneg (a.positive k).le (div_nonneg (Real.sinh_nonneg_iff.mpr hb.le) hden.le)
    unfold Krzyz.Height.weightedRatio
    rw [← hcj]
    exact Finset.single_le_sum (fun k hk => hnonneg k) (Finset.mem_univ j)
  have hwt : Tendsto (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass
      (fun k => (a.node k * lift n (x : ℂ)).re) (n : ℝ) y) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) hlower hterm
  have heq : (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass
      (fun k => (a.node k * lift n (x : ℂ)).re) (n : ℝ) y) =ᶠ[𝓝[>] (0 : ℝ)]
      (verticalRatio a n x) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (vertical_ratio_eq_weighted hn a x y (Set.mem_Ioi.mp hy)).symm
  exact hwt.congr' heq

/-- A boundary ratio limit above one yields a unique positive intersection
with the horizontal line `Im Q = 0`. -/
theorem existsUnique_vertical_crossing (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x L : ℝ)
    (hzero : Tendsto (verticalRatio a n x) (𝓝[>] (0 : ℝ)) (𝓝 L)) (hL : 1 < L) :
    ∃! y : ℝ, 0 < y ∧ (Q a n ((x : ℂ) + (y : ℂ) * I)).im = 0 := by
  let c : Fin N → ℝ := fun j => (a.node j * lift n (x : ℂ)).re
  have hc : ∀ j : Fin N, c j ≤ 1 := by
    intro j
    have hnorm : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
      rw [norm_mul, a.unit, lift_norm]
      simp
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hnorm)).2
  have hcont : ∀ y, 0 < y → ContinuousAt (verticalRatio a n x) y := by
    intro y hy
    have hW := (Krzyz.Height.weightedRatio_hasDerivAt (s := Finset.univ)
      (weight := a.mass) (c := c) (n := (n : ℝ)) (y := y) (by positivity) hy
      (fun j hj => hc j)).continuousAt
    have heq : (fun t : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass c (n : ℝ) t) =ᶠ[𝓝 y]
        (verticalRatio a n x) := by
      filter_upwards [isOpen_Ioi.mem_nhds (show y ∈ Ioi (0 : ℝ) from Set.mem_Ioi.mpr hy)] with t ht
      simpa [verticalRatio, c] using (vertical_ratio_eq_weighted hn a x t (Set.mem_Ioi.mp ht)).symm
    exact hW.congr heq
  have hanti : StrictAntiOn (verticalRatio a n x) (Ioi 0) := by
    change StrictAntiOn (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) (Ioi 0)
    exact vertical_ratio_strictAntiOn hn hN a x
  have hinf : Tendsto (verticalRatio a n x) atTop (𝓝 0) := by
    change Tendsto (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) atTop (𝓝 0)
    exact vertical_ratio_tendsto_zero_atTop hn a x
  obtain ⟨y, ⟨hy, hratio⟩, hunique⟩ :=
    Krzyz.Height.existsUnique_positive_level_one_of_limit hcont hanti hzero hL hinf
  have hcross : (Q a n ((x : ℂ) + (y : ℂ) * I)).im = 0 := by
    have hratio' : (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y = 1 := by
      simpa [verticalRatio] using hratio
    have hY : (Y a n ((x : ℂ) + (y : ℂ) * I)).im = y := by
      simpa using (div_eq_iff (ne_of_gt hy)).mp hratio'
    simp [Q, hY]
  refine ⟨y, ⟨hy, hcross⟩, ?_⟩
  intro z hz
  have hz' : verticalRatio a n x z = 1 := by
    dsimp [verticalRatio]
    have hY : (Y a n ((x : ℂ) + (z : ℂ) * I)).im = z := by
      have hqim := hz.2
      change ((x : ℂ) + (z : ℂ) * I).im -
        (Y a n ((x : ℂ) + (z : ℂ) * I)).im = 0 at hqim
      simp at hqim
      linarith
    rw [hY]
    exact div_self (ne_of_gt hz.1)
  exact hunique z ⟨hz.1, hz'⟩

/-- A regular boundary point with positive real slope has a unique positive
vertical crossing. -/
theorem existsUnique_vertical_crossing_of_regular_slope_pos (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) (hreg : RegularAt a n (x : ℂ))
    (hslope : 0 < (slope a n (lift n (x : ℂ))).re) :
    ∃! y : ℝ, 0 < y ∧ (Q a n ((x : ℂ) + (y : ℂ) * I)).im = 0 := by
  have hzero := vertical_ratio_tendsto_boundary_of_regular hn a x hreg
  have hnReal : 0 < (n : ℝ) := by positivity
  have hL : 1 < 1 + (slope a n (lift n (x : ℂ))).re / n := by
    have := div_pos hslope hnReal
    linarith
  exact existsUnique_vertical_crossing hn hN a x _ hzero hL

/-- A vertical boundary pole also forces a unique positive crossing. -/
theorem existsUnique_vertical_crossing_of_pole (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) (hpole : ¬ RegularAt a n (x : ℂ)) :
    ∃! y : ℝ, 0 < y ∧ (Q a n ((x : ℂ) + (y : ℂ) * I)).im = 0 := by
  have htop := vertical_ratio_tendsto_atTop_of_pole hn a x hpole
  have hnear : ∀ᶠ y in 𝓝[>] (0 : ℝ), 1 < verticalRatio a n x y := by
    filter_upwards [htop.eventually_ge_atTop 2] with y hy
    linarith
  let c : Fin N → ℝ := fun j => (a.node j * lift n (x : ℂ)).re
  have hc : ∀ j : Fin N, c j ≤ 1 := by
    intro j
    have hnorm : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
      rw [norm_mul, a.unit, lift_norm]
      simp
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hnorm)).2
  have hcont : ∀ y, 0 < y → ContinuousAt (verticalRatio a n x) y := by
    intro y hy
    have hW := (Krzyz.Height.weightedRatio_hasDerivAt (s := Finset.univ)
      (weight := a.mass) (c := c) (n := (n : ℝ)) (y := y) (by positivity) hy
      (fun j hj => hc j)).continuousAt
    have heq : (fun t : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass c (n : ℝ) t) =ᶠ[𝓝 y]
        (verticalRatio a n x) := by
      filter_upwards [isOpen_Ioi.mem_nhds (show y ∈ Ioi (0 : ℝ) from Set.mem_Ioi.mpr hy)] with t ht
      simpa [verticalRatio, c] using (vertical_ratio_eq_weighted hn a x t (Set.mem_Ioi.mp ht)).symm
    exact hW.congr heq
  have hanti : StrictAntiOn (verticalRatio a n x) (Ioi 0) := by
    change StrictAntiOn (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) (Ioi 0)
    exact vertical_ratio_strictAntiOn hn hN a x
  obtain ⟨y, ⟨hy, hratio⟩, hunique⟩ :=
    Krzyz.Height.existsUnique_positive_level_one hcont hanti hnear
      (vertical_ratio_tendsto_zero_atTop hn a x)
  have hcross : (Q a n ((x : ℂ) + (y : ℂ) * I)).im = 0 := by
    have hratio' : (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y = 1 := by
      simpa [verticalRatio] using hratio
    have hY : (Y a n ((x : ℂ) + (y : ℂ) * I)).im = y := by
      simpa using (div_eq_iff (ne_of_gt hy)).mp hratio'
    simp [Q, hY]
  refine ⟨y, ⟨hy, hcross⟩, ?_⟩
  intro z hz
  have hz' : verticalRatio a n x z = 1 := by
    dsimp [verticalRatio]
    have hY : (Y a n ((x : ℂ) + (z : ℂ) * I)).im = z := by
      have hqim := hz.2
      change ((x : ℂ) + (z : ℂ) * I).im -
        (Y a n ((x : ℂ) + (z : ℂ) * I)).im = 0 at hqim
      simp at hqim
      linarith
    rw [hY]
    exact div_self (ne_of_gt hz.1)
  exact hunique z ⟨hz.1, hz'⟩

/-- The selected vertical height is the unique positive crossing when the
boundary is singular or its regular slope is positive, and is zero otherwise. -/
noncomputable def verticalHeight (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) : ℝ := by
  classical
  exact if hpole : ¬ RegularAt a n (x : ℂ) then
    Classical.choose (existsUnique_vertical_crossing_of_pole hn hN a x hpole).exists
  else if hslope : 0 < (slope a n (lift n (x : ℂ))).re then
    Classical.choose
      (existsUnique_vertical_crossing_of_regular_slope_pos hn hN a x (Classical.not_not.mp hpole) hslope).exists
  else 0

theorem verticalHeight_pos_iff (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) :
    0 < verticalHeight hn hN a x ↔
      ¬ RegularAt a n (x : ℂ) ∨ 0 < (slope a n (lift n (x : ℂ))).re := by
  classical
  by_cases hpole : ¬ RegularAt a n (x : ℂ)
  · have hpos := (Classical.choose_spec
      (existsUnique_vertical_crossing_of_pole hn hN a x hpole).exists).1
    simp [verticalHeight, hpole, hpos]
  · by_cases hslope : 0 < (slope a n (lift n (x : ℂ))).re
    · have hreg : RegularAt a n (x : ℂ) := Classical.not_not.mp hpole
      have hpos := (Classical.choose_spec
        (existsUnique_vertical_crossing_of_regular_slope_pos hn hN a x hreg hslope).exists).1
      simp [verticalHeight, hpole, hslope, hpos]
    · simp [verticalHeight, hpole, hslope]

theorem verticalHeight_nonneg (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) : 0 ≤ verticalHeight hn hN a x := by
  classical
  by_cases hpole : ¬ RegularAt a n (x : ℂ)
  · exact le_of_lt ((verticalHeight_pos_iff hn hN a x).2 (Or.inl hpole))
  · by_cases hslope : 0 < (slope a n (lift n (x : ℂ))).re
    · exact le_of_lt ((verticalHeight_pos_iff hn hN a x).2 (Or.inr hslope))
    · simp [verticalHeight, hpole, hslope]

/-- The selected graph always lies on the real preimage of the phase. -/
theorem verticalHeight_crosses (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) :
    (Q a n ((x : ℂ) + (verticalHeight hn hN a x : ℂ) * I)).im = 0 := by
  classical
  by_cases hpole : ¬ RegularAt a n (x : ℂ)
  · simpa [verticalHeight, hpole] using
      (Classical.choose_spec (existsUnique_vertical_crossing_of_pole hn hN a x hpole).exists).2
  · have hreg : RegularAt a n (x : ℂ) := Classical.not_not.mp hpole
    by_cases hslope : 0 < (slope a n (lift n (x : ℂ))).re
    · simpa [verticalHeight, hpole, hslope] using
        (Classical.choose_spec
          (existsUnique_vertical_crossing_of_regular_slope_pos hn hN a x hreg hslope).exists).2
    · have hw : verticalHeight hn hN a x = 0 := by simp [verticalHeight, hpole, hslope]
      rw [hw]
      simpa [Q] using Y_im_real_axis_eq_zero a x

/-- The sign of `Im Q` is determined exactly by whether the height is below
or above the queried point in the upper half-plane. -/
theorem verticalHeight_signs (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) {z : ℂ} (hz : 0 < z.im) :
    (0 < (Q a n z).im ↔ verticalHeight hn hN a z.re < z.im) ∧
    ((Q a n z).im < 0 ↔ z.im < verticalHeight hn hN a z.re) := by
  rw [← Complex.re_add_im z]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
    mul_zero, mul_one, add_zero, zero_add, sub_zero]
  by_cases hpos : 0 < verticalHeight hn hN a z.re
  · have hw := hpos
    have hcross := verticalHeight_crosses hn hN a z.re
    have hroot : verticalRatio a n z.re (verticalHeight hn hN a z.re) = 1 := by
      have hq := q_im_eq_height_mul_ratio (n := n) a z.re
        (verticalHeight hn hN a z.re) hw
      rw [hcross] at hq
      have hfac := (mul_eq_zero.mp hq.symm).resolve_left (ne_of_gt hw)
      linarith
    have hanti : StrictAntiOn (verticalRatio a n z.re) (Ioi 0) := by
      change StrictAntiOn (fun y : ℝ => (Y a n ((z.re : ℂ) + (y : ℂ) * I)).im / y) (Ioi 0)
      exact vertical_ratio_strictAntiOn hn hN a z.re
    have hside := Krzyz.Height.strictAnti_level_one_signs hanti hw hroot z.im hz
    rw [q_im_eq_height_mul_ratio (n := n) a z.re z.im hz]
    have hpositive : 0 < z.im * (1 - verticalRatio a n z.re z.im) ↔
        verticalRatio a n z.re z.im < 1 := by
      rw [mul_pos_iff_of_pos_left hz, sub_pos]
    have hnegative : z.im * (1 - verticalRatio a n z.re z.im) < 0 ↔
        1 < verticalRatio a n z.re z.im := by
      constructor
      · intro hneg
        have hfactor : 1 - verticalRatio a n z.re z.im < 0 := by
          by_contra hnot
          exact (not_lt_of_ge (mul_nonneg hz.le (le_of_not_gt hnot))) hneg
        linarith
      · intro hratio
        exact mul_neg_of_pos_of_neg hz (by linarith)
    exact ⟨hpositive.trans hside.1, hnegative.trans hside.2⟩
  · have hw : verticalHeight hn hN a z.re = 0 := by
      apply le_antisymm (le_of_not_gt hpos)
      exact verticalHeight_nonneg hn hN a z.re
    have hreg : RegularAt a n (z.re : ℂ) := by
      by_contra hpole
      have := (verticalHeight_pos_iff hn hN a z.re).2 (Or.inl hpole)
      exact hpos this
    have hslope : ¬ 0 < (slope a n (lift n (z.re : ℂ))).re := by
      intro hs
      have := (verticalHeight_pos_iff hn hN a z.re).2 (Or.inr hs)
      exact hpos this
    have hlim := vertical_ratio_tendsto_boundary_of_regular hn a z.re hreg
    have hlimle : 1 + (slope a n (lift n (z.re : ℂ))).re / n ≤ 1 := by
      have hnR : 0 < (n : ℝ) := by positivity
      have hs : (slope a n (lift n (z.re : ℂ))).re ≤ 0 := le_of_not_gt hslope
      have hd : (slope a n (lift n (z.re : ℂ))).re / n ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hs hnR.le
      linarith
    have hanti : StrictAntiOn (verticalRatio a n z.re) (Ioi 0) := by
      change StrictAntiOn (fun y : ℝ => (Y a n ((z.re : ℂ) + (y : ℂ) * I)).im / y) (Ioi 0)
      exact vertical_ratio_strictAntiOn hn hN a z.re
    have hratio : verticalRatio a n z.re z.im < 1 :=
      (Krzyz.Height.strictAnti_lt_of_nhdsGT_limit hanti hlim hz).trans_le hlimle
    rw [q_im_eq_height_mul_ratio a z.re z.im hz]
    have hqpos : 0 < z.im * (1 - verticalRatio a n z.re z.im) :=
      mul_pos hz (sub_pos.mpr hratio)
    constructor
    · constructor
      · intro _
        simpa [hw] using hz
      · intro _
        exact hqpos
    · constructor
      · intro hneg
        exact False.elim ((not_lt_of_ge hqpos.le) hneg)
      · intro hlt
        have hlt' : z.im < 0 := by simpa [hw] using hlt
        exact False.elim ((not_lt_of_ge hz.le) hlt')

set_option maxHeartbeats 1000000 in
/-- The zero set of the vertical phase depends continuously on the boundary
coordinate, including where its height vanishes. -/
theorem verticalHeight_continuousAt (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) : ContinuousAt (verticalHeight hn hN a) x := by
  apply Metric.continuousAt_iff'.2
  intro ε hε
  have hQcont (y : ℝ) (hy : 0 < y) :
      ContinuousAt (fun t : ℝ => (Q a n ((t : ℂ) + (y : ℂ) * I)).im) x := by
    let z : ℂ := (x : ℂ) + (y : ℂ) * I
    have hz : 0 < z.im := by dsimp [z]; simp [hy]
    have hreg := regular_nonreal a hn (ne_of_gt hz)
    have hcurve : ContinuousAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) x := by
      exact continuous_ofReal.continuousAt.add continuousAt_const
    have hq : ContinuousAt (Q a n) ((x : ℂ) + (y : ℂ) * I) :=
      (analytic_Q a hreg).continuousAt
    have hImQ : ContinuousAt (fun w : ℂ => (Q a n w).im)
        ((x : ℂ) + (y : ℂ) * I) :=
      Complex.continuous_im.continuousAt.comp hq
    have hfinal : ContinuousAt
        (fun t : ℝ => (fun w : ℂ => (Q a n w).im) ((t : ℂ) + (y : ℂ) * I)) x := by
      exact ContinuousAt.comp' (f := fun t : ℝ => (t : ℂ) + (y : ℂ) * I)
        (x := x) hImQ hcurve
    simpa only [Function.comp_def] using hfinal
  by_cases hw : 0 < verticalHeight hn hN a x
  · let δ := min (ε / 2) (verticalHeight hn hN a x / 2)
    let lo := verticalHeight hn hN a x - δ
    let hi := verticalHeight hn hN a x + ε / 2
    have hδpos : 0 < δ := by
      dsimp [δ]
      exact lt_min (by positivity) (by positivity)
    have hδeps : δ < ε := by
      have hδle : δ ≤ ε / 2 := min_le_left _ _
      dsimp [δ]
      linarith
    have hδheight : δ < verticalHeight hn hN a x := by
      have hδle : δ ≤ verticalHeight hn hN a x / 2 := min_le_right _ _
      dsimp [δ]
      linarith
    have hlo : 0 < lo := by dsimp [lo]; linarith
    have hlo_lt : lo < verticalHeight hn hN a x := by dsimp [lo]; linarith
    have hlo_eps : verticalHeight hn hN a x - ε < lo := by
      dsimp [lo]
      linarith
    have hhi : verticalHeight hn hN a x < hi := by dsimp [hi]; linarith
    have hhi_eps : hi < verticalHeight hn hN a x + ε := by dsimp [hi]; linarith
    have hhiPos : 0 < hi := by dsimp [hi]; linarith
    have hloIm : 0 < ((x : ℂ) + (lo : ℂ) * I).im := by simp [hlo]
    have hhiIm : 0 < ((x : ℂ) + (hi : ℂ) * I).im := by
      simpa using hhiPos
    have hnegBase : (Q a n ((x : ℂ) + (lo : ℂ) * I)).im < 0 := by
      have hparts : ((x : ℂ) + (lo : ℂ) * I).re = x ∧
          ((x : ℂ) + (lo : ℂ) * I).im = lo := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (x : ℂ) + (lo : ℂ) * I) hloIm).2
      have hlt : ((x : ℂ) + (lo : ℂ) * I).im <
          verticalHeight hn hN a ((x : ℂ) + (lo : ℂ) * I).re := by
        rw [hparts.2, hparts.1]
        exact hlo_lt
      exact hsign.mpr hlt
    have hposBase : 0 < (Q a n ((x : ℂ) + (hi : ℂ) * I)).im := by
      have hparts : ((x : ℂ) + (hi : ℂ) * I).re = x ∧
          ((x : ℂ) + (hi : ℂ) * I).im = hi := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (x : ℂ) + (hi : ℂ) * I) hhiIm).1
      have hlt : verticalHeight hn hN a ((x : ℂ) + (hi : ℂ) * I).re <
          ((x : ℂ) + (hi : ℂ) * I).im := by
        rw [hparts.1, hparts.2]
        exact hhi
      exact hsign.mpr hlt
    have hnegNear := (hQcont lo hlo).eventually (Iio_mem_nhds hnegBase)
    have hposNear := (hQcont hi (lt_trans hw hhi)).eventually (Ioi_mem_nhds hposBase)
    filter_upwards [hnegNear, hposNear] with t htlo hthi
    have hloT : 0 < ((t : ℂ) + (lo : ℂ) * I).im := by simp [hlo]
    have hhiT : 0 < ((t : ℂ) + (hi : ℂ) * I).im := hhiIm
    have hlow : lo < verticalHeight hn hN a t := by
      have hparts : ((t : ℂ) + (lo : ℂ) * I).re = t ∧
          ((t : ℂ) + (lo : ℂ) * I).im = lo := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (t : ℂ) + (lo : ℂ) * I) hloT).2.mp htlo
      rw [hparts.1, hparts.2] at hsign
      exact hsign
    have hhigh : verticalHeight hn hN a t < hi := by
      have hparts : ((t : ℂ) + (hi : ℂ) * I).re = t ∧
          ((t : ℂ) + (hi : ℂ) * I).im = hi := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (t : ℂ) + (hi : ℂ) * I)
        hhiT).1.mp hthi
      rw [hparts.1, hparts.2] at hsign
      exact hsign
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have hw0 : verticalHeight hn hN a x = 0 := by
      apply le_antisymm (le_of_not_gt hw)
      exact verticalHeight_nonneg hn hN a x
    let y := ε / 2
    have hy : 0 < y := by dsimp [y]; positivity
    have hposBase : 0 < (Q a n ((x : ℂ) + (y : ℂ) * I)).im := by
      have hxim : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp [hy]
      have hparts : ((x : ℂ) + (y : ℂ) * I).re = x ∧
          ((x : ℂ) + (y : ℂ) * I).im = y := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (x : ℂ) + (y : ℂ) * I) hxim).1
      have hlt : verticalHeight hn hN a ((x : ℂ) + (y : ℂ) * I).re <
          ((x : ℂ) + (y : ℂ) * I).im := by
        rw [hparts.1, hparts.2, hw0]
        exact hy
      exact hsign.mpr hlt
    have hposNear := (hQcont y hy).eventually (Ioi_mem_nhds hposBase)
    filter_upwards [hposNear] with t ht
    have hyt : 0 < ((t : ℂ) + (y : ℂ) * I).im := by simp [hy]
    have hbound : verticalHeight hn hN a t < y := by
      have hparts : ((t : ℂ) + (y : ℂ) * I).re = t ∧
          ((t : ℂ) + (y : ℂ) * I).im = y := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (t : ℂ) + (y : ℂ) * I) hyt).1.mp ht
      rw [hparts.1, hparts.2] at hsign
      exact hsign
    rw [Real.dist_eq, abs_lt]
    constructor
    · rw [hw0]
      have hwt := verticalHeight_nonneg hn hN a t
      linarith
    · rw [hw0]
      dsimp [y] at hbound
      linarith

/-- Equal imaginary profiles on all positive heights have the same
nonnegative graph height. -/
theorem verticalHeight_eq_of_q_im_profile (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x₁ x₂ : ℝ)
    (hprofile : ∀ y : ℝ,
      (Q a n ((x₁ : ℂ) + (y : ℂ) * I)).im =
        (Q a n ((x₂ : ℂ) + (y : ℂ) * I)).im) :
    verticalHeight hn hN a x₁ = verticalHeight hn hN a x₂ := by
  let w₁ := verticalHeight hn hN a x₁
  let w₂ := verticalHeight hn hN a x₂
  have hnonneg₁ : 0 ≤ w₁ := verticalHeight_nonneg hn hN a x₁
  have hnonneg₂ : 0 ≤ w₂ := verticalHeight_nonneg hn hN a x₂
  have hcross₁ : (Q a n ((x₁ : ℂ) + (w₁ : ℂ) * I)).im = 0 := by
    exact verticalHeight_crosses hn hN a x₁
  have hcross₂ : (Q a n ((x₂ : ℂ) + (w₂ : ℂ) * I)).im = 0 := by
    exact verticalHeight_crosses hn hN a x₂
  by_cases h₁ : 0 < w₁
  · by_cases h₂ : 0 < w₂
    · rcases lt_trichotomy w₁ w₂ with hlt | heq | hgt
      · have hsign := verticalHeight_signs hn hN a
          (z := (x₁ : ℂ) + (w₂ : ℂ) * I) (by simpa using h₂)
        have hpos := hsign.1.mpr (by simpa [w₁] using hlt)
        have hprof := hprofile w₂
        rw [hcross₂] at hprof
        linarith
      · simpa [w₁, w₂] using heq
      · have hsign := verticalHeight_signs hn hN a
          (z := (x₁ : ℂ) + (w₂ : ℂ) * I) (by simpa using h₂)
        have hneg := hsign.2.mpr (by simpa [w₁] using hgt)
        have hprof := hprofile w₂
        rw [hcross₂] at hprof
        linarith
    · have hz₂ : w₂ = 0 := le_antisymm (le_of_not_gt h₂) hnonneg₂
      have hprofile₁ := hprofile w₁
      rw [hcross₁] at hprofile₁
      have hsign := verticalHeight_signs hn hN a
        (z := (x₂ : ℂ) + (w₁ : ℂ) * I) (by simpa using h₁)
      have hpos := hsign.1.mpr (by simpa [w₂, hz₂] using h₁)
      linarith
  · have hz₁ : w₁ = 0 := le_antisymm (le_of_not_gt h₁) hnonneg₁
    by_cases h₂ : 0 < w₂
    · have hprofile₂ := hprofile w₂
      rw [hcross₂] at hprofile₂
      have hsign := verticalHeight_signs hn hN a
        (z := (x₁ : ℂ) + (w₂ : ℂ) * I) (by simpa using h₂)
      have hpos := hsign.1.mpr (by simpa [w₁, hz₁] using h₂)
      linarith
    · have hz₂ : w₂ = 0 := le_antisymm (le_of_not_gt h₂) hnonneg₂
      simp [w₁, w₂, hz₁, hz₂]

/-- The selected height function is continuous on the whole real axis. -/
theorem verticalHeight_continuous (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) : Continuous (verticalHeight hn hN a) := by
  rw [continuous_iff_continuousAt]
  exact fun x => verticalHeight_continuousAt hn hN a x

/-- The graph point is regular, including at its zero-height boundary points. -/
theorem verticalHeight_regular (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) :
    RegularAt a n ((x : ℂ) + (verticalHeight hn hN a x : ℂ) * I) := by
  have hw := verticalHeight_nonneg hn hN a x
  by_cases hpos : 0 < verticalHeight hn hN a x
  · apply regular_nonreal a hn
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, zero_mul,
      mul_one, add_zero]
    simpa using ne_of_gt hpos
  · have hw0 : verticalHeight hn hN a x = 0 := le_antisymm (le_of_not_gt hpos) hw
    have hreg : RegularAt a n (x : ℂ) := by
      by_contra hpole
      exact (not_lt_of_ge (le_of_not_gt hpos))
        ((verticalHeight_pos_iff hn hN a x).2 (Or.inl hpole))
    simpa [hw0] using hreg

/-- The selected graph is periodic with the phase period. -/
theorem verticalHeight_periodic (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) :
    verticalHeight hn hN a (x + period n) = verticalHeight hn hN a x := by
  apply verticalHeight_eq_of_q_im_profile hn hN a (x + period n) x
  intro y
  have harg : ((x + period n : ℝ) : ℂ) + (y : ℂ) * I =
      ((x : ℂ) + (y : ℂ) * I) + (period n : ℂ) := by
    push_cast
    ring
  rw [harg, periodic a hn ((x : ℂ) + (y : ℂ) * I)]
  simp

end Krzyz.Phase

end
end

end SourceGraphHeight

/- Original module Krzyz.Blaschke. -/
section SourceBlaschke

open Complex Filter Topology
open scoped ComplexConjugate

section
noncomputable section
namespace Krzyz.Trace

def blaschke (s z : ℂ) : ℂ := (z - s) / (1 - star s * z)

def blaschkeInv (s z : ℂ) : ℂ := (1 - star s * z) / (z - s)

def blaschkeSlope (s p : ℂ) : ℂ := p * (1 - star s * s) / (1 - star s * p) ^ 2

def blaschkeInvSlope (s p : ℂ) : ℂ := -p * (1 - star s * s) / (p - s) ^ 2

def reParts {N : ℕ} (C : ℂ) (b u : Fin N → ℂ) : Direction N where
  c := C.re
  b := fun j => (b j).re
  u := fun j => (u j).re

def imParts {N : ℕ} (C : ℂ) (b u : Fin N → ℂ) : Direction N where
  c := C.im
  b := fun j => (b j).im
  u := fun j => (u j).im

lemma reParts_complex (w : ℂ) : (w.re : ℂ) + I * (w.im : ℂ) = w := by
  calc
    (w.re : ℂ) + I * (w.im : ℂ) = (w.re : ℂ) + (w.im : ℂ) * I := by ring
    _ = w := Complex.re_add_im w

lemma imParts_complex (w : ℂ) : (w.re : ℂ) - I * (w.im : ℂ) = star w := by
  calc
    (w.re : ℂ) - I * (w.im : ℂ) = star ((w.re : ℂ) + I * (w.im : ℂ)) := by
      simp [Complex.conj_I]
      ring
    _ = star w := congrArg star (reParts_complex w)

lemma field_re_im_parts {N : ℕ} (v : Fin N → ℂ) (m : Fin N → ℝ)
    (C : ℂ) (b u : Fin N → ℂ) (z : ℂ) :
    field v m (reParts C b u) z + I * field v m (imParts C b u) z =
      C + ∑ j, ((m j : ℂ) * b j * U (v j) z + I * u j * herglotz (v j) z) := by
  have hsum :
      (∑ j, ((m j : ℂ) * (b j).re * U (v j) z + I * (u j).re * herglotz (v j) z)) +
        I * ∑ j, ((m j : ℂ) * (b j).im * U (v j) z + I * (u j).im * herglotz (v j) z) =
      ∑ j, (((m j : ℂ) * (b j).re * U (v j) z + I * (u j).re * herglotz (v j) z) +
        I * ((m j : ℂ) * (b j).im * U (v j) z + I * (u j).im * herglotz (v j) z)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ = ((C.re : ℂ) + I * (C.im : ℂ)) +
        ((∑ j, ((m j : ℂ) * (b j).re * U (v j) z + I * (u j).re * herglotz (v j) z)) +
          I * ∑ j, ((m j : ℂ) * (b j).im * U (v j) z + I * (u j).im * herglotz (v j) z)) := by
      simp only [field, reParts, imParts, mul_add, Finset.mul_sum]
      abel
    _ = C + ∑ j, ((m j : ℂ) * b j * U (v j) z + I * u j * herglotz (v j) z) := by
      rw [reParts_complex, hsum]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      calc
        _ = (m j : ℂ) * ((b j).re + I * (b j).im) * U (v j) z +
            I * ((u j).re + I * (u j).im) * herglotz (v j) z := by
          ring_nf
        _ = _ := by rw [reParts_complex (b j), reParts_complex (u j)]

lemma field_re_im_parts_minus {N : ℕ} (v : Fin N → ℂ) (m : Fin N → ℝ)
    (C : ℂ) (b u : Fin N → ℂ) (z : ℂ) :
    field v m (reParts C b u) z - I * field v m (imParts C b u) z =
      star C + ∑ j, ((m j : ℂ) * star (b j) * U (v j) z +
        I * star (u j) * herglotz (v j) z) := by
  have h := field_re_im_parts v m (star C) (fun j => star (b j))
    (fun j => star (u j)) z
  have hparts :
      field v m (reParts C b u) z - I * field v m (imParts C b u) z =
        field v m (reParts (star C) (fun j => star (b j)) (fun j => star (u j))) z +
          I * field v m (imParts (star C) (fun j => star (b j)) (fun j => star (u j))) z := by
    simp [field, reParts, imParts, Complex.conj_re, Complex.conj_im,
      Finset.sum_add_distrib]
    ring
  exact hparts.trans h

lemma blaschkeSlope_conj_U {s v : ℂ} (hs : s ≠ 0) (hv : ‖v‖ = 1)
    (hden : 1 - star s * v⁻¹ ≠ 0) :
    blaschkeSlope s v⁻¹ =
      -((1 - star s * s) / (2 * star s)) * star (U v s) := by
  have hvconj : star v = v⁻¹ := (Complex.inv_eq_conj hv).symm
  have hden' : 1 - v⁻¹ * star s ≠ 0 := by simpa [mul_comm] using hden
  unfold blaschkeSlope U
  simp [hvconj]
  field_simp [hs, hden, hden']

lemma inv_of_unit_product {p v : ℂ} (hpv : p * v = 1) : p⁻¹ = v := by
  have hp0 : p ≠ 0 := by
    intro hp
    rw [hp] at hpv
    simp at hpv
  calc
    p⁻¹ = p⁻¹ * (p * v) := by rw [hpv]; simp
    _ = (p⁻¹ * p) * v := by ring
    _ = v := by simp [hp0]

lemma herglotz_inv_form {p v z : ℂ} (hpv : p * v = 1)
    (hvz : 1 - v * z ≠ 0) (hpz : p - z ≠ 0) :
    herglotz v z = (p + z) / (p - z) := by
  have hp0 : p ≠ 0 := by
    intro hp
    have : p * v = 0 := by simp [hp]
    exact absurd (hpv.symm.trans this) (by norm_num)
  have hpInv := inv_of_unit_product hpv
  have hzInv : 1 - p⁻¹ * z ≠ 0 := by simpa [hpInv] using hvz
  unfold herglotz
  rw [← hpInv]
  field_simp [hp0, hvz, hzInv, hpz]

lemma U_inv_form {p v z : ℂ} (hpv : p * v = 1)
    (_hvz : 1 - v * z ≠ 0) (hpz : p - z ≠ 0) :
    U v z = -2 * p * z / (p - z) ^ 2 := by
  have hp0 : p ≠ 0 := by
    intro hp
    have : p * v = 0 := by simp [hp]
    exact absurd (hpv.symm.trans this) (by norm_num)
  have hpInv := inv_of_unit_product hpv
  have hden : 1 - v * z = (p - z) / p := by
    field_simp [hp0]
    linear_combination -z * hpv
  have hdenInv : 1 - p⁻¹ * z = (p - z) / p := by simpa [hpInv] using hden
  unfold U
  rw [← hpInv, hdenInv]
  field_simp [hp0, hpz, _hvz]

lemma blaschke_atom_identity {s p v z : ℂ} (hp : p = v⁻¹) (hv0 : v ≠ 0)
    (hz1 : 1 - star s * z ≠ 0) (hp1 : 1 - star s * p ≠ 0)
    (hvz : 1 - v * z ≠ 0) :
    (blaschke s z - blaschke s p) * U v z - blaschkeSlope s p * herglotz v z =
      -blaschkeSlope s p * herglotz (star s) z := by
  have hz1' : 1 - z * star s ≠ 0 := by simpa [mul_comm] using hz1
  have hp1' : 1 - p * star s ≠ 0 := by simpa [mul_comm] using hp1
  have hvz' : 1 - z * v ≠ 0 := by simpa [mul_comm] using hvz
  have hpv : p * v = 1 := by rw [hp]; simp [hv0]
  have hpz : p - z ≠ 0 := by
    intro h
    apply hvz
    have hpz' : p = z := sub_eq_zero.mp h
    have this : v * p = v * z := congrArg (fun w : ℂ => v * w) hpz'
    have hvp : v * p = 1 := by simpa [mul_comm] using hpv
    rw [hvp] at this
    exact sub_eq_zero.mpr this
  rw [U_inv_form hpv hvz hpz, herglotz_inv_form hpv hvz hpz]
  unfold blaschke blaschkeSlope herglotz
  field_simp [hz1, hp1, hvz, hz1', hp1', hvz', hpz]; ring

lemma blaschkeInv_atom_identity {s p v z : ℂ} (hp : p = v⁻¹) (hv0 : v ≠ 0)
    (hs : s ≠ 0) (hzs : z - s ≠ 0) (hps : p - s ≠ 0) (hvz : 1 - v * z ≠ 0)
    (hz1 : 1 - star s * z ≠ 0) :
    (blaschkeInv s z - blaschkeInv s p) * U v z -
      blaschkeInvSlope s p * herglotz v z =
      -blaschkeInvSlope s p * herglotz s⁻¹ z := by
  have hz1' : 1 - z * star s ≠ 0 := by simpa [mul_comm] using hz1
  have hvz' : 1 - z * v ≠ 0 := by simpa [mul_comm] using hvz
  have hsz : s - z ≠ 0 := by simpa using neg_ne_zero.mpr hzs
  have hpv : p * v = 1 := by rw [hp]; simp [hv0]
  have hpz : p - z ≠ 0 := by
    intro h
    apply hvz
    have hpz' : p = z := sub_eq_zero.mp h
    have this : v * p = v * z := congrArg (fun w : ℂ => v * w) hpz'
    have hvp : v * p = 1 := by simpa [mul_comm] using hpv
    rw [hvp] at this
    exact sub_eq_zero.mpr this
  have hsInv : 1 - s⁻¹ * z ≠ 0 := by
    intro h
    apply hzs
    have hzEq : s⁻¹ * z = 1 := (sub_eq_zero.mp h).symm
    have hzEq' : z = s := by
      calc
        z = (s * s⁻¹) * z := by simp [hs]
        _ = s * (s⁻¹ * z) := by ring
        _ = s := by rw [hzEq]; simp
    exact sub_eq_zero.mpr hzEq'
  rw [U_inv_form hpv hvz hpz, herglotz_inv_form hpv hvz hpz]
  have hHs : herglotz s⁻¹ z = (s + z) / (s - z) := by
    unfold herglotz
    field_simp [hs, hsInv, hsz]
  rw [hHs]
  unfold blaschkeInv blaschkeInvSlope
  field_simp [hs, hzs, hsz, hps, hvz, hz1, hz1', hvz', hpz]; ring

lemma one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  have he : w = 1 := (sub_eq_zero.mp h).symm
  have hn : ‖w‖ = 1 := by rw [he]; simp
  linarith

set_option maxHeartbeats 5000000 in
theorem pair_of_A_zero {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (v : Fin N → ℂ) (m : Fin N → ℝ) (s : ℂ)
    (hv : ∀ j, ‖v j‖ = 1) (hm : ∀ j, 0 < m j)
    (hs : ‖s‖ < 1) (hA : A n v m s = 0) :
    ∃ d e, Pair n v m d e := by
  have hnpos : 0 < n := by omega
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnpos)
  have hs0 : s ≠ 0 := by
    intro hs0
    have hzero : (0 : ℂ) - (n : ℂ) = 0 := by simpa [A, U, hs0] using hA
    have hEq : (0 : ℂ) = (n : ℂ) := sub_eq_zero.mp hzero
    exact hnC hEq.symm
  have hSumU : ∑ j, (m j : ℂ) * U (v j) s = (n : ℂ) := by
    have h' : (∑ j, (m j : ℂ) * U (v j) s) - (n : ℂ) = 0 := by
      simpa [A] using hA
    exact sub_eq_zero.mp h'
  have hSumUstar : ∑ j, (m j : ℂ) * star (U (v j) s) = (n : ℂ) := by
    have h := congrArg star hSumU
    simpa using h
  let r : ℝ := ‖s‖ / 2
  have hsNormPos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hrlt : r < 1 := by dsimp [r]; linarith
  have hrltS : r < ‖s‖ := by dsimp [r]; linarith
  let c : ℂ := star s
  let D : ℂ := 1 - c * s
  let C : ℂ := (n : ℂ) * (1 + c * s) / (2 * c)
  let b : Fin N → ℂ := fun j => blaschke s ((v j)⁻¹)
  let ell : Fin N → ℂ := fun j => blaschkeSlope s ((v j)⁻¹)
  let w : Fin N → ℂ := fun j => -I * (m j : ℂ) * ell j
  let Splus : ℂ := ∑ j, (m j : ℂ) * ell j
  let bm : Fin N → ℂ := fun j => blaschkeInv s ((v j)⁻¹)
  let ellm : Fin N → ℂ := fun j => blaschkeInvSlope s ((v j)⁻¹)
  let Sminus : ℂ := ∑ j, (m j : ℂ) * ellm j
  let d : Direction N := reParts C b w
  let e : Direction N := imParts C b w
  have hc0 : c ≠ 0 := by simpa [c] using star_ne_zero.mpr hs0
  have hcNorm : ‖c‖ < 1 := by simpa [c] using hs
  have hv0 (j : Fin N) : v j ≠ 0 := norm_pos_iff.mp (by rw [hv j]; exact zero_lt_one)
  have hpUnit (j : Fin N) : ‖(v j)⁻¹‖ = 1 := by simp [hv j]
  have hdenAtom (j : Fin N) : 1 - c * (v j)⁻¹ ≠ 0 := by
    apply one_sub_ne_zero_of_norm_lt_one
    rw [norm_mul, hpUnit]
    simpa using hcNorm
  have hEll (j : Fin N) : ell j = -(D / (2 * c)) * star (U (v j) s) := by
    dsimp [ell, D, c]
    exact blaschkeSlope_conj_U hs0 (hv j) (by simpa [c] using hdenAtom j)
  have hvS (j : Fin N) : 1 - v j * s ≠ 0 := by
    apply one_sub_ne_zero_of_norm_lt_one
    rw [norm_mul, hv j, one_mul]
    exact hs
  have hPoleS (j : Fin N) : (v j)⁻¹ - s ≠ 0 := by
    intro h
    have hEq := congrArg norm (sub_eq_zero.mp h)
    rw [hpUnit j] at hEq
    linarith
  have hEllm (j : Fin N) : ellm j = (D / (2 * s)) * U (v j) s := by
    have hpv : (v j)⁻¹ * v j = 1 := by simp [hv0 j]
    have hform := U_inv_form hpv (hvS j) (by
      simpa using hPoleS j)
    dsimp [ellm, blaschkeInvSlope, D, c]
    rw [hform]
    field_simp [hs0, hPoleS j]
  have hSumPlus : Splus = -(n : ℂ) * D / (2 * c) := by
    dsimp [Splus]
    calc
      ∑ j, (m j : ℂ) * ell j =
          ∑ j, (-(D / (2 * c))) * ((m j : ℂ) * star (U (v j) s)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hEll j]
        ring
      _ = (-(D / (2 * c))) * ∑ j, (m j : ℂ) * star (U (v j) s) := by
        rw [Finset.mul_sum]
      _ = -(n : ℂ) * D / (2 * c) := by rw [hSumUstar]; ring
  have hSumMinus : Sminus = (n : ℂ) * D / (2 * s) := by
    dsimp [Sminus]
    calc
      ∑ j, (m j : ℂ) * ellm j =
          ∑ j, (D / (2 * s)) * ((m j : ℂ) * U (v j) s) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hEllm j]
        ring
      _ = (D / (2 * s)) * ∑ j, (m j : ℂ) * U (v j) s := by
        rw [Finset.mul_sum]
      _ = (n : ℂ) * D / (2 * s) := by rw [hSumU]; ring
  have hBconj (j : Fin N) : bm j = star (b j) := by
    let p : ℂ := (v j)⁻¹
    have hp0 : p ≠ 0 := inv_ne_zero (hv0 j)
    have hpv : p * v j = 1 := by dsimp [p]; simp [hv0 j]
    have hpInv := inv_of_unit_product hpv
    have hpStar : star p = v j := by
      dsimp [p]
      simp [Complex.inv_eq_conj (hv j)]
    have hnum : 1 - c * p = p * (v j - c) := by
      calc
        1 - c * p = p * v j - p * c := by rw [hpv]; ring
        _ = p * (v j - c) := by ring
    have hpsv : p * (s * v j) = s := by
      calc
        p * (s * v j) = s * (p * v j) := by ring
        _ = s := by rw [hpv]; ring
    have hden : p - s = p * (1 - s * v j) := by
      calc
        p - s = p - p * (s * v j) := by rw [hpsv]
        _ = p * (1 - s * v j) := by ring
    have hden1 : 1 - s * v j ≠ 0 := by
      apply one_sub_ne_zero_of_norm_lt_one
      rw [norm_mul, hv j]
      simpa using hs
    change (1 - c * p) / (p - s) = star ((p - s) / (1 - c * p))
    simp [c, hpStar]
    have hnum' : 1 - star s * p = p * (v j - star s) := by simpa [c] using hnum
    have hcross : (1 - star s * p) * (1 - s * v j) =
        (v j - star s) * (p - s) := by
      calc
        (1 - star s * p) * (1 - s * v j) =
            p * (v j - star s) * (1 - s * v j) := by rw [hnum']
        _ = (v j - star s) * (p * (1 - s * v j)) := by ring
        _ = (v j - star s) * (p - s) := by rw [hden]
    have hps : p - s ≠ 0 := by simpa [p] using hPoleS j
    field_simp [hden1, hps]
    simpa [mul_comm] using hcross
  have hEllm_conj (j : Fin N) : ellm j = -star (ell j) := by
    let p : ℂ := (v j)⁻¹
    have hp0 : p ≠ 0 := inv_ne_zero (hv0 j)
    have hpv : p * v j = 1 := by dsimp [p]; simp [hv0 j]
    have hpInv := inv_of_unit_product hpv
    have hpStar : star p = v j := by
      dsimp [p]
      simp [Complex.inv_eq_conj (hv j)]
    have hpsv : p * (s * v j) = s := by
      calc
        p * (s * v j) = s * (p * v j) := by ring
        _ = s := by rw [hpv]; ring
    have hden : p - s = p * (1 - s * v j) := by
      calc
        p - s = p - p * (s * v j) := by rw [hpsv]
        _ = p * (1 - s * v j) := by ring
    have hden1 : 1 - s * v j ≠ 0 := by
      apply one_sub_ne_zero_of_norm_lt_one
      rw [norm_mul, hv j]
      simpa using hs
    change -p * (1 - c * s) / (p - s) ^ 2 =
      -star (p * (1 - c * s) / (1 - c * p) ^ 2)
    simp [c, hpStar]
    rw [hden]
    field_simp [hp0, hden1, hs0]
    have hpdv : p * (1 - star s * s) * v j = 1 - star s * s := by
      calc
        p * (1 - star s * s) * v j = (1 - star s * s) * (p * v j) := by ring
        _ = 1 - star s * s := by rw [hpv]; ring
    simpa using (congrArg (fun x : ℂ => -x) hpdv).symm
  have hzden (z : ℂ) (hzr : ‖z‖ < r) : 1 - c * z ≠ 0 := by
    apply one_sub_ne_zero_of_norm_lt_one
    have hz1 : ‖z‖ < 1 := lt_trans hzr hrlt
    rw [norm_mul]
    nlinarith [norm_nonneg c, norm_nonneg z]
  have hvz (j : Fin N) (z : ℂ) (hzr : ‖z‖ < r) : 1 - v j * z ≠ 0 := by
    apply one_sub_ne_zero_of_norm_lt_one
    have hz1 : ‖z‖ < 1 := lt_trans hzr hrlt
    simpa [norm_mul, hv j] using hz1
  have hpz (j : Fin N) (z : ℂ) (hzr : ‖z‖ < r) : (v j)⁻¹ - z ≠ 0 := by
    intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    rw [hpUnit j] at he
    have hz1 : ‖z‖ < 1 := lt_trans hzr hrlt
    linarith
  have hzs (z : ℂ) (hzr : ‖z‖ < r) : z - s ≠ 0 := by
    intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    have hlt : ‖z‖ < ‖s‖ := lt_trans hzr hrltS
    linarith
  have hinvNorm (z : ℂ) (hzr : ‖z‖ < r) : ‖s⁻¹ * z‖ < 1 := by
    have hratio : ‖s⁻¹ * z‖ = ‖z‖ / ‖s‖ := by
      rw [norm_mul, norm_inv]
      simp [div_eq_mul_inv, mul_comm]
    rw [hratio]
    apply (div_lt_one hsNormPos).2
    exact lt_trans hzr hrltS
  have hsInvDen (z : ℂ) (hzr : ‖z‖ < r) : 1 - s⁻¹ * z ≠ 0 :=
    one_sub_ne_zero_of_norm_lt_one (hinvNorm z hzr)
  have hstarC : star C = (n : ℂ) * (1 + s * c) / (2 * s) := by
    dsimp [C, c]
    simp [map_div₀, map_mul, map_add, map_one, map_ofNat]
  have hremPlus (z : ℂ) (hzr : ‖z‖ < r) :
      C = -Splus * herglotz c z - (n : ℂ) * blaschke s z := by
    rw [hSumPlus]
    dsimp [C, D]
    unfold blaschke herglotz
    have hden : 1 - z * star s ≠ 0 := by
      simpa [c, mul_comm] using hzden z hzr
    have hden' : star s - star s * star s * z ≠ 0 := by
      have := mul_ne_zero (star_ne_zero.mpr hs0) hden
      convert this using 1
      ring
    have hdenComm : 1 - z * c ≠ 0 := by simpa [mul_comm] using hzden z hzr
    have hdenC : c - c * c * z ≠ 0 := by
      have := mul_ne_zero hc0 (hzden z hzr)
      convert this using 1
      ring
    field_simp [hc0, hden, hden', hdenComm, hzden z hzr, hdenC]
    ring
  have hremMinus (z : ℂ) (hzr : ‖z‖ < r) :
      star C = -Sminus * herglotz s⁻¹ z - (n : ℂ) * blaschkeInv s z := by
    rw [hSumMinus, hstarC]
    have hH : herglotz s⁻¹ z = (s + z) / (s - z) := by
      have h := herglotz_inv_form (p := s) (v := s⁻¹) (z := z)
        (by simp [hs0]) (by simpa [mul_comm] using hsInvDen z hzr)
        (by have h := hzs z hzr; simpa using neg_ne_zero.mpr h)
      exact h
    rw [hH]
    dsimp [D, c]
    unfold blaschkeInv
    have hden : 1 - star s * z ≠ 0 := by
      simpa [c, mul_comm] using hzden z hzr
    have hsz : s - z ≠ 0 := by
      have h := hzs z hzr
      simpa using neg_ne_zero.mpr h
    field_simp [hs0, hzs z hzr, hsz, hden]
    simp only [starRingEnd_apply]
    ring
  have hAtomPlus (j : Fin N) (z : ℂ) (hzr : ‖z‖ < r) :
      b j * U (v j) z + ell j * herglotz (v j) z =
        blaschke s z * U (v j) z + ell j * herglotz c z := by
    have hp := blaschke_atom_identity (s := s) (p := (v j)⁻¹) (v := v j) (z := z)
      rfl (hv0 j) (hzden z hzr) (hdenAtom j) (hvz j z hzr)
    dsimp [b, ell, c] at hp ⊢
    linear_combination -hp
  have hAtomMinus (j : Fin N) (z : ℂ) (hzr : ‖z‖ < r) :
      blaschkeInv s z * U (v j) z + ellm j * herglotz s⁻¹ z =
        bm j * U (v j) z + ellm j * herglotz (v j) z := by
    have hp := blaschkeInv_atom_identity (s := s) (p := (v j)⁻¹) (v := v j) (z := z)
      rfl (hv0 j) hs0 (hzs z hzr) (hPoleS j) (hvz j z hzr) (hzden z hzr)
    dsimp [bm, ellm]
    linear_combination hp
  have hsumPlusField (z : ℂ) (hzr : ‖z‖ < r) :
      ∑ j, ((m j : ℂ) * b j * U (v j) z + I * w j * herglotz (v j) z) =
        blaschke s z * (∑ j, (m j : ℂ) * U (v j) z) + Splus * herglotz c z := by
    calc
      ∑ j, ((m j : ℂ) * b j * U (v j) z + I * w j * herglotz (v j) z) =
          ∑ j, ((m j : ℂ) * (b j * U (v j) z + ell j * herglotz (v j) z)) := by
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [w]
        ring_nf
        simp [Complex.I_sq]
      _ = ∑ j, ((m j : ℂ) * (blaschke s z * U (v j) z + ell j * herglotz c z)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hAtomPlus j z hzr]
      _ = (∑ j, (m j : ℂ) * (blaschke s z * U (v j) z)) +
          ∑ j, (m j : ℂ) * (ell j * herglotz c z) := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
      _ = blaschke s z * (∑ j, (m j : ℂ) * U (v j) z) + Splus * herglotz c z := by
        refine congrArg₂ (fun a b : ℂ => a + b) ?_ ?_
        · calc
            (∑ j, (m j : ℂ) * (blaschke s z * U (v j) z)) =
                ∑ j, blaschke s z * ((m j : ℂ) * U (v j) z) := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  ring
            _ = blaschke s z * ∑ j, (m j : ℂ) * U (v j) z := by rw [← Finset.mul_sum]
        · calc
            (∑ j, (m j : ℂ) * (ell j * herglotz c z)) =
                (∑ j, (m j : ℂ) * ell j) * herglotz c z := by
                  calc
                    _ = ∑ j, ((m j : ℂ) * ell j) * herglotz c z := by
                      apply Finset.sum_congr rfl
                      intro j hj
                      ring
                    _ = _ := by rw [← Finset.sum_mul]
            _ = Splus * herglotz c z := by rfl
  have hsumMinusField (z : ℂ) (hzr : ‖z‖ < r) :
      ∑ j, ((m j : ℂ) * star (b j) * U (v j) z + I * star (w j) * herglotz (v j) z) =
        blaschkeInv s z * (∑ j, (m j : ℂ) * U (v j) z) +
          Sminus * herglotz s⁻¹ z := by
    calc
      ∑ j, ((m j : ℂ) * star (b j) * U (v j) z + I * star (w j) * herglotz (v j) z) =
          ∑ j, ((m j : ℂ) * (bm j * U (v j) z + ellm j * herglotz (v j) z)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hBconj j, hEllm_conj j]
        have hstarw : star (w j) = I * (m j : ℂ) * star (ell j) := by
          dsimp [w]
          simp [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
        have hIprod : I * (I * (m j : ℂ) * star (ell j)) =
            -((m j : ℂ) * star (ell j)) := by
          calc
            I * (I * (m j : ℂ) * star (ell j)) =
                (I * I) * ((m j : ℂ) * star (ell j)) := by ring
            _ = (-1) * ((m j : ℂ) * star (ell j)) := by
              rw [← pow_two, Complex.I_sq]
            _ = _ := by ring
        rw [hstarw, hIprod]
        ring
      _ = ∑ j, ((m j : ℂ) * (blaschkeInv s z * U (v j) z + ellm j * herglotz s⁻¹ z)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [← hAtomMinus j z hzr]
      _ = (∑ j, (m j : ℂ) * (blaschkeInv s z * U (v j) z)) +
          ∑ j, (m j : ℂ) * (ellm j * herglotz s⁻¹ z) := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
      _ = blaschkeInv s z * (∑ j, (m j : ℂ) * U (v j) z) +
          Sminus * herglotz s⁻¹ z := by
        refine congrArg₂ (fun a b : ℂ => a + b) ?_ ?_
        · calc
            (∑ j, (m j : ℂ) * (blaschkeInv s z * U (v j) z)) =
                ∑ j, blaschkeInv s z * ((m j : ℂ) * U (v j) z) := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  ring
            _ = blaschkeInv s z * ∑ j, (m j : ℂ) * U (v j) z := by rw [← Finset.mul_sum]
        · calc
            (∑ j, (m j : ℂ) * (ellm j * herglotz s⁻¹ z)) =
                (∑ j, (m j : ℂ) * ellm j) * herglotz s⁻¹ z := by
                  calc
                    _ = ∑ j, ((m j : ℂ) * ellm j) * herglotz s⁻¹ z := by
                      apply Finset.sum_congr rfl
                      intro j hj
                      ring
                    _ = _ := by rw [← Finset.sum_mul]
            _ = Sminus * herglotz s⁻¹ z := by rfl
  have hfieldPlus (z : ℂ) (hzr : ‖z‖ < r) :
      field v m d z + I * field v m e z = A n v m z * blaschke s z := by
    change field v m (reParts C b w) z + I * field v m (imParts C b w) z = _
    rw [field_re_im_parts, hsumPlusField z hzr, hremPlus z hzr]
    unfold A
    ring
  have hfieldMinus (z : ℂ) (hzr : ‖z‖ < r) :
      field v m d z - I * field v m e z = A n v m z * blaschkeInv s z := by
    change field v m (reParts C b w) z - I * field v m (imParts C b w) z = _
    rw [field_re_im_parts_minus, hsumMinusField z hzr, hremMinus z hzr]
    unfold A
    ring
  let q : Fin N → ℝ := fun j =>
    (1 - ‖s‖ ^ 2) / Complex.normSq ((v j)⁻¹ - s)
  have hDreal : D = ((1 - ‖s‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [D, c]
    change 1 - star s * s = _
    have hss : star s * s = (Complex.normSq s : ℂ) := by
      have h := Complex.mul_conj (star s)
      simpa using h
    rw [hss, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hqpos (j : Fin N) : 0 < q j := by
    dsimp [q]
    apply div_pos
    · nlinarith [norm_nonneg s, hs]
    · exact Complex.normSq_pos.mpr (hPoleS j)
  have hBnorm (j : Fin N) : ‖b j‖ = 1 := by
    let p : ℂ := (v j)⁻¹
    have hp0 : p ≠ 0 := inv_ne_zero (hv0 j)
    have hpv : p * v j = 1 := by dsimp [p]; simp [hv0 j]
    have hpStar : star p = v j := by
      dsimp [p]
      simp [Complex.inv_eq_conj (hv j)]
    have hnum : 1 - c * p = p * star (p - s) := by
      calc
        1 - c * p = p * v j - p * c := by rw [hpv]; ring
        _ = p * (v j - c) := by ring
        _ = p * star (p - s) := by simp [hpStar, c]
    have hdenNorm : ‖1 - c * p‖ = ‖p - s‖ := by
      calc
        ‖1 - c * p‖ = ‖p‖ * ‖star (p - s)‖ := by rw [hnum, norm_mul]
        _ = ‖p - s‖ := by rw [norm_star, hpUnit j]; norm_num
    have hnorm : ‖blaschke s p‖ = 1 := by
      unfold blaschke
      rw [norm_div, hdenNorm]
      exact div_self (ne_of_gt (norm_pos_iff.mpr (hPoleS j)))
    simpa [b, p] using hnorm
  have hEllQ (j : Fin N) : ell j = (q j : ℂ) * b j := by
    let p : ℂ := (v j)⁻¹
    have hp0 : p ≠ 0 := inv_ne_zero (hv0 j)
    have hpv : p * v j = 1 := by dsimp [p]; simp [hv0 j]
    have hpStar : star p = v j := by
      dsimp [p]
      simp [Complex.inv_eq_conj (hv j)]
    have hden : 1 - c * p = p * star (p - s) := by
      calc
        1 - c * p = p * v j - p * c := by rw [hpv]; ring
        _ = p * (v j - c) := by ring
        _ = p * star (p - s) := by simp [hpStar, c]
    have hsq : (p - s) * star (p - s) = (Complex.normSq (p - s) : ℂ) :=
      Complex.mul_conj (p - s)
    have hqnorm : (q j : ℂ) * (Complex.normSq (p - s) : ℂ) = D := by
      dsimp [q, p]
      rw [hDreal]
      push_cast
      have hnzR : Complex.normSq ((v j)⁻¹ - s) ≠ 0 :=
        (Complex.normSq_pos.mpr (hPoleS j)).ne'
      have hnzC : (Complex.normSq ((v j)⁻¹ - s) : ℂ) ≠ 0 := by
        exact_mod_cast hnzR
      field_simp [hnzR, hnzC]
    have hden0 : 1 - c * p ≠ 0 := by simpa [p] using hdenAtom j
    have hdenfac : p * star (p - s) ≠ 0 := by rw [← hden]; exact hden0
    have hDidentity : 1 - star s * s = D := rfl
    have hstarD : star (p - s) ≠ 0 := star_ne_zero.mpr (hPoleS j)
    change blaschkeSlope s p = (q j : ℂ) * blaschke s p
    unfold blaschkeSlope blaschke
    rw [hDidentity]
    rw [hden]
    field_simp [hp0, hdenfac, hstarD]
    calc
      D = (q j : ℂ) * (Complex.normSq (p - s) : ℂ) := hqnorm.symm
      _ = (q j : ℂ) * ((p - s) * star (p - s)) := by rw [← hsq]
      _ = (p - s) * star (p - s) * (q j : ℂ) := by ring
  have hW (j : Fin N) : w j = -I * ((m j * q j : ℝ) : ℂ) * b j := by
    dsimp [w]
    rw [hEllQ j]
    push_cast
    ring
  have hunit (j : Fin N) : d.b j ^ 2 + e.b j ^ 2 = 1 := by
    change (b j).re ^ 2 + (b j).im ^ 2 = 1
    have hsq : Complex.normSq (b j) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hBnorm j]
      norm_num
    rw [Complex.normSq_apply] at hsq
    nlinarith [hsq]
  have htangent (j : Fin N) : d.b j * d.u j + e.b j * e.u j = 0 := by
    change (b j).re * (w j).re + (b j).im * (w j).im = 0
    rw [hW j]
    simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hWnorm (j : Fin N) : ‖w j‖ = m j * q j := by
    have hpos : 0 < m j * q j := mul_pos (hm j) (hqpos j)
    calc
      ‖w j‖ = ‖-I‖ * ‖((m j * q j : ℝ) : ℂ)‖ * ‖b j‖ := by
        rw [hW j, norm_mul, norm_mul]
      _ = m j * q j := by
        rw [norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hpos, hBnorm j]
        norm_num
  have hcoords (j : Fin N) : (w j).re ^ 2 + (w j).im ^ 2 = ‖w j‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hpositiveAt (j : Fin N) : 0 < d.u j ^ 2 + e.u j ^ 2 := by
    change 0 < (w j).re ^ 2 + (w j).im ^ 2
    rw [hcoords j, hWnorm j]
    nlinarith [mul_pos (hm j) (hqpos j)]
  let j₀ : Fin N := ⟨0, by omega⟩
  have hpositive : 0 < ∑ j, (d.u j ^ 2 + e.u j ^ 2) := by
    have hle : d.u j₀ ^ 2 + e.u j₀ ^ 2 ≤ ∑ j, (d.u j ^ 2 + e.u j ^ 2) :=
      Finset.single_le_sum (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.mem_univ j₀)
    linarith [hpositiveAt j₀]
  have hBprod (z : ℂ) (hzr : ‖z‖ < r) :
      blaschke s z * blaschkeInv s z = 1 := by
    have hden : 1 - z * star s ≠ 0 := by
      simpa [c, mul_comm] using hzden z hzr
    unfold blaschke blaschkeInv
    field_simp [hzs z hzr, hden]
  have hsquare (z : ℂ) (hzr : ‖z‖ < r) :
      field v m d z ^ 2 + field v m e z ^ 2 = A n v m z ^ 2 := by
    calc
      field v m d z ^ 2 + field v m e z ^ 2 =
          (field v m d z + I * field v m e z) *
            (field v m d z - I * field v m e z) := by
        rw [← sq_sub_sq, mul_pow, Complex.I_sq]
        ring
      _ = (A n v m z * blaschke s z) *
          (A n v m z * blaschkeInv s z) := by
        rw [hfieldPlus z hzr, hfieldMinus z hzr]
      _ = A n v m z ^ 2 := by
        calc
          _ = A n v m z ^ 2 * (blaschke s z * blaschkeInv s z) := by ring
          _ = _ := by rw [hBprod z hzr]; ring
  refine ⟨d, e, ?_⟩
  refine { unit := hunit, tangent := htangent, positive := hpositive, square := ?_ }
  apply Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hrpos)
  intro z hz
  have hzr : ‖z‖ < r := by
    have hdist : dist z 0 < r := Metric.mem_ball.mp hz
    simpa [dist_zero_right] using hdist
  exact hsquare z hzr

end Krzyz.Trace
end
end

end SourceBlaschke

/- Original module Krzyz.Second. -/
section SourceSecond

section
noncomputable section
namespace Krzyz.Trace

open Filter
open scoped Topology

/-- Restriction to the real axis followed by real part. -/
def realTrace (F : ℂ → ℂ) : ℝ → ℝ := fun t => (F (t : ℂ)).re

/-- Near a real point, the real derivative of the real trace is the real part
of the complex derivative. Analyticity supplies the neighborhood needed to
apply the pointwise complex-to-real derivative formula. -/
lemma trace_deriv_eventually (F : ℂ → ℂ) (hF : AnalyticAt ℂ F 0) :
    deriv (realTrace F) =ᶠ[𝓝 (0 : ℝ)] realTrace (deriv F) := by
  have hcast : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 (0 : ℂ)) :=
    by
      have hc : Continuous (fun t : ℝ => (t : ℂ)) := by fun_prop
      exact hc.continuousAt.tendsto
  have hdiff := hcast.eventually hF.hasFPowerSeriesAt.eventually_differentiableAt
  filter_upwards [hdiff] with t ht
  have hd := ht.hasDerivAt.real_of_complex
  change deriv (fun x : ℝ => (F (x : ℂ)).re) t = (deriv F (t : ℂ)).re
  exact hd.deriv

/-- The second derivative of the real trace is the real part of the complex
second derivative. -/
lemma iteratedDeriv_two_realTrace (F : ℂ → ℂ) (hF : AnalyticAt ℂ F 0) :
    iteratedDeriv 2 (realTrace F) 0 = (iteratedDeriv 2 F 0).re := by
  have hiter : iteratedDeriv 2 F 0 = deriv (deriv F) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  have hlhs : iteratedDeriv 2 (realTrace F) 0 =
      deriv (deriv (realTrace F)) 0 := by
    simp [iteratedDeriv_succ]
  calc
    iteratedDeriv 2 (realTrace F) 0 = deriv (deriv (realTrace F)) 0 := hlhs
    _ = deriv (realTrace (deriv F)) 0 :=
      (trace_deriv_eventually F hF).deriv_eq
    _ = (deriv (deriv F) 0).re := by
      have h := (trace_deriv_eventually (deriv F) hF.deriv).self_of_nhds
      simpa [realTrace] using h
    _ = (iteratedDeriv 2 F 0).re := (congrArg Complex.re hiter).symm

/-- Second derivative of the square of an affine function. -/
lemma iteratedDeriv_two_affine_sq (a b : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => (a + b * t) ^ 2) 0 = 2 * b ^ 2 := by
  let q : ℝ → ℝ := fun y => y ^ 2
  let p : ℝ → ℝ := fun t => a + b * t
  have hp1 : deriv p = fun _ => b := by
    funext t
    simp [p]
  have hp2 : iteratedDeriv 2 p 0 = 0 := by
    simp [iteratedDeriv_succ, hp1]
  have hq2 : iteratedDeriv 2 q (p 0) = 2 := by
    simp [q, iteratedDeriv_pow]
  have hq1 : deriv q (p 0) = 2 * p 0 := by
    simp [q]
  have hcomp := iteratedDeriv_scomp_two
    (hg := (by fun_prop : ContDiffAt ℝ 2 q (p 0)))
    (hf := (by fun_prop : ContDiffAt ℝ 2 p 0))
  simpa [q, p, Function.comp_def, hp1, hp2, hq1, hq2,
    mul_comm, mul_left_comm, mul_assoc] using hcomp

/-- The second derivative of the quadratic mass penalty. -/
lemma iteratedDeriv_two_penalty {N : ℕ} (n : ℕ) (δ : ℝ)
    (m u : Fin N → ℝ) :
    iteratedDeriv 2 (fun t : ℝ => δ * ∑ j : Fin N,
      (m j + t * u j - 1 / (n : ℝ)) ^ 2) 0 =
      2 * δ * ∑ j : Fin N, (u j) ^ 2 := by
  let c : ℝ := 1 / (n : ℝ)
  have hsum : iteratedDeriv 2 (fun t : ℝ => ∑ j : Fin N,
      (m j + t * u j - c) ^ 2) 0 =
      ∑ j : Fin N, 2 * (u j) ^ 2 := by
    rw [iteratedDeriv_fun_sum]
    · apply Finset.sum_congr rfl
      intro j hj
      have hrewrite : (fun t : ℝ => (m j + t * u j - c) ^ 2) =
          (fun t : ℝ => ((m j - c) + u j * t) ^ 2) := by
        funext t
        congr 1
        ring
      rw [hrewrite]
      simpa using iteratedDeriv_two_affine_sq (m j - c) (u j)
    · intro j hj
      fun_prop
  have hsumC2 : ContDiffAt ℝ 2
      (fun t : ℝ => ∑ j : Fin N, (m j + t * u j - c) ^ 2) 0 := by
    fun_prop
  rw [show (fun t : ℝ => δ * ∑ j : Fin N,
      (m j + t * u j - 1 / (n : ℝ)) ^ 2) =
        (fun t : ℝ => δ * ∑ j : Fin N, (m j + t * u j - c) ^ 2) by
          funext t; simp [c]]
  rw [iteratedDeriv_const_mul δ hsumC2, hsum, ← Finset.mul_sum]
  ring

/-- The objective whose primary part is `-Re F` and whose secondary part is
the quadratic deviation of the masses. -/
def objective {N : ℕ} (F : ℂ → ℂ) (n : ℕ) (δ : ℝ)
    (m u : Fin N → ℝ) : ℝ → ℝ :=
  fun t => -(realTrace F t) + δ * ∑ j : Fin N,
    (m j + t * u j - 1 / (n : ℝ)) ^ 2

lemma objective_contDiffAt {N : ℕ} (F : ℂ → ℂ) (n : ℕ) (δ : ℝ)
    (m u : Fin N → ℝ) (hF : AnalyticAt ℂ F 0) :
    ContDiffAt ℝ 2 (objective F n δ m u) 0 := by
  have htrace : ContDiffAt ℝ 2 (realTrace F) 0 :=
    hF.contDiffAt.real_of_complex
  change ContDiffAt ℝ 2 (fun t : ℝ => -(realTrace F t) +
    δ * ∑ j : Fin N, (m j + t * u j - 1 / (n : ℝ)) ^ 2) 0
  have hpen : ContDiffAt ℝ 2 (fun t : ℝ => δ * ∑ j : Fin N,
      (m j + t * u j - 1 / (n : ℝ)) ^ 2) 0 := by fun_prop
  exact htrace.neg.add hpen

lemma objective_iteratedDeriv_two {N : ℕ} (F : ℂ → ℂ) (n : ℕ) (δ : ℝ)
    (m u : Fin N → ℝ) (hF : AnalyticAt ℂ F 0) :
    iteratedDeriv 2 (objective F n δ m u) 0 =
      -(iteratedDeriv 2 F 0).re + 2 * δ * ∑ j : Fin N, (u j) ^ 2 := by
  have htrace : ContDiffAt ℝ 2 (realTrace F) 0 :=
    hF.contDiffAt.real_of_complex
  have hpen : ContDiffAt ℝ 2 (fun t : ℝ => δ * ∑ j : Fin N,
      (m j + t * u j - 1 / (n : ℝ)) ^ 2) 0 := by fun_prop
  have h := iteratedDeriv_add htrace.neg hpen
  calc
    iteratedDeriv 2 (objective F n δ m u) 0 =
        iteratedDeriv 2 ((fun t : ℝ => -(realTrace F t)) +
          (fun t : ℝ => δ * ∑ j : Fin N,
            (m j + t * u j - 1 / (n : ℝ)) ^ 2)) 0 := by
          rfl
    _ = iteratedDeriv 2 (fun t : ℝ => -(realTrace F t)) 0 +
          iteratedDeriv 2 (fun t : ℝ => δ * ∑ j : Fin N,
            (m j + t * u j - 1 / (n : ℝ)) ^ 2) 0 := h
    _ = -(iteratedDeriv 2 F 0).re + 2 * δ * ∑ j : Fin N, (u j) ^ 2 := by
          rw [iteratedDeriv_fun_neg, iteratedDeriv_two_realTrace F hF,
            iteratedDeriv_two_penalty]

/-- At a local maximum of a twice continuously differentiable real function,
the second derivative is nonpositive. -/
lemma localMax_iteratedDeriv_two_nonpos {f : ℝ → ℝ}
    (hcont : ContDiffAt ℝ 2 f 0) (hmax : IsLocalMax f 0) :
    iteratedDeriv 2 f 0 ≤ 0 := by
  by_contra hnot
  have hpos : 0 < deriv (deriv f) 0 := by
    have hnot' : ¬ deriv (deriv f) 0 ≤ 0 := by
      simpa [iteratedDeriv_succ] using hnot
    exact lt_of_not_ge hnot'
  have hmin : IsLocalMin f 0 :=
    isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hcont.continuousAt
  have heq : f =ᶠ[𝓝 (0 : ℝ)] fun _ : ℝ => f 0 := by
    filter_upwards [hmax, hmin] with t htmax htmin
    exact le_antisymm htmax htmin
  have hzero : iteratedDeriv 2 f 0 = 0 := by
    simpa [iteratedDeriv_const] using heq.iteratedDeriv_eq 2
  have hiter : iteratedDeriv 2 f 0 = deriv (deriv f) 0 := by
    simp [iteratedDeriv_succ]
  rw [hiter] at hzero
  linarith

/-- Two trace objectives whose analytic second derivatives cancel cannot both
have local maxima when their perturbation directions have positive squared
mass. This is the generic real optimization obstruction used by the trace
argument. -/
theorem no_simultaneous_local_maxima {N : ℕ} {F G : ℂ → ℂ}
    (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    (hFG : iteratedDeriv 2 F 0 + iteratedDeriv 2 G 0 = 0)
    (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (m u v : Fin N → ℝ)
    (hmass : 0 < ∑ j : Fin N, ((u j) ^ 2 + (v j) ^ 2))
    (hmaxF : IsLocalMax (objective F n δ m u) 0)
    (hmaxG : IsLocalMax (objective G n δ m v) 0) : False := by
  have hcontF := objective_contDiffAt F n δ m u hF
  have hcontG := objective_contDiffAt G n δ m v hG
  have hsecondF := localMax_iteratedDeriv_two_nonpos hcontF hmaxF
  have hsecondG := localMax_iteratedDeriv_two_nonpos hcontG hmaxG
  have hFGre : (iteratedDeriv 2 F 0).re + (iteratedDeriv 2 G 0).re = 0 := by
    have h := congrArg Complex.re hFG
    simpa using h
  have hcancel : -(iteratedDeriv 2 F 0).re - (iteratedDeriv 2 G 0).re = 0 := by
    linarith
  have hmass' : 0 < (∑ j : Fin N, (u j) ^ 2) +
      ∑ j : Fin N, (v j) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact hmass
  have hsum : iteratedDeriv 2 (objective F n δ m u) 0 +
      iteratedDeriv 2 (objective G n δ m v) 0 =
      2 * δ * ((∑ j : Fin N, (u j) ^ 2) +
        ∑ j : Fin N, (v j) ^ 2) := by
    rw [objective_iteratedDeriv_two F n δ m u hF,
      objective_iteratedDeriv_two G n δ m v hG]
    linarith
  have hpositive : 0 < iteratedDeriv 2 (objective F n δ m u) 0 +
      iteratedDeriv 2 (objective G n δ m v) 0 := by
    rw [hsum]
    positivity
  have hnonpos : iteratedDeriv 2 (objective F n δ m u) 0 +
      iteratedDeriv 2 (objective G n δ m v) 0 ≤ 0 := add_nonpos hsecondF hsecondG
  exact (not_lt_of_ge hnonpos) hpositive

end Krzyz.Trace
end
end

end SourceSecond

/- Original module Krzyz.Mixed. -/
section SourceMixed

section
noncomputable section

open Set Function
open Filter
open scoped ContDiff Topology

namespace Krzyz.Trace

abbrev E := ℂ × ℂ

def dir₁ : E := (1, 0)
def dir₂ : E := (0, 1)

def coordDeriv (v : E) (n : ℕ) (g : E → ℂ) : E → ℂ :=
  fun p => iteratedFDeriv ℂ n g p (fun _ : Fin n => v)

def line₂ (t z : ℂ) : E := (t, z)

def line₁ (z t : ℂ) : E := (z, t)

private def evalDir (v : E) (n : ℕ) :
    (E [×n]→L[ℂ] ℂ) →L[ℂ] ℂ :=
  ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) ℂ (fun _ => v)

def consDir (v w : E) (n : ℕ) : Fin (n + 1) → E :=
  Fin.cons w (fun _ => v)

lemma consDir_same (v : E) (n : ℕ) :
    consDir v v n = (fun _ : Fin (n + 1) => v) := by
  funext i
  cases i using Fin.cases <;> rfl

lemma partial_analyticAt {v : E} {n : ℕ} {g : E → ℂ} {p : E}
    (hg : AnalyticAt ℂ g p) : AnalyticAt ℂ (coordDeriv v n g) p := by
  obtain ⟨s, hs, hgs⟩ := hg.exists_mem_nhds_analyticOnNhd
  have hp : p ∈ s := mem_of_mem_nhds hs
  have hder : AnalyticOnNhd ℂ (iteratedFDeriv ℂ n g) s := hgs.iteratedFDeriv n
  have heval : AnalyticOnNhd ℂ (fun q => evalDir v n (iteratedFDeriv ℂ n g q)) s :=
    (evalDir v n).comp_analyticOnNhd hder
  change AnalyticAt ℂ (fun q => iteratedFDeriv ℂ n g q (fun _ => v)) p
  simpa [evalDir] using heval p hp

lemma fderiv_coordDeriv_apply {v w : E} {n : ℕ} {g : E → ℂ} {p : E}
    (hg : AnalyticAt ℂ g p) :
    fderiv ℂ (coordDeriv v n g) p w =
      iteratedFDeriv ℂ (n + 1) g p (consDir v w n) := by
  have hIter : AnalyticAt ℂ (iteratedFDeriv ℂ n g) p := by
    obtain ⟨s, hs, hgs⟩ := hg.exists_mem_nhds_analyticOnNhd
    have hp : p ∈ s := mem_of_mem_nhds hs
    exact hgs.iteratedFDeriv n p hp
  have hcomp := fderiv_comp p (evalDir v n).differentiableAt hIter.differentiableAt
  have hfd := fderiv_iteratedFDeriv (𝕜 := ℂ) (f := g) (n := n)
  change fderiv ℂ ((evalDir v n) ∘ iteratedFDeriv ℂ n g) p w = _
  rw [hcomp, hfd]
  simp [evalDir, consDir]

lemma coordDeriv_one_eq_fderiv {v : E} {g : E → ℂ} {p : E} :
    coordDeriv v 1 g p = fderiv ℂ g p v := by
  change iteratedFDeriv ℂ 1 g p (fun _ : Fin 1 => v) = _
  rw [iteratedFDeriv_one_apply]

lemma fderiv_coordDeriv_same {v : E} {n : ℕ} {g : E → ℂ} {p : E}
    (hg : AnalyticAt ℂ g p) :
    fderiv ℂ (coordDeriv v n g) p v = coordDeriv v (n + 1) g p := by
  rw [fderiv_coordDeriv_apply (v := v) (w := v) (n := n) hg]
  rw [consDir_same]
  rfl

lemma coordDeriv_succ_eq_on {s : Set E} (_hs : IsOpen s) {v : E} {n : ℕ}
    {g : E → ℂ} (hg : AnalyticOnNhd ℂ g s) :
    Set.EqOn (coordDeriv v (n + 1) g) (coordDeriv v 1 (coordDeriv v n g)) s := by
  intro p hp
  rw [coordDeriv_one_eq_fderiv]
  exact (fderiv_coordDeriv_same (v := v) (n := n) (hg p hp)).symm

lemma coordDeriv_one_commute {g : E → ℂ} {p : E}
    (hg : AnalyticAt ℂ g p) :
    coordDeriv dir₁ 1 (coordDeriv dir₂ 1 g) p =
      coordDeriv dir₂ 1 (coordDeriv dir₁ 1 g) p := by
  have hs : IsSymmSndFDerivAt ℂ g p :=
    hg.contDiffAt.isSymmSndFDerivAt_of_omega
  have hswap := hs.iteratedFDeriv_cons (v := dir₁) (w := dir₂)
  have hleft : consDir dir₂ dir₁ 1 = ![dir₁, dir₂] := by
    funext i
    fin_cases i <;> rfl
  have hright : consDir dir₁ dir₂ 1 = ![dir₂, dir₁] := by
    funext i
    fin_cases i <;> rfl
  rw [coordDeriv_one_eq_fderiv,
    fderiv_coordDeriv_apply (v := dir₂) (w := dir₁) (n := 1) hg,
    hleft]
  rw [coordDeriv_one_eq_fderiv,
    fderiv_coordDeriv_apply (v := dir₁) (w := dir₂) (n := 1) hg,
    hright]
  exact hswap

lemma coordDeriv_one_commute_n {s : Set E} (hs : IsOpen s) {g : E → ℂ}
    (hg : AnalyticOnNhd ℂ g s) (n : ℕ) :
    Set.EqOn (coordDeriv dir₁ 1 (coordDeriv dir₂ n g))
      (coordDeriv dir₂ n (coordDeriv dir₁ 1 g)) s := by
  induction n with
  | zero =>
      intro p hp
      have h0 : coordDeriv dir₂ 0 g = g := by
        funext q
        simp [coordDeriv]
      rw [h0]
      simp [coordDeriv]
  | succ n ih =>
      intro p hp
      have hGn : AnalyticAt ℂ (coordDeriv dir₂ n g) p :=
        partial_analyticAt (v := dir₂) (n := n) (hg p hp)
      have hEqStep : Set.EqOn (coordDeriv dir₂ (n + 1) g)
          (coordDeriv dir₂ 1 (coordDeriv dir₂ n g)) s := by
        intro q hq
        rw [coordDeriv_one_eq_fderiv]
        exact (fderiv_coordDeriv_same (v := dir₂) (n := n) (hg q hq)).symm
      have hEqStepAt : coordDeriv dir₂ (n + 1) g =ᶠ[𝓝 p]
          coordDeriv dir₂ 1 (coordDeriv dir₂ n g) := by
        filter_upwards [IsOpen.mem_nhds hs hp] with q hq
        exact hEqStep hq
      have hEqIHAt : coordDeriv dir₁ 1 (coordDeriv dir₂ n g) =ᶠ[𝓝 p]
          coordDeriv dir₂ n (coordDeriv dir₁ 1 g) := by
        filter_upwards [IsOpen.mem_nhds hs hp] with q hq
        exact ih hq
      have hD1 : AnalyticAt ℂ (coordDeriv dir₁ 1 g) p :=
        partial_analyticAt (v := dir₁) (n := 1) (hg p hp)
      rw [coordDeriv_one_eq_fderiv]
      rw [hEqStepAt.fderiv_eq]
      rw [← coordDeriv_one_eq_fderiv]
      rw [coordDeriv_one_commute hGn]
      rw [coordDeriv_one_eq_fderiv]
      rw [hEqIHAt.fderiv_eq]
      rw [fderiv_coordDeriv_same (v := dir₂) (n := n) hD1]

lemma coordDeriv_congr_eventuallyEq {g h : E → ℂ} {p : E}
    (heq : g =ᶠ[𝓝 p] h) (v : E) (n : ℕ) :
    coordDeriv v n g p = coordDeriv v n h p := by
  have hIter := heq.iteratedFDeriv ℂ n
  have hp := hIter.eq_of_nhds
  exact congrArg (fun T => T (fun _ : Fin n => v)) hp

lemma coordDeriv_two_commute_n {s : Set E} (hs : IsOpen s) {g : E → ℂ}
    (hg : AnalyticOnNhd ℂ g s) (n : ℕ) :
    Set.EqOn (coordDeriv dir₁ 2 (coordDeriv dir₂ n g))
      (coordDeriv dir₂ n (coordDeriv dir₁ 2 g)) s := by
  have hg₂ : AnalyticOnNhd ℂ (coordDeriv dir₂ n g) s := fun p hp =>
    partial_analyticAt (v := dir₂) (n := n) (hg p hp)
  have hg₁ : AnalyticOnNhd ℂ (coordDeriv dir₁ 1 g) s := fun p hp =>
    partial_analyticAt (v := dir₁) (n := 1) (hg p hp)
  have hcomm := coordDeriv_one_commute_n hs hg n
  have hcomm₁ := coordDeriv_one_commute_n hs hg₁ n
  intro p hp
  have hcommAt : coordDeriv dir₁ 1 (coordDeriv dir₂ n g) =ᶠ[𝓝 p]
      coordDeriv dir₂ n (coordDeriv dir₁ 1 g) := by
    filter_upwards [IsOpen.mem_nhds hs hp] with q hq
    exact hcomm hq
  have hsuccL := coordDeriv_succ_eq_on hs hg₂ (n := 1) (v := dir₁)
  have hsuccLat : coordDeriv dir₁ 2 (coordDeriv dir₂ n g) p =
      coordDeriv dir₁ 1 (coordDeriv dir₁ 1 (coordDeriv dir₂ n g)) p := by
    exact hsuccL hp
  have hder : coordDeriv dir₁ 1 (coordDeriv dir₁ 1 (coordDeriv dir₂ n g)) p =
      coordDeriv dir₁ 1 (coordDeriv dir₂ n (coordDeriv dir₁ 1 g)) p := by
    rw [coordDeriv_one_eq_fderiv]
    rw [coordDeriv_one_eq_fderiv]
    have hd := congrArg (fun T : E →L[ℂ] ℂ => T dir₁) hcommAt.fderiv_eq
    exact hd
  have hsuccR := coordDeriv_succ_eq_on hs hg (n := 1) (v := dir₁)
  have hsuccRat : coordDeriv dir₁ 2 g p = coordDeriv dir₁ 1 (coordDeriv dir₁ 1 g) p :=
    hsuccR hp
  have heqInner : coordDeriv dir₁ 2 g =ᶠ[𝓝 p]
      (coordDeriv dir₁ 1 (coordDeriv dir₁ 1 g)) := by
    filter_upwards [IsOpen.mem_nhds hs hp] with q hq
    exact hsuccR hq
  have hinner := coordDeriv_congr_eventuallyEq heqInner dir₂ n
  calc
    coordDeriv dir₁ 2 (coordDeriv dir₂ n g) p =
        coordDeriv dir₁ 1 (coordDeriv dir₁ 1 (coordDeriv dir₂ n g)) p := hsuccLat
    _ = coordDeriv dir₁ 1 (coordDeriv dir₂ n (coordDeriv dir₁ 1 g)) p := hder
    _ = coordDeriv dir₂ n (coordDeriv dir₁ 1 (coordDeriv dir₁ 1 g)) p := hcomm₁ hp
    _ = coordDeriv dir₂ n (coordDeriv dir₁ 2 g) p := hinner.symm

lemma hasFDerivAt_line₂ (t z : ℂ) :
    HasFDerivAt (line₂ t) (ContinuousLinearMap.inr ℂ ℂ ℂ) z := by
  have hlin : ContinuousLinearMap.prod (0 : ℂ →L[ℂ] ℂ)
      (ContinuousLinearMap.id ℂ ℂ) = ContinuousLinearMap.inr ℂ ℂ ℂ := by
    ext <;> simp
  convert (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z) using 1
  · ext x <;> rfl
  · exact hlin

lemma hasFDerivAt_line₁ (t z : ℂ) :
    HasFDerivAt (fun w => line₁ w t) (ContinuousLinearMap.inl ℂ ℂ ℂ) z := by
  have hlin : (ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ) =
      ContinuousLinearMap.inl ℂ ℂ ℂ := by
    ext <;> simp
  convert (hasFDerivAt_id z).prodMk (hasFDerivAt_const t z) using 1
  · ext x <;> rfl
  · exact hlin

lemma deriv_coordDeriv_line₂ {n : ℕ} {g : E → ℂ} {t z : ℂ}
    (hg : AnalyticAt ℂ g (line₂ t z)) :
    deriv (fun y => coordDeriv dir₂ n g (line₂ t y)) z =
      coordDeriv dir₂ (n + 1) g (line₂ t z) := by
  have hpart := (partial_analyticAt (v := dir₂) (n := n) hg).differentiableAt.hasFDerivAt
  have hcomp := hpart.comp z (hasFDerivAt_line₂ t z)
  change deriv (coordDeriv dir₂ n g ∘ line₂ t) z = _
  rw [hcomp.hasDerivAt.deriv]
  change fderiv ℂ (coordDeriv dir₂ n g) (line₂ t z) dir₂ = _
  rw [fderiv_coordDeriv_apply (v := dir₂) (w := dir₂) hg]
  rw [consDir_same]
  rfl

lemma deriv_coordDeriv_line₁ {n : ℕ} {g : E → ℂ} {t z : ℂ}
    (hg : AnalyticAt ℂ g (line₁ z t)) :
    deriv (fun y => coordDeriv dir₁ n g (line₁ y t)) z =
      coordDeriv dir₁ (n + 1) g (line₁ z t) := by
  have hpart := (partial_analyticAt (v := dir₁) (n := n) hg).differentiableAt.hasFDerivAt
  have hcomp := hpart.comp z (hasFDerivAt_line₁ t z)
  change deriv (coordDeriv dir₁ n g ∘ fun y => line₁ y t) z = _
  rw [hcomp.hasDerivAt.deriv]
  change fderiv ℂ (coordDeriv dir₁ n g) (line₁ z t) dir₁ = _
  rw [fderiv_coordDeriv_apply (v := dir₁) (w := dir₁) hg]
  rw [consDir_same]
  rfl

lemma iteratedDeriv_line₂_eq {s : Set E} (hs : IsOpen s) {g : E → ℂ}
    (hg : AnalyticOnNhd ℂ g s) (t z : ℂ) (hz : line₂ t z ∈ s) (n : ℕ) :
    iteratedDeriv n (fun y => g (line₂ t y)) z =
      coordDeriv dir₂ n g (line₂ t z) := by
  let V : Set ℂ := (line₂ t) ⁻¹' s
  have hcont : Continuous (line₂ t) := by
    change Continuous (fun y : ℂ => (t, y))
    exact continuous_const.prodMk continuous_id
  have hV : IsOpen V := hcont.isOpen_preimage s hs
  have ih : ∀ n, ∀ y ∈ V,
      iteratedDeriv n (fun y => g (line₂ t y)) y = coordDeriv dir₂ n g (line₂ t y) := by
    intro m
    induction m with
    | zero =>
        intro y hy
        simp [coordDeriv]
    | succ m ihm =>
        intro y hy
        have hEq : Set.EqOn (iteratedDeriv m (fun y => g (line₂ t y)))
            (fun y => coordDeriv dir₂ m g (line₂ t y)) V :=
          fun x hx => ihm x hx
        have hEq' := hEq.iteratedDeriv_of_isOpen hV 1
        rw [iteratedDeriv_succ, ← iteratedDeriv_one, hEq' hy,
          iteratedDeriv_one]
        exact deriv_coordDeriv_line₂ (hg (line₂ t y) hy)
  exact ih n z hz

lemma iteratedDeriv_line₁_eq {s : Set E} (hs : IsOpen s) {g : E → ℂ}
    (hg : AnalyticOnNhd ℂ g s) (z t : ℂ) (hz : line₁ z t ∈ s) (n : ℕ) :
    iteratedDeriv n (fun y => g (line₁ y t)) z =
      coordDeriv dir₁ n g (line₁ z t) := by
  let V : Set ℂ := (fun y => line₁ y t) ⁻¹' s
  have hcont : Continuous (fun y : ℂ => line₁ y t) := by
    change Continuous (fun y : ℂ => (y, t))
    exact continuous_id.prodMk continuous_const
  have hV : IsOpen V := hcont.isOpen_preimage s hs
  have ih : ∀ n, ∀ y ∈ V,
      iteratedDeriv n (fun y => g (line₁ y t)) y = coordDeriv dir₁ n g (line₁ y t) := by
    intro m
    induction m with
    | zero =>
        intro y hy
        simp [coordDeriv]
    | succ m ihm =>
        intro y hy
        have hEq : Set.EqOn (iteratedDeriv m (fun y => g (line₁ y t)))
            (fun y => coordDeriv dir₁ m g (line₁ y t)) V :=
          fun x hx => ihm x hx
        have hEq' := hEq.iteratedDeriv_of_isOpen hV 1
        rw [iteratedDeriv_succ, ← iteratedDeriv_one, hEq' hy,
          iteratedDeriv_one]
        exact deriv_coordDeriv_line₁ (hg (line₁ y t) hy)
  exact ih n z hz

/-- Joint analyticity makes the coefficient function analytic near the origin. -/
theorem coeff_analyticAt_uncurry {n : ℕ} {F : ℂ → ℂ → ℂ}
    (h : AnalyticAt ℂ (Function.uncurry F) ((0, 0) : E)) :
    AnalyticAt ℂ (fun t => coeff n (F t)) 0 := by
  let U : E → ℂ := Function.uncurry F
  obtain ⟨r, hr, hU⟩ := h.exists_ball_analyticOnNhd
  let s : Set E := Metric.ball (0 : E) r
  have hs : IsOpen s := Metric.isOpen_ball
  have hzero : (0 : E) ∈ s := Metric.mem_ball_self hr
  have hcoord : AnalyticAt ℂ (coordDeriv dir₂ n U) 0 :=
    partial_analyticAt (v := dir₂) (n := n) (g := U) (hU 0 hzero)
  have hline : AnalyticAt ℂ (fun t : ℂ => (t, (0 : ℂ))) 0 :=
    analyticAt_id.prod analyticAt_const
  have hcomp : AnalyticAt ℂ
      (fun t => coordDeriv dir₂ n U (t, (0 : ℂ))) 0 := by
    convert (AnalyticAt.comp (g := coordDeriv dir₂ n U)
      (f := fun t : ℂ => (t, (0 : ℂ))) (x := 0) hcoord hline) using 1
    rfl
  have hfac : (n.factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmodel : AnalyticAt ℂ
      (fun t => coordDeriv dir₂ n U (t, (0 : ℂ)) /
        (n.factorial : ℂ)) 0 := by
    exact hcomp.div analyticAt_const hfac
  have hEq : (fun t => coeff n (F t)) =ᶠ[𝓝 (0 : ℂ)]
      (fun t => coordDeriv dir₂ n U (t, (0 : ℂ)) /
        (n.factorial : ℂ)) := by
    have hT : {t : ℂ | (t, (0 : ℂ)) ∈ s} ∈ 𝓝 (0 : ℂ) := by
      have hcont : Continuous (fun t : ℂ => (t, (0 : ℂ))) := by
        exact continuous_id.prodMk continuous_const
      exact hcont.continuousAt.preimage_mem_nhds (hs.mem_nhds hzero)
    filter_upwards [hT] with t ht
    have hslice := iteratedDeriv_line₂_eq hs hU t 0 (by simpa [line₂] using ht) n
    change iteratedDeriv n (fun z => F t z) 0 / (n.factorial : ℂ) = _
    simpa [coeff, U, Function.uncurry, line₂] using
      congrArg (fun c : ℂ => c / (n.factorial : ℂ)) hslice
  exact (analyticAt_congr hEq).2 hmodel

lemma coeff_eventually_eq_partial {n : ℕ} {F : ℂ → ℂ → ℂ}
    (h : AnalyticAt ℂ (Function.uncurry F) ((0, 0) : E)) :
    (fun t => coeff n (F t)) =ᶠ[𝓝 (0 : ℂ)]
      (fun t => coordDeriv dir₂ n (Function.uncurry F) (t, (0 : ℂ)) /
        (n.factorial : ℂ)) := by
  obtain ⟨r, hr, hU⟩ := h.exists_ball_analyticOnNhd
  let s : Set E := Metric.ball (0 : E) r
  have hs : IsOpen s := Metric.isOpen_ball
  have hzero : (0 : E) ∈ s := Metric.mem_ball_self hr
  have hT : {t : ℂ | (t, (0 : ℂ)) ∈ s} ∈ 𝓝 (0 : ℂ) := by
    have hcont : Continuous (fun t : ℂ => (t, (0 : ℂ))) :=
      continuous_id.prodMk continuous_const
    exact hcont.continuousAt.preimage_mem_nhds (hs.mem_nhds hzero)
  filter_upwards [hT] with t ht
  have hslice := iteratedDeriv_line₂_eq hs hU t 0 (by simpa [line₂] using ht) n
  change iteratedDeriv n (fun z => F t z) 0 / (n.factorial : ℂ) = _
  simpa [coeff, Function.uncurry, line₂] using
    congrArg (fun c : ℂ => c / (n.factorial : ℂ)) hslice

theorem iteratedDeriv_two_coeff_eq_coeff_iteratedDeriv_two
    {n : ℕ} {F : ℂ → ℂ → ℂ}
    (h : AnalyticAt ℂ (Function.uncurry F) ((0, 0) : E)) :
    iteratedDeriv 2 (fun t => coeff n (F t)) 0 =
      coeff n (fun z => iteratedDeriv 2 (fun t => F t z) 0) := by
  obtain ⟨r, hr, hU⟩ := h.exists_ball_analyticOnNhd
  let s : Set E := Metric.ball (0 : E) r
  have hs : IsOpen s := Metric.isOpen_ball
  have hzero : (0 : E) ∈ s := Metric.mem_ball_self hr
  have hleftEvent := coeff_eventually_eq_partial (n := n) h
  have hleft := hleftEvent.iteratedDeriv_eq 2
  have hG₂ : AnalyticOnNhd ℂ (coordDeriv dir₂ n (Function.uncurry F)) s := by
    intro p hp
    exact partial_analyticAt (v := dir₂) (n := n) (hU p hp)
  have hleftSlice := iteratedDeriv_line₁_eq hs hG₂ 0 0 hzero 2
  have hleftCalc : iteratedDeriv 2 (fun t => coeff n (F t)) 0 =
      coordDeriv dir₁ 2 (coordDeriv dir₂ n (Function.uncurry F)) (0, 0) /
        (n.factorial : ℂ) := by
    rw [hleft, iteratedDeriv_div_const]
    have hs := congrArg (fun c : ℂ => c / (n.factorial : ℂ)) hleftSlice
    simpa [line₁] using hs
  have hrightEvent :
      (fun z => iteratedDeriv 2 (fun t => F t z) 0) =ᶠ[𝓝 (0 : ℂ)]
        (fun z => coordDeriv dir₁ 2 (Function.uncurry F) ((0 : ℂ), z)) := by
    have hT : {z : ℂ | ((0 : ℂ), z) ∈ s} ∈ 𝓝 (0 : ℂ) := by
      have hcont : Continuous (fun z : ℂ => ((0 : ℂ), z)) :=
        continuous_const.prodMk continuous_id
      exact hcont.continuousAt.preimage_mem_nhds (hs.mem_nhds hzero)
    filter_upwards [hT] with z hz
    have hslice := iteratedDeriv_line₁_eq hs hU 0 z (by simpa [line₁] using hz) 2
    simpa [Function.uncurry, line₁] using hslice
  have hright := hrightEvent.iteratedDeriv_eq n
  have hG₁ : AnalyticOnNhd ℂ (coordDeriv dir₁ 2 (Function.uncurry F)) s := by
    intro p hp
    exact partial_analyticAt (v := dir₁) (n := 2) (hU p hp)
  have hrightSlice := iteratedDeriv_line₂_eq hs hG₁ 0 0 hzero n
  have hrightCalc : coeff n (fun z => iteratedDeriv 2 (fun t => F t z) 0) =
      coordDeriv dir₂ n (coordDeriv dir₁ 2 (Function.uncurry F)) (0, 0) /
        (n.factorial : ℂ) := by
    change iteratedDeriv n (fun z => iteratedDeriv 2 (fun t => F t z) 0) 0 /
      (n.factorial : ℂ) = _
    rw [hright]
    have hs := congrArg (fun c : ℂ => c / (n.factorial : ℂ)) hrightSlice
    simpa [line₂] using hs
  have hcomm := coordDeriv_two_commute_n hs hU n hzero
  have hp : (0 : E) = ((0 : ℂ), (0 : ℂ)) := by ext <;> simp
  rw [hp] at hcomm
  have hcomm' : coordDeriv dir₁ 2 (coordDeriv dir₂ n (Function.uncurry F)) (0, 0) =
      coordDeriv dir₂ n (coordDeriv dir₁ 2 (Function.uncurry F)) (0, 0) := hcomm
  rw [hleftCalc, hrightCalc, hcomm']

end Krzyz.Trace
end
end

end SourceMixed

/- Original module Krzyz.SumVariations. -/
section SourceSumVariations

/-!
# The trace identity before extracting the coefficient

The two velocities give the same sum of squared fields and accelerations
as the common rotation. This is an identity of analytic germs in z.
-/

open Complex Filter Topology
section
noncomputable section
namespace Krzyz.Trace

variable {n N : ℕ} {v : Fin N → ℂ} {m : Fin N → ℝ} {d e : Direction N}

lemma field_spin (n : ℕ) (v : Fin N → ℂ) (m : Fin N → ℝ) (z : ℂ) :
    field v m (spin n N) z = A n v m z := by
  simp [field, spin, A, sub_eq_add_neg, add_comm]

lemma Pair.accelerations (p : Pair n v m d e) (z : ℂ) :
    acceleration v m d z + acceleration v m e z = acceleration v m (spin n N) z := by
  unfold acceleration
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hunit : (d.b j : ℂ) ^ 2 + (e.b j : ℂ) ^ 2 = 1 := by exact_mod_cast p.unit j
  have htangent : (d.b j : ℂ) * d.u j + (e.b j : ℂ) * e.u j = 0 := by exact_mod_cast p.tangent j
  simp only [spin, ofReal_zero, ofReal_one]
  calc
    _ = 2 * (d.b j * (d.u j : ℂ) + e.b j * (e.u j : ℂ)) * U (v j) z +
        I * m j * ((d.b j : ℂ) ^ 2 + (e.b j : ℂ) ^ 2) * U (v j) z * herglotz (v j) z := by ring
    _ = _ := by rw [hunit, htangent]; ring

def secondFn (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) (z : ℂ) : ℂ :=
  iteratedDeriv 2 (fun t => family ξ v m d t z) 0

lemma regular_near (v : Fin N → ℂ) : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j, v j * z ≠ 1 := by
  apply eventually_all.mpr
  intro j
  exact (continuousAt_const.mul (continuousAt_id' _) : ContinuousAt
    (fun z : ℂ => v j * z) 0).eventually_ne (by simp)

theorem Pair.sum_second (p : Pair n v m d e) (ξ : ℂ) :
    (fun z => secondFn ξ v m d z + secondFn ξ v m e z) =ᶠ[𝓝 (0 : ℂ)]
      secondFn ξ v m (spin n N) := by
  filter_upwards [regular_near v, p.square] with z hz hsq
  simp only [secondFn, second_at_zero _ _ _ hz, field_spin]
  rw [← add_mul, sub_add_sub_comm, ← mul_add, p.accelerations, hsq]

end Krzyz.Trace
end
end

end SourceSumVariations

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Conjectures.ArxivProblems.KrzyzCoefficients.Part07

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

/- Original module Krzyz.Cutoff. -/
section SourceCutoff

open Complex Metric Set Topology
section
noncomputable section
namespace Krzyz.Trace

variable {N : ℕ}

lemma herglotz_re_ge_third {v z : ℂ} (hv : ‖v‖ = 1) (hz : ‖z‖ = 1 / 2) :
    (1 / 3 : ℝ) ≤ (herglotz v z).re := by
  have hw : v * z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right, norm_mul, hv, hz] using
      (show (1 / 2 : ℝ) < 1 by norm_num)
  have h := le_re_herglotzRieszKernel
    (c := (0 : ℂ)) (R := (1 : ℝ)) (z := (1 : ℂ)) (w := v * z)
    (by simp) hw
  have h' : (1 - (1 / 2 : ℝ)) / (1 + 1 / 2) ≤ (herglotz v z).re := by
    simpa [herglotz, norm_mul, hv, hz] using h
  norm_num at h' ⊢
  exact h'

set_option maxHeartbeats 1000000 in
lemma atomFn_analyticOn {ξ : ℂ} (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hv : ∀ j, ‖v j‖ = 1) :
    AnalyticOnNhd ℂ (atomFn ξ v m) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hsum : AnalyticAt ℂ (fun w : ℂ => ∑ j, (m j : ℂ) * herglotz (v j) w) z := by
    apply Finset.analyticAt_fun_sum
    intro j _
    have hw : ‖v j * z‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right, norm_mul, hv j] using hz
    have hne : 1 - v j * z ≠ 0 := by
      intro he
      have he' : v j * z = 1 := (sub_eq_zero.mp he).symm
      have hnorm := congrArg norm he'
      rw [norm_one] at hnorm
      exact (ne_of_lt hw) hnorm
    have hmux : AnalyticAt ℂ (fun w : ℂ => v j * w) z :=
      (analyticAt_const (v := v j)).mul analyticAt_id
    have hnum : AnalyticAt ℂ (fun w : ℂ => 1 + v j * w) z :=
      (analyticAt_const (v := (1 : ℂ))).add hmux
    have hden : AnalyticAt ℂ (fun w : ℂ => 1 - v j * w) z :=
      (analyticAt_const (v := (1 : ℂ))).sub hmux
    change AnalyticAt ℂ (fun w : ℂ => (m j : ℂ) * ((1 + v j * w) / (1 - v j * w))) z
    exact (analyticAt_const (v := (m j : ℂ))).mul (hnum.div hden hne)
  exact (analyticAt_const (v := ξ)).mul (hsum.neg.cexp')

lemma atomFn_norm_le (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hξ : ‖ξ‖ = 1) (hv : ∀ j, ‖v j‖ = 1) (hm : ∀ j, 0 ≤ m j)
    {z : ℂ} (hz : ‖z‖ = 1 / 2) :
    ‖atomFn ξ v m z‖ ≤ Real.exp (-(∑ j, m j) / 3) := by
  have hsum : (∑ j, m j) / 3 ≤ (∑ j, (m j : ℂ) * herglotz (v j) z).re := by
    rw [Complex.re_sum]
    calc
      (∑ j, m j) / 3 = ∑ j, m j / 3 := by rw [Finset.sum_div]
      _ ≤ ∑ j, ((m j : ℂ) * herglotz (v j) z).re := by
        apply Finset.sum_le_sum
        intro j _
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        simpa [div_eq_mul_inv] using
          (mul_le_mul_of_nonneg_left (herglotz_re_ge_third (hv j) hz) (hm j))
  rw [atomFn, norm_mul, hξ, one_mul, Complex.norm_exp, Complex.neg_re]
  simpa only [neg_div] using (Real.exp_le_exp.mpr (neg_le_neg hsum))

lemma atomFn_diffContOnCl (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hv : ∀ j, ‖v j‖ = 1) :
    DiffContOnCl ℂ (atomFn ξ v m) (Metric.ball (0 : ℂ) (1 / 2 : ℝ)) := by
  have hd : DifferentiableOn ℂ (atomFn ξ v m) (Metric.ball (0 : ℂ) 1) :=
    (atomFn_analyticOn v m hv).differentiableOn
  exact hd.diffContOnCl_ball (Metric.closedBall_subset_ball (by norm_num))

lemma atomFn_coeff_bound (n : ℕ) (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hξ : ‖ξ‖ = 1) (hv : ∀ j, ‖v j‖ = 1) (hm : ∀ j, 0 ≤ m j) :
    ‖coeff n (atomFn ξ v m)‖ ≤
      Real.exp (-(∑ j, m j) / 3) / (1 / 2 : ℝ) ^ n := by
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (show (0 : ℝ) < 1 / 2 by norm_num) (atomFn_diffContOnCl ξ v m hv)
    (fun z hz => atomFn_norm_le ξ v m hξ hv hm
      (by simpa [Metric.mem_sphere, dist_zero_right] using hz))
  unfold coeff
  rw [norm_div, Complex.norm_natCast]
  have hn : (0 : ℝ) < (n.factorial : ℕ) := by exact_mod_cast Nat.factorial_pos n
  apply (div_le_iff₀ hn).mpr
  calc
    ‖iteratedDeriv n (atomFn ξ v m) 0‖ ≤
      (n.factorial : ℕ) * Real.exp (-(∑ j, m j) / 3) / (1 / 2 : ℝ) ^ n := hbound
    _ = (Real.exp (-(∑ j, m j) / 3) / (1 / 2 : ℝ) ^ n) * n.factorial := by ring

theorem atomFn_mass_cutoff (n : ℕ) :
    ∃ L : ℝ, 0 < L ∧
      ∀ (N : ℕ) (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ),
        ‖ξ‖ = 1 → (∀ j, ‖v j‖ = 1) → (∀ j, 0 ≤ m j) →
        L ≤ ∑ j, m j → ‖coeff n (atomFn ξ v m)‖ < 2 / Real.exp 1 := by
  have hden : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos _
  have htarget : 0 < (2 / Real.exp 1) * (1 / 2 : ℝ) ^ n := by positivity
  have ht : Filter.Tendsto (fun L : ℝ => Real.exp (-L / 3)) Filter.atTop (nhds 0) := by
    exact Real.tendsto_exp_atBot.comp
      (by simpa only [neg_mul, one_mul, id_eq] using
        (Filter.Tendsto.atBot_div_const (by norm_num : (0 : ℝ) < 3)
          (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0))))
  have hsmall : ∀ᶠ L : ℝ in Filter.atTop,
      Real.exp (-L / 3) < (2 / Real.exp 1) * (1 / 2 : ℝ) ^ n :=
    ht.eventually (gt_mem_nhds htarget)
  obtain ⟨L, hpos, hbound⟩ := (Filter.eventually_gt_atTop (0 : ℝ) |>.and hsmall).exists
  refine ⟨L, hpos, ?_⟩
  intro N ξ v m hξ hv hm hmass
  have hmono : Real.exp (-(∑ j, m j) / 3) ≤ Real.exp (-L / 3) :=
    Real.exp_le_exp.mpr (by linarith)
  have hquot : Real.exp (-L / 3) / (1 / 2 : ℝ) ^ n < 2 / Real.exp 1 := by
    exact (div_lt_iff₀ hden).mpr (by simpa [mul_comm] using hbound)
  exact lt_of_le_of_lt (atomFn_coeff_bound n ξ v m hξ hv hm)
    (lt_of_le_of_lt (div_le_div_of_nonneg_right hmono (le_of_lt hden)) hquot)

private abbrev AtomParams (N : ℕ) := ℂ × (Fin N → ℂ) × (Fin N → ℝ)

private def atomRadius (p : AtomParams N) : ℝ :=
  1 / (2 + 2 * ∑ j, ‖p.2.1 j‖)

private lemma atomRadius_pos (p : AtomParams N) : 0 < atomRadius p := by
  unfold atomRadius
  have hs : 0 ≤ ∑ j, ‖p.2.1 j‖ := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  positivity

private lemma atomRadius_node (p : AtomParams N) (j : Fin N) :
    ‖p.2.1 j‖ * (2 * atomRadius p) < 1 := by
  have hs : ‖p.2.1 j‖ ≤ ∑ k, ‖p.2.1 k‖ :=
    Finset.single_le_sum (fun k _ => norm_nonneg (p.2.1 k)) (Finset.mem_univ j)
  have hsum : 0 ≤ ∑ k, ‖p.2.1 k‖ := Finset.sum_nonneg (fun k _ => norm_nonneg _)
  unfold atomRadius
  have hd : 0 < 2 + 2 * ∑ k, ‖p.2.1 k‖ := by positivity
  rw [show ‖p.2.1 j‖ * (2 * (1 / (2 + 2 * ∑ k, ‖p.2.1 k‖))) =
    (2 * ‖p.2.1 j‖) / (2 + 2 * ∑ k, ‖p.2.1 k‖) by ring]
  apply (div_lt_iff₀ hd).2
  nlinarith

set_option maxHeartbeats 1000000 in
private lemma atomFn_analyticOn_ball {ξ : ℂ} (v : Fin N → ℂ) (m : Fin N → ℝ) (R : ℝ)
    (hv : ∀ j, ‖v j‖ * R < 1) :
    AnalyticOnNhd ℂ (atomFn ξ v m) (Metric.ball (0 : ℂ) R) := by
  intro z hz
  have hsum : AnalyticAt ℂ (fun w : ℂ => ∑ j, (m j : ℂ) * herglotz (v j) w) z := by
    apply Finset.analyticAt_fun_sum
    intro j _
    have hzr : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hw : ‖v j * z‖ < 1 := by
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt hzr) (norm_nonneg _)) (hv j)
    have hne : 1 - v j * z ≠ 0 := by
      intro he
      have he' : v j * z = 1 := (sub_eq_zero.mp he).symm
      have hnorm := congrArg norm he'
      rw [norm_one] at hnorm
      exact (ne_of_lt hw) hnorm
    have hmux : AnalyticAt ℂ (fun w : ℂ => v j * w) z :=
      (analyticAt_const (v := v j)).mul analyticAt_id
    have hnum : AnalyticAt ℂ (fun w : ℂ => 1 + v j * w) z :=
      (analyticAt_const (v := (1 : ℂ))).add hmux
    have hden : AnalyticAt ℂ (fun w : ℂ => 1 - v j * w) z :=
      (analyticAt_const (v := (1 : ℂ))).sub hmux
    change AnalyticAt ℂ (fun w : ℂ => (m j : ℂ) * ((1 + v j * w) / (1 - v j * w))) z
    exact (analyticAt_const (v := (m j : ℂ))).mul (hnum.div hden hne)
  exact (analyticAt_const (v := ξ)).mul (hsum.neg.cexp')

private lemma atomFn_diffContOnCl_radius (p : AtomParams N) :
    DiffContOnCl ℂ (atomFn p.1 p.2.1 p.2.2)
      (Metric.ball (0 : ℂ) (atomRadius p)) := by
  have hR : 0 < atomRadius p := atomRadius_pos p
  have hd : DifferentiableOn ℂ (atomFn p.1 p.2.1 p.2.2)
      (Metric.ball (0 : ℂ) (2 * atomRadius p)) :=
    (atomFn_analyticOn_ball p.2.1 p.2.2 (2 * atomRadius p)
      (atomRadius_node p)).differentiableOn
  exact hd.diffContOnCl_ball (Metric.closedBall_subset_ball (by linarith))

private lemma continuous_atomRadius : Continuous (atomRadius (N := N)) := by
  have hs : Continuous (fun p : AtomParams N => ∑ j, ‖p.2.1 j‖) := by fun_prop
  have hden : Continuous (fun p : AtomParams N => 2 + 2 * ∑ j, ‖p.2.1 j‖) :=
    continuous_const.add (continuous_const.mul hs)
  have hne (p : AtomParams N) : (2 : ℝ) + 2 * ∑ j, ‖p.2.1 j‖ ≠ 0 := by
    have hsum : 0 ≤ ∑ j, ‖p.2.1 j‖ := Finset.sum_nonneg (fun j _ => norm_nonneg _)
    positivity
  change Continuous (fun p : AtomParams N => (1 : ℝ) / (2 + 2 * ∑ j, ‖p.2.1 j‖))
  exact continuous_const.div hden hne

private def atomCirclePoint (p : AtomParams N) (θ : ℝ) : ℂ :=
  circleMap 0 (atomRadius p) θ

private lemma continuous_atomCirclePoint :
    Continuous (fun x : AtomParams N × ℝ => atomCirclePoint x.1 x.2) := by
  unfold atomCirclePoint circleMap
  have hR : Continuous (fun x : AtomParams N × ℝ => atomRadius x.1) :=
    continuous_atomRadius.comp continuous_fst
  fun_prop

private lemma atomCirclePoint_ne_zero (p : AtomParams N) (θ : ℝ) :
    atomCirclePoint p θ ≠ 0 := by
  have hR := atomRadius_pos p
  unfold atomCirclePoint
  simpa [norm_circleMap_zero, abs_of_pos hR] using
    (show ‖circleMap (0 : ℂ) (atomRadius p) θ‖ ≠ 0 by
      simpa [norm_circleMap_zero, abs_of_pos hR] using ne_of_gt hR)

private lemma atomCirclePoint_node_ne (p : AtomParams N) (θ : ℝ) (j : Fin N) :
    1 - p.2.1 j * atomCirclePoint p θ ≠ 0 := by
  have hR := atomRadius_pos p
  have hw : ‖p.2.1 j * atomCirclePoint p θ‖ < 1 := by
    rw [norm_mul]
    simpa [atomCirclePoint, norm_circleMap_zero, abs_of_pos hR] using
      lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (show atomRadius p ≤ 2 * atomRadius p by linarith)
          (norm_nonneg _)) (atomRadius_node p j)
  intro he
  have he' : p.2.1 j * atomCirclePoint p θ = 1 := (sub_eq_zero.mp he).symm
  have hnorm := congrArg norm he'
  rw [norm_one] at hnorm
  exact (ne_of_lt hw) hnorm

set_option maxHeartbeats 1000000 in
private lemma continuous_atomFn_circle :
    Continuous (fun x : AtomParams N × ℝ =>
      atomFn x.1.1 x.1.2.1 x.1.2.2 (atomCirclePoint x.1 x.2)) := by
  unfold atomFn herglotz
  have hp : Continuous (fun x : AtomParams N × ℝ => atomCirclePoint x.1 x.2) :=
    continuous_atomCirclePoint
  have hs : Continuous (fun x : AtomParams N × ℝ =>
      ∑ j, (x.1.2.2 j : ℂ) *
        ((1 + x.1.2.1 j * atomCirclePoint x.1 x.2) /
          (1 - x.1.2.1 j * atomCirclePoint x.1 x.2))) := by
    apply continuous_finsetSum
    intro j _
    have hm : Continuous (fun x : AtomParams N × ℝ => (x.1.2.2 j : ℂ)) := by fun_prop
    have hv : Continuous (fun x : AtomParams N × ℝ => x.1.2.1 j) := by fun_prop
    have hvp := hv.mul hp
    have hn := (continuous_const (y := (1 : ℂ))).add hvp
    have hd := (continuous_const (y := (1 : ℂ))).sub hvp
    exact hm.mul (hn.div hd (fun x => atomCirclePoint_node_ne x.1 x.2 j))
  exact (by fun_prop : Continuous (fun x : AtomParams N × ℝ => x.1.1)).mul
    (Complex.continuous_exp.comp hs.neg)

private def atomCauchyIntegrand (n : ℕ) (x : AtomParams N × ℝ) : ℂ :=
  (atomCirclePoint x.1 x.2 * I) *
    ((1 / atomCirclePoint x.1 x.2 ^ (n + 1)) *
      atomFn x.1.1 x.1.2.1 x.1.2.2 (atomCirclePoint x.1 x.2))

private lemma continuous_atomCauchyIntegrand (n : ℕ) :
    Continuous (atomCauchyIntegrand (N := N) n) := by
  unfold atomCauchyIntegrand
  have hp := continuous_atomCirclePoint (N := N)
  have hf := continuous_atomFn_circle (N := N)
  have hdiv : Continuous (fun x : AtomParams N × ℝ =>
      (1 : ℂ) / atomCirclePoint x.1 x.2 ^ (n + 1)) := by
    apply Continuous.div continuous_const (hp.pow _)
    intro x
    exact pow_ne_zero _ (atomCirclePoint_ne_zero x.1 x.2)
  exact (hp.mul continuous_const).mul (hdiv.mul hf)

private def atomCauchyIntegral (n : ℕ) (p : AtomParams N) : ℂ :=
  ∫ θ : ℝ in 0..2 * Real.pi, atomCauchyIntegrand n (p, θ)

private lemma continuous_atomCauchyIntegral (n : ℕ) :
    Continuous (atomCauchyIntegral (N := N) n) := by
  unfold atomCauchyIntegral
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p θ => atomCauchyIntegrand n (p, θ))
    (continuous_atomCauchyIntegrand n) 0 (2 * Real.pi)

private lemma atomCauchyIntegral_eq (n : ℕ) (p : AtomParams N) :
    atomCauchyIntegral n p =
      (2 * Real.pi * I) * coeff n (atomFn p.1 p.2.1 p.2.2) := by
  have hc := (atomFn_diffContOnCl_radius p).circleIntegral_one_div_sub_center_pow_smul
    (atomRadius_pos p) n
  have hi : (∮ z in C((0 : ℂ), atomRadius p),
      (1 / (z - 0) ^ (n + 1)) • atomFn p.1 p.2.1 p.2.2 z) =
      atomCauchyIntegral n p := by
    simp only [circleIntegral, atomCauchyIntegral, atomCauchyIntegrand,
      atomCirclePoint, deriv_circleMap, sub_zero, smul_eq_mul]
  rw [hi] at hc
  calc
    atomCauchyIntegral n p =
        (2 * Real.pi * I / n.factorial) * iteratedDeriv n
          (atomFn p.1 p.2.1 p.2.2) 0 := by simpa [smul_eq_mul] using hc
    _ = (2 * Real.pi * I) * coeff n (atomFn p.1 p.2.1 p.2.2) := by
      unfold coeff
      ring

theorem continuous_atomFn_coeff (N n : ℕ) :
    Continuous (fun p : ℂ × (Fin N → ℂ) × (Fin N → ℝ) =>
      coeff n (atomFn p.1 p.2.1 p.2.2)) := by
  have hc : Continuous (fun p : AtomParams N =>
      atomCauchyIntegral n p / (2 * Real.pi * I)) :=
    (continuous_atomCauchyIntegral n).div_const _
  convert hc using 1
  ext p
  rw [atomCauchyIntegral_eq]
  have hne : (2 * Real.pi * I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  field_simp

lemma herglotz_re_pos {v z : ℂ} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) :
    0 < (herglotz v z).re := by
  have hw : v * z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right, norm_mul, hv] using hz
  have h := le_re_herglotzRieszKernel
    (c := (0 : ℂ)) (R := (1 : ℝ)) (z := (1 : ℂ)) (w := v * z)
    (by simp) hw
  have h' : (1 - ‖z‖) / (1 + ‖z‖) ≤ (herglotz v z).re := by
    simpa [herglotz, norm_mul, hv] using h
  exact lt_of_lt_of_le (div_pos (by linarith) (by positivity)) h'

theorem atomFn_admissible (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hξ : ‖ξ‖ = 1) (hv : ∀ j, ‖v j‖ = 1) (hm : ∀ j, 0 ≤ m j)
    (hpos : ∃ j, 0 < m j) : Admissible (atomFn ξ v m) := by
  constructor
  · exact (atomFn_analyticOn v m hv).differentiableOn
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hs : 0 < (∑ j, (m j : ℂ) * herglotz (v j) z).re := by
    rw [Complex.re_sum]
    apply Finset.sum_pos'
    · intro j _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (hm j) (le_of_lt (herglotz_re_pos (hv j) hz'))
    · obtain ⟨j, hj⟩ := hpos
      refine ⟨j, Finset.mem_univ _, ?_⟩
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos hj (herglotz_re_pos (hv j) hz')
  rw [atomFn, norm_mul, hξ, one_mul, Complex.norm_exp, Complex.neg_re]
  exact ⟨Real.exp_pos _, by simpa using (Real.exp_lt_exp.mpr (neg_lt_zero.mpr hs))⟩

end Krzyz.Trace
end
end

end SourceCutoff

/- Original module Krzyz.ClosedRoots. -/
section SourceClosedRoots

open Complex Filter Topology Metric Set
open scoped ComplexConjugate
section
noncomputable section
namespace Krzyz.Trace

variable {N : ℕ}

private lemma denom_ne (v z : ℂ) (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) : 1 - v * z ≠ 0 := by
  intro h
  have h' : v * z = 1 := sub_eq_zero.mp h |>.symm
  have hn := congrArg norm h'
  rw [norm_mul, hv, one_mul, norm_one] at hn
  exact (ne_of_lt hz) hn

private theorem no_zero_limit_local
    (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hDiff : ∀ k, DiffContOnCl ℂ (F k) (ball c r))
    (hFn : ∀ᶠ k : ℕ in atTop, ∀ z ∈ closedBall c r, F k z ≠ 0)
    (hfc : ContinuousOn f (sphere c r))
    (hfs : ∀ z ∈ sphere c r, f z ≠ 0)
    (hconv : TendstoUniformlyOn F f atTop (sphere c r))
    (hc : Tendsto (fun k => F k c) atTop (𝓝 (0 : ℂ))) : False := by
  have hne : (sphere c r).Nonempty := by
    refine ⟨c + (r : ℂ), ?_⟩
    simp [Complex.norm_real, abs_of_pos hr]
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere c r).exists_isMinOn hne hfc.norm
  have hwpos : 0 < ‖f w‖ := norm_pos_iff.mpr (hfs w hw)
  have hlower : ∀ z ∈ sphere c r, ‖f w‖ ≤ ‖f z‖ := fun z hz => hmin hz
  have hε : 0 < ‖f w‖ / 2 := half_pos hwpos
  have hevent : ∀ᶠ k : ℕ in atTop, ∀ z ∈ sphere c r,
      dist (f z) (F k z) < ‖f w‖ / 2 :=
    Metric.tendstoUniformlyOn_iff.mp hconv _ hε
  have hevent0 : ∀ᶠ k : ℕ in atTop, ‖F k c‖ < ‖f w‖ / 2 := by
    simpa using hc.norm.eventually (eventually_lt_nhds (by simpa using hε))
  obtain ⟨k, ⟨hk, hk0⟩, hkF⟩ := ((hevent.and hevent0).and hFn).exists
  have hkbound : ∀ z ∈ sphere c r, ‖f w‖ / 2 ≤ ‖F k z‖ := by
    intro z hz
    have ht := hk z hz
    have htri : ‖f z‖ ≤ ‖f z - F k z‖ + ‖F k z‖ := by
      calc
        ‖f z‖ = ‖(f z - F k z) + F k z‖ := by simp
        _ ≤ _ := norm_add_le _ _
    rw [dist_eq_norm] at ht
    linarith [hlower z hz]
  have hkinv : ∀ z ∈ sphere c r, ‖(F k z)⁻¹‖ ≤ (‖f w‖ / 2)⁻¹ := by
    intro z hz
    rw [norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hε (hkbound z hz)
  have hfront : ∀ z ∈ frontier (ball c r), ‖(F k z)⁻¹‖ ≤ (‖f w‖ / 2)⁻¹ := by
    simpa [frontier_ball c hr.ne'] using hkinv
  have hcenter := Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := ball c r) isBounded_ball ((hDiff k).inv (by
      simpa [closure_ball c hr.ne'] using hkF)) hfront
      (z := c) (by simp [closure_ball c hr.ne', mem_closedBall, hr.le])
  have hn := norm_mul_le (F k c) (F k c)⁻¹
  rw [mul_inv_cancel₀ (hkF c (by simp [mem_closedBall, hr.le])), norm_one] at hn
  have : ‖F k c‖ * (‖f w‖ / 2)⁻¹ < 1 := by
    calc
      _ < (‖f w‖ / 2) * (‖f w‖ / 2)⁻¹ :=
        mul_lt_mul_of_pos_right hk0 (inv_pos.mpr hε)
      _ = 1 := mul_inv_cancel₀ hε.ne'
  have hn' := hn.trans (mul_le_mul_of_nonneg_left hcenter (norm_nonneg (F k c)))
  exact not_lt_of_ge hn' this

private abbrev Param (N : ℕ) := {p : (Fin N → ℂ) × (Fin N → ℝ) // ∀ j, ‖p.1 j‖ = 1}
private abbrev Disk := {z : ℂ // ‖z‖ < 1}

private lemma U_joint_continuous (j : Fin N) :
    Continuous (fun p : Param N × Disk => U (p.1.1.1 j) p.2.1) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hv : ‖p.1.1.1 j‖ = 1 := p.1.2 j
  have hz : ‖p.2.1‖ < 1 := p.2.2
  have hd := denom_ne (p.1.1.1 j) p.2.1 hv hz
  unfold U
  exact (by fun_prop : ContinuousAt (fun p : Param N × Disk => -2 * (p.1.1.1 j * p.2.1)) p).div
    (by fun_prop : ContinuousAt (fun p : Param N × Disk => (1 - p.1.1.1 j * p.2.1)^2) p)
    (pow_ne_zero _ hd)

private lemma A_joint_continuous (n : ℕ) :
    Continuous (fun p : Param N × Disk => A n p.1.1.1 p.1.1.2 p.2.1) := by
  unfold A
  apply Continuous.sub
  · apply continuous_finsetSum
    intro j hj
    exact (by fun_prop : Continuous (fun p : Param N × Disk => (p.1.1.2 j : ℂ))).mul
      (U_joint_continuous j)
  · fun_prop

private lemma A_uniform_on_compact (n : ℕ) (K : Set ℂ) (hKc : IsCompact K)
    (hK : ∀ z ∈ K, ‖z‖ < 1)
    (vseq : ℕ → Fin N → ℂ) (mseq : ℕ → Fin N → ℝ)
    (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hu_seq : ∀ k j, ‖vseq k j‖ = 1) (hu : ∀ j, ‖v j‖ = 1)
    (hv : ∀ j, Tendsto (fun k => vseq k j) atTop (𝓝 (v j)))
    (hm : ∀ j, Tendsto (fun k => mseq k j) atTop (𝓝 (m j))) :
    TendstoUniformlyOn (fun k z => A n (vseq k) (mseq k) z) (A n v m) atTop K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let e : K → Disk := fun z => ⟨z.1, hK z.1 z.2⟩
  have he : Continuous e := by
    exact continuous_subtype_val.subtype_mk _
  have hJ : Continuous (fun q : Param N × K => A n q.1.1.1 q.1.1.2 q.2.1) := by
    let liftPair : Param N × K → Param N × Disk := fun q => (q.1, e q.2)
    have hcont : Continuous liftPair := continuous_fst.prodMk (he.comp continuous_snd)
    have hc := (A_joint_continuous n).comp hcont
    simpa only [liftPair, Function.comp_def, e] using hc
  let F : C(Param N × K, ℂ) := ⟨_, hJ⟩
  let G : C(Param N, C(K, ℂ)) := F.curry
  let ps : ℕ → Param N := fun k => ⟨(vseq k, mseq k), hu_seq k⟩
  let p : Param N := ⟨(v, m), hu⟩
  have hvlim : Tendsto vseq atTop (𝓝 v) := tendsto_pi_nhds.mpr hv
  have hmlim : Tendsto mseq atTop (𝓝 m) := tendsto_pi_nhds.mpr hm
  have hps : Tendsto ps atTop (𝓝 p) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun n => (vseq n, mseq n)) atTop (𝓝 (v, m))
    rw [nhds_prod_eq]
    exact hvlim.prodMk hmlim
  have hGlim : Tendsto (fun k => G (ps k)) atTop (𝓝 (G p)) :=
    G.continuous.continuousAt.tendsto.comp hps
  have hU := ContinuousMap.tendsto_iff_tendstoUniformly.mp hGlim
  apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
  have heq : (⇑(G p)) = (A n v m ∘ Subtype.val) := by
    funext z
    rfl
  rw [← heq]
  exact hU

private lemma U_differentiableOn (v : ℂ) (hv : ‖v‖ = 1) :
    DifferentiableOn ℂ (U v) (ball 0 1) := by
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa using hz
  have hd := denom_ne v z hv hz'
  unfold U
  exact (by fun_prop : DifferentiableAt ℂ (fun z => -2 * (v * z)) z).div
    (by fun_prop : DifferentiableAt ℂ (fun z => (1 - v * z)^2) z)
    (pow_ne_zero _ hd) |>.differentiableWithinAt

private lemma A_differentiableOn (n : ℕ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hv : ∀ j, ‖v j‖ = 1) : DifferentiableOn ℂ (A n v m) (ball 0 1) := by
  unfold A
  apply DifferentiableOn.sub
  · have hsum : DifferentiableOn ℂ
        (∑ j : Fin N, fun z : ℂ => (m j : ℂ) * U (v j) z) (ball 0 1) := by
      apply DifferentiableOn.sum
      intro j hj
      exact (differentiableOn_const _).mul (U_differentiableOn (v j) (hv j))
    convert hsum using 1
    ext z
    simp [Finset.sum_apply]
  · fun_prop

private lemma unit_limit (vseq : ℕ → Fin N → ℂ) (v : Fin N → ℂ)
    (hu_seq : ∀ k j, ‖vseq k j‖ = 1)
    (hv : ∀ j, Tendsto (fun k => vseq k j) atTop (𝓝 (v j))) :
    ∀ j, ‖v j‖ = 1 := by
  intro j
  have ha : Tendsto (fun k => ‖vseq k j‖) atTop (𝓝 ‖v j‖) := (hv j).norm
  have hb : Tendsto (fun k => ‖vseq k j‖) atTop (𝓝 (1 : ℝ)) := by
    simp [hu_seq]
  exact tendsto_nhds_unique ha hb

private lemma A_at_zero (n : ℕ) (v : Fin N → ℂ) (m : Fin N → ℝ) :
    A n v m 0 = -(n : ℂ) := by
  simp [A, U]

private lemma A_tendsto_at (n : ℕ) (vseq : ℕ → Fin N → ℂ)
    (mseq : ℕ → Fin N → ℝ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hu_seq : ∀ k j, ‖vseq k j‖ = 1) (hu : ∀ j, ‖v j‖ = 1)
    (hv : ∀ j, Tendsto (fun k => vseq k j) atTop (𝓝 (v j)))
    (hm : ∀ j, Tendsto (fun k => mseq k j) atTop (𝓝 (m j)))
    (z : ℂ) (hz : ‖z‖ < 1) :
    Tendsto (fun k => A n (vseq k) (mseq k) z) atTop (𝓝 (A n v m z)) := by
  have h := A_uniform_on_compact n ({z} : Set ℂ) isCompact_singleton
    (by intro w hw; rcases mem_singleton_iff.mp hw with rfl; exact hz)
    vseq mseq v m hu_seq hu hv hm
  exact tendstoUniformlyOn_singleton_iff_tendsto.mp h

/-- The no-interior-root condition survives pointwise limits of the finite atomic data. -/
theorem A_no_interior_zero_limit (n : ℕ) (hn : 1 ≤ n)
    (vseq : ℕ → Fin N → ℂ) (mseq : ℕ → Fin N → ℝ)
    (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hu_seq : ∀ k j, ‖vseq k j‖ = 1)
    (hv : ∀ j, Tendsto (fun k => vseq k j) atTop (𝓝 (v j)))
    (hm : ∀ j, Tendsto (fun k => mseq k j) atTop (𝓝 (m j)))
    (hno : ∀ᶠ k : ℕ in atTop, ∀ z : ℂ, ‖z‖ < 1 → A n (vseq k) (mseq k) z ≠ 0) :
    ∀ z : ℂ, ‖z‖ < 1 → A n v m z ≠ 0 := by
  have hu := unit_limit vseq v hu_seq hv
  have hdiff := A_differentiableOn n v m hu
  have han : AnalyticOnNhd ℂ (A n v m) (ball 0 1) :=
    hdiff.analyticOnNhd isOpen_ball
  intro c hc hc0
  have hcball : c ∈ ball (0 : ℂ) 1 := by simpa using hc
  rcases (han c hcball).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hcball hzero
    have hz : A n v m 0 = 0 := heq (by simp)
    rw [A_at_zero] at hz
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : n ≠ 0)
    exact hn0 (neg_eq_zero.mp hz)
  · have hne' := eventually_nhdsWithin_iff.mp hne
    obtain ⟨r0, hr0, hr0ball⟩ := Metric.mem_nhds_iff.mp hne'
    let r : ℝ := min (r0 / 2) ((1 - ‖c‖) / 2)
    have hr : 0 < r := lt_min (half_pos hr0) (half_pos (by linarith))
    have hrr0 : r < r0 := (min_le_left _ _).trans_lt (by linarith)
    have hrc : ‖c‖ + r < 1 := by dsimp [r]; linarith [min_le_right (r0 / 2) ((1 - ‖c‖) / 2)]
    have hclosed : closedBall c r ⊆ ball (0 : ℂ) 1 := by
      intro z hz
      have hzd : ‖z - c‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
      have htri : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by
        calc
          ‖z‖ = ‖(z - c) + c‖ := by simp
          _ ≤ _ := norm_add_le _ _
      have : ‖z‖ < 1 := by linarith
      simpa using this
    have hsph : sphere c r ⊆ ball (0 : ℂ) 1 :=
      (sphere_subset_closedBall).trans hclosed
    have hfs : ∀ z ∈ sphere c r, A n v m z ≠ 0 := by
      intro z hz
      have hdist : dist z c = r := hz
      have hzb : z ∈ ball c r0 := by simpa [mem_ball] using (hdist.symm ▸ hrr0)
      have hzc : z ≠ c := by
        intro h; subst z; simp at hdist; linarith
      exact hr0ball hzb hzc
    have hconv := A_uniform_on_compact n (sphere c r) (isCompact_sphere c r)
      (by intro z hz; simpa using hsph hz) vseq mseq v m hu_seq hu hv hm
    have hFn : ∀ᶠ k : ℕ in atTop, ∀ z ∈ closedBall c r,
        A n (vseq k) (mseq k) z ≠ 0 := by
      filter_upwards [hno] with k hk
      intro z hz
      exact hk z (by simpa using hclosed hz)
    have hD : ∀ k, DiffContOnCl ℂ (A n (vseq k) (mseq k)) (ball c r) := by
      intro k
      exact (A_differentiableOn n (vseq k) (mseq k) (hu_seq k)).diffContOnCl_ball hclosed
    have hcont : ContinuousOn (A n v m) (sphere c r) :=
      hdiff.continuousOn.mono hsph
    have hlim : Tendsto (fun k => A n (vseq k) (mseq k) c) atTop (𝓝 (0 : ℂ)) := by
      simpa [hc0] using A_tendsto_at n vseq mseq v m hu_seq hu hv hm c hc
    exact no_zero_limit_local (fun k => A n (vseq k) (mseq k)) (A n v m)
      c r hr hD hFn hcont hfs hconv hlim

private lemma U_reciprocal (w : ℂ) (hw : w ≠ 0) (hw1 : w ≠ 1) :
    (-2 * w⁻¹) / (1 - w⁻¹)^2 = (-2 * w) / (1 - w)^2 := by
  have hd : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  field_simp
  ring

private lemma U_star_reciprocal (v z : ℂ) (hv : ‖v‖ = 1)
    (hz : z ≠ 0) (hd : 1 - v * z ≠ 0) :
    U v (conj z)⁻¹ = conj (U v z) := by
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hw0 : v * z ≠ 0 := mul_ne_zero hv0 hz
  have hw1 : v * z ≠ 1 := by intro h; exact hd (sub_eq_zero.mpr h.symm)
  have harg : v * (conj z)⁻¹ = (conj (v * z))⁻¹ := by
    rw [map_mul, mul_inv_rev, ← Complex.inv_eq_conj hv, inv_inv]
    exact mul_comm _ _
  rw [U, harg]
  have hrec := U_reciprocal (conj (v * z)) (by simpa using hw0)
    (by intro h; apply hw1; simpa using congrArg conj h)
  rw [hrec]
  simp [U, map_mul, map_ofNat]

theorem A_zero_norm_one (n : ℕ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hu : ∀ j, ‖v j‖ = 1)
    (hno : ∀ z : ℂ, ‖z‖ < 1 → A n v m z ≠ 0)
    (z : ℂ) (hz : A n v m z = 0) : ‖z‖ = 1 := by
  have hzge : 1 ≤ ‖z‖ := le_of_not_gt (fun h => hno z h hz)
  rcases lt_or_eq_of_le hzge with hgt | heq
  · have hz0 : z ≠ 0 := by
      intro h
      norm_num [h] at hgt
    have hzsmall : ‖(conj z)⁻¹‖ < 1 := by
      rw [norm_inv, norm_conj]
      exact (inv_lt_one₀ (by positivity)).mpr hgt
    have hd (j : Fin N) : 1 - v j * z ≠ 0 := by
      intro h
      have h' : v j * z = 1 := (sub_eq_zero.mp h).symm
      have hnorm := congrArg norm h'
      rw [norm_mul, hu j, one_mul, norm_one] at hnorm
      exact (ne_of_gt hgt) hnorm
    have hstar : A n v m (conj z)⁻¹ = conj (A n v m z) := by
      simp [A, U_star_reciprocal, hu, hz0, hd, map_sum, map_mul, map_sub, map_natCast]
    exfalso
    exact (hno _ hzsmall) (by rw [hstar, hz]; simp)
  · exact heq.symm

end Krzyz.Trace
end
end

end SourceClosedRoots

/- Original module Krzyz.Choose. -/
section SourceChoose

/-!
# Selection on the compact set of atomic parameters

The primary maximum has strict slack in the mass constraint, and it
uses every atom. Thus a convergent subsequence of perturbed maxima
eventually stays in the region where we can vary every parameter.
-/

open Set Filter Topology Complex
section
noncomputable section
namespace Krzyz.Trace

variable {N n : ℕ} {L : ℝ} {f : ℂ → ℂ} {p : Params N}

/-- Uniformly exclude the artificial boundary of the parameter space. -/
def Cutoff (n : ℕ) (L : ℝ) : Prop :=
  ∀ (N : ℕ) (v : Fin N → ℂ) (m : Fin N → ℝ),
    (∀ j, ‖v j‖ = 1) → (∀ j, 0 ≤ m j) →
    L ≤ ∑ j, m j → gain n (v, m) < 2 / Real.exp 1

lemma exists_cutoff (n : ℕ) : ∃ L : ℝ, Cutoff n L := by
  obtain ⟨L, -, h⟩ := atomFn_mass_cutoff n
  exact ⟨L, fun N v m => h N 1 v m norm_one⟩

lemma continuous_gain (n N : ℕ) : Continuous (gain (N := N) n) :=
  ((continuous_atomFn_coeff N n).comp
    ((continuous_const (y := (1 : ℂ))).prodMk (continuous_id (X := Params N)))).norm

lemma Cutoff.mem (h : Cutoff n L) (hn : 1 ≤ n) (hf : IsExtremal n f) (a : Atoms N f) :
    (a.node, a.mass) ∈ domain N L := by
  refine ⟨a.unit, fun j => (a.positive j).le, le_of_not_gt fun hlt => ?_⟩
  have hsmall := h N a.node a.mass a.unit (fun j => (a.positive j).le) hlt.le
  rw [gain_of_representation a] at hsmall
  exact hsmall.not_ge (lower_of_extremal hn hf)

lemma gain_le (hn : 1 ≤ n) (hf : IsExtremal n f) (hp : p ∈ domain N L) :
    gain n p ≤ ‖coeff n f‖ := by
  by_cases hm : ∃ j, 0 < p.2 j
  · exact hf.2 _ (atomFn_admissible 1 p.1 p.2 norm_one hp.1 hp.2.1 hm)
  push Not at hm
  have hz : p.2 = 0 := funext fun j => (hm j).antisymm (hp.2.1 j)
  rw [← Prod.mk.eta (p := p), hz, gain_zero hn]
  exact norm_nonneg _

theorem max_of_representation (hn : 1 ≤ n) (hf : IsExtremal n f) (a : Atoms N f) (L : ℝ) :
    IsMaxOn (gain n) (domain N L) (a.node, a.mass) := by
  refine isMaxOn_iff.mpr (fun q hq => ?_)
  rw [gain_of_representation a]
  exact gain_le hn hf hq

lemma extremal_of_gain_max (cut : Cutoff n L) (hn : 1 ≤ n) (hd : HasDegree n N)
    (hp : p ∈ domain N L) (hmax : IsMaxOn (gain n) (domain N L) p) :
    IsExtremal n (atomFn 1 p.1 p.2) ∧ (∑ j, p.2 j) < L := by
  obtain ⟨g, hg, -, ⟨b⟩⟩ := hd
  have hle : ‖coeff n g‖ ≤ gain n p :=
    (gain_of_representation b n).symm.le.trans (hmax (cut.mem hn hg b))
  have hlower := (lower_of_extremal hn hg).trans hle
  have hm : ∃ j, 0 < p.2 j := by
    by_contra! h
    have hz : p.2 = 0 := funext fun j => (h j).antisymm (hp.2.1 j)
    have he : gain n p = 0 := by
      change gain n (p.1, p.2) = 0
      rw [hz, gain_zero hn]
    exact (show 0 < 2 / Real.exp 1 by positivity).not_ge (hlower.trans_eq he)
  exact ⟨⟨atomFn_admissible 1 p.1 p.2 norm_one hp.1 hp.2.1 hm,
    fun g' hg' => (hg.2 g' hg').trans hle⟩,
    lt_of_not_ge fun h => (cut N p.1 p.2 hp.1 hp.2.1 h).not_ge hlower⟩

/-- The minimum degree condition rules out a limit with inactive nodes.
We rotate first to put our extremizer in the class defining the degree. -/
lemma interior_of_gain_max (cut : Cutoff n L) (hn : 1 ≤ n) (hN : N ≤ n)
    (hd : HasDegree n N) (hmin : ∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k)
    (hp : p ∈ domain N L) (hmax : IsMaxOn (gain n) (domain N L) p) :
    (∀ j, 0 < p.2 j) ∧ (∑ j, p.2 j) < L := by
  obtain ⟨he, hL⟩ := extremal_of_gain_max cut hn hd hp hmax
  obtain ⟨c, hc, hf, h0⟩ := normalize_nodes hn he
  have hu : ∀ j, ‖p.1 j * c‖ = 1 := fun j => by rw [norm_mul, hp.1, hc, one_mul]
  exact ⟨(support_full hN hu hp.2.1 hf h0 hmin).1, hL⟩

end Krzyz.Trace
end
end

end SourceChoose

/- Original module Krzyz.Log. -/
section SourceLog

/-!
# A normalized logarithm on the disk

Integrate −f'/f with a prescribed real value at zero. The constant
f exp(p) is the output phase.
-/

section
noncomputable section
namespace Krzyz

theorem exists_log {f : ℂ → ℂ} (hf : Admissible f) :
    ∃ (ζ : ℂ) (p : ℂ → ℂ), ‖ζ‖ = 1 ∧
      DifferentiableOn ℂ p (Metric.ball 0 1) ∧ (p 0).im = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = ζ * Complex.exp (-p z) := by
  have hnz : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0 :=
    fun z hz => norm_pos_iff.mp (hf.2 z hz).1
  have hd : DifferentiableOn ℂ (fun z => -deriv f z / f z) (Metric.ball 0 1) :=
    (hf.1.deriv Metric.isOpen_ball).neg.div hf.1 hnz
  obtain ⟨p, hp0, hp⟩ := hd.isExactOn_ball.with_val_at 0 (-(Real.log ‖f 0‖ : ℂ))
  let F (z : ℂ) := f z * Complex.exp (p z)
  have hF : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F 0 z := by
    intro z hz
    have h := (hf.1.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
    convert h.fun_mul (hp z hz).cexp using 1
    field_simp [hnz z hz]
    ring
  have h0 : (0 : ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
  have hu : ‖F 0‖ = 1 := by
    unfold F
    rw [norm_mul, Complex.norm_exp, hp0, Complex.neg_re, Complex.ofReal_re, Real.exp_neg,
      Real.exp_log (hf.2 _ h0).1, mul_inv_cancel₀ (hf.2 _ h0).1.ne']
  have he (z) (hz : z ∈ Metric.ball (0 : ℂ) 1) : f z = F 0 * Complex.exp (-p z) := by
    have hconst : F z = F 0 := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball _ _).isPreconnected
      (fun w hw => (hF w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hF w hw).deriv) hz h0
    rw [← hconst]
    simp [F, mul_assoc, ← Complex.exp_add]
  refine ⟨F 0, p, hu, fun z hz => (hp z hz).differentiableAt.differentiableWithinAt,
    by simp [hp0], ?_, he⟩
  intro z hz
  have lt := (hf.2 z hz).2
  rw [he z hz, norm_mul, hu, one_mul, Complex.norm_exp, Complex.neg_re,
    Real.exp_lt_one_iff] at lt
  exact neg_neg_iff_pos.mp lt

end Krzyz
end
end

end SourceLog

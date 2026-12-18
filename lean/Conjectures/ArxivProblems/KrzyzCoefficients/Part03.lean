import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.ArxivProblems.KrzyzCoefficients.Part02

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

/- Original module Krzyz.Model. -/
section SourceModel

/-!
# Admissibility and sharpness of the entire rotation family

Factoring out the first-order divided difference of the analytic core
reduces the coefficient calculation to the derivatives of a monomial.
-/

section
noncomputable section
namespace Krzyz

private def core (w : ℂ) : ℂ := Complex.exp (-((1 - w) / (1 + w)))

set_option maxHeartbeats 1000000 in
private lemma core_analytic : AnalyticAt ℂ core 0 := by
  unfold core
  apply AnalyticAt.cexp'
  apply AnalyticAt.neg
  apply AnalyticAt.div
  · exact analyticAt_const.sub analyticAt_id
  · exact analyticAt_const.add analyticAt_id
  · norm_num

private lemma core_deriv : deriv core 0 = Complex.exp (-1) * 2 := by
  have hnum : HasDerivAt (fun w : ℂ => 1 - w) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_sub (1 : ℂ)
  have hden : HasDerivAt (fun w : ℂ => 1 + w) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_add (1 : ℂ)
  have hq : HasDerivAt (fun w : ℂ => (1 - w) / (1 + w)) (-2) 0 := by
    convert hnum.div hden (by norm_num) using 1
    norm_num
  have hexp : HasDerivAt (fun w : ℂ => -((1 - w) / (1 + w))) 2 0 := by
    convert hq.neg using 1
    norm_num
  have h := HasDerivAt.comp (x := (0 : ℂ))
    (hh₂ := by simpa using (Complex.hasDerivAt_exp (-1 : ℂ))) hexp
  unfold core
  exact h.deriv

lemma cayley_re_pos {w : ℂ} (hw : ‖w‖ < 1) :
    0 < ((1 - w) / (1 + w)).re := by
  have hden : 1 + w ≠ 0 := by
    intro hz
    have hw' : w = -1 := (add_eq_zero_iff_eq_neg.mp (by simpa [add_comm] using hz))
    rw [hw'] at hw
    simp at hw
  have hdenSq : Complex.normSq (1 + w) ≠ 0 :=
    (Complex.normSq_pos.mpr hden).ne'
  have hformula : ((1 - w) / (1 + w)).re =
      (1 - Complex.normSq w) / Complex.normSq (1 + w) := by
    rw [Complex.div_re]
    simp only [Complex.one_re, Complex.one_im, Complex.sub_re, Complex.add_re,
      Complex.sub_im, Complex.add_im, Complex.normSq_apply]
    field_simp
    ring
  rw [hformula]
  apply div_pos
  · have hsquare : Complex.normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
    rw [hsquare]
    nlinarith [norm_nonneg w]
  · exact Complex.normSq_pos.mpr hden

private lemma pow_norm_lt_one {n : ℕ} (hn : 1 ≤ n) {ε z : ℂ}
    (hε : ‖ε‖ = 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖(ε * z) ^ n‖ < 1 := by
  rw [norm_pow]
  apply pow_lt_one₀
  · positivity
  · rw [norm_mul, hε]
    have hz' : dist z 0 < 1 := Metric.mem_ball.mp hz
    simpa [dist_zero_right] using hz'
  · omega

private lemma model_diff_at {n : ℕ} (hn : 1 ≤ n) {ζ ε z : ℂ}
    (hε : ‖ε‖ = 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℂ (model n ζ ε) z := by
  have hp : DifferentiableAt ℂ (fun z : ℂ => (ε * z) ^ n) z := by fun_prop
  have hden : 1 + (ε * z) ^ n ≠ 0 := by
    intro h
    have hw : (ε * z) ^ n = -1 := add_eq_zero_iff_eq_neg.mp (by simpa [add_comm] using h)
    have hnrm : ‖(ε * z) ^ n‖ = 1 := by rw [hw]; simp
    have hlt := pow_norm_lt_one hn hε hz
    linarith
  have he : DifferentiableAt ℂ (fun z : ℂ =>
      Complex.exp (-((1 - (ε * z) ^ n) / (1 + (ε * z) ^ n)))) z := by
    fun_prop
  change DifferentiableAt ℂ (fun z => ζ *
      Complex.exp (-((1 - (ε * z) ^ n) / (1 + (ε * z) ^ n)))) z
  exact (differentiableAt_const ζ).mul he

/-- Every rotation model is admissible on the unit disk. -/
theorem model_admissible {n : ℕ} (hn : 1 ≤ n) {ζ ε : ℂ}
    (hζ : ‖ζ‖ = 1) (hε : ‖ε‖ = 1) : Admissible (model n ζ ε) := by
  refine ⟨?_, ?_⟩
  · intro z hz
    exact (model_diff_at hn hε hz).differentiableWithinAt
  · intro z hz
    let w : ℂ := (ε * z) ^ n
    have hw : ‖w‖ < 1 := pow_norm_lt_one hn hε hz
    have hq : 0 < ((1 - w) / (1 + w)).re := cayley_re_pos hw
    have hnorm : ‖model n ζ ε z‖ = Real.exp (-((1 - w) / (1 + w)).re) := by
      simp [model, w, Complex.norm_exp, hζ]
    rw [hnorm]
    exact ⟨Real.exp_pos _, (Real.exp_lt_one_iff).2 (by linarith)⟩

private lemma core_slope_formula {n : ℕ} (hn : 1 ≤ n) {ζ ε : ℂ} :
    coeff n (model n ζ ε) = ζ * ε ^ n * (Complex.exp (-1) * 2) := by
  let G : ℂ → ℂ := fun z => dslope core 0 ((ε * z) ^ n)
  have hcore : AnalyticAt ℂ core 0 := core_analytic
  rcases hcore with ⟨p, hp⟩
  have hGanalytic : AnalyticAt ℂ (dslope core 0) 0 :=
    hp.has_fpower_series_dslope_fslope.analyticAt
  have hG : ContDiffAt ℂ n G 0 := by
    have hpoly : ContDiffAt ℂ n (fun z : ℂ => (ε * z) ^ n) 0 := by fun_prop
    change ContDiffAt ℂ n ((dslope core 0) ∘ (fun z : ℂ => (ε * z) ^ n)) 0
    have hzero : (ε * (0 : ℂ)) ^ n = 0 := by
      simp [Nat.ne_of_gt (by omega : 0 < n)]
    have hg0 : ContDiffAt ℂ n (dslope core 0) ((ε * (0 : ℂ)) ^ n) := by
      rw [hzero]
      exact hGanalytic.contDiffAt
    exact ContDiffAt.comp 0 hg0 hpoly
  have hpow : ContDiffAt ℂ n (fun z : ℂ => (ε * z) ^ n) 0 := by fun_prop

  have hds : G 0 = Complex.exp (-1) * 2 := by
    change dslope core 0 ((ε * (0 : ℂ)) ^ n) = _
    rw [show (ε * (0 : ℂ)) ^ n = 0 by simp [Nat.ne_of_gt (by omega : 0 < n)],
      dslope_same, core_deriv]
  have hformula : iteratedDeriv n (fun z : ℂ =>
      core ((ε * z) ^ n)) 0 = ε ^ n * (n.factorial : ℂ) *
        (Complex.exp (-1) * 2) := by
    have hfac : ∀ z : ℂ, core ((ε * z) ^ n) = core 0 +
        (ε * z) ^ n * G z := by
      intro z
      change core ((ε * z) ^ n) = core 0 +
        (ε * z) ^ n * dslope core 0 ((ε * z) ^ n)
      calc
        core ((ε * z) ^ n) = core 0 +
            (core ((ε * z) ^ n) - core 0) := by ring
        _ = core 0 + (ε * z) ^ n * dslope core 0 ((ε * z) ^ n) := by
          congr 1
          simpa [smul_eq_mul] using
            (sub_smul_dslope core 0 ((ε * z) ^ n)).symm
    have hconst : 0 < n := by omega
    rw [show (fun z : ℂ => core ((ε * z) ^ n)) =
        (fun z => core 0 + (ε * z) ^ n * G z) by funext z; exact hfac z]
    rw [iteratedDeriv_const_add hconst]
    change iteratedDeriv n ((fun z : ℂ => (ε * z) ^ n) * G) 0 = _
    rw [iteratedDeriv_mul hpow hG]
    have hpolyDeriv : ∀ i : ℕ,
        iteratedDeriv i (fun z : ℂ => (ε * z) ^ n) 0 =
          ε ^ n * iteratedDeriv i (fun z : ℂ => z ^ n) 0 := by
      intro i
      rw [show (fun z : ℂ => (ε * z) ^ n) =
          (fun z => ε ^ n * z ^ n) by funext z; rw [mul_pow]]
      exact iteratedDeriv_const_mul_field (ε ^ n) (fun z : ℂ => z ^ n)
    simp only [hpolyDeriv, iteratedDeriv_fun_pow_zero]
    simp [hds]
  unfold coeff
  rw [show (model n ζ ε) = (fun z => ζ * core ((ε * z) ^ n)) by
    funext z; rfl]
  rw [iteratedDeriv_const_mul_field ζ (fun z => core ((ε * z) ^ n)), hformula]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac]

/-- Exact coefficient of the degree-`n` rotation model. -/
theorem model_coeff_formula {n : ℕ} (hn : 1 ≤ n) {ζ ε : ℂ} :
    coeff n (model n ζ ε) = ζ * ε ^ n * (Complex.exp (-1) * 2) :=
  core_slope_formula hn

/-- The equality family has the conjectured coefficient magnitude in every positive degree. -/
theorem norm_coeff_of_rotation {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ}
    (hf : IsRotation n f) : ‖coeff n f‖ = 2 / Real.exp 1 := by
  rcases hf with ⟨ζ, ε, hζ, hε, hEq⟩
  have hderiv : iteratedDeriv n f 0 = iteratedDeriv n (model n ζ ε) 0 := by
    have hlocal := hEq.iteratedDeriv_of_isOpen Metric.isOpen_ball n
    exact hlocal (by simp : (0 : ℂ) ∈ Metric.ball 0 1)
  have hcoeff : coeff n f = coeff n (model n ζ ε) := by
    unfold coeff
    rw [hderiv]
  have hunit : ‖ε ^ n‖ = 1 := by rw [norm_pow, hε, one_pow]
  rw [hcoeff, model_coeff_formula hn]
  calc
    ‖ζ * ε ^ n * (Complex.exp (-1) * 2)‖ = Real.exp (-1) * 2 := by
      simp [hζ, hunit, Complex.norm_exp]
    _ = 2 / Real.exp 1 := by rw [Real.exp_neg]; ring

end Krzyz
end
end

end SourceModel

/- Original module Krzyz.Stationary. -/
section SourceStationary

/-!
# The sign of τ and its support zeros

A nonnegative increment of a point mass always gives an admissible
competitor. At an atom of positive mass, negative increments of small
magnitude are admissible as well.
-/

section
noncomputable section
open Topology Filter Set
namespace Krzyz

variable {n N : ℕ} {u z : ℂ} {f : ℂ → ℂ}

lemma disk_norm_mul (hu : ‖u‖ = 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖u * z‖ < 1 := by
  simpa only [Metric.mem_ball, dist_zero_right] using mul_mem_disk hu.le hz

lemma herglotz_re_pos (hu : ‖u‖ = 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (herglotz u z).re := by
  have h : ‖-(u * z)‖ < 1 := by rw [norm_neg]; exact disk_norm_mul hu hz
  simpa [herglotz, sub_eq_add_neg] using cayley_re_pos h

lemma herglotz_diff (hu : ‖u‖ = 1) :
    DifferentiableOn ℂ (herglotz u) (Metric.ball 0 1) := by
  intro z hz
  have hden : 1 - u * z ≠ 0 := sub_ne_zero.mpr (by
    intro he
    have h := disk_norm_mul hu hz
    rw [← he, norm_one] at h
    exact (lt_irrefl _ h))
  unfold herglotz
  apply DifferentiableAt.differentiableWithinAt
  fun_prop

lemma vary_diff (hu : ‖u‖ = 1) (hf : Admissible f) (t : ℝ) :
    DifferentiableOn ℂ (vary (herglotz u) f t) (Metric.ball 0 1) :=
  (((differentiableOn_const _).mul (herglotz_diff hu)).cexp).mul hf.1

lemma vary_norm (u : ℂ) (f : ℂ → ℂ) (t : ℝ) (z : ℂ) :
    ‖vary (herglotz u) f t z‖ = Real.exp (-t * (herglotz u z).re) * ‖f z‖ := by
  simp [vary, Complex.norm_exp]

theorem vary_admissible (hu : ‖u‖ = 1) (hf : Admissible f) {t : ℝ} (ht : 0 ≤ t) :
    Admissible (vary (herglotz u) f t) := by
  refine ⟨vary_diff hu hf t, fun z hz => ?_⟩
  rw [vary_norm]
  have h := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (herglotz_re_pos hu hz).le)
  exact ⟨mul_pos (Real.exp_pos _) (hf.2 z hz).1,
    (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt (hf.2 z hz).2⟩

lemma Atoms.vary_admissible_at_node (a : Atoms N f) (hf : Admissible f)
    (i : Fin N) {t : ℝ} (ht : -a.mass i < t) :
    Admissible (vary (herglotz (a.node i)) f t) := by
  refine ⟨vary_diff (a.unit i) hf t, fun z hz => ?_⟩
  rw [vary_norm, a.repr z hz, Complex.norm_exp, ← Real.exp_add, Complex.neg_re, Complex.re_sum]
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h : a.mass i * (herglotz (a.node i) z).re ≤
      ∑ j, a.mass j * (herglotz (a.node j) z).re :=
    Finset.single_le_sum (f := fun j => a.mass j * (herglotz (a.node j) z).re)
      (fun j _ => (mul_pos (a.positive j) (herglotz_re_pos (a.unit j) hz)).le)
      (Finset.mem_univ i)
  rw [← sub_eq_add_neg]
  exact sub_neg.mpr ((mul_lt_mul_of_pos_right (neg_lt.mp ht)
    (herglotz_re_pos (a.unit i) hz)).trans_le h)

def trial (n : ℕ) (u : ℂ) (f : ℂ → ℂ) (t : ℝ) : ℝ :=
  (coeff n (vary (herglotz u) f t)).re

lemma trial_deriv (hu : ‖u‖ = 1) (hf : Admissible f) (h : Normalized n f) :
    HasDerivAt (trial n u f) (tau n f u) 0 := by
  have hz := Metric.mem_ball_self (x := (0 : ℂ)) (show (0 : ℝ) < 1 from zero_lt_one)
  have hc := coeff_herglotz_mul n (hf.1.analyticOnNhd Metric.isOpen_ball 0 hz) u
  have hd := coeff_vary_derivative n
    ((herglotz_diff hu).analyticOnNhd Metric.isOpen_ball 0 hz)
    (hf.1.analyticOnNhd Metric.isOpen_ball 0 hz)
  have he : (-coeff n (fun z => herglotz u z * f z)).re = tau n f u := by
    rw [hc, h.2, Complex.neg_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re]
    simp [tau, trig, Complex.mul_re]
    ring
  rw [← he]
  apply HasDerivAt.real_of_complex (e := fun t => coeff n (vary (herglotz u) f t)) (z := 0)
  simpa using hd

lemma trial_min (hf : IsExtremal n f) (h : Normalized n f) {t : ℝ}
    (ht : Admissible (vary (herglotz u) f t)) : trial n u f 0 ≤ trial n u f t := by
  have he := hf.2 _ ht
  have hp := (abs_le.mp (Complex.abs_re_le_norm (coeff n (vary (herglotz u) f t)))).1
  unfold trial
  rw [Complex.ofReal_zero, vary_zero, h.2, Complex.neg_re, Complex.ofReal_re]
  exact (neg_le_neg he).trans hp

theorem tau_nonneg (hf : IsExtremal n f) (h : Normalized n f)
    (hu : ‖u‖ = 1) : 0 ≤ tau n f u := by
  have hd := trial_deriv hu hf.1 h
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [smul_eq_mul, zero_add]
  exact mul_nonneg (inv_nonneg.mpr hp.le)
    (sub_nonneg.mpr (trial_min hf h (vary_admissible hu hf.1 hp.le)))

theorem Atoms.tau_node (a : Atoms N f) (hf : IsExtremal n f)
    (h : Normalized n f) (i : Fin N) :
    tau n f (a.node i) = 0 := by
  have hmin : IsLocalMin (trial n (a.node i) f) 0 := by
    filter_upwards [lt_mem_nhds (neg_neg_of_pos (a.positive i))] with t ht
    exact trial_min hf h (a.vary_admissible_at_node hf.1 i ht)
  exact hmin.hasDerivAt_eq_zero (trial_deriv (a.unit i) hf.1 h)

theorem tau_zero_count (hn : 1 ≤ n) (hf : IsExtremal n f) (h : Normalized n f)
    (S : Finset ℂ) (hz : ∀ z ∈ S, ‖z‖ = 1 ∧ tau n f z = 0) : S.card ≤ n := by
  have htop : coeff (n - (n - 1 + 1)) f ≠ 0 := by
    rw [show n - (n - 1 + 1) = 0 by omega, coeff_zero]
    exact norm_pos_iff.mp (hf.1.2 0 (Metric.mem_ball_self zero_lt_one)).1
  exact unit_zero_count hn ‖coeff n f‖ (fun k => coeff (n - (k + 1)) f) htop
    (fun _ hu => tau_nonneg hf h hu) S hz

/-- The last paragraph of §7, from equal masses to the actual function.
No classification theorem for full-degree extremizers is used. -/
theorem rigidity_of_masses (hn : 1 ≤ n) (hf : IsExtremal n f) (h : Normalized n f)
    (a : Atoms n f) (hm : ∀ j, a.mass j = 1 / (n : ℝ)) (he : ‖coeff n f‖ = 2 / Real.exp 1) :
    Set.EqOn f (exampleFn n) (Metric.ball 0 1) := by
  have hr := a.roots_vanish hn hm he (fun _ hu => tau_nonneg hf h hu)
  have hall := a.nodes_eq_roots hn (a.tau_node hf h) hr (tau_zero_count hn hf h)
  exact a.eq_example_of_nodes hn hm hall

end Krzyz
end
end

end SourceStationary

/- Original module Krzyz.TraceData. -/
section SourceTraceData

/-!
# Real parameter directions in the atomic problem

The node vⱼ is the conjugate of the location, so its angular motion
is vⱼ exp(i t bⱼ) when the location moves by −t bⱼ. The phase
factor ξ is multiplied by exp(i t c). The mass velocity is uⱼ.
-/

open Complex Filter Topology
section
noncomputable section
namespace Krzyz.Trace

variable {N : ℕ}

structure Direction (N : ℕ) where
  c : ℝ
  b : Fin N → ℝ
  u : Fin N → ℝ

def spin (n : ℕ) (N : ℕ) : Direction N where
  c := -(n : ℝ)
  b := fun _ => 1
  u := fun _ => 0

def U (v z : ℂ) : ℂ := -2 * (v * z) / (1 - v * z) ^ 2

def A (n : ℕ) (v : Fin N → ℂ) (m : Fin N → ℝ) (z : ℂ) : ℂ :=
  (∑ j, (m j : ℂ) * U (v j) z) - n

def field (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) (z : ℂ) : ℂ :=
  (d.c : ℂ) + ∑ j, ((m j : ℂ) * d.b j * U (v j) z + I * d.u j * herglotz (v j) z)

def atomFn (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (z : ℂ) : ℂ :=
  ξ * exp (-(∑ j, (m j : ℂ) * herglotz (v j) z))

def family (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N)
    (t z : ℂ) : ℂ :=
  ξ * exp (I * t * d.c) * exp (-(∑ j, ((m j : ℂ) + t * d.u j) *
    herglotz (v j * exp (I * t * d.b j)) z))

structure Pair (n : ℕ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (d e : Direction N) : Prop where
  unit : ∀ j, d.b j ^ 2 + e.b j ^ 2 = 1
  tangent : ∀ j, d.b j * d.u j + e.b j * e.u j = 0
  positive : 0 < ∑ j, (d.u j ^ 2 + e.u j ^ 2)
  square : ∀ᶠ z in 𝓝 (0 : ℂ), field v m d z ^ 2 + field v m e z ^ 2 = A n v m z ^ 2

end Krzyz.Trace
end
end

end SourceTraceData

/- Original module Krzyz.Deficit. -/
section SourceDeficit

/-!
# Integrating the interval comparison

The final comparison starts from the integrated density identity.
Its sign gives the coefficient bound and controls the equality case.
The hypotheses below are supplied by the period construction using the
analytic estimates. The density and comparison identities are proved separately.
-/

open Set MeasureTheory
open scoped BigOperators

section
noncomputable section
namespace Krzyz

/-- Data on one period. The sets in the application are the positive
intervals in inverse phase coordinates. The proof only needs open pieces.
Values of ρ at the exceptional endpoints can be set to zero. -/
structure Period (N : ℕ) where
  domain : Set ℝ
  measurable : MeasurableSet domain
  pieces : Fin N → Set ℝ
  inside : ∀ i, pieces i ⊆ domain
  isOpen : ∀ i, IsOpen (pieces i)
  pairwise : Pairwise (Function.onFun Disjoint pieces)
  ρ : ℝ → ℝ
  ψ : ℝ → ℝ
  H : Fin N → ℝ → ℝ

namespace Period
variable {N n : ℕ} {M : ℝ} (p : Period N)

def F (x : ℝ) : ℝ := p.ψ x - Real.cos x

def K (i : Fin N) (x : ℝ) : ℝ := p.F x + p.ψ x - p.H i x

def remainder : Set ℝ := p.domain \ ⋃ i, p.pieces i

def outside : ℝ := ∫ x in p.remainder, p.ρ x * p.ψ x

def pieceIntegral (i : Fin N) : ℝ := ∫ x in p.pieces i, p.ρ x * p.K i x

/-- The mean of the model, the coefficient identity (1), and the result
of integrating (3) with (5). All integrability needed below is explicit. -/
structure Moments (n : ℕ) (M : ℝ) : Prop where
  intPsi : IntegrableOn (fun x => p.ρ x * p.ψ x) p.domain
  intCos : IntegrableOn (fun x => p.ρ x * Real.cos x) p.domain
  intCorrection : ∀ i, IntegrableOn (fun x => p.ρ x * (p.F x - p.H i x)) (p.pieces i)
  mean : (∫ x in p.domain, p.F x) = 2 * Real.pi * (n : ℝ) / Real.exp 1
  coeff : (∫ x in p.domain, p.ρ x * Real.cos x) = -(Real.pi * (n : ℝ) * M)
  balance : (∫ x in p.domain, p.F x) =
    (∫ x in p.domain, p.ρ x * p.F x) +
    ∑ i, ∫ x in p.pieces i, p.ρ x * (p.F x - p.H i x)

/-- Positivity of the density on each piece, of the model term on the
complement, and the non-strict part of the interval comparison (B). -/
structure Comparison : Prop where
  density : ∀ i, ∀ x ∈ p.pieces i, 0 < p.ρ x
  outside : ∀ x ∈ p.remainder, 0 ≤ p.ρ x * p.ψ x
  lower : ∀ i, ∀ x ∈ p.pieces i, 0 ≤ p.K i x

lemma remainder_measurable : MeasurableSet p.remainder :=
  p.measurable.diff (MeasurableSet.iUnion fun i => (p.isOpen i).measurableSet)

lemma intPiece (h : p.Moments n M) (i : Fin N) :
    IntegrableOn (fun x => p.ρ x * p.K i x) (p.pieces i) := by
  have e : (fun x => p.ρ x * p.K i x) =
      fun x => p.ρ x * p.ψ x + p.ρ x * (p.F x - p.H i x) := by
    funext x
    unfold K
    ring
  rw [e]
  exact (h.intPsi.mono_set (p.inside i)).add (h.intCorrection i)

/-- Identity (6). The nonnegative terms are actual Lebesgue integrals. -/
theorem deficit (h : p.Moments n M) :
    Real.pi * (n : ℝ) * (2 / Real.exp 1 - M) =
      p.outside + ∑ i, p.pieceIntegral i := by
  have hpart : (∫ x in p.domain, p.ρ x * p.ψ x) =
      p.outside + ∑ i, ∫ x in p.pieces i, p.ρ x * p.ψ x := by
    have hu : (⋃ i, p.pieces i) ⊆ p.domain := iUnion_subset p.inside
    have heq : p.domain = p.remainder ∪ ⋃ i, p.pieces i :=
      (sdiff_union_of_subset hu).symm
    rw [heq, remainder, setIntegral_union disjoint_sdiff_left
      (MeasurableSet.iUnion fun i => (p.isOpen i).measurableSet)
      (h.intPsi.mono_set sdiff_subset) (h.intPsi.mono_set hu)]
    rw [integral_iUnion_fintype (fun i => (p.isOpen i).measurableSet)
      p.pairwise (fun i => h.intPsi.mono_set (p.inside i))]
    rfl
  have hF : (∫ x in p.domain, p.ρ x * p.F x) =
      (∫ x in p.domain, p.ρ x * p.ψ x) - (∫ x in p.domain, p.ρ x * Real.cos x) := by
    simp only [F, mul_sub]
    exact integral_sub h.intPsi h.intCos
  have hK (i : Fin N) : p.pieceIntegral i = (∫ x in p.pieces i, p.ρ x * p.ψ x) +
      (∫ x in p.pieces i, p.ρ x * (p.F x - p.H i x)) := by
    rw [← integral_add (h.intPsi.mono_set (p.inside i)) (h.intCorrection i)]
    unfold pieceIntegral
    congr 1
    funext x
    unfold K
    ring
  have e := h.balance
  rw [h.mean, hF, hpart, h.coeff] at e
  simp_rw [hK]
  rw [Finset.sum_add_distrib]
  rw [mul_sub,
    show Real.pi * (n : ℝ) * (2 / Real.exp 1) = 2 * Real.pi * (n : ℝ) / Real.exp 1 by ring, e]
  ring

lemma outside_nonneg (c : p.Comparison) : 0 ≤ p.outside :=
  setIntegral_nonneg p.remainder_measurable c.outside

lemma pieceIntegral_nonneg (c : p.Comparison) (i : Fin N) : 0 ≤ p.pieceIntegral i :=
  setIntegral_nonneg (p.isOpen i).measurableSet fun x hx =>
    mul_nonneg (c.density i x hx).le (c.lower i x hx)

/-- The coefficient bound follows already from the weak comparison. -/
theorem bound (hn : 1 ≤ n) (h : p.Moments n M) (c : p.Comparison) :
    M ≤ 2 / Real.exp 1 := by
  have hp : 0 < Real.pi * (n : ℝ) := by positivity
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hp
  rw [p.deficit h]
  exact add_nonneg (p.outside_nonneg c) (Finset.sum_nonneg fun i _ => p.pieceIntegral_nonneg c i)

/-- Each patch is a positive-measure subset of the interior of a different
model interval in one period. It can be shortened to avoid a period cut
or the finitely many endpoints. The last field only uses the consequence
of strictness in (B) for pieces which meet two different patches. -/
structure ModelPatches (n : ℕ) where
  patch : Fin n → Set ℝ
  positive : ∀ j, 0 < volume (patch j)
  inside : ∀ j, patch j ⊆ p.domain
  weight : ∀ j, ∀ x ∈ patch j, 0 < p.ρ x * p.ψ x
  continuous : ∀ i, ContinuousOn (p.K i) (p.pieces i)
  strict : ∀ (i : Fin N) (j k : Fin n), j ≠ k →
    (p.pieces i ∩ patch j).Nonempty → (p.pieces i ∩ patch k).Nonempty →
    ∃ x ∈ p.pieces i, 0 < p.K i x

lemma pieceIntegral_pos (h : p.Moments n M) (c : p.Comparison) (i : Fin N)
    (hc : ContinuousOn (p.K i) (p.pieces i))
    (hex : ∃ x ∈ p.pieces i, 0 < p.K i x) : 0 < p.pieceIntegral i := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (p.pieces i)] (fun x => p.ρ x * p.K i x) :=
    (ae_restrict_mem (p.isOpen i).measurableSet).mono fun x hx =>
      mul_nonneg (c.density i x hx).le (c.lower i x hx)
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg (p.intPiece h i)).mpr
  have ho := hc.isOpen_inter_preimage (p.isOpen i) (isOpen_Ioi (a := (0 : ℝ)))
  obtain ⟨x, hx, hx'⟩ := hex
  apply lt_of_lt_of_le (ho.measure_pos volume ⟨x, hx, hx'⟩)
  exact measure_mono fun y hy =>
    ⟨(mul_pos (c.density i y hy.1) (show 0 < p.K i y from hy.2)).ne', hy.1⟩

/-- When the bound is reached, the remainder cannot contain an entire
positive patch. This does not rely on continuity of ρ at any endpoint. -/
lemma meets_patch (h : p.Moments n M) (c : p.Comparison)
    (m : p.ModelPatches n) (hz : p.outside = 0) (j : Fin n) :
    ∃ i : Fin N, (p.pieces i ∩ m.patch j).Nonempty := by
  by_contra hmiss
  have hnonneg : 0 ≤ᵐ[volume.restrict p.remainder] (fun x => p.ρ x * p.ψ x) :=
    (ae_restrict_mem p.remainder_measurable).mono c.outside
  have hi : IntegrableOn (fun x => p.ρ x * p.ψ x) p.remainder :=
    h.intPsi.mono_set sdiff_subset
  apply (lt_irrefl (0 : ℝ))
  apply lt_of_lt_of_eq _ hz
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hi).mpr
  apply lt_of_lt_of_le (m.positive j)
  apply measure_mono
  intro x hx
  refine ⟨(m.weight j x hx).ne', m.inside j hx, ?_⟩
  intro hmem
  obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
  exact hmiss ⟨i, x, hi, hx⟩

/-- At equality each gap in the comparison vanishes *pointwise* on its
open piece. Only the comparison function needs to be continuous there. -/
theorem tight (hn : 1 ≤ n) (h : p.Moments n M) (c : p.Comparison)
    (hc : ∀ i, ContinuousOn (p.K i) (p.pieces i)) (hM : 2 / Real.exp 1 ≤ M) :
    p.outside = 0 ∧ ∀ i, ∀ x ∈ p.pieces i, p.K i x = 0 := by
  have he := p.deficit h
  rw [le_antisymm (p.bound hn h c) hM, sub_self, mul_zero] at he
  have ha := p.outside_nonneg c
  have hpiece (i : Fin N) (_ : i ∈ Finset.univ) := p.pieceIntegral_nonneg c i
  have hs := Finset.sum_nonneg hpiece
  have hz : ∑ i, p.pieceIntegral i = 0 := by linarith
  refine ⟨by linarith, fun i x hx => ?_⟩
  by_contra hne
  have hp := p.pieceIntegral_pos h c i (hc i) ⟨x, hx, (c.lower i x hx).lt_of_ne (Ne.symm hne)⟩
  exact hp.ne' ((Finset.sum_eq_zero_iff_of_nonneg hpiece).mp hz i (Finset.mem_univ i))

/-- The selected extremizer has at least n pieces. In the application N
is the minimum atom count among maximizers and is at most n. -/
theorem full_degree (hn : 1 ≤ n) (h : p.Moments n M) (c : p.Comparison)
    (m : p.ModelPatches n) (hM : 2 / Real.exp 1 ≤ M) : n ≤ N := by
  obtain ⟨hz, he⟩ := p.tight hn h c m.continuous hM
  choose f hf using p.meets_patch h c m hz
  have hinj : Function.Injective f := by
    intro j k hjk
    by_contra hj
    obtain ⟨x, hx, hp⟩ := m.strict (f j) j k hj (hf j) (hjk.symm ▸ hf k)
    exact hp.ne' (he _ x hx)
  simpa using Fintype.card_le_of_injective f hinj

end Period
end Krzyz
end
end

end SourceDeficit

/- Original module Krzyz.Endpoint. -/
section SourceEndpoint

/-!
# Local estimate at an endpoint of the inverse phase

A holomorphic local right inverse X approaches a zero of order d of
Q − q₀. Taking a d-th power removes the choice of root, so the estimate
is uniform on any approach region where the branch is defined. We do
not assume an expansion of X itself.
-/

open Filter Topology Asymptotics

section
noncomputable section
namespace Krzyz.Endpoint

variable {Q X : ℂ → ℂ} {a q₀ : ℂ} {l : Filter ℂ} {k : ℕ}

/-- Hypotheses on the inverse away from the singular point. The local
identity in a neighborhood of each q permits differentiation there. -/
structure Branch (Q X : ℂ → ℂ) (a : ℂ) (l : Filter ℂ) : Prop where
  approaches : Tendsto X l (𝓝 a)
  inverse : ∀ᶠ q in l, DifferentiableAt ℂ X q ∧ (Q ∘ X) =ᶠ[𝓝 q] id

lemma factor_derivative {H : ℂ → ℂ} (hH : AnalyticAt ℂ H a)
    (he : (fun z => Q z - q₀) =ᶠ[𝓝 a] fun z => (z - a) ^ (k + 1) * H z) :
    ∀ᶠ z in 𝓝 a, HasDerivAt (fun w => Q w - q₀)
      ((z - a) ^ k * (((k : ℂ) + 1) * H z + (z - a) * deriv H z)) z := by
  filter_upwards [he.eventuallyEq_nhds, hH.eventually_analyticAt] with z hz hHz
  have hd := (((hasDerivAt_id' z).sub_const a).fun_pow (k + 1)).fun_mul
    hHz.differentiableAt.hasDerivAt
  apply HasDerivAt.congr_of_eventuallyEq _ hz
  convert hd using 1
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
  ring

theorem powered_limit (b : Branch Q X a l) (hQ : AnalyticAt ℂ Q a)
    (ord : analyticOrderAt (fun z => Q z - q₀) a = ↑(k + 1 : ℕ)) :
    ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun q => deriv X q ^ (k + 1) * (q - q₀) ^ k) l (𝓝 c) := by
  have hq : AnalyticAt ℂ (fun z => Q z - q₀) a := hQ.sub analyticAt_const
  obtain ⟨H, hH, hne, hf⟩ := hq.analyticOrderAt_eq_natCast.mp ord
  have he : (fun z => Q z - q₀) =ᶠ[𝓝 a] fun z => (z - a) ^ (k + 1) * H z := hf
  let B (z : ℂ) := ((k : ℂ) + 1) * H z + (z - a) * deriv H z
  have hb : B a ≠ 0 := by
    have hn : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    simp [B, hn, hne]
  have hcont : ContinuousAt B a :=
    (continuousAt_const.mul hH.continuousAt).add
      ((continuousAt_id.sub continuousAt_const).mul hH.deriv.continuousAt)
  refine ⟨H a ^ k / B a ^ (k + 1), div_ne_zero (pow_ne_zero _ hne) (pow_ne_zero _ hb), ?_⟩
  have hlim := ((hH.continuousAt.tendsto.comp b.approaches).pow k).div
    ((hcont.tendsto.comp b.approaches).pow (k + 1)) (pow_ne_zero _ hb)
  apply hlim.congr'
  filter_upwards [b.inverse, b.approaches.eventually he,
    b.approaches.eventually (factor_derivative hH he),
    b.approaches.eventually (hcont.eventually_ne hb)] with q hi hqval hd hbq
  have hcomp : (fun z => z - q₀) =ᶠ[𝓝 q] (fun w => Q w - q₀) ∘ X := by
    filter_upwards [hi.2] with w hw
    exact congrArg (fun z => z - q₀) hw.symm
  have hchain : ((X q - a) ^ k * B (X q)) * deriv X q = 1 :=
    ((hd.comp q hi.1.hasDerivAt).congr_of_eventuallyEq hcomp).unique
      ((hasDerivAt_id' q).sub_const q₀)
  have hval : q - q₀ = (X q - a) ^ (k + 1) * H (X q) :=
    hcomp.eq_of_nhds.trans hqval
  change H (X q) ^ k / B (X q) ^ (k + 1) = _
  rw [hval, div_eq_iff (pow_ne_zero _ hbq)]
  calc
    H (X q) ^ k = H (X q) ^ k * (((X q - a) ^ k * B (X q)) * deriv X q) ^ (k + 1) := by
      rw [hchain, one_pow, mul_one]
    _ = _ := by
      simp only [mul_pow, ← pow_mul]
      rw [Nat.mul_comm k (k + 1)]
      ring

private lemma power_bound {g : ℂ → ℂ} {d : ℕ} (hd : d ≠ 0) {r : ℝ}
    {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ᶠ q in l, ‖g q‖ ^ d ≤ C * ‖q - q₀‖ ^ (r * (d : ℝ))) :
    g =O[l] (fun q => ‖q - q₀‖ ^ r) := by
  apply IsBigO.of_bound C
  filter_upwards [h] with q hq
  have hp := Real.rpow_nonneg (norm_nonneg (q - q₀)) r
  rw [Real.norm_of_nonneg hp]
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (zero_le_one.trans hC) hp) hd).mp
  rw [mul_pow, ← Real.rpow_mul_natCast (norm_nonneg _)]
  exact hq.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hC hd) (by positivity))

theorem derivative_bound (b : Branch Q X a l) (hQ : AnalyticAt ℂ Q a)
    (ord : analyticOrderAt (fun z => Q z - q₀) a = ↑(k + 1 : ℕ))
    (hne : ∀ᶠ q in l, q ≠ q₀) :
    deriv X =O[l] (fun q => ‖q - q₀‖ ^ (-(k : ℝ) / ((k + 1 : ℕ) : ℝ))) := by
  obtain ⟨c, _, hc⟩ := powered_limit b hQ ord
  have hc1 : 1 ≤ ‖c‖ + 1 := by linarith [norm_nonneg c]
  apply power_bound (Nat.succ_ne_zero k) hc1
  filter_upwards [hne, hc.norm.eventually (gt_mem_nhds (show ‖c‖ < ‖c‖ + 1 by linarith))]
    with q hq he
  rw [norm_mul, norm_pow, norm_pow] at he
  have hn : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hn, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hq)) k)).mpr he.le

theorem displacement_bound {d : ℕ} (hd : d ≠ 0) (b : Branch Q X a l)
    (hQ : AnalyticAt ℂ Q a) (ord : analyticOrderAt (fun z => Q z - q₀) a = (d : ℕ∞)) :
    (fun q => X q - a) =O[l] (fun q => ‖q - q₀‖ ^ (1 / (d : ℝ))) := by
  have hq : AnalyticAt ℂ (fun z => Q z - q₀) a := hQ.sub analyticAt_const
  obtain ⟨H, hH, hne, hf⟩ := hq.analyticOrderAt_eq_natCast.mp ord
  have hinv := (hH.continuousAt.tendsto.comp b.approaches).inv₀ hne
  have hc1 : 1 ≤ ‖(H a)⁻¹‖ + 1 := by linarith [norm_nonneg (H a)⁻¹]
  apply power_bound hd hc1
  filter_upwards [b.inverse, b.approaches.eventually hf,
    b.approaches.eventually (hH.continuousAt.eventually_ne hne),
    hinv.norm.eventually (gt_mem_nhds (show ‖(H a)⁻¹‖ < ‖(H a)⁻¹‖ + 1 by linarith))]
    with q hi he hn hbound
  have hval : q - q₀ = (X q - a) ^ d * H (X q) := by
    have hqX : Q (X q) = q := hi.2.eq_of_nhds
    exact (congrArg (fun w => w - q₀) hqX.symm).trans he
  have hn' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [div_mul_cancel₀ _ hn', Real.rpow_one]
  calc
    ‖X q - a‖ ^ d = ‖(H (X q))⁻¹‖ * ‖q - q₀‖ := by
      rw [hval, ← norm_mul, mul_left_comm, inv_mul_cancel₀ hn, mul_one, norm_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound.le (norm_nonneg _)

lemma contact_order (hQ : AnalyticAt ℂ Q a) (hc : deriv Q a = 0)
    (hh : iteratedDeriv 2 Q a ≠ 0 ∨ iteratedDeriv 3 Q a ≠ 0) :
    analyticOrderAt (fun z => Q z - Q a) a = ↑(2 : ℕ) ∨
    analyticOrderAt (fun z => Q z - Q a) a = ↑(3 : ℕ) := by
  have hq : AnalyticAt ℂ (fun z => Q z - Q a) a := hQ.sub analyticAt_const
  have hD (i : ℕ) (hi : i ≠ 0) :
      iteratedDeriv i (fun z => Q z - Q a) a = iteratedDeriv i Q a := by
    rw [iteratedDeriv_fun_sub hQ.contDiffAt (contDiffAt_const (c := Q a)),
      iteratedDeriv_const, ite_eq_right hi, sub_zero]
  by_cases h2 : iteratedDeriv 2 Q a = 0
  · right
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hq).mpr
    refine ⟨?_, by rw [hD 3 (by decide)]; exact hh.resolve_left (not_ne_iff.mpr h2)⟩
    intro i hi
    interval_cases i
    · simp
    · rw [hD 1 one_ne_zero, iteratedDeriv_one, hc]
    · rw [hD 2 (by decide), h2]
  · left
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hq).mpr
    refine ⟨?_, by rw [hD 2 (by decide)]; exact h2⟩
    intro i hi
    interval_cases i
    · simp
    · rw [hD 1 one_ne_zero, iteratedDeriv_one, hc]

private lemma weaken_exponent (hl : Tendsto id l (𝓝[≠] q₀)) {r s : ℝ} (hrs : s ≤ r) :
    (fun q => ‖q - q₀‖ ^ r) =O[l] (fun q => ‖q - q₀‖ ^ s) := by
  have hlim : Tendsto id l (𝓝 q₀) := hl.mono_right nhdsWithin_le_nhds
  apply IsBigO.of_bound 1
  filter_upwards [hl.eventually self_mem_nhdsWithin,
    hlim.eventually (Metric.ball_mem_nhds q₀ zero_lt_one)] with q hq hball
  have hp : 0 < ‖q - q₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq)
  have hs : ‖q - q₀‖ ≤ 1 := by
    rw [← dist_eq_norm]
    exact (show dist q q₀ < 1 from hball).le
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hp.le _), one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  exact Real.rpow_le_rpow_of_exponent_ge hp hs hrs

/-- The two endpoint estimates used in §§2–3. The filter can be the
punctured half-disk, a slit neighborhood, or a restriction of either. -/
theorem estimates (b : Branch Q X a l) (hl : Tendsto id l (𝓝[≠] (Q a)))
    (hQ : AnalyticAt ℂ Q a) (hc : deriv Q a = 0)
    (hh : iteratedDeriv 2 Q a ≠ 0 ∨ iteratedDeriv 3 Q a ≠ 0) :
    (fun q => X q - a) =O[l] (fun q => ‖q - Q a‖ ^ ((1 : ℝ) / 3)) ∧
    deriv X =O[l] (fun q => ‖q - Q a‖ ^ ((-2 : ℝ) / 3)) := by
  have hne : ∀ᶠ q in l, q ≠ Q a := hl.eventually self_mem_nhdsWithin
  rcases contact_order hQ hc hh with h2 | h3
  · exact ⟨(displacement_bound (d := 2) (by decide) b hQ h2).trans
        (weaken_exponent hl (by norm_num)),
      (derivative_bound (k := 1) b hQ h2 hne).trans (weaken_exponent hl (by norm_num))⟩
  · exact ⟨(displacement_bound (d := 3) (by decide) b hQ h3).trans
        (weaken_exponent hl (by norm_num)),
      (derivative_bound (k := 2) b hQ h3 hne).trans (weaken_exponent hl (by norm_num))⟩

end Krzyz.Endpoint
end
end

end SourceEndpoint

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Conjectures.ArxivProblems.KrzyzCoefficients.Part04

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

/- Original module Krzyz.Fixed. -/
section SourceFixed

/-!
# The equation w = ζ g(w) on the disk

For a nonvanishing holomorphic map g bounded by one we continue the
inverse of w/g(w) from zero. Simplicity follows from the Schwarz lemma
applied to iterates of a slightly expanded disk map. This avoids the
argument principle in §2.
-/

open Set Filter Metric Complex Topology
section
noncomputable section
namespace Krzyz.Fixed

variable {g : ℂ → ℂ} {w ζ : ℂ}

/-- At an interior fixed point the multiplier of a disk self-map
has norm at most one. The Schwarz bounds on the iterates are uniform. -/
lemma multiplier (hg : DifferentiableOn ℂ g (ball 0 1))
    (hm : MapsTo g (ball 0 1) (ball 0 1)) (hw : w ∈ ball (0 : ℂ) 1) (hf : g w = w) :
    ‖deriv g w‖ ≤ 1 := by
  rw [mem_ball, dist_zero_right] at hw
  by_contra! h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 / (1 - ‖w‖)) h
  have hb : ball w (1 - ‖w‖) ⊆ ball (0 : ℂ) 1 :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have hi : MapsTo g^[k] (ball w (1 - ‖w‖)) (closedBall (g^[k] w) 2) := by
    intro z hz
    have hz' := hm.iterate k (hb hz)
    rw [mem_ball, dist_zero_right] at hz'
    rw [mem_closedBall, Function.iterate_fixed hf, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith)
  have hh := norm_deriv_le_div_of_mapsTo_ball ((hg.iterate hm k).mono hb) hi (sub_pos.mpr hw)
  have hd := hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw))
  rw [(hd.hasDerivAt.iterate w hf k).deriv, norm_pow] at hh
  exact hk.not_ge hh

/-- The image of z ↦ ζ g(z) has room for a small linear perturbation
fixing w. A multiplier equal to one would then become larger than one. -/
lemma simple (hg : DifferentiableOn ℂ g (ball 0 1))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1)
    (hw : w ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ ball (0 : ℂ) 1) (he : w = ζ * g w) :
    ζ * deriv g w ≠ 1 := by
  rw [mem_ball, dist_zero_right] at hζ
  intro h
  let ε := (1 - ‖ζ‖) / 3
  have hp : 0 < ε := by unfold ε; linarith
  let F (z : ℂ) := ζ * g z + ε * (z - w)
  have hd (z) (hz : z ∈ ball (0 : ℂ) 1) :
      HasDerivAt F (ζ * deriv g z + ε * 1) z :=
    ((hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.const_mul _).add
      (((hasDerivAt_id' z).sub_const w).const_mul _)
  have hf : F w = w := by simp [F, ← he]
  have hm : MapsTo F (ball 0 1) (ball 0 1) := by
    intro z hz
    rw [mem_ball, dist_zero_right]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hp.le]
    have hz' := mem_ball_zero_iff.mp hz
    have hw' := mem_ball_zero_iff.mp hw
    have hsmall : ‖ζ‖ * ‖g z‖ ≤ ‖ζ‖ := mul_le_of_le_one_right (norm_nonneg _) (hbound z hz)
    have hdiff : ‖z - w‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hdiff hp.le
    unfold ε at *
    linarith
  have hi := multiplier (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) hm hw hf
  rw [(hd w hw).deriv, h, mul_one, ← ofReal_one, ← ofReal_add, Complex.norm_of_nonneg (by positivity)] at hi
  linarith

structure Factor (g : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ g (ball 0 1)
  bounded : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1
  nz : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0

namespace Factor

variable (h : Factor g) {r : ℝ}

def quotient (hr : r < 1) : QuotientOn where
  K := closedBall 0 r
  compact := isCompact_closedBall _ _
  F := id
  D := g
  num := continuous_id.continuousOn
  den := fun z hz => (h.analytic z (closedBall_subset_ball hr hz)).continuousAt.continuousWithinAt
  coprime := fun z hz hzero => (h.nz z (closedBall_subset_ball hr hz) hzero).elim

include h

lemma smaller (hw : w ∈ ball (0 : ℂ) 1) (he : w = ζ * g w) : ‖w‖ ≤ ‖ζ‖ := by
  calc
    ‖w‖ = ‖ζ‖ * ‖g w‖ := (congrArg norm he).trans (norm_mul _ _)
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (h.bounded w hw)

lemma regular (hr : r < 1) : (h.quotient hr).Regular (ball 0 r) := by
  intro ζ hζ w hw
  have hw' : w ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr hw.1
  have he : w = ζ * g w := hw.2
  have ha := h.analytic w hw'
  have hn := h.nz w hw'
  refine ⟨ball_subset_interior_closedBall (mem_ball_zero_iff.mpr
    ((h.smaller hw' he).trans_lt (mem_ball_zero_iff.mp hζ))), analyticAt_id.div ha hn, ?_⟩
  have hsimple := simple h.analytic.differentiableOn h.bounded hw'
    (ball_subset_ball hr.le hζ) he
  change deriv (fun z => z / g z) w ≠ 0
  rw [((hasDerivAt_id' w).fun_div ha.differentiableAt.hasDerivAt hn).deriv]
  refine div_ne_zero ?_ (pow_ne_zero _ hn)
  have heq : 1 * g w - w * deriv g w = g w * (1 - ζ * deriv g w) := by
    calc
      _ = 1 * g w - (ζ * g w) * deriv g w := by nth_rw 2 [he]
      _ = _ := by ring
  rw [heq]
  exact mul_ne_zero hn (sub_ne_zero.mpr hsimple.symm)

lemma local_solution (hr : r < 1) (hr0 : 0 < r) :
    ∃ X : ℂ → ℂ, AnalyticOnNhd ℂ X (ball 0 r) ∧
      ∀ ζ ∈ ball (0 : ℂ) r, (X ζ ∈ ball (0 : ℂ) 1 ∧ X ζ = ζ * g (X ζ)) ∧
        ∀ w, w ∈ ball (0 : ℂ) 1 ∧ w = ζ * g w → w = X ζ := by
  have h0 : ∃! z, (h.quotient hr).Solves 0 z := by
    refine ⟨0, ⟨mem_closedBall_self hr0.le, ?_⟩, ?_⟩
    · change (0 : ℂ) = 0 * g 0
      rw [zero_mul]
    · intro z h0
      exact h0.2.trans (zero_mul _)
  obtain ⟨X, ha, he⟩ := (h.quotient hr).branch (h.regular hr)
    (convex_ball _ _).isPreconnected isOpen_ball ⟨0, mem_ball_self hr0, h0⟩
  refine ⟨X, ha, ?_⟩
  intro ζ hζ
  obtain ⟨hs, hu⟩ := he ζ hζ
  refine ⟨⟨closedBall_subset_ball hr hs.1, hs.2⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  exact hu w ⟨mem_closedBall_zero_iff.mpr
    ((h.smaller hw hw').trans (mem_ball_zero_iff.mp hζ).le), hw'⟩

/-- Holomorphic dependence and uniqueness across the whole disk. -/
theorem solve :
    ∃ X : ℂ → ℂ, AnalyticOnNhd ℂ X (ball 0 1) ∧
      ∀ ζ ∈ ball (0 : ℂ) 1, (X ζ ∈ ball (0 : ℂ) 1 ∧ X ζ = ζ * g (X ζ)) ∧
        ∀ w, w ∈ ball (0 : ℂ) 1 ∧ w = ζ * g w → w = X ζ := by
  have hex : ∀ ζ ∈ ball (0 : ℂ) 1, ∃ w, (w ∈ ball (0 : ℂ) 1 ∧ w = ζ * g w) ∧
      ∀ v, v ∈ ball (0 : ℂ) 1 ∧ v = ζ * g v → v = w := by
    intro ζ hζ
    obtain ⟨r, hζr, hr⟩ := exists_between (mem_ball_zero_iff.mp hζ)
    obtain ⟨X, _, he⟩ := h.local_solution hr ((norm_nonneg _).trans_lt hζr)
    exact ⟨X ζ, he ζ (mem_ball_zero_iff.mpr hζr)⟩
  choose! X hx using hex
  refine ⟨X, ?_, hx⟩
  intro ζ hζ
  obtain ⟨r, hζr, hr⟩ := exists_between (mem_ball_zero_iff.mp hζ)
  obtain ⟨Y, ha, he⟩ := h.local_solution hr ((norm_nonneg _).trans_lt hζr)
  have hz := mem_ball_zero_iff.mpr hζr
  apply (ha ζ hz).congr
  filter_upwards [isOpen_ball.mem_nhds hz] with t ht
  exact (hx t (ball_subset_ball hr.le ht)).2 _ (he t ht).1

end Factor
end Krzyz.Fixed
end
end

end SourceFixed

/- Original module Krzyz.Primary. -/
section SourcePrimary

/-!
# The primary inverse in the upper half-plane

This construction uses only positivity of the atomic measure. Neither
extremality nor a condition on the gap minima is needed.
-/

open Metric Complex Set Filter Topology
section
noncomputable section
namespace Krzyz.Phase

variable {n N : ℕ} {f : ℂ → ℂ} (a : Atoms N f)

def diskY (w : ℂ) : ℂ := I * ∑ j, (a.mass j : ℂ) * herglotz (a.node j) w

lemma analytic_diskY : AnalyticOnNhd ℂ (diskY a) (ball 0 1) := by
  intro w hw
  have ha : AnalyticAt ℂ (fun w => ∑ j, (a.mass j : ℂ) * herglotz (a.node j) w) w :=
    Finset.analyticAt_fun_sum _ (fun j _ => analyticAt_const.mul
      ((herglotz_diff (a.unit j)).analyticOnNhd isOpen_ball w hw))
  exact analyticAt_const.mul ha

lemma im_diskY {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 0 ≤ (diskY a w).im := by
  rw [diskY, I_mul_im, re_sum]
  apply Finset.sum_nonneg
  intro j _
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (a.positive j).le (herglotz_re_pos (a.unit j) hw).le

lemma lift_factor (n : ℕ) : Fixed.Factor (fun w => lift n (diskY a w)) := by
  refine ⟨fun w hw => (analytic_lift n _).comp (analytic_diskY a w hw), ?_, fun w _ => exp_ne_zero _⟩
  intro w hw
  rw [lift_norm, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (im_diskY a hw)) (by positivity)

lemma lift_add (n : ℕ) (z w : ℂ) : lift n (z + w) = lift n z * lift n w := by
  simp only [lift, mul_add, add_div, Complex.exp_add]

open Krzyz.Slit (upper)

def IsPrimary (n : ℕ) (X : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ X upper ∧ ∀ q ∈ upper, X q ∈ upper ∧ Q a n (X q) = q ∧
    (∀ z ∈ upper, Q a n z = q → z = X q) ∧ X (q + period n) = X q + period n

/-- The primary branch, its uniqueness, and the translation law of §2. -/
theorem primary (hn : 1 ≤ n) : ∃ X : ℂ → ℂ, IsPrimary a n X := by
  obtain ⟨W, ha, hw⟩ := (lift_factor a n).solve
  let X (q : ℂ) := q + diskY a (W (lift n q))
  refine ⟨X, ?_, ?_⟩
  · intro q hq
    have hq' := lift_disk hn hq
    have hc : AnalyticAt ℂ (fun w => diskY a (W w)) (lift n q) :=
      (analytic_diskY a _ (hw _ hq').1.1).comp (ha _ hq')
    exact analyticAt_id.add (hc.comp (analytic_lift n q))
  intro q hq
  obtain ⟨⟨hw', he⟩, hu⟩ := hw _ (lift_disk hn hq)
  have hl : lift n (X q) = W (lift n q) := (lift_add n q _).trans he.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 0 < (q + diskY a (W (lift n q))).im
    rw [add_im]
    exact add_pos_of_pos_of_nonneg hq (im_diskY a hw')
  · change X q - diskY a (lift n (X q)) = q
    rw [hl]
    exact add_sub_cancel_right _ _
  · intro z hz h
    have heq : z = q + diskY a (lift n z) := sub_eq_iff_eq_add.mp h
    have hwz : lift n z = W (lift n q) := by
      apply hu
      refine ⟨lift_disk hn hz, ?_⟩
      exact (congrArg (lift n) heq).trans (lift_add _ _ _)
    exact heq.trans (congrArg (fun w => q + diskY a w) hwz)
  · simp only [X, lift_periodic hn]
    ring

end Krzyz.Phase
end
end

end SourcePrimary

/- Original module Krzyz.Positive. -/
section SourcePositive

/-!
# Positivity on the primary sheet

A termwise estimate gives Re Q'(z) > 0 even when Q(z) is real,
provided z is still in the upper half-plane. This includes the open
arcs and does not assume any global critical-point information.
-/

open Set Filter Topology Complex
section
noncomputable section
namespace Krzyz.Phase
open Krzyz.Slit (upper upper_open)

variable {n N : ℕ} {f : ℂ → ℂ} (a : Atoms N f) {z : ℂ}

private lemma cayley_re (w : ℂ) :
    ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, div_re]
  simp only [one_re, one_im, sub_re, add_re, sub_im, add_im, normSq_apply]
  ring

private lemma sinh_factor (b : ℝ) :
    Real.sinh b * (2 * Real.exp (-b)) = 1 - Real.exp (-b) ^ 2 := by
  rw [Real.sinh_eq, Real.exp_neg]
  field_simp

lemma term_slope_norm {v : ℂ} (hv : ‖v‖ = 1) (n : ℕ) (z : ℂ) :
    Real.sinh (z.im / n) * ‖-2 * (v * lift n z) / (1 - v * lift n z) ^ 2‖ =
      (term n v z).re := by
  rw [term, herglotz, cayley_re, norm_div, norm_pow, norm_mul, norm_neg, norm_ofNat,
    norm_mul, hv, one_mul, lift_norm, neg_div, ← mul_div_assoc, sinh_factor]

theorem slope_estimate (hn : 1 ≤ n) (hz : z ∈ upper) :
    Real.sinh (z.im / n) * ‖slope a n (lift n z) + n‖ ≤ (Y a n z).im := by
  have hp : 0 < z.im / n := div_pos hz (by positivity)
  rw [slope, sub_add_cancel, Y, I_mul_im, re_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sinh_pos_iff.mpr hp).le)
  rw [Finset.mul_sum]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j _
  rw [norm_mul, Complex.norm_of_nonneg (a.positive j).le, mul_left_comm, term_slope_norm (a.unit j)]
  simp

/-- Re Q' is positive on and above the lifted boundary, at positive height. -/
theorem re_deriv_pos (hn : 1 ≤ n) (hz : z ∈ upper) (hq : 0 ≤ (Q a n z).im) :
    0 < (deriv (Q a n) z).re := by
  have hn' : (0 : ℝ) < n := by positivity
  have hb : 0 < z.im / n := div_pos hz hn'
  have hlt := (div_lt_iff₀ hn').mp (Real.self_lt_sinh_iff.mpr hb)
  rw [Q, sub_im] at hq
  have hs := (slope_estimate a hn hz).trans (sub_nonneg.mp hq)
  have hnorm := lt_of_mul_lt_mul_left (hs.trans_lt hlt) (Real.sinh_pos_iff.mpr hb).le
  have hr := (Complex.re_le_norm _).trans_lt hnorm
  rw [add_re, natCast_re] at hr
  rw [(hasDerivAt_Q a hn (regular_nonreal a hn (ne_of_gt hz))).deriv,
    ← Complex.ofReal_natCast, div_ofReal_re, neg_re]
  exact div_pos (by linarith) hn'

private lemma inv_re_pos {w : ℂ} (hw : 0 < w.re) : 0 < w⁻¹.re := by
  have hn : w ≠ 0 := by intro h; simp [h] at hw
  rw [inv_re]
  exact div_pos hw (normSq_pos.mpr hn)

namespace IsPrimary

variable {a} {X : ℂ → ℂ} (h : IsPrimary a n X)

include h

theorem derivative (hn : 1 ≤ n) {q : ℂ} (hq : q ∈ upper) :
    deriv X q = (deriv (Q a n) (X q))⁻¹ ∧ 0 < (deriv X q).re := by
  obtain ⟨hz, hv, _⟩ := h.2 q hq
  have ha := analytic_Q a (regular_nonreal a hn (ne_of_gt hz))
  have he : id =ᶠ[𝓝 q] Q a n ∘ X := by
    filter_upwards [upper_open.mem_nhds hq] with w hw using (h.2 w hw).2.1.symm
  have hd := ((ha.differentiableAt.hasDerivAt.comp q
    (h.1 q hq).differentiableAt.hasDerivAt).congr_of_eventuallyEq he).unique (hasDerivAt_id _)
  have hd' := (inv_eq_of_mul_eq_one_right hd).symm
  refine ⟨hd', ?_⟩
  rw [hd']
  exact inv_re_pos (re_deriv_pos a hn hz (hv.symm ▸ (show 0 < q.im from hq).le))

/-- Through every positive-height point mapping to the real line, the
primary inverse extends analytically with positive real derivative part.
The final germ equality records agreement on the upper side. -/
theorem continuation (hn : 1 ≤ n) (hz : z ∈ upper) {t : ℝ} (ht : Q a n z = t) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G t ∧ G t = z ∧ Q a n ∘ G =ᶠ[𝓝 (t : ℂ)] id ∧
      0 < (deriv G t).re ∧ ∀ᶠ w in 𝓝[upper] (t : ℂ), G =ᶠ[𝓝 w] X := by
  have hp := re_deriv_pos a hn hz (by simp [ht])
  have ha := analytic_Q a (regular_nonreal a hn (ne_of_gt hz))
  have hd := ha.hasStrictDerivAt
  have hnz : deriv (Q a n) z ≠ 0 := by intro he; simp [he] at hp
  let G := hd.localInverse (Q a n) (deriv (Q a n) z) z hnz
  have hg : AnalyticAt ℂ G (Q a n z) := ha.analyticAt_localInverse hnz
  have hv : G (Q a n z) = z := (hd.eventually_left_inverse hnz).self_of_nhds
  have hi : Q a n ∘ G =ᶠ[𝓝 (Q a n z)] id := hd.eventually_right_inverse hnz
  have hg' : deriv G (Q a n z) = (deriv (Q a n) z)⁻¹ := (hd.to_localInverse hnz).hasDerivAt.deriv
  rw [← ht]
  refine ⟨G, hg, hv, hi, hg'.symm ▸ inv_re_pos hp, ?_⟩
  have hmem := hg.continuousAt.eventually (upper_open.eventually_mem (hv.symm ▸ hz))
  filter_upwards [self_mem_nhdsWithin, (hmem.and hi).eventually_nhds.filter_mono
    nhdsWithin_le_nhds] with w hw hnear
  filter_upwards [hnear, upper_open.mem_nhds hw] with y hy hy'
  exact (h.2 y hy').2.2.1 _ hy.1 hy.2

end IsPrimary
end Krzyz.Phase
end
end

end SourcePositive

/- Original module Krzyz.Residue. -/
section SourceResidue

/-!
# Clearing the pole at an atom

The numerator at the pole is fixed by the original mass. The cleared
equation is the one used by QuotientOn to continue the inverse.
-/

section
noncomputable section
open Filter Topology Set Complex Bornology
namespace Krzyz.Phase

variable {n N : ℕ} {f : ℂ → ℂ} (a : Atoms N f) {u : ℂ} {j : Fin N}

def cleared (n : ℕ) (j : Fin N) (u z : ℂ) : ℂ :=
  if z = u then 2 * n * (a.mass j : ℂ) else (z - u) * Q a n z

theorem analytic_cleared (hn : 1 ≤ n) (hp : a.node j * lift n u = 1) :
    AnalyticAt ℂ (cleared a n j u) u := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  let D (z : ℂ) := 1 - a.node j * lift n z
  have hD : AnalyticAt ℂ D u := analyticAt_const.sub
    (analyticAt_const.mul (analytic_lift n u))
  have hu : D u = 0 := by simp only [D, hp, sub_self]
  let H := dslope D u
  have hH : AnalyticAt ℂ H u := by
    obtain ⟨p, h⟩ := hD
    exact h.has_fpower_series_dslope_fslope.analyticAt
  have hHu : H u = -(I / n) := by
    have hd := ((lift_deriv n u).const_mul (a.node j)).const_sub 1
    rw [show H u = deriv D u from dslope_same _ _]
    change deriv (fun z => 1 - a.node j * lift n z) u = _
    rw [hd.deriv, ← mul_assoc, hp, one_mul]
  have hH0 : H u ≠ 0 := hHu.symm ▸ neg_ne_zero.mpr (div_ne_zero I_ne_zero hn0)
  let E (z : ℂ) := (1 + a.node j * lift n z) / H z
  have hE : AnalyticAt ℂ E u :=
    (analyticAt_const.add (analyticAt_const.mul (analytic_lift n u))).div hH hH0
  have hEu : E u = 2 * I * n := by
    unfold E
    rw [hp, div_eq_iff hH0, hHu]
    field_simp
    ring_nf
    simp [I_sq]
  have hEz {z : ℂ} (h : z ≠ u) : E z = (z - u) * term n (a.node j) z := by
    unfold E H
    rw [dslope_of_ne _ h, slope_def_field, hu, sub_zero, div_div_eq_mul_div]
    unfold D term herglotz
    ring
  let R (z : ℂ) := ∑ i ∈ Finset.univ.erase j, (a.mass i : ℂ) * term n (a.node i) z
  have hR : AnalyticAt ℂ R u := by
    apply Finset.analyticAt_fun_sum
    intro i hi
    apply analyticAt_const.mul
    apply analytic_term
    intro he
    exact (Finset.mem_erase.mp hi).1
      (a.distinct (mul_right_cancel₀ (show lift n u ≠ 0 from exp_ne_zero _) (he.trans hp.symm)))
  let G (z : ℂ) := (z - u) * z - I * ((a.mass j : ℂ) * E z + (z - u) * R z)
  have hd : AnalyticAt ℂ (fun z => z - u) u := analyticAt_id.sub analyticAt_const
  have hG : AnalyticAt ℂ G u := (hd.mul analyticAt_id).sub
    (analyticAt_const.mul ((analyticAt_const.mul hE).add (hd.mul hR)))
  have he : cleared a n j u = G := by
    funext z
    by_cases hz : z = u
    · subst z
      simp only [cleared, ↓reduceIte, G, hEu, sub_self, zero_mul, add_zero]
      ring_nf
      simp [I_sq]
    · simp only [cleared, hz, ↓reduceIte, G, Q, Y, hEz hz]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      unfold R
      ring
  rwa [he]

/-- A compact region with one pole, at u. It need not have smooth boundary. -/
structure OnePole (n : ℕ) (j : Fin N) (u : ℂ) (K : Set ℂ) : Prop where
  degree : 1 ≤ n
  compact : IsCompact K
  inside : u ∈ K
  pole : a.node j * lift n u = 1
  regular : ∀ z ∈ K, z ≠ u → RegularAt a n z

namespace OnePole

variable {a} {K : Set ℂ} (s : OnePole a n j u K)

def quotient : QuotientOn where
  K := K
  compact := s.compact
  F := cleared a n j u
  D := fun z => z - u
  num := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    by_cases h : z = u
    · subst z
      exact (analytic_cleared a s.degree s.pole).continuousAt
    have hdiff : ContinuousAt (fun w : ℂ => w - u) z := continuousAt_id.sub continuousAt_const
    apply ContinuousAt.congr (hdiff.mul
      (analytic_Q a (s.regular _ hz h)).continuousAt)
    filter_upwards [eventually_ne_nhds h] with y hy
    simp [cleared, hy]
  den := (continuous_id.sub continuous_const).continuousOn
  coprime := by
    intro z _ h
    have he : z = u := sub_eq_zero.mp h
    subst z
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt s.degree
    have hm : (a.mass j : ℂ) ≠ 0 := by exact_mod_cast (a.positive j).ne'
    simp [cleared, hn, hm]

theorem value {z : ℂ} (h : z ≠ u) : s.quotient.Q z = Q a n z := by
  change cleared a n j u z / (z - u) = _
  simp [cleared, h, sub_ne_zero.mpr h]

lemma germ {z : ℂ} (h : z ≠ u) : s.quotient.Q =ᶠ[𝓝 z] Q a n := by
  filter_upwards [eventually_ne_nhds h] with y hy using s.value hy

/-- It suffices to check location and real slopes on the actual region,
once §1 has supplied its condition on the roots of A. -/
theorem regular_of_roots (T : Set ℂ)
    (hroots : ∀ w, slope a n w = 0 → ‖w‖ = 1)
    (hloc : ∀ z ∈ K, z ≠ u → Q a n z ∈ T → z ∈ interior K)
    (hreal : ∀ z ∈ K, z ≠ u → Q a n z ∈ T → z.im = 0 → deriv (Q a n) z ≠ 0) :
    s.quotient.Regular T := by
  intro q hq z hz
  have hu : z ≠ u := sub_ne_zero.mp (s.quotient.den_ne hz)
  have ht : Q a n z ∈ T := by rwa [← s.value hu, s.quotient.value hz]
  refine ⟨hloc z hz.1 hu ht, (analytic_Q a (s.regular z hz.1 hu)).congr (s.germ hu).symm, ?_⟩
  rw [(s.germ hu).deriv_eq]
  by_cases hr : z.im = 0
  · exact hreal z hz.1 hu ht hr
  exact nonreal_deriv_ne_zero a s.degree hroots hr

/-- After continuation the asymptotic coefficient of the inverse derivative
is minus the residue, with the normalization used in §3. -/
theorem limit_derivative {l r : ℝ} {X : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ X (Slit.target l r))
    (hs : ∀ q ∈ Slit.target l r, s.quotient.Solves q (X q)) :
    Tendsto (fun q => q ^ 2 * deriv X q) (cobounded ℂ) (𝓝 (-(2 * n * (a.mass j : ℂ)))) := by
  have he := Slit.Geometry.outside_compact l r
  have hv : s.quotient.F u = 2 * n * (a.mass j : ℂ) := by simp [quotient, cleared]
  rw [← hv]
  apply s.quotient.scaled_derivative s.inside (fun _ => rfl)
    (analytic_cleared a s.degree s.pole) (he.mono hs)
  filter_upwards [he] with q hq
  refine ⟨(ha _ hq).differentiableAt, ?_⟩
  filter_upwards [(Slit.isOpen _ _).mem_nhds hq] with w hw using s.quotient.value (hs _ hw)

end OnePole
end Krzyz.Phase
end
end

end SourceResidue

/- Original module Krzyz.Traces. -/
section SourceTraces

/-!
# Matching the two inverses on an open arc

The upper-side limits of the branches and their derivatives are
conjugate, provided the region selects the lower arc on this side.
This last local condition is stated for the actual phase.
-/

open Set Filter Topology Complex ComplexConjugate
section
noncomputable section
namespace Krzyz.Phase.OnePole
open Krzyz.Slit (upper)

variable {n N : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {j : Fin N} {u l r : ℝ}
    {K : Set ℂ} (s : OnePole a n j (u : ℂ) K) {X Z : ℂ → ℂ}

lemma reflection (w : ℂ) : s.quotient.Q (conj w) = conj (s.quotient.Q w) := by
  by_cases h : w = (u : ℂ)
  · subst w
    simp [QuotientOn.Q, quotient]
  · have h' : conj w ≠ (u : ℂ) := by
      intro he
      exact h (by simpa using congrArg (conj : ℂ → ℂ) he)
    rw [s.value h', s.value h, conj_Q]

/-- Equation (2) at a positive-height preimage of a real point.
The variable X denotes the primary branch and Z the slit branch. -/
theorem traces (hX : IsPrimary a n X) (hZ : Slit.IsInverse s.quotient Z l r)
    {t : ℝ} {z : ℂ} (hz : z ∈ upper) (ht : Q a n z = t)
    (hside : ∀ᶠ w in 𝓝 (conj z), 0 < (Q a n w).im → w ∈ K) :
    ∃ D : ℂ, 0 < D.re ∧
      Tendsto X (𝓝[upper] (t : ℂ)) (𝓝 z) ∧
      Tendsto (deriv X) (𝓝[upper] (t : ℂ)) (𝓝 D) ∧
      Tendsto Z (𝓝[upper] (t : ℂ)) (𝓝 (conj z)) ∧
      Tendsto (deriv Z) (𝓝[upper] (t : ℂ)) (𝓝 (conj D)) := by
  obtain ⟨G, ha, hg, hi, hd, he⟩ := hX.continuation s.degree hz ht
  have hval : Tendsto G (𝓝 (t : ℂ)) (𝓝 z) := by simpa only [hg] using ha.continuousAt.tendsto
  refine ⟨deriv G t, hd,
    (hval.mono_left nhdsWithin_le_nhds).congr' (he.mono fun _ h => h.eq_of_nhds),
    (ha.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (he.mono fun _ h => h.deriv_eq), ?_⟩
  have hn : z.im ≠ 0 := ne_of_gt hz
  have hn' : (conj z).im ≠ 0 := by simpa using hn
  have hu {w : ℂ} (h : w.im ≠ 0) : w ≠ (u : ℂ) := by intro he; simp [he] at h
  have hi' : s.quotient.Q ∘ G =ᶠ[𝓝 (t : ℂ)] id := by
    filter_upwards [hi, hval.eventually (s.germ (hu hn))] with y hy hy'
    exact hy'.trans hy
  have ha' : AnalyticAt ℂ s.quotient.Q (conj (G t)) := by
    rw [hg]
    exact (analytic_Q a (regular_nonreal a s.degree hn')).congr (s.germ (hu hn')).symm
  have hs : ∀ᶠ y in 𝓝 (conj (G t)),
      0 < (s.quotient.Q y).im → y ∈ s.quotient.K ∧ s.quotient.D y ≠ 0 := by
    rw [hg]
    filter_upwards [hside, eventually_ne_nhds (hu hn')] with y hy hy'
    rw [s.value hy']
    exact fun h => ⟨hy h, sub_ne_zero.mpr hy'⟩
  simpa only [hg] using Slit.conjugate_trace hZ s.reflection ha.differentiableAt hi' ha' hs

end Krzyz.Phase.OnePole
end
end

end SourceTraces

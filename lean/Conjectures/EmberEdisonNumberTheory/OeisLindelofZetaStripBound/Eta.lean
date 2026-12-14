import Mathlib

/-
SPDX-License-Identifier: MIT
Adapted from markprizmic1-source/oeis-conjecture-proofs.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/3c597f5e78ea099d6c3e5ab3c1d7fde87ad4b03d/LindelofRH/Eta.lean
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/d8f3b6f06e7462ff68f4ef4a4bb251174a681e3c/LindelofGRH/Eta.lean

MIT License

Copyright (c) 2026 Mark Vladimir Prizmic

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the 'Software'), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

section
open Complex Filter Topology Metric Set

noncomputable section

namespace EtaZeta

 
def etaTerm (k : ℕ) (s : ℂ) : ℂ :=
  ((2 * k + 1 : ℕ) : ℂ) ^ (-s) - ((2 * k + 2 : ℕ) : ℂ) ^ (-s)

 
def eta (s : ℂ) : ℂ := ∑' k : ℕ, etaTerm k s

lemma etaTerm_norm_le (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖etaTerm k s‖ ≤ ‖s‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) := by
  set a : ℝ := ((2 * k + 1 : ℕ) : ℝ) with ha
  have ha1 : (1 : ℝ) ≤ a := by rw [ha]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have ha0 : 0 < a := by linarith
  have hs0 : -s ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  
  have hderiv : ∀ x ∈ Icc a (a + 1),
      HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (-s)) (-s * (x : ℂ) ^ (-s - 1)) (Icc a (a + 1)) x := by
    intro x hx
    exact (hasDerivAt_ofReal_cpow_const (by linarith [hx.1]) hs0).hasDerivWithinAt
  have hbound : ∀ x ∈ Ico a (a + 1), ‖-s * (x : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hx0]
    gcongr
    have : (-s - 1).re = -(s.re + 1) := by simp; ring
    rw [this]
    exact Real.rpow_le_rpow_of_nonpos ha0 hx.1 (by linarith)
  have := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound (a + 1) ⟨by linarith, le_rfl⟩
  have e1 : ((2 * k + 2 : ℕ) : ℂ) = ((a + 1 : ℝ) : ℂ) := by rw [ha]; push_cast; ring
  have e2 : ((2 * k + 1 : ℕ) : ℂ) = ((a : ℝ) : ℂ) := by rw [ha]; push_cast; ring
  unfold etaTerm
  rw [e1, e2, norm_sub_rev]
  simpa using this


lemma summable_odd_rpow {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) ^ (-(1 + δ))) := by
  have h1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ))) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h1
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  exact_mod_cast (by omega : k + 1 ≤ 2 * k + 1)

lemma etaTerm_differentiable (k : ℕ) : Differentiable ℂ (etaTerm k) := by
  intro s
  unfold etaTerm
  apply DifferentiableAt.sub
  · exact (differentiableAt_id.neg).const_cpow (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
  · exact (differentiableAt_id.neg).const_cpow (Or.inl (Nat.cast_ne_zero.mpr (by omega)))

lemma etaTerm_norm_le' (k : ℕ) {s : ℂ} {δ : ℝ} (hδ : 0 < δ) (hs : δ ≤ s.re) :
    ‖etaTerm k s‖ ≤ ‖s‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(1 + δ)) := by
  refine (etaTerm_norm_le k (by linarith)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  · linarith

lemma eta_differentiableAt {s₀ : ℂ} (hs₀ : 0 < s₀.re) : DifferentiableAt ℂ eta s₀ := by
  set δ := s₀.re / 2 with hδ
  set B := ‖s₀‖ + 1 with hB
  let V : Set ℂ := {s | δ < s.re ∧ ‖s‖ < B}
  have hV : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hs₀V : s₀ ∈ V := ⟨by simp only [hδ]; linarith, by simp only [hB]; linarith⟩
  have hdiff : DifferentiableOn ℂ eta V := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun k : ℕ => B * ((2 * k + 1 : ℕ) : ℝ) ^ (-(1 + δ)))
      ((summable_odd_rpow (by positivity)).mul_left B)
      (fun k => (etaTerm_differentiable k).differentiableOn) hV (fun k w hw => ?_)
    refine (etaTerm_norm_le' k (by positivity) hw.1.le).trans ?_
    gcongr
    exact hw.2.le
  exact hdiff.differentiableAt (hV.mem_nhds hs₀V)

lemma eta_analyticOnNhd : AnalyticOnNhd ℂ eta {s : ℂ | 0 < s.re} := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ eta {s : ℂ | 0 < s.re} :=
    fun s hs => (eta_differentiableAt hs).differentiableWithinAt
  exact hd.analyticOnNhd hU

 
def Kc : ℝ := ∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ) ^ (-(1 + (1 / 10 : ℝ)))

lemma one_le_Kc : 1 ≤ Kc := by
  have h := (summable_odd_rpow (δ := 1 / 10) (by norm_num)).le_tsum 0 (fun j _ => by positivity)
  simpa [Kc] using h

lemma eta_norm_le {s : ℂ} (hs : 1 / 10 ≤ s.re) : ‖eta s‖ ≤ ‖s‖ * Kc := by
  have hsum := (summable_odd_rpow (δ := 1 / 10) (by norm_num)).mul_left ‖s‖
  have hterm : ∀ k, ‖etaTerm k s‖ ≤ ‖s‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(1 + (1 / 10 : ℝ))) :=
    fun k => etaTerm_norm_le' k (by norm_num) hs
  have hn : Summable (fun k => ‖etaTerm k s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum
  calc ‖eta s‖ ≤ ∑' k, ‖etaTerm k s‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' k, ‖s‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(1 + (1 / 10 : ℝ))) := hn.tsum_le_tsum hterm hsum
    _ = ‖s‖ * Kc := by rw [tsum_mul_left]; rfl


 
lemma eta_eq_mul_zeta_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    eta s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  set a : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ) ^ (-s) with ha
  have hsa : Summable a := by
    apply Summable.of_norm
    have hn : (fun n => ‖a n‖) = fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by
      funext n
      simp only [ha]
      rw [norm_natCast_cpow_of_pos (by omega)]
      simp
    rw [hn]
    exact (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
  have hz : riemannZeta s = ∑' n, a n := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    congr 1
    funext n
    simp only [ha]
    rw [Complex.cpow_neg, one_div]
    push_cast
    ring_nf
  have he : Summable (fun k => a (2 * k)) :=
    hsa.comp_injective (i := fun k : ℕ => 2 * k) (fun x y h => by simpa using h)
  have ho : Summable (fun k => a (2 * k + 1)) :=
    hsa.comp_injective (i := fun k : ℕ => 2 * k + 1) (fun x y h => by simpa using h)
  have hsplit : ∑' k, a (2 * k) + ∑' k, a (2 * k + 1) = ∑' k, a k := tsum_even_add_odd he ho
  have hO : ∑' k, a (2 * k + 1) = (2 : ℂ) ^ (-s) * riemannZeta s := by
    rw [hz, ← tsum_mul_left]
    congr 1
    funext k
    simp only [ha]
    rw [show ((2 * k + 1 + 1 : ℕ) : ℂ) = ((2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) by push_cast; ring,
      natCast_mul_natCast_cpow]
    norm_num
  have heta : eta s = ∑' k, a (2 * k) - ∑' k, a (2 * k + 1) := by
    rw [← he.tsum_sub ho]
    unfold eta etaTerm
    rfl
  have h2 : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  rw [heta, h2]
  linear_combination hsplit - hz - 2 * hO

 
def Q : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < z.im}

lemma isOpen_Q : IsOpen Q := by
  have hre : IsOpen {z : ℂ | (0 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have him : IsOpen {z : ℂ | (0 : ℝ) < z.im} :=
    isOpen_lt continuous_const Complex.continuous_im
  change IsOpen ({z : ℂ | (0 : ℝ) < z.re} ∩ {z : ℂ | (0 : ℝ) < z.im})
  exact hre.inter him

lemma factor_differentiable : Differentiable ℂ (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) := by
  intro z
  exact (differentiableAt_const _).sub
    ((differentiableAt_const _).sub differentiableAt_id |>.const_cpow (Or.inl (by norm_num)))

lemma zeta_analyticAt {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
  exact differentiableAt_riemannZeta hz

 
lemma eta_eq_on_Q : EqOn eta (fun z => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) Q := by
  have hQc : IsPreconnected Q :=
    ((convex_halfSpace_re_gt (r := 0)).inter (convex_halfSpace_im_gt (r := 0))).isPreconnected
  have hf : AnalyticOnNhd ℂ eta Q := eta_analyticOnNhd.mono (fun z hz => hz.1)
  have hg : AnalyticOnNhd ℂ (fun z => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) Q := by
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h; have := hz.2; rw [h] at this; simp at this
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_compl_singleton.mem_nhds hz1] with w hw
    exact (factor_differentiable w).mul (differentiableAt_riemannZeta hw)
  have hz0 : (2 + Complex.I : ℂ) ∈ Q := ⟨by simp, by simp⟩
  have hev : eta =ᶠ[𝓝 (2 + Complex.I)] (fun z => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) := by
    have hmem : (2 + Complex.I : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} := by
      show (1 : ℝ) < (2 + Complex.I).re
      norm_num
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hmem] with z hz
    exact eta_eq_mul_zeta_of_one_lt hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hQc hz0 hev


lemma norm_zeta_ge {c : ℂ} (hc : c.re = 2) : 2 - Real.pi ^ 2 / 6 ≤ ‖riemannZeta c‖ := by
  have hs : 1 < c.re := by rw [hc]; norm_num
  
  have htail : HasSum (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    simpa [Finset.sum_range_succ] using this
  have hterm : ∀ n : ℕ, ‖1 / (((n + 1 : ℕ) : ℂ) + 1) ^ c‖ = 1 / ((n + 2 : ℕ) : ℝ) ^ 2 := by
    intro n
    rw [show (((n + 1 : ℕ) : ℂ) + 1) = ((n + 2 : ℕ) : ℂ) by push_cast; ring, norm_div, norm_one,
      norm_natCast_cpow_of_pos (by omega), hc]
    norm_cast
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ c) := by
    have h := (Complex.summable_one_div_nat_cpow.mpr hs)
    exact (summable_nat_add_iff 1).mpr h |>.congr (fun n => by push_cast; ring_nf)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, hsum.tsum_eq_zero_add]
  set X := ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ c with hX
  have hXle : ‖X‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    have hn : Summable (fun n : ℕ => ‖1 / (((n + 1 : ℕ) : ℂ) + 1) ^ c‖) := by
      simp_rw [hterm]; exact htail.summable
    calc ‖X‖ ≤ ∑' n : ℕ, ‖1 / (((n + 1 : ℕ) : ℂ) + 1) ^ c‖ := norm_tsum_le_tsum_norm hn
      _ = Real.pi ^ 2 / 6 - 1 := by simp_rw [hterm]; exact htail.tsum_eq
  have h0 : (1 : ℂ) / ((0 : ℕ) + 1 : ℂ) ^ c = 1 := by simp
  have key := norm_add_le ((1 : ℂ) / ((0 : ℕ) + 1 : ℂ) ^ c + X) (-X)
  rw [add_neg_cancel_right, h0, norm_one, norm_neg] at key
  push_cast at h0 ⊢
  simp only [h0] at *
  linarith

end EtaZeta

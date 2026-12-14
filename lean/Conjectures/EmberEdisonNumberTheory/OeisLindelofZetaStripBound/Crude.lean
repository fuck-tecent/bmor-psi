import Conjectures.EmberEdisonNumberTheory.OeisLindelofZetaStripBound.Eta

/-
SPDX-License-Identifier: MIT
Adapted from markprizmic1-source/oeis-conjecture-proofs.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/3c597f5e78ea099d6c3e5ab3c1d7fde87ad4b03d/LindelofRH/Crude.lean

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
open Complex Metric Set Filter Topology

noncomputable section

namespace LindelofRH

open EtaZeta

 
def tj (j : ℤ) : ℝ := 2 * Real.pi * j / Real.log 2

lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

 
lemma two_cpow_eq (w : ℂ) :
    (2 : ℂ) ^ (1 - w) =
      Complex.exp ((((1 - w.re) * Real.log 2 : ℝ) : ℂ) + ((-(w.im * Real.log 2) : ℝ) : ℂ) * I) := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
  congr 1
  have h2 : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [h2]
  apply Complex.ext <;> simp <;> ring

 
lemma norm_one_sub_exp_sq (x y : ℝ) :
    ‖1 - Complex.exp ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 =
      (1 - Real.exp x) ^ 2 + 4 * Real.exp x * Real.sin (y / 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (1 - Complex.exp ((x : ℂ) + (y : ℂ) * I)).re = 1 - Real.exp x * Real.cos y := by
    simp [Complex.exp_re]
  have him : (1 - Complex.exp ((x : ℂ) + (y : ℂ) * I)).im = -(Real.exp x * Real.sin y) := by
    simp [Complex.exp_im]
  rw [hre, him]
  have hsc : Real.sin y ^ 2 + Real.cos y ^ 2 = 1 := Real.sin_sq_add_cos_sq y
  have h2 : Real.cos (2 * (y / 2)) = 2 * Real.cos (y / 2) ^ 2 - 1 := Real.cos_two_mul (y / 2)
  have h3 : Real.sin (y / 2) ^ 2 + Real.cos (y / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (y / 2)
  have hy : 2 * (y / 2) = y := by ring
  rw [hy] at h2
  linear_combination (Real.exp x) ^ 2 * hsc + (-2 * Real.exp x) * h2 + (-4 * Real.exp x) * h3

 
lemma abs_sin_ge {θ d : ℝ} (hd : d ≤ Real.pi / 2) (h : ∀ m : ℤ, d ≤ |θ - m * Real.pi|) :
    2 / Real.pi * d ≤ |Real.sin θ| := by
  have hpi := Real.pi_pos
  set m := round (θ / Real.pi) with hm
  have hφ : |θ - m * Real.pi| ≤ Real.pi / 2 := by
    have hr := abs_sub_round (θ / Real.pi)
    have e : θ - m * Real.pi = (θ / Real.pi - m) * Real.pi := by field_simp
    rw [e, abs_mul, abs_of_pos hpi]
    calc |θ / Real.pi - ↑m| * Real.pi ≤ 1 / 2 * Real.pi := by gcongr
      _ = Real.pi / 2 := by ring
  have hsin : |Real.sin θ| = |Real.sin (θ - m * Real.pi)| := by
    have e := Real.sin_add_int_mul_pi (θ - m * Real.pi) m
    rw [sub_add_cancel] at e
    rw [e, abs_mul, abs_neg_one_zpow, one_mul]
  rw [hsin]
  have hdφ := h m
  set φ := θ - m * Real.pi with hφdef
  rcases le_or_gt 0 φ with hφ0 | hφ0
  · rw [abs_of_nonneg hφ0] at hdφ hφ
    have hj := Real.mul_le_sin hφ0 hφ
    calc 2 / Real.pi * d ≤ 2 / Real.pi * φ := by gcongr
      _ ≤ Real.sin φ := hj
      _ ≤ |Real.sin φ| := le_abs_self _
  · rw [abs_of_neg hφ0] at hdφ hφ
    have hj := Real.mul_le_sin (by linarith : 0 ≤ -φ) hφ
    rw [Real.sin_neg] at hj
    calc 2 / Real.pi * d ≤ 2 / Real.pi * (-φ) := by gcongr
      _ ≤ -Real.sin φ := hj
      _ ≤ |Real.sin φ| := neg_le_abs _

lemma im_sub_zero (w : ℂ) (j : ℤ) : (w - (1 + (tj j : ℂ) * I)).im = w.im - tj j := by simp

lemma re_sub_zero (w : ℂ) (j : ℤ) : (w - (1 + (tj j : ℂ) * I)).re = w.re - 1 := by simp

 
lemma factor_lower {w : ℂ} (h : ∀ j : ℤ, (1 : ℝ) / 8 ≤ ‖w - (1 + (tj j : ℂ) * I)‖) :
    (1 : ℝ) / 50 ≤ ‖1 - (2 : ℂ) ^ (1 - w)‖ := by
  rw [two_cpow_eq]
  set x : ℝ := (1 - w.re) * Real.log 2 with hx
  set y : ℝ := -(w.im * Real.log 2) with hy
  have key := norm_one_sub_exp_sq x y
  have hn : 0 ≤ ‖1 - Complex.exp ((x : ℂ) + (y : ℂ) * I)‖ := norm_nonneg _
  suffices hsq : ((1 : ℝ) / 50) ^ 2 ≤ ‖1 - Complex.exp ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 by
    nlinarith
  rw [key]
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hE := Real.exp_pos x
  have hs2 := sq_nonneg (Real.sin (y / 2))
  by_cases hre : (1 : ℝ) / 16 ≤ |w.re - 1|
  · have hax : Real.log 2 / 16 ≤ |x| := by
      rw [hx, abs_mul, abs_of_pos log_two_pos', abs_sub_comm]
      nlinarith
    have h1 : (1 : ℝ) / 50 ≤ |1 - Real.exp x| := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hax
        have := Real.add_one_le_exp x
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_neg hx0] at hax
        have h3 := Real.add_one_le_exp (-x)
        have h4 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
        have h5 : Real.exp x * (1 - x) ≤ 1 := by nlinarith
        rw [abs_of_nonneg (by nlinarith)]
        nlinarith
    have h1' : ((1 : ℝ) / 50) ^ 2 ≤ (1 - Real.exp x) ^ 2 := by
      rw [← sq_abs (1 - Real.exp x)]
      exact pow_le_pow_left₀ (by norm_num) h1 2
    nlinarith
  · push Not at hre
    have him : ∀ j : ℤ, (1 : ℝ) / 10 ≤ |w.im - tj j| := by
      intro j
      have hj := h j
      have hnsq : ‖w - (1 + (tj j : ℂ) * I)‖ ^ 2 = (w.re - 1) ^ 2 + (w.im - tj j) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, im_sub_zero, re_sub_zero]
        ring
      have h64 : (1 : ℝ) / 64 ≤ (w.re - 1) ^ 2 + (w.im - tj j) ^ 2 := by
        rw [← hnsq]; nlinarith
      have hre2 : (w.re - 1) ^ 2 < 1 / 256 := by
        have := abs_lt.mp hre
        nlinarith
      have hsq : (1 / 10 : ℝ) ^ 2 ≤ |w.im - tj j| ^ 2 := by rw [sq_abs]; nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (abs_nonneg _) hsq
    have hd : ∀ m : ℤ, Real.log 2 / 20 ≤ |y / 2 - m * Real.pi| := by
      intro m
      have e : y / 2 - m * Real.pi = -(Real.log 2 / 2) * (w.im - tj (-m)) := by
        rw [hy]
        unfold tj
        push_cast
        field_simp
        ring
      rw [e, abs_mul, abs_neg, abs_of_pos (by positivity)]
      have := him (-m)
      nlinarith
    have hdpi : Real.log 2 / 20 ≤ Real.pi / 2 := by
      have := Real.pi_gt_three
      linarith
    have hs := abs_sin_ge hdpi hd
    have hs' : (1 : ℝ) / 50 ≤ |Real.sin (y / 2)| := by
      have hpi := Real.pi_lt_d2
      have hpi0 := Real.pi_pos
      refine le_trans ?_ hs
      rw [div_mul_eq_mul_div, le_div_iff₀ hpi0]
      nlinarith
    have hs'' : ((1 : ℝ) / 50) ^ 2 ≤ Real.sin (y / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (y / 2))]
      exact pow_le_pow_left₀ (by norm_num) hs' 2
    have hex : (9 : ℝ) / 10 ≤ Real.exp x := by
      have := Real.add_one_le_exp x
      have hxl : -(Real.log 2 / 16) ≤ x := by
        rw [hx]
        have := abs_lt.mp hre
        nlinarith
      linarith
    nlinarith [sq_nonneg (1 - Real.exp x)]

lemma pi_div_log_two_gt : (9 : ℝ) / 2 < Real.pi / Real.log 2 := by
  rw [lt_div_iff₀ log_two_pos']
  nlinarith [Real.pi_gt_d2, Real.log_two_lt_d9]

 
lemma far_from_other {t : ℝ} {j : ℤ} (hj : j ≠ round (t / (2 * Real.pi / Real.log 2))) :
    (9 : ℝ) / 2 ≤ |t - tj j| := by
  set Δ := 2 * Real.pi / Real.log 2 with hΔ
  have hΔ9 : 9 < Δ := by
    have := pi_div_log_two_gt
    rw [hΔ, mul_div_assoc]
    linarith
  set k := round (t / Δ) with hk
  have hr := abs_sub_round (t / Δ)
  have hjk : (1 : ℝ) ≤ |(j : ℝ) - k| := by
    have h0 : j - k ≠ 0 := sub_ne_zero.mpr hj
    have h1 : (1 : ℤ) ≤ |j - k| := Int.one_le_abs h0
    exact_mod_cast h1
  have h2 : (1 : ℝ) / 2 ≤ |t / Δ - j| := by
    have h3 := abs_sub_abs_le_abs_sub ((j : ℝ) - k) (t / Δ - k)
    have e : ((j : ℝ) - k) - (t / Δ - k) = -(t / Δ - j) := by ring
    rw [e, abs_neg] at h3
    linarith
  have e2 : t - tj j = (t / Δ - j) * Δ := by
    rw [hΔ]
    unfold tj
    field_simp
  rw [e2, abs_mul, abs_of_pos (show (0 : ℝ) < Δ by linarith)]
  nlinarith

 

lemma zeta_norm_le_of_far {w : ℂ} (hw1 : 1 / 10 ≤ w.re) (hw2 : 0 < w.im)
    (hwj : ∀ j : ℤ, (1 : ℝ) / 8 ≤ ‖w - (1 + (tj j : ℂ) * I)‖) :
    ‖riemannZeta w‖ ≤ 50 * Kc * ‖w‖ := by
  have hfac := factor_lower hwj
  have heta := eta_eq_on_Q (show w ∈ Q from ⟨by linarith, hw2⟩)
  have hfac0 : (1 - (2 : ℂ) ^ (1 - w)) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hfac
    norm_num at hfac
  have hz : riemannZeta w = EtaZeta.eta w / (1 - (2 : ℂ) ^ (1 - w)) := by
    rw [heta]
    field_simp
  rw [hz, norm_div, div_le_iff₀ (by linarith)]
  have he := eta_norm_le hw1
  have hK := one_le_Kc
  have hw0 := norm_nonneg w
  have hm := mul_le_mul_of_nonneg_left hfac (by positivity : (0 : ℝ) ≤ 50 * Kc * ‖w‖)
  nlinarith

 
theorem zeta_crude : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 4 → 2 ≤ s.im →
    ‖riemannZeta s‖ ≤ C * (s.im + 5) := by
  have hK := one_le_Kc
  refine ⟨50 * Kc, by positivity, ?_⟩
  intro s hs1 hs2 hs3
  set Δ := 2 * Real.pi / Real.log 2 with hΔ
  set k := round (s.im / Δ) with hk
  set c : ℂ := 1 + (tj k : ℂ) * I with hc
  have hnorm_s : ‖s‖ ≤ s.im + 4 := by
    calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ ≤ s.im + 4 := by
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
        linarith
  by_cases hnear : ‖s - c‖ ≤ 1 / 4
  · have hck : |s.im - tj k| ≤ 1 / 4 := by
      have := Complex.abs_im_le_norm (s - c)
      have him' : (s - c).im = s.im - tj k := by rw [hc]; simp
      rw [him'] at this
      linarith
    have hc_im : 7 / 4 ≤ tj k := by linarith [(abs_le.mp hck).2]
    have hdiff : DiffContOnCl ℂ riemannZeta (ball c (1 / 2)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball c (by norm_num)]
      intro w hw
      apply (differentiableAt_riemannZeta _).differentiableWithinAt
      intro h1
      have hwc : ‖w - c‖ ≤ 1 / 2 := by rw [mem_closedBall, dist_eq_norm] at hw; exact hw
      have him := Complex.abs_im_le_norm (w - c)
      have him' : (w - c).im = w.im - tj k := by rw [hc]; simp
      have hw0 : w.im = 0 := by rw [h1]; simp
      rw [him', hw0] at him
      have := (abs_le.mp (le_trans him hwc)).1
      linarith
    have hbound : ∀ w ∈ frontier (ball c (1 / 2)), ‖riemannZeta w‖ ≤ 50 * Kc * (s.im + 5) := by
      intro w hw
      rw [frontier_ball c (by norm_num), mem_sphere_iff_norm] at hw
      have hre := Complex.abs_re_le_norm (w - c)
      have him := Complex.abs_im_le_norm (w - c)
      have hre' : (w - c).re = w.re - 1 := by rw [hc]; simp
      have him' : (w - c).im = w.im - tj k := by rw [hc]; simp
      rw [hw, hre'] at hre
      rw [hw, him'] at him
      have hwre : 1 / 10 ≤ w.re := by linarith [(abs_le.mp hre).1]
      have hwim : 0 < w.im := by linarith [(abs_le.mp him).1]
      have hws : ‖w - s‖ ≤ 3 / 4 := by
        calc ‖w - s‖ = ‖(w - c) - (s - c)‖ := by ring_nf
          _ ≤ ‖w - c‖ + ‖s - c‖ := norm_sub_le _ _
          _ ≤ 3 / 4 := by rw [hw]; linarith
      have hwn : ‖w‖ ≤ s.im + 5 := by
        calc ‖w‖ = ‖(w - s) + s‖ := by ring_nf
          _ ≤ ‖w - s‖ + ‖s‖ := norm_add_le _ _
          _ ≤ s.im + 5 := by linarith
      have hfar : ∀ j : ℤ, (1 : ℝ) / 8 ≤ ‖w - (1 + (tj j : ℂ) * I)‖ := by
        intro j
        by_cases hj : j = k
        · rw [hj, ← hc, hw]; norm_num
        · have h9 := far_from_other hj
          have hws' := Complex.abs_im_le_norm (w - s)
          have hims : |w.im - s.im| ≤ 3 / 4 := by
            simp only [Complex.sub_im] at hws'
            linarith
          have := Complex.abs_im_le_norm (w - (1 + (tj j : ℂ) * I))
          rw [im_sub_zero] at this
          have hsj : |s.im - tj j| ≤ |w.im - tj j| + |w.im - s.im| := by
            have e : s.im - tj j = (w.im - tj j) - (w.im - s.im) := by ring
            rw [e]
            exact abs_sub _ _
          linarith
      calc ‖riemannZeta w‖ ≤ 50 * Kc * ‖w‖ := zeta_norm_le_of_far hwre hwim hfar
        _ ≤ 50 * Kc * (s.im + 5) := by gcongr
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hbound ?_
    rw [closure_ball c (by norm_num), mem_closedBall, dist_eq_norm]
    linarith
  · push Not at hnear
    have hfar : ∀ j : ℤ, (1 : ℝ) / 8 ≤ ‖s - (1 + (tj j : ℂ) * I)‖ := by
      intro j
      by_cases hj : j = k
      · rw [hj, ← hc]; linarith
      · have h9 := far_from_other hj
        have := Complex.abs_im_le_norm (s - (1 + (tj j : ℂ) * I))
        rw [im_sub_zero] at this
        linarith
    calc ‖riemannZeta s‖ ≤ 50 * Kc * ‖s‖ := zeta_norm_le_of_far (by linarith) (by linarith) hfar
      _ ≤ 50 * Kc * (s.im + 5) := by gcongr; linarith

end LindelofRH

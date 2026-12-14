import Conjectures.EmberEdisonNumberTheory.OeisLindelofFromRh.Bounds

/-
SPDX-License-Identifier: MIT
Adapted from markprizmic1-source/oeis-conjecture-proofs.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/3c597f5e78ea099d6c3e5ab3c1d7fde87ad4b03d/LindelofRH/Main.lean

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

 

lemma theta_star_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    Real.log ((1 / 2) / (1 / 2 - δ)) / Real.log ((3 / 4) / (1 / 2 - δ)) ≤
      4 * δ / Real.log (3 / 2) := by
  have hl32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hpos : 0 < 1 / 2 - δ := by linarith
  have hden : Real.log (3 / 2) ≤ Real.log ((3 / 4) / (1 / 2 - δ)) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hpos]
    linarith
  have hnum0 : 0 ≤ Real.log ((1 / 2) / (1 / 2 - δ)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hpos]
    linarith
  have hnum : Real.log ((1 / 2) / (1 / 2 - δ)) ≤ 4 * δ := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 / 2) / (1 / 2 - δ) by positivity)
    have h2 : (1 / 2) / (1 / 2 - δ) - 1 = δ / (1 / 2 - δ) := by
      rw [eq_div_iff hpos.ne', sub_mul, div_mul_cancel₀ _ hpos.ne', one_mul]
      ring
    have h3 : δ / (1 / 2 - δ) ≤ 4 * δ := by
      rw [div_le_iff₀ hpos]
      nlinarith
    linarith
  calc Real.log ((1 / 2) / (1 / 2 - δ)) / Real.log ((3 / 4) / (1 / 2 - δ))
      ≤ Real.log ((1 / 2) / (1 / 2 - δ)) / Real.log (3 / 2) :=
        div_le_div_of_nonneg_left hnum0 hl32 hden
    _ ≤ 4 * δ / Real.log (3 / 2) := div_le_div_of_nonneg_right hnum hl32.le

 

theorem zeta_half_le (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ T C' : ℝ, 0 ≤ T ∧ 0 ≤ C' ∧ ∀ t : ℝ, T ≤ t →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C' * (1 + t) ^ ε := by
  obtain ⟨C, hC0, hC⟩ := zeta_crude
  have hl32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  set δ := min (1 / 4) (ε * Real.log (3 / 2) / 8) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδε : 4 * δ / Real.log (3 / 2) ≤ ε / 2 := by
    rw [div_le_iff₀ hl32]
    have := min_le_right (1 / 4 : ℝ) (ε * Real.log (3 / 2) / 8)
    linarith
  obtain ⟨T, hT10, hT⟩ := zeta_le_rpow_right hRH hδ0 hδ1 (ε := ε / 2) (by linarith)
  refine ⟨T + 1, max 1 (6 * C), by linarith, by positivity, ?_⟩
  intro t ht
  have ht0 : 0 ≤ t := by linarith
  have hcre : ∀ w : ℂ, (w - (1 + (t : ℂ) * I)).re = w.re - 1 := fun w => by simp
  have hcim : ∀ w : ℂ, (w - (1 + (t : ℂ) * I)).im = w.im - t := fun w => by simp
  have hbox : ∀ w : ℂ, ∀ r : ℝ, ‖w - (1 + (t : ℂ) * I)‖ ≤ r →
      |w.re - 1| ≤ r ∧ |w.im - t| ≤ r := by
    intro w r hw
    have h1 := Complex.abs_re_le_norm (w - (1 + (t : ℂ) * I))
    have h2 := Complex.abs_im_le_norm (w - (1 + (t : ℂ) * I))
    rw [hcre] at h1
    rw [hcim] at h2
    exact ⟨le_trans h1 hw, le_trans h2 hw⟩
  have hdiff : DifferentiableOn ℂ riemannZeta (ball (1 + (t : ℂ) * I) (7 / 8)) := by
    intro w hw
    apply (differentiableAt_riemannZeta _).differentiableWithinAt
    intro h1
    have hw' : ‖w - (1 + (t : ℂ) * I)‖ ≤ 7 / 8 := by
      rw [mem_ball, dist_eq_norm] at hw
      exact hw.le
    have := (abs_le.mp (hbox w _ hw').2).1
    rw [h1] at this
    simp at this
    linarith
  have ha : ∀ w : ℂ, ‖w - (1 + (t : ℂ) * I)‖ = 1 / 2 - δ →
      ‖riemannZeta w‖ ≤ (t + 1) ^ (ε / 2) := by
    intro w hw
    obtain ⟨hre, him⟩ := hbox w _ hw.le
    have hre' := abs_le.mp hre
    have him' := abs_le.mp him
    have hw1 : 1 / 2 + δ ≤ w.re := by linarith
    have hw2 : w.re ≤ 3 / 2 := by linarith
    have hw3 : T ≤ w.im := by linarith
    calc ‖riemannZeta w‖ ≤ w.im ^ (ε / 2) := hT w hw1 hw2 hw3
      _ ≤ (t + 1) ^ (ε / 2) := Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have hb : ∀ w : ℂ, ‖w - (1 + (t : ℂ) * I)‖ = 3 / 4 → ‖riemannZeta w‖ ≤ C * (t + 6) := by
    intro w hw
    obtain ⟨hre, him⟩ := hbox w _ hw.le
    have hre' := abs_le.mp hre
    have him' := abs_le.mp him
    calc ‖riemannZeta w‖ ≤ C * (w.im + 5) := hC w (by linarith) (by linarith) (by linarith)
      _ ≤ C * (t + 6) := mul_le_mul_of_nonneg_left (by linarith) hC0.le
  have hw0 : ‖(1 / 2 + (t : ℂ) * I) - (1 + (t : ℂ) * I)‖ = 1 / 2 := by
    have e : (1 / 2 + (t : ℂ) * I) - (1 + (t : ℂ) * I) = ((-(1 / 2) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp <;> norm_num
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have h3 := three_circles (f := riemannZeta) (c := 1 + (t : ℂ) * I) (R := 7 / 8)
    (r₁ := 1 / 2 - δ) (r₃ := 3 / 4) (a := (t + 1) ^ (ε / 2)) (b := C * (t + 6))
    (by linarith) (by linarith) (by norm_num) hdiff ha hb (w := 1 / 2 + (t : ℂ) * I)
    (by rw [hw0]; linarith) (by rw [hw0]; norm_num)
  rw [hw0] at h3
  set θ := Real.log ((1 / 2) / (1 / 2 - δ)) / Real.log ((3 / 4) / (1 / 2 - δ)) with hθ
  have hθ0 : 0 ≤ θ := by
    apply div_nonneg
    · apply Real.log_nonneg
      rw [le_div_iff₀ (by linarith)]
      linarith
    · apply Real.log_nonneg
      rw [le_div_iff₀ (by linarith)]
      linarith
  have hθε : θ ≤ ε / 2 := le_trans (theta_star_le hδ0 hδ1) hδε
  have hθ1 : θ ≤ 1 := by
    apply div_le_one_of_le₀ _ (Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith))
    exact Real.log_le_log (by apply div_pos <;> linarith) (by
      apply div_le_div_of_nonneg_right (by norm_num) (by linarith))
  have ht1 : 1 ≤ t + 1 := by linarith
  have hA1 : 1 ≤ (t + 1) ^ (ε / 2) := Real.one_le_rpow ht1 (by linarith)
  have hA : ((t + 1) ^ (ε / 2)) ^ (1 - θ) ≤ (t + 1) ^ (ε / 2) := by
    calc ((t + 1) ^ (ε / 2)) ^ (1 - θ) ≤ ((t + 1) ^ (ε / 2)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)
      _ = (t + 1) ^ (ε / 2) := Real.rpow_one _
  have hB : (C * (t + 6)) ^ θ ≤ max 1 (6 * C) * (t + 1) ^ (ε / 2) := by
    have hle : C * (t + 6) ≤ (6 * C) * (t + 1) := by nlinarith
    have h1 : (C * (t + 6)) ^ θ ≤ ((6 * C) * (t + 1)) ^ θ :=
      Real.rpow_le_rpow (by positivity) hle hθ0
    rw [Real.mul_rpow (x := 6 * C) (y := t + 1) (by positivity) (by linarith)] at h1
    have h2 : (6 * C) ^ θ ≤ max 1 (6 * C) := by
      rcases le_or_gt 1 (6 * C) with h6 | h6
      · calc (6 * C) ^ θ ≤ (6 * C) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h6 (by linarith)
          _ = 6 * C := Real.rpow_one _
          _ ≤ max 1 (6 * C) := le_max_right _ _
      · calc (6 * C) ^ θ ≤ 1 := Real.rpow_le_one (by positivity) h6.le hθ0
          _ ≤ max 1 (6 * C) := le_max_left _ _
    have h3' : (t + 1) ^ θ ≤ (t + 1) ^ (ε / 2) := Real.rpow_le_rpow_of_exponent_le ht1 hθε
    calc (C * (t + 6)) ^ θ ≤ (6 * C) ^ θ * (t + 1) ^ θ := h1
      _ ≤ max 1 (6 * C) * (t + 1) ^ (ε / 2) :=
          mul_le_mul h2 h3' (Real.rpow_nonneg (by linarith) _) (by positivity)
  have hfinal : ((t + 1) ^ (ε / 2)) ^ (1 - θ) * (C * (t + 6)) ^ θ ≤
      max 1 (6 * C) * (1 + t) ^ ε := by
    have hsplit : (1 + t) ^ ε = (t + 1) ^ (ε / 2) * (t + 1) ^ (ε / 2) := by
      rw [← Real.rpow_add (by linarith), add_comm 1 t]
      ring_nf
    rw [hsplit]
    calc ((t + 1) ^ (ε / 2)) ^ (1 - θ) * (C * (t + 6)) ^ θ
        ≤ (t + 1) ^ (ε / 2) * (max 1 (6 * C) * (t + 1) ^ (ε / 2)) :=
          mul_le_mul hA hB (Real.rpow_nonneg (by positivity) _) (by linarith)
      _ = max 1 (6 * C) * ((t + 1) ^ (ε / 2) * (t + 1) ^ (ε / 2)) := by ring
  exact le_trans h3 hfinal

 
theorem lindelof_of_RH (hRH : RiemannHypothesis) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ,
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * (1 + |t|) ^ ε := by
  intro ε hε
  obtain ⟨T, C', hT0, hC'0, hbound⟩ := zeta_half_le hRH hε
  have hne : ∀ t : ℝ, (1 / 2 + (t : ℂ) * I) ≠ 1 := by
    intro t h
    have := congrArg Complex.re h
    simp at this
  have hcont : ContinuousOn (fun t : ℝ => ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖) (Icc (-T) T) := by
    intro t _
    apply ContinuousAt.continuousWithinAt
    have hc1 : ContinuousAt (fun x : ℝ => (1 / 2 : ℂ) + (x : ℂ) * I) t := by fun_prop
    have hc2 : ContinuousAt riemannZeta (1 / 2 + (t : ℂ) * I) :=
      (differentiableAt_riemannZeta (hne t)).continuousAt
    exact (ContinuousAt.comp (g := riemannZeta) (f := fun x : ℝ => (1 / 2 : ℂ) + (x : ℂ) * I)
      hc2 hc1).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C' M, fun t => ?_⟩
  have h1 : 1 ≤ (1 + |t|) ^ ε := Real.one_le_rpow (by linarith [abs_nonneg t]) hε.le
  have hsym : ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ = ‖riemannZeta (1 / 2 + ((|t| : ℝ) : ℂ) * I)‖ := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht]
      have e : (1 / 2 + (t : ℂ) * I) = (starRingEnd ℂ) (1 / 2 + ((-t : ℝ) : ℂ) * I) := by
        apply Complex.ext <;> simp
      rw [e, riemannZeta_conj, Complex.norm_conj]
  rcases le_or_gt T |t| with h | h
  · rw [hsym]
    calc ‖riemannZeta (1 / 2 + ((|t| : ℝ) : ℂ) * I)‖ ≤ C' * (1 + |t|) ^ ε := hbound |t| h
      _ ≤ max C' M * (1 + |t|) ^ ε :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  · have ht : t ∈ Icc (-T) T := by
      rw [abs_lt] at h
      exact ⟨h.1.le, h.2.le⟩
    have hMt := hM t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hMt
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) hMt
    calc ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ ≤ M := hMt
      _ ≤ max C' M := le_max_right _ _
      _ = max C' M * 1 := (mul_one _).symm
      _ ≤ max C' M * (1 + |t|) ^ ε :=
          mul_le_mul_of_nonneg_left h1 (le_trans hM0 (le_max_right _ _))

end LindelofRH

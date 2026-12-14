import Mathlib

/-
SPDX-License-Identifier: MIT
Adapted from markprizmic1-source/oeis-conjecture-proofs.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/3c597f5e78ea099d6c3e5ab3c1d7fde87ad4b03d/LindelofRH/ThreeCircles.lean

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
open Complex Metric Set

noncomputable section

namespace LindelofRH

 
theorem three_circles {f : ℂ → ℂ} {c : ℂ} {R r₁ r₃ a b : ℝ} (hr₁ : 0 < r₁) (h13 : r₁ < r₃)
    (h3R : r₃ < R) (hf : DifferentiableOn ℂ f (ball c R))
    (ha : ∀ w, ‖w - c‖ = r₁ → ‖f w‖ ≤ a) (hb : ∀ w, ‖w - c‖ = r₃ → ‖f w‖ ≤ b)
    {w : ℂ} (hw1 : r₁ ≤ ‖w - c‖) (hw3 : ‖w - c‖ ≤ r₃) :
    ‖f w‖ ≤ a ^ (1 - Real.log (‖w - c‖ / r₁) / Real.log (r₃ / r₁)) *
      b ^ (Real.log (‖w - c‖ / r₁) / Real.log (r₃ / r₁)) := by
  set l := Real.log r₁ with hl
  set u := Real.log r₃ with hu
  have hr₃ : 0 < r₃ := by linarith
  have hlu : l < u := Real.log_lt_log hr₁ h13
  set F : ℂ → ℂ := fun z => f (c + Complex.exp z) with hF
  have hnorm : ∀ z : ℂ, ‖(c + Complex.exp z) - c‖ = Real.exp z.re := by
    intro z
    rw [add_sub_cancel_left, Complex.norm_exp]
  have hmaps : ∀ z : ℂ, z.re ≤ u → c + Complex.exp z ∈ ball c R := by
    intro z hz
    rw [mem_ball, dist_eq_norm, hnorm]
    calc Real.exp z.re ≤ Real.exp u := Real.exp_le_exp.mpr hz
      _ = r₃ := Real.exp_log hr₃
      _ < R := h3R
  have hstrip : ∀ z ∈ HadamardThreeLines.verticalClosedStrip l u, l ≤ z.re ∧ z.re ≤ u := by
    intro z hz
    simpa [HadamardThreeLines.verticalClosedStrip] using hz
  have hFdiff : DifferentiableOn ℂ F (HadamardThreeLines.verticalClosedStrip l u) := by
    intro z hz
    have hz' : z.re ≤ u := (hstrip z hz).2
    have h1 : DifferentiableAt ℂ f (c + Complex.exp z) :=
      hf.differentiableAt (isOpen_ball.mem_nhds (hmaps z hz'))
    have h2 : DifferentiableAt ℂ (fun z => c + Complex.exp z) z :=
      (differentiableAt_const c).add Complex.differentiableAt_exp
    exact (h1.comp z h2).differentiableWithinAt
  have hsub : HadamardThreeLines.verticalStrip l u ⊆ HadamardThreeLines.verticalClosedStrip l u := by
    intro z hz
    simp only [HadamardThreeLines.verticalStrip, HadamardThreeLines.verticalClosedStrip,
      mem_preimage, mem_Ioo, mem_Icc] at hz ⊢
    exact ⟨hz.1.le, hz.2.le⟩
  have hclosed : IsClosed (HadamardThreeLines.verticalClosedStrip l u) :=
    isClosed_Icc.preimage Complex.continuous_re
  have hd : DiffContOnCl ℂ F (HadamardThreeLines.verticalStrip l u) :=
    ⟨hFdiff.mono hsub, hFdiff.continuousOn.mono (closure_minimal hsub hclosed)⟩
  have hB : BddAbove ((norm ∘ F) '' HadamardThreeLines.verticalClosedStrip l u) := by
    have hK : IsCompact (closedBall c r₃) := isCompact_closedBall c r₃
    have hcont : ContinuousOn f (closedBall c r₃) :=
      hf.continuousOn.mono (closedBall_subset_ball h3R)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    apply hM
    rw [mem_closedBall, dist_eq_norm, hnorm]
    calc Real.exp z.re ≤ Real.exp u := Real.exp_le_exp.mpr (hstrip z hz).2
      _ = r₃ := Real.exp_log hr₃
  have hA : ∀ z ∈ Complex.re ⁻¹' {l}, ‖F z‖ ≤ a := by
    intro z hz
    simp only [mem_preimage, mem_singleton_iff] at hz
    apply ha
    rw [hnorm, hz, hl, Real.exp_log hr₁]
  have hB' : ∀ z ∈ Complex.re ⁻¹' {u}, ‖F z‖ ≤ b := by
    intro z hz
    simp only [mem_preimage, mem_singleton_iff] at hz
    apply hb
    rw [hnorm, hz, hu, Real.exp_log hr₃]
  have hw0 : w - c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw1
    linarith
  have hwpos : 0 < ‖w - c‖ := norm_pos_iff.mpr hw0
  set z₀ := Complex.log (w - c) with hz₀
  have hz₀re : z₀.re = Real.log ‖w - c‖ := Complex.log_re _
  have hz₀mem : z₀ ∈ HadamardThreeLines.verticalClosedStrip l u := by
    simp only [HadamardThreeLines.verticalClosedStrip, mem_preimage, mem_Icc]
    rw [hz₀re]
    exact ⟨Real.log_le_log hr₁ hw1, Real.log_le_log hwpos hw3⟩
  have key := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' hlu hz₀mem hd hB hA hB'
  have hFz : F z₀ = f w := by
    simp only [hF, hz₀, Complex.exp_log hw0, add_sub_cancel]
  rw [hFz, hz₀re] at key
  have e : (Real.log ‖w - c‖ - l) / (u - l) = Real.log (‖w - c‖ / r₁) / Real.log (r₃ / r₁) := by
    rw [Real.log_div hwpos.ne' hr₁.ne', Real.log_div hr₃.ne' hr₁.ne']
  rw [e] at key
  exact key

 
theorem exists_log_on_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R)) (hne : ∀ z ∈ ball c R, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c R) ∧ (∀ z ∈ ball c R, Complex.exp (g z) = f z) ∧
      g c = Complex.log (f c) := by
  set h : ℂ → ℂ := fun z => deriv f z / f z with hh
  have hfd : DifferentiableOn ℂ (deriv f) (ball c R) := hf.deriv isOpen_ball
  have hhd : DifferentiableOn ℂ h (ball c R) := hfd.div hf hne
  have hex : Complex.IsExactOn h (ball c R) :=
    hhd.isConservativeOn.isExactOn_ball hhd.continuousOn
  obtain ⟨g, hgc, hg⟩ := hex.with_val_at c (Complex.log (f c))
  have hgd : DifferentiableOn ℂ g (ball c R) := fun z hz =>
    (hg z hz).differentiableAt.differentiableWithinAt
  refine ⟨g, hgd, ?_, hgc⟩
  set φ : ℂ → ℂ := fun z => f z * Complex.exp (-g z) with hφ
  have hφd : DifferentiableOn ℂ φ (ball c R) := hf.mul hgd.neg.cexp
  have hφ' : (ball c R).EqOn (deriv φ) 0 := by
    intro z hz
    have hfz : HasDerivAt f (deriv f z) z :=
      (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hgz := hg z hz
    have hd : HasDerivAt φ
        (deriv f z * Complex.exp (-g z) + f z * (Complex.exp (-g z) * (-(h z)))) z :=
      hfz.mul hgz.neg.cexp
    rw [hd.deriv, Pi.zero_apply, hh]
    have hfz0 := hne z hz
    field_simp
    ring
  have hc : c ∈ ball c R := mem_ball_self hR
  intro z hz
  have h1 : φ z = φ c :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected hφd hφ' hz hc
  have hc1 : φ c = 1 := by
    simp only [hφ, hgc]
    rw [Complex.exp_neg, Complex.exp_log (hne c hc)]
    field_simp [hne c hc]
  rw [hc1] at h1
  have hexp : Complex.exp (-g z) * Complex.exp (g z) = 1 := by
    rw [← Complex.exp_add]
    simp
  calc Complex.exp (g z) = (f z * Complex.exp (-g z)) * Complex.exp (g z) := by
        simp only [hφ] at h1
        rw [h1, one_mul]
    _ = f z * (Complex.exp (-g z) * Complex.exp (g z)) := by ring
    _ = f z := by rw [hexp, mul_one]

end LindelofRH

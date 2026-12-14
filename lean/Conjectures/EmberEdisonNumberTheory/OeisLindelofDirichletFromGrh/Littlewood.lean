import Conjectures.EmberEdisonNumberTheory.OeisLindelofThreeCircles.ThreeCircles

/-
SPDX-License-Identifier: MIT
Adapted from markprizmic1-source/oeis-conjecture-proofs.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/d8f3b6f06e7462ff68f4ef4a4bb251174a681e3c/LindelofGRH/Littlewood.lean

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

namespace LindelofGRH

open LindelofRH

 
def Mz : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ))

 
structure Hyp (F : ℂ → ℂ) : Prop where
  diff : ∀ s : ℂ, 1 / 8 < s.re → 1 < s.im → DifferentiableAt ℂ F s
  ne : ∀ s : ℂ, 1 / 2 < s.re → 1 < s.im → F s ≠ 0
  upper : ∀ s : ℂ, 5 / 4 ≤ s.re → 1 < s.im → ‖F s‖ ≤ Mz
  lower : ∀ t : ℝ, 2 ≤ t → 2 - Real.pi ^ 2 / 6 ≤ ‖F (2 + t * I)‖
  crude : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 4 → 2 ≤ s.im → ‖F s‖ ≤ C * (s.im + 5)

variable {F : ℂ → ℂ}

 
lemma F_on_ball (hF : Hyp F) {t : ℝ} (ht : 3 ≤ t) :
    DifferentiableOn ℂ F (ball (2 + t * I) (3 / 2)) ∧
      ∀ z ∈ ball (2 + t * I) (3 / 2), F z ≠ 0 := by
  have hmem : ∀ z ∈ ball (2 + t * I) (3 / 2), 1 / 2 < z.re ∧ 1 < z.im := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hre := Complex.abs_re_le_norm (z - (2 + t * I))
    have him := Complex.abs_im_le_norm (z - (2 + t * I))
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.add_im, Complex.mul_im] at hre him
    norm_num at hre him
    constructor
    · linarith [(abs_lt.mp (lt_of_le_of_lt hre hz)).1]
    · linarith [(abs_lt.mp (lt_of_le_of_lt him hz)).1]
  exact ⟨fun z hz => (hF.diff z (by linarith [(hmem z hz).1]) (hmem z hz).2).differentiableWithinAt,
    fun z hz => hF.ne z (hmem z hz).1 (hmem z hz).2⟩



 
lemma norm_log_le (z : ℂ) : ‖Complex.log z‖ ≤ |Real.log ‖z‖| + Real.pi := by
  calc ‖Complex.log z‖ ≤ |(Complex.log z).re| + |(Complex.log z).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ |Real.log ‖z‖| + Real.pi := by
        rw [Complex.log_re, Complex.log_im]
        gcongr
        exact Complex.abs_arg_le_pi z

 
lemma abs_log_le_of_mem {x m M : ℝ} (hm : 0 < m) (hmx : m ≤ x) (hxM : x ≤ M) :
    |Real.log x| ≤ |Real.log m| + |Real.log M| := by
  have hx : 0 < x := lt_of_lt_of_le hm hmx
  rcases le_or_gt 1 x with h1 | h1
  · have h0 : 0 ≤ Real.log x := Real.log_nonneg h1
    rw [abs_of_nonneg h0]
    have := Real.log_le_log hx hxM
    have := le_abs_self (Real.log M)
    have := abs_nonneg (Real.log m)
    linarith
  · have h0 : Real.log x < 0 := Real.log_neg hx h1
    rw [abs_of_neg h0]
    have := Real.log_le_log hm hmx
    have := neg_le_abs (Real.log m)
    have := abs_nonneg (Real.log M)
    linarith

 
lemma interp_mono {a b θ θ' : ℝ} (ha : 0 < a) (hab : a ≤ b) (hθ : θ ≤ θ') :
    a ^ (1 - θ) * b ^ θ ≤ a ^ (1 - θ') * b ^ θ' := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, Real.rpow_def_of_pos ha,
    Real.rpow_def_of_pos hb, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hl : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  nlinarith

 
lemma sublinear {K θ ε L : ℝ} (hK : 0 < K) (hθ1 : θ < 1) (hε : 0 < ε)
    (hL : (K / ε) ^ (1 / (1 - θ)) ≤ L) : K * L ^ θ ≤ ε * L := by
  have hKε : 0 < K / ε := div_pos hK hε
  have h1θ : 0 < 1 - θ := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le (Real.rpow_pos_of_pos hKε _) hL
  have h1 : K / ε ≤ L ^ (1 - θ) := by
    calc K / ε = ((K / ε) ^ (1 / (1 - θ))) ^ (1 - θ) := by
          rw [← Real.rpow_mul hKε.le, one_div_mul_cancel h1θ.ne', Real.rpow_one]
      _ ≤ L ^ (1 - θ) := Real.rpow_le_rpow (Real.rpow_pos_of_pos hKε _).le hL h1θ.le
  have h2 : L ^ (1 - θ) * L ^ θ = L := by
    rw [← Real.rpow_add hL0, sub_add_cancel, Real.rpow_one]
  have h3 : K ≤ ε * L ^ (1 - θ) := by
    rw [div_le_iff₀ hε] at h1
    linarith
  have hLθ : 0 ≤ L ^ θ := (Real.rpow_pos_of_pos hL0 θ).le
  calc K * L ^ θ ≤ (ε * L ^ (1 - θ)) * L ^ θ := mul_le_mul_of_nonneg_right h3 hLθ
    _ = ε * L := by rw [mul_assoc, h2]


lemma summable_Mz : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ))) := by
  have h := Real.summable_nat_rpow.mpr (show (-(5 / 4 : ℝ)) < -1 by norm_num)
  have h' := (summable_nat_add_iff 1).mpr h
  simpa [Nat.cast_add, Nat.cast_one] using h'

 
lemma m0'_pos : 0 < 2 - Real.pi ^ 2 / 6 := by
  have := Real.pi_lt_d2
  have := Real.pi_pos
  nlinarith

 
lemma norm_log_F_center (hF : Hyp F) {t : ℝ} (ht : 2 ≤ t) :
    ‖Complex.log (F (2 + t * I))‖ ≤
      |Real.log (2 - Real.pi ^ 2 / 6)| + |Real.log Mz| + Real.pi := by
  have hre : (2 + (t : ℂ) * I).re = 2 := by simp
  have him : (2 + (t : ℂ) * I).im = t := by simp
  have hlow := hF.lower t ht
  have hup := hF.upper (2 + t * I) (by rw [hre]; norm_num) (by rw [him]; linarith)
  have h := abs_log_le_of_mem m0'_pos hlow hup
  have := norm_log_le (F (2 + t * I))
  linarith

lemma re_sub_center (z : ℂ) (t : ℝ) : (z - (2 + (t : ℂ) * I)).re = z.re - 2 := by simp

lemma im_sub_center (z : ℂ) (t : ℝ) : (z - (2 + (t : ℂ) * I)).im = z.im - t := by simp

 
lemma mem_ball_center {z : ℂ} {t ρ : ℝ} (hz : z ∈ ball (2 + (t : ℂ) * I) ρ) :
    |z.re - 2| < ρ ∧ |z.im - t| < ρ := by
  rw [mem_ball, dist_eq_norm] at hz
  have hre := Complex.abs_re_le_norm (z - (2 + (t : ℂ) * I))
  have him := Complex.abs_im_le_norm (z - (2 + (t : ℂ) * I))
  rw [re_sub_center] at hre
  rw [im_sub_center] at him
  exact ⟨lt_of_le_of_lt hre hz, lt_of_le_of_lt him hz⟩

 
def B₀ : ℝ := |Real.log (2 - Real.pi ^ 2 / 6)| + |Real.log Mz| + Real.pi

 
def Mi : ℝ := |Real.log Mz| + 1

 
def B₁ : ℝ := 4 * Mi + 5 * B₀

 
def θd (δ : ℝ) : ℝ := Real.log (3 - 2 * δ) / Real.log (3 - δ)

 
def bt (C δ t : ℝ) : ℝ := 12 / δ * (|Real.log (C * (t + 7))| + 1 + B₀)

lemma B₀_nonneg : 0 ≤ B₀ := by
  unfold B₀
  have := Real.pi_pos
  positivity

lemma one_le_Mi : 1 ≤ Mi := by
  unfold Mi
  have := abs_nonneg (Real.log Mz)
  linarith

lemma one_le_B₁ : 1 ≤ B₁ := by
  unfold B₁
  have := one_le_Mi
  have := B₀_nonneg
  linarith

lemma θd_nonneg {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) : 0 ≤ θd δ :=
  div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith))

lemma θd_lt_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) : θd δ < 1 := by
  unfold θd
  rw [div_lt_one (Real.log_pos (by linarith))]
  exact Real.log_lt_log (by linarith) (by linarith)

 
lemma log_F_disc (hF : Hyp F) {t : ℝ} (ht : 10 ≤ t) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (2 + (t : ℂ) * I) (3 / 2)) ∧
      (∀ z ∈ ball (2 + (t : ℂ) * I) (3 / 2), Complex.exp (g z) = F z) ∧
      (∀ z ∈ ball (2 + (t : ℂ) * I) (3 / 2), (g z).re = Real.log ‖F z‖) ∧
      ‖g (2 + (t : ℂ) * I)‖ ≤ B₀ := by
  obtain ⟨hzd, hzne⟩ := F_on_ball hF (t := t) (by linarith)
  obtain ⟨g, hgd, hge, hgc⟩ := exists_log_on_ball (by norm_num) hzd hzne
  refine ⟨g, hgd, hge, fun z hz => ?_, ?_⟩
  · rw [← hge z hz, Complex.norm_exp, Real.log_exp]
  · rw [hgc]
    exact norm_log_F_center hF (by linarith)

 
lemma bc_bound {g : ℂ → ℂ} {c : ℂ} {ρ R M : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) (hM : 0 < M)
    (hgd : DifferentiableOn ℂ g (ball c R)) (hre : ∀ z ∈ ball c ρ, (g z).re ≤ M)
    {r : ℝ} (hr : r < ρ) {z : ℂ} (hz : ‖z - c‖ = r) :
    ‖g z‖ ≤ 2 * M * r / (ρ - r) + ‖g c‖ * (ρ + r) / (ρ - r) := by
  have hfd : DifferentiableOn ℂ (fun y => g (c + y)) (ball (0 : ℂ) ρ) := by
    intro y hy
    have hy' : c + y ∈ ball c R := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      rw [mem_ball, dist_eq_norm, sub_zero] at hy
      linarith
    have h1 : DifferentiableAt ℂ g (c + y) := hgd.differentiableAt (isOpen_ball.mem_nhds hy')
    exact (h1.comp y ((differentiableAt_const c).add differentiableAt_id)).differentiableWithinAt
  have hmap : Set.MapsTo (fun y => g (c + y)) (ball (0 : ℂ) ρ) {w | w.re ≤ M} := by
    intro y hy
    have hy' : c + y ∈ ball c ρ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      rw [mem_ball, dist_eq_norm, sub_zero] at hy
      exact hy
    exact hre _ hy'
  have hz' : z - c ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball, dist_eq_norm, sub_zero, hz]
    exact hr
  have h := Complex.borelCaratheodory hM hfd hmap hρ hz'
  simp only [add_sub_cancel, add_zero] at h
  rw [hz] at h
  exact h

 

lemma log_F_bound (hF : Hyp F) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 4 → 2 ≤ s.im → ‖F s‖ ≤ C * (s.im + 5))
    {w : ℂ} (hw1 : 1 / 2 + δ ≤ w.re) (hw2 : w.re ≤ 3 / 2) (ht : 10 ≤ w.im) :
    ∃ G : ℂ, Complex.exp G = F w ∧
      ‖G‖ ≤ B₁ ^ (1 - θd δ) * (max (bt C δ w.im) B₁) ^ θd δ := by
  obtain ⟨g, hgd, hge, hgre, hgc⟩ := log_F_disc hF ht
  have hzne : ∀ z ∈ ball (2 + (w.im : ℂ) * I) (3 / 2), F z ≠ 0 := by
    intro z hz h0
    have := hge z hz
    rw [h0] at this
    exact Complex.exp_ne_zero _ this
  
  have hin : ∀ y, ‖y - (2 + (w.im : ℂ) * I)‖ = 1 / 2 → ‖g y‖ ≤ B₁ := by
    intro y hy
    have hre : ∀ z ∈ ball (2 + (w.im : ℂ) * I) (3 / 4), (g z).re ≤ Mi := by
      intro z hz
      have hz15 : z ∈ ball (2 + (w.im : ℂ) * I) (3 / 2) := ball_subset_ball (by norm_num) hz
      rw [hgre z hz15]
      have hzre : 5 / 4 ≤ z.re := by
        have := (abs_lt.mp (mem_ball_center hz).1).1
        linarith
      have hzim : 1 < z.im := by
        have := (abs_lt.mp (mem_ball_center hz).2).1
        linarith
      have hpos : 0 < ‖F z‖ := norm_pos_iff.mpr (hzne z hz15)
      calc Real.log ‖F z‖ ≤ Real.log Mz := Real.log_le_log hpos (hF.upper z hzre hzim)
        _ ≤ |Real.log Mz| := le_abs_self _
        _ ≤ Mi := by unfold Mi; linarith
    have h := bc_bound (by norm_num) (by norm_num) (by linarith [one_le_Mi]) hgd hre
      (by norm_num : (1 / 2 : ℝ) < 3 / 4) hy
    have hgc0 := norm_nonneg (g (2 + (w.im : ℂ) * I))
    calc ‖g y‖ ≤ 2 * Mi * (1 / 2) / (3 / 4 - 1 / 2) +
          ‖g (2 + (w.im : ℂ) * I)‖ * (3 / 4 + 1 / 2) / (3 / 4 - 1 / 2) := h
      _ = 4 * Mi + 5 * ‖g (2 + (w.im : ℂ) * I)‖ := by ring
      _ ≤ B₁ := by unfold B₁; linarith
  
  have hMout0 : 0 < |Real.log (C * (w.im + 7))| + 1 := by
    have := abs_nonneg (Real.log (C * (w.im + 7)))
    linarith
  have hout : ∀ y, ‖y - (2 + (w.im : ℂ) * I)‖ = 3 / 2 - δ / 2 → ‖g y‖ ≤ bt C δ w.im := by
    intro y hy
    have hre : ∀ z ∈ ball (2 + (w.im : ℂ) * I) (3 / 2 - δ / 4),
        (g z).re ≤ |Real.log (C * (w.im + 7))| + 1 := by
      intro z hz
      have hz15 : z ∈ ball (2 + (w.im : ℂ) * I) (3 / 2) :=
        ball_subset_ball (by linarith) hz
      rw [hgre z hz15]
      obtain ⟨hzr, hzi⟩ := mem_ball_center hz
      have hzr' := abs_lt.mp hzr
      have hzi' := abs_lt.mp hzi
      have hbound := hC z (by linarith) (by linarith) (by linarith)
      have hpos : 0 < ‖F z‖ := norm_pos_iff.mpr (hzne z hz15)
      have hle : ‖F z‖ ≤ C * (w.im + 7) := by
        calc ‖F z‖ ≤ C * (z.im + 5) := hbound
          _ ≤ C * (w.im + 7) := mul_le_mul_of_nonneg_left (by linarith) hC0.le
      calc Real.log ‖F z‖ ≤ Real.log (C * (w.im + 7)) := Real.log_le_log hpos hle
        _ ≤ |Real.log (C * (w.im + 7))| := le_abs_self _
        _ ≤ |Real.log (C * (w.im + 7))| + 1 := by linarith
    have h := bc_bound (by linarith) (by linarith) hMout0 hgd hre
      (by linarith : 3 / 2 - δ / 2 < 3 / 2 - δ / 4) hy
    have hden : 3 / 2 - δ / 4 - (3 / 2 - δ / 2) = δ / 4 := by ring
    rw [hden] at h
    have hgc0 := norm_nonneg (g (2 + (w.im : ℂ) * I))
    set Mo := |Real.log (C * (w.im + 7))| + 1 with hMo
    set G0 := ‖g (2 + (w.im : ℂ) * I)‖ with hG0
    have e : 2 * Mo * (3 / 2 - δ / 2) / (δ / 4) + G0 * (3 / 2 - δ / 4 + (3 / 2 - δ / 2)) / (δ / 4)
        = (4 / δ) * (2 * Mo * (3 / 2 - δ / 2) + G0 * (3 - 3 * δ / 4)) := by
      field_simp
      ring
    rw [e] at h
    have h1 : 2 * Mo * (3 / 2 - δ / 2) ≤ 2 * Mo * (3 / 2) := by nlinarith
    have h2 : G0 * (3 - 3 * δ / 4) ≤ B₀ * 3 := by
      calc G0 * (3 - 3 * δ / 4) ≤ B₀ * (3 - 3 * δ / 4) :=
            mul_le_mul_of_nonneg_right hgc (by linarith)
        _ ≤ B₀ * 3 := by nlinarith [B₀_nonneg]
    have h3 : (4 / δ) * (2 * Mo * (3 / 2 - δ / 2) + G0 * (3 - 3 * δ / 4)) ≤
        (4 / δ) * (2 * Mo * (3 / 2) + B₀ * 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : (4 / δ) * (2 * Mo * (3 / 2) + B₀ * 3) = bt C δ w.im := by
      unfold bt
      rw [← hMo]
      field_simp
      ring
    linarith
  
  have hwc : ‖w - (2 + (w.im : ℂ) * I)‖ = 2 - w.re := by
    have e : w - (2 + (w.im : ℂ) * I) = ((w.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have h3c := three_circles (f := g) (c := 2 + (w.im : ℂ) * I) (R := 3 / 2) (r₁ := 1 / 2)
    (r₃ := 3 / 2 - δ / 2) (a := B₁) (b := max (bt C δ w.im) B₁) (by norm_num) (by linarith)
    (by linarith) hgd hin (fun y hy => le_trans (hout y hy) (le_max_left _ _))
    (w := w) (by rw [hwc]; linarith) (by rw [hwc]; linarith)
  have hθle : Real.log (‖w - (2 + (w.im : ℂ) * I)‖ / (1 / 2)) /
      Real.log ((3 / 2 - δ / 2) / (1 / 2)) ≤ θd δ := by
    rw [hwc]
    have e1 : (2 - w.re) / (1 / 2) = 4 - 2 * w.re := by ring
    have e2 : (3 / 2 - δ / 2) / (1 / 2) = 3 - δ := by ring
    rw [e1, e2]
    unfold θd
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by linarith))
    exact Real.log_le_log (by linarith) (by linarith)
  have hB₁ := one_le_B₁
  have hmono := interp_mono (a := B₁) (b := max (bt C δ w.im) B₁) (by linarith)
    (le_max_right _ _) hθle
  have hwball : w ∈ ball (2 + (w.im : ℂ) * I) (3 / 2) := by
    rw [mem_ball, dist_eq_norm, hwc]
    linarith
  exact ⟨g w, hge w hwball, le_trans h3c hmono⟩

 

theorem F_le_rpow_right (hF : Hyp F) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 10 ≤ T ∧ ∀ w : ℂ, 1 / 2 + δ ≤ w.re → w.re ≤ 3 / 2 → T ≤ w.im →
      ‖F w‖ ≤ w.im ^ ε := by
  obtain ⟨C, hC0, hC⟩ := hF.crude
  have hθ0 := θd_nonneg hδ0 hδ1
  have hθ1 := θd_lt_one hδ0 hδ1
  have hB₁ := one_le_B₁
  have hB₀ := B₀_nonneg
  have hK₁0 : 0 < 12 / δ * (|Real.log C| + 3 + B₀) := by positivity
  have hA0 : 0 < B₁ * (12 / δ * (|Real.log C| + 3 + B₀)) ^ θd δ := by positivity
  refine ⟨max 10 (Real.exp (max 1 (max ((B₁ * (12 / δ * (|Real.log C| + 3 + B₀)) ^ θd δ / ε) ^
    (1 / (1 - θd δ))) (B₁ / (12 / δ * (|Real.log C| + 3 + B₀)))))), le_max_left _ _, ?_⟩
  intro w hw1 hw2 hwT
  have ht10 : 10 ≤ w.im := le_trans (le_max_left _ _) hwT
  have htpos : 0 < w.im := by linarith
  have hlogt : max 1 (max ((B₁ * (12 / δ * (|Real.log C| + 3 + B₀)) ^ θd δ / ε) ^
      (1 / (1 - θd δ))) (B₁ / (12 / δ * (|Real.log C| + 3 + B₀)))) ≤ Real.log w.im := by
    have h := le_trans (le_max_right _ _) hwT
    rw [← Real.log_exp (max 1 _)]
    exact Real.log_le_log (Real.exp_pos _) h
  have hlogt1 : 1 ≤ Real.log w.im := le_trans (le_max_left _ _) hlogt
  have hlogtA := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogt
  have hlogtB := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogt
  obtain ⟨G, hG, hGle⟩ := log_F_bound hF hδ0 hδ1 hC0 hC hw1 hw2 ht10
  
  have hbt : bt C δ w.im ≤ 12 / δ * (|Real.log C| + 3 + B₀) * Real.log w.im := by
    have hlog_split : Real.log (C * (w.im + 7)) = Real.log C + Real.log (w.im + 7) :=
      Real.log_mul hC0.ne' (by linarith)
    have hlog7 : Real.log (w.im + 7) ≤ 1 + Real.log w.im := by
      calc Real.log (w.im + 7) ≤ Real.log (2 * w.im) := Real.log_le_log (by linarith) (by linarith)
        _ = Real.log 2 + Real.log w.im := Real.log_mul (by norm_num) htpos.ne'
        _ ≤ 1 + Real.log w.im := by
            have := Real.log_two_lt_d9
            linarith
    have hlog7' : 0 ≤ Real.log (w.im + 7) := Real.log_nonneg (by linarith)
    have habs : |Real.log (C * (w.im + 7))| ≤ |Real.log C| + 1 + Real.log w.im := by
      rw [hlog_split]
      calc |Real.log C + Real.log (w.im + 7)| ≤ |Real.log C| + |Real.log (w.im + 7)| :=
            abs_add_le _ _
        _ = |Real.log C| + Real.log (w.im + 7) := by rw [abs_of_nonneg hlog7']
        _ ≤ |Real.log C| + 1 + Real.log w.im := by linarith
    have hsum : |Real.log (C * (w.im + 7))| + 1 + B₀ ≤
        (|Real.log C| + 3 + B₀) * Real.log w.im := by
      have h0 : 0 ≤ |Real.log C| + 2 + B₀ := by positivity
      nlinarith
    unfold bt
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hmax : max (bt C δ w.im) B₁ ≤ 12 / δ * (|Real.log C| + 3 + B₀) * Real.log w.im := by
    apply max_le hbt
    rw [div_le_iff₀ hK₁0] at hlogtB
    linarith
  have hstep : B₁ ^ (1 - θd δ) * (max (bt C δ w.im) B₁) ^ θd δ ≤ ε * Real.log w.im := by
    have h1 : B₁ ^ (1 - θd δ) ≤ B₁ := by
      calc B₁ ^ (1 - θd δ) ≤ B₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB₁ (by linarith)
        _ = B₁ := Real.rpow_one B₁
    have h2 : (max (bt C δ w.im) B₁) ^ θd δ ≤
        (12 / δ * (|Real.log C| + 3 + B₀) * Real.log w.im) ^ θd δ :=
      Real.rpow_le_rpow (le_trans (by linarith) (le_max_right _ _)) hmax hθ0
    have h3 : 0 ≤ (max (bt C δ w.im) B₁) ^ θd δ :=
      Real.rpow_nonneg (le_trans (by linarith) (le_max_right _ _)) _
    have h4 : B₁ * (12 / δ * (|Real.log C| + 3 + B₀) * Real.log w.im) ^ θd δ ≤ ε * Real.log w.im := by
      rw [Real.mul_rpow hK₁0.le (by linarith), ← mul_assoc]
      exact sublinear hA0 hθ1 hε hlogtA
    calc B₁ ^ (1 - θd δ) * (max (bt C δ w.im) B₁) ^ θd δ ≤ B₁ * (max (bt C δ w.im) B₁) ^ θd δ :=
          mul_le_mul_of_nonneg_right h1 h3
      _ ≤ B₁ * (12 / δ * (|Real.log C| + 3 + B₀) * Real.log w.im) ^ θd δ :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ ≤ ε * Real.log w.im := h4
  rw [← hG, Complex.norm_exp, Real.rpow_def_of_pos htpos]
  apply Real.exp_le_exp.mpr
  calc G.re ≤ ‖G‖ := Complex.re_le_norm _
    _ ≤ ε * Real.log w.im := le_trans hGle hstep
    _ = Real.log w.im * ε := by ring



 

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

 

theorem F_half_le (hF : Hyp F) {ε : ℝ} (hε : 0 < ε) :
    ∃ T C' : ℝ, 0 ≤ T ∧ 0 ≤ C' ∧ ∀ t : ℝ, T ≤ t →
      ‖F (1 / 2 + t * I)‖ ≤ C' * (1 + t) ^ ε := by
  obtain ⟨C, hC0, hC⟩ := hF.crude
  have hl32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  set δ := min (1 / 4) (ε * Real.log (3 / 2) / 8) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδε : 4 * δ / Real.log (3 / 2) ≤ ε / 2 := by
    rw [div_le_iff₀ hl32]
    have := min_le_right (1 / 4 : ℝ) (ε * Real.log (3 / 2) / 8)
    linarith
  obtain ⟨T, hT10, hT⟩ := F_le_rpow_right hF hδ0 hδ1 (ε := ε / 2) (by linarith)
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
  have hdiff : DifferentiableOn ℂ F (ball (1 + (t : ℂ) * I) (7 / 8)) := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have hre := Complex.abs_re_le_norm (w - (1 + (t : ℂ) * I))
    have him := Complex.abs_im_le_norm (w - (1 + (t : ℂ) * I))
    rw [hcre] at hre
    rw [hcim] at him
    have hre' := abs_lt.mp (lt_of_le_of_lt hre hw)
    have him' := abs_lt.mp (lt_of_le_of_lt him hw)
    exact (hF.diff w (by linarith) (by linarith)).differentiableWithinAt
  have ha : ∀ w : ℂ, ‖w - (1 + (t : ℂ) * I)‖ = 1 / 2 - δ →
      ‖F w‖ ≤ (t + 1) ^ (ε / 2) := by
    intro w hw
    obtain ⟨hre, him⟩ := hbox w _ hw.le
    have hre' := abs_le.mp hre
    have him' := abs_le.mp him
    have hw1 : 1 / 2 + δ ≤ w.re := by linarith
    have hw2 : w.re ≤ 3 / 2 := by linarith
    have hw3 : T ≤ w.im := by linarith
    calc ‖F w‖ ≤ w.im ^ (ε / 2) := hT w hw1 hw2 hw3
      _ ≤ (t + 1) ^ (ε / 2) := Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have hb : ∀ w : ℂ, ‖w - (1 + (t : ℂ) * I)‖ = 3 / 4 → ‖F w‖ ≤ C * (t + 6) := by
    intro w hw
    obtain ⟨hre, him⟩ := hbox w _ hw.le
    have hre' := abs_le.mp hre
    have him' := abs_le.mp him
    calc ‖F w‖ ≤ C * (w.im + 5) := hC w (by linarith) (by linarith) (by linarith)
      _ ≤ C * (t + 6) := mul_le_mul_of_nonneg_left (by linarith) hC0.le
  have hw0 : ‖(1 / 2 + (t : ℂ) * I) - (1 + (t : ℂ) * I)‖ = 1 / 2 := by
    have e : (1 / 2 + (t : ℂ) * I) - (1 + (t : ℂ) * I) = ((-(1 / 2) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp <;> norm_num
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have h3 := three_circles (f := F) (c := 1 + (t : ℂ) * I) (R := 7 / 8)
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


end LindelofGRH

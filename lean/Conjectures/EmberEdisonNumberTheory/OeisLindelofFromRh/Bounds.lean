import Conjectures.EmberEdisonNumberTheory.OeisLindelofZetaStripBound.Crude
import Conjectures.EmberEdisonNumberTheory.OeisLindelofThreeCircles.ThreeCircles

/-
SPDX-License-Identifier: MIT
Adapted from markprizmic1-source/oeis-conjecture-proofs.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/3c597f5e78ea099d6c3e5ab3c1d7fde87ad4b03d/LindelofRH/Bounds.lean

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

 
def Mz : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ))

lemma summable_Mz : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ))) := by
  have h := Real.summable_nat_rpow.mpr (show (-(5 / 4 : ℝ)) < -1 by norm_num)
  have h' := (summable_nat_add_iff 1).mpr h
  simpa [Nat.cast_add, Nat.cast_one] using h'

 
lemma zeta_norm_le_Mz {s : ℂ} (hs : 5 / 4 ≤ s.re) : ‖riemannZeta s‖ ≤ Mz := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by linarith)]
  have hterm : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ ≤ ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ)) := by
    intro n
    have hn : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hn, norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
    push_cast
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [one_div, ← Real.rpow_neg hpos.le]
    apply Real.rpow_le_rpow_of_exponent_le
    · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · linarith
  have hs' : Summable (fun n : ℕ => ‖1 / ((n : ℂ) + 1) ^ s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm summable_Mz
  calc ‖∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s‖ ≤ ∑' n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ :=
        norm_tsum_le_tsum_norm hs'
    _ ≤ Mz := hs'.tsum_le_tsum hterm summable_Mz

 
lemma zeta_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  intro h0
  have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    rw [this] at hs
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have := hRH s h0 htriv hs1
  linarith

 

lemma zeta_on_ball (hRH : RiemannHypothesis) {t : ℝ} (ht : 2 ≤ t) :
    DifferentiableOn ℂ riemannZeta (ball (2 + t * I) (3 / 2)) ∧
      ∀ z ∈ ball (2 + t * I) (3 / 2), riemannZeta z ≠ 0 := by
  have hmem : ∀ z ∈ ball (2 + t * I) (3 / 2), 1 / 2 < z.re ∧ 1 / 2 < z.im := by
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
  have hne1 : ∀ z ∈ ball (2 + t * I) (3 / 2), z ≠ 1 := by
    intro z hz h1
    have := (hmem z hz).2
    rw [h1] at this
    simp at this
    linarith
  refine ⟨fun z hz => (differentiableAt_riemannZeta (hne1 z hz)).differentiableWithinAt,
    fun z hz => zeta_ne_zero_of_RH hRH (hmem z hz).1 (hne1 z hz)⟩

 
lemma m0'_pos : 0 < 2 - Real.pi ^ 2 / 6 := by
  have := Real.pi_lt_d2
  have := Real.pi_pos
  nlinarith

 
lemma norm_log_zeta_center (t : ℝ) :
    ‖Complex.log (riemannZeta (2 + t * I))‖ ≤
      |Real.log (2 - Real.pi ^ 2 / 6)| + |Real.log Mz| + Real.pi := by
  have hre : (2 + (t : ℂ) * I).re = 2 := by simp
  have hlow := norm_zeta_ge hre
  have hup := zeta_norm_le_Mz (s := 2 + t * I) (by rw [hre]; norm_num)
  have h := abs_log_le_of_mem m0'_pos hlow hup
  have := norm_log_le (riemannZeta (2 + t * I))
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

 
lemma log_zeta_disc (hRH : RiemannHypothesis) {t : ℝ} (ht : 10 ≤ t) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (2 + (t : ℂ) * I) (3 / 2)) ∧
      (∀ z ∈ ball (2 + (t : ℂ) * I) (3 / 2), Complex.exp (g z) = riemannZeta z) ∧
      (∀ z ∈ ball (2 + (t : ℂ) * I) (3 / 2), (g z).re = Real.log ‖riemannZeta z‖) ∧
      ‖g (2 + (t : ℂ) * I)‖ ≤ B₀ := by
  obtain ⟨hzd, hzne⟩ := zeta_on_ball hRH (t := t) (by linarith)
  obtain ⟨g, hgd, hge, hgc⟩ := exists_log_on_ball (by norm_num) hzd hzne
  refine ⟨g, hgd, hge, fun z hz => ?_, ?_⟩
  · rw [← hge z hz, Complex.norm_exp, Real.log_exp]
  · rw [hgc]
    exact norm_log_zeta_center t

 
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

 

lemma log_zeta_bound (hRH : RiemannHypothesis) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 4 → 2 ≤ s.im → ‖riemannZeta s‖ ≤ C * (s.im + 5))
    {w : ℂ} (hw1 : 1 / 2 + δ ≤ w.re) (hw2 : w.re ≤ 3 / 2) (ht : 10 ≤ w.im) :
    ∃ G : ℂ, Complex.exp G = riemannZeta w ∧
      ‖G‖ ≤ B₁ ^ (1 - θd δ) * (max (bt C δ w.im) B₁) ^ θd δ := by
  obtain ⟨g, hgd, hge, hgre, hgc⟩ := log_zeta_disc hRH ht
  have hzne : ∀ z ∈ ball (2 + (w.im : ℂ) * I) (3 / 2), riemannZeta z ≠ 0 := by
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
      have hpos : 0 < ‖riemannZeta z‖ := norm_pos_iff.mpr (hzne z hz15)
      calc Real.log ‖riemannZeta z‖ ≤ Real.log Mz := Real.log_le_log hpos (zeta_norm_le_Mz hzre)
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
      have hpos : 0 < ‖riemannZeta z‖ := norm_pos_iff.mpr (hzne z hz15)
      have hle : ‖riemannZeta z‖ ≤ C * (w.im + 7) := by
        calc ‖riemannZeta z‖ ≤ C * (z.im + 5) := hbound
          _ ≤ C * (w.im + 7) := mul_le_mul_of_nonneg_left (by linarith) hC0.le
      calc Real.log ‖riemannZeta z‖ ≤ Real.log (C * (w.im + 7)) := Real.log_le_log hpos hle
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

 

theorem zeta_le_rpow_right (hRH : RiemannHypothesis) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 10 ≤ T ∧ ∀ w : ℂ, 1 / 2 + δ ≤ w.re → w.re ≤ 3 / 2 → T ≤ w.im →
      ‖riemannZeta w‖ ≤ w.im ^ ε := by
  obtain ⟨C, hC0, hC⟩ := zeta_crude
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
  obtain ⟨G, hG, hGle⟩ := log_zeta_bound hRH hδ0 hδ1 hC0 hC hw1 hw2 ht10
  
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

end LindelofRH

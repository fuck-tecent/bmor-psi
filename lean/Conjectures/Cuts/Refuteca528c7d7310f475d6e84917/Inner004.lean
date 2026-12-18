import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Inner001
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Inner003
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-
SPDX-License-Identifier: Apache-2.0
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0, including ports of razeghi71/SingmasterBounds (6bbbb938, Copyright 2026
Mohammad Razeghi, Apache-2.0) and AlexKontorovich/PrimeNumberTheoremAnd (471f10c8,
Apache-2.0). Changes: packed and adapted for v4.36.0 and static guard compliance.
Prime Number Theorem and More by Alex Kontorovich, Terence Tao and contributors.
Original formalization and exposition include contributions by GPT-6.3 Astra.
The analytic estimate now uses the Lixiang Bombieri-Vinogradov project.
-/

section

namespace Singmaster

open Real

noncomputable def sawPartial (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, Real.sin (2 * π * n * t) / (π * n)

theorem dirichlet_kernel (N : ℕ) {θ : ℝ} (h : Real.sin θ ≠ 0) :
    1 + 2 * ∑ n ∈ Finset.Icc 1 N, Real.cos (2 * n * θ) =
      Real.sin ((2 * N + 1) * θ) / Real.sin θ := by
  induction N with
  | zero => simp [div_self h]
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ← add_assoc, ih]
    have h1 : (2 * ((N + 1 : ℕ) : ℝ) + 1) * θ = 2 * ((N + 1 : ℕ) : ℝ) * θ + θ := by ring
    have h2 : (2 * (N : ℝ) + 1) * θ = 2 * ((N + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    field_simp
    ring

theorem hasDerivAt_sawPartial (N : ℕ) (t : ℝ) :
    HasDerivAt (sawPartial N) (2 * ∑ n ∈ Finset.Icc 1 N, Real.cos (2 * π * n * t)) t := by
  have h : ∀ n ∈ Finset.Icc 1 N, HasDerivAt (fun t : ℝ => Real.sin (2 * π * n * t) / (π * n))
      (2 * Real.cos (2 * π * n * t)) t := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have := (Finset.mem_Icc.1 hn).1
      positivity
    have h1 : HasDerivAt (fun t : ℝ => 2 * π * n * t) (2 * π * n) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π * n)
    have h2 := (h1.sin).div_const (π * n)
    convert h2 using 1
    field_simp
  have := HasDerivAt.fun_sum h
  rw [← Finset.mul_sum] at this
  exact this

theorem hasDerivAt_saw_g (N : ℕ) {t : ℝ} (ht : Real.sin (π * t) ≠ 0) :
    HasDerivAt (fun t : ℝ => 1 / 2 - t - sawPartial N t)
      (-(Real.sin ((2 * N + 1) * π * t) / Real.sin (π * t))) t := by
  have h := ((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).sub (hasDerivAt_sawPartial N t)
  convert h using 1
  · rfl
  · have := dirichlet_kernel N ht
    have e : ∀ n : ℕ, 2 * π * n * t = 2 * n * (π * t) := fun n => by ring
    simp_rw [e]
    rw [show (2 * (N : ℝ) + 1) * π * t = (2 * N + 1) * (π * t) by ring, ← this]
    ring

noncomputable def sawF (N : ℕ) (c t : ℝ) : ℝ :=
  1 / 2 - t - sawPartial N t -
    (Real.cos ((2 * N + 1) * π * t) + c) / ((2 * N + 1) * π * Real.sin (π * t))

theorem hasDerivAt_sawF (N : ℕ) (c : ℝ) {t : ℝ} (ht : Real.sin (π * t) ≠ 0) :
    HasDerivAt (sawF N c) (π * Real.cos (π * t) * (Real.cos ((2 * N + 1) * π * t) + c) /
        ((2 * N + 1) * π * Real.sin (π * t) ^ 2)) t := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have ha : (2 * (N : ℝ) + 1) * π ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => (2 * (N : ℝ) + 1) * π * t) ((2 * (N : ℝ) + 1) * π) t := by
    simpa using (hasDerivAt_id t).const_mul ((2 * (N : ℝ) + 1) * π)
  have hc := h1.cos.add_const c
  have h2 : HasDerivAt (fun t : ℝ => (2 * (N : ℝ) + 1) * π * Real.sin (π * t))
      ((2 * (N : ℝ) + 1) * π * (Real.cos (π * t) * π)) t := by
    have := ((hasDerivAt_id t).const_mul π).sin.const_mul ((2 * (N : ℝ) + 1) * π)
    simpa using this
  have hq := hc.div h2 (mul_ne_zero ha ht)
  have h := (hasDerivAt_saw_g N ht).sub hq
  refine h.congr_deriv ?_
  field_simp
  ring

theorem sawF_half (N : ℕ) (c : ℝ) : sawF N c (1 / 2) = -c / ((2 * N + 1) * π) := by
  have h0 : sawPartial N (1 / 2) = 0 := by
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [show 2 * π * (n : ℝ) * (1 / 2) = n * π by ring, Real.sin_nat_mul_pi, zero_div]
  have hc : Real.cos ((2 * N + 1) * π * (1 / 2)) = 0 := by
    rw [show (2 * (N : ℝ) + 1) * π * (1 / 2) = N * π + π / 2 by ring, Real.cos_add_pi_div_two,
      Real.sin_nat_mul_pi, neg_zero]
  have : Real.sin (π * (1 / 2)) = 1 := by
    rw [show π * (1 / 2) = π / 2 by ring, Real.sin_pi_div_two]
  rw [sawF, h0, hc, this]
  ring

theorem sawF_antitoneOn (N : ℕ) {c : ℝ} (hc : c ≤ -1) :
    AntitoneOn (sawF N c) (Set.Ioc 0 (1 / 2)) := by
  have hπ : 0 < π := Real.pi_pos
  have hs : ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) (1 / 2) → 0 < Real.sin (π * t) := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi (by have := ht.1; positivity) (by nlinarith [ht.2])
  refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 (1 / 2)) ?_ ?_ ?_
  · exact fun t ht => (hasDerivAt_sawF N c (hs t ht).ne').continuousAt.continuousWithinAt
  · rw [interior_Ioc]
    exact fun t ht => (hasDerivAt_sawF N c
      (hs t ⟨ht.1, ht.2.le⟩).ne').differentiableAt.differentiableWithinAt
  · rw [interior_Ioc]
    intro t ht
    rw [(hasDerivAt_sawF N c (hs t ⟨ht.1, ht.2.le⟩).ne').deriv]
    have h1 : 0 ≤ Real.cos (π * t) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [ht.1]) (by nlinarith [ht.2])
    have h2 := Real.cos_le_one ((2 * N + 1) * π * t)
    have h3 := hs t ⟨ht.1, ht.2.le⟩
    apply div_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    · positivity

theorem sawF_monotoneOn (N : ℕ) {c : ℝ} (hc : 1 ≤ c) :
    MonotoneOn (sawF N c) (Set.Ioc 0 (1 / 2)) := by
  have hπ : 0 < π := Real.pi_pos
  have hs : ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) (1 / 2) → 0 < Real.sin (π * t) := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi (by have := ht.1; positivity) (by nlinarith [ht.2])
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / 2)) ?_ ?_ ?_
  · exact fun t ht => (hasDerivAt_sawF N c (hs t ht).ne').continuousAt.continuousWithinAt
  · rw [interior_Ioc]
    exact fun t ht => (hasDerivAt_sawF N c
      (hs t ⟨ht.1, ht.2.le⟩).ne').differentiableAt.differentiableWithinAt
  · rw [interior_Ioc]
    intro t ht
    rw [(hasDerivAt_sawF N c (hs t ⟨ht.1, ht.2.le⟩).ne').deriv]
    have h1 : 0 ≤ Real.cos (π * t) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [ht.1]) (by nlinarith [ht.2])
    have h2 := Real.neg_one_le_cos ((2 * N + 1) * π * t)
    have h3 := hs t ⟨ht.1, ht.2.le⟩
    apply div_nonneg
    · exact mul_nonneg (by positivity) (by linarith)
    · positivity

theorem abs_saw_g_le (N : ℕ) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
    |1 / 2 - u - sawPartial N u| ≤ 2 / ((2 * N + 1) * π * Real.sin (π * u)) := by
  have hπ : 0 < π := Real.pi_pos
  have ha : 0 < (2 * (N : ℝ) + 1) * π := by positivity
  have hs : 0 < Real.sin (π * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hmem : u ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hu0, hu1⟩
  have hmem' : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have h1 := sawF_antitoneOn N (c := -1) le_rfl hmem hmem' hu1
  have h2 := sawF_monotoneOn N (c := 1) le_rfl hmem hmem' hu1
  rw [sawF_half] at h1 h2
  unfold sawF at h1 h2
  have hpos : 0 < (2 * (N : ℝ) + 1) * π * Real.sin (π * u) := mul_pos ha hs
  have hcos1 := Real.cos_le_one ((2 * N + 1) * π * u)
  have hcos2 := Real.neg_one_le_cos ((2 * N + 1) * π * u)
  have e1 : (Real.cos ((2 * N + 1) * π * u) + 1) / ((2 * N + 1) * π * Real.sin (π * u)) ≤
      2 / ((2 * N + 1) * π * Real.sin (π * u)) :=
    div_le_div_of_nonneg_right (by linarith) hpos.le
  have e2 : -(2 / ((2 * N + 1) * π * Real.sin (π * u))) ≤
      (Real.cos ((2 * N + 1) * π * u) + -1) / ((2 * N + 1) * π * Real.sin (π * u)) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) hpos.le
  have e3 : 0 < 1 / ((2 * (N : ℝ) + 1) * π) := by positivity
  rw [abs_le]
  constructor
  · have : -(-1 : ℝ) / ((2 * N + 1) * π) = 1 / ((2 * N + 1) * π) := by ring
    linarith
  · have : -(1 : ℝ) / ((2 * N + 1) * π) = -(1 / ((2 * N + 1) * π)) := by ring
    linarith

theorem abs_sawPartial_le (N : ℕ) {u : ℝ} (hu : 0 ≤ u) : |sawPartial N u| ≤ N * (2 * u) := by
  have hπ : 0 < π := Real.pi_pos
  calc |sawPartial N u| ≤ ∑ n ∈ Finset.Icc 1 N, |Real.sin (2 * π * n * u) / (π * n)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, 2 * u := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
        have hpn : 0 < π * n := by positivity
        rw [abs_div, abs_of_pos hpn, div_le_iff₀ hpn]
        have := Real.abs_sin_le_abs (x := 2 * π * n * u)
        rw [abs_of_nonneg (show 0 ≤ 2 * π * n * u by positivity)] at this
        nlinarith
    _ = N * (2 * u) := by simp

theorem abs_saw_g_le_six (N : ℕ) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
    |1 / 2 - u - sawPartial N u| ≤ 6 / (1 + N * u) := by
  have hπ : 0 < π := Real.pi_pos
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNu : 0 ≤ (N : ℝ) * u := by positivity
  by_cases h : (N : ℝ) * u < 1
  · have h1 := abs_sawPartial_le N hu0.le
    have h2 : |1 / 2 - u - sawPartial N u| ≤ |1 / 2 - u| + |sawPartial N u| := abs_sub _ _
    have h3 : |1 / 2 - u| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · replace h := not_lt.1 h
    refine (abs_saw_g_le N hu0 hu1).trans ?_
    have hs : 2 * u ≤ Real.sin (π * u) := by
      have := Real.mul_le_sin (x := π * u) (by positivity) (by nlinarith)
      have e : 2 / π * (π * u) = 2 * u := by field_simp
      linarith
    have ha : (0 : ℝ) < (2 * N + 1) * π := by positivity
    have h4 : (2 * (N : ℝ) + 1) * π * (2 * u) ≤ (2 * N + 1) * π * Real.sin (π * u) :=
      mul_le_mul_of_nonneg_left hs ha.le
    have h5 : 12 * ((N : ℝ) * u) ≤ (2 * (N : ℝ) + 1) * π * (2 * u) := by
      nlinarith [mul_nonneg hNu (sub_nonneg.2 Real.pi_gt_three.le)]
    have hpos : 0 < (2 * (N : ℝ) + 1) * π * Real.sin (π * u) :=
      mul_pos ha (lt_of_lt_of_le (by positivity) hs)
    rw [div_le_div_iff₀ hpos (by positivity)]
    nlinarith

theorem sawPartial_add_int (N : ℕ) (y : ℝ) (r : ℤ) : sawPartial N (y + r) = sawPartial N y := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [show 2 * π * (n : ℝ) * (y + r) = 2 * π * n * y + ((n * r : ℤ) : ℝ) * (2 * π) by
    push_cast; ring, Real.sin_add_int_mul_two_pi]

theorem sawPartial_neg (N : ℕ) (y : ℝ) : sawPartial N (-y) = -sawPartial N y := by
  rw [sawPartial, sawPartial, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_neg, Real.sin_neg, neg_div]

theorem sawPartial_zero (N : ℕ) : sawPartial N 0 = 0 := by simp [sawPartial]

theorem abs_sawtooth_sub_sawPartial_le (N : ℕ) (x : ℝ) :
    |(1 / 2 - Int.fract x) - sawPartial N x| ≤ 6 / (1 + N * |x - round x|) := by
  have hyb : |x - round x| ≤ 1 / 2 := abs_sub_round x
  obtain ⟨hyl, hyu⟩ := abs_le.1 hyb
  have hS : sawPartial N x = sawPartial N (x - round x) := by
    have := sawPartial_add_int N (x - round x) (round x)
    rwa [sub_add_cancel] at this
  rw [hS]
  rcases le_or_gt 0 (x - round x) with h0 | h0
  · have hf : Int.fract x = x - round x :=
      Int.fract_eq_iff.2 ⟨h0, by linarith, round x, by ring⟩
    rw [hf, abs_of_nonneg h0]
    rcases h0.eq_or_lt with h | h
    · rw [← h, sawPartial_zero]
      norm_num
    · exact abs_saw_g_le_six N h hyu
  · have hf : Int.fract x = x - round x + 1 :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, round x - 1, by push_cast; ring⟩
    rw [hf, abs_of_neg h0]
    have : (1 / 2 - (x - round x + 1)) - sawPartial N (x - round x) =
        -(1 / 2 - -(x - round x) - sawPartial N (-(x - round x))) := by
      rw [sawPartial_neg]; ring
    rw [this, abs_neg]
    exact abs_saw_g_le_six N (neg_pos.2 h0) (by linarith)

theorem sum_exp_div_eq_sum_sin (x : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (Complex.exp (2 * π * Complex.I * n * x) -
        Complex.exp (-(2 * π * Complex.I * n * x))) / (2 * π * Complex.I * n) =
      ((∑ n ∈ Finset.Icc 1 N, Real.sin (2 * π * n * x) / (π * n) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : (n : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.1 hn).1
    exact_mod_cast (by omega : n ≠ 0)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  have h := Complex.two_sin (2 * π * n * x : ℂ)
  have e1 : (2 * π * Complex.I * n * x : ℂ) = (2 * π * n * x) * Complex.I := by ring
  rw [e1]
  rw [neg_mul] at h
  rw [div_eq_div_iff (by simp [hπ, hn0, Complex.I_ne_zero]) (mul_ne_zero hπ hn0)]
  linear_combination (-(π : ℂ) * Complex.I * n) * h +
    ((π : ℂ) * n * (Complex.exp (2 * π * n * x * Complex.I) -
      Complex.exp (-(2 * π * n * x * Complex.I)))) * Complex.I_sq

end Singmaster

end

section

namespace Singmaster

open scoped Real

noncomputable def avgC (W : Finset ℕ) (f : ℕ → ℂ) : ℂ := (W.card : ℂ)⁻¹ * ∑ p ∈ W, f p

noncomputable def saw (x : ℝ) : ℝ := 1 / 2 - Int.fract x

def freqs (N0 : ℕ) : Finset ℤ := (Finset.Icc (-(N0 : ℤ)) N0).erase 0

noncomputable def distInd (R : ℕ) (x : ℝ) : ℝ := if |x - round x| ≤ 1 / (6 * R) then 1 else 0

private theorem avgC_add (W : Finset ℕ) (f g : ℕ → ℂ) :
    avgC W (fun p => f p + g p) = avgC W f + avgC W g := by
  simp [avgC, Finset.sum_add_distrib, mul_add]

private theorem avgC_mul_left (W : Finset ℕ) (c : ℂ) (f : ℕ → ℂ) :
    avgC W (fun p => c * f p) = c * avgC W f := by
  simp only [avgC, ← Finset.mul_sum]; ring

private theorem avgC_sum {ι : Type*} (W : Finset ℕ) (s : Finset ι) (f : ι → ℕ → ℂ) :
    avgC W (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, avgC W (f i) := by
  simp only [avgC]
  rw [← Finset.mul_sum, Finset.sum_comm]

private theorem fourier_norm_avgC_le (W : Finset ℕ) (f : ℕ → ℂ) (g : ℕ → ℝ)
    (h : ∀ p ∈ W, ‖f p‖ ≤ g p) : ‖avgC W f‖ ≤ (W.card : ℝ)⁻¹ * ∑ p ∈ W, g p := by
  rw [avgC, norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum h)) (by positivity)

private theorem avg_const (W : Finset ℕ) (hW : W.Nonempty) (c : ℝ) :
    (W.card : ℝ)⁻¹ * ∑ _p ∈ W, c = c := by
  have : (W.card : ℝ) ≠ 0 := by exact_mod_cast hW.card_pos.ne'
  simp [Finset.sum_const]
  field_simp

private theorem avgC_re (W : Finset ℕ) (f : ℕ → ℂ) :
    (avgC W f).re = (W.card : ℝ)⁻¹ * ∑ p ∈ W, (f p).re := by
  rw [avgC, show ((W.card : ℂ)⁻¹) = (((W.card : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_sum]

noncomputable def sawCoef (k : ℤ) : ℂ := 1 / (2 * π * Complex.I * k)

noncomputable def sawC (N0 : ℕ) (x : ℝ) : ℂ := ∑ k ∈ freqs N0, sawCoef k * eC (k * x)

private theorem sum_freqs (N : ℕ) (f : ℤ → ℂ) :
    ∑ k ∈ freqs N, f k = ∑ n ∈ Finset.Icc 1 N, (f n + f (-n)) := by
  induction N with
  | zero => simp [freqs]
  | succ N ih =>
    have h : freqs (N + 1) = insert ((N + 1 : ℕ) : ℤ) (insert (-((N + 1 : ℕ) : ℤ)) (freqs N)) := by
      ext k
      simp only [freqs, Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]
      push_cast
      omega
    have h1 : ((N + 1 : ℕ) : ℤ) ∉ insert (-((N + 1 : ℕ) : ℤ)) (freqs N) := by
      simp only [freqs, Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]
      push_cast
      omega
    have h2 : -((N + 1 : ℕ) : ℤ) ∉ freqs N := by
      simp only [freqs, Finset.mem_erase, Finset.mem_Icc]
      push_cast
      omega
    rw [h, Finset.sum_insert h1, Finset.sum_insert h2, ih, Finset.sum_Icc_succ_top (by omega)]
    ring

private theorem sawC_eq (N : ℕ) (x : ℝ) : sawC N x = ((sawPartial N x : ℝ) : ℂ) := by
  rw [sawC, sum_freqs, sawPartial, ← sum_exp_div_eq_sum_sin]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : (n : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.1 hn).1
    exact_mod_cast (by omega : n ≠ 0)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [sawCoef, eC]
  push_cast
  have e1 : (2 * π * Complex.I * (-(n : ℂ) * x) : ℂ) = -(2 * π * Complex.I * n * x) := by ring
  have e2 : (2 * π * Complex.I * ((n : ℂ) * x) : ℂ) = 2 * π * Complex.I * n * x := by ring
  rw [e1, e2]
  field_simp
  ring

private theorem norm_saw_sub_sawC_le (N : ℕ) (x : ℝ) :
    ‖((saw x : ℝ) : ℂ) - sawC N x‖ ≤ 6 / (1 + N * |x - round x|) := by
  rw [sawC_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_sawtooth_sub_sawPartial_le N x

private theorem norm_saw_sub_sawC_le_six (N : ℕ) (x : ℝ) :
    ‖((saw x : ℝ) : ℂ) - sawC N x‖ ≤ 6 := by
  refine (norm_saw_sub_sawC_le N x).trans ?_
  have : (0 : ℝ) ≤ N * |x - round x| := by positivity
  exact div_le_self (by norm_num) (by linarith)

private theorem norm_saw_sub_sawC_le_w (R : ℕ) (hR : 1 ≤ R) (x : ℝ) :
    ‖((saw x : ℝ) : ℂ) - sawC (36 * R ^ 2) x‖ ≤ 6 * (distInd R x + 1 / (6 * R)) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRpos : (0 : ℝ) < R := by linarith
  refine (norm_saw_sub_sawC_le (36 * R ^ 2) x).trans ?_
  unfold distInd
  split_ifs with hd
  · have h6 : (0 : ℝ) ≤ ((36 * R ^ 2 : ℕ) : ℝ) * |x - round x| := by positivity
    have : 6 / (1 + ((36 * R ^ 2 : ℕ) : ℝ) * |x - round x|) ≤ 6 :=
      div_le_self (by norm_num) (by linarith)
    have : (0 : ℝ) ≤ 1 / (6 * R) := by positivity
    linarith
  · replace hd := not_le.1 hd
    have h1 : 6 * (R : ℝ) ≤ 1 + ((36 * R ^ 2 : ℕ) : ℝ) * |x - round x| := by
      have h2 : 1 < 6 * (R : ℝ) * |x - round x| := by
        rw [div_lt_iff₀ (by positivity)] at hd
        linarith
      push_cast
      nlinarith
    calc 6 / (1 + ((36 * R ^ 2 : ℕ) : ℝ) * |x - round x|) ≤ 6 / (6 * R) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
      _ = 6 * (0 + 1 / (6 * R)) := by ring

private noncomputable def fejerT (R : ℕ) (z : ℝ) : ℂ :=
  ∑ k ∈ Finset.range R, ∑ l ∈ Finset.range R, eC ((((k : ℤ) - (l : ℤ) : ℤ) : ℝ) * z)

private theorem fejerT_eq (R : ℕ) (z : ℝ) :
    fejerT R z = ((‖∑ k ∈ Finset.range R, eC (k * z)‖ ^ 2 : ℝ) : ℂ) := by
  have h := Complex.mul_conj' (∑ k ∈ Finset.range R, eC (k * z))
  rw [Complex.ofReal_pow, ← h, map_sum, Finset.sum_mul_sum, fejerT]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← eC_sub]
  congr 1
  push_cast
  ring

private theorem re_D_ge (R : ℕ) (hR : 1 ≤ R) (z : ℝ) (hz : |z - round z| ≤ 1 / (6 * R)) :
    (R : ℝ) / 2 ≤ (∑ k ∈ Finset.range R, eC (k * z)).re := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [Complex.re_sum]
  calc (R : ℝ) / 2 = ∑ _k ∈ Finset.range R, (1 / 2 : ℝ) := by simp; ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' : (k : ℝ) ≤ R := by exact_mod_cast (Finset.mem_range.1 hk).le
      have he : eC (k * z) = eC (k * (z - round z)) := by
        rw [← eC_sub_intCast (k * z) (k * round z)]
        congr 1
        push_cast
        ring
      rw [he, kl_eC_re]
      have hθ : |2 * π * (k * (z - round z))| ≤ π / 3 := by
        rw [abs_mul (2 * π), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π), abs_mul,
          abs_of_nonneg (Nat.cast_nonneg k)]
        have h1 : (k : ℝ) * |z - round z| ≤ R * (1 / (6 * R)) :=
          mul_le_mul hk' hz (abs_nonneg _) (by positivity)
        have h2 : (R : ℝ) * (1 / (6 * R)) = 1 / 6 := by field_simp
        nlinarith [Real.pi_pos]
      rw [← Real.cos_abs, ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hθ

private theorem distInd_le_fejerT (R : ℕ) (hR : 1 ≤ R) (z : ℝ) :
    distInd R z ≤ 4 / (R : ℝ) ^ 2 * (fejerT R z).re := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRpos : (0 : ℝ) < R := by linarith
  rw [fejerT_eq, Complex.ofReal_re]
  unfold distInd
  split_ifs with hz
  · have h1 := re_D_ge R hR z hz
    have h2 := (Complex.re_le_norm (∑ k ∈ Finset.range R, eC (k * z)))
    have h3 : (R : ℝ) ^ 2 / 4 ≤ ‖∑ k ∈ Finset.range R, eC (k * z)‖ ^ 2 := by nlinarith
    calc (1 : ℝ) = 4 / (R : ℝ) ^ 2 * ((R : ℝ) ^ 2 / 4) := by field_simp
      _ ≤ _ := by gcongr
  · positivity

theorem avg_distInd_le (W : Finset ℕ) (hW : W.Nonempty) (Z : ℕ → ℝ) (R : ℕ) (hR : 1 ≤ R)
    (τ : ℝ) (hτ0 : 0 ≤ τ)
    (hτ : ∀ d : ℤ, d ≠ 0 → |d| < R → ‖avgC W (fun p => eC (d * Z p))‖ ≤ τ) :
    (W.card : ℝ)⁻¹ * ∑ p ∈ W, distInd R (Z p) ≤ 4 / R + 4 * τ := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRpos : (0 : ℝ) < R := by linarith
  have hcard : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
  have h1 : (W.card : ℝ)⁻¹ * ∑ p ∈ W, distInd R (Z p) ≤
      4 / (R : ℝ) ^ 2 * (avgC W (fun p => fejerT R (Z p))).re := by
    have h0 : (W.card : ℝ)⁻¹ * ∑ p ∈ W, distInd R (Z p) ≤
        (W.card : ℝ)⁻¹ * ∑ p ∈ W, 4 / (R : ℝ) ^ 2 * (fejerT R (Z p)).re :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun p _ => distInd_le_fejerT R hR (Z p)) (by positivity)
    refine h0.trans (le_of_eq ?_)
    rw [avgC_re, ← Finset.mul_sum]
    ring
  have h2 : (avgC W (fun p => fejerT R (Z p))).re ≤ R + R * R * τ := by
    have hA : avgC W (fun p => fejerT R (Z p)) = ∑ k ∈ Finset.range R, ∑ l ∈ Finset.range R,
        avgC W (fun p => eC ((((k : ℤ) - (l : ℤ) : ℤ) : ℝ) * Z p)) := by
      simp only [fejerT]
      rw [avgC_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [avgC_sum]
    rw [hA]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have hb : ∀ k ∈ Finset.range R, ‖∑ l ∈ Finset.range R,
        avgC W (fun p => eC ((((k : ℤ) - (l : ℤ) : ℤ) : ℝ) * Z p))‖ ≤ 1 + R * τ := by
      intro k hk
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ l ∈ Finset.range R, ((if k = l then (1 : ℝ) else 0) + τ) := by
            refine Finset.sum_le_sum fun l hl => ?_
            by_cases hkl : k = l
            · subst hkl
              have : ‖avgC W (fun p => eC ((((k : ℤ) - (k : ℤ) : ℤ) : ℝ) * Z p))‖ ≤ 1 := by
                refine (fourier_norm_avgC_le W _ (fun _ => 1) fun p _ => ?_).trans
                  (le_of_eq (avg_const W hW 1))
                exact (norm_eC _).le
              simp only [ite_true]; linarith
            · simp only [hkl, ↓reduceIte, zero_add]
              refine hτ _ ?_ ?_
              · omega
              · have := Finset.mem_range.1 hk
                have := Finset.mem_range.1 hl
                rw [abs_lt]; constructor <;> omega
        _ = 1 + R * τ := by
            simp [Finset.sum_add_distrib, Finset.mem_range.1 hk]
    calc _ ≤ ∑ k ∈ Finset.range R, (1 + R * τ) := Finset.sum_le_sum hb
      _ = R + R * R * τ := by simp; ring
  calc _ ≤ _ := h1
    _ ≤ 4 / (R : ℝ) ^ 2 * (R + R * R * τ) := by gcongr
    _ = 4 / R + 4 * τ := by field_simp

private theorem norm_sawCoef_le (k : ℤ) (hk : k ≠ 0) : ‖sawCoef k‖ ≤ 1 := by
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
  have hn : ‖(2 * π * Complex.I * k : ℂ)‖ = 2 * π * |(k : ℝ)| := by
    simp [abs_of_pos Real.pi_pos]
  rw [sawCoef, norm_div, norm_one, hn, div_le_one (by positivity)]
  nlinarith [Real.pi_gt_three]

private theorem card_freqs_le (N : ℕ) : (freqs N).card ≤ 2 * N := by
  rw [freqs, Finset.card_erase_of_mem (by simp)]
  simp only [Int.card_Icc]
  omega

private theorem norm_saw_le (x : ℝ) : ‖((saw x : ℝ) : ℂ)‖ ≤ 1 / 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, saw, abs_le]
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  constructor <;> linarith

private theorem norm_sawC_le (N : ℕ) (x : ℝ) : ‖sawC N x‖ ≤ 13 / 2 := by
  have h : sawC N x = ((saw x : ℝ) : ℂ) - (((saw x : ℝ) : ℂ) - sawC N x) := by ring
  rw [h]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_saw_le x, norm_saw_sub_sawC_le_six N x]

private theorem avgC_sawC (W : Finset ℕ) (N : ℕ) (X : ℕ → ℝ) :
    avgC W (fun p => sawC N (X p)) =
      ∑ k ∈ freqs N, sawCoef k * avgC W (fun p => eC (k * X p)) := by
  simp only [sawC]
  rw [avgC_sum]
  exact Finset.sum_congr rfl fun k _ => avgC_mul_left W _ _

private theorem norm_avgC_sawC_le (W : Finset ℕ) (N : ℕ) (X : ℕ → ℝ) (τ : ℝ) (hτ0 : 0 ≤ τ)
    (hτ : ∀ d ∈ freqs N, ‖avgC W (fun p => eC (d * X p))‖ ≤ τ) :
    ‖avgC W (fun p => sawC N (X p))‖ ≤ 2 * N * τ := by
  rw [avgC_sawC]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _k ∈ freqs N, τ := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [norm_mul]
        have hk0 : k ≠ 0 := (Finset.mem_erase.1 hk).1
        calc _ ≤ 1 * τ := mul_le_mul (norm_sawCoef_le k hk0) (hτ k hk) (norm_nonneg _) zero_le_one
          _ = τ := one_mul τ
    _ = (freqs N).card * τ := by simp
    _ ≤ 2 * N * τ := by
        gcongr
        exact_mod_cast card_freqs_le N

private theorem avg_w (W : Finset ℕ) (hW : W.Nonempty) (Z : ℕ → ℝ) (R : ℕ) (m : ℝ) :
    (W.card : ℝ)⁻¹ * ∑ p ∈ W, m * (distInd R (Z p) + 1 / (6 * R)) =
      m * ((W.card : ℝ)⁻¹ * ∑ p ∈ W, distInd R (Z p)) + m * (1 / (6 * R)) := by
  have h := avg_const W hW (m * (1 / (6 * R)))
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add] at h ⊢
  rw [h]
  ring

private theorem mem_freqs_abs_le (N : ℕ) {k : ℤ} (hk : k ∈ freqs N) : k ≠ 0 ∧ |k| ≤ N := by
  simp only [freqs, Finset.mem_erase, Finset.mem_Icc] at hk
  exact ⟨hk.1, abs_le.2 ⟨hk.2.1, hk.2.2⟩⟩

theorem norm_avgC_saw_le (W : Finset ℕ) (hW : W.Nonempty) (X : ℕ → ℝ) (R : ℕ) (hR : 1 ≤ R)
    (τ : ℝ) (hτ0 : 0 ≤ τ)
    (hτ : ∀ d : ℤ, d ≠ 0 → |d| ≤ 36 * (R : ℤ) ^ 2 → ‖avgC W (fun p => eC (d * X p))‖ ≤ τ) :
    ‖avgC W (fun p => ((saw (X p) : ℝ) : ℂ))‖ ≤ (72 * (R : ℝ) ^ 2 + 24) * τ + 25 / R := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRpos : (0 : ℝ) < R := by linarith
  have hA : ‖avgC W (fun p => sawC (36 * R ^ 2) (X p))‖ ≤ 72 * (R : ℝ) ^ 2 * τ := by
    refine (norm_avgC_sawC_le W (36 * R ^ 2) X τ hτ0 fun d hd => ?_).trans (le_of_eq ?_)
    · obtain ⟨h0, h1⟩ := mem_freqs_abs_le _ hd
      exact hτ d h0 (by exact_mod_cast h1)
    · push_cast; ring
  have hD := avg_distInd_le W hW X R hR τ hτ0 fun d hd hlt => hτ d hd (by nlinarith)
  have hB : ‖avgC W (fun p => ((saw (X p) : ℝ) : ℂ) - sawC (36 * R ^ 2) (X p))‖ ≤
      6 * (4 / R + 4 * τ) + 1 / R := by
    refine (fourier_norm_avgC_le W _ (fun p => 6 * (distInd R (X p) + 1 / (6 * R)))
      fun p _ => norm_saw_sub_sawC_le_w R hR (X p)).trans ?_
    rw [avg_w W hW X R 6]
    have : (6 : ℝ) * (1 / (6 * R)) = 1 / R := by field_simp
    nlinarith
  have hsplit : avgC W (fun p => ((saw (X p) : ℝ) : ℂ)) =
      avgC W (fun p => sawC (36 * R ^ 2) (X p)) +
        avgC W (fun p => ((saw (X p) : ℝ) : ℂ) - sawC (36 * R ^ 2) (X p)) := by
    rw [← avgC_add]
    congr 1
    funext p
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have : (25 : ℝ) / R = 24 / R + 1 / R := by ring
  have h2 : 6 * (4 / (R : ℝ)) = 24 / R := by ring
  nlinarith

private theorem distInd_nonneg (R : ℕ) (x : ℝ) : 0 ≤ distInd R x := by
  unfold distInd
  split_ifs <;> norm_num

private theorem sawCoef_mul {k l : ℤ} (hk : k ≠ 0) (hl : l ≠ 0) :
    sawCoef k * sawCoef l = -((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [sawCoef]
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

private theorem avgC_sawC_mul (W : Finset ℕ) (N : ℕ) (X Y : ℕ → ℝ) :
    avgC W (fun p => sawC N (X p) * sawC N (Y p)) =
      ∑ k ∈ freqs N, ∑ l ∈ freqs N,
        (sawCoef k * sawCoef l) * avgC W (fun p => eC (k * X p + l * Y p)) := by
  have h : ∀ p, sawC N (X p) * sawC N (Y p) = ∑ k ∈ freqs N, ∑ l ∈ freqs N,
      (sawCoef k * sawCoef l) * eC (k * X p + l * Y p) := by
    intro p
    simp only [sawC]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [eC_add]
    ring
  simp only [h]
  rw [avgC_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [avgC_sum]
  exact Finset.sum_congr rfl fun l _ => avgC_mul_left W _ _

theorem norm_avgC_saw_mul_saw_add_le (W : Finset ℕ) (hW : W.Nonempty) (X Y : ℕ → ℝ) (R : ℕ)
    (hR : 1 ≤ R) (τ : ℝ) (hτ0 : 0 ≤ τ)
    (hX : ∀ d : ℤ, d ≠ 0 → |d| < R → ‖avgC W (fun p => eC (d * X p))‖ ≤ τ)
    (hY : ∀ d : ℤ, d ≠ 0 → |d| < R → ‖avgC W (fun p => eC (d * Y p))‖ ≤ τ) :
    ‖avgC W (fun p => ((saw (X p) * saw (Y p) : ℝ) : ℂ)) +
        ∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
          ((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ) *
            avgC W (fun p => eC (k * X p + l * Y p))‖ ≤ 300 / R + 400 * τ := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRpos : (0 : ℝ) < R := by linarith
  set N := 36 * R ^ 2 with hN
  have hDX := avg_distInd_le W hW X R hR τ hτ0 hX
  have hDY := avg_distInd_le W hW Y R hR τ hτ0 hY

  have hpt : ∀ p, (((saw (X p) * saw (Y p) : ℝ)) : ℂ) = sawC N (X p) * sawC N (Y p) +
      (((((saw (X p) : ℝ) : ℂ) - sawC N (X p)) * ((saw (Y p) : ℝ) : ℂ)) +
        sawC N (X p) * (((saw (Y p) : ℝ) : ℂ) - sawC N (Y p))) := by
    intro p
    push_cast
    ring
  have hSS : avgC W (fun p => sawC N (X p) * sawC N (Y p)) =
      -∑ k ∈ freqs N, ∑ l ∈ freqs N, ((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ) *
        avgC W (fun p => eC (k * X p + l * Y p)) := by
    rw [avgC_sawC_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [sawCoef_mul (mem_freqs_abs_le N hk).1 (mem_freqs_abs_le N hl).1]
    ring
  have hrem : ‖avgC W (fun p => (((saw (X p) : ℝ) : ℂ) - sawC N (X p)) *
        ((saw (Y p) : ℝ) : ℂ) + sawC N (X p) * (((saw (Y p) : ℝ) : ℂ) - sawC N (Y p)))‖ ≤
      42 * (4 / R + 4 * τ + 1 / (6 * R)) := by
    refine (fourier_norm_avgC_le W _ (fun p => 3 * (distInd R (X p) + 1 / (6 * R)) +
      39 * (distInd R (Y p) + 1 / (6 * R))) fun p _ => ?_).trans ?_
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have a1 := norm_saw_sub_sawC_le_w R hR (X p)
      have a2 := norm_saw_le (Y p)
      have a3 := norm_sawC_le N (X p)
      have a4 := norm_saw_sub_sawC_le_w R hR (Y p)
      have n1 := norm_nonneg (((saw (X p) : ℝ) : ℂ) - sawC N (X p))
      have n2 := norm_nonneg (((saw (Y p) : ℝ) : ℂ) - sawC N (Y p))
      have n3 := norm_nonneg (sawC N (X p))
      have n4 := norm_nonneg (((saw (Y p) : ℝ) : ℂ))
      have d0 := distInd_nonneg R (X p)
      have b1 := mul_le_mul a1 a2 n4 (by positivity)
      have b2 := mul_le_mul a3 a4 n2 (by norm_num)
      linarith
    · have e : ∀ f g : ℕ → ℝ, (W.card : ℝ)⁻¹ * ∑ p ∈ W, (f p + g p) =
          (W.card : ℝ)⁻¹ * ∑ p ∈ W, f p + (W.card : ℝ)⁻¹ * ∑ p ∈ W, g p := by
        intro f g; rw [Finset.sum_add_distrib, mul_add]
      rw [e, avg_w W hW X R 3, avg_w W hW Y R 39]
      have : (1 : ℝ) / (6 * R) ≥ 0 := by positivity
      nlinarith
  have hfin : (42 : ℝ) * (4 / R + 4 * τ + 1 / (6 * R)) ≤ 300 / R + 400 * τ := by
    have h1 : (42 : ℝ) * (4 / R + 4 * τ + 1 / (6 * R)) = 175 / R + 168 * τ := by
      field_simp; ring
    have h2 : (175 : ℝ) / R ≤ 300 / R := div_le_div_of_nonneg_right (by norm_num) hRpos.le
    linarith
  have hsplit : avgC W (fun p => ((saw (X p) * saw (Y p) : ℝ) : ℂ)) +
      ∑ k ∈ freqs N, ∑ l ∈ freqs N, ((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ) *
        avgC W (fun p => eC (k * X p + l * Y p)) =
      avgC W (fun p => (((saw (X p) : ℝ) : ℂ) - sawC N (X p)) * ((saw (Y p) : ℝ) : ℂ) +
        sawC N (X p) * (((saw (Y p) : ℝ) : ℂ) - sawC N (Y p))) := by
    simp only [hpt]
    rw [avgC_add, hSS]
    ring
  rw [hsplit]
  exact hrem.trans hfin

end Singmaster

end

section

namespace Singmaster

open scoped Real

noncomputable def avgR (W : Finset ℕ) (f : ℕ → ℝ) : ℝ := (W.card : ℝ)⁻¹ * ∑ p ∈ W, f p

noncomputable def covW (W : Finset ℕ) (f g : ℕ → ℝ) : ℝ :=
  avgR W (fun p => f p * g p) - avgR W f * avgR W g

noncomputable def cj (P : ℝ) (j : ℕ) (N M : ℝ) : ℝ :=
  covW (primeWindow P) (fun p => Int.fract (N / p)) (fun p => Int.fract (M / (p : ℝ) ^ j))

theorem avgR_const {W : Finset ℕ} (hW : W.Nonempty) (a : ℝ) : avgR W (fun _ => a) = a := by
  have : (W.card : ℝ) ≠ 0 := by exact_mod_cast hW.card_pos.ne'
  simp only [avgR, Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem avgR_sub (W : Finset ℕ) (f g : ℕ → ℝ) :
    avgR W (fun p => f p - g p) = avgR W f - avgR W g := by
  simp only [avgR, Finset.sum_sub_distrib]; ring

theorem avgR_mul_const (W : Finset ℕ) (f : ℕ → ℝ) (a : ℝ) :
    avgR W (fun p => a * f p) = a * avgR W f := by
  simp only [avgR, ← Finset.mul_sum]; ring

theorem avgR_add (W : Finset ℕ) (f g : ℕ → ℝ) :
    avgR W (fun p => f p + g p) = avgR W f + avgR W g := by
  simp only [avgR, Finset.sum_add_distrib]; ring

theorem covW_sub_half {W : Finset ℕ} (hW : W.Nonempty) (f g : ℕ → ℝ) :
    covW W (fun p => 1 / 2 - f p) (fun p => 1 / 2 - g p) = covW W f g := by
  have h1 : avgR W (fun p => 1 / 2 - f p) = 1 / 2 - avgR W f := by
    rw [avgR_sub, avgR_const hW]
  have h2 : avgR W (fun p => 1 / 2 - g p) = 1 / 2 - avgR W g := by
    rw [avgR_sub, avgR_const hW]
  have h3 : avgR W (fun p => (1 / 2 - f p) * (1 / 2 - g p)) =
      1 / 4 - 1 / 2 * avgR W f - 1 / 2 * avgR W g + avgR W (fun p => f p * g p) := by
    have : (fun p => (1 / 2 - f p) * (1 / 2 - g p)) =
        fun p => ((1 / 4 - 1 / 2 * f p) - 1 / 2 * g p) + f p * g p := by
      funext p; ring
    rw [this, avgR_add, avgR_sub, avgR_sub, avgR_const hW, avgR_mul_const, avgR_mul_const]
  rw [covW, covW, h1, h2, h3]; ring

theorem cj_eq (P : ℝ) (hW : (primeWindow P).Nonempty) (j : ℕ) (N M : ℝ) :
    cj P j N M = avgR (primeWindow P) (fun p => saw (N / p) * saw (M / (p : ℝ) ^ j)) -
      avgR (primeWindow P) (fun p => saw (N / p)) *
        avgR (primeWindow P) (fun p => saw (M / (p : ℝ) ^ j)) := by
  rw [cj, ← covW_sub_half hW]
  rfl

theorem ofReal_avgR (W : Finset ℕ) (f : ℕ → ℝ) :
    ((avgR W f : ℝ) : ℂ) = avgC W (fun p => (f p : ℂ)) := by
  simp [avgR, avgC]

theorem norm_avgC_le {W : Finset ℕ} (hW : W.Nonempty) (f : ℕ → ℂ) (B : ℝ)
    (h : ∀ p ∈ W, ‖f p‖ ≤ B) : ‖avgC W f‖ ≤ B := by
  have hc : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
  rw [avgC, norm_mul, norm_inv, Complex.norm_natCast]
  have := norm_sum_le W f
  have h2 : ∑ p ∈ W, ‖f p‖ ≤ ∑ p ∈ W, B := Finset.sum_le_sum h
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  calc (W.card : ℝ)⁻¹ * ‖∑ p ∈ W, f p‖ ≤ (W.card : ℝ)⁻¹ * (W.card * B) :=
        mul_le_mul_of_nonneg_left (this.trans h2) (inv_nonneg.2 hc.le)
    _ = B := by field_simp

theorem Iavg_one {P : ℝ} (hP0 : 0 < P) (hL : 0 < Real.log P) :
    Iavg P (fun _ => 1) = 1 := by
  have hpos : 0 < P / Real.log P ^ (100 : ℝ) := by positivity
  rw [Iavg, intervalIntegral.integral_const]
  simp only [add_sub_cancel_left, Complex.real_smul, mul_one]
  rw [inv_mul_cancel₀]
  exact_mod_cast hpos.ne'

theorem transfer (hE : PrimeEquidistribution) {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    ∃ P₀ : ℝ, Real.exp 4 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P →
      (primeWindow P).Nonempty ∧
      ∀ (N' M' : ℝ) (j : ℕ), 1 ≤ j →
        |N'| ≤ Real.exp (Real.log P ^ (3 / 2 - η)) →
        |M'| ≤ Real.exp (Real.log P ^ (3 / 2 - η)) →
        ‖avgC (primeWindow P) (fun p => eC (N' / p + M' / (p : ℝ) ^ j)) -
          Iavg P (fun t => eC (N' / t + M' / t ^ j))‖ ≤ 1 / Real.log P ^ (99 : ℝ) := by
  obtain ⟨P₁, hP₁⟩ := hE η h0 h1
  refine ⟨max P₁ (Real.exp 4), le_max_right _ _, fun P hP => ?_⟩
  have hPe : Real.exp 4 ≤ P := (le_max_right _ _).trans hP
  have hPP : P₁ ≤ P := (le_max_left _ _).trans hP
  have hP0 : 0 < P := lt_of_lt_of_le (Real.exp_pos 4) hPe
  have hL : 4 ≤ Real.log P := by
    have := Real.log_le_log (Real.exp_pos 4) hPe
    rwa [Real.log_exp] at this
  have hL0 : 0 < Real.log P := by linarith
  have hmain : ∀ (N' M' : ℝ) (j : ℕ), 1 ≤ j →
        |N'| ≤ Real.exp (Real.log P ^ (3 / 2 - η)) →
        |M'| ≤ Real.exp (Real.log P ^ (3 / 2 - η)) →
        ‖avgC (primeWindow P) (fun p => eC (N' / p + M' / (p : ℝ) ^ j)) -
          Iavg P (fun t => eC (N' / t + M' / t ^ j))‖ ≤ 1 / Real.log P ^ (99 : ℝ) :=
    fun N' M' j hj hN hM => hP₁ P N' M' j hPP hj hN hM
  refine ⟨?_, hmain⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have h := hmain 0 0 1 le_rfl (by simp [(Real.exp_pos _).le]) (by simp [(Real.exp_pos _).le])
  have e1 : (fun p : ℕ => eC ((0 : ℝ) / p + 0 / (p : ℝ) ^ 1)) = fun _ => 1 := by
    funext p; simp [eC]
  have e2 : (fun t : ℝ => eC ((0 : ℝ) / t + 0 / t ^ 1)) = fun _ => 1 := by
    funext t; simp [eC]
  rw [e1, e2, Iavg_one hP0 hL0, hne] at h
  have h0' : avgC (∅ : Finset ℕ) (fun _ => (1 : ℂ)) = 0 := by simp [avgC]
  rw [h0', zero_sub, norm_neg, norm_one] at h
  have : (1 : ℝ) < Real.log P ^ (99 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
  rw [le_div_iff₀ (by linarith)] at h
  linarith

theorem abs_saw_le (x : ℝ) : |saw x| ≤ 1 / 2 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rw [saw, abs_le]; constructor <;> linarith

set_option maxHeartbeats 600000 in
theorem cj_expansion {P : ℝ} (hW : (primeWindow P).Nonempty) (j : ℕ) (N M : ℝ) (R : ℕ)
    (hR : 1 ≤ R) (τ : ℝ) (hτ0 : 0 ≤ τ)
    (hX : ∀ d : ℤ, d ≠ 0 → |d| ≤ 36 * (R : ℤ) ^ 2 →
      ‖avgC (primeWindow P) (fun p => eC (d * (N / p)))‖ ≤ τ)
    (hY : ∀ d : ℤ, d ≠ 0 → |d| ≤ 36 * (R : ℤ) ^ 2 →
      ‖avgC (primeWindow P) (fun p => eC (d * (M / (p : ℝ) ^ j)))‖ ≤ τ) :
    ‖(cj P j N M : ℂ) +
      ∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
        ((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ) *
          avgC (primeWindow P) (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ j)))‖ ≤
      300 / R + 400 * τ + ((72 * (R : ℝ) ^ 2 + 24) * τ + 25 / R) / 2 := by
  have hRle : (R : ℤ) ≤ 36 * (R : ℤ) ^ 2 := by nlinarith [(by exact_mod_cast hR : (1 : ℤ) ≤ R)]
  have hX' : ∀ d : ℤ, d ≠ 0 → |d| < R →
      ‖avgC (primeWindow P) (fun p => eC (d * (N / p)))‖ ≤ τ :=
    fun d hd h => hX d hd (by omega)
  have hY' : ∀ d : ℤ, d ≠ 0 → |d| < R →
      ‖avgC (primeWindow P) (fun p => eC (d * (M / (p : ℝ) ^ j)))‖ ≤ τ :=
    fun d hd h => hY d hd (by omega)
  have h1 := norm_avgC_saw_mul_saw_add_le (primeWindow P) hW (fun p => N / p)
    (fun p => M / (p : ℝ) ^ j) R hR τ hτ0 hX' hY'
  have h2 := norm_avgC_saw_le (primeWindow P) hW (fun p => N / p) R hR τ hτ0 hX
  have h3 : ‖avgC (primeWindow P) (fun p => ((saw (M / (p : ℝ) ^ j) : ℝ) : ℂ))‖ ≤ 1 / 2 :=
    norm_avgC_le hW _ _ fun p _ => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_saw_le _
  have hc : (cj P j N M : ℂ) =
      avgC (primeWindow P) (fun p => ((saw (N / p) * saw (M / (p : ℝ) ^ j) : ℝ) : ℂ)) -
        avgC (primeWindow P) (fun p => ((saw (N / p) : ℝ) : ℂ)) *
          avgC (primeWindow P) (fun p => ((saw (M / (p : ℝ) ^ j) : ℝ) : ℂ)) := by
    rw [cj_eq P hW, Complex.ofReal_sub, Complex.ofReal_mul, ofReal_avgR, ofReal_avgR, ofReal_avgR]
  rw [hc, sub_add_eq_add_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have h4 : ‖avgC (primeWindow P) (fun p => ((saw (N / p) : ℝ) : ℂ))‖ *
      ‖avgC (primeWindow P) (fun p => ((saw (M / (p : ℝ) ^ j) : ℝ) : ℂ))‖ ≤
      ((72 * (R : ℝ) ^ 2 + 24) * τ + 25 / R) * (1 / 2) :=
    mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
  linarith

def TransferOK (P η : ℝ) : Prop :=
  ∀ (N' M' : ℝ) (j : ℕ), 1 ≤ j →
    |N'| ≤ Real.exp (Real.log P ^ (3 / 2 - η)) →
    |M'| ≤ Real.exp (Real.log P ^ (3 / 2 - η)) →
    ‖avgC (primeWindow P) (fun p => eC (N' / p + M' / (p : ℝ) ^ j)) -
      Iavg P (fun t => eC (N' / t + M' / t ^ j))‖ ≤ 1 / Real.log P ^ (99 : ℝ)

theorem one_div_rpow_le {L a b : ℝ} (hL : 1 ≤ L) (hab : a ≤ b) :
    1 / L ^ b ≤ 1 / L ^ a := by
  have h0 : 0 < L := by linarith
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos h0 a)
    (Real.rpow_le_rpow_of_exponent_le hL hab)

theorem tauX {P η : ℝ} (hT : TransferOK P η) (hP0 : 0 < P) (hL : 4 ≤ Real.log P) {N : ℝ}
    (hN : P * Real.log P ^ (1000 : ℝ) ≤ |N|) {d : ℤ} (hd : d ≠ 0)
    (hB : |(d : ℝ) * N| ≤ Real.exp (Real.log P ^ (3 / 2 - η))) :
    ‖avgC (primeWindow P) (fun p => eC (d * (N / p)))‖ ≤ 17 / Real.log P ^ (99 : ℝ) := by
  have h1 := hT (d * N) 0 1 le_rfl hB (by simp [(Real.exp_pos _).le])
  have e1 : (fun p : ℕ => eC ((d : ℝ) * N / p + 0 / (p : ℝ) ^ 1)) =
      fun p : ℕ => eC ((d : ℝ) * (N / p)) := by
    funext p; simp [mul_div_assoc]
  have e2 : (fun t : ℝ => eC ((d : ℝ) * N / t + 0 / t ^ 1)) =
      fun t : ℝ => eC (((d : ℝ) * N) / t ^ 1) := by
    funext t; simp
  rw [e1, e2] at h1
  have hd1 : (1 : ℝ) ≤ |(d : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hd
  have h2 := norm_Iavg_pow_le hP0 hL (j := 1) le_rfl (by
    rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith) (by norm_num)) (M := d * N) (by
    rw [pow_one, abs_mul]
    calc P * Real.log P ^ (1000 : ℝ) ≤ |N| := hN
      _ = 1 * |N| := (one_mul _).symm
      _ ≤ |(d : ℝ)| * |N| := mul_le_mul_of_nonneg_right hd1 (abs_nonneg _))
  have hL1 : (1 : ℝ) ≤ Real.log P := by linarith
  have h3 : 16 / Real.log P ^ (900 : ℝ) ≤ 16 / Real.log P ^ (99 : ℝ) := by
    have := one_div_rpow_le hL1 (show (99 : ℝ) ≤ 900 by norm_num)
    rw [div_eq_mul_one_div 16, div_eq_mul_one_div 16]
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  calc ‖avgC (primeWindow P) (fun p => eC (d * (N / p)))‖
      ≤ ‖avgC (primeWindow P) (fun p => eC (d * (N / p))) -
          Iavg P (fun t => eC (((d : ℝ) * N) / t ^ 1))‖ +
          ‖Iavg P (fun t => eC (((d : ℝ) * N) / t ^ 1))‖ := norm_le_norm_sub_add _ _
    _ ≤ 1 / Real.log P ^ (99 : ℝ) + 16 / Real.log P ^ (900 : ℝ) := add_le_add h1 h2
    _ ≤ 17 / Real.log P ^ (99 : ℝ) := by
        have : 17 / Real.log P ^ (99 : ℝ) = 1 / Real.log P ^ (99 : ℝ) +
            16 / Real.log P ^ (99 : ℝ) := by ring
        linarith

theorem card_freqs (N0 : ℕ) : (freqs N0).card = 2 * N0 := by
  rw [freqs, Finset.card_erase_of_mem (by simp), Int.card_Icc]
  omega

theorem mem_freqs {N0 : ℕ} {k : ℤ} : k ∈ freqs N0 ↔ k ≠ 0 ∧ |k| ≤ N0 := by
  simp [freqs, abs_le, and_comm, and_assoc]

theorem tiny_poly {L : ℝ} (hL : 100 ≤ L) : L ^ 8 / L ^ (99 : ℝ) ≤ 1 / (10 ^ 12 * L ^ 2) := by
  have h0 : 0 < L := by linarith
  have h1 : L ^ (99 : ℝ) = L ^ 10 * L ^ (89 : ℝ) := by
    rw [show (99 : ℝ) = ((10 : ℕ) : ℝ) + 89 by norm_num, Real.rpow_add h0, Real.rpow_natCast]
  have h2 : (100 : ℝ) ^ 6 ≤ L ^ (89 : ℝ) := by
    calc (100 : ℝ) ^ 6 ≤ L ^ 6 := pow_le_pow_left₀ (by norm_num) hL 6
      _ = L ^ (6 : ℝ) := by rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ L ^ (89 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : (10 : ℝ) ^ 12 ≤ L ^ (89 : ℝ) := by norm_num at h2 ⊢; linarith
  have h4 : 0 < L ^ 8 * L ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 h4.le]

theorem tauY {P η : ℝ} (hT : TransferOK P η) (hP0 : 0 < P) (hL : 4 ≤ Real.log P) {j : ℕ}
    (hj : 1 ≤ j) (hjL : (j : ℝ) ≤ Real.log P ^ (99 : ℝ)) {M : ℝ}
    (hM : P ^ j * Real.log P ^ (1000 : ℝ) ≤ |M|) {d : ℤ} (hd : d ≠ 0)
    (hB : |(d : ℝ) * M| ≤ Real.exp (Real.log P ^ (3 / 2 - η))) :
    ‖avgC (primeWindow P) (fun p => eC (d * (M / (p : ℝ) ^ j)))‖ ≤
      17 / Real.log P ^ (99 : ℝ) := by
  have h1 := hT 0 (d * M) j hj (by simp [(Real.exp_pos _).le]) hB
  have e1 : (fun p : ℕ => eC ((0 : ℝ) / p + (d : ℝ) * M / (p : ℝ) ^ j)) =
      fun p : ℕ => eC ((d : ℝ) * (M / (p : ℝ) ^ j)) := by
    funext p; simp [mul_div_assoc]
  have e2 : (fun t : ℝ => eC ((0 : ℝ) / t + (d : ℝ) * M / t ^ j)) =
      fun t : ℝ => eC (((d : ℝ) * M) / t ^ j) := by
    funext t; simp
  rw [e1, e2] at h1
  have hd1 : (1 : ℝ) ≤ |(d : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hd
  have h2 := norm_Iavg_pow_le hP0 hL hj hjL (M := d * M) (by
    rw [abs_mul]
    calc P ^ j * Real.log P ^ (1000 : ℝ) ≤ |M| := hM
      _ = 1 * |M| := (one_mul _).symm
      _ ≤ |(d : ℝ)| * |M| := mul_le_mul_of_nonneg_right hd1 (abs_nonneg _))
  have hL1 : (1 : ℝ) ≤ Real.log P := by linarith
  have h3 : 16 / Real.log P ^ (900 : ℝ) ≤ 16 / Real.log P ^ (99 : ℝ) := by
    have := one_div_rpow_le hL1 (show (99 : ℝ) ≤ 900 by norm_num)
    rw [div_eq_mul_one_div 16, div_eq_mul_one_div 16]
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  calc ‖avgC (primeWindow P) (fun p => eC (d * (M / (p : ℝ) ^ j)))‖
      ≤ ‖avgC (primeWindow P) (fun p => eC (d * (M / (p : ℝ) ^ j))) -
          Iavg P (fun t => eC (((d : ℝ) * M) / t ^ j))‖ +
          ‖Iavg P (fun t => eC (((d : ℝ) * M) / t ^ j))‖ := norm_le_norm_sub_add _ _
    _ ≤ 1 / Real.log P ^ (99 : ℝ) + 16 / Real.log P ^ (900 : ℝ) := add_le_add h1 h2
    _ ≤ 17 / Real.log P ^ (99 : ℝ) := by
        have : 17 / Real.log P ^ (99 : ℝ) = 1 / Real.log P ^ (99 : ℝ) +
            16 / Real.log P ^ (99 : ℝ) := by ring
        linarith

theorem pair_two {P η : ℝ} (hT : TransferOK P η) (hP0 : 0 < P) (hL : 4 ≤ Real.log P) {j : ℕ}
    (hj : 2 ≤ j) (hjL : (j : ℝ) ≤ Real.log P ^ (99 : ℝ)) {N M : ℝ}
    (hM : P ^ j * Real.log P ^ (1000 : ℝ) ≤ |M|) {k l : ℤ} (hl : l ≠ 0)
    (hBk : |(k : ℝ) * N| ≤ Real.exp (Real.log P ^ (3 / 2 - η)))
    (hBl : |(l : ℝ) * M| ≤ Real.exp (Real.log P ^ (3 / 2 - η))) :
    ‖avgC (primeWindow P) (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ j)))‖ ≤
      41 / Real.log P ^ (99 : ℝ) := by
  have h1 := hT (k * N) (l * M) j (by omega) hBk hBl
  have e1 : (fun p : ℕ => eC ((k : ℝ) * N / p + (l : ℝ) * M / (p : ℝ) ^ j)) =
      fun p : ℕ => eC ((k : ℝ) * (N / p) + (l : ℝ) * (M / (p : ℝ) ^ j)) := by
    funext p; simp [mul_div_assoc]
  rw [e1] at h1
  have hl1 : (1 : ℝ) ≤ |(l : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hl
  have h2 := norm_Iavg_two_le hP0 hL hj hjL (k * N) (M := l * M) (by
    rw [abs_mul]
    calc P ^ j * Real.log P ^ (1000 : ℝ) ≤ |M| := hM
      _ = 1 * |M| := (one_mul _).symm
      _ ≤ |(l : ℝ)| * |M| := mul_le_mul_of_nonneg_right hl1 (abs_nonneg _))
  have hL1 : (1 : ℝ) ≤ Real.log P := by linarith
  have h3 : 40 / Real.log P ^ (400 : ℝ) ≤ 40 / Real.log P ^ (99 : ℝ) := by
    have := one_div_rpow_le hL1 (show (99 : ℝ) ≤ 400 by norm_num)
    rw [div_eq_mul_one_div 40, div_eq_mul_one_div 40]
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  calc ‖avgC (primeWindow P) (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ j)))‖
      ≤ ‖avgC (primeWindow P) (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ j))) -
          Iavg P (fun t => eC (((k : ℝ) * N) / t + ((l : ℝ) * M) / t ^ j))‖ +
          ‖Iavg P (fun t => eC (((k : ℝ) * N) / t + ((l : ℝ) * M) / t ^ j))‖ :=
        norm_le_norm_sub_add _ _
    _ ≤ 1 / Real.log P ^ (99 : ℝ) + 40 / Real.log P ^ (400 : ℝ) := add_le_add h1 h2
    _ ≤ 41 / Real.log P ^ (99 : ℝ) := by
        have : 41 / Real.log P ^ (99 : ℝ) = 1 / Real.log P ^ (99 : ℝ) +
            40 / Real.log P ^ (99 : ℝ) := by ring
        linarith

theorem freq_bound {L η D : ℝ} (hD : 1 ≤ D) {N : ℝ} (hN0 : 0 ≤ N)
    (hN : N ≤ Real.exp (L ^ (3 / 2 - 2 * η)))
    (hf : Real.log D + L ^ (3 / 2 - 2 * η) ≤ L ^ (3 / 2 - η)) {d : ℤ}
    (hd : |(d : ℝ)| ≤ D) : |(d : ℝ) * N| ≤ Real.exp (L ^ (3 / 2 - η)) := by
  rw [abs_mul, abs_of_nonneg hN0]
  calc |(d : ℝ)| * N ≤ D * Real.exp (L ^ (3 / 2 - 2 * η)) :=
        mul_le_mul hd hN hN0 (by linarith)
    _ = Real.exp (Real.log D + L ^ (3 / 2 - 2 * η)) := by
        rw [Real.exp_add, Real.exp_log (by linarith)]
    _ ≤ Real.exp (L ^ (3 / 2 - η)) := Real.exp_le_exp.2 hf

theorem mem_primeWindow {P : ℝ} {p : ℕ} (hp : p ∈ primeWindow P) : P ≤ p ∧ p.Prime := by
  rw [primeWindow, Finset.mem_filter, Finset.mem_Icc] at hp
  exact ⟨Nat.ceil_le.1 hp.1.1, hp.2⟩

theorem avgR_mono {W : Finset ℕ} {f g : ℕ → ℝ} (h : ∀ p ∈ W, f p ≤ g p) :
    avgR W f ≤ avgR W g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (inv_nonneg.2 (Nat.cast_nonneg _))

theorem avgR_nonneg {W : Finset ℕ} {f : ℕ → ℝ} (h : ∀ p ∈ W, 0 ≤ f p) : 0 ≤ avgR W f :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg h)

theorem avgR_le_of_le {W : Finset ℕ} (hW : W.Nonempty) {f : ℕ → ℝ} {B : ℝ}
    (h : ∀ p ∈ W, f p ≤ B) : avgR W f ≤ B := by
  have := avgR_mono (g := fun _ => B) h
  rwa [avgR_const hW] at this

theorem abs_covW_le {W : Finset ℕ} (hW : W.Nonempty) {f g : ℕ → ℝ} {ε : ℝ}
    (hf : ∀ p ∈ W, 0 ≤ f p ∧ f p ≤ ε) (hg : ∀ p ∈ W, 0 ≤ g p ∧ g p ≤ 1) :
    |covW W f g| ≤ ε := by
  have hε : 0 ≤ ε := by
    obtain ⟨p, hp⟩ := hW
    exact (hf p hp).1.trans (hf p hp).2
  have hg0 : 0 ≤ avgR W g := avgR_nonneg fun p hp => (hg p hp).1
  have hg1 : avgR W g ≤ 1 := avgR_le_of_le hW fun p hp => (hg p hp).2
  have hf0 : 0 ≤ avgR W f := avgR_nonneg fun p hp => (hf p hp).1
  have hf1 : avgR W f ≤ ε := avgR_le_of_le hW fun p hp => (hf p hp).2
  have h1 : 0 ≤ avgR W (fun p => f p * g p) := avgR_nonneg fun p hp =>
    mul_nonneg (hf p hp).1 (hg p hp).1
  have h2 : avgR W (fun p => f p * g p) ≤ ε * avgR W g := by
    have := avgR_mono (W := W) (f := fun p => f p * g p) (g := fun p => ε * g p) fun p hp =>
      mul_le_mul_of_nonneg_right (hf p hp).2 (hg p hp).1
    rwa [avgR_mul_const] at this
  have h3 : avgR W f * avgR W g ≤ ε * avgR W g := mul_le_mul_of_nonneg_right hf1 hg0
  have h4 : 0 ≤ avgR W f * avgR W g := mul_nonneg hf0 hg0
  have h5 : ε * avgR W g ≤ ε := by nlinarith
  rw [covW, abs_le]; constructor <;> nlinarith

theorem covW_comm (W : Finset ℕ) (f g : ℕ → ℝ) : covW W f g = covW W g f := by
  simp only [covW, mul_comm]

theorem fract_div_le {x : ℝ} {ε : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ ε) (hε : ε < 1) :
    0 ≤ Int.fract x ∧ Int.fract x ≤ ε := by
  have : Int.fract x = x := Int.fract_eq_self.2 ⟨hx0, by linarith⟩
  rw [this]; exact ⟨hx0, hx⟩

theorem cj_small_left {P : ℝ} (hW : (primeWindow P).Nonempty) (hP0 : 0 < P)
    (hL : 4 ≤ Real.log P) (j : ℕ) {N : ℝ} (hN0 : 0 ≤ N)
    (hN : N ≤ P / Real.log P ^ (1000 : ℝ)) (M : ℝ) :
    |cj P j N M| ≤ 1 / Real.log P ^ (1000 : ℝ) := by
  have hLp : 1 < Real.log P ^ (1000 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
  have hlt : 1 / Real.log P ^ (1000 : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]; exact hLp
  refine abs_covW_le hW (fun p hp => ?_) (fun p hp => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  obtain ⟨hpP, -⟩ := mem_primeWindow hp
  have hpp : 0 < (p : ℝ) := lt_of_lt_of_le hP0 hpP
  apply fract_div_le (div_nonneg hN0 hpp.le) _ hlt
  calc N / p ≤ N / P := div_le_div_of_nonneg_left hN0 hP0 hpP
    _ ≤ P / Real.log P ^ (1000 : ℝ) / P := div_le_div_of_nonneg_right hN hP0.le
    _ = 1 / Real.log P ^ (1000 : ℝ) := by field_simp

theorem cj_small_right {P : ℝ} (hW : (primeWindow P).Nonempty) (hP0 : 0 < P)
    (hL : 4 ≤ Real.log P) (j : ℕ) (N : ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : M ≤ P ^ j / Real.log P ^ (1000 : ℝ)) :
    |cj P j N M| ≤ 1 / Real.log P ^ (1000 : ℝ) := by
  have hLp : 1 < Real.log P ^ (1000 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
  have hlt : 1 / Real.log P ^ (1000 : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]; exact hLp
  have : cj P j N M = covW (primeWindow P) (fun p => Int.fract (M / (p : ℝ) ^ j))
      (fun p => Int.fract (N / p)) := covW_comm _ _ _
  rw [this]
  refine abs_covW_le hW (fun p hp => ?_) (fun p hp => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  obtain ⟨hpP, -⟩ := mem_primeWindow hp
  have hpp : 0 < (p : ℝ) := lt_of_lt_of_le hP0 hpP
  have hpj : P ^ j ≤ (p : ℝ) ^ j := pow_le_pow_left₀ hP0.le hpP j
  have hPj : 0 < P ^ j := pow_pos hP0 j
  apply fract_div_le (div_nonneg hM0 (pow_pos hpp j).le) _ hlt
  calc M / (p : ℝ) ^ j ≤ M / P ^ j := div_le_div_of_nonneg_left hM0 hPj hpj
    _ ≤ P ^ j / Real.log P ^ (1000 : ℝ) / P ^ j := div_le_div_of_nonneg_right hM hPj.le
    _ = 1 / Real.log P ^ (1000 : ℝ) := by field_simp

theorem abs_coeff_le {k l : ℤ} (hk : k ≠ 0) (hl : l ≠ 0) :
    ‖((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one, div_le_one (by positivity)]
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
  have hl1 : (1 : ℝ) ≤ |(l : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hl
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * π ^ 2)]
  have : (1 : ℝ) ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  nlinarith [mul_le_mul hk1 hl1 zero_le_one (by linarith)]

theorem small_le {L : ℝ} (hL : 1 ≤ L) : 1 / L ^ (1000 : ℝ) ≤ 400 / L ^ 2 := by
  have h := one_div_rpow_le hL (show (2 : ℝ) ≤ 1000 by norm_num)
  have h2 : L ^ (2 : ℝ) = L ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h2] at h
  have : 0 ≤ 1 / L ^ 2 := by positivity
  calc 1 / L ^ (1000 : ℝ) ≤ 1 / L ^ 2 := h
    _ ≤ 400 / L ^ 2 := by
        rw [div_le_div_iff_of_pos_right (by positivity)]; norm_num

theorem cj_two_le {P η : ℝ} (hT : TransferOK P η) (hW : (primeWindow P).Nonempty)
    (hP0 : 0 < P) (hL : 100 ≤ Real.log P)
    (hf : Real.log (36 * (⌈Real.log P ^ 2⌉₊ : ℝ) ^ 2) + Real.log P ^ (3 / 2 - 2 * η) ≤
      Real.log P ^ (3 / 2 - η))
    {j : ℕ} (hj : 2 ≤ j) (hjL : (j : ℝ) ≤ Real.log P ^ (99 : ℝ)) {N M : ℝ}
    (hN0 : 0 ≤ N) (hM0 : 0 ≤ M)
    (hN : N ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)))
    (hM : M ≤ Real.exp (Real.log P ^ (3 / 2 - 2 * η)))
    (hNd : N ≤ P / Real.log P ^ (1000 : ℝ) ∨ P * Real.log P ^ (1000 : ℝ) ≤ N)
    (hMd : M ≤ P ^ j / Real.log P ^ (1000 : ℝ) ∨ P ^ j * Real.log P ^ (1000 : ℝ) ≤ M) :
    |cj P j N M| ≤ 400 / Real.log P ^ 2 := by
  set L := Real.log P with hLdef
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL4 : (4 : ℝ) ≤ L := by linarith
  rcases hNd with hNs | hNl
  · exact (cj_small_left hW hP0 hL4 j hN0 hNs M).trans (small_le hL1)
  rcases hMd with hMs | hMl
  · exact (cj_small_right hW hP0 hL4 j N hM0 hMs).trans (small_le hL1)
  set R : ℕ := ⌈L ^ 2⌉₊ with hRdef
  have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
  have hRge : L ^ 2 ≤ (R : ℝ) := Nat.le_ceil _
  have hRle : (R : ℝ) ≤ 2 * L ^ 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ L ^ 2 by positivity)
    linarith
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ R := hL2.trans hRge
    exact_mod_cast this
  have hRpos : (0 : ℝ) < R := by linarith
  have hD1 : (1 : ℝ) ≤ 36 * (R : ℝ) ^ 2 := by nlinarith
  have hcast : ∀ d : ℤ, |d| ≤ 36 * (R : ℤ) ^ 2 → |(d : ℝ)| ≤ 36 * (R : ℝ) ^ 2 := by
    intro d hd
    have : ((|d| : ℤ) : ℝ) ≤ ((36 * (R : ℤ) ^ 2 : ℤ) : ℝ) := by exact_mod_cast hd
    simpa [Int.cast_abs] using this
  have hNabs : P * L ^ (1000 : ℝ) ≤ |N| := by rwa [abs_of_nonneg hN0]
  have hMabs : P ^ j * L ^ (1000 : ℝ) ≤ |M| := by rwa [abs_of_nonneg hM0]
  have hX : ∀ d : ℤ, d ≠ 0 → |d| ≤ 36 * (R : ℤ) ^ 2 →
      ‖avgC (primeWindow P) (fun p => eC (d * (N / p)))‖ ≤ 17 / L ^ (99 : ℝ) :=
    fun d hd hdb => tauX hT hP0 hL4 hNabs hd (freq_bound hD1 hN0 hN hf (hcast d hdb))
  have hY : ∀ d : ℤ, d ≠ 0 → |d| ≤ 36 * (R : ℤ) ^ 2 →
      ‖avgC (primeWindow P) (fun p => eC (d * (M / (p : ℝ) ^ j)))‖ ≤ 17 / L ^ (99 : ℝ) :=
    fun d hd hdb => tauY hT hP0 hL4 (by omega) hjL hMabs hd
      (freq_bound hD1 hM0 hM hf (hcast d hdb))
  have hexp := cj_expansion hW j N M R hR1 (17 / L ^ (99 : ℝ)) (by positivity) hX hY

  have hsum : ‖∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
        ((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ) *
          avgC (primeWindow P) (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ j)))‖ ≤
      ((2 * (36 * (R : ℝ) ^ 2)) ^ 2) * (41 / L ^ (99 : ℝ)) := by
    have hterm : ∀ k ∈ freqs (36 * R ^ 2), ∀ l ∈ freqs (36 * R ^ 2),
        ‖((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ) *
          avgC (primeWindow P) (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ j)))‖ ≤
          41 / L ^ (99 : ℝ) := by
      intro k hk l hl
      obtain ⟨hk0, hkb⟩ := mem_freqs.1 hk
      obtain ⟨hl0, hlb⟩ := mem_freqs.1 hl
      have hkb' : |k| ≤ 36 * (R : ℤ) ^ 2 := by exact_mod_cast hkb
      have hlb' : |l| ≤ 36 * (R : ℤ) ^ 2 := by exact_mod_cast hlb
      rw [norm_mul]
      calc ‖((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ)‖ * _ ≤ 1 * (41 / L ^ (99 : ℝ)) :=
            mul_le_mul (abs_coeff_le hk0 hl0)
              (pair_two hT hP0 hL4 hj hjL hMabs hl0 (freq_bound hD1 hN0 hN hf (hcast k hkb'))
                (freq_bound hD1 hM0 hM hf (hcast l hlb'))) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    calc _ ≤ ∑ k ∈ freqs (36 * R ^ 2), ‖∑ l ∈ freqs (36 * R ^ 2),
          ((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ) *
            avgC (primeWindow P) (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ j)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2), (41 / L ^ (99 : ℝ)) :=
          Finset.sum_le_sum fun k hk =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => hterm k hk l hl)
      _ = ((2 * (36 * (R : ℝ) ^ 2)) ^ 2) * (41 / L ^ (99 : ℝ)) := by
          simp only [Finset.sum_const, card_freqs, nsmul_eq_mul]
          push_cast; ring
  have hcj : |cj P j N M| ≤
      ‖(cj P j N M : ℂ) + ∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
        ((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ) *
          avgC (primeWindow P) (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ j)))‖ +
      ‖∑ k ∈ freqs (36 * R ^ 2), ∑ l ∈ freqs (36 * R ^ 2),
        ((1 / (4 * π ^ 2 * (k : ℝ) * l) : ℝ) : ℂ) *
          avgC (primeWindow P) (fun p => eC (k * (N / p) + l * (M / (p : ℝ) ^ j)))‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    exact norm_le_add_norm_add _ _

  set u : ℝ := 1 / L ^ (99 : ℝ) with hu
  have hu0 : 0 ≤ u := by positivity
  have hw : L ^ 8 * u ≤ 1 / L ^ 2 / 10 ^ 12 := by
    have := tiny_poly (show 100 ≤ L from hL)
    rw [hu, ← div_eq_mul_one_div]
    calc L ^ 8 / L ^ (99 : ℝ) ≤ 1 / (10 ^ 12 * L ^ 2) := this
      _ = 1 / L ^ 2 / 10 ^ 12 := by field_simp
  have hinvR : 1 / (R : ℝ) ≤ 1 / L ^ 2 := one_div_le_one_div_of_le (by positivity) hRge
  have hs : (R : ℝ) ^ 2 ≤ 4 * L ^ 4 := by nlinarith
  have hs2 : ((R : ℝ) ^ 2) ^ 2 ≤ 16 * L ^ 8 := by
    have : ((R : ℝ) ^ 2) ^ 2 ≤ (4 * L ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
    nlinarith
  have hL8 : (1 : ℝ) ≤ L ^ 8 := one_le_pow₀ hL1
  have hL48 : L ^ 4 ≤ L ^ 8 := pow_le_pow_right₀ hL1 (by norm_num)
  have f1 : u ≤ L ^ 8 * u := by
    have := mul_le_mul_of_nonneg_right hL8 hu0
    linarith
  have f2 : (R : ℝ) ^ 2 * u ≤ 4 * (L ^ 8 * u) := by
    have h1 := mul_le_mul_of_nonneg_right hs hu0
    have h2 := mul_le_mul_of_nonneg_right hL48 hu0
    linarith
  have f3 : ((R : ℝ) ^ 2) ^ 2 * u ≤ 16 * (L ^ 8 * u) := by
    have := mul_le_mul_of_nonneg_right hs2 hu0
    linarith
  have hv : 0 ≤ 1 / L ^ 2 := by positivity
  have e17 : 17 / L ^ (99 : ℝ) = 17 * u := by rw [hu]; ring
  have e41 : 41 / L ^ (99 : ℝ) = 41 * u := by rw [hu]; ring
  rw [e17] at hexp
  rw [e41] at hsum
  have e300 : 300 / (R : ℝ) = 300 * (1 / R) := by ring
  have e25 : 25 / (R : ℝ) = 25 * (1 / R) := by ring
  rw [e300, e25] at hexp
  have e400 : 400 / L ^ 2 = 400 * (1 / L ^ 2) := by ring
  rw [e400]
  have hexpand : (2 * (36 * (R : ℝ) ^ 2)) ^ 2 * (41 * u) = 5184 * 41 * (((R : ℝ) ^ 2) ^ 2 * u) := by
    ring
  rw [hexpand] at hsum
  have : (72 * (R : ℝ) ^ 2 + 24) * (17 * u) = 72 * 17 * ((R : ℝ) ^ 2 * u) + 24 * 17 * u := by ring
  nlinarith [mul_le_mul_of_nonneg_left hinvR (show (0 : ℝ) ≤ 300 by norm_num),
    mul_le_mul_of_nonneg_left hinvR (show (0 : ℝ) ≤ 25 by norm_num)]

end Singmaster

end

section

namespace Singmaster

private theorem mem_freqs' {N0 : ℕ} {k : ℤ} : k ∈ freqs N0 ↔ k ≠ 0 ∧ |k| ≤ N0 := by
  rw [freqs, Finset.mem_erase, Finset.mem_Icc, abs_le]

private theorem idx_core_nat {N M e : ℝ} {N0 : ℕ} {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpN : p ≤ N0) (hqN : q ≤ N0) (hs : |(p : ℝ) * N - q * M| ≤ e) :
    ∃ a' b' d : ℕ, 1 ≤ a' ∧ 1 ≤ b' ∧ 1 ≤ d ∧ a' ≤ N0 ∧ b' ≤ N0 ∧ Nat.Coprime a' b' ∧
      p = a' * d ∧ q = b' * d ∧ |(a' : ℝ) * N - b' * M| ≤ e := by
  obtain ⟨a', b', hc, hpa, hqb⟩ := Nat.exists_coprime p q
  have hd : 0 < p.gcd q := Nat.gcd_pos_of_pos_left _ hp
  set d := p.gcd q
  have ha' : 1 ≤ a' := by
    rcases Nat.eq_zero_or_pos a' with h | h
    · rw [h] at hpa; omega
    · exact h
  have hb' : 1 ≤ b' := by
    rcases Nat.eq_zero_or_pos b' with h | h
    · rw [h] at hqb; omega
    · exact h
  refine ⟨a', b', d, ha', hb', hd, ?_, ?_, hc, hpa, hqb, ?_⟩
  · calc a' ≤ a' * d := Nat.le_mul_of_pos_right _ hd
      _ = p := hpa.symm
      _ ≤ N0 := hpN
  · calc b' ≤ b' * d := Nat.le_mul_of_pos_right _ hd
      _ = q := hqb.symm
      _ ≤ N0 := hqN
  · have h1 : (p : ℝ) * N - q * M = ((a' : ℝ) * N - b' * M) * d := by
      rw [hpa, hqb]; push_cast; ring
    rw [h1, abs_mul] at hs
    have hd1 : (1 : ℝ) ≤ |(d : ℝ)| := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hd
    calc |(a' : ℝ) * N - b' * M| ≤ |(a' : ℝ) * N - b' * M| * |(d : ℝ)| :=
          le_mul_of_one_le_right (abs_nonneg _) hd1
      _ ≤ e := hs

private theorem idx_core_int {N M e Λ : ℝ} {N0 : ℕ} (he : 0 < e) (heΛ : e < Λ)
    (hN : Λ ≤ N) (hM : Λ ≤ M) {k l : ℤ} (hk : k ≠ 0) (hl : l ≠ 0)
    (hkN : |k| ≤ N0) (hlN : |l| ≤ N0) (hs : |(k : ℝ) * N + l * M| ≤ e) :
    ∃ a' b' : ℕ, 1 ≤ a' ∧ 1 ≤ b' ∧ a' ≤ N0 ∧ b' ≤ N0 ∧ Nat.Coprime a' b' ∧
      |(a' : ℝ) * N - b' * M| ≤ e ∧ ∃ g : ℤ, k = g * a' ∧ l = -(g * b') := by
  have hN0 : 0 < N := by linarith
  have hM0 : 0 < M := by linarith
  rcases lt_or_gt_of_ne hk with hk0 | hk0 <;> rcases lt_or_gt_of_ne hl with hl0 | hl0
  ·
    exfalso
    have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    have h2 : (l : ℝ) ≤ -1 := by exact_mod_cast (by omega : l ≤ -1)
    have h3 : (k : ℝ) * N + l * M ≤ -N := by nlinarith
    have := neg_abs_le ((k : ℝ) * N + l * M)
    have := abs_le.1 hs
    linarith [this.1]
  ·
    obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hk0.le)
    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le hl0.le
    have hp1 : 1 ≤ p := by omega
    have hq1 : 1 ≤ q := by omega
    have hpN : p ≤ N0 := by
      rw [abs_of_neg hk0] at hkN; omega
    have hqN : q ≤ N0 := by
      rw [abs_of_pos hl0] at hlN; omega
    have hkp : (k : ℝ) = -p := by
      have : k = -(p : ℤ) := by omega
      rw [this]; push_cast; ring
    have hlq : (l : ℝ) = q := by exact_mod_cast hq
    have hs' : |(p : ℝ) * N - q * M| ≤ e := by
      rw [hkp, hlq] at hs
      rw [← abs_neg]
      convert hs using 2
      ring
    obtain ⟨a', b', d, ha', hb', hd, ha'N, hb'N, hc, hpa, hqb, hab⟩ :=
      idx_core_nat (N := N) (M := M) hp1 hq1 hpN hqN hs'
    refine ⟨a', b', ha', hb', ha'N, hb'N, hc, hab, -(d : ℤ), ?_, ?_⟩
    · have : k = -(p : ℤ) := by omega
      rw [this, hpa]; push_cast; ring
    · rw [show l = (q : ℤ) by omega, hqb]; push_cast; ring
  ·
    obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le hk0.le
    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hl0.le)
    have hp1 : 1 ≤ p := by omega
    have hq1 : 1 ≤ q := by omega
    have hpN : p ≤ N0 := by
      rw [abs_of_pos hk0] at hkN; omega
    have hqN : q ≤ N0 := by
      rw [abs_of_neg hl0] at hlN; omega
    have hkp : (k : ℝ) = p := by exact_mod_cast hp
    have hlq : (l : ℝ) = -q := by
      have : l = -(q : ℤ) := by omega
      rw [this]; push_cast; ring
    have hs' : |(p : ℝ) * N - q * M| ≤ e := by
      rw [hkp, hlq] at hs
      convert hs using 2
      ring
    obtain ⟨a', b', d, ha', hb', hd, ha'N, hb'N, hc, hpa, hqb, hab⟩ :=
      idx_core_nat (N := N) (M := M) hp1 hq1 hpN hqN hs'
    refine ⟨a', b', ha', hb', ha'N, hb'N, hc, hab, (d : ℤ), ?_, ?_⟩
    · rw [show k = (p : ℤ) by omega, hpa]; push_cast; ring
    · have : l = -(q : ℤ) := by omega
      rw [this, hqb]; push_cast; ring
  ·
    exfalso
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have h2 : (1 : ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
    have h3 : N ≤ (k : ℝ) * N + l * M := by nlinarith
    have := (abs_le.1 hs).2
    linarith

theorem qset_eq_empty {N M e Λ B : ℝ} {N0 : ℕ} (he : 0 < e) (heΛ : e < Λ)
    (hB : (N0 : ℝ) ≤ B) (_hΛ : 2 * B * e < Λ) (hN : Λ ≤ N) (hM : Λ ≤ M)
    (hno : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a : ℝ) ≤ B → (b : ℝ) ≤ B → Nat.Coprime a b →
      e < |(a : ℝ) * N - b * M|) :
    (freqs N0 ×ˢ freqs N0).filter (fun kl : ℤ × ℤ => |(kl.1 : ℝ) * N + kl.2 * M| ≤ e) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  rintro ⟨k, l⟩ hkl hle
  rw [Finset.mem_product, mem_freqs', mem_freqs'] at hkl
  obtain ⟨a', b', ha', hb', ha'N, hb'N, hc, hab, g, -, -⟩ :=
    idx_core_int (N := N) (M := M) he heΛ hN hM hkl.1.1 hkl.2.1 hkl.1.2 hkl.2.2 hle
  have h1 : (a' : ℝ) ≤ B := le_trans (by exact_mod_cast ha'N) hB
  have h2 : (b' : ℝ) ≤ B := le_trans (by exact_mod_cast hb'N) hB
  exact absurd hab (not_le.2 (hno a' b' ha' hb' h1 h2 hc))

private theorem idx_coprime_unique {a b a' b' : ℕ} (ha : 1 ≤ a) (hab : Nat.Coprime a b)
    (hab' : Nat.Coprime a' b') (h : a * b' = a' * b) : a = a' ∧ b = b' := by
  have h1 : a ∣ a' := by
    have : a ∣ a' * b := ⟨b', by rw [← h]⟩
    exact hab.dvd_of_dvd_mul_right this
  have h2 : a' ∣ a := by
    have : a' ∣ a * b' := ⟨b, by rw [h]⟩
    exact hab'.dvd_of_dvd_mul_right this
  have hae : a = a' := Nat.dvd_antisymm h1 h2
  subst hae
  exact ⟨rfl, (Nat.eq_of_mul_eq_mul_left ha h).symm⟩

theorem qset_sum_eq {N M e Λ B : ℝ} {N0 : ℕ} (he : 0 < e) (heΛ : e < Λ)
    (hB : (N0 : ℝ) ≤ B) (hΛ : 2 * B * e < Λ) (hN : Λ ≤ N) (hM : Λ ≤ M)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (_haB : (a : ℝ) ≤ B) (hbB : (b : ℝ) ≤ B)
    (hab : Nat.Coprime a b) (hm : |(a : ℝ) * N - b * M| ≤ e)
    (H : ∀ k l : ℤ, |k| ≤ N0 → |l| ≤ N0 →
      |(k : ℝ) * N + l * M| ≤ e ∨ Λ ≤ |(k : ℝ) * N + l * M|)
    (g : ℤ × ℤ → ℂ) :
    ∑ kl ∈ (freqs N0 ×ˢ freqs N0).filter (fun kl : ℤ × ℤ => |(kl.1 : ℝ) * N + kl.2 * M| ≤ e),
        g kl =
      ∑ κ ∈ (Finset.Icc (-(N0 : ℤ)) N0).filter
        (fun κ : ℤ => κ ≠ 0 ∧ |κ| * (a : ℤ) ≤ N0 ∧ |κ| * (b : ℤ) ≤ N0),
        g (κ * a, -(κ * b)) := by
  have hN0 : 0 < N := by linarith
  have hB0 : 0 ≤ B := le_trans (Nat.cast_nonneg _) hB
  have haZ : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hbZ : (1 : ℤ) ≤ b := by exact_mod_cast hb
  rw [← Finset.sum_image (f := g) (g := fun κ : ℤ => (κ * a, -(κ * b)))]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ⟨k, l⟩
    rw [Finset.mem_filter, Finset.mem_product, mem_freqs', mem_freqs', Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨hk, hkN⟩, hl, hlN⟩, hle⟩
      obtain ⟨a', b', ha', hb', ha'N, hb'N, hc, hab', g0, hkg, hlg⟩ :=
        idx_core_int (N := N) (M := M) he heΛ hN hM hk hl hkN hlN hle
      dsimp only at hkg hlg

      have hb'B : (b' : ℝ) ≤ B := le_trans (by exact_mod_cast hb'N) hB
      have hz : ((a : ℤ) * b' - a' * b : ℤ) = 0 := by
        by_contra hz
        have hz1 : (1 : ℝ) ≤ |(((a : ℤ) * b' - a' * b : ℤ) : ℝ)| := by
          have : (1 : ℤ) ≤ |((a : ℤ) * b' - a' * b : ℤ)| := Int.one_le_abs hz
          exact_mod_cast this
        have hid : (((a : ℤ) * b' - a' * b : ℤ) : ℝ) * N =
            b' * ((a : ℝ) * N - b * M) - b * ((a' : ℝ) * N - b' * M) := by
          push_cast; ring
        have hbound : |(((a : ℤ) * b' - a' * b : ℤ) : ℝ) * N| ≤ 2 * B * e := by
          rw [hid]
          have t1 : |(b' : ℝ) * ((a : ℝ) * N - b * M)| ≤ B * e := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul hb'B hm (abs_nonneg _) hB0
          have t2 : |(b : ℝ) * ((a' : ℝ) * N - b' * M)| ≤ B * e := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul hbB hab' (abs_nonneg _) hB0
          calc _ ≤ |(b' : ℝ) * ((a : ℝ) * N - b * M)| +
                |(b : ℝ) * ((a' : ℝ) * N - b' * M)| := abs_sub _ _
            _ ≤ 2 * B * e := by linarith
        rw [abs_mul, abs_of_pos hN0] at hbound
        nlinarith
      have hz' : a * b' = a' * b := by
        have : ((a : ℤ) * b' : ℤ) = a' * b := by omega
        exact_mod_cast this
      obtain ⟨rfl, rfl⟩ := idx_coprime_unique ha hab hc hz'
      refine ⟨g0, ?_, by rw [← hkg, ← hlg]⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hg0 : g0 ≠ 0 := by
        rintro rfl
        simp only [zero_mul] at hkg
        exact hk hkg
      have h1 : |k| = |g0| * a := by
        rw [hkg, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ a)]
      have h2 : |l| = |g0| * b := by
        rw [hlg, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ b)]
      refine ⟨⟨?_, ?_⟩, hg0, by rw [← h1]; exact hkN, by rw [← h2]; exact hlN⟩
      · have : |g0| ≤ |g0| * a := le_mul_of_one_le_right (abs_nonneg _) haZ
        have := neg_abs_le g0
        nlinarith [abs_nonneg g0]
      · have : |g0| ≤ |g0| * a := le_mul_of_one_le_right (abs_nonneg _) haZ
        have := le_abs_self g0
        nlinarith [abs_nonneg g0]
    · rintro ⟨κ, hκ, hκkl⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at hκ
      obtain ⟨⟨hκ1, hκ2⟩, hκ0, hκa, hκb⟩ := hκ
      have hk : k = κ * a := (Prod.ext_iff.1 hκkl).1.symm
      have hl : l = -(κ * b) := (Prod.ext_iff.1 hκkl).2.symm
      have h1 : |k| = |κ| * a := by
        rw [hk, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ a)]
      have h2 : |l| = |κ| * b := by
        rw [hl, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ b)]
      have hk0 : k ≠ 0 := by
        rw [hk]; exact mul_ne_zero hκ0 (by omega)
      have hl0 : l ≠ 0 := by
        rw [hl]; exact neg_ne_zero.2 (mul_ne_zero hκ0 (by omega))
      have hkN : |k| ≤ N0 := by rw [h1]; exact hκa
      have hlN : |l| ≤ N0 := by rw [h2]; exact hκb
      refine ⟨⟨⟨hk0, hkN⟩, hl0, hlN⟩, ?_⟩
      have hκN : |κ| ≤ N0 := by
        have : |κ| ≤ |κ| * a := le_mul_of_one_le_right (abs_nonneg _) haZ
        omega
      have hκR : |(κ : ℝ)| ≤ N0 := by exact_mod_cast hκN
      have hval : (k : ℝ) * N + l * M = κ * ((a : ℝ) * N - b * M) := by
        rw [hk, hl]; push_cast; ring
      have hlt : |(k : ℝ) * N + l * M| < Λ := by
        rw [hval, abs_mul]
        calc |(κ : ℝ)| * |(a : ℝ) * N - b * M| ≤ N0 * e :=
              mul_le_mul hκR hm (abs_nonneg _) (Nat.cast_nonneg _)
          _ ≤ B * e := mul_le_mul_of_nonneg_right hB he.le
          _ < Λ := by nlinarith
      rcases H k l hkN hlN with h | h
      · exact h
      · exact absurd hlt (not_lt.2 h)
  · intro x _ y _ hxy
    have := (Prod.ext_iff.1 hxy).1
    simp only at this
    exact mul_right_cancel₀ (by omega : (a : ℤ) ≠ 0) this

end Singmaster

end

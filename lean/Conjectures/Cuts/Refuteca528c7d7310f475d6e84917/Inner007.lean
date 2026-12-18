import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Inner006
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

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

open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta Real

noncomputable def small_dphase (N M : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  -(N / t ^ 2) - M * (j * t ^ (j - 1)) / (t ^ j) ^ 2

theorem small_hasDerivAt_phase (N M : ℝ) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (phaseF N M j) (small_dphase N M j t) t := by
  have h1 : HasDerivAt (fun t : ℝ => N * t⁻¹) (N * (-(t ^ 2)⁻¹)) t := by
    simpa using (hasDerivAt_inv ht.ne').const_mul N
  have h2 : HasDerivAt (fun t : ℝ => M * (t ^ j)⁻¹)
      (M * (-(↑j * t ^ (j - 1)) / (t ^ j) ^ 2)) t :=
    ((hasDerivAt_pow j t).inv (pow_ne_zero _ ht.ne')).const_mul M
  convert h1.add h2 using 1
  · ext s; simp [phaseF, div_eq_mul_inv]
  · simp only [small_dphase]; ring

theorem small_hasDerivAt_eC (N M : ℝ) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => eC (phaseF N M j s))
      (2 * π * Complex.I * (small_dphase N M j t : ℂ) * eC (phaseF N M j t)) t := by
  have h := ((small_hasDerivAt_phase N M j ht).ofReal_comp.const_mul
    (2 * π * Complex.I)).cexp
  have h' : HasDerivAt (fun s : ℝ => eC (phaseF N M j s)) _ t := h
  refine h'.congr_deriv ?_
  have : eC (phaseF N M j t) = Complex.exp (2 * π * Complex.I * (phaseF N M j t : ℂ)) := rfl
  rw [this]; ring

theorem small_abs_dphase_le (N M : ℝ) {j : ℕ} (hj : 1 ≤ j) {P t : ℝ} (hP : 0 < P) (ht : P ≤ t) :
    |small_dphase N M j t| ≤ j * sizeF P N M j / P := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have ht0 : 0 < t := hP.trans_le ht
  have e : small_dphase N M (i + 1) t = -(N / t ^ 2) - M * (i + 1) / t ^ (i + 2) := by
    have h3 : (t ^ (i + 1)) ^ 2 = t ^ i * t ^ (i + 2) := by ring
    simp only [small_dphase, Nat.add_sub_cancel]
    rw [h3, show M * (((i + 1 : ℕ) : ℝ) * t ^ i) = t ^ i * (M * (i + 1)) by push_cast; ring,
      mul_div_mul_left _ _ (pow_ne_zero _ ht0.ne')]
  rw [e]
  have h1 : |N| / t ^ 2 ≤ (i + 1 : ℝ) * (|N| / P) / P := by
    have : |N| / t ^ 2 ≤ |N| / P ^ 2 := by gcongr
    refine this.trans ?_
    have h5 : |N| / P ^ 2 = (|N| / P) / P := by field_simp
    rw [h5]
    refine div_le_div_of_nonneg_right ?_ hP.le
    exact le_mul_of_one_le_left (by positivity) (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
  have h2 : |M| * (i + 1) / t ^ (i + 2) ≤ (i + 1 : ℝ) * (|M| / P ^ (i + 1)) / P := by
    have : |M| * (i + 1) / t ^ (i + 2) ≤ |M| * (i + 1) / P ^ (i + 2) := by gcongr
    refine this.trans (le_of_eq ?_)
    field_simp
    ring
  have h3 : (((i + 1 : ℕ) : ℝ)) = (i + 1 : ℝ) := by push_cast; ring
  calc |-(N / t ^ 2) - M * (i + 1) / t ^ (i + 2)|
      ≤ |-(N / t ^ 2)| + |M * (i + 1) / t ^ (i + 2)| := abs_sub _ _
    _ = |N| / t ^ 2 + |M| * (i + 1) / t ^ (i + 2) := by
        rw [abs_neg, abs_div, abs_div, abs_mul, abs_of_pos (pow_pos ht0 2),
          abs_of_pos (pow_pos ht0 (i + 2)), abs_of_pos (by positivity : (0 : ℝ) < i + 1)]
    _ ≤ (i + 1 : ℝ) * (|N| / P) / P + (i + 1 : ℝ) * (|M| / P ^ (i + 1)) / P := add_le_add h1 h2
    _ = ((i + 1 : ℕ) : ℝ) * sizeF P N M (i + 1) / P := by
        rw [sizeF, h3]; ring

noncomputable def small_dG (N M : ℝ) (j : ℕ) (t : ℝ) : ℂ :=
  2 * π * Complex.I * (small_dphase N M j t : ℂ) * eC (phaseF N M j t)

theorem small_continuousOn_dG (N M : ℝ) (j : ℕ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (small_dG N M j) (Set.Icc a b) := by
  have h1 : ContinuousOn (small_dphase N M j) (Set.Icc a b) := by
    unfold small_dphase
    refine ContinuousOn.sub ?_ ?_
    · refine (continuousOn_const.div (continuousOn_id.pow 2) fun t ht => ?_).neg
      exact pow_ne_zero _ (ha.trans_le ht.1).ne'
    · have hf : ContinuousOn (fun t : ℝ => M * (j * t ^ (j - 1))) (Set.Icc a b) := by fun_prop
      have hg : ContinuousOn (fun t : ℝ => (t ^ j) ^ 2) (Set.Icc a b) := by fun_prop
      refine hf.div hg fun t ht => ?_
      change (t ^ j) ^ 2 ≠ 0
      exact pow_ne_zero _ (pow_ne_zero _ (ha.trans_le ht.1).ne')
  have h2 : ContinuousOn (fun t => eC (phaseF N M j t)) (Set.Icc a b) := by
    have : ContinuousOn (phaseF N M j) (Set.Icc a b) := by
      unfold phaseF
      refine ContinuousOn.add ?_ ?_
      · exact continuousOn_const.div continuousOn_id fun t ht => (ha.trans_le ht.1).ne'
      · exact continuousOn_const.div (continuousOn_id.pow j) fun t ht =>
          pow_ne_zero _ (ha.trans_le ht.1).ne'
    unfold eC
    fun_prop
  unfold small_dG
  exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn h1)).mul h2

theorem small_diff (N M : ℝ) (j : ℕ) {P b : ℝ} (hP : 0 < P) (hb : P ≤ b) :
    ∑ k ∈ Finset.Ioc ⌊P⌋₊ ⌊b⌋₊, eC (phaseF N M j k) * ((Λ k : ℝ) : ℂ) -
      ∫ t in P..b, eC (phaseF N M j t) =
    eC (phaseF N M j b) * ((Chebyshev.psi b - b : ℝ) : ℂ) -
      eC (phaseF N M j P) * ((Chebyshev.psi P - P : ℝ) : ℂ) -
      ∫ t in P..b, small_dG N M j t * ((Chebyshev.psi t - t : ℝ) : ℂ) := by
  set G : ℝ → ℂ := fun t => eC (phaseF N M j t) with hG
  have hd : ∀ t ∈ Set.Icc P b, HasDerivAt G (small_dG N M j t) t := fun t ht =>
    small_hasDerivAt_eC N M j (hP.trans_le ht.1)
  have hcont := small_continuousOn_dG N M j (b := b) hP
  have hint : MeasureTheory.IntegrableOn (deriv G) (Set.Icc P b) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  have hA := sum_mul_eq_sub_sub_integral_mul (fun k : ℕ => ((Λ k : ℝ) : ℂ)) hP.le hb
    (fun t ht => (hd t ht).differentiableAt) hint
  have hψ : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, ((Λ k : ℝ) : ℂ) = ((Chebyshev.psi t : ℝ) : ℂ) := by
    intro t
    rw [Chebyshev.psi_eq_sum_Icc]
    push_cast
    rfl
  simp only [hψ] at hA
  have hI : ∫ t in Set.Ioc P b, deriv G t * ((Chebyshev.psi t : ℝ) : ℂ) =
      ∫ t in P..b, small_dG N M j t * ((Chebyshev.psi t : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hb]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [(hd t (Set.Ioc_subset_Icc_self ht)).deriv]
  rw [hI] at hA
  have hcu : ContinuousOn (small_dG N M j) (Set.uIcc P b) := by
    rwa [Set.uIcc_of_le hb]
  have hψint : IntervalIntegrable (fun t : ℝ => ((Chebyshev.psi t : ℝ) : ℂ))
      MeasureTheory.volume P b := by
    have : IntervalIntegrable Chebyshev.psi MeasureTheory.volume P b :=
      Chebyshev.psi_mono.intervalIntegrable
    rw [intervalIntegrable_iff] at this ⊢
    exact this.ofReal
  have hi1 : IntervalIntegrable (fun t : ℝ => small_dG N M j t * ((Chebyshev.psi t : ℝ) : ℂ))
      MeasureTheory.volume P b := hψint.continuousOn_mul hcu
  have hid : ContinuousOn (fun t : ℝ => (t : ℂ)) (Set.uIcc P b) := by fun_prop
  have hi2 : IntervalIntegrable (fun t : ℝ => small_dG N M j t * (t : ℂ))
      MeasureTheory.volume P b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact hcu.mul hid

  have hH : ∀ t ∈ Set.uIcc P b, HasDerivAt (fun s : ℝ => (s : ℂ) * G s)
      (1 * G t + (t : ℂ) * small_dG N M j t) t := by
    intro t ht
    rw [Set.uIcc_of_le hb] at ht
    exact (hasDerivAt_id' t).ofReal_comp.mul (hd t ht)
  have hGc : ContinuousOn G (Set.uIcc P b) := by
    rw [Set.uIcc_of_le hb]
    intro t ht
    exact (hd t ht).continuousAt.continuousWithinAt
  have hi3 : IntervalIntegrable (fun t : ℝ => 1 * G t + (t : ℂ) * small_dG N M j t)
      MeasureTheory.volume P b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (continuousOn_const.mul hGc).add (hid.mul hcu)
  have hP1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hH hi3
  rw [intervalIntegral.integral_add (hGc.intervalIntegrable.const_mul 1)
    (hid.intervalIntegrable.mul_continuousOn hcu)] at hP1
  have hsub : ∫ t in P..b, small_dG N M j t * ((Chebyshev.psi t - t : ℝ) : ℂ) =
      (∫ t in P..b, small_dG N M j t * ((Chebyshev.psi t : ℝ) : ℂ)) -
        ∫ t in P..b, (t : ℂ) * small_dG N M j t := by
    rw [← intervalIntegral.integral_sub hi1 (by simpa only [mul_comm] using hi2)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    push_cast
    ring
  rw [hsub]
  simp only [one_mul] at hP1
  have hGint : intervalIntegral G P b MeasureTheory.volume = ∫ t in P..b, G t := rfl
  rw [hGint]
  push_cast
  linear_combination hA - hP1

theorem small_norm_dG (N M : ℝ) (j : ℕ) (t : ℝ) :
    ‖small_dG N M j t‖ = 2 * π * |small_dphase N M j t| := by
  unfold small_dG
  rw [norm_mul, norm_eC, mul_one, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  simp [abs_of_pos Real.pi_pos]

theorem small_norm_Icc_sub_Ioc (f : ℕ → ℂ) (P : ℝ) (B : ℕ) :
    ‖∑ n ∈ Finset.Icc ⌈P⌉₊ B, f n - ∑ n ∈ Finset.Ioc ⌊P⌋₊ B, f n‖ ≤ ‖f ⌊P⌋₊‖ := by
  have hsub : Finset.Ioc ⌊P⌋₊ B ⊆ Finset.Icc ⌈P⌉₊ B := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    rw [Finset.mem_Icc]
    refine ⟨?_, hk.2⟩
    have := Nat.ceil_le_floor_add_one P
    omega
  have hs := Finset.sum_sdiff hsub (f := f)
  have : ∑ n ∈ Finset.Icc ⌈P⌉₊ B, f n - ∑ n ∈ Finset.Ioc ⌊P⌋₊ B, f n =
      ∑ n ∈ Finset.Icc ⌈P⌉₊ B \ Finset.Ioc ⌊P⌋₊ B, f n := by
    rw [← hs]; ring
  rw [this]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.Icc ⌈P⌉₊ B \ Finset.Ioc ⌊P⌋₊ B, ‖f n‖ ≤ ∑ n ∈ {⌊P⌋₊}, ‖f n‖ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
        intro k hk
        rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc] at hk
        rw [Finset.mem_singleton]
        have := Nat.floor_le_ceil P
        omega
    _ = ‖f ⌊P⌋₊‖ := Finset.sum_singleton _ _

theorem smallF (T A : ℝ) (hT : 0 ≤ T) (hA : 0 ≤ A) :
    ∃ C P₁ : ℝ, 0 ≤ C ∧ ∀ (P N M : ℝ) (j : ℕ), P₁ ≤ P → 1 ≤ j →
      (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ) → sizeF P N M j ≤ Real.log P ^ T →
      ‖winSum P N M j Λ - phaseInt P N M j‖ ≤ C * P / Real.log P ^ A := by
  obtain ⟨Cψ, hCψ⟩ := abs_psi_sub_self_le (A := A + T) (by linarith)
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop (A + 1) one_pos).bound one_pos)
  refine ⟨1 + 4 * |Cψ| + 4 * π * |Cψ|, max 3 P₀, by positivity, fun P N M j hP hj hjl hF => ?_⟩
  have hP3 : 3 ≤ P := (le_max_left _ _).trans hP
  have hP0 : 0 < P := by linarith
  set ℓ := Real.log P with hℓdef
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓdef, Real.le_log_iff_exp_le hP0]
    exact Real.exp_one_lt_d9.le.trans (by norm_num; linarith)
  have hℓ0 : 0 < ℓ := by linarith
  have hlogP : ℓ ^ (A + 1) ≤ P := by
    have := hP₀ P ((le_max_right _ _).trans hP)
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hℓ0.le _), one_mul, Real.rpow_one,
      Real.norm_of_nonneg hP0.le] at this
  have hLdef : winLen P = P / ℓ ^ (100 : ℝ) := rfl
  have hℓ100 : 1 ≤ ℓ ^ (100 : ℝ) := Real.one_le_rpow hℓ1 (by norm_num)
  have hL0 : 0 ≤ winLen P := winLen_nonneg (by linarith)
  have hLP : winLen P ≤ P := by
    rw [hLdef]; exact div_le_self hP0.le hℓ100
  set b := P + winLen P with hbdef
  have hPb : P ≤ b := by linarith
  have hb2 : b ≤ 2 * P := by linarith

  have hψ : ∀ x ∈ Set.Icc P b, |Chebyshev.psi x - x| ≤ 2 * |Cψ| * P / ℓ ^ (A + T) := by
    intro x hx
    have hx2 : 2 ≤ x := by linarith [hx.1]
    have h1 := hCψ x hx2
    have hlx : ℓ ≤ Real.log x := Real.log_le_log hP0 hx.1
    have hlA : ℓ ^ (A + T) ≤ Real.log x ^ (A + T) := Real.rpow_le_rpow hℓ0.le hlx (by linarith)
    have hlA0 : 0 < ℓ ^ (A + T) := Real.rpow_pos_of_pos hℓ0 _
    calc |Chebyshev.psi x - x| ≤ Cψ * x / Real.log x ^ (A + T) := h1
      _ ≤ |Cψ| * x / Real.log x ^ (A + T) := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
            (Real.rpow_nonneg (by linarith [hx.1, Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]) _)
      _ ≤ |Cψ| * x / ℓ ^ (A + T) := by
          apply div_le_div_of_nonneg_left (by positivity) hlA0 hlA
      _ ≤ 2 * |Cψ| * P / ℓ ^ (A + T) := by
          exact div_le_div_of_nonneg_right (by nlinarith [abs_nonneg Cψ, hx.2, hb2]) hlA0.le
  have hℓA0 : 0 < ℓ ^ A := Real.rpow_pos_of_pos hℓ0 _
  have hℓT0 : 0 < ℓ ^ T := Real.rpow_pos_of_pos hℓ0 _
  have hℓ100' : 0 < ℓ ^ (100 : ℝ) := Real.rpow_pos_of_pos hℓ0 _
  have hsplit : ℓ ^ (A + T) = ℓ ^ A * ℓ ^ T := Real.rpow_add hℓ0 _ _
  have hℓA : ℓ ^ A ≤ ℓ ^ (A + T) := Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
  have hF0 : 0 ≤ sizeF P N M j := by unfold sizeF; positivity
  set B := 2 * |Cψ| * P / ℓ ^ (A + T) with hBdef
  have hB : B ≤ 2 * |Cψ| * P / ℓ ^ A :=
    div_le_div_of_nonneg_left (by positivity) hℓA0 hℓA
  have hB0 : 0 ≤ B := by positivity
  have hbd1 : ‖eC (phaseF N M j b) * ((Chebyshev.psi b - b : ℝ) : ℂ)‖ ≤ B := by
    rw [norm_mul, norm_eC, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hψ b ⟨hPb, le_rfl⟩
  have hbd2 : ‖eC (phaseF N M j P) * ((Chebyshev.psi P - P : ℝ) : ℂ)‖ ≤ B := by
    rw [norm_mul, norm_eC, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hψ P ⟨le_rfl, hPb⟩
  have hint : ‖∫ t in P..b, small_dG N M j t * ((Chebyshev.psi t - t : ℝ) : ℂ)‖ ≤
      (2 * π * (j * sizeF P N M j / P) * B) * |b - P| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => ?_)
    rw [Set.uIoc_of_le hPb] at ht
    rw [norm_mul, small_norm_dG, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (small_abs_dphase_le N M hj hP0 ht.1.le) (by positivity)) (hψ t ⟨ht.1.le, ht.2⟩)
      (abs_nonneg _) (by positivity)
  have hjF : (j : ℝ) * sizeF P N M j ≤ ℓ ^ (100 : ℝ) * ℓ ^ T := by
    have h1 : (j : ℝ) ≤ ℓ ^ (100 : ℝ) :=
      hjl.trans (Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num))
    exact mul_le_mul h1 hF hF0 hℓ100'.le
  have hint2 : (2 * π * (j * sizeF P N M j / P) * B) * |b - P| ≤
      4 * π * |Cψ| * P / ℓ ^ A := by
    have hbP : |b - P| = P / ℓ ^ (100 : ℝ) := by
      rw [abs_of_nonneg (by linarith), hbdef, add_sub_cancel_left, hLdef]
    rw [hbP, hBdef]
    have e : 2 * π * (↑j * sizeF P N M j / P) * (2 * |Cψ| * P / ℓ ^ (A + T)) *
        (P / ℓ ^ (100 : ℝ)) =
        4 * π * |Cψ| * ((j : ℝ) * sizeF P N M j) * P / (ℓ ^ (100 : ℝ) * ℓ ^ (A + T)) := by
      field_simp
      ring
    rw [e, hsplit]
    calc 4 * π * |Cψ| * ((j : ℝ) * sizeF P N M j) * P / (ℓ ^ (100 : ℝ) * (ℓ ^ A * ℓ ^ T))
        ≤ 4 * π * |Cψ| * (ℓ ^ (100 : ℝ) * ℓ ^ T) * P / (ℓ ^ (100 : ℝ) * (ℓ ^ A * ℓ ^ T)) := by
          gcongr
      _ = 4 * π * |Cψ| * P / ℓ ^ A := by field_simp
  have hD := small_diff N M j hP0 hPb
  have hDn : ‖∑ k ∈ Finset.Ioc ⌊P⌋₊ ⌊b⌋₊, eC (phaseF N M j k) * ((Λ k : ℝ) : ℂ) -
      ∫ t in P..b, eC (phaseF N M j t)‖ ≤ 4 * |Cψ| * P / ℓ ^ A + 4 * π * |Cψ| * P / ℓ ^ A := by
    rw [hD]
    have := norm_sub_le (eC (phaseF N M j b) * ((Chebyshev.psi b - b : ℝ) : ℂ) -
      eC (phaseF N M j P) * ((Chebyshev.psi P - P : ℝ) : ℂ))
      (∫ t in P..b, small_dG N M j t * ((Chebyshev.psi t - t : ℝ) : ℂ))
    have h2 := norm_sub_le (eC (phaseF N M j b) * ((Chebyshev.psi b - b : ℝ) : ℂ))
      (eC (phaseF N M j P) * ((Chebyshev.psi P - P : ℝ) : ℂ))
    have e : 4 * |Cψ| * P / ℓ ^ A = 2 * |Cψ| * P / ℓ ^ A + 2 * |Cψ| * P / ℓ ^ A := by ring
    rw [e]
    linarith
  have hws : winSum P N M j Λ =
      ∑ n ∈ Finset.Icc ⌈P⌉₊ ⌊b⌋₊, eC (phaseF N M j n) * ((Λ n : ℝ) : ℂ) := by
    unfold winSum intWindow
    exact Finset.sum_congr rfl fun n _ => mul_comm _ _
  have hend := small_norm_Icc_sub_Ioc (fun n : ℕ => eC (phaseF N M j n) * ((Λ n : ℝ) : ℂ)) P ⌊b⌋₊
  have hend2 : ‖eC (phaseF N M j (⌊P⌋₊ : ℕ)) * ((Λ ⌊P⌋₊ : ℝ) : ℂ)‖ ≤ P / ℓ ^ A := by
    rw [norm_mul, norm_eC, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg)]
    have h1 : Λ ⌊P⌋₊ ≤ ℓ := by
      refine vonMangoldt_le_log.trans ?_
      refine Real.log_le_log ?_ (Nat.floor_le hP0.le)
      exact_mod_cast Nat.floor_pos.2 (by linarith)
    refine h1.trans ?_
    rw [le_div_iff₀ hℓA0]
    calc ℓ * ℓ ^ A = ℓ ^ (A + 1) := by
          rw [Real.rpow_add hℓ0, Real.rpow_one]; ring
      _ ≤ P := hlogP
  have htot := norm_sub_le_norm_sub_add_norm_sub (winSum P N M j Λ)
    (∑ k ∈ Finset.Ioc ⌊P⌋₊ ⌊b⌋₊, eC (phaseF N M j k) * ((Λ k : ℝ) : ℂ))
    (phaseInt P N M j)
  have hpi : phaseInt P N M j = ∫ t in P..b, eC (phaseF N M j t) := rfl
  rw [← hws] at hend
  rw [hpi] at htot
  have hfin : (1 + 4 * |Cψ| + 4 * π * |Cψ|) * P / ℓ ^ A =
      P / ℓ ^ A + 4 * |Cψ| * P / ℓ ^ A + 4 * π * |Cψ| * P / ℓ ^ A := by ring
  rw [hfin, hpi]
  linarith

end Singmaster

end

section

namespace Singmaster

open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem avg_alg (w : ℕ) (ℓ δ L Q E₀ T τ : ℝ) (z I : ℂ) (hℓ : 0 < ℓ) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ ℓ / 3) (hQ : 0 ≤ Q) (hE : 0 ≤ E₀) (hτ : τ ≤ 1) (hL : 0 < L)
    (hI : ‖I‖ ≤ L) (h1 : ‖(ℓ : ℂ) * z - I‖ ≤ Q + w * δ + E₀)
    (hT1 : |T - L| ≤ E₀ + Q) (hT2 : w * ℓ ≤ T) (hT3 : T ≤ w * (ℓ + δ))
    (hs : 4 * (Q + E₀ + 2 * L * δ / ℓ) ≤ τ * L) :
    ‖(w : ℂ)⁻¹ * z - (L : ℂ)⁻¹ * I‖ ≤ τ := by
  have hτ0 : 0 ≤ τ := by
    by_contra h
    replace h := lt_of_not_ge h
    have : τ * L < 0 := mul_neg_of_neg_of_pos h hL
    have : 0 ≤ 4 * (Q + E₀ + 2 * L * δ / ℓ) := by positivity
    linarith
  have hQE : Q + E₀ ≤ L / 4 := by
    have h2 : 0 ≤ 2 * L * δ / ℓ := by positivity
    have : τ * L ≤ L := by nlinarith
    linarith
  have hTl := (abs_le.1 hT1)
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w

  have hwδ : (w : ℝ) * δ ≤ T / 3 := by
    have : (w : ℝ) * δ * ℓ ≤ (T / 3) * ℓ := by
      nlinarith [mul_nonneg hw0 hδ0]
    exact le_of_mul_le_mul_right this hℓ
  set D : ℝ := w * ℓ with hD
  have hDL : L / 2 ≤ D := by nlinarith
  have hDpos : 0 < D := by linarith
  have hwpos : (0 : ℝ) < w := by
    rcases hw0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hD; simp [hD] at hDpos
  have hwle : (w : ℝ) ≤ 2 * L / ℓ := by
    rw [le_div_iff₀ hℓ]; nlinarith
  have hwδ2 : (w : ℝ) * δ ≤ 2 * L * δ / ℓ := by
    calc (w : ℝ) * δ ≤ (2 * L / ℓ) * δ := by gcongr
      _ = 2 * L * δ / ℓ := by ring
  have hLD : |L - D| ≤ E₀ + Q + w * δ := by
    rw [abs_le]
    constructor <;> nlinarith [hTl.1, hTl.2]
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hwpos.ne'
  have hℓ' : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have heq : (w : ℂ)⁻¹ * z - (L : ℂ)⁻¹ * I =
      ((D : ℝ) : ℂ)⁻¹ * ((ℓ : ℂ) * z - I) +
        ((D : ℝ) : ℂ)⁻¹ * (((L - D : ℝ) : ℂ) * (L : ℂ)⁻¹ * I) := by
    rw [hD]
    push_cast
    field_simp
    ring
  have hnD : ‖((D : ℝ) : ℂ)⁻¹‖ = D⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hDpos.le]
  have hnLD : ‖((L - D : ℝ) : ℂ) * (L : ℂ)⁻¹ * I‖ ≤ |L - D| := by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hL.le, Real.norm_eq_abs]
    calc |L - D| * L⁻¹ * ‖I‖ ≤ |L - D| * L⁻¹ * L := by gcongr
      _ = |L - D| := by field_simp
  have hmain : ‖(w : ℂ)⁻¹ * z - (L : ℂ)⁻¹ * I‖ ≤
      D⁻¹ * (Q + w * δ + E₀) + D⁻¹ * |L - D| := by
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hnD]
    gcongr
  refine hmain.trans ?_
  have hsum : D⁻¹ * (Q + w * δ + E₀) + D⁻¹ * |L - D| =
      (Q + w * δ + E₀ + |L - D|) / D := by ring
  rw [hsum, div_le_iff₀ hDpos]
  have : (Q + w * δ + E₀ + |L - D|) ≤ 2 * (Q + E₀ + 2 * L * δ / ℓ) := by
    nlinarith
  nlinarith

theorem avg_primepower {P : ℝ} (hP : 1 ≤ P) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) * f n -
      ∑ p ∈ (intWindow P).filter Nat.Prime, ((Real.log p : ℝ) : ℂ) * f p‖ ≤
    2 * Real.sqrt (P + winLen P) * Real.log (P + winLen P) := by
  classical
  have hL := winLen_nonneg hP
  rw [← Finset.sum_filter_add_sum_filter_not (intWindow P) Nat.Prime]
  have h1 : ∑ n ∈ (intWindow P).filter Nat.Prime, ((Λ n : ℝ) : ℂ) * f n =
      ∑ p ∈ (intWindow P).filter Nat.Prime, ((Real.log p : ℝ) : ℂ) * f p :=
    Finset.sum_congr rfl fun p hp => by
      rw [vonMangoldt_apply_prime (Finset.mem_filter.1 hp).2]
  rw [h1, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  have hsub : (intWindow P).filter (fun n => ¬ Nat.Prime n) ⊆
      (Finset.Ioc 0 ⌊P + winLen P⌋₊).filter (fun n => ¬ Nat.Prime n) := by
    refine Finset.filter_subset_filter _ fun n hn => ?_
    have := (mem_intWindow hP).1 hn
    rw [Finset.mem_Ioc]
    refine ⟨?_, Nat.le_floor this.2⟩
    have : (0 : ℝ) < n := by linarith [this.1]
    exact_mod_cast this
  calc ∑ n ∈ (intWindow P).filter (fun n => ¬ Nat.Prime n), ‖((Λ n : ℝ) : ℂ) * f n‖
      ≤ ∑ n ∈ (intWindow P).filter (fun n => ¬ Nat.Prime n), Λ n :=
        Finset.sum_le_sum fun n _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
          exact mul_le_of_le_one_right vonMangoldt_nonneg (hf n)
    _ ≤ ∑ n ∈ (Finset.Ioc 0 ⌊P + winLen P⌋₊).filter (fun n => ¬ Nat.Prime n), Λ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => vonMangoldt_nonneg
    _ = Chebyshev.psi (P + winLen P) - Chebyshev.theta (P + winLen P) :=
        (Chebyshev.psi_sub_theta_eq_sum_not_prime _).symm
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by linarith)

theorem avg_weight {P : ℝ} (hP : 1 ≤ P) {p : ℕ} (hp : p ∈ intWindow P) :
    Real.log P ≤ Real.log p ∧ Real.log p ≤ Real.log P + winLen P / P := by
  have h := (mem_intWindow hP).1 hp
  have hP0 : 0 < P := by linarith
  have hp0 : (0 : ℝ) < p := by linarith [h.1]
  refine ⟨Real.log_le_log hP0 h.1, ?_⟩
  have h2 : Real.log p - Real.log P = Real.log (p / P) := (Real.log_div hp0.ne' hP0.ne').symm
  have h3 := Real.log_le_sub_one_of_pos (div_pos hp0 hP0)
  have h4 : (p : ℝ) / P ≤ (P + winLen P) / P := by gcongr; exact h.2
  have h5 : (P + winLen P) / P = 1 + winLen P / P := by field_simp
  linarith

theorem avg_eventually (K : ℝ) (n : ℕ) : ∃ P₀ : ℝ, ∀ P, P₀ ≤ P →
    K ≤ Real.log P ∧ 32 * Real.log P ^ n ≤ Real.sqrt P := by
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ 32 * 2 ^ n * c = 1 :=
    ⟨1 / (32 * 2 ^ n), by positivity, by field_simp⟩
  have h0 := (Real.isLittleO_pow_log_id_atTop (n := n)).bound hc0
  have h1 : ∀ᶠ s : ℝ in Filter.atTop, Real.log s ^ n ≤ c * s := by
    filter_upwards [h0, Filter.eventually_ge_atTop 0] with s hs h0
    have := (le_abs_self (Real.log s ^ n)).trans (by simpa [abs_of_nonneg h0] using hs)
    exact this
  have h2 := Real.tendsto_sqrt_atTop.eventually h1
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.1
    (h2.and ((Filter.eventually_ge_atTop (Real.exp K)).and (Filter.eventually_gt_atTop 0)))
  refine ⟨P₀, fun P hP => ?_⟩
  obtain ⟨hA, hB, hC⟩ := hP₀ P hP
  refine ⟨(Real.le_log_iff_exp_le hC).2 hB, ?_⟩
  have hlog : Real.log P = 2 * Real.log (Real.sqrt P) := by
    rw [Real.log_sqrt hC.le]; ring
  rw [hlog, mul_pow]
  calc 32 * (2 ^ n * Real.log (Real.sqrt P) ^ n)
      ≤ 32 * (2 ^ n * (c * Real.sqrt P)) := by gcongr
    _ = (32 * 2 ^ n * c) * Real.sqrt P := by ring
    _ = Real.sqrt P := by rw [hc, one_mul]

set_option maxRecDepth 4000 in

theorem avg_of_lambda (C : ℝ) :
    ∃ P₂ : ℝ, ∀ (P : ℝ) (u : ℝ → ℝ), P₂ ≤ P →
      ‖∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) * eC (u n) - ∫ t in P..(P + winLen P), eC (u t)‖ ≤
        C * P / Real.log P ^ (202 : ℝ) →
      ‖∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) - ((winLen P : ℝ) : ℂ)‖ ≤
        C * P / Real.log P ^ (202 : ℝ) →
      ‖((primeWindow P).card : ℂ)⁻¹ * ∑ p ∈ primeWindow P, eC (u p) -
        ((winLen P : ℝ) : ℂ)⁻¹ * ∫ t in P..(P + winLen P), eC (u t)‖ ≤
        1 / (2 * Real.log P ^ (99 : ℝ)) := by
  obtain ⟨P₀, hP₀⟩ := avg_eventually (32 + |C|) 203
  refine ⟨P₀, fun P u hP hU hΛ => ?_⟩
  obtain ⟨hlog, hsq⟩ := hP₀ P hP
  have e100 : Real.log P ^ (100 : ℝ) = Real.log P ^ 100 := by
    exact_mod_cast Real.rpow_natCast (Real.log P) 100
  have e202 : Real.log P ^ (202 : ℝ) = Real.log P ^ 202 := by
    exact_mod_cast Real.rpow_natCast (Real.log P) 202
  have e99 : Real.log P ^ (99 : ℝ) = Real.log P ^ 99 := by
    exact_mod_cast Real.rpow_natCast (Real.log P) 99
  rw [e202] at hU hΛ
  rw [e99]
  have hLeq : winLen P = P / Real.log P ^ 100 := by rw [winLen, e100]
  set ℓ := Real.log P with hℓ
  have hℓ32 : 32 + |C| ≤ ℓ := hlog
  have hℓ1 : 1 ≤ ℓ := by linarith [abs_nonneg C]
  have hℓ0 : 0 < ℓ := by linarith
  have hP0 : 0 < P := by
    refine Real.sqrt_pos.1 (lt_of_lt_of_le ?_ hsq)
    positivity
  have hP1 : 1 < P := (Real.log_pos_iff hP0.le).1 (by linarith)
  have hd1 : 1 ≤ ℓ ^ 100 := one_le_pow₀ hℓ1
  have hLP : winLen P ≤ P := by rw [hLeq]; exact div_le_self hP0.le hd1
  have hL0 : 0 < winLen P := by rw [hLeq]; positivity
  have hδ0 : 0 ≤ winLen P / P := div_nonneg hL0.le hP0.le
  have hδeq : winLen P / P = 1 / ℓ ^ 100 := by rw [hLeq]; field_simp
  set Q : ℝ := 2 * Real.sqrt (P + winLen P) * Real.log (P + winLen P) with hQdef
  have hlog2 : Real.log (P + winLen P) ≤ 2 * ℓ := by
    have h1 : Real.log (P + winLen P) ≤ Real.log (2 * P) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hP0.ne', ← hℓ] at h1
    have := Real.log_two_lt_d9
    linarith
  have hsqrt : Real.sqrt (P + winLen P) ≤ 2 * Real.sqrt P := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hP0.le]
    nlinarith
  have hlogn : 0 ≤ Real.log (P + winLen P) := Real.log_nonneg (by linarith)
  have hQ0 : 0 ≤ Q := mul_nonneg (by positivity) hlogn
  have hQle : Q ≤ P / (4 * ℓ ^ 202) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : Q ≤ 8 * Real.sqrt P * ℓ :=
      calc Q = 2 * Real.sqrt (P + winLen P) * Real.log (P + winLen P) := rfl
        _ ≤ 2 * (2 * Real.sqrt P) * (2 * ℓ) := by gcongr
        _ = 8 * Real.sqrt P * ℓ := by ring
    calc Q * (4 * ℓ ^ 202) ≤ 8 * Real.sqrt P * ℓ * (4 * ℓ ^ 202) := by gcongr
      _ = Real.sqrt P * (32 * ℓ ^ 203) := by ring
      _ ≤ Real.sqrt P * Real.sqrt P := by gcongr
      _ = P := Real.mul_self_sqrt hP0.le
  have hs : 4 * (Q + C * P / ℓ ^ 202 + 2 * winLen P * (winLen P / P) / ℓ) ≤
      1 / (2 * ℓ ^ 99) * winLen P := by
    rw [hδeq, hLeq]
    have hm : 0 < P / ℓ ^ 202 := by positivity
    have hC : C ≤ |C| := le_abs_self C
    have hc : 1 + 4 * C + 8 * ℓ ≤ ℓ ^ 3 / 2 := by
      have h2 : 1024 ≤ ℓ ^ 2 := by nlinarith [abs_nonneg C]
      have h3 : 1024 * ℓ ≤ ℓ ^ 3 := by nlinarith
      linarith [abs_nonneg C]
    have e1 : C * P / ℓ ^ 202 = C * (P / ℓ ^ 202) := by ring
    have e2 : 2 * (P / ℓ ^ 100) * (1 / ℓ ^ 100) / ℓ = 2 * (P / ℓ ^ 202) * ℓ := by
      field_simp
    have e3 : 1 / (2 * ℓ ^ 99) * (P / ℓ ^ 100) = (P / ℓ ^ 202) * ℓ ^ 3 / 2 := by
      field_simp
    have hQ' : Q ≤ (P / ℓ ^ 202) / 4 := by
      refine hQle.trans (le_of_eq ?_)
      field_simp
    rw [e1, e2, e3]
    nlinarith [mul_le_mul_of_nonneg_left hc hm.le]
  rw [primeWindow_eq]
  set W := (intWindow P).filter Nat.Prime with hW
  have hτ1 : 1 / (2 * ℓ ^ 99) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := one_le_pow₀ (n := 99) hℓ1
    linarith
  have hE0 : 0 ≤ C * P / ℓ ^ 202 := (norm_nonneg _).trans hΛ
  have hS : ‖∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) * (fun _ => (1 : ℂ)) n -
      ∑ p ∈ W, ((Real.log p : ℝ) : ℂ) * (fun _ => (1 : ℂ)) p‖ ≤ Q :=
    avg_primepower hP1.le (fun _ => (1 : ℂ)) (by simp)
  have hV : ‖∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) * eC (u n) -
      ∑ p ∈ W, ((Real.log p : ℝ) : ℂ) * eC (u p)‖ ≤ Q :=
    avg_primepower hP1.le (fun n => eC (u n)) (fun n => (norm_eC _).le)
  have hz : (ℓ : ℂ) * ∑ p ∈ W, eC (u p) - ∑ p ∈ W, ((Real.log p : ℝ) : ℂ) * eC (u p) =
      ∑ p ∈ W, ((ℓ - Real.log p : ℝ) : ℂ) * eC (u p) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by push_cast; ring
  have ha : ‖∑ p ∈ W, ((ℓ - Real.log p : ℝ) : ℂ) * eC (u p)‖ ≤ W.card * (winLen P / P) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ W, ‖((ℓ - Real.log p : ℝ) : ℂ) * eC (u p)‖ ≤ ∑ p ∈ W, (winLen P / P) :=
          Finset.sum_le_sum fun p hp => by
            have hw := avg_weight hP1.le (Finset.mem_filter.1 hp).1
            rw [norm_mul, Complex.norm_real, norm_eC, mul_one, Real.norm_eq_abs, abs_le]
            constructor <;> linarith [hw.1, hw.2]
      _ = W.card * (winLen P / P) := by rw [Finset.sum_const, nsmul_eq_mul]
  refine avg_alg W.card ℓ (winLen P / P) (winLen P) Q (C * P / ℓ ^ 202)
    (∑ p ∈ W, Real.log p) _ _ _ hℓ0 hδ0 ?_ hQ0 hE0 hτ1 hL0 ?_ ?_ ?_ ?_ ?_ hs
  · rw [hδeq]
    have : 1 / ℓ ^ 100 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hd1
    linarith [abs_nonneg C]
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := P) (b := P + winLen P)
      (C := 1) (f := fun t => eC (u t)) (fun t _ => (norm_eC _).le)
    simpa [abs_of_nonneg hL0.le] using this
  · have hsplit : (ℓ : ℂ) * ∑ p ∈ W, eC (u p) - ∫ t in P..(P + winLen P), eC (u t) =
        ((ℓ : ℂ) * ∑ p ∈ W, eC (u p) - ∑ p ∈ W, ((Real.log p : ℝ) : ℂ) * eC (u p)) +
        (∑ p ∈ W, ((Real.log p : ℝ) : ℂ) * eC (u p) -
          ∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) * eC (u n)) +
        (∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) * eC (u n) -
          ∫ t in P..(P + winLen P), eC (u t)) := by ring
    rw [hsplit, hz]
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le (∑ p ∈ W, ((ℓ - Real.log p : ℝ) : ℂ) * eC (u p))
      (∑ p ∈ W, ((Real.log p : ℝ) : ℂ) * eC (u p) -
          ∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) * eC (u n))
    rw [norm_sub_rev (∑ p ∈ W, _)] at this
    linarith
  · have hΛ' : |∑ n ∈ intWindow P, Λ n - winLen P| ≤ C * P / ℓ ^ 202 := by
      have h1 : ((∑ n ∈ intWindow P, Λ n - winLen P : ℝ) : ℂ) =
          ∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) - ((winLen P : ℝ) : ℂ) := by push_cast; rfl
      rw [← Real.norm_eq_abs, ← Complex.norm_real, h1]
      exact hΛ
    have hS' : |∑ n ∈ intWindow P, Λ n - ∑ p ∈ W, Real.log p| ≤ Q := by
      have h1 : ((∑ n ∈ intWindow P, Λ n - ∑ p ∈ W, Real.log p : ℝ) : ℂ) =
          ∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) * (fun _ => (1 : ℂ)) n -
          ∑ p ∈ W, ((Real.log p : ℝ) : ℂ) * (fun _ => (1 : ℂ)) p := by
        push_cast; simp
      rw [← Real.norm_eq_abs, ← Complex.norm_real, h1]
      exact hS
    rw [abs_le] at hΛ' hS' ⊢
    constructor <;> linarith [hΛ'.1, hΛ'.2, hS'.1, hS'.2]
  · have := Finset.card_nsmul_le_sum W (fun p => Real.log p) ℓ
      (fun p hp => (avg_weight hP1.le (Finset.mem_filter.1 hp).1).1)
    simpa [nsmul_eq_mul] using this
  · have := Finset.sum_le_card_nsmul W (fun p => Real.log p) (ℓ + winLen P / P)
      (fun p hp => (avg_weight hP1.le (Finset.mem_filter.1 hp).1).2)
    rw [nsmul_eq_mul] at this
    exact this

end Singmaster

end

section

namespace Singmaster

open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem t1_one_le_log {P : ℝ} (hP : 8 ≤ P) : 1 ≤ Real.log P := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem t1_abel (w : ℕ → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw : Monotone w) (u : ℕ → ℂ) (k₀ k₁ : ℕ)
    (S : ℝ) (hS0 : 0 ≤ S)
    (hS : ∀ k ∈ Finset.Icc k₀ k₁, ‖∑ k' ∈ Finset.Icc k₀ k, u k'‖ ≤ S) :
    ‖∑ k ∈ Finset.Icc k₀ k₁, (w k : ℂ) * u k‖ ≤ 2 * w k₁ * S := by
  by_cases hk : k₀ ≤ k₁
  swap
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    have := hw0 k₁
    positivity
  have key : ∀ n, k₀ ≤ n → n ≤ k₁ →
      ‖∑ k ∈ Finset.Icc k₀ n, (w k : ℂ) * u k - (w n : ℂ) * ∑ k ∈ Finset.Icc k₀ n, u k‖ ≤
        S * (w n - w k₀) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro _; simp
    | succ n hn ih =>
      intro hn1
      have ih := ih (by omega)
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      have hS' := hS n (Finset.mem_Icc.2 ⟨hn, by omega⟩)
      have hmono : w n ≤ w (n + 1) := hw (Nat.le_succ n)
      have e : ∑ k ∈ Finset.Icc k₀ n, (w k : ℂ) * u k + (w (n + 1) : ℂ) * u (n + 1) -
          (w (n + 1) : ℂ) * (∑ k ∈ Finset.Icc k₀ n, u k + u (n + 1)) =
          (∑ k ∈ Finset.Icc k₀ n, (w k : ℂ) * u k - (w n : ℂ) * ∑ k ∈ Finset.Icc k₀ n, u k) +
            (((w n - w (n + 1) : ℝ)) : ℂ) * ∑ k ∈ Finset.Icc k₀ n, u k := by
        push_cast; ring
      rw [e]
      calc _ ≤ ‖∑ k ∈ Finset.Icc k₀ n, (w k : ℂ) * u k -
            (w n : ℂ) * ∑ k ∈ Finset.Icc k₀ n, u k‖ +
            ‖(((w n - w (n + 1) : ℝ)) : ℂ) * ∑ k ∈ Finset.Icc k₀ n, u k‖ := norm_add_le _ _
        _ ≤ S * (w n - w k₀) + (w (n + 1) - w n) * S := by
          gcongr
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
          gcongr
          · linarith
        _ = S * (w (n + 1) - w k₀) := by ring
  have h1 := key k₁ hk le_rfl
  have h2 := hS k₁ (Finset.mem_Icc.2 ⟨hk, le_rfl⟩)
  have h3 : ‖(w k₁ : ℂ) * ∑ k ∈ Finset.Icc k₀ k₁, u k‖ ≤ w k₁ * S := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 k₁)]
    exact mul_le_mul_of_nonneg_left h2 (hw0 k₁)
  have h4 := hw0 k₀
  calc ‖∑ k ∈ Finset.Icc k₀ k₁, (w k : ℂ) * u k‖
      = ‖(∑ k ∈ Finset.Icc k₀ k₁, (w k : ℂ) * u k -
          (w k₁ : ℂ) * ∑ k ∈ Finset.Icc k₀ k₁, u k) +
          (w k₁ : ℂ) * ∑ k ∈ Finset.Icc k₀ k₁, u k‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ S * (w k₁ - w k₀) + w k₁ * S := add_le_add h1 h3
    _ ≤ 2 * w k₁ * S := by nlinarith

theorem t1_harm (n : ℕ) : ∑ m ∈ Finset.Icc 1 n, (1 / (m : ℝ)) ≤ 1 + Real.log n := by
  have := harmonic_le_one_add_log n
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
  simpa [one_div] using this

theorem t1_core {ε A c B C P₁ : ℝ} (h : IntSumBound ε A c B C P₁) (hC : 0 ≤ C)
    {P N M : ℝ} {j : ℕ} (hP1 : P₁ ≤ P) (hP : 8 ≤ P) (hj : 2 ≤ j)
    (hjl : (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ))
    (hN : |N| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)))
    (hM : |M| ≤ Real.exp (Real.log P ^ (3 / 2 - ε))) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : (m : ℝ) ≤ P ^ (2 / 3 : ℝ)) {b : ℝ} (hb : b ≤ (P + winLen P) / m) :
    ‖∑ k ∈ Finset.Icc ⌈P / m⌉₊ ⌊b⌋₊, eC (phaseF N M j ((m : ℝ) * k))‖ ≤
      C * (P / m) * ((1 + sizeF P N M j) ^ (-c) * Real.log P ^ (B * A) +
        1 / Real.log P ^ A) := by
  have hP0 : 0 < P := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hF : 0 ≤ sizeF P N M j := add_nonneg (div_nonneg (abs_nonneg _) hP0.le) (div_nonneg (abs_nonneg _) (pow_pos hP0 j).le)
  have hR : 0 ≤ C * (P / m) * ((1 + sizeF P N M j) ^ (-c) * Real.log P ^ (B * A) +
        1 / Real.log P ^ A) := by
    have hl : 0 ≤ Real.log P := by linarith [t1_one_le_log hP]
    have h1 : 0 ≤ (1 + sizeF P N M j) ^ (-c) := Real.rpow_nonneg (by linarith) _
    have h2 : 0 ≤ Real.log P ^ (B * A) := Real.rpow_nonneg hl _
    have h3 : 0 ≤ 1 / Real.log P ^ A := by positivity
    positivity
  by_cases hab : P / m ≤ b
  · have hN' : |N / m| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) := by
      rw [abs_div, abs_of_pos hm0]
      exact (div_le_self (abs_nonneg N) hm1').trans hN
    have hM' : |M / (m : ℝ) ^ j| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) := by
      rw [abs_div, abs_of_pos (pow_pos hm0 j)]
      exact (div_le_self (abs_nonneg M) (one_le_pow₀ hm1')).trans hM
    have h1 : P ^ (1 / 3 : ℝ) ≤ P / m := by
      rw [le_div_iff₀ hm0]
      calc P ^ (1 / 3 : ℝ) * m ≤ P ^ (1 / 3 : ℝ) * P ^ (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hP0.le _)
        _ = P := by rw [← Real.rpow_add hP0]; norm_num
    have h2 : P / m ≤ P := div_le_self hP0.le hm1'
    have h3 : b ≤ P / m + (P / m) / Real.log P ^ (100 : ℝ) := by
      have : (P + winLen P) / m = P / m + (P / m) / Real.log P ^ (100 : ℝ) := by
        unfold winLen; ring
      linarith
    have key := h P (P / m) (N / m) (M / (m : ℝ) ^ j) (P / m) b j hP1 hj hjl hN' hM' h1 h2
      le_rfl hab h3
    have hF' : |N / m| / (P / m) + |M / (m : ℝ) ^ j| / (P / m) ^ j = sizeF P N M j := by
      unfold sizeF
      rw [abs_div, abs_div, abs_of_pos hm0, abs_of_pos (pow_pos hm0 j)]
      have e1 : |N| / m / (P / m) = |N| / P := by field_simp
      have e2 : |M| / (m : ℝ) ^ j / (P / m) ^ j = |M| / P ^ j := by
        rw [div_pow]; field_simp
      rw [e1, e2]
    rw [hF'] at key
    have hs : ∑ k ∈ Finset.Icc ⌈P / m⌉₊ ⌊b⌋₊, eC (phaseF N M j ((m : ℝ) * k)) =
        ∑ n ∈ Finset.Icc ⌈P / m⌉₊ ⌊b⌋₊, eC (N / m / n + M / (m : ℝ) ^ j / (n : ℝ) ^ j) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold phaseF
      congr 1
      rw [div_div, mul_pow, div_div]
    rw [hs]
    calc _ ≤ _ := key
      _ = _ := by ring
  · rw [Finset.Icc_eq_empty, Finset.sum_empty, norm_zero]
    · exact hR
    · intro hle
      have hpos : 0 < ⌈P / m⌉₊ := Nat.ceil_pos.2 (by positivity)
      have : ⌊b⌋₊ < ⌈P / m⌉₊ := by
        rw [Nat.floor_lt' hpos.ne']
        exact lt_of_lt_of_le (not_le.1 hab) (Nat.le_ceil _)
      omega

theorem t1_inner {P : ℝ} (hP : 1 ≤ P) (N M : ℝ) (j : ℕ) (f g : ArithmeticFunction ℝ) {m : ℕ}
    (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 ⌊P + winLen P⌋₊, ((f m * g k : ℝ) : ℂ) *
        (if P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P then
          eC (phaseF N M j ((m : ℝ) * k)) else 0) =
      (f m : ℂ) * ∑ k ∈ Finset.Icc ⌈P / m⌉₊ ⌊(P + winLen P) / m⌋₊,
        (g k : ℂ) * eC (phaseF N M j ((m : ℝ) * k)) := by
  have hP0 : 0 < P := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL := winLen_nonneg hP
  have hfil : (Finset.Icc 1 ⌊P + winLen P⌋₊).filter
      (fun k : ℕ => P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P) =
      Finset.Icc ⌈P / m⌉₊ ⌊(P + winLen P) / m⌋₊ := by
    have hpos : 0 < ⌈P / m⌉₊ := Nat.ceil_pos.2 (by positivity)
    have hfl : ⌊(P + winLen P) / m⌋₊ ≤ ⌊P + winLen P⌋₊ :=
      Nat.floor_le_floor (div_le_self (by linarith) hm1)
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hc : ⌈P / m⌉₊ ≤ k ↔ P ≤ (m : ℝ) * k := by
      rw [Nat.ceil_le, div_le_iff₀ hm0, mul_comm]
    have hf : k ≤ ⌊(P + winLen P) / m⌋₊ ↔ (m : ℝ) * k ≤ P + winLen P := by
      rw [Nat.le_floor_iff (div_nonneg (by linarith) hm0.le), le_div_iff₀ hm0, mul_comm]
    rw [hc, hf]
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have hk : 1 ≤ k := le_trans hpos (hc.2 h1)
      refine ⟨⟨hk, ?_⟩, h1, h2⟩
      exact le_trans (hf.2 h2) hfl
  have e : ∀ k : ℕ, ((f m * g k : ℝ) : ℂ) *
      (if P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P then
        eC (phaseF N M j ((m : ℝ) * k)) else 0) =
      (f m : ℂ) * (if P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P then
        (g k : ℂ) * eC (phaseF N M j ((m : ℝ) * k)) else 0) := by
    intro k
    split_ifs <;> push_cast <;> ring
  simp_rw [e]
  rw [← Finset.mul_sum, ← Finset.sum_filter, hfil]

theorem t1_master {ε A c B C P₁ : ℝ} (h : IntSumBound ε A c B C P₁) (hC : 0 ≤ C)
    (f g : ArithmeticFunction ℝ) (Cf G : ℝ) (hCf : 0 ≤ Cf) (hG0 : 0 ≤ G)
    {P N M : ℝ} {j : ℕ} (hP1 : P₁ ≤ P) (hP : 8 ≤ P) (hj : 2 ≤ j)
    (hjl : (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ))
    (hN : |N| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)))
    (hM : |M| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)))
    (hfY : ∀ m : ℕ, P ^ (2 / 3 : ℝ) < m → f m = 0) (hf : ∀ m, |f m| ≤ Cf)
    (hg0 : ∀ k, 0 ≤ g k) (hgm : Monotone fun k : ℕ => g k)
    (hG : ∀ k, k ≤ ⌊P + winLen P⌋₊ → g k ≤ G) :
    ‖winSum P N M j (f * g)‖ ≤ 4 * Cf * G * C * P * Real.log P *
      ((1 + sizeF P N M j) ^ (-c) * Real.log P ^ (B * A) + 1 / Real.log P ^ A) := by
  have hP0 : 0 < P := by linarith
  have hl1 := t1_one_le_log hP
  have hl : 0 ≤ Real.log P := by linarith
  have hF : 0 ≤ sizeF P N M j := add_nonneg (div_nonneg (abs_nonneg _) hP0.le) (div_nonneg (abs_nonneg _) (pow_pos hP0 j).le)
  have hR0 : 0 ≤ (1 + sizeF P N M j) ^ (-c) * Real.log P ^ (B * A) + 1 / Real.log P ^ A := by
    have h1 : 0 ≤ (1 + sizeF P N M j) ^ (-c) := Real.rpow_nonneg (by linarith) _
    have h2 : 0 ≤ Real.log P ^ (B * A) := Real.rpow_nonneg hl _
    have h3 : 0 ≤ 1 / Real.log P ^ A := by positivity
    positivity
  set R := (1 + sizeF P N M j) ^ (-c) * Real.log P ^ (B * A) + 1 / Real.log P ^ A with hR
  set K := Cf * 2 * G * C * P * R with hK
  have hK0 : 0 ≤ K := by positivity
  rw [winSum_mul (by linarith)]
  have hterm : ∀ m ∈ Finset.Icc 1 ⌊P + winLen P⌋₊,
      ‖∑ k ∈ Finset.Icc 1 ⌊P + winLen P⌋₊, ((f m * g k : ℝ) : ℂ) *
        (if P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P then
          eC (phaseF N M j ((m : ℝ) * k)) else 0)‖ ≤
      if (m : ℝ) ≤ P ^ (2 / 3 : ℝ) then K * (1 / (m : ℝ)) else 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
    rw [t1_inner (by linarith) N M j f g hm1]
    split_ifs with hmY
    · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
      have hS0 : 0 ≤ C * (P / m) * R := by positivity
      have hab := t1_abel (fun k => g k) hg0 hgm
        (fun k => eC (phaseF N M j ((m : ℝ) * k))) ⌈P / m⌉₊ ⌊(P + winLen P) / m⌋₊
        (C * (P / m) * R) hS0 (by
          intro k hk
          have hk' : (k : ℝ) ≤ (P + winLen P) / m :=
            le_trans (Nat.cast_le.2 (Finset.mem_Icc.1 hk).2) (Nat.floor_le
              (div_nonneg (by linarith [winLen_nonneg (by linarith : 1 ≤ P)]) hm0.le))
          have := t1_core h hC hP1 hP hj hjl hN hM hm1 hmY hk'
          rwa [Nat.floor_natCast] at this)
      have hk1 : ⌊(P + winLen P) / m⌋₊ ≤ ⌊P + winLen P⌋₊ :=
        Nat.floor_le_floor (div_le_self (by linarith [winLen_nonneg (by linarith : 1 ≤ P)])
          (by exact_mod_cast hm1))
      have hgk := hG _ hk1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |f m| * ‖∑ k ∈ Finset.Icc ⌈P / m⌉₊ ⌊(P + winLen P) / m⌋₊,
            (g k : ℂ) * eC (phaseF N M j ((m : ℝ) * k))‖
          ≤ Cf * (2 * G * (C * (P / m) * R)) := by
            gcongr
            · exact (hf m)
            · refine hab.trans ?_
              gcongr
        _ = K * (1 / (m : ℝ)) := by rw [hK]; field_simp
    · rw [hfY m (not_le.1 hmY)]
      simp
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_filter]
  have hsub : (Finset.Icc 1 ⌊P + winLen P⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ P ^ (2 / 3 : ℝ)) ⊆
      Finset.Icc 1 ⌊P ^ (2 / 3 : ℝ)⌋₊ := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    exact Finset.mem_Icc.2 ⟨hm.1.1, Nat.le_floor hm.2⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)).trans ?_
  rw [← Finset.mul_sum]
  have hlog : Real.log (⌊P ^ (2 / 3 : ℝ)⌋₊ : ℝ) ≤ Real.log P := by
    by_cases h0 : ⌊P ^ (2 / 3 : ℝ)⌋₊ = 0
    · rw [h0]; simpa using hl
    · apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0)
      refine (Nat.floor_le (Real.rpow_nonneg hP0.le _)).trans ?_
      calc P ^ (2 / 3 : ℝ) ≤ P ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = P := Real.rpow_one P
  calc K * ∑ m ∈ Finset.Icc 1 ⌊P ^ (2 / 3 : ℝ)⌋₊, (1 / (m : ℝ))
      ≤ K * (1 + Real.log P) :=
        mul_le_mul_of_nonneg_left ((t1_harm _).trans (by linarith)) hK0
    _ ≤ K * (2 * Real.log P) := mul_le_mul_of_nonneg_left (by linarith) hK0
    _ = _ := by rw [hK]; ring

theorem t1_nat_monotone_log : Monotone fun k : ℕ => ArithmeticFunction.log k := by
  intro a b hab
  simp only [ArithmeticFunction.log_apply]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)

theorem t1_trunc_mu_le (y : ℝ) (n : ℕ) : |truncLE (μ : ArithmeticFunction ℝ) y n| ≤ 1 := by
  rw [truncLE_apply]
  split_ifs
  · rw [ArithmeticFunction.intCoe_apply]
    have := abs_moebius_le_one (n := n)
    exact_mod_cast this
  · simp

theorem t1_log_nat_le {P : ℝ} (hP : 1 ≤ P) {m : ℕ} (hm : (m : ℝ) ≤ P) :
    Real.log m ≤ Real.log P := by
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · simpa using Real.log_nonneg hP
  · exact Real.log_le_log (by exact_mod_cast h0) hm

theorem t1_vA_apply_le (P : ℝ) (m : ℕ) : |vA P m| ≤ Real.log m := by
  unfold vA
  rw [ArithmeticFunction.mul_apply, ← ArithmeticFunction.vonMangoldt_sum,
    ← Nat.sum_divisorsAntidiagonal' (fun a b => (Λ b : ℝ))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  have h1 := t1_trunc_mu_le (vY P) x.1
  have h2 : |truncLE Λ (vY P) x.2| ≤ Λ x.2 := by
    rw [truncLE_apply]
    split_ifs
    · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    · simp
  calc |truncLE (μ : ArithmeticFunction ℝ) (vY P) x.1| * |truncLE Λ (vY P) x.2|
      ≤ 1 * Λ x.2 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = Λ x.2 := one_mul _

theorem t1_vA_support {P : ℝ} (hP : 0 < P) (m : ℕ) (hm : P ^ (2 / 3 : ℝ) < m) : vA P m = 0 := by
  unfold vA
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hx
  have hxm : (x.1 : ℝ) * x.2 = m := by exact_mod_cast hx.1
  have hy : vY P * vY P = P ^ (2 / 3 : ℝ) := by
    unfold vY; rw [← Real.rpow_add hP]; norm_num
  have hy0 : 0 ≤ vY P := Real.rpow_nonneg hP.le _
  by_cases h1 : (x.1 : ℝ) ≤ vY P
  · by_cases h2 : (x.2 : ℝ) ≤ vY P
    · exfalso
      have : (x.1 : ℝ) * x.2 ≤ vY P * vY P :=
        mul_le_mul h1 h2 (Nat.cast_nonneg _) hy0
      linarith
    · simp [truncLE_apply, h2]
  · simp [truncLE_apply, h1]

theorem typeI_zeta {ε A c B C P₁ : ℝ} (h : IntSumBound ε A c B C P₁) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hA : 1 ≤ A) :
    ∃ C' P₂ : ℝ, 0 ≤ C' ∧ ∀ (P N M : ℝ) (j : ℕ), max P₁ P₂ ≤ P → 2 ≤ j →
      (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ) →
      |N| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) → |M| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) →
      ‖winSum P N M j (vA P * (ζ : ArithmeticFunction ℝ))‖ ≤
        C' * P * Real.log P ^ 2 *
          ((1 + sizeF P N M j) ^ (-c) * Real.log P ^ (B * A) + 1 / Real.log P ^ A) := by
  have _hA := hA
  have _hB := hB
  refine ⟨4 * C, 8, by positivity, fun P N M j hPm hj hjl hN hM => ?_⟩
  have hP1 : P₁ ≤ P := le_trans (le_max_left _ _) hPm
  have hP : 8 ≤ P := le_trans (le_max_right _ _) hPm
  have hP0 : 0 < P := by linarith
  have hl := t1_one_le_log hP
  have hP23 : P ^ (2 / 3 : ℝ) ≤ P := by
    calc P ^ (2 / 3 : ℝ) ≤ P ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = P := Real.rpow_one P
  have key := t1_master h hC (vA P) (ζ : ArithmeticFunction ℝ) (Real.log P) 1 (by linarith)
    zero_le_one hP1 hP hj hjl hN hM (fun m hm => t1_vA_support hP0 m hm)
    (fun m => by
      by_cases hm : (m : ℝ) ≤ P ^ (2 / 3 : ℝ)
      · exact (t1_vA_apply_le P m).trans (t1_log_nat_le (by linarith) (hm.trans hP23))
      · rw [t1_vA_support hP0 m (not_le.1 hm)]
        simpa using (by linarith : (0 : ℝ) ≤ Real.log P))
    (fun k => by
      by_cases hk : k = 0 <;>
        simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hk])
    (fun a b hab => by
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
        simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, ha, hb]
      omega)
    (fun k _ => by
      by_cases hk : k = 0 <;>
        simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hk])
  calc _ ≤ _ := key
    _ = _ := by ring

theorem typeI_log {ε A c B C P₁ : ℝ} (h : IntSumBound ε A c B C P₁) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hA : 1 ≤ A) :
    ∃ C' P₂ : ℝ, 0 ≤ C' ∧ ∀ (P N M : ℝ) (j : ℕ), max P₁ P₂ ≤ P → 2 ≤ j →
      (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ) →
      |N| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) → |M| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) →
      ‖winSum P N M j (vT1 P)‖ ≤
        C' * P * Real.log P ^ 2 *
          ((1 + sizeF P N M j) ^ (-c) * Real.log P ^ (B * A) + 1 / Real.log P ^ A) := by
  have _hA := hA
  have _hB := hB
  refine ⟨8 * C, 8, by positivity, fun P N M j hPm hj hjl hN hM => ?_⟩
  have hP1 : P₁ ≤ P := le_trans (le_max_left _ _) hPm
  have hP : 8 ≤ P := le_trans (le_max_right _ _) hPm
  have hP0 : 0 < P := by linarith
  have hl := t1_one_le_log hP
  have hy : vY P ≤ P ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hL : winLen P ≤ P := by
    unfold winLen
    exact div_le_self hP0.le (Real.one_le_rpow hl (by norm_num))
  have hlog2 : Real.log 2 ≤ Real.log P := Real.log_le_log two_pos (by linarith)
  have key := t1_master h hC (truncLE (μ : ArithmeticFunction ℝ) (vY P)) ArithmeticFunction.log
    1 (2 * Real.log P) zero_le_one (by linarith) hP1 hP hj hjl hN hM
    (fun m hm => by
      rw [truncLE_apply, ite_eq_right_iff.2 fun h => absurd h (not_le.2 (lt_of_le_of_lt hy hm))])
    (t1_trunc_mu_le _)
    (fun k => by simpa [ArithmeticFunction.log_apply] using Real.log_natCast_nonneg k)
    t1_nat_monotone_log
    (fun k hk => by
      have hkP : (k : ℝ) ≤ 2 * P := by
        have : (k : ℝ) ≤ P + winLen P :=
          (Nat.cast_le.2 hk).trans
            (Nat.floor_le (by linarith [winLen_nonneg (by linarith : 1 ≤ P)]))
        linarith
      rw [ArithmeticFunction.log_apply]
      have := t1_log_nat_le (by linarith : 1 ≤ 2 * P) hkP
      rw [Real.log_mul two_ne_zero hP0.ne'] at this
      linarith)
  calc _ ≤ _ := key
    _ = _ := by ring

end Singmaster

end

section

namespace Singmaster

theorem pair_pow_sub (i : ℕ) {k k' : ℝ} (hk : 0 < k) (hkk : k ≤ k') :
    k ^ i * (k' - k) ≤ k' ^ (i + 1) - k ^ (i + 1) := by
  rw [← geom_sum₂_mul]
  have hk' : 0 ≤ k' := hk.le.trans hkk
  have hd : 0 ≤ k' - k := by linarith
  refine mul_le_mul_of_nonneg_right ?_ hd
  have h0 : (0 : ℕ) ∈ Finset.range (i + 1) := by simp
  have := Finset.single_le_sum (f := fun l => k' ^ l * k ^ (i + 1 - 1 - l))
    (fun l _ => by positivity) h0
  simpa using this

theorem pair_inv_sub {k k' N₀ u : ℝ} (hk : 0 < k) (hkk : k ≤ k') (hN₀ : 0 < N₀)
    (hk' : k' ≤ N₀ * u) (hu : u ^ 2 ≤ 2) :
    (k' - k) / (2 * N₀ ^ 2) ≤ 1 / k - 1 / k' := by
  have hk'0 : 0 < k' := hk.trans_le hkk
  have h1 : 1 / k - 1 / k' = (k' - k) / (k * k') := by field_simp
  rw [h1]
  have hd : 0 ≤ k' - k := by linarith
  have hu0 : 0 ≤ u := by
    by_contra h
    have := mul_neg_of_pos_of_neg hN₀ (not_le.1 h)
    linarith
  refine div_le_div_of_nonneg_left hd (by positivity) ?_
  calc k * k' ≤ k' * k' := by gcongr
    _ ≤ (N₀ * u) * (N₀ * u) := by gcongr
    _ = N₀ ^ 2 * u ^ 2 := by ring
    _ ≤ N₀ ^ 2 * 2 := by gcongr
    _ = 2 * N₀ ^ 2 := by ring

theorem pair_inv_pow_sub (i : ℕ) {k k' N₀ u : ℝ} (hk : 0 < k) (hkk : k ≤ k') (hN₀ : 0 < N₀)
    (hk' : k' ≤ N₀ * u) (hu : u ^ (i + 2) ≤ 2) :
    (k' - k) / (2 * N₀ ^ (i + 2)) ≤ 1 / k ^ (i + 1) - 1 / k' ^ (i + 1) := by
  have hk'0 : 0 < k' := hk.trans_le hkk
  have hd : 0 ≤ k' - k := by linarith
  have h1 : 1 / k ^ (i + 1) - 1 / k' ^ (i + 1) =
      (k' ^ (i + 1) - k ^ (i + 1)) / (k ^ (i + 1) * k' ^ (i + 1)) := by field_simp
  have h2 : (k' - k) / (k * k' ^ (i + 1)) ≤
      (k' ^ (i + 1) - k ^ (i + 1)) / (k ^ (i + 1) * k' ^ (i + 1)) := by
    have e : (k' - k) / (k * k' ^ (i + 1)) =
        (k ^ i * (k' - k)) / (k ^ (i + 1) * k' ^ (i + 1)) := by
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (pair_pow_sub i hk hkk) (by positivity)
  rw [h1]
  refine le_trans ?_ h2
  refine div_le_div_of_nonneg_left hd (by positivity) ?_
  calc k * k' ^ (i + 1) ≤ k' * k' ^ (i + 1) := by gcongr
    _ = k' ^ (i + 2) := by ring
    _ ≤ (N₀ * u) ^ (i + 2) := by gcongr
    _ = N₀ ^ (i + 2) * u ^ (i + 2) := by rw [mul_pow]
    _ ≤ N₀ ^ (i + 2) * 2 := by gcongr
    _ = 2 * N₀ ^ (i + 2) := by ring

theorem pair_key_le (N M : ℝ) (j : ℕ) (hj : 1 ≤ j) {K N₀ P k k' u : ℝ} (hK : 0 < K)
    (hN₀ : 0 < N₀) (hP : K * N₀ = P) (hk : 0 < k) (hkk : k ≤ k') (hk' : k' ≤ N₀ * u)
    (hu : u ^ (j + 1) ≤ 2) (hu1 : 1 ≤ u) :
    (|N| / P + |M| / P ^ j) * ((k' - k) / N₀) / 2 ≤
      |N * (1 / k - 1 / k')| / K + |M * (1 / k ^ j - 1 / k' ^ j)| / K ^ j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hu2 : u ^ 2 ≤ 2 := by
    refine le_trans ?_ hu
    exact pow_le_pow_right₀ hu1 (by omega)
  have hu3 : u ^ (i + 2) ≤ 2 := hu
  have hd : 0 ≤ k' - k := by linarith
  have hA := pair_inv_sub hk hkk hN₀ hk' hu2
  have hB := pair_inv_pow_sub i hk hkk hN₀ hk' hu3
  have hk'0 : 0 < k' := hk.trans_le hkk
  have hA0 : 0 ≤ 1 / k - 1 / k' := le_trans (by positivity) hA
  have hB0 : 0 ≤ 1 / k ^ (i + 1) - 1 / k' ^ (i + 1) := le_trans (by positivity) hB
  have hKP : 0 < P := hP ▸ mul_pos hK hN₀
  have e1 : |N * (1 / k - 1 / k')| / K = |N| * (1 / k - 1 / k') / K := by
    rw [abs_mul, abs_of_nonneg hA0]
  have e2 : |M * (1 / k ^ (i + 1) - 1 / k' ^ (i + 1))| / K ^ (i + 1) =
      |M| * (1 / k ^ (i + 1) - 1 / k' ^ (i + 1)) / K ^ (i + 1) := by
    rw [abs_mul, abs_of_nonneg hB0]
  rw [e1, e2]
  have p1 : |N| / P * ((k' - k) / N₀) / 2 ≤ |N| * (1 / k - 1 / k') / K := by
    have : |N| / P * ((k' - k) / N₀) / 2 = |N| * ((k' - k) / (2 * N₀ ^ 2)) / K := by
      rw [← hP]
      field_simp
    rw [this]
    gcongr
  have p2 : |M| / P ^ (i + 1) * ((k' - k) / N₀) / 2 ≤
      |M| * (1 / k ^ (i + 1) - 1 / k' ^ (i + 1)) / K ^ (i + 1) := by
    have : |M| / P ^ (i + 1) * ((k' - k) / N₀) / 2 =
        |M| * ((k' - k) / (2 * N₀ ^ (i + 2))) / K ^ (i + 1) := by
      rw [← hP]
      field_simp
      ring
    rw [this]
    gcongr
  calc (|N| / P + |M| / P ^ (i + 1)) * ((k' - k) / N₀) / 2
      = |N| / P * ((k' - k) / N₀) / 2 + |M| / P ^ (i + 1) * ((k' - k) / N₀) / 2 := by ring
    _ ≤ _ := add_le_add p1 p2

theorem pair_key (N M : ℝ) (j : ℕ) (hj : 1 ≤ j) {K N₀ P k k' u : ℝ} (hK : 0 < K)
    (hN₀ : 0 < N₀) (hP : K * N₀ = P) (hk : 0 < k) (hk0 : 0 < k') (hk1 : k ≤ N₀ * u)
    (hk' : k' ≤ N₀ * u) (hu : u ^ (j + 1) ≤ 2) (hu1 : 1 ≤ u) :
    (|N| / P + |M| / P ^ j) * (|k - k'| / N₀) / 2 ≤
      |N * (1 / k - 1 / k')| / K + |M * (1 / k ^ j - 1 / k' ^ j)| / K ^ j := by
  rcases le_total k k' with h | h
  · rw [abs_of_nonpos (by linarith : k - k' ≤ 0), neg_sub]
    exact pair_key_le N M j hj hK hN₀ hP hk h hk' hu hu1
  · have := pair_key_le N M j hj hK hN₀ hP hk0 h hk1 hu hu1
    rw [abs_of_nonneg (by linarith : 0 ≤ k - k')]
    have e1 : N * (1 / k' - 1 / k) = -(N * (1 / k - 1 / k')) := by ring
    have e2 : M * (1 / k' ^ j - 1 / k ^ j) = -(M * (1 / k ^ j - 1 / k' ^ j)) := by ring
    rw [e1, e2, abs_neg, abs_neg] at this
    exact this

theorem pair_u_le {P : ℝ} (hP : Real.exp 4 ≤ P) {j : ℕ}
    (hj : (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ)) :
    (1 + 1 / Real.log P ^ (100 : ℝ)) ^ (j + 1) ≤ 2 := by
  have hP0 : 0 < P := lt_of_lt_of_le (Real.exp_pos 4) hP
  have hl4 : 4 ≤ Real.log P := by
    have := Real.log_le_log (Real.exp_pos 4) hP
    rwa [Real.log_exp] at this
  have hl1 : 1 ≤ Real.log P := by linarith
  have hD : Real.log P ^ (100 : ℝ) = Real.log P ^ 100 := by
    exact_mod_cast Real.rpow_natCast (Real.log P) 100
  have hsq : Real.log P ^ (1 / 2 : ℝ) ≤ Real.log P := by
    calc Real.log P ^ (1 / 2 : ℝ) ≤ Real.log P ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num)
      _ = Real.log P := Real.rpow_one _
  have hD4 : 4 * Real.log P ≤ Real.log P ^ 100 := by
    calc 4 * Real.log P ≤ Real.log P * Real.log P := by gcongr
      _ = Real.log P ^ 2 := by ring
      _ ≤ Real.log P ^ 100 := pow_le_pow_right₀ hl1 (by norm_num)
  rw [hD]
  have hjl : (j : ℝ) + 1 ≤ 2 * Real.log P := by linarith
  generalize Real.log P ^ 100 = D at hD4 ⊢
  have hDpos : 0 < D := by linarith
  have hjδ : ((j + 1 : ℕ) : ℝ) * (1 / D) ≤ 1 / 2 := by
    rw [Nat.cast_add, Nat.cast_one, ← mul_div_assoc, mul_one, div_le_iff₀ hDpos]
    linarith
  have hδ0 : 0 ≤ 1 / D := by positivity
  generalize 1 / D = δ at hjδ hδ0 ⊢
  calc (1 + δ) ^ (j + 1) ≤ (Real.exp δ) ^ (j + 1) := by
        gcongr
        linarith [Real.add_one_le_exp δ]
    _ = Real.exp (((j + 1 : ℕ) : ℝ) * δ) := by
        rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (Real.log 2) := by
        apply Real.exp_le_exp.2
        linarith [Real.log_two_gt_d9]
    _ = 2 := Real.exp_log (by norm_num)

theorem pairBound_of_intSum {ε A c B C P₁ : ℝ} (h : IntSumBound ε A c B C P₁) (hC : 0 ≤ C)
    (hc : 0 ≤ c) : ∃ P₂ : ℝ, PairBound ε A c B C P₂ := by
  refine ⟨max P₁ (Real.exp 4), ?_⟩
  intro P N M K a₁ b₁ j k k' hP hj2 hj hN hM hK1 hK2 hKa hab hb hk hkP hk' hk'P
  have hP1 : P₁ ≤ P := le_trans (le_max_left _ _) hP
  have hPe : Real.exp 4 ≤ P := le_trans (le_max_right _ _) hP
  have hP0 : 0 < P := lt_of_lt_of_le (Real.exp_pos 4) hPe
  have hl4 : 4 ≤ Real.log P := by
    have := Real.log_le_log (Real.exp_pos 4) hPe
    rwa [Real.log_exp] at this
  have hl0 : 0 < Real.log P := by linarith
  have hK0 : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hP0 _) hK1
  have hD : 0 < Real.log P ^ (100 : ℝ) := Real.rpow_pos_of_pos hl0 _
  have hL : winLen P = P * (1 / Real.log P ^ (100 : ℝ)) := by
    unfold winLen
    rw [div_eq_mul_one_div]
  have hu1 : 1 ≤ 1 + 1 / Real.log P ^ (100 : ℝ) := by
    have : 0 ≤ 1 / Real.log P ^ (100 : ℝ) := by positivity
    linarith
  have hu : (1 + 1 / Real.log P ^ (100 : ℝ)) ^ (j + 1) ≤ 2 := pair_u_le hPe hj
  have hN₀ : 0 < P / K := div_pos hP0 hK0
  have hKN : K * (P / K) = P := mul_div_cancel₀ _ hK0.ne'
  have hUk : ∀ x : ℝ, x ≤ (P + winLen P) / K → x ≤ P / K * (1 + 1 / Real.log P ^ (100 : ℝ)) := by
    intro x hx
    refine hx.trans (le_of_eq ?_)
    rw [hL]
    field_simp
  have hpos : ∀ x : ℕ, P / (K * (1 + 1 / Real.log P ^ (100 : ℝ))) ≤ x → 1 ≤ (x : ℝ) := by
    intro x hx
    have h0 : 0 < (x : ℝ) := lt_of_lt_of_le (by positivity) hx
    exact Nat.one_le_cast.2 (by exact_mod_cast h0)
  have hk1 := hpos k hk
  have hk'1 := hpos k' hk'
  have hk0 : (0 : ℝ) < k := by linarith
  have hk'0 : (0 : ℝ) < k' := by linarith

  set N' : ℝ := N * (1 / (k : ℝ) - 1 / k') with hN'
  set M' : ℝ := M * (1 / (k : ℝ) ^ j - 1 / (k' : ℝ) ^ j) with hM'
  have hinv1 : ∀ x : ℝ, 1 ≤ x → 0 < 1 / x ∧ 1 / x ≤ 1 := by
    intro x hx
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact hx⟩
  have hdiff : ∀ x y : ℝ, 0 < x → x ≤ 1 → 0 < y → y ≤ 1 → |x - y| ≤ 1 := by
    intro x y hx hx1 hy hy1
    rw [abs_le]
    constructor <;> linarith
  have hN'le : |N'| ≤ |N| := by
    rw [hN', abs_mul]
    have := hdiff _ _ (hinv1 _ hk1).1 (hinv1 _ hk1).2 (hinv1 _ hk'1).1 (hinv1 _ hk'1).2
    calc |N| * |1 / (k : ℝ) - 1 / k'| ≤ |N| * 1 := by gcongr
      _ = |N| := mul_one _
  have hM'le : |M'| ≤ |M| := by
    rw [hM', abs_mul]
    have h1 := hinv1 _ (one_le_pow₀ hk1 : 1 ≤ (k : ℝ) ^ j)
    have h2 := hinv1 _ (one_le_pow₀ hk'1 : 1 ≤ (k' : ℝ) ^ j)
    have := hdiff _ _ h1.1 h1.2 h2.1 h2.2
    calc |M| * |1 / (k : ℝ) ^ j - 1 / (k' : ℝ) ^ j| ≤ |M| * 1 := by gcongr
      _ = |M| := mul_one _
  have hphase : ∀ m : ℕ, phaseF N M j ((m : ℝ) * k) - phaseF N M j ((m : ℝ) * k') =
      N' / m + M' / (m : ℝ) ^ j := by
    intro m
    simp only [phaseF, hN', hM', div_eq_mul_inv, mul_inv, mul_pow, one_mul]
    ring

  set a : ℝ := max a₁ (max (P / k) (P / k')) with ha
  set b : ℝ := min b₁ (min ((P + winLen P) / k) ((P + winLen P) / k')) with hbdef
  have hb₁ : 0 ≤ b₁ := by
    have : 0 < K := hK0
    linarith
  have hL0 : 0 ≤ P + winLen P := by
    have h1 : 1 ≤ P := by linarith [Real.add_one_le_exp (4 : ℝ)]
    linarith [winLen_nonneg h1]
  have hb0 : 0 ≤ b := by
    rw [hbdef]
    refine le_min hb₁ (le_min ?_ ?_) <;> positivity
  have hset : (Finset.Icc ⌈a₁⌉₊ ⌊b₁⌋₊).filter (fun m : ℕ =>
      P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P ∧
      P ≤ (m : ℝ) * k' ∧ (m : ℝ) * k' ≤ P + winLen P) = Finset.Icc ⌈a⌉₊ ⌊b⌋₊ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hb₁,
      Nat.le_floor_iff hb0]
    simp only [ha, hbdef, max_le_iff, le_min_iff, div_le_iff₀ hk0,
      div_le_iff₀ hk'0, le_div_iff₀ hk0, le_div_iff₀ hk'0]
    tauto
  have hsum : ∑ m ∈ (Finset.Icc ⌈a₁⌉₊ ⌊b₁⌋₊).filter (fun m : ℕ =>
          P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P ∧
          P ≤ (m : ℝ) * k' ∧ (m : ℝ) * k' ≤ P + winLen P),
        eC (phaseF N M j ((m : ℝ) * k) - phaseF N M j ((m : ℝ) * k')) =
      ∑ m ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eC (N' / m + M' / (m : ℝ) ^ j) := by
    rw [hset]
    exact Finset.sum_congr rfl fun m _ => by rw [hphase m]
  rw [hsum]
  have hnn : 0 ≤ C * (K * (1 + sizeF P N M j / 4 * (|(k : ℝ) - k'| / (P / K))) ^ (-c) *
          Real.log P ^ (B * A) + K / Real.log P ^ A) := by
    have hsz : 0 ≤ sizeF P N M j := by unfold sizeF; positivity
    have : 0 ≤ 1 + sizeF P N M j / 4 * (|(k : ℝ) - k'| / (P / K)) := by positivity
    have h1 : 0 ≤ Real.log P ^ (B * A) := Real.rpow_nonneg hl0.le _
    have h2 : 0 ≤ Real.log P ^ A := Real.rpow_nonneg hl0.le _
    positivity
  by_cases hab' : a ≤ b
  · have hmain := h P K N' M' a b j hP1 hj2 hj (hN'le.trans hN) (hM'le.trans hM) hK1 hK2
      (le_trans hKa (le_max_left _ _)) hab'
      (by
        refine (min_le_left _ _).trans (hb.trans (le_of_eq ?_))
        field_simp)
    refine hmain.trans ?_
    have key := pair_key N M j (by omega) hK0 hN₀ hKN hk0 hk'0 (hUk _ hkP) (hUk _ hk'P) hu hu1
    have hsz : 0 ≤ sizeF P N M j := by unfold sizeF; positivity
    have hX : 0 ≤ sizeF P N M j * (|(k : ℝ) - k'| / (P / K)) := by positivity
    have hF : sizeF P N M j / 4 * (|(k : ℝ) - k'| / (P / K)) ≤ |N'| / K + |M'| / K ^ j := by
      unfold sizeF at hX ⊢
      rw [← hN', ← hM'] at key
      nlinarith
    have hpow : (1 + (|N'| / K + |M'| / K ^ j)) ^ (-c) ≤
        (1 + sizeF P N M j / 4 * (|(k : ℝ) - k'| / (P / K))) ^ (-c) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have h1 : 0 ≤ Real.log P ^ (B * A) := Real.rpow_nonneg hl0.le _
    gcongr
  · have hlt : ⌊b⌋₊ < ⌈a⌉₊ := by
      rw [Nat.lt_ceil]
      exact lt_of_le_of_lt (Nat.floor_le hb0) (not_le.1 hab')
    rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty, norm_zero]
    exact hnn

end Singmaster

end

section

namespace Singmaster

theorem blk_rpow_step {x c : ℝ} (hx : 1 ≤ x) (hc : 0 ≤ c) (hc2 : c ≤ 1 / 2) :
    x ^ (-c) ≤ 2 * (x ^ (1 - c) - (x - 1) ^ (1 - c)) := by
  have hx0 : 0 < x := by linarith
  have h1 : (x - 1) ^ (1 - c) = x ^ (1 - c) * (1 + (-1 / x)) ^ (1 - c) := by
    rw [← Real.mul_rpow hx0.le]
    · congr 1
      field_simp
      ring
    · have : -1 / x ≥ -1 := by
        rw [ge_iff_le, le_div_iff₀ hx0]; linarith
      linarith
  have h2 : (1 + (-1 / x)) ^ (1 - c) ≤ 1 + (1 - c) * (-1 / x) := by
    apply rpow_one_add_le_one_add_mul_self
    · rw [le_div_iff₀ hx0]; linarith
    · linarith
    · linarith
  have h3 : x ^ (1 - c) = x ^ (-c) * x := by
    rw [sub_eq_add_neg, add_comm, Real.rpow_add_one hx0.ne']
  have hpos : 0 < x ^ (1 - c) := Real.rpow_pos_of_pos hx0 _
  have hxc : 0 < x ^ (-c) := Real.rpow_pos_of_pos hx0 _
  have h4 : (x - 1) ^ (1 - c) ≤ x ^ (1 - c) * (1 + (1 - c) * (-1 / x)) := by
    rw [h1]
    exact mul_le_mul_of_nonneg_left h2 hpos.le
  have h5 : x ^ (1 - c) * (1 + (1 - c) * (-1 / x)) = x ^ (1 - c) - (1 - c) * x ^ (-c) := by
    rw [h3]
    field_simp
    ring
  nlinarith

theorem blk_sum_rpow_le {c : ℝ} (hc : 0 ≤ c) (hc2 : c ≤ 1 / 2) (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, ((d : ℝ)) ^ (-c) ≤ 2 * (n : ℝ) ^ (1 - c) := by
  induction n with
  | zero =>
    simp only [Order.lt_one_iff, Finset.Icc_eq_empty_of_lt, Finset.sum_empty,
      CharP.cast_eq_zero, Nat.ofNat_pos, mul_nonneg_iff_of_pos_left]
    exact Real.rpow_nonneg le_rfl _
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h := blk_rpow_step (x := ((n + 1 : ℕ) : ℝ)) (by simp) hc hc2
    have : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
    rw [this] at h
    linarith

theorem blk_term_le {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c) {d : ℝ} (hd : 0 < d) :
    (1 + s * d) ^ (-c) ≤ s ^ (-c) * d ^ (-c) := by
  rw [← Real.mul_rpow hs.le hd.le]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

theorem blk_sum_icc_le {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (hc2 : c ≤ 1 / 2) (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, (1 + s * (d : ℝ)) ^ (-c) ≤ 2 * s ^ (-c) * (n : ℝ) ^ (1 - c) := by
  calc ∑ d ∈ Finset.Icc 1 n, (1 + s * (d : ℝ)) ^ (-c)
      ≤ ∑ d ∈ Finset.Icc 1 n, s ^ (-c) * (d : ℝ) ^ (-c) := by
        apply Finset.sum_le_sum
        intro d hd
        have : (0 : ℝ) < d := by
          have := (Finset.mem_Icc.1 hd).1
          exact_mod_cast this
        exact blk_term_le hs hc.le this
    _ = s ^ (-c) * ∑ d ∈ Finset.Icc 1 n, (d : ℝ) ^ (-c) := by rw [Finset.mul_sum]
    _ ≤ s ^ (-c) * (2 * (n : ℝ) ^ (1 - c)) :=
        mul_le_mul_of_nonneg_left (blk_sum_rpow_le hc.le hc2 n)
          (Real.rpow_nonneg hs.le _)
    _ = 2 * s ^ (-c) * (n : ℝ) ^ (1 - c) := by ring

theorem blk_sum_dist {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (hc2 : c ≤ 1 / 2) {a b k : ℕ}
    (hk : k ∈ Finset.Icc a b) :
    ∑ k' ∈ Finset.Icc a b, (1 + s * |(k : ℝ) - k'|) ^ (-c) ≤
      1 + 4 * s ^ (-c) * (((Finset.Icc a b).card : ℕ) : ℝ) ^ (1 - c) := by
  obtain ⟨hak, hkb⟩ := Finset.mem_Icc.1 hk
  set f : ℕ → ℝ := fun k' => (1 + s * |(k : ℝ) - k'|) ^ (-c) with hf
  set D := (Finset.Icc a b).card with hD
  have hDv : D = b + 1 - a := by simp [hD]
  have hsplit : Finset.Icc a b = Finset.Ico a k ∪ insert k (Finset.Ioc k b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert,
      Finset.mem_Ioc]; omega
  have hd1 : Disjoint (Finset.Ico a k) (insert k (Finset.Ioc k b)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioc] at hx hx'
    omega
  have hk1 : k ∉ Finset.Ioc k b := by simp
  rw [hsplit, Finset.sum_union hd1, Finset.sum_insert hk1]
  have hfk : f k = 1 := by simp [hf]
  have hL : ∑ x ∈ Finset.Ico a k, f x ≤ 2 * s ^ (-c) * (D : ℝ) ^ (1 - c) := by
    have : ∑ x ∈ Finset.Ico a k, f x = ∑ d ∈ Finset.Icc 1 (k - a), (1 + s * (d : ℝ)) ^ (-c) := by
      refine Finset.sum_nbij' (fun x => k - x) (fun d => k - d) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢
        omega
      · intro d hd
        simp only [Finset.mem_Ico, Finset.mem_Icc] at hd ⊢
        omega
      · intro x hx
        simp only [Finset.mem_Ico] at hx
        omega
      · intro d hd
        simp only [Finset.mem_Icc] at hd
        omega
      · intro x hx
        simp only [Finset.mem_Ico] at hx
        have : |(k : ℝ) - x| = ((k - x : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), abs_of_nonneg]
          have : (x : ℝ) ≤ k := by exact_mod_cast hx.2.le
          linarith
        simp only [hf, this]
    rw [this]
    calc _ ≤ 2 * s ^ (-c) * ((k - a : ℕ) : ℝ) ^ (1 - c) := blk_sum_icc_le hs hc hc2 _
      _ ≤ _ := by
        have h1 : ((k - a : ℕ) : ℝ) ≤ D := by
          rw [hDv]; exact_mod_cast (by omega : k - a ≤ b + 1 - a)
        have := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by linarith : (0 : ℝ) ≤ 1 - c)
        have h2 : 0 ≤ 2 * s ^ (-c) := by positivity
        exact mul_le_mul_of_nonneg_left this h2
  have hR : ∑ x ∈ Finset.Ioc k b, f x ≤ 2 * s ^ (-c) * (D : ℝ) ^ (1 - c) := by
    have : ∑ x ∈ Finset.Ioc k b, f x = ∑ d ∈ Finset.Icc 1 (b - k), (1 + s * (d : ℝ)) ^ (-c) := by
      refine Finset.sum_nbij' (fun x => x - k) (fun d => k + d) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_Ioc, Finset.mem_Icc] at hx ⊢
        omega
      · intro d hd
        simp only [Finset.mem_Ioc, Finset.mem_Icc] at hd ⊢
        omega
      · intro x hx
        simp only [Finset.mem_Ioc] at hx
        omega
      · intro d hd
        simp only [Finset.mem_Icc] at hd
        omega
      · intro x hx
        simp only [Finset.mem_Ioc] at hx
        have : |(k : ℝ) - x| = ((x - k : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), abs_sub_comm, abs_of_nonneg]
          have : (k : ℝ) ≤ x := by exact_mod_cast hx.1.le
          linarith
        simp only [hf, this]
    rw [this]
    calc _ ≤ 2 * s ^ (-c) * ((b - k : ℕ) : ℝ) ^ (1 - c) := blk_sum_icc_le hs hc hc2 _
      _ ≤ _ := by
        have h1 : ((b - k : ℕ) : ℝ) ≤ D := by
          rw [hDv]; exact_mod_cast (by omega : b - k ≤ b + 1 - a)
        have := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by linarith : (0 : ℝ) ≤ 1 - c)
        have h2 : 0 ≤ 2 * s ^ (-c) := by positivity
        exact mul_le_mul_of_nonneg_left this h2
  rw [show (1 + s * |(k : ℝ) - k|) ^ (-c) = 1 by simp]
  simp only [hf] at hL hR
  linarith

theorem blk_log_rpow_le (r : ℝ) : ∃ P₀ : ℝ, ∀ P : ℝ, P₀ ≤ P →
    Real.log P ^ r ≤ P ^ (1 / 3 : ℝ) / 2 := by
  have h := (isLittleO_log_rpow_rpow_atTop (s := 1 / 3) r (by norm_num)).def
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.1 (h.and (Filter.eventually_ge_atTop 1))
  refine ⟨P₀, fun P hP => ?_⟩
  obtain ⟨h1, h2⟩ := hP₀ P hP
  have hl : 0 ≤ Real.log P := Real.log_nonneg h2
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  linarith

theorem blk_four_rpow_le {c : ℝ} (hc2 : c ≤ 1 / 2) : (4 : ℝ) ^ c ≤ 2 := by
  have h1 : (4 : ℝ) ^ c ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2
  have h2 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  linarith

theorem blk_one_add_rpow {F c : ℝ} (hF : 1 ≤ F) (hc : 0 ≤ c) (hc2 : c ≤ 1 / 2) :
    F ^ (-c) ≤ 2 * (1 + F) ^ (-c) := by
  have hF0 : 0 < F := by linarith
  have h1 : (1 + F) ^ c ≤ 2 * F ^ c := by
    calc (1 + F) ^ c ≤ (2 * F) ^ c :=
          Real.rpow_le_rpow (by linarith) (by linarith) hc
      _ = 2 ^ c * F ^ c := Real.mul_rpow (by norm_num) hF0.le
      _ ≤ 2 * F ^ c := by
        have : (2 : ℝ) ^ c ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        rw [Real.rpow_one] at this
        exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hF0.le _)
  rw [Real.rpow_neg hF0.le, Real.rpow_neg (by linarith)]
  have h2 : 0 < F ^ c := Real.rpow_pos_of_pos hF0 _
  have h3 : 0 < (1 + F) ^ c := Real.rpow_pos_of_pos (by linarith) _
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ h2 h3]
  nlinarith

theorem blk_sum_bound2 {F N₀ nJ c : ℝ} (hF : 1 ≤ F) (hN : 0 < N₀) (hnJ0 : 0 ≤ nJ)
    (hnJ : nJ ≤ N₀) (hc : 0 < c) (hc2 : c ≤ 1 / 2) :
    4 * (F / 4 / N₀) ^ (-c) * nJ ^ (1 - c) ≤ 16 * N₀ * (1 + F) ^ (-c) := by
  have hF0 : 0 < F := by linarith
  have hs : (F / 4 / N₀) ^ (-c) = 4 ^ c * N₀ ^ c * F ^ (-c) := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    rw [show (F / 4 / N₀)⁻¹ = 4 * N₀ / F by field_simp, Real.div_rpow (by positivity) hF0.le,
      Real.mul_rpow (by norm_num) hN.le, Real.rpow_neg hF0.le, div_eq_mul_inv]
  have h1 : nJ ^ (1 - c) ≤ N₀ ^ (1 - c) :=
    Real.rpow_le_rpow hnJ0 hnJ (by linarith)
  have h2 : N₀ ^ c * N₀ ^ (1 - c) = N₀ := by
    rw [← Real.rpow_add hN]; simp
  have h3 := blk_four_rpow_le hc2
  have h4 := blk_one_add_rpow hF hc.le hc2
  have h5 : 0 ≤ F ^ (-c) := Real.rpow_nonneg hF0.le _
  have h6 : 0 ≤ N₀ ^ c := Real.rpow_nonneg hN.le _
  have h7 : 0 ≤ nJ ^ (1 - c) := Real.rpow_nonneg hnJ0 _
  rw [hs]
  calc 4 * (4 ^ c * N₀ ^ c * F ^ (-c)) * nJ ^ (1 - c)
      ≤ 4 * (2 * N₀ ^ c * F ^ (-c)) * N₀ ^ (1 - c) := by
        have : 4 ^ c * N₀ ^ c ≤ 2 * N₀ ^ c := mul_le_mul_of_nonneg_right h3 h6
        have h8 : 4 ^ c * N₀ ^ c * F ^ (-c) ≤ 2 * N₀ ^ c * F ^ (-c) :=
          mul_le_mul_of_nonneg_right this h5
        have h9 : 0 ≤ 2 * N₀ ^ c * F ^ (-c) := by positivity
        have := mul_le_mul h8 h1 h7 h9
        linarith
    _ = 8 * (N₀ ^ c * N₀ ^ (1 - c)) * F ^ (-c) := by ring
    _ = 8 * N₀ * F ^ (-c) := by rw [h2]
    _ ≤ 16 * N₀ * (1 + F) ^ (-c) := by nlinarith

theorem blk_alg {X nB nJ ℓ K N₀ P D E e Q C : ℝ}
    (hX : X ^ 2 ≤ nB * (2 * ℓ) ^ 2 * (nJ * (C * (K * E * (1 + 16 * N₀ * Q) + K * nJ * e))))
    (hnB : nB ≤ 2 * K / D) (hnJ0 : 0 ≤ nJ) (hnJ : nJ ≤ 3 * N₀ / D)
    (hD : 4 ≤ D) (hE : 1 ≤ E) (he : 0 ≤ e) (hK : 0 < K) (hN : 0 < N₀) (hP : P = K * N₀)
    (hKE : K * E ≤ P * e) (hQ : 0 ≤ Q) (hC : 1 ≤ C) :
    X ^ 2 ≤ 384 * C * ((P / D) ^ 2 * ℓ ^ 2 * (Q * E + e)) := by
  have hD0 : 0 < D := by linarith
  have hPpos : 0 < P := by rw [hP]; positivity
  have h3D : 3 / D ≤ 1 := by rw [div_le_one hD0]; linarith
  have hKn : K * nJ * e ≤ P * e := by
    have : K * nJ ≤ K * (3 * N₀ / D) := mul_le_mul_of_nonneg_left hnJ hK.le
    have h2 : K * (3 * N₀ / D) = P * (3 / D) := by rw [hP]; ring
    have : K * nJ ≤ P := by
      calc K * nJ ≤ P * (3 / D) := by linarith
        _ ≤ P * 1 := mul_le_mul_of_nonneg_left h3D hPpos.le
        _ = P := mul_one _
    exact mul_le_mul_of_nonneg_right this he
  have hV : K * E * (1 + 16 * N₀ * Q) + K * nJ * e ≤ 16 * P * (Q * E + e) := by
    have h1 : K * E * (1 + 16 * N₀ * Q) = K * E + 16 * P * (Q * E) := by rw [hP]; ring
    have : 0 ≤ P * (Q * E) := by positivity
    have : 0 ≤ P * e := by positivity
    nlinarith
  have hV0 : 0 ≤ K * E * (1 + 16 * N₀ * Q) + K * nJ * e := by
    have : 0 ≤ K * E * (1 + 16 * N₀ * Q) := by
      have : 0 ≤ E := by linarith
      positivity
    have : 0 ≤ K * nJ * e := by positivity
    linarith
  have hnn : nB * nJ ≤ 6 * P / D ^ 2 := by
    have := mul_le_mul hnB hnJ hnJ0 (by positivity)
    calc nB * nJ ≤ 2 * K / D * (3 * N₀ / D) := this
      _ = 6 * P / D ^ 2 := by rw [hP]; field_simp; ring
  have hC0 : 0 ≤ C := by linarith
  calc X ^ 2 ≤ nB * (2 * ℓ) ^ 2 * (nJ * (C * (K * E * (1 + 16 * N₀ * Q) + K * nJ * e))) := hX
    _ = (nB * nJ) * (4 * ℓ ^ 2) * C * (K * E * (1 + 16 * N₀ * Q) + K * nJ * e) := by ring
    _ ≤ (6 * P / D ^ 2) * (4 * ℓ ^ 2) * C * (16 * P * (Q * E + e)) := by
        have h4 : 0 ≤ 4 * ℓ ^ 2 := by positivity
        gcongr
    _ = 384 * C * ((P / D) ^ 2 * ℓ ^ 2 * (Q * E + e)) := by field_simp; ring

end Singmaster

end

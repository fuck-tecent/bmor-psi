import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.SemiprimeSetup
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.SieveRangeGapAuxPrime

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.SemiprimePrimePrefix (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.Semiprime

open Finset Filter
open scoped Classical Topology

noncomputable section

theorem weighted_prime_prefix (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ∀ (d : ℕ) [NeZero d], d ≤ X →
      ∀ (χ : DirichletCharacter ℂ d) (y : ℕ), y ≤ 4 * X →
        ‖(∑ q ∈ (Icc 1 y).filter Nat.Prime, (Real.log q : ℂ) * χ (q : ZMod d)) -
          (if χ = 1 then (y : ℂ) else 0)‖ ≤ C * Real.sqrt y * L X ^ 2 := by
  obtain ⟨K, hK, hGRH⟩ := majorArc_character_bound H
  refine ⟨9 * K + 4, by positivity, ?_⟩
  intro X hX d _ hd χ y hy
  have hL := PowerSavingGap.one_le_L X
  by_cases hy₂ : 2 ≤ y
  · have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
    have hd' : (d : ℝ) ≤ x X := Nat.cast_le.mpr hd
    have hy' : (y : ℝ) ≤ 4 * x X := by unfold x; exact_mod_cast hy
    have harg : 2 * (d : ℝ) * y ≤ (2 * x X) ^ 3 := calc
      _ ≤ 2 * x X * (4 * x X) := by gcongr
      _ = 8 * x X ^ 2 := by ring
      _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg (x X)) (sub_nonneg.mpr hx)]
    have hargpos : 1 ≤ 2 * (d : ℝ) * y := calc
      1 ≤ 2 * (1 : ℝ) * 2 := by norm_num
      _ ≤ _ := by
        gcongr
        · exact_mod_cast (show 1 ≤ d from NeZero.pos d)
        · exact_mod_cast hy₂
    have hlog : Real.log (2 * (d : ℝ) * y) ≤ 3 * L X := by
      have h := Real.log_le_log (zero_lt_one.trans_le hargpos) harg
      rw [Real.log_pow] at h
      unfold L
      push_cast at h
      linarith only [h]
    have hVM := hGRH d χ y 0 hy₂ (by norm_num)
    have hone : expSum (fun _ => 1) y 0 = (y : ℂ) := by
      simp [expSum, e, Nat.card_Icc, nsmul_eq_mul]
    rw [hone] at hVM
    simp only [expSum, mul_zero, e, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
      abs_zero, add_zero, Real.sqrt_one] at hVM
    have hsplit : (∑ q ∈ Icc 1 y, vM q * χ (q : ZMod d)) =
        (∑ q ∈ (Icc 1 y).filter Nat.Prime, (Real.log q : ℂ) * χ (q : ZMod d)) +
          ∑ q ∈ Icc 1 y, (Exc.npL q : ℂ) * χ (q : ZMod d) := by
      rw [sum_filter, ← sum_add_distrib]
      exact sum_congr rfl fun q _ => by
        by_cases hq : q.Prime
        · simp [vM, Exc.npL, hq, ArithmeticFunction.vonMangoldt_apply_prime]
        · simp [vM, Exc.npL, hq]
    have hnp : ‖∑ q ∈ Icc 1 y, (Exc.npL q : ℂ) * χ (q : ZMod d)‖ ≤
        2 * Real.sqrt y * Real.log (y : ℝ) := by
      have hi : Icc 1 y = Ioc 0 y := by ext q; simp only [mem_Icc, mem_Ioc]; omega
      refine (norm_sum_le _ _).trans ((sum_le_sum (g := Exc.npL) fun q _ => ?_).trans ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Exc.npL_nonneg q)]
        exact mul_le_of_le_one_right (Exc.npL_nonneg q) (χ.norm_le_one _)
      · rw [hi]
        exact Exc.sum_npL_le (by omega)
    have hylog : Real.log (y : ℝ) ≤ 2 * L X ^ 2 := by
      have h := Real.log_le_log (by positivity : 0 < (y : ℝ))
        (hy'.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (zero_le_one.trans hx)] :
          4 * x X ≤ (2 * x X) ^ 2))
      rw [Real.log_pow] at h
      push_cast at h
      unfold L at hL ⊢
      nlinarith only [h, hL, sq_nonneg (Real.log (2 * x X))]
    rw [eq_sub_of_add_eq hsplit.symm, sub_right_comm]
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ K * Real.sqrt y * (3 * L X) ^ 2 + 2 * Real.sqrt y * (2 * L X ^ 2) :=
        (add_le_add) (hVM.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.log_nonneg hargpos) hlog 2) (by positivity)))
          (hnp.trans (mul_le_mul_of_nonneg_left hylog (by positivity)))
      _ = _ := by ring
  · have hempty : (Icc 1 y).filter Nat.Prime = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun q hq => ?_
      have := (mem_filter.mp hq).2.two_le
      have := (mem_Icc.mp (mem_filter.mp hq).1).2
      omega
    rw [hempty, sum_empty, zero_sub, norm_neg]
    rcases Nat.eq_zero_or_pos y with rfl | hy₀
    · simp
    · have h : y = 1 := by omega
      subst y
      have hbig : 1 ≤ (9 * K + 4) * L X ^ 2 := calc
        1 ≤ (9 * K + 4) * 1 ^ 2 := by nlinarith only [hK]
        _ ≤ _ := by gcongr
      push_cast
      rw [Real.sqrt_one, mul_one]
      split_ifs <;> simp_all [hbig.trans' zero_le_one]

end

end Goldbach.Semiprime

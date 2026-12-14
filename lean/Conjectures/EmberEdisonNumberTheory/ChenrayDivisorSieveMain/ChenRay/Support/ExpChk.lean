import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Support.ExpChk (e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2).
Adapted for Goldbach Proofs.
-/

namespace ChenRay.Support

open Finset Real

def taySum (x : ℚ) (N : ℕ) : ℚ := ∑ k ∈ range N, x ^ k / (k.factorial : ℚ)

def expLowChk (x : ℚ) (N : ℕ) (r : ℚ) : Bool := decide (0 ≤ x) && decide (r ≤ taySum x N)

def expUpChk (x : ℚ) (M : ℕ) (r : ℚ) : Bool :=
  decide (0 ≤ x) && decide (0 < M) && decide (x ≤ M) && decide (1 ≤ r * (1 - x / M) ^ M)

theorem le_exp_of_chk {x : ℚ} {N : ℕ} {r : ℚ} (h : expLowChk x N r = true) :
    (r : ℝ) ≤ exp (x : ℝ) := by
  unfold expLowChk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hx, hr⟩ := h
  have hxR : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  refine le_trans ?_ (sum_le_exp_of_nonneg hxR N)
  have : ((taySum x N : ℚ) : ℝ) = ∑ i ∈ range N, (x : ℝ) ^ i / (i.factorial : ℝ) := by
    unfold taySum; push_cast [Rat.cast_sum]; rfl
  rw [← this]; exact_mod_cast hr

theorem exp_le_of_chk {x : ℚ} {M : ℕ} {r : ℚ} (h : expUpChk x M r = true) :
    exp (x : ℝ) ≤ (r : ℝ) := by
  unfold expUpChk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hx, hM⟩, hxM⟩, hr⟩ := h
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hxMR : (x : ℝ) ≤ M := by exact_mod_cast hxM
  have h0 : (0 : ℝ) ≤ 1 - (x : ℝ) / M := by
    rw [sub_nonneg, div_le_one hMR]; exact hxMR
  have hrR : (1 : ℝ) ≤ (r : ℝ) * (1 - (x : ℝ) / M) ^ M := by exact_mod_cast hr
  have hpow : (1 - (x : ℝ) / M) ^ M ≤ exp (-(x : ℝ)) := by
    have h1 : 1 - (x : ℝ) / M ≤ exp (-((x : ℝ) / M)) := one_sub_le_exp_neg _
    calc (1 - (x : ℝ) / M) ^ M ≤ exp (-((x : ℝ) / M)) ^ M := pow_le_pow_left₀ h0 h1 M
      _ = exp (-(x : ℝ)) := by
        rw [← exp_nat_mul]; congr 1; field_simp
  have hr0 : (0 : ℝ) ≤ r := by
    by_contra hneg; push Not at hneg
    have : (r : ℝ) * (1 - (x : ℝ) / M) ^ M ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (pow_nonneg h0 M)
    linarith
  have : (1 : ℝ) ≤ r * exp (-(x : ℝ)) := hrR.trans (mul_le_mul_of_nonneg_left hpow hr0)
  rw [exp_neg] at this
  have he := exp_pos (x : ℝ)
  rw [← div_eq_mul_inv, le_div_iff₀ he, one_mul] at this
  exact this

end ChenRay.Support

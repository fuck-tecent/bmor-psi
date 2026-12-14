import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.Nonarchimedean
section

open Filter

namespace AbsoluteValue

variable {F : Type*} [Field F]

theorem isNonarchimedean_of_natCast_le_one {w : AbsoluteValue F ℝ}
    (h : ∀ n : ℕ, w (n : F) ≤ 1) : IsNonarchimedean (w : F → ℝ) := by
  intro x y
  set M := max (w x) (w y) with hM
  have hM0 : (0 : ℝ) ≤ M := le_trans (w.nonneg x) (le_max_left _ _)
  have key : ∀ n : ℕ, w (x + y) ^ (n + 1) ≤ (n + 2 : ℝ) * M ^ (n + 1) := by
    intro n
    rw [← map_pow, add_pow]
    refine le_trans (w.sum_le _ _) ?_
    have hb : ∀ k ∈ Finset.range (n + 2),
        w (x ^ k * y ^ (n + 1 - k) * ((n + 1).choose k : F)) ≤ M ^ (n + 1) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [map_mul, map_mul, map_pow, map_pow]
      have h1 : w x ^ k ≤ M ^ k := pow_le_pow_left₀ (w.nonneg x) (le_max_left _ _) k
      have h2 : w y ^ (n + 1 - k) ≤ M ^ (n + 1 - k) :=
        pow_le_pow_left₀ (w.nonneg y) (le_max_right _ _) _
      calc w x ^ k * w y ^ (n + 1 - k) * w ((n + 1).choose k : F)
          ≤ M ^ k * M ^ (n + 1 - k) * 1 :=
            mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity))
              (h _) (w.nonneg _) (by positivity)
        _ = M ^ (n + 1) := by rw [mul_one, ← pow_add]; congr 1; omega
    calc ∑ k ∈ Finset.range (n + 2), w (x ^ k * y ^ (n + 1 - k) * ((n + 1).choose k : F))
        ≤ ∑ _k ∈ Finset.range (n + 2), M ^ (n + 1) := Finset.sum_le_sum hb
      _ = (n + 2 : ℝ) * M ^ (n + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  by_contra hcon
  rw [not_le] at hcon
  have ha : 0 < w (x + y) := lt_of_le_of_lt hM0 hcon
  set q : ℝ := M / w (x + y) with hq
  have hq0 : 0 ≤ q := div_nonneg hM0 ha.le
  have hq1 : q < 1 := (div_lt_one ha).mpr hcon
  have hone : ∀ n : ℕ, (1 : ℝ) ≤ (n + 2 : ℝ) * q ^ (n + 1) := by
    intro n
    rw [hq, div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos ha _), one_mul]
    exact key n
  have habs : |q| < 1 := by rwa [abs_of_nonneg hq0]
  have hlim : Tendsto (fun n : ℕ => (n + 2 : ℝ) * q ^ (n + 1)) atTop (nhds 0) := by
    have h0 := ((tendsto_self_mul_const_pow_of_abs_lt_one habs).add
      ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).const_mul 2)).mul_const q
    simp only [mul_zero, zero_add, zero_mul] at h0
    refine h0.congr fun n => ?_
    rw [pow_succ]
    ring
  linarith [ge_of_tendsto' hlim hone]

theorem le_one_of_isIntegral {w : AbsoluteValue F ℝ} (hna : IsNonarchimedean (w : F → ℝ))
    (h : ∀ n : ℤ, w (n : F) ≤ 1) {y : F} (hy : IsIntegral ℤ y) : w y ≤ 1 := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨p, hmonic, hp⟩ := hy
  set n := p.natDegree with hn
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [Polynomial.eq_one_of_monic_natDegree_zero hmonic h0] at hp
      simp at hp
    · exact h0
  have hsum : (0 : F) = ∑ i ∈ Finset.range (n + 1), (p.coeff i : F) * y ^ i := by
    rw [← hp, Polynomial.eval₂_eq_sum_range]
    simp [hn]
  rw [Finset.sum_range_succ, hmonic.coeff_natDegree] at hsum
  have hpow : y ^ n = -∑ i ∈ Finset.range n, (p.coeff i : F) * y ^ i := by
    rw [Int.cast_one, one_mul] at hsum
    linear_combination -hsum
  obtain ⟨b, hb, hble⟩ := hna.finset_image_add_of_nonempty
    (fun i => (p.coeff i : F) * y ^ i) (Finset.nonempty_range_iff.mpr hn0.ne')
  have hle : w y ^ n ≤ w y ^ b := by
    rw [← map_pow, hpow, w.map_neg]
    refine hble.trans ?_
    rw [map_mul, map_pow]
    exact mul_le_of_le_one_left (by positivity) (h _)
  have hbn : b + 1 ≤ n := Finset.mem_range.mp hb
  have : w y ^ b < w y ^ n := pow_lt_pow_right₀ hcon (by omega)
  linarith

noncomputable def nonarchRpow {w : AbsoluteValue F ℝ} (hna : IsNonarchimedean (w : F → ℝ))
    {t : ℝ} (ht : 0 < t) : AbsoluteValue F ℝ := by
  refine {
    toFun := fun x => w x ^ t
    map_mul' := ?_
    nonneg' := fun x => Real.rpow_nonneg (w.nonneg x) t
    eq_zero' := ?_, add_le' := ?_ }
  · intro x y
    rw [map_mul, Real.mul_rpow (w.nonneg x) (w.nonneg y)]
  · intro x
    rw [Real.rpow_eq_zero_iff_of_nonneg (w.nonneg x)]
    simp [ht.ne', w.eq_zero]
  · intro x y
    have h1 : w (x + y) ^ t ≤ max (w x) (w y) ^ t :=
      Real.rpow_le_rpow (w.nonneg _) (hna x y) ht.le
    have h2 : max (w x) (w y) ^ t = max (w x ^ t) (w y ^ t) := by
      rcases max_cases (w x) (w y) with ⟨he, hle⟩ | ⟨he, hlt⟩
      · rw [he, max_eq_left (Real.rpow_le_rpow (w.nonneg y) hle ht.le)]
      · rw [he, max_eq_right (Real.rpow_le_rpow (w.nonneg x) hlt.le ht.le)]
    rw [h2] at h1
    exact h1.trans (max_le_add_of_nonneg (Real.rpow_nonneg (w.nonneg x) t)
      (Real.rpow_nonneg (w.nonneg y) t))

@[simp] theorem nonarchRpow_apply {w : AbsoluteValue F ℝ} (hna : IsNonarchimedean (w : F → ℝ))
    {t : ℝ} (ht : 0 < t) (x : F) : nonarchRpow hna ht x = w x ^ t := rfl

end AbsoluteValue

section Examples

example : ¬ ∃ N : AbsoluteValue ℚ ℝ, ∀ x : ℚ, N x = |(x : ℝ)| ^ (2 : ℕ) := by
  rintro ⟨N, hN⟩
  have h1 := N.add_le 1 1
  rw [hN] at h1
  norm_num at h1

example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (a + b) ^ t ≤ a ^ t + b ^ t :=
  Real.rpow_add_le_add_rpow ha hb ht.le ht1

end Examples

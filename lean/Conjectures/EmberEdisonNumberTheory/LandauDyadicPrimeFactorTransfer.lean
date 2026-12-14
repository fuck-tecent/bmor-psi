import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/LargestPrimeFactorExponent.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauDyadicPrimeFactorTransfer : ((Filter.Eventually (fun x : ℝ =>
        ∃ n : ℕ, x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x ∧
          ∃ p : ℕ, p.Prime ∧ p ∣ n ^ 2 + 1 ∧
            x ^ ((13231 : ℝ) / 10000) < (p : ℝ)) Filter.atTop) →
      ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ n ^ 2 + 1 ∧
        (n : ℝ) ^ ((1323 : ℝ) / 1000) < (p : ℝ)) := by
  intro h N
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp h
  let C : ℝ := 13230 * Real.log 2
  let Y : ℝ := max X (max (Real.exp C) (N : ℝ))
  let x := Y + 1
  have hXY : X ≤ Y := le_max_left _ _
  have hNY : (N : ℝ) ≤ Y := (le_max_right _ _).trans (le_max_right _ _)
  have hCY : Real.exp C ≤ Y := (le_max_left _ _).trans (le_max_right _ _)
  have hYx : Y < x := lt_add_of_pos_right Y zero_lt_one
  have hCx : Real.exp C < x := hCY.trans_lt hYx
  have hx : 0 < x := (Real.exp_pos C).trans hCx
  have hlog : 13230 * Real.log 2 < Real.log x := (Real.lt_log_iff_exp_lt hx).mpr hCx
  obtain ⟨n, hxn, h2x, p, hp, hdvd, hpbound⟩ := hX x (hXY.trans hYx.le)
  have hn : N < n := by exact_mod_cast hNY.trans_lt (hYx.trans_le hxn)
  have hsmall : (n : ℝ) ^ ((1323 : ℝ) / 1000) ≤
      (2 * x) ^ ((1323 : ℝ) / 1000) :=
    Real.rpow_le_rpow (Nat.cast_nonneg n) h2x (by norm_num)
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hgap : (2 * x) ^ ((1323 : ℝ) / 1000) < x ^ ((13231 : ℝ) / 10000) := by
    rw [Real.rpow_def_of_pos (mul_pos htwo hx), Real.rpow_def_of_pos hx, Real.exp_lt_exp,
      Real.log_mul htwo.ne' hx.ne']
    linarith only [hlog]
  exact ⟨n, hn, p, hp, hdvd, (hsmall.trans_lt hgap).trans hpbound⟩

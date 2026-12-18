import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

/-
Derived from Alex Gu, A counterexample to the Scholz conjecture on addition chains.
Apache-2.0, pinned source and license:
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/scholz-conjecture/lean
The chain definitions derive from Google DeepMind Formal Conjectures, Apache-2.0.
Copyright 2026 The Formal Conjectures Authors (addition-chain definitions).
Module headers, comments and declaration interfaces adapted for the target checker.
-/

noncomputable section

namespace Scholz.S9_12

private lemma sel_big_bound (t p r : ℝ)
    (h₁ : t ≤ p) (h₂ : 1 ≤ p) (h₃ : (10 : ℝ) ^ 7 * p ≤ r) :
    3 + 400000 * t + p < r / 8 := by linarith

private lemma sel_negative_bound (t p r x : ℝ)
    (h₁ : 3 + 400000 * t + p < r / 8) (h₂ : r / 8 - 1 ≤ x) :
    2 + 400000 * t + p + (-x) < 0 := by linarith

private lemma sel_div_bound (r s d : ℝ) (hs : 1 ≤ s) (hd : r * s / 2 - 1 ≤ d) :
    r / 8 - 1 ≤ (1 / (2 * (2 * s))) * d := by
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith : 0 < 2 * (2 * s))]
  nlinarith only [hs, hd]

set_option maxRecDepth 32768 in
private lemma sel_exp_neg (T x M : ℝ) (D0 D1 : ℕ)
    (hT : (10 : ℝ) ^ 7 ≤ T) (hT1 : 1 ≤ T) (hx : x = 1 / (2 * M))
    (hD1 : (D1 : ℝ) = T ^ 200000) (hD0 : T ^ 300000 / 2 - 1 ≤ (D0 : ℝ))
    (hM : M = 2 * T ^ 25000) :
    2 + 400000 * T + D1 + (-x * D0) < 0 := by
  generalize hP : (T ^ (200000 : ℕ) : ℝ) = P at hD1
  set R : ℝ := T ^ (275000 : ℕ) with hR
  clear_value R
  rw [hD1]
  have hxD : x * D0 ≥ R / 8 - 1 := by
    have hp : R * T ^ 25000 = T ^ 300000 := by rw [hR, ← pow_add]
    rw [← hp] at hD0
    rw [hx, hM]
    exact sel_div_bound R (T ^ 25000) (D0 : ℝ) (one_le_pow₀ hT1) hD0
  have hbig : 3 + 400000 * T + P < R / 8 := by
    have a1 : T ≤ P := by
      rw [← hP]
      calc T = T ^ 1 := (pow_one T).symm
        _ ≤ T ^ 200000 := pow_le_pow_right₀ hT1 (by norm_num)
    have a2 : (1 : ℝ) ≤ P := by rw [← hP]; exact one_le_pow₀ hT1
    have a3 : (10 : ℝ) ^ 7 * P ≤ R := by
      rw [← hP, hR]
      calc (10 : ℝ) ^ 7 * T ^ 200000 ≤ T * T ^ 200000 := mul_le_mul_of_nonneg_right hT (by positivity)
        _ = T ^ 200001 := (pow_succ' T 200000).symm
        _ ≤ T ^ 275000 := pow_le_pow_right₀ hT1 (by norm_num)
    exact sel_big_bound T P R a1 a2 a3
  rw [neg_mul]
  exact sel_negative_bound T P R (x * D0) hbig hxD

set_option maxRecDepth 32768 in
lemma sel_numeric (T Λc M : ℝ) (D0 D1 : ℕ) (hT : (10 : ℝ) ^ 7 ≤ T) (hΛ0 : 0 ≤ Λc)
    (hΛ : Λc ≤ 6 * T ^ 400000) (hD1 : (D1 : ℝ) = T ^ 200000)
    (hD0 : T ^ 300000 / 2 - 1 ≤ (D0 : ℝ)) (hM : M = 2 * T ^ 25000) :
    Λc * 2 ^ D1 * (1 - 1 / (2 * M)) ^ D0 < 1 := by
  have hT1 : 1 ≤ T := le_trans (by norm_num) hT
  have hT0 : 0 < T := by linarith
  have hMpos : 0 < M := by rw [hM]; positivity
  set x := 1 / (2 * M) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one (by positivity)]
    rw [hM]
    have : (1 : ℝ) ≤ T ^ 25000 := one_le_pow₀ hT1
    linarith
  
  have h1 : (1 - x) ^ D0 ≤ Real.exp (-x * D0) := by
    have hb : 0 ≤ 1 - x := by linarith
    have : 1 - x ≤ Real.exp (-x) := by
      have := Real.add_one_le_exp (-x); linarith
    calc (1 - x) ^ D0 ≤ (Real.exp (-x)) ^ D0 := pow_le_pow_left₀ hb this D0
      _ = Real.exp (-x * D0) := by rw [← Real.exp_nat_mul]; ring_nf
  
  have h2 : (2 : ℝ) ^ D1 ≤ Real.exp D1 := by
    calc (2 : ℝ) ^ D1 = Real.exp (Real.log 2) ^ D1 := by rw [Real.exp_log (by norm_num)]
      _ = Real.exp (D1 * Real.log 2) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp D1 := by
          apply Real.exp_le_exp.mpr
          have := Real.log_two_lt_d9
          have : (0 : ℝ) ≤ D1 := by positivity
          nlinarith
  
  have h3 : Λc ≤ Real.exp (2 + 400000 * T) := by
    refine hΛ.trans ?_
    have hlogT : Real.log T ≤ T := by
      have := Real.log_le_sub_one_of_pos hT0; linarith
    have hlog6 : Real.log 6 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he := Real.exp_one_gt_d9
      have e2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [e2]; nlinarith
    calc 6 * T ^ 400000 = Real.exp (Real.log (6 * T ^ 400000)) := (Real.exp_log (by positivity)).symm
      _ = Real.exp (Real.log 6 + 400000 * Real.log T) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring_nf
      _ ≤ Real.exp (2 + 400000 * T) := by
          apply Real.exp_le_exp.mpr; nlinarith
  
  have hneg := sel_exp_neg T x M D0 D1 hT hT1 hx hD1 hD0 hM
  have hpos2 : (0 : ℝ) ≤ 2 ^ D1 := by positivity
  have hpos3 : (0 : ℝ) ≤ (1 - x) ^ D0 := pow_nonneg (by linarith) D0
  calc Λc * 2 ^ D1 * (1 - x) ^ D0 ≤ Real.exp (2 + 400000 * T) * Real.exp D1 * Real.exp (-x * D0) := by
        apply mul_le_mul (mul_le_mul h3 h2 hpos2 (by positivity)) h1 hpos3 (by positivity)
    _ = Real.exp (2 + 400000 * T + D1 + (-x * D0)) := by rw [← Real.exp_add, ← Real.exp_add]
    _ < Real.exp 0 := Real.exp_lt_exp.mpr hneg
    _ = 1 := Real.exp_zero

end Scholz.S9_12

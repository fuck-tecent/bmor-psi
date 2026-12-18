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

noncomputable def lam (q : ℕ) : ℝ := Real.logb 2 q

noncomputable def Tq (q : ℕ) : ℝ := (q : ℝ) ^ ((1 : ℝ) / 100000)

set_option maxRecDepth 32768 in
structure H30 (q : ℕ) : Prop where
  bound : ((2 : ℝ) ^ 1000) ^ 100 * (1 + lam q) ^ 100 < (q : ℝ) ^ ((1 : ℝ) / 1000)

section
variable {q : ℕ}

set_option maxRecDepth 32768 in
lemma one_le_q (h : H30 q) : 1 ≤ q := by
  by_contra hq
  have hq0 : q = 0 := by omega
  replace h := h.bound
  unfold lam at h
  rw [hq0] at h
  simp at h
  have : (0 : ℝ) < ((2 : ℝ) ^ 1000) ^ 100 := by positivity
  exact lt_asymm this h

set_option maxRecDepth 4096 in
lemma lam_nonneg (h : H30 q) : 0 ≤ lam q := by
  unfold lam
  apply Real.logb_nonneg (by norm_num)
  exact_mod_cast one_le_q h

set_option maxRecDepth 4096 in
lemma Tq_pos (h : H30 q) : 0 < Tq q := by
  unfold Tq
  apply Real.rpow_pos_of_pos
  exact_mod_cast one_le_q h

set_option maxRecDepth 4096 in
lemma Tq_pow (h : H30 q) : (Tq q) ^ 100000 = (q : ℝ) := by
  unfold Tq
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

set_option maxRecDepth 4096 in
lemma q_rpow_1000 (h : H30 q) : (q : ℝ) ^ ((1 : ℝ) / 1000) = (Tq q) ^ 100 := by
  unfold Tq
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

set_option maxRecDepth 32768 in
lemma Z_lt_Tq (h : H30 q) : (2 : ℝ) ^ 1000 * (1 + lam q) < Tq q := by
  have h' := h.bound
  rw [q_rpow_1000 h, ← mul_pow] at h'
  have h0 : 0 ≤ (2 : ℝ) ^ 1000 * (1 + lam q) := by
    have := lam_nonneg h; positivity
  exact (pow_lt_pow_iff_left₀ h0 (Tq_pos h).le (by norm_num)).mp h'

set_option maxRecDepth 32768 in
lemma Tq_big (h : H30 q) : (2 : ℝ) ^ 1000 ≤ Tq q := by
  have h1 := Z_lt_Tq h
  have h2 := lam_nonneg h
  have hZ : (0 : ℝ) < 2 ^ 1000 := by positivity
  have h3 := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ 1 + lam q) hZ.le
  rw [mul_one] at h3
  exact h3.trans h1.le

set_option maxRecDepth 4096 in
lemma one_le_Tq (h : H30 q) : 1 ≤ Tq q :=
  le_trans (one_le_pow₀ (by norm_num)) (Tq_big h)

set_option maxRecDepth 32768 in
lemma lam_le_Tq (h : H30 q) : (2 : ℝ) ^ 1000 * lam q < Tq q := by
  have h1 := Z_lt_Tq h
  have hZ : (0 : ℝ) < 2 ^ 1000 := by positivity
  exact lt_trans (mul_lt_mul_of_pos_left (by linarith : lam q < 1 + lam q) hZ) h1

set_option maxRecDepth 4096 in
lemma q_cast_pow (h : H30 q) (k : ℕ) : ((q ^ k : ℕ) : ℝ) = (Tq q) ^ (100000 * k) := by
  push_cast
  rw [← Tq_pow h, ← pow_mul]

set_option maxRecDepth 4096 in
lemma Tq_pow_mono (h : H30 q) {a b : ℕ} (hab : a ≤ b) : (Tq q) ^ a ≤ (Tq q) ^ b :=
  pow_le_pow_right₀ (one_le_Tq h) hab

set_option maxRecDepth 4096 in
lemma two_le_q (h : H30 q) : 2 ≤ q := by
  have h1 : (2 : ℝ) ≤ (Tq q) ^ 100000 := by
    have h1 := Tq_big h
    have h2 : (2 : ℝ) ≤ 2 ^ 1000 := le_self_pow₀ (by norm_num) (by norm_num)
    have h3 : Tq q ≤ (Tq q) ^ 100000 := by
      calc Tq q = (Tq q) ^ 1 := (pow_one _).symm
        _ ≤ (Tq q) ^ 100000 := Tq_pow_mono h (by norm_num)
    exact h2.trans (h1.trans h3)
  rw [Tq_pow h] at h1
  exact_mod_cast h1

set_option maxRecDepth 4096 in
lemma one_le_lam (h : H30 q) : 1 ≤ lam q := by
  unfold lam
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by have := two_le_q h; omega : 0 < q))]
  simp only [Real.rpow_one]
  exact_mod_cast two_le_q h

set_option maxRecDepth 4096 in
lemma q_rpow_eq (h : H30 q) (n : ℕ) : (q : ℝ) ^ ((n : ℝ) / 100000) = (Tq q) ^ n := by
  unfold Tq
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; ring

lemma two_pow_ge (n : ℕ) (hn : n ≤ 1000) : (2 : ℝ) ^ n ≤ 2 ^ 1000 :=
  pow_le_pow_right₀ (by norm_num) hn

set_option maxRecDepth 32768 in
lemma q_sq_big (h : H30 q) : 400 * lam q < (q : ℝ) ^ 2 := by
  have h1 := lam_le_Tq h
  have hL := lam_nonneg h
  have h400 : (400 : ℝ) ≤ 2 ^ 1000 :=
    le_trans (by norm_num : (400 : ℝ) ≤ 2 ^ 9) (two_pow_ge 9 (by norm_num))
  have h2 : (400 : ℝ) * lam q ≤ 2 ^ 1000 * lam q := mul_le_mul_of_nonneg_right h400 hL
  have h3 : Tq q ≤ (q : ℝ) ^ 2 := by
    rw [← Tq_pow h, ← pow_mul]
    calc Tq q = Tq q ^ 1 := (pow_one _).symm
      _ ≤ _ := Tq_pow_mono h (by norm_num)
  exact lt_of_le_of_lt h2 (lt_of_lt_of_le h1 h3)

private theorem lt_of_le_pow_of_lt_exp (t x y : ℝ) (m n : ℕ)
    (ht : 1 < t) (hmn : m < n) (hx : x ≤ t ^ m) (hy : t ^ n = y) : x < y :=
  hy ▸ hx.trans_lt (pow_lt_pow_right₀ ht hmn)

set_option maxRecDepth 32768 in
lemma card_lt_two_pow (h : H30 q) (A B : ℝ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : A ≤ 2 ^ 1000 * (q : ℝ) ^ 4)
    (hB : B ≤ 2 ^ 1000 * (q : ℝ) ^ ((400100 : ℝ) / 100000)) (n : ℕ) (hn : 100 * lam q ≤ n) :
    A * B < 2 ^ n := by
  have hT1 := one_le_Tq h
  have hTZ := Tq_big h
  have hq4 : (q : ℝ) ^ 4 = (Tq q) ^ 400000 := by rw [← Tq_pow h, ← pow_mul]
  have hqB : (q : ℝ) ^ ((400100 : ℝ) / 100000) = (Tq q) ^ 400100 := by
    have := q_rpow_eq h 400100; push_cast at this; exact this
  rw [hq4] at hA
  rw [hqB] at hB
  have hZ0 : (0 : ℝ) ≤ 2 ^ 1000 := by positivity
  have hAB : A * B ≤ (Tq q) ^ 800102 := by
    calc A * B ≤ (2 ^ 1000 * (Tq q) ^ 400000) * (2 ^ 1000 * (Tq q) ^ 400100) :=
          mul_le_mul hA hB hB0 (by positivity)
      _ ≤ (Tq q * (Tq q) ^ 400000) * (Tq q * (Tq q) ^ 400100) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right hTZ (by positivity)
          · exact mul_le_mul_of_nonneg_right hTZ (by positivity)
          · positivity
          · positivity
      _ = (Tq q) ^ 800102 := by ring
  have hT2 : 1 < Tq q :=
    lt_of_lt_of_le (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) (by norm_num : 1000 ≠ 0)) hTZ
  have hq100 : (Tq q) ^ 10000000 = (q : ℝ) ^ 100 := by rw [← Tq_pow h, ← pow_mul]
  have hqpos : (0 : ℝ) < q := by have := one_le_q h; exact_mod_cast (by omega : 0 < q)
  have h2 : (q : ℝ) ^ 100 ≤ 2 ^ n := by
    have e1 : (q : ℝ) ^ 100 = (2 : ℝ) ^ (100 * lam q) := by
      unfold lam
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hqpos]
      exact (Real.rpow_natCast (q : ℝ) 100).symm
    rw [e1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hn
  have hexp : (800102 : ℕ) < 10000000 := by decide
  exact (lt_of_le_pow_of_lt_exp (Tq q) (A * B) ((q : ℝ) ^ 100)
    800102 10000000 hT2 hexp hAB hq100).trans_le h2

set_option maxRecDepth 4096 in
lemma lam_big (h : H30 q) : (10 : ℝ) ^ 8 ≤ lam q := by
  have hT := Tq_big h
  have hq : (2 : ℝ) ^ (100000000 : ℕ) ≤ q := by
    rw [← Tq_pow h]
    calc (2 : ℝ) ^ (100000000 : ℕ) = ((2 : ℝ) ^ 1000) ^ 100000 := by rw [← pow_mul]
      _ ≤ (Tq q) ^ 100000 := pow_le_pow_left₀ (by positivity) hT 100000
  have hqpos : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq
  unfold lam
  rw [Real.le_logb_iff_rpow_le (by norm_num) hqpos]
  calc (2 : ℝ) ^ ((10 : ℝ) ^ 8) = (2 : ℝ) ^ (100000000 : ℕ) := by
        rw [← Real.rpow_natCast]; norm_num
    _ ≤ q := hq

set_option maxRecDepth 32768 in
lemma q_gt_lam (h : H30 q) : (2 : ℝ) ^ 1000 * (1 + lam q) < q := by
  have h1 := Z_lt_Tq h
  have h2 : Tq q ≤ q := by
    rw [← Tq_pow h]
    calc Tq q = Tq q ^ 1 := (pow_one _).symm
      _ ≤ _ := Tq_pow_mono h (by norm_num)
  linarith

set_option maxRecDepth 4096 in
lemma logb_q_pow (h : H30 q) (k : ℕ) : Real.logb 2 ((q : ℝ) ^ k) = k * lam q := by
  unfold lam
  rw [Real.logb_pow]

end

end Scholz.S9_12

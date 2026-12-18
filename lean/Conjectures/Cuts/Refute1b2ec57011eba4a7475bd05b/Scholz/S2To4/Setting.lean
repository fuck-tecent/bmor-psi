import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S2To4.Group

/-
Derived from Alex Gu, A counterexample to the Scholz conjecture on addition chains.
Apache-2.0, pinned source and license:
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/scholz-conjecture/lean
The chain definitions derive from Google DeepMind Formal Conjectures, Apache-2.0.
Copyright 2026 The Formal Conjectures Authors (addition-chain definitions).
Module headers, comments and declaration interfaces adapted for the target checker.
-/

noncomputable section

namespace Scholz

open Finset

structure Setting where
  C : Chain
  n : ℕ
  c : ℕ
  K : ℕ
  hY : C.a C.N = 2 ^ n - 1
  hN : C.N ≤ n - 1 + c + K
  hn : 2 ^ c < n
  hK : 2 ^ 20 ≤ K

namespace Setting

variable (P : Setting)

lemma n_pos : 0 < P.n := lt_of_le_of_lt (Nat.zero_le _) P.hn

lemma nu_Y : nu (P.C.a P.C.N) = P.n := by rw [P.hY, nu_two_pow_sub_one]

lemma Y_ge : 2 ^ (P.n - 1) ≤ P.C.a P.C.N := by
  rw [P.hY]
  have h := P.n_pos
  obtain ⟨m, hm⟩ : ∃ m, P.n = m + 1 := ⟨P.n - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel, pow_succ]
  have := Nat.one_le_two_pow (n := m)
  omega

lemma Y_lt : P.C.a P.C.N < 2 ^ P.n := by
  rw [P.hY]; have := Nat.one_le_two_pow (n := P.n); omega

lemma logY_ge : (P.n : ℝ) - 1 ≤ Real.logb 2 (P.C.a P.C.N) := by
  have h1 : ((2 : ℝ) ^ (P.n - 1 : ℕ)) ≤ (P.C.a P.C.N : ℝ) := by exact_mod_cast P.Y_ge
  have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
  have : ((P.n - 1 : ℕ) : ℝ) = (P.n : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := P.n_pos; omega)]; simp
  linarith

lemma logY_lt : Real.logb 2 (P.C.a P.C.N) < P.n := by
  have hpos : (0 : ℝ) < P.C.a P.C.N := by exact_mod_cast P.C.a_pos le_rfl
  have h1 : (P.C.a P.C.N : ℝ) < (2 : ℝ) ^ P.n := by exact_mod_cast P.Y_lt
  have h2 := Real.logb_lt_logb (b := 2) (by norm_num) hpos h1
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2

lemma sum_δ_le : ∑ j ∈ Icc 1 P.C.N, P.C.δ j ≤ P.c + P.K := by
  rw [P.C.sum_δ]
  have h1 := P.logY_ge
  have h2 : (P.C.N : ℝ) ≤ (P.n : ℝ) - 1 + P.c + P.K := by
    have := P.hN
    have hn := P.n_pos
    have : (P.C.N : ℝ) ≤ ((P.n - 1 + P.c + P.K : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega)] at this
    simpa using this
  linarith

lemma two_pow_c_lt (z : ℕ) (hz : 1 ≤ z) :
    2 ^ P.c < ((2 * z + 4) * P.C.nB z + 1) * 2 ^ P.C.nF z := by
  have := P.C.weight_le' z hz
  rw [P.nu_Y] at this
  exact lt_of_lt_of_le P.hn this

end Setting

end Scholz

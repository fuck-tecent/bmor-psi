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

namespace Scholz

open Finset

structure Chain where
  N : ℕ
  a : ℕ → ℕ
  bp : ℕ → ℕ
  sp : ℕ → ℕ
  a_zero : a 0 = 1
  a_lt_succ : ∀ j, j < N → a j < a (j + 1)
  bp_lt : ∀ j, 0 < j → j ≤ N → bp j < j
  sp_le_bp : ∀ j, 0 < j → j ≤ N → sp j ≤ bp j
  a_eq : ∀ j, 0 < j → j ≤ N → a j = a (bp j) + a (sp j)

namespace Chain

variable (C : Chain)

lemma sp_lt {j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) : C.sp j < j :=
  lt_of_le_of_lt (C.sp_le_bp j h0 hN) (C.bp_lt j h0 hN)

lemma a_lt_of_lt {i j : ℕ} (hij : i < j) (hj : j ≤ C.N) : C.a i < C.a j := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · exact lt_trans (ih h (by omega)) (C.a_lt_succ k (by omega))
    · subst h; exact C.a_lt_succ i (by omega)

lemma a_le_of_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ C.N) : C.a i ≤ C.a j := by
  rcases lt_or_eq_of_le hij with h | h
  · exact le_of_lt (C.a_lt_of_lt h hj)
  · rw [h]

lemma a_pos {j : ℕ} (hj : j ≤ C.N) : 0 < C.a j := by
  have := C.a_le_of_le (Nat.zero_le j) hj
  rw [C.a_zero] at this; omega

lemma a_lt_iff {i j : ℕ} (hi : i ≤ C.N) (hj : j ≤ C.N) : C.a i < C.a j ↔ i < j := by
  constructor
  · intro h; by_contra h'; rw [not_lt] at h'
    exact absurd h (not_lt.mpr (C.a_le_of_le h' hi))
  · intro h; exact C.a_lt_of_lt h hj

lemma a_le_iff {i j : ℕ} (hi : i ≤ C.N) (hj : j ≤ C.N) : C.a i ≤ C.a j ↔ i ≤ j := by
  rw [← not_lt, C.a_lt_iff hj hi, not_lt]

def bv (j : ℕ) : ℕ := C.a (C.bp j)
 
def sv (j : ℕ) : ℕ := C.a (C.sp j)

lemma bv_add_sv {j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) : C.bv j + C.sv j = C.a j :=
  (C.a_eq j h0 hN).symm

lemma sv_le_bv {j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) : C.sv j ≤ C.bv j :=
  C.a_le_of_le (C.sp_le_bp j h0 hN) (by have := C.bp_lt j h0 hN; omega)

lemma sv_pos {j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) : 0 < C.sv j :=
  C.a_pos (by have := C.sp_lt h0 hN; omega)

lemma bv_le_prev {j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) : C.bv j ≤ C.a (j - 1) :=
  C.a_le_of_le (by have := C.bp_lt j h0 hN; omega) (by omega)

lemma a_le_two_mul_prev {j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) : C.a j ≤ 2 * C.a (j - 1) := by
  have h1 := C.bv_le_prev h0 hN
  have h2 := C.sv_le_bv h0 hN
  have h3 := C.bv_add_sv h0 hN
  omega

lemma prev_lt {j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) : C.a (j - 1) < C.a j :=
  C.a_lt_of_lt (by omega) hN

noncomputable def g (j : ℕ) : ℝ := Real.logb 2 ((C.bv j : ℝ) / C.sv j)

noncomputable def δ (j : ℕ) : ℝ := 1 - Real.logb 2 ((C.a j : ℝ) / C.a (j - 1))

lemma g_nonneg {j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) : 0 ≤ C.g j := by
  unfold g
  apply Real.logb_nonneg (by norm_num)
  have hs : (0 : ℝ) < C.sv j := by exact_mod_cast C.sv_pos h0 hN
  rw [le_div_iff₀ hs, one_mul]
  exact_mod_cast C.sv_le_bv h0 hN

lemma δ_nonneg {j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) : 0 ≤ C.δ j := by
  unfold δ
  have hp : (0 : ℝ) < C.a (j - 1) := by exact_mod_cast C.a_pos (by omega)
  have hle : (C.a j : ℝ) / C.a (j - 1) ≤ 2 := by
    rw [div_le_iff₀ hp]; exact_mod_cast C.a_le_two_mul_prev h0 hN
  have hpos : (0 : ℝ) < (C.a j : ℝ) / C.a (j - 1) := by
    apply div_pos _ hp; exact_mod_cast C.a_pos hN
  have : Real.logb 2 ((C.a j : ℝ) / C.a (j - 1)) ≤ 1 := by
    calc Real.logb 2 ((C.a j : ℝ) / C.a (j - 1)) ≤ Real.logb 2 2 :=
          Real.logb_le_logb_of_le (by norm_num) hpos hle
      _ = 1 := Real.logb_self_eq_one (by norm_num)
  linarith

lemma sum_δ : ∑ j ∈ Icc 1 C.N, C.δ j = C.N - Real.logb 2 (C.a C.N) := by
  have key : ∀ M, M ≤ C.N → ∑ j ∈ Icc 1 M, C.δ j = M - Real.logb 2 (C.a M) := by
    intro M
    induction M with
    | zero => intro _; simp [C.a_zero]
    | succ k ih =>
      intro hk
      rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
      unfold δ
      simp only [Nat.add_sub_cancel]
      have h1 : (0 : ℝ) < C.a k := by exact_mod_cast C.a_pos (by omega)
      have h2 : (0 : ℝ) < C.a (k + 1) := by exact_mod_cast C.a_pos hk
      rw [Real.logb_div h2.ne' h1.ne']
      push_cast; ring
  exact key C.N le_rfl

open Classical in
 
noncomputable def Fset (z : ℕ) : Finset ℕ := (Icc 1 C.N).filter (fun j => (z : ℝ) ≤ C.g j)

open Classical in
 
noncomputable def Bset (z : ℕ) : Finset ℕ :=
  (Icc 1 C.N).filter (fun j => C.g j < z ∧ 1 / 4 ≤ C.δ j)

open Classical in
 
noncomputable def Gset (z : ℕ) : Finset ℕ :=
  (Icc 1 C.N).filter (fun j => C.g j < z ∧ C.δ j < 1 / 4)

noncomputable def nF (z : ℕ) : ℕ := (C.Fset z).card
 
noncomputable def nB (z : ℕ) : ℕ := (C.Bset z).card

open Classical in
 
noncomputable def h (z : ℕ) (j : ℕ) : ℕ := ((Icc 1 j).filter (fun i => i ∈ C.Gset z)).card

noncomputable def H (z : ℕ) : ℕ := C.h z C.N

noncomputable def l (z : ℕ) (j : ℕ) : ℕ := C.h z j - C.h z (C.sp j)

lemma mem_Fset {z j : ℕ} : j ∈ C.Fset z ↔ (0 < j ∧ j ≤ C.N) ∧ (z : ℝ) ≤ C.g j := by
  classical
  simp only [Fset, Finset.mem_filter, Finset.mem_Icc, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

lemma mem_Bset {z j : ℕ} : j ∈ C.Bset z ↔ (0 < j ∧ j ≤ C.N) ∧ C.g j < z ∧ 1 / 4 ≤ C.δ j := by
  classical
  simp only [Bset, Finset.mem_filter, Finset.mem_Icc, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

lemma mem_Gset {z j : ℕ} : j ∈ C.Gset z ↔ (0 < j ∧ j ≤ C.N) ∧ C.g j < z ∧ C.δ j < 1 / 4 := by
  classical
  simp only [Gset, Finset.mem_filter, Finset.mem_Icc, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

lemma trichotomy (z : ℕ) {j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) :
    j ∈ C.Fset z ∨ j ∈ C.Bset z ∨ j ∈ C.Gset z := by
  rw [C.mem_Fset, C.mem_Bset, C.mem_Gset]
  by_cases hg : (z : ℝ) ≤ C.g j
  · exact Or.inl ⟨⟨h0, hN⟩, hg⟩
  · rw [not_le] at hg
    by_cases hd : 1 / 4 ≤ C.δ j
    · exact Or.inr (Or.inl ⟨⟨h0, hN⟩, hg, hd⟩)
    · rw [not_le] at hd; exact Or.inr (Or.inr ⟨⟨h0, hN⟩, hg, hd⟩)

end Chain

def nu (x : ℕ) : ℕ := (Nat.digits 2 x).sum

end Scholz

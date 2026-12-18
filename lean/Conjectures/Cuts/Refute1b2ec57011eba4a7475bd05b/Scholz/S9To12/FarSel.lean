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

open Finset

namespace Scholz.S9_12

theorem exists_good_sel {ι Λ Bnd : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ]
    [DecidableEq Bnd] (O : ι → Finset Bnd) (hO : ∀ i, (O i).Nonempty) (M : ℝ) (hM1 : 1 ≤ M)
    (hM : ∀ i, ((O i).card : ℝ) ≤ M) (bx : Λ → ι → Option Bnd)
    (hbx : ∀ x i b, bx x i = some b → b ∈ O i) (Bg : Finset Λ) (D0 D1 : ℕ)
    (hD0 : ∀ x ∈ Bg, D0 ≤ (univ.filter fun i => (bx x i).isSome).card)
    (hsmall : (Fintype.card Λ : ℝ) * 2 ^ D1 * (1 - 1 / (2 * M)) ^ D0 < 1) :
    ∃ s : ι → Bnd, (∀ i, s i ∈ O i) ∧
      ∀ x ∈ Bg, D1 ≤ (univ.filter fun i => bx x i = some (s i)).card := by
  classical
  set Ω := Fintype.piFinset O with hΩ
  set r : ℝ := 1 - 1 / (2 * M) with hr
  have hM0 : 0 < M := by linarith
  have hr0 : 0 ≤ r := by
    rw [hr]; have : 1 / (2 * M) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hr1 : r ≤ 1 := by rw [hr]; have : 0 ≤ 1 / (2 * M) := by positivity
                         linarith
  have hΩcard : (Ω.card : ℝ) = ∏ i, ((O i).card : ℝ) := by
    rw [hΩ, Fintype.card_piFinset]; push_cast; rfl
  have hΩpos : 0 < (Ω.card : ℝ) := by
    rw [hΩcard]; exact Finset.prod_pos (fun i _ => by exact_mod_cast (hO i).card_pos)
  
  let Wt : Λ → ι → Bnd → ℝ := fun x i o => if bx x i = some o then 1 / 2 else 1
  
  set A : Λ → Finset (ι → Bnd) := fun x =>
    Ω.filter fun s => (univ.filter fun i => bx x i = some (s i)).card < D1 with hA
  have hprod_eq : ∀ x (s : ι → Bnd), ∏ i, Wt x i (s i) =
      (1 / 2 : ℝ) ^ (univ.filter fun i => bx x i = some (s i)).card := by
    intro x s
    simp only [Wt]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hAx : ∀ x ∈ Bg, ((A x).card : ℝ) ≤ 2 ^ D1 * (Ω.card * r ^ D0) := by
    intro x hx
    
    have h1 : ((A x).card : ℝ) ≤ 2 ^ D1 * ∑ s ∈ Ω, ∏ i, Wt x i (s i) := by
      have : ∀ s ∈ A x, (1 : ℝ) ≤ 2 ^ D1 * ∏ i, Wt x i (s i) := by
        intro s hs
        have hlt := (Finset.mem_filter.mp hs).2
        rw [hprod_eq]
        set t := (univ.filter fun i => bx x i = some (s i)).card
        have : (2 : ℝ) ^ D1 * (1 / 2) ^ t = 2 ^ (D1 - t) := by
          rw [one_div, inv_pow, ← pow_sub₀ (2 : ℝ) (by norm_num) hlt.le]
        rw [this]; exact one_le_pow₀ (by norm_num)
      calc ((A x).card : ℝ) = ∑ s ∈ A x, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ s ∈ A x, 2 ^ D1 * ∏ i, Wt x i (s i) := Finset.sum_le_sum this
        _ ≤ ∑ s ∈ Ω, 2 ^ D1 * ∏ i, Wt x i (s i) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro s _ _
            apply mul_nonneg (by positivity)
            apply Finset.prod_nonneg; intro i _; simp only [Wt]; split_ifs <;> norm_num
        _ = 2 ^ D1 * ∑ s ∈ Ω, ∏ i, Wt x i (s i) := by rw [Finset.mul_sum]
    
    have h2 : ∑ s ∈ Ω, ∏ i, Wt x i (s i) = ∏ i, ∑ o ∈ O i, Wt x i o := by
      rw [hΩ, Finset.prod_univ_sum]
    have h3 : ∀ i, ∑ o ∈ O i, Wt x i o ≤ ((O i).card : ℝ) * (if (bx x i).isSome then r else 1) := by
      intro i
      cases hb : bx x i with
      | none =>
        simp [Wt, hb]
      | some b =>
        simp only [Option.isSome_some, if_true]
        have hbO := hbx x i b hb
        have : ∑ o ∈ O i, Wt x i o = ((O i).card : ℝ) - 1 / 2 := by
          rw [← Finset.add_sum_erase _ _ hbO]
          simp only [Wt, hb, if_true]
          rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
          · rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hbO]
            have : 1 ≤ (O i).card := Finset.card_pos.mpr ⟨b, hbO⟩
            push_cast [this]; ring
          · intro o ho
            rw [if_neg]; intro h; exact (Finset.mem_erase.mp ho).1 (Option.some_injective _ h).symm
        rw [this, hr]
        have hc : 1 ≤ ((O i).card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr ⟨b, hbO⟩)
        have : ((O i).card : ℝ) * (1 / (2 * M)) ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hM i]
        nlinarith
    have h4 : ∏ i, ∑ o ∈ O i, Wt x i o ≤ Ω.card * r ^ D0 := by
      calc ∏ i, ∑ o ∈ O i, Wt x i o ≤ ∏ i, (((O i).card : ℝ) * (if (bx x i).isSome then r else 1)) := by
            apply Finset.prod_le_prod₀
            · intro i _; apply Finset.sum_nonneg; intro o _; simp only [Wt]; split_ifs <;> norm_num
            · intro i _; exact h3 i
        _ = Ω.card * r ^ (univ.filter fun i => (bx x i).isSome).card := by
            rw [Finset.prod_mul_distrib, hΩcard, Finset.prod_ite, Finset.prod_const_one, mul_one,
              Finset.prod_const]
        _ ≤ Ω.card * r ^ D0 := by
            apply mul_le_mul_of_nonneg_left _ hΩpos.le
            exact pow_le_pow_of_le_one hr0 hr1 (hD0 x hx)
    rw [h2] at h1
    calc ((A x).card : ℝ) ≤ 2 ^ D1 * ∏ i, ∑ o ∈ O i, Wt x i o := h1
      _ ≤ 2 ^ D1 * (Ω.card * r ^ D0) := mul_le_mul_of_nonneg_left h4 (by positivity)
  
  have hcover : (Bg.biUnion A).card < Ω.card := by
    have h1 := Finset.card_biUnion_le (s := Bg) (t := A)
    have h2 : ∑ x ∈ Bg, ((A x).card : ℝ) ≤ Bg.card * (2 ^ D1 * (Ω.card * r ^ D0)) := by
      calc ∑ x ∈ Bg, ((A x).card : ℝ) ≤ ∑ x ∈ Bg, 2 ^ D1 * (Ω.card * r ^ D0) := Finset.sum_le_sum hAx
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (Bg.card : ℝ) ≤ Fintype.card Λ := by exact_mod_cast Finset.card_le_univ Bg
    have h4 : (Bg.card : ℝ) * (2 ^ D1 * (Ω.card * r ^ D0)) < Ω.card := by
      calc (Bg.card : ℝ) * (2 ^ D1 * (Ω.card * r ^ D0))
          ≤ Fintype.card Λ * (2 ^ D1 * (Ω.card * r ^ D0)) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (Fintype.card Λ * 2 ^ D1 * r ^ D0) * Ω.card := by ring
        _ < 1 * Ω.card := mul_lt_mul_of_pos_right hsmall hΩpos
        _ = Ω.card := one_mul _
    have : ((Bg.biUnion A).card : ℝ) ≤ ∑ x ∈ Bg, ((A x).card : ℝ) := by
      have := h1; push_cast at this ⊢; exact_mod_cast this
    exact_mod_cast lt_of_le_of_lt (this.trans h2) h4
  obtain ⟨s, hs, hsA⟩ : ∃ s ∈ Ω, s ∉ Bg.biUnion A := by
    by_contra hcon
    push Not at hcon
    have : Ω ⊆ Bg.biUnion A := fun s hs => hcon s hs
    have := Finset.card_le_card this
    omega
  refine ⟨s, fun i => (Fintype.mem_piFinset.mp hs) i, ?_⟩
  intro x hx
  by_contra hlt
  push Not at hlt
  apply hsA
  exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hs, hlt⟩⟩

end Scholz.S9_12

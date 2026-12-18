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

theorem card_near_heads {Slot Head : Type*} [DecidableEq Slot] [DecidableEq Head]
    (Sl : Finset Slot) (colOf : Slot → ℕ) (hs : Slot → ℝ) (Xh : Finset Head) (ht : Head → ℝ)
    (δ : ℝ) (hsep : ∀ t ∈ Sl, ∀ t' ∈ Sl, t ≠ t' → δ ≤ |hs t - hs t'|)
    (Bd : Finset ℕ)
    (hBd : ∀ i ∈ Bd, ∃ t ∈ Sl, colOf t = i ∧ ∃ x ∈ Xh, |ht x - hs t| < δ / 2) :
    Bd.card ≤ Xh.card := by
  classical
  choose t ht1 ht2 x hx1 hx2 using hBd
  rw [← Finset.card_attach]
  apply Finset.card_le_card_of_injOn (fun i : {i // i ∈ Bd} => x i.1 i.2)
  · intro i _; exact hx1 i.1 i.2
  · intro i _ i' _ h
    simp only at h
    by_contra hne
    have htt : t i.1 i.2 ≠ t i'.1 i'.2 := by
      intro he; apply hne; apply Subtype.ext; rw [← ht2 i.1 i.2, ← ht2 i'.1 i'.2, he]
    have := hsep _ (ht1 i.1 i.2) _ (ht1 i'.1 i'.2) htt
    have a := hx2 i.1 i.2
    have b := hx2 i'.1 i'.2
    rw [h] at a
    have : |hs (t i.1 i.2) - hs (t i'.1 i'.2)| < δ := by
      calc |hs (t i.1 i.2) - hs (t i'.1 i'.2)|
          = |(ht (x i'.1 i'.2) - hs (t i'.1 i'.2)) - (ht (x i'.1 i'.2) - hs (t i.1 i.2))| := by
            ring_nf
        _ ≤ |ht (x i'.1 i'.2) - hs (t i'.1 i'.2)| + |ht (x i'.1 i'.2) - hs (t i.1 i.2)| :=
            abs_sub _ _
        _ < δ / 2 + δ / 2 := add_lt_add b a
        _ = δ := by ring
    linarith

theorem card_exc_cols {Slot : Type*} [DecidableEq Slot] (Exc : Finset Slot) (colOf : Slot → ℕ)
    (Bd : Finset ℕ) (hBd : ∀ i ∈ Bd, ∃ t ∈ Exc, colOf t = i) : Bd.card ≤ Exc.card := by
  classical
  choose t ht1 ht2 using hBd
  rw [← Finset.card_attach]
  apply Finset.card_le_card_of_injOn (fun i : {i // i ∈ Bd} => t i.1 i.2)
  · intro i _; exact ht1 i.1 i.2
  · intro i _ i' _ h
    simp only at h
    apply Subtype.ext
    rw [← ht2 i.1 i.2, ← ht2 i'.1 i'.2, h]

end Scholz.S9_12

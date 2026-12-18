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

namespace Scholz.Alt13

def Statement : Prop :=
  ∀ (ι S : Type) [Fintype ι] [DecidableEq S] (a : ι → ℕ) (I : ι → Finset S) (w : S → ℕ) (n : ℕ),
    (∀ s, 1 ≤ w s) →
    (∀ s s', s ≠ s' → 2 * w s ≤ w s' ∨ 2 * w s' ≤ w s) →
    (∑ π, 2 ^ a π * ∏ s ∈ I π, (2 ^ w s + 1) = 2 ^ n - 1) →
    ∀ (L : ℕ) (run : ℕ → S), (∀ k, k + 1 < L → w (run (k + 1)) = 2 * w (run k)) →
    ∀ π, ((Finset.range (L - 1)).filter
        (fun k => ¬ ((run k ∈ I π) ↔ (run (k + 1) ∈ I π)))).card <
      (10 * (1000 * (Fintype.card ι + 1))) ^ (2 * Fintype.card ι + 10)

end Scholz.Alt13

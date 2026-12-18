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
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S9To12.Sec11
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S9To12.PathModel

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

open Scholz.S58

theorem h35_of_models {d : ℕ} {ι Node Ω RL CL : Type*} [DecidableEq ι] [DecidableEq RL]
    [DecidableEq CL] (R : RowModel d Node Ω RL) (C : ℕ → ℕ → ColModel R ι CL)
    (F : ℕ → ℕ → FlowData d ι) (P : Finset (Fin d × ℕ)) (fo : Fin d × ℕ → ℕ)
    (rlab : ℕ → ℕ → ι → RL) (clab : ℕ → ℕ → ι → CL) (k : Fin d → ℕ)
    (hf : ∀ i j, (C i j).f = (F i j).f) (hk : ∀ i j, (C i j).k = k)
    (hQ : ∀ i j a γ, (C i j).Q a γ = labTerms (F i j) P fo (rlab i j) (clab i j) i j a γ)
    (hCmp : ∀ i j s, ((∃ e ∈ P, e.2 = i ∧ fo e = j ∧ e.1 = s) ∨ (F i j).h s = 0) →
      (C i j).Cmp s) :
    ∀ i j a γ, (labTerms (F i j) P fo (rlab i j) (clab i j) i j a γ).Nonempty → ∀ s,
      ((∃ e ∈ P, e.2 = i ∧ fo e = j ∧ e.1 = s) ∨ (F i j).h s = 0) →
      lmin (F i j) (labTerms (F i j) P fo (rlab i j) (clab i j) i j a γ) s =
          R.Am a s + (C i j).Dm γ s ∧
      lmax (F i j) (labTerms (F i j) P fo (rlab i j) (clab i j) i j a γ) s =
          R.Ap a s + (C i j).Dp γ s ∧
      lmax (F i j) (labTerms (F i j) P fo (rlab i j) (clab i j) i j a γ) s ≤
        lmin (F i j) (labTerms (F i j) P fo (rlab i j) (clab i j) i j a γ) s + ((k s : ℝ) - 1) := by
  intro i j a γ hne s hs
  have hne' : ((C i j).Q a γ).Nonempty := by rw [hQ]; exact hne
  have h := (C i j).eq35 a γ hne' s (hCmp i j s hs)
  rw [hQ, hf, hk] at h
  exact h

end Scholz.S9_12

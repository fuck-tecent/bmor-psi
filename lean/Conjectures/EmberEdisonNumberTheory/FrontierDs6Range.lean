import Conjectures.EmberEdisonNumberTheory.FrontierDs6Range.Goldbach.DoubleSieve6Range
import Conjectures.EmberEdisonNumberTheory.FrontierDs6Range.Goldbach.DoubleSieve6RangeDefs
import Conjectures.EmberEdisonNumberTheory.FrontierDs6Range.Goldbach.DoubleSieve6RangeRows
import Conjectures.EmberEdisonNumberTheory.FrontierDs6Range.Goldbach.DoubleSieve6RangeMass
import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions.Goldbach.DoubleSieve6Defs
import Conjectures.EmberEdisonNumberTheory.FrontierDs6BranchClosing.Goldbach.DoubleSieve5Closing
import Conjectures.EmberEdisonNumberTheory.FrontierDs6BranchClosing.Goldbach.DoubleSieve5ClosingAuxRows
import Conjectures.EmberEdisonNumberTheory.FrontierDs6BranchClosing.Goldbach.DoubleSieve5ClosingAuxMass
import Conjectures.EmberEdisonNumberTheory.FrontierDs4ClosingSupport.Goldbach.DoubleSieveClosingAuxUsable

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6Range (v0.2.0).
Adapted for Goldbach Proofs.
-/

/-! Frozen entry of the DS6 range module group. The group keeps the upstream
`RangeParams`, `WholeOK` and the actual branch estimates in the namespace
`Goldbach.DS6`, so later DS6/DS7 work reuses the same interfaces. -/

/-- A failed-even target set of the prescribed size at `X` is contained in the sieve
window `[X, Y X]`, and its cardinality is at least `x X ^ a`. -/
theorem Conjectures.EmberEdisonNumberTheory.FrontierDs6Range {X : ℕ} {a : ℝ} {A : Finset ℕ} :
    Goldbach.DS6.Targets X a A →
      A ⊆ Finset.Icc X (Goldbach.Y X) ∧ Goldbach.x X ^ a ≤ Goldbach.m A :=
  Goldbach.DS6.targets_grid_input

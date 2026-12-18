import Conjectures.EmberEdisonNumberTheory.FrontierDs6ModelInput.Goldbach.DoubleSieve6GapModel
import Conjectures.EmberEdisonNumberTheory.FrontierDs6GuardInput.Goldbach.DoubleSieve6GapProduct
import Conjectures.EmberEdisonNumberTheory.FrontierDs6GuardInput.Goldbach.DoubleSieve6PiecesWeights
import Conjectures.EmberEdisonNumberTheory.FrontierDs6Range.Goldbach.DoubleSieve6RangeDefs
import Conjectures.EmberEdisonNumberTheory.FrontierDs6Range.Goldbach.DoubleSieve6Range
import Conjectures.EmberEdisonNumberTheory.FrontierDs4WholeFactor
import Conjectures.EmberEdisonNumberTheory.FrontierDs6WholeFactor.Goldbach.DoubleSieve6GapAssembly

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6GapAssembly (Migrated snapshot after v0.2.0).
Adapted for Goldbach Proofs.
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs6WholeFactor :
  ∀ (H : DirichletLZerosOnLine) (w : Goldbach.DS6.Witness) (hc : Goldbach.DS6.Certificate w),
    ∃ B : w.GuardedIndex → Goldbach.DS6.Branch, Goldbach.DS6.physicalComparison B ∧
      (∀ i, ∃ D : Goldbach.DS6.Table, D.Valid ∧ (B i).decomposed =
        Goldbach.DS6.rampedWeight (B i).slot
          (Goldbach.DS6.Pieces.sharpWeight (w.gridIn (B i).slot) D (w.exponent : ℝ) (B i).slot.ends)) ∧
      ∀ p : Goldbach.DS6.RangeParams,
        Goldbach.DS6.modelLowerBound B p.primeSide ((w.margin : ℝ) / 8) ∧
        Goldbach.DS6.centeredGap B p.primeSide ((w.margin : ℝ) / 8) ∧
        ∀ i, Goldbach.DS6.WholeOK ((B i).wholeTransform p.primeSide) (B i).stepTransform p := by
  intro H w hc
  obtain ⟨B, hComparison, hTable, hRange⟩ := Goldbach.DS6.witness_stage2B H w hc
  refine ⟨B, hComparison, fun i => ?_, hRange⟩
  obtain ⟨D, hValid, hWeight⟩ := hTable i
  exact ⟨D, hValid, hWeight.trans (Goldbach.DS6.ramped_sharpWeight_eq_rampWeight _ _ _ _).symm⟩

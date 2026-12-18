import Conjectures.EmberEdisonNumberTheory.FrontierDs7PieceGridGeometry.Goldbach.DoubleSieve7PieceBins
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry.Goldbach.DoubleSieve7FiniteGridDefs
import Conjectures.EmberEdisonNumberTheory.FrontierTypeI2GridTransfer.Goldbach.DoubleSieve7SpectralDefs
import Conjectures.EmberEdisonNumberTheory.FrontierKloostermanInterface.Goldbach.DoubleSieve7PublishedBound
import Conjectures.EmberEdisonNumberTheory.FrontierDs6GuardInput.Goldbach.DoubleSieve6PiecesWeights
import Conjectures.EmberEdisonNumberTheory.FrontierDs6GuardInput.Goldbach.DoubleSieve6PiecesColumns
import Conjectures.EmberEdisonNumberTheory.FrontierDs6GuardInput.Goldbach.DoubleSieve6PiecesIntervals
import Conjectures.EmberEdisonNumberTheory.FrontierDs6WholeFactor.Goldbach.DoubleSieve6PiecesGrid
import Conjectures.EmberEdisonNumberTheory.FrontierDs6WholeFactor.Goldbach.DoubleSieve6PiecesEstimates
import Conjectures.EmberEdisonNumberTheory.FrontierDs6WholeFactor.Goldbach.DoubleSieve5PiecesExpansion
import Conjectures.EmberEdisonNumberTheory.FrontierDs6WholeFactor.Goldbach.DoubleSieve6PiecesSums
import Conjectures.EmberEdisonNumberTheory.FrontierDs6WholeFactor.Goldbach.DoubleSieve6PiecesSingleStopped
import Conjectures.EmberEdisonNumberTheory.FrontierDs6WholeFactor.Goldbach.DoubleSieve6PiecesRamps
import Conjectures.EmberEdisonNumberTheory.FrontierDs6Range.Goldbach.DoubleSieve6Range
import Conjectures.EmberEdisonNumberTheory.FrontierDs7RampBranches.Goldbach.DoubleSieve7Piece

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Piece (Migrated snapshot after v0.2.0,
parent 591d56c105533ea4416870944e63dbdb6edc124e,
sha256 a4cd37bf98a327b3f5c8d6b697e08c3d8f651abdbbad7c3f05ef0deef17b73de).
Adapted for Goldbach Proofs.
-/

/-! The DS7 ramp-branch entry: the full original statement of
`Goldbach.DS7.Pieces.choose_ramp_branches` at the strict quarter cutoff
`1 / 4 - Δ` with `0 < Δ`, under the spectral Type I2 grid input, the
published Kloosterman bound and the Dirichlet GRH hypothesis. -/

/-- The full original statement of `Goldbach.DS7.Pieces.choose_ramp_branches`. -/
theorem Conjectures.EmberEdisonNumberTheory.FrontierDs7RampBranches :
∀ (hgrid : Goldbach.DS7.spectralTypeI2Grid) (hP : Goldbach.DS7.PublishedKloostermanBound)
  (H : DirichletLZerosOnLine) {t : ℚ} {a Δ : ℝ},
  1 / 8 < (t : ℝ) → (t : ℝ) < a → a < 1 / 6 → 0 < Δ →
  ∃ p : Goldbach.DS6.RangeParams, p.t = (t : ℝ) ∧ p.a = a ∧
    ∀ (b : Goldbach.DS6.Branch) (g : Goldbach.DS6.Grid) (D : Goldbach.DS6.Table),
      Goldbach.DS6.Grid.Valid (Goldbach.DS7.typeIGrid g) t →
      Goldbach.DS6.Pieces.knotExponent g g.shortLimit ≤ 1 / 4 - Δ →
      Goldbach.DS6.Table.Valid D →
      b.decomposed = Goldbach.DS6.Pieces.rampWeight g D p.t b.slot →
      Goldbach.DS6.WholeOK (b.wholeTransform p.primeSide) b.stepTransform p →
      Goldbach.DS6.branchBound b p.primeSide a :=
  Goldbach.DS7.Pieces.choose_ramp_branches

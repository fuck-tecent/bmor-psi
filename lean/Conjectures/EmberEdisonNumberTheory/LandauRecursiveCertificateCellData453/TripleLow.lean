import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData453.TripleLowRows01
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData453.TripleLowRows02
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData453.TripleLowRows03
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData453.TripleLowRows04
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData453.TripleLowRows05

section

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData453.Original.Landau453TripleR1to154 : ((Landau.weightedTripleChunkShared 1200 300 453 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 453 - 3) (72 * 1200 * 300)) 0 12 = 129431568) ∧
  (Landau.weightedTripleChunkShared 1200 300 453 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 453 - 3) (72 * 1200 * 300)) 12 12 = 833704301) ∧
  (Landau.weightedTripleChunkShared 1200 300 453 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 453 - 3) (72 * 1200 * 300)) 24 12 = 2056254463) ∧
  (Landau.weightedTripleChunkShared 1200 300 453 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 453 - 3) (72 * 1200 * 300)) 36 12 = 3642214527) ∧
  (Landau.weightedTripleChunkShared 1200 300 453 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 453 - 3) (72 * 1200 * 300)) 48 12 = 5476404298) ∧
  (Landau.weightedTripleChunkShared 1200 300 453 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 453 - 3) (72 * 1200 * 300)) 60 12 = 7472891786) ∧
  (Landau.weightedTripleChunkShared 1200 300 453 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 453 - 3) (72 * 1200 * 300)) 72 12 = 9485978139) ∧
  (Landau.weightedTripleChunkShared 1200 300 453 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 453 - 3) (72 * 1200 * 300)) 84 12 = 11128929292) ∧
  (Landau.weightedTripleChunkShared 1200 300 453 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 453 - 3) (72 * 1200 * 300)) 96 12 = 12297994448) ∧
  (Landau.weightedTripleChunkShared 1200 300 453 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 453 - 3) (72 * 1200 * 300)) 108 12 = 13858999005) ∧
  (Landau.weightedTripleChunkShared 1200 300 453 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 453 - 3) (72 * 1200 * 300)) 120 12 = 16531135399) ∧
  (Landau.weightedTripleChunkShared 1200 300 453 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 453 - 3) (72 * 1200 * 300)) 132 12 = 19058461740) ∧
  (Landau.weightedTripleChunkShared 1200 300 453 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 453 - 3) (72 * 1200 * 300)) 144 10 = 17701338267)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData453.Original.Landau453TripleR1to154.Rows1.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData453.Original.Landau453TripleR1to154.Rows13.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData453.Original.Landau453TripleR1to154.Rows25.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData453.Original.Landau453TripleR1to154.Rows37.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData453.Original.Landau453TripleR1to154.Rows49.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData453.Original.Landau453TripleR1to154.Rows61.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData453.Original.Landau453TripleR1to154.Rows73.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData453.Original.Landau453TripleR1to154.Rows85.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData453.Original.Landau453TripleR1to154.Rows97.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData453.Original.Landau453TripleR1to154.Rows109.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData453.Original.Landau453TripleR1to154.Rows121.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData453.Original.Landau453TripleR1to154.Rows133.replay, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData453.Original.Landau453TripleR1to154.Rows145.replay⟩

end

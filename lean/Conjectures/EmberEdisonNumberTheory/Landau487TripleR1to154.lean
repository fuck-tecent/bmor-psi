import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows1
import Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows12
import Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows23
import Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows34
import Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows45
import Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows56
import Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows67
import Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows78
import Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows89
import Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows100
import Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows111
import Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows122
import Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows133
import Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows144

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154 : ((Landau.weightedTripleChunkShared 1200 300 487 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 487 - 3) (72 * 1200 * 300)) 0 11 = 127852968) ∧
  (Landau.weightedTripleChunkShared 1200 300 487 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 487 - 3) (72 * 1200 * 300)) 11 11 = 832458648) ∧
  (Landau.weightedTripleChunkShared 1200 300 487 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 487 - 3) (72 * 1200 * 300)) 22 11 = 2056462490) ∧
  (Landau.weightedTripleChunkShared 1200 300 487 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 487 - 3) (72 * 1200 * 300)) 33 11 = 3647819765) ∧
  (Landau.weightedTripleChunkShared 1200 300 487 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 487 - 3) (72 * 1200 * 300)) 44 11 = 5492115737) ∧
  (Landau.weightedTripleChunkShared 1200 300 487 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 487 - 3) (72 * 1200 * 300)) 55 11 = 7503579433) ∧
  (Landau.weightedTripleChunkShared 1200 300 487 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 487 - 3) (72 * 1200 * 300)) 66 11 = 9617813349) ∧
  (Landau.weightedTripleChunkShared 1200 300 487 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 487 - 3) (72 * 1200 * 300)) 77 11 = 11767264059) ∧
  (Landau.weightedTripleChunkShared 1200 300 487 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 487 - 3) (72 * 1200 * 300)) 88 11 = 13677911054) ∧
  (Landau.weightedTripleChunkShared 1200 300 487 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 487 - 3) (72 * 1200 * 300)) 99 11 = 15178181849) ∧
  (Landau.weightedTripleChunkShared 1200 300 487 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 487 - 3) (72 * 1200 * 300)) 110 11 = 16255872032) ∧
  (Landau.weightedTripleChunkShared 1200 300 487 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 487 - 3) (72 * 1200 * 300)) 121 11 = 17750779040) ∧
  (Landau.weightedTripleChunkShared 1200 300 487 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 487 - 3) (72 * 1200 * 300)) 132 11 = 20386089678) ∧
  (Landau.weightedTripleChunkShared 1200 300 487 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 487 - 3) (72 * 1200 * 300)) 143 11 = 22874372009)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows1.replay, Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows12.replay, Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows23.replay, Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows34.replay, Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows45.replay, Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows56.replay, Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows67.replay, Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows78.replay, Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows89.replay, Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows100.replay, Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows111.replay, Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows122.replay, Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows133.replay, Conjectures.EmberEdisonNumberTheory.Landau487TripleR1to154.Rows144.replay⟩

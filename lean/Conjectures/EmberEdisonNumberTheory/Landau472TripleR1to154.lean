import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows1
import Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows12
import Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows23
import Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows34
import Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows45
import Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows56
import Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows67
import Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows78
import Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows89
import Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows100
import Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows111
import Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows122
import Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows133
import Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows144

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154 : ((Landau.weightedTripleChunkShared 1200 300 472 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 472 - 3) (72 * 1200 * 300)) 0 11 = 115266625) ∧
  (Landau.weightedTripleChunkShared 1200 300 472 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 472 - 3) (72 * 1200 * 300)) 11 11 = 746279881) ∧
  (Landau.weightedTripleChunkShared 1200 300 472 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 472 - 3) (72 * 1200 * 300)) 22 11 = 1848506372) ∧
  (Landau.weightedTripleChunkShared 1200 300 472 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 472 - 3) (72 * 1200 * 300)) 33 11 = 3287279431) ∧
  (Landau.weightedTripleChunkShared 1200 300 472 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 472 - 3) (72 * 1200 * 300)) 44 11 = 4961081641) ∧
  (Landau.weightedTripleChunkShared 1200 300 472 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 472 - 3) (72 * 1200 * 300)) 55 11 = 6793152383) ∧
  (Landau.weightedTripleChunkShared 1200 300 472 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 472 - 3) (72 * 1200 * 300)) 66 11 = 8725355759) ∧
  (Landau.weightedTripleChunkShared 1200 300 472 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 472 - 3) (72 * 1200 * 300)) 77 11 = 10646873297) ∧
  (Landau.weightedTripleChunkShared 1200 300 472 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 472 - 3) (72 * 1200 * 300)) 88 11 = 12254080511) ∧
  (Landau.weightedTripleChunkShared 1200 300 472 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 472 - 3) (72 * 1200 * 300)) 99 11 = 13469838470) ∧
  (Landau.weightedTripleChunkShared 1200 300 472 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 472 - 3) (72 * 1200 * 300)) 110 11 = 14419801752) ∧
  (Landau.weightedTripleChunkShared 1200 300 472 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 472 - 3) (72 * 1200 * 300)) 121 11 = 16572689388) ∧
  (Landau.weightedTripleChunkShared 1200 300 472 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 472 - 3) (72 * 1200 * 300)) 132 11 = 18983197325) ∧
  (Landau.weightedTripleChunkShared 1200 300 472 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 472 - 3) (72 * 1200 * 300)) 143 11 = 21249628491)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows1.replay, Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows12.replay, Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows23.replay, Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows34.replay, Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows45.replay, Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows56.replay, Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows67.replay, Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows78.replay, Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows89.replay, Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows100.replay, Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows111.replay, Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows122.replay, Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows133.replay, Conjectures.EmberEdisonNumberTheory.Landau472TripleR1to154.Rows144.replay⟩

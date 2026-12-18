import Conjectures.EmberEdisonNumberTheory.Landau553TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau553TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau553TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau553TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau553TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 0 32 = 4029376157) ∧
  (Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 32 32 = 23380184550) ∧
  (Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 64 32 = 50503753984) ∧
  (Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 96 32 = 75192318782)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau553TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau553TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau553TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau553TripleSegments1To128.Rows97to128.value⟩

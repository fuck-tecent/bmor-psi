import Conjectures.EmberEdisonNumberTheory.Landau559TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau559TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau559TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau559TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau559TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 559 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 559 - 3) (72 * 1200 * 300)) 0 32 = 4216673693) ∧
  (Landau.weightedTripleChunk 1200 300 559 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 559 - 3) (72 * 1200 * 300)) 32 32 = 24140999120) ∧
  (Landau.weightedTripleChunk 1200 300 559 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 559 - 3) (72 * 1200 * 300)) 64 32 = 52476961721) ∧
  (Landau.weightedTripleChunk 1200 300 559 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 559 - 3) (72 * 1200 * 300)) 96 32 = 78365322332)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau559TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau559TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau559TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau559TripleSegments1To128.Rows97to128.value⟩

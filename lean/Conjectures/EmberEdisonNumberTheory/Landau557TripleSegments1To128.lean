import Conjectures.EmberEdisonNumberTheory.Landau557TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau557TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau557TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau557TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau557TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 557 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 557 - 3) (72 * 1200 * 300)) 0 32 = 4152841931) ∧
  (Landau.weightedTripleChunk 1200 300 557 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 557 - 3) (72 * 1200 * 300)) 32 32 = 23884265725) ∧
  (Landau.weightedTripleChunk 1200 300 557 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 557 - 3) (72 * 1200 * 300)) 64 32 = 51814751379) ∧
  (Landau.weightedTripleChunk 1200 300 557 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 557 - 3) (72 * 1200 * 300)) 96 32 = 77295789209)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau557TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau557TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau557TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau557TripleSegments1To128.Rows97to128.value⟩

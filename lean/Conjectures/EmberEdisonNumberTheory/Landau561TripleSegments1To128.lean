import Conjectures.EmberEdisonNumberTheory.Landau561TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau561TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau561TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau561TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau561TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 561 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 561 - 3) (72 * 1200 * 300)) 0 32 = 4281765388) ∧
  (Landau.weightedTripleChunk 1200 300 561 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 561 - 3) (72 * 1200 * 300)) 32 32 = 24401386805) ∧
  (Landau.weightedTripleChunk 1200 300 561 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 561 - 3) (72 * 1200 * 300)) 64 32 = 53142789002) ∧
  (Landau.weightedTripleChunk 1200 300 561 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 561 - 3) (72 * 1200 * 300)) 96 32 = 79446763799)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau561TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau561TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau561TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau561TripleSegments1To128.Rows97to128.value⟩

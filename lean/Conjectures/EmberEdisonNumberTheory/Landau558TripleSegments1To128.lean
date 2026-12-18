import Conjectures.EmberEdisonNumberTheory.Landau558TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau558TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau558TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau558TripleSegments1To128.Rows97to128

theorem Conjectures.EmberEdisonNumberTheory.Landau558TripleSegments1To128 : ((Landau.weightedTripleChunk 1200 300 558 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 558 - 3) (72 * 1200 * 300)) 0 32 = 4184610680) ∧
  (Landau.weightedTripleChunk 1200 300 558 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 558 - 3) (72 * 1200 * 300)) 32 32 = 24012208892) ∧
  (Landau.weightedTripleChunk 1200 300 558 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 558 - 3) (72 * 1200 * 300)) 64 32 = 52145354284) ∧
  (Landau.weightedTripleChunk 1200 300 558 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 558 - 3) (72 * 1200 * 300)) 96 32 = 77829024723)) := by
  exact ⟨Conjectures.EmberEdisonNumberTheory.Landau558TripleSegments1To128.Rows1to32.value, Conjectures.EmberEdisonNumberTheory.Landau558TripleSegments1To128.Rows33to64.value, Conjectures.EmberEdisonNumberTheory.Landau558TripleSegments1To128.Rows65to96.value, Conjectures.EmberEdisonNumberTheory.Landau558TripleSegments1To128.Rows97to128.value⟩

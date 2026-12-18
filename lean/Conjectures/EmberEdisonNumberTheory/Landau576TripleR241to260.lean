import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau576TripleR241to260 :
    Landau.weightedTripleChunk 1200 300 576 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 576 - 3) (72 * 1200 * 300)) 240 20 = 112718501672 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

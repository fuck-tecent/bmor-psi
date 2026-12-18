import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau560TripleR241to260 :
    Landau.weightedTripleChunk 1200 300 560 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 560 - 3) (72 * 1200 * 300)) 240 20 = 103768636622 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

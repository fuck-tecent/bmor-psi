import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau548TripleR129to152 :
    Landau.weightedTripleChunk 1200 300 548 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 548 - 3) (72 * 1200 * 300)) 128 24 = 64095855626 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

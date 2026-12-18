import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau552TripleR245to264 :
    Landau.weightedTripleChunk 1200 300 552 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 552 - 3) (72 * 1200 * 300)) 244 20 = 100472973672 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

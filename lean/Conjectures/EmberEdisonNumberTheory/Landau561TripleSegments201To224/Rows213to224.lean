import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau561TripleSegments201To224.Rows213to224.value :
    Landau.weightedTripleChunk 1200 300 561 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 561 - 3) (72 * 1200 * 300)) 212 12 = 56373093571 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

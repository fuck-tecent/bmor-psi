import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau559TripleSegments249To272.Rows249to260.value :
    Landau.weightedTripleChunk 1200 300 559 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 559 - 3) (72 * 1200 * 300)) 248 12 = 62468239264 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

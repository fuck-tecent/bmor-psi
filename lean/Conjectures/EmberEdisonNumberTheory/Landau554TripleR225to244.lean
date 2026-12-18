import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau554TripleR225to244 :
    Landau.weightedTripleChunk 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) 224 20 = 96085626747 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau553TripleR265to284 :
    Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 264 20 = 105201824796 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

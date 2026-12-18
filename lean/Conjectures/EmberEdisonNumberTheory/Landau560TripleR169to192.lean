import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau560TripleR169to192 :
    Landau.weightedTripleChunk 1200 300 560 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 560 - 3) (72 * 1200 * 300)) 168 24 = 92230089522 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

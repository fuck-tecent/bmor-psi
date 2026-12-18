import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau543TripleR193to216 :
    Landau.weightedTripleChunk 1200 300 543 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 543 - 3) (72 * 1200 * 300)) 192 24 = 96550891556 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

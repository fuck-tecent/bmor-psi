import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau538TripleR193to216 :
    Landau.weightedTripleChunk 1200 300 538 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 538 - 3) (72 * 1200 * 300)) 192 24 = 94049532576 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

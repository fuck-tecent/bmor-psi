import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau537TripleR1to64 :
    Landau.weightedTripleChunk 1200 300 537 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 537 - 3) (72 * 1200 * 300)) 0 64 = 25024571422 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

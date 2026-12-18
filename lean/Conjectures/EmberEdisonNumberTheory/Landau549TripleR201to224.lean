import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau549TripleR201to224 :
    Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 200 24 = 103276320757 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau534TripleR65to104 :
    Landau.weightedTripleChunk 1200 300 534 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 534 - 3) (72 * 1200 * 300)) 64 40 = 59410118589 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

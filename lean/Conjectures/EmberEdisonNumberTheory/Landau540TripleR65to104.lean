import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau540TripleR65to104 :
    Landau.weightedTripleChunk 1200 300 540 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 540 - 3) (72 * 1200 * 300)) 64 40 = 61817878914 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

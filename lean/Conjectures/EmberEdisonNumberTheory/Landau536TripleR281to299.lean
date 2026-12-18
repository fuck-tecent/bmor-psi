import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau536TripleR281to299 :
    Landau.weightedTripleChunk 1200 300 536 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 536 - 3) (72 * 1200 * 300)) 280 19 = 95288624889 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

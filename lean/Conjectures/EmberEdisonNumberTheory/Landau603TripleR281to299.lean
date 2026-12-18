import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau603TripleR281to299 :
    Landau.weightedTripleChunk 1200 300 603 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 603 - 3) (72 * 1200 * 300)) 280 19 = 130578591800 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau533TripleR169to192 :
    Landau.weightedTripleChunk 1200 300 533 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 533 - 3) (72 * 1200 * 300)) 168 24 = 80371859282 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau528TripleR277to299 :
    Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 276 23 = 110392827534 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

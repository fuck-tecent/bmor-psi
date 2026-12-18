import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau550TripleR153to176 :
    Landau.weightedTripleChunk 1200 300 550 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 550 - 3) (72 * 1200 * 300)) 152 24 = 78098097261 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

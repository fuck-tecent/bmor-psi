import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau532TripleR145to168 :
    Landau.weightedTripleChunk 1200 300 532 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 532 - 3) (72 * 1200 * 300)) 144 24 = 66758772239 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

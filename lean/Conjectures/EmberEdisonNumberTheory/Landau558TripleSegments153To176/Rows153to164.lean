import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau558TripleSegments153To176.Rows153to164.value :
    Landau.weightedTripleChunk 1200 300 558 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 558 - 3) (72 * 1200 * 300)) 152 12 = 38749902221 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

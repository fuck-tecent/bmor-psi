import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau562TripleSegments153To176.Rows165to176.value :
    Landau.weightedTripleChunk 1200 300 562 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 562 - 3) (72 * 1200 * 300)) 164 12 = 43550109239 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

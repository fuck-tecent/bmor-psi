import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau536TripleR217to240 :
    Landau.weightedTripleChunk 1200 300 536 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 536 - 3) (72 * 1200 * 300)) 216 24 = 102949174612 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

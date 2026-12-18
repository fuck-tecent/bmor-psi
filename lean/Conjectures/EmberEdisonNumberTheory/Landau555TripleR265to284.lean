import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau555TripleR265to284 :
    Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 264 20 = 106191474598 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau539TripleR105to144 :
    Landau.weightedTripleChunk 1200 300 539 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 539 - 3) (72 * 1200 * 300)) 104 40 = 91967163800 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

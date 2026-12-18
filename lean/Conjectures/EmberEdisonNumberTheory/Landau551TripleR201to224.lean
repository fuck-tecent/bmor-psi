import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau551TripleR201to224 :
    Landau.weightedTripleChunk 1200 300 551 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 551 - 3) (72 * 1200 * 300)) 200 24 = 104282070738 := by
  rw [← Landau.weightedTripleChunkCompact_eq]
  decide +kernel

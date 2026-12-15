import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastWeightedTriple.FasterCoveringWeight

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.EmberEdisonNumberTheory.Landau350TripleR209to256.Rows241.replay :
    Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 240 16 = 28560817553 := by
  decide +kernel

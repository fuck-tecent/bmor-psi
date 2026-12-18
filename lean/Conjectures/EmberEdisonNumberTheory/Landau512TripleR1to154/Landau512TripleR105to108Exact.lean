import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR105to108Exact :
    Landau.weightedTripleChunkShared 1200 300 512 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 104 4 = 6741374681 := by
  decide +kernel

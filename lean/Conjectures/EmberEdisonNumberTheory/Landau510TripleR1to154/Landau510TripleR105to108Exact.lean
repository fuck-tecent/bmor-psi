import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to154.Landau510TripleR105to108Exact :
    Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 104 4 = 6644142198 := by
  decide +kernel

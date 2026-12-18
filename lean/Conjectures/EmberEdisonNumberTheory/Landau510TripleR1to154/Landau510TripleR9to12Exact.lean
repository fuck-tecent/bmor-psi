import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau510TripleR1to154.Landau510TripleR9to12Exact :
    Landau.weightedTripleChunkShared 1200 300 510 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 510 - 3) (72 * 1200 * 300)) 8 4 = 123126384 := by
  decide +kernel

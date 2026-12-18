import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR149to152Exact :
    Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 148 4 = 10064819612 := by
  decide +kernel

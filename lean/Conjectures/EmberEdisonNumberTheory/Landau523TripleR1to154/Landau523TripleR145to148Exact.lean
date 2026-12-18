import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau523TripleR1to154.Landau523TripleR145to148Exact :
    Landau.weightedTripleChunkShared 1200 300 523 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 523 - 3) (72 * 1200 * 300)) 144 4 = 9666441454 := by
  decide +kernel

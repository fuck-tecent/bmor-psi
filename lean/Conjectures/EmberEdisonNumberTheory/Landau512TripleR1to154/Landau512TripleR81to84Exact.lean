import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR81to84Exact :
    Landau.weightedTripleChunkShared 1200 300 512 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 80 4 = 4992101356 := by
  decide +kernel

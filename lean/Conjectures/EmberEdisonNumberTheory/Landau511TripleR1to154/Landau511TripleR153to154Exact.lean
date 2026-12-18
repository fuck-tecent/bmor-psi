import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau511TripleR1to154.Landau511TripleR153to154Exact :
    Landau.weightedTripleChunkShared 1200 300 511 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 511 - 3) (72 * 1200 * 300)) 152 2 = 4872828648 := by
  decide +kernel

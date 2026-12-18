import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.Landau512TripleR53to56Exact :
    Landau.weightedTripleChunkShared 1200 300 512 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 52 4 = 2713181053 := by
  decide +kernel

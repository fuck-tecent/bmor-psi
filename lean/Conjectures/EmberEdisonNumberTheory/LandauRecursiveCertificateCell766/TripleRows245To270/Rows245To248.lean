import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows1To52.OrderedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Landau.WholeCell766TripleRows245To270.rows245To248 :
    Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 244 4 = 63115483696 := by
  rewrite [← Landau.WholeCell766.OrderedCover.tripleChunk_eq]
  decide +kernel

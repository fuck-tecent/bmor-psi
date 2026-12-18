import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows1To52.OrderedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Landau.WholeCell766TripleRows219To244.rows223To226 :
    Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 222 4 = 59186127267 := by
  rewrite [← Landau.WholeCell766.OrderedCover.tripleChunk_eq]
  decide +kernel

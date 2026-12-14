import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell6_wtl_chunk_12 :
    weightedTripleChunk 1200 300 6 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 6 - 3) (72 * 1200 * 300)) 192 16 = 3571215582 := by
  decide +kernel

end Landau

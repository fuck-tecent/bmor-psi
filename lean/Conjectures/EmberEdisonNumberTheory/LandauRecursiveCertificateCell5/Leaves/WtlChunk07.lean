import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell5_wtl_chunk_07 :
    weightedTripleChunk 1200 300 5 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 5 - 3) (72 * 1200 * 300)) 112 16 = 1797869376 := by
  decide +kernel

end Landau

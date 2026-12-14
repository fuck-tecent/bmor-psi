import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell4_wtl_chunk_16 :
    weightedTripleChunk 1200 300 4 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 4 - 3) (72 * 1200 * 300)) 256 16 = 4018961129 := by
  decide +kernel

end Landau

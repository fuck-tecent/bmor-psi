import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell3_wtl_chunk_18 :
    weightedTripleChunk 1200 300 3 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 3 - 3) (72 * 1200 * 300)) 288 11 = 2726659520 := by
  decide +kernel

end Landau

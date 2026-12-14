import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell1_wtl_chunk_11 :
    weightedTripleChunk 1200 300 1 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 1 - 3) (72 * 1200 * 300)) 176 16 = 3209462785 := by
  decide +kernel

end Landau

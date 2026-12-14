import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell2_wtl_chunk_09 :
    weightedTripleChunk 1200 300 2 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 2 - 3) (72 * 1200 * 300)) 144 16 = 2555324135 := by
  decide +kernel

end Landau

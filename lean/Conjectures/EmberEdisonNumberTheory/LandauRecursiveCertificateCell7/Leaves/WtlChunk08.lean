import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell7_wtl_chunk_08 :
    weightedTripleChunk 1200 300 7 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 7 - 3) (72 * 1200 * 300)) 128 16 = 2216551571 := by
  decide +kernel

end Landau

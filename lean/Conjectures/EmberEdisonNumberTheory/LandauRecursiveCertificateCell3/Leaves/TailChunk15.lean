import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell3_tail_chunk_15 :
    recursiveTailChunk (recursiveAlphaBounds 3 1200) 160 120 8 = 345111739 := by
  decide +kernel

end Landau

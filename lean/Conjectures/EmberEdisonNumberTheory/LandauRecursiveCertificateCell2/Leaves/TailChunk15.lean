import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell2_tail_chunk_15 :
    recursiveTailChunk (recursiveAlphaBounds 2 1200) 160 120 8 = 230249831 := by
  decide +kernel

end Landau

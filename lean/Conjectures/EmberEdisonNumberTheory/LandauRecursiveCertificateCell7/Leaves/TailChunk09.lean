import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell7_tail_chunk_09 :
    recursiveTailChunk (recursiveAlphaBounds 7 1200) 160 72 8 = 805049293 := by
  decide +kernel

end Landau

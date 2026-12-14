import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell1_tail_chunk_09 :
    recursiveTailChunk (recursiveAlphaBounds 1 1200) 160 72 8 = 115800745 := by
  decide +kernel

end Landau

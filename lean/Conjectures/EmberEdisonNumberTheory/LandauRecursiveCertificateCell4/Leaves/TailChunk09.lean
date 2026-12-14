import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell4_tail_chunk_09 :
    recursiveTailChunk (recursiveAlphaBounds 4 1200) 160 72 8 = 460720991 := by
  decide +kernel

end Landau

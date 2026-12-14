import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell2_tail_chunk_10 :
    recursiveTailChunk (recursiveAlphaBounds 2 1200) 160 80 8 = 231505188 := by
  decide +kernel

end Landau

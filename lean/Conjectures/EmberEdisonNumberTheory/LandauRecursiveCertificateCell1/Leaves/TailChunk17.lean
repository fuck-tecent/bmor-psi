import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell1_tail_chunk_17 :
    recursiveTailChunk (recursiveAlphaBounds 1 1200) 160 136 8 = 115724277 := by
  decide +kernel

end Landau

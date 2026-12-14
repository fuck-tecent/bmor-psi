import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell4_tail_chunk_14 :
    recursiveTailChunk (recursiveAlphaBounds 4 1200) 160 112 8 = 459951974 := by
  decide +kernel

end Landau

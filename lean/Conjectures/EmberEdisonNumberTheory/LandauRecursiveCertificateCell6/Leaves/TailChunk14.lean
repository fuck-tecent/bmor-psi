import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell6_tail_chunk_14 :
    recursiveTailChunk (recursiveAlphaBounds 6 1200) 160 112 8 = 685765971 := by
  decide +kernel

end Landau

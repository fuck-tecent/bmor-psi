import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell1_tail_chunk_01 :
    recursiveTailChunk (recursiveAlphaBounds 1 1200) 160 8 8 = 115877213 := by
  decide +kernel

end Landau

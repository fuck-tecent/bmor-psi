import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell1_tail_chunk_06 :
    recursiveTailChunk (recursiveAlphaBounds 1 1200) 160 48 8 = 115829425 := by
  decide +kernel

end Landau

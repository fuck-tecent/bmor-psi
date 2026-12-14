import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell5_tail_chunk_16 :
    recursiveTailChunk (recursiveAlphaBounds 5 1200) 160 128 8 = 571385494 := by
  decide +kernel

end Landau

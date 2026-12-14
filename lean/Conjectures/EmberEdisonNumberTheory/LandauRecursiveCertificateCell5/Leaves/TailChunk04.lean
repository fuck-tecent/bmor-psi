import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell5_tail_chunk_04 :
    recursiveTailChunk (recursiveAlphaBounds 5 1200) 160 32 8 = 581877588 := by
  decide +kernel

end Landau

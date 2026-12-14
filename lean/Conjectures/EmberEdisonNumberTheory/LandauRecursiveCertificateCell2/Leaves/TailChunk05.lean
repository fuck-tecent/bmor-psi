import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell2_tail_chunk_05 :
    recursiveTailChunk (recursiveAlphaBounds 2 1200) 160 40 8 = 231696420 := by
  decide +kernel

end Landau

import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell7_tail_chunk_16 :
    recursiveTailChunk (recursiveAlphaBounds 7 1200) 160 128 8 = 794778827 := by
  decide +kernel

end Landau

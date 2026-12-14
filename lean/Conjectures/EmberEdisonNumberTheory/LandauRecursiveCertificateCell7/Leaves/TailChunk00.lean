import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell7_tail_chunk_00 :
    recursiveTailChunk (recursiveAlphaBounds 7 1200) 160 0 8 = 816763468 := by
  decide +kernel

end Landau

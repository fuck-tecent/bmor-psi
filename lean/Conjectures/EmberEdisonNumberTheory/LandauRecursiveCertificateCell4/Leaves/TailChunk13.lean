import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell4_tail_chunk_13 :
    recursiveTailChunk (recursiveAlphaBounds 4 1200) 160 104 8 = 460105719 := by
  decide +kernel

end Landau

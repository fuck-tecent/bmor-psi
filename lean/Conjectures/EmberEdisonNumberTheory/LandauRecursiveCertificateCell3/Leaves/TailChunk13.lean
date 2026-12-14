import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell3_tail_chunk_13 :
    recursiveTailChunk (recursiveAlphaBounds 3 1200) 160 104 8 = 345284679 := by
  decide +kernel

end Landau

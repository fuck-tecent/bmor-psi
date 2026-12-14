import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell5_tail_chunk_00 :
    recursiveTailChunk (recursiveAlphaBounds 5 1200) 160 0 8 = 582829392 := by
  decide +kernel

end Landau

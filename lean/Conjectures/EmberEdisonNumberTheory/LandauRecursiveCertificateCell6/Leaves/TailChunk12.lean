import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cell6_tail_chunk_12 :
    recursiveTailChunk (recursiveAlphaBounds 6 1200) 160 96 8 = 686461675 := by
  decide +kernel

end Landau

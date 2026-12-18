import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell759.Support

namespace Landau.CertificateCell759Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 759 1200) 160 0 8 = 105199468369 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 759 1200) 160 0 8 = 105199468369 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 759 1200) 160 8 8 = 91191457287 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 759 1200) 160 8 8 = 91191457287 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 759 1200) 160 16 8 = 76998261612 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 759 1200) 160 16 8 = 76998261612 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 759 1200) 160 24 8 = 62482312697 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 759 1200) 160 24 8 = 62482312697 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 759 1200) 160 0 32 = 335871499965 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 759 1200) 160 0 16 = 196390925656 :=
    tailJoin 0 8 8 105199468369 91191457287 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 759 1200) 160 0 24 = 273389187268 :=
    tailJoin 0 16 8 196390925656 76998261612 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 759 1200) 160 0 32 = 335871499965 :=
    tailJoin 0 24 8 273389187268 62482312697 h24 tailChunk24
  exact h32

end Landau.CertificateCell759Replay

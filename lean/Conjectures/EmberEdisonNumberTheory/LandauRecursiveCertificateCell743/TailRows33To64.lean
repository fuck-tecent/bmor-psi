import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell743.Support

namespace Landau.CertificateCell743Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 743 1200) 160 32 8 = 48458166328 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 743 1200) 160 32 8 = 48458166328 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 743 1200) 160 40 8 = 33747371934 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 743 1200) 160 40 8 = 33747371934 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 743 1200) 160 48 8 = 18568828089 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 743 1200) 160 48 8 = 18568828089 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 743 1200) 160 56 8 = 4724865555 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 743 1200) 160 56 8 = 4724865555 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 743 1200) 160 32 32 = 105499231906 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 743 1200) 160 32 16 = 82205538262 :=
    tailJoin 32 8 8 48458166328 33747371934 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 743 1200) 160 32 24 = 100774366351 :=
    tailJoin 32 16 8 82205538262 18568828089 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 743 1200) 160 32 32 = 105499231906 :=
    tailJoin 32 24 8 100774366351 4724865555 h24 tailChunk56
  exact h32

end Landau.CertificateCell743Replay

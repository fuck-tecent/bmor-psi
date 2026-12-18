import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell517.Support

namespace Landau.CertificateCell517Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 32 8 = 46081241767 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 517 1200) 160 32 8 = 46081241767 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 40 8 = 38574385250 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 517 1200) 160 40 8 = 38574385250 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 48 8 = 31267109472 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 517 1200) 160 48 8 = 31267109472 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 56 8 = 23778638119 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 517 1200) 160 56 8 = 23778638119 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 32 32 = 139701374608 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 32 16 = 84655627017 :=
    tailJoin 32 8 8 46081241767 38574385250 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 32 24 = 115922736489 :=
    tailJoin 32 16 8 84655627017 31267109472 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 517 1200) 160 32 32 = 139701374608 :=
    tailJoin 32 24 8 115922736489 23778638119 h24 tailChunk56
  exact h32

end Landau.CertificateCell517Replay

import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell755.Support

namespace Landau.CertificateCell755Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 32 8 = 47701577169 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 755 1200) 160 32 8 = 47701577169 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 40 8 = 32261899209 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 755 1200) 160 40 8 = 32261899209 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 48 8 = 17299985315 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 755 1200) 160 48 8 = 17299985315 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 56 8 = 3232533419 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 755 1200) 160 56 8 = 3232533419 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 32 32 = 100495995112 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 32 16 = 79963476378 :=
    tailJoin 32 8 8 47701577169 32261899209 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 32 24 = 97263461693 :=
    tailJoin 32 16 8 79963476378 17299985315 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 32 32 = 100495995112 :=
    tailJoin 32 24 8 97263461693 3232533419 h24 tailChunk56
  exact h32

end Landau.CertificateCell755Replay

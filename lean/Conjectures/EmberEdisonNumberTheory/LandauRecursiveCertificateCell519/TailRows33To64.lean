import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell519.Support

namespace Landau.CertificateCell519Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 32 8 = 46244166903 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 519 1200) 160 32 8 = 46244166903 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 40 8 = 38619439681 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 519 1200) 160 40 8 = 38619439681 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 48 8 = 31324700011 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 519 1200) 160 48 8 = 31324700011 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 56 8 = 23778290992 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 519 1200) 160 56 8 = 23778290992 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 32 32 = 139966597587 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 32 16 = 84863606584 :=
    tailJoin 32 8 8 46244166903 38619439681 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 32 24 = 116188306595 :=
    tailJoin 32 16 8 84863606584 31324700011 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 32 32 = 139966597587 :=
    tailJoin 32 24 8 116188306595 23778290992 h24 tailChunk56
  exact h32

end Landau.CertificateCell519Replay

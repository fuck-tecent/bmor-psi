import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell515.Support

namespace Landau.CertificateCell515Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 32 8 = 45918129403 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 515 1200) 160 32 8 = 45918129403 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 40 8 = 38528081393 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 515 1200) 160 40 8 = 38528081393 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 48 8 = 31275363345 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 515 1200) 160 48 8 = 31275363345 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 56 8 = 23844503468 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 515 1200) 160 56 8 = 23844503468 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 32 32 = 139566077609 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 32 16 = 84446210796 :=
    tailJoin 32 8 8 45918129403 38528081393 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 32 24 = 115721574141 :=
    tailJoin 32 16 8 84446210796 31275363345 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 32 32 = 139566077609 :=
    tailJoin 32 24 8 115721574141 23844503468 h24 tailChunk56
  exact h32

end Landau.CertificateCell515Replay

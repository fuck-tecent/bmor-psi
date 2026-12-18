import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell515.Support

namespace Landau.CertificateCell515Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 0 8 = 74866289405 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 515 1200) 160 0 8 = 74866289405 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 8 8 = 67543533631 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 515 1200) 160 8 8 = 67543533631 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 16 8 = 60279187970 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 515 1200) 160 16 8 = 60279187970 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 24 8 = 53203907216 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 515 1200) 160 24 8 = 53203907216 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 0 32 = 255892918222 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 0 16 = 142409823036 :=
    tailJoin 0 8 8 74866289405 67543533631 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 0 24 = 202689011006 :=
    tailJoin 0 16 8 142409823036 60279187970 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 0 32 = 255892918222 :=
    tailJoin 0 24 8 202689011006 53203907216 h24 tailChunk24
  exact h32

end Landau.CertificateCell515Replay

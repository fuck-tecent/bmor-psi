import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell514.Support

namespace Landau.CertificateCell514Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 0 8 = 74686443865 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 514 1200) 160 0 8 = 74686443865 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 8 8 = 67388121293 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 514 1200) 160 8 8 = 67388121293 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 16 8 = 60148721520 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 514 1200) 160 16 8 = 60148721520 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 24 8 = 53097858440 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 514 1200) 160 24 8 = 53097858440 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 0 32 = 255321145118 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 0 16 = 142074565158 :=
    tailJoin 0 8 8 74686443865 67388121293 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 0 24 = 202223286678 :=
    tailJoin 0 16 8 142074565158 60148721520 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 0 32 = 255321145118 :=
    tailJoin 0 24 8 202223286678 53097858440 h24 tailChunk24
  exact h32

end Landau.CertificateCell514Replay

import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell513.Support

namespace Landau.CertificateCell513Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 0 8 = 74506744741 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 513 1200) 160 0 8 = 74506744741 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 8 8 = 67287558869 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 513 1200) 160 8 8 = 67287558869 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 16 8 = 60018302798 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 513 1200) 160 16 8 = 60018302798 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 24 8 = 52991531968 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 513 1200) 160 24 8 = 52991531968 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 0 32 = 254804138376 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 0 16 = 141794303610 :=
    tailJoin 0 8 8 74506744741 67287558869 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 0 24 = 201812606408 :=
    tailJoin 0 16 8 141794303610 60018302798 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 0 32 = 254804138376 :=
    tailJoin 0 24 8 201812606408 52991531968 h24 tailChunk24
  exact h32

end Landau.CertificateCell513Replay

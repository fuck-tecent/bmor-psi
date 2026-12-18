import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell746.Support

namespace Landau.CertificateCell746Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 746 1200) 160 32 8 = 48250125474 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 746 1200) 160 32 8 = 48250125474 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 746 1200) 160 40 8 = 33355502407 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 746 1200) 160 40 8 = 33355502407 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 746 1200) 160 48 8 = 18268104637 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 746 1200) 160 48 8 = 18268104637 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 746 1200) 160 56 8 = 4243100951 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 746 1200) 160 56 8 = 4243100951 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 746 1200) 160 32 32 = 104116833469 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 746 1200) 160 32 16 = 81605627881 :=
    tailJoin 32 8 8 48250125474 33355502407 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 746 1200) 160 32 24 = 99873732518 :=
    tailJoin 32 16 8 81605627881 18268104637 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 746 1200) 160 32 32 = 104116833469 :=
    tailJoin 32 24 8 99873732518 4243100951 h24 tailChunk56
  exact h32

end Landau.CertificateCell746Replay

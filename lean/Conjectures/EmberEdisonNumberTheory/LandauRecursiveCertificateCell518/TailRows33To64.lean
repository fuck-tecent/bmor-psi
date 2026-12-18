import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell518.Support

namespace Landau.CertificateCell518Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 32 8 = 46162449439 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 518 1200) 160 32 8 = 46162449439 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 40 8 = 38630237742 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 518 1200) 160 40 8 = 38630237742 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 48 8 = 31296070579 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 518 1200) 160 48 8 = 31296070579 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 56 8 = 23778658840 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 518 1200) 160 56 8 = 23778658840 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 32 32 = 139867416600 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 32 16 = 84792687181 :=
    tailJoin 32 8 8 46162449439 38630237742 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 32 24 = 116088757760 :=
    tailJoin 32 16 8 84792687181 31296070579 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 518 1200) 160 32 32 = 139867416600 :=
    tailJoin 32 24 8 116088757760 23778658840 h24 tailChunk56
  exact h32

end Landau.CertificateCell518Replay

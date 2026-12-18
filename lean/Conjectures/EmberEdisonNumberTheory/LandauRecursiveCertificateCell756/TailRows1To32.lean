import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell756.Support

namespace Landau.CertificateCell756Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 756 1200) 160 0 8 = 104989550898 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 756 1200) 160 0 8 = 104989550898 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 756 1200) 160 8 8 = 90992197101 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 756 1200) 160 8 8 = 90992197101 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 756 1200) 160 16 8 = 77008886515 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 756 1200) 160 16 8 = 77008886515 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 756 1200) 160 24 8 = 62514707411 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 756 1200) 160 24 8 = 62514707411 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 756 1200) 160 0 32 = 335505341925 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 756 1200) 160 0 16 = 195981747999 :=
    tailJoin 0 8 8 104989550898 90992197101 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 756 1200) 160 0 24 = 272990634514 :=
    tailJoin 0 16 8 195981747999 77008886515 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 756 1200) 160 0 32 = 335505341925 :=
    tailJoin 0 24 8 272990634514 62514707411 h24 tailChunk24
  exact h32

end Landau.CertificateCell756Replay

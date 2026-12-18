import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell756.Support

namespace Landau.CertificateCell756Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 756 1200) 160 32 8 = 47659961707 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 756 1200) 160 32 8 = 47659961707 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 756 1200) 160 40 8 = 32188848808 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 756 1200) 160 40 8 = 32188848808 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 756 1200) 160 48 8 = 17232099506 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 756 1200) 160 48 8 = 17232099506 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 756 1200) 160 56 8 = 3159773255 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 756 1200) 160 56 8 = 3159773255 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 756 1200) 160 32 32 = 100240683276 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 756 1200) 160 32 16 = 79848810515 :=
    tailJoin 32 8 8 47659961707 32188848808 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 756 1200) 160 32 24 = 97080910021 :=
    tailJoin 32 16 8 79848810515 17232099506 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 756 1200) 160 32 32 = 100240683276 :=
    tailJoin 32 24 8 97080910021 3159773255 h24 tailChunk56
  exact h32

end Landau.CertificateCell756Replay

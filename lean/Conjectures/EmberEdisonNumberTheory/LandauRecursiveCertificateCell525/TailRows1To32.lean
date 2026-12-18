import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell525.Support

namespace Landau.CertificateCell525Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 0 8 = 76674348458 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 525 1200) 160 0 8 = 76674348458 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 8 8 = 69043382767 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 525 1200) 160 8 8 = 69043382767 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 16 8 = 61585216502 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 525 1200) 160 16 8 = 61585216502 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 24 8 = 53779541087 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 525 1200) 160 24 8 = 53779541087 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 0 32 = 261082488814 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 0 16 = 145717731225 :=
    tailJoin 0 8 8 76674348458 69043382767 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 0 24 = 207302947727 :=
    tailJoin 0 16 8 145717731225 61585216502 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 525 1200) 160 0 32 = 261082488814 :=
    tailJoin 0 24 8 207302947727 53779541087 h24 tailChunk24
  exact h32

end Landau.CertificateCell525Replay

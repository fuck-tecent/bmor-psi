import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell513.Support

namespace Landau.CertificateCell513Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk64 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 64 8 = 16406324625 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 513 1200) 160 64 8 = 16406324625 := by
    decide +kernel
  exact (tailFast 64 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk72 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 72 8 = 8759175649 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 513 1200) 160 72 8 = 8759175649 := by
    decide +kernel
  exact (tailFast 72 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk80 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 80 8 = 1471876290 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 513 1200) 160 80 8 = 1471876290 := by
    decide +kernel
  exact (tailFast 80 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk88 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 88 8 = 0 := by
  exact Landau.CertificateCell513Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check
    (recursiveAlphaBounds 513 1200) 160 88 8 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem tailRows65To96 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 64 32 = 26637376564 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 64 16 = 25165500274 :=
    tailJoin 64 8 8 16406324625 8759175649 tailChunk64 tailChunk72
  have h24 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 64 24 = 26637376564 :=
    tailJoin 64 16 8 25165500274 1471876290 h16 tailChunk80
  have h32 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 64 32 = 26637376564 :=
    tailJoin 64 24 8 26637376564 0 h24 tailChunk88
  exact h32

end Landau.CertificateCell513Replay

import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell524.Support

namespace Landau.CertificateCell524Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk64 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 64 8 = 15654537157 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 524 1200) 160 64 8 = 15654537157 := by
    decide +kernel
  exact (tailFast 64 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk72 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 72 8 = 7651130939 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 524 1200) 160 72 8 = 7651130939 := by
    decide +kernel
  exact (tailFast 72 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk80 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 80 8 = 753277012 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 524 1200) 160 80 8 = 753277012 := by
    decide +kernel
  exact (tailFast 80 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk88 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 88 8 = 0 := by
  exact Landau.CertificateCell524Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check
    (recursiveAlphaBounds 524 1200) 160 88 8 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem tailRows65To96 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 64 32 = 24058945108 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 64 16 = 23305668096 :=
    tailJoin 64 8 8 15654537157 7651130939 tailChunk64 tailChunk72
  have h24 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 64 24 = 24058945108 :=
    tailJoin 64 16 8 23305668096 753277012 h16 tailChunk80
  have h32 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 64 32 = 24058945108 :=
    tailJoin 64 24 8 24058945108 0 h24 tailChunk88
  exact h32

end Landau.CertificateCell524Replay

import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell753.Support

namespace Landau.CertificateCell753Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 753 1200) 160 32 8 = 47887581084 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 753 1200) 160 32 8 = 47887581084 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 753 1200) 160 40 8 = 32538854985 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 753 1200) 160 40 8 = 32538854985 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 753 1200) 160 48 8 = 17555556212 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 753 1200) 160 48 8 = 17555556212 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 753 1200) 160 56 8 = 3395275425 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 753 1200) 160 56 8 = 3395275425 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 753 1200) 160 32 32 = 101377267706 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 753 1200) 160 32 16 = 80426436069 :=
    tailJoin 32 8 8 47887581084 32538854985 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 753 1200) 160 32 24 = 97981992281 :=
    tailJoin 32 16 8 80426436069 17555556212 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 753 1200) 160 32 32 = 101377267706 :=
    tailJoin 32 24 8 97981992281 3395275425 h24 tailChunk56
  exact h32

end Landau.CertificateCell753Replay

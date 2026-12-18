import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell738.Support

namespace Landau.CertificateCell738Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 0 8 = 103519639021 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 738 1200) 160 0 8 = 103519639021 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 8 8 = 90254537120 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 738 1200) 160 8 8 = 90254537120 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 16 8 = 76798854453 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 738 1200) 160 16 8 = 76798854453 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 24 8 = 62917320714 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 738 1200) 160 24 8 = 62917320714 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 0 32 = 333490351308 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 0 16 = 193774176141 :=
    tailJoin 0 8 8 103519639021 90254537120 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 0 24 = 270573030594 :=
    tailJoin 0 16 8 193774176141 76798854453 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 0 32 = 333490351308 :=
    tailJoin 0 24 8 270573030594 62917320714 h24 tailChunk24
  exact h32

end Landau.CertificateCell738Replay

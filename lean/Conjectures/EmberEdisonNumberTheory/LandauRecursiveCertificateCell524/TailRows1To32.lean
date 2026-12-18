import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell524.Support

namespace Landau.CertificateCell524Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 0 8 = 76493121772 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 524 1200) 160 0 8 = 76493121772 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 8 8 = 68887486793 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 524 1200) 160 8 8 = 68887486793 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 16 8 = 61454350141 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 524 1200) 160 16 8 = 61454350141 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 24 8 = 53734253145 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 524 1200) 160 24 8 = 53734253145 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 0 32 = 260569211851 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 0 16 = 145380608565 :=
    tailJoin 0 8 8 76493121772 68887486793 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 0 24 = 206834958706 :=
    tailJoin 0 16 8 145380608565 61454350141 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 524 1200) 160 0 32 = 260569211851 :=
    tailJoin 0 24 8 206834958706 53734253145 h24 tailChunk24
  exact h32

end Landau.CertificateCell524Replay

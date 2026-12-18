import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell749.Support

namespace Landau.CertificateCell749Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 749 1200) 160 0 8 = 104442110035 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 749 1200) 160 0 8 = 104442110035 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 749 1200) 160 8 8 = 90749066738 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 749 1200) 160 8 8 = 90749066738 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 749 1200) 160 16 8 = 76940207155 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 749 1200) 160 16 8 = 76940207155 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 749 1200) 160 24 8 = 62701534877 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 749 1200) 160 24 8 = 62701534877 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 749 1200) 160 0 32 = 334832918805 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 749 1200) 160 0 16 = 195191176773 :=
    tailJoin 0 8 8 104442110035 90749066738 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 749 1200) 160 0 24 = 272131383928 :=
    tailJoin 0 16 8 195191176773 76940207155 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 749 1200) 160 0 32 = 334832918805 :=
    tailJoin 0 24 8 272131383928 62701534877 h24 tailChunk24
  exact h32

end Landau.CertificateCell749Replay

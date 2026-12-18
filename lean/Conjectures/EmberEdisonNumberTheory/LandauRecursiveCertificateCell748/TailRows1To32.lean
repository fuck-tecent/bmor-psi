import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell748.Support

namespace Landau.CertificateCell748Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 748 1200) 160 0 8 = 104281746519 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 748 1200) 160 0 8 = 104281746519 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 748 1200) 160 8 8 = 90629131250 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 748 1200) 160 8 8 = 90629131250 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 748 1200) 160 16 8 = 76933262244 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 748 1200) 160 16 8 = 76933262244 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 748 1200) 160 24 8 = 62725710745 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 748 1200) 160 24 8 = 62725710745 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 748 1200) 160 0 32 = 334569850758 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 748 1200) 160 0 16 = 194910877769 :=
    tailJoin 0 8 8 104281746519 90629131250 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 748 1200) 160 0 24 = 271844140013 :=
    tailJoin 0 16 8 194910877769 76933262244 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 748 1200) 160 0 32 = 334569850758 :=
    tailJoin 0 24 8 271844140013 62725710745 h24 tailChunk24
  exact h32

end Landau.CertificateCell748Replay

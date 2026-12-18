import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell516.Support

namespace Landau.CertificateCell516Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 0 8 = 75046281382 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 516 1200) 160 0 8 = 75046281382 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 8 8 = 67698763394 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 516 1200) 160 8 8 = 67698763394 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 16 8 = 60409416035 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 516 1200) 160 16 8 = 60409416035 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 24 8 = 53310232391 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 516 1200) 160 24 8 = 53310232391 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 0 32 = 256464693202 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 0 16 = 142745044776 :=
    tailJoin 0 8 8 75046281382 67698763394 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 0 24 = 203154460811 :=
    tailJoin 0 16 8 142745044776 60409416035 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 0 32 = 256464693202 :=
    tailJoin 0 24 8 203154460811 53310232391 h24 tailChunk24
  exact h32

end Landau.CertificateCell516Replay

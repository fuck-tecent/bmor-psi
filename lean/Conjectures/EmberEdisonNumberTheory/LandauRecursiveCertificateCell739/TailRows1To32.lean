import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell739.Support

namespace Landau.CertificateCell739Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 739 1200) 160 0 8 = 103647244840 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 739 1200) 160 0 8 = 103647244840 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 739 1200) 160 8 8 = 90323252630 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 739 1200) 160 8 8 = 90323252630 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 739 1200) 160 16 8 = 76836165812 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 739 1200) 160 16 8 = 76836165812 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 739 1200) 160 24 8 = 62920347352 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 739 1200) 160 24 8 = 62920347352 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 739 1200) 160 0 32 = 333727010634 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 739 1200) 160 0 16 = 193970497470 :=
    tailJoin 0 8 8 103647244840 90323252630 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 739 1200) 160 0 24 = 270806663282 :=
    tailJoin 0 16 8 193970497470 76836165812 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 739 1200) 160 0 32 = 333727010634 :=
    tailJoin 0 24 8 270806663282 62920347352 h24 tailChunk24
  exact h32

end Landau.CertificateCell739Replay

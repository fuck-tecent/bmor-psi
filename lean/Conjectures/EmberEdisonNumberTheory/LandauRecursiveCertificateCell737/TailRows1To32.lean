import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell737.Support

namespace Landau.CertificateCell737Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 737 1200) 160 0 8 = 103331946063 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 737 1200) 160 0 8 = 103331946063 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 737 1200) 160 8 8 = 90160908868 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 737 1200) 160 8 8 = 90160908868 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 737 1200) 160 16 8 = 76806279800 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 737 1200) 160 16 8 = 76806279800 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 737 1200) 160 24 8 = 62992976007 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 737 1200) 160 24 8 = 62992976007 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 737 1200) 160 0 32 = 333292110738 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 737 1200) 160 0 16 = 193492854931 :=
    tailJoin 0 8 8 103331946063 90160908868 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 737 1200) 160 0 24 = 270299134731 :=
    tailJoin 0 16 8 193492854931 76806279800 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 737 1200) 160 0 32 = 333292110738 :=
    tailJoin 0 24 8 270299134731 62992976007 h24 tailChunk24
  exact h32

end Landau.CertificateCell737Replay

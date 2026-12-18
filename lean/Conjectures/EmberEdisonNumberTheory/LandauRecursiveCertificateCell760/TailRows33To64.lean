import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell760.Support

namespace Landau.CertificateCell760Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 760 1200) 160 32 8 = 47239904594 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 760 1200) 160 32 8 = 47239904594 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 760 1200) 160 40 8 = 31816351489 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 760 1200) 160 40 8 = 31816351489 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 760 1200) 160 48 8 = 16788516218 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 760 1200) 160 48 8 = 16788516218 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 760 1200) 160 56 8 = 2853496541 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 760 1200) 160 56 8 = 2853496541 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 760 1200) 160 32 32 = 98698268842 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 760 1200) 160 32 16 = 79056256083 :=
    tailJoin 32 8 8 47239904594 31816351489 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 760 1200) 160 32 24 = 95844772301 :=
    tailJoin 32 16 8 79056256083 16788516218 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 760 1200) 160 32 32 = 98698268842 :=
    tailJoin 32 24 8 95844772301 2853496541 h24 tailChunk56
  exact h32

end Landau.CertificateCell760Replay

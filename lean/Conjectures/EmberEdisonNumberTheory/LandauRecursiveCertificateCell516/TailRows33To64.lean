import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell516.Support

namespace Landau.CertificateCell516Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 32 8 = 45999708554 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 516 1200) 160 32 8 = 45999708554 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 40 8 = 38584426665 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 516 1200) 160 40 8 = 38584426665 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 48 8 = 31304911307 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 516 1200) 160 48 8 = 31304911307 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 56 8 = 23845382506 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 516 1200) 160 56 8 = 23845382506 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 32 32 = 139734429032 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 32 16 = 84584135219 :=
    tailJoin 32 8 8 45999708554 38584426665 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 32 24 = 115889046526 :=
    tailJoin 32 16 8 84584135219 31304911307 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 516 1200) 160 32 32 = 139734429032 :=
    tailJoin 32 24 8 115889046526 23845382506 h24 tailChunk56
  exact h32

end Landau.CertificateCell516Replay

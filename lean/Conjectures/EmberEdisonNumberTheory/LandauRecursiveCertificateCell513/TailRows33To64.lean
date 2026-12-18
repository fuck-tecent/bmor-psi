import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell513.Support

namespace Landau.CertificateCell513Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 32 8 = 45755120009 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 513 1200) 160 32 8 = 45755120009 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 40 8 = 38480421247 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 513 1200) 160 40 8 = 38480421247 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 48 8 = 31281699527 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 513 1200) 160 48 8 = 31281699527 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 56 8 = 23909406068 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 513 1200) 160 56 8 = 23909406068 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 32 32 = 139426646851 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 32 16 = 84235541256 :=
    tailJoin 32 8 8 45755120009 38480421247 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 32 24 = 115517240783 :=
    tailJoin 32 16 8 84235541256 31281699527 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 513 1200) 160 32 32 = 139426646851 :=
    tailJoin 32 24 8 115517240783 23909406068 h24 tailChunk56
  exact h32

end Landau.CertificateCell513Replay

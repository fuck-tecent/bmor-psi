import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell747.Support

namespace Landau.CertificateCell747Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 747 1200) 160 32 8 = 48241777832 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 747 1200) 160 32 8 = 48241777832 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 747 1200) 160 40 8 = 33215035146 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 747 1200) 160 40 8 = 33215035146 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 747 1200) 160 48 8 = 18166175539 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 747 1200) 160 48 8 = 18166175539 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 747 1200) 160 56 8 = 4072709850 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 747 1200) 160 56 8 = 4072709850 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 747 1200) 160 32 32 = 103695698367 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 747 1200) 160 32 16 = 81456812978 :=
    tailJoin 32 8 8 48241777832 33215035146 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 747 1200) 160 32 24 = 99622988517 :=
    tailJoin 32 16 8 81456812978 18166175539 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 747 1200) 160 32 32 = 103695698367 :=
    tailJoin 32 24 8 99622988517 4072709850 h24 tailChunk56
  exact h32

end Landau.CertificateCell747Replay

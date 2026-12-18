import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell739.Support

namespace Landau.CertificateCell739Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 739 1200) 160 32 8 = 48723906425 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 739 1200) 160 32 8 = 48723906425 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 739 1200) 160 40 8 = 34197083078 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 739 1200) 160 40 8 = 34197083078 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 739 1200) 160 48 8 = 19603287443 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 739 1200) 160 48 8 = 19603287443 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 739 1200) 160 56 8 = 5156409524 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 739 1200) 160 56 8 = 5156409524 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 739 1200) 160 32 32 = 107680686470 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 739 1200) 160 32 16 = 82920989503 :=
    tailJoin 32 8 8 48723906425 34197083078 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 739 1200) 160 32 24 = 102524276946 :=
    tailJoin 32 16 8 82920989503 19603287443 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 739 1200) 160 32 32 = 107680686470 :=
    tailJoin 32 24 8 102524276946 5156409524 h24 tailChunk56
  exact h32

end Landau.CertificateCell739Replay

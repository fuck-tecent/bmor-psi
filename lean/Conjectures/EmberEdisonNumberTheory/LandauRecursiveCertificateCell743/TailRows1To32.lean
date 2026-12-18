import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell743.Support

namespace Landau.CertificateCell743Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 743 1200) 160 0 8 = 104025716516 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 743 1200) 160 0 8 = 104025716516 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 743 1200) 160 8 8 = 90502803174 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 743 1200) 160 8 8 = 90502803174 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 743 1200) 160 16 8 = 76866929789 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 743 1200) 160 16 8 = 76866929789 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 743 1200) 160 24 8 = 62851629727 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 743 1200) 160 24 8 = 62851629727 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 743 1200) 160 0 32 = 334247079206 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 743 1200) 160 0 16 = 194528519690 :=
    tailJoin 0 8 8 104025716516 90502803174 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 743 1200) 160 0 24 = 271395449479 :=
    tailJoin 0 16 8 194528519690 76866929789 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 743 1200) 160 0 32 = 334247079206 :=
    tailJoin 0 24 8 271395449479 62851629727 h24 tailChunk24
  exact h32

end Landau.CertificateCell743Replay

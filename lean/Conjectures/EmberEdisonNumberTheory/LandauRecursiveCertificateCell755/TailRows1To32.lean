import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell755.Support

namespace Landau.CertificateCell755Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 0 8 = 104921002830 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 755 1200) 160 0 8 = 104921002830 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 8 8 = 90995629405 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 755 1200) 160 8 8 = 90995629405 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 16 8 = 76955630109 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 755 1200) 160 16 8 = 76955630109 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 24 8 = 62524571380 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 755 1200) 160 24 8 = 62524571380 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 0 32 = 335396833724 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 0 16 = 195916632235 :=
    tailJoin 0 8 8 104921002830 90995629405 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 0 24 = 272872262344 :=
    tailJoin 0 16 8 195916632235 76955630109 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 0 32 = 335396833724 :=
    tailJoin 0 24 8 272872262344 62524571380 h24 tailChunk24
  exact h32

end Landau.CertificateCell755Replay

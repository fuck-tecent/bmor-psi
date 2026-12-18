import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell751.Support

namespace Landau.CertificateCell751Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 751 1200) 160 32 8 = 48010126678 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 751 1200) 160 32 8 = 48010126678 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 751 1200) 160 40 8 = 32702577548 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 751 1200) 160 40 8 = 32702577548 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 751 1200) 160 48 8 = 17758578081 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 751 1200) 160 48 8 = 17758578081 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 751 1200) 160 56 8 = 3565700614 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 751 1200) 160 56 8 = 3565700614 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 751 1200) 160 32 32 = 102036982921 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 751 1200) 160 32 16 = 80712704226 :=
    tailJoin 32 8 8 48010126678 32702577548 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 751 1200) 160 32 24 = 98471282307 :=
    tailJoin 32 16 8 80712704226 17758578081 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 751 1200) 160 32 32 = 102036982921 :=
    tailJoin 32 24 8 98471282307 3565700614 h24 tailChunk56
  exact h32

end Landau.CertificateCell751Replay

import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell751.Support

namespace Landau.CertificateCell751Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 751 1200) 160 0 8 = 104630603808 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 751 1200) 160 0 8 = 104630603808 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 751 1200) 160 8 8 = 90900156257 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 751 1200) 160 8 8 = 90900156257 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 751 1200) 160 16 8 = 76995562715 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 751 1200) 160 16 8 = 76995562715 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 751 1200) 160 24 8 = 62624952037 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 751 1200) 160 24 8 = 62624952037 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 751 1200) 160 0 32 = 335151274817 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 751 1200) 160 0 16 = 195530760065 :=
    tailJoin 0 8 8 104630603808 90900156257 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 751 1200) 160 0 24 = 272526322780 :=
    tailJoin 0 16 8 195530760065 76995562715 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 751 1200) 160 0 32 = 335151274817 :=
    tailJoin 0 24 8 272526322780 62624952037 h24 tailChunk24
  exact h32

end Landau.CertificateCell751Replay

import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell740.Support

namespace Landau.CertificateCell740Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 0 8 = 103745109452 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 740 1200) 160 0 8 = 103745109452 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 8 8 = 90341019764 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 740 1200) 160 8 8 = 90341019764 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 16 8 = 76807389643 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 740 1200) 160 16 8 = 76807389643 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 24 8 = 62926923613 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 740 1200) 160 24 8 = 62926923613 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 0 32 = 333820442472 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 0 16 = 194086129216 :=
    tailJoin 0 8 8 103745109452 90341019764 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 0 24 = 270893518859 :=
    tailJoin 0 16 8 194086129216 76807389643 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 0 32 = 333820442472 :=
    tailJoin 0 24 8 270893518859 62926923613 h24 tailChunk24
  exact h32

end Landau.CertificateCell740Replay

import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell519.Support

namespace Landau.CertificateCell519Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk0 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 0 8 = 75589172312 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 519 1200) 160 0 8 = 75589172312 := by
    decide +kernel
  exact (tailFast 0 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk8 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 8 8 = 68165207631 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 519 1200) 160 8 8 = 68165207631 := by
    decide +kernel
  exact (tailFast 8 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk16 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 16 8 = 60800903368 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 519 1200) 160 16 8 = 60800903368 := by
    decide +kernel
  exact (tailFast 16 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk24 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 24 8 = 53628640083 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 519 1200) 160 24 8 = 53628640083 := by
    decide +kernel
  exact (tailFast 24 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows1To32 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 0 32 = 258183923394 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 0 16 = 143754379943 :=
    tailJoin 0 8 8 75589172312 68165207631 tailChunk0 tailChunk8
  have h24 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 0 24 = 204555283311 :=
    tailJoin 0 16 8 143754379943 60800903368 h16 tailChunk16
  have h32 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 0 32 = 258183923394 :=
    tailJoin 0 24 8 204555283311 53628640083 h24 tailChunk24
  exact h32

end Landau.CertificateCell519Replay

import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell514.Support

namespace Landau.CertificateCell514Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk64 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 64 8 = 16378105327 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 514 1200) 160 64 8 = 16378105327 := by
    decide +kernel
  exact (tailFast 64 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk72 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 72 8 = 8561402384 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 514 1200) 160 72 8 = 8561402384 := by
    decide +kernel
  exact (tailFast 72 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk80 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 80 8 = 1355323539 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 514 1200) 160 80 8 = 1355323539 := by
    decide +kernel
  exact (tailFast 80 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk88 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 88 8 = 0 := by
  exact Landau.CertificateCell514Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check
    (recursiveAlphaBounds 514 1200) 160 88 8 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem tailRows65To96 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 64 32 = 26294831250 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 64 16 = 24939507711 :=
    tailJoin 64 8 8 16378105327 8561402384 tailChunk64 tailChunk72
  have h24 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 64 24 = 26294831250 :=
    tailJoin 64 16 8 24939507711 1355323539 h16 tailChunk80
  have h32 : recursiveTailChunk (recursiveAlphaBounds 514 1200) 160 64 32 = 26294831250 :=
    tailJoin 64 24 8 26294831250 0 h24 tailChunk88
  exact h32

end Landau.CertificateCell514Replay

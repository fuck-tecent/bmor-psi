import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell738.Support

namespace Landau.CertificateCell738Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk96 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 96 8 = 0 := by
  exact Landau.CertificateCell738Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check
    (recursiveAlphaBounds 738 1200) 160 96 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk104 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 104 8 = 0 := by
  exact Landau.CertificateCell738Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check
    (recursiveAlphaBounds 738 1200) 160 104 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk112 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 112 8 = 0 := by
  exact Landau.CertificateCell738Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check
    (recursiveAlphaBounds 738 1200) 160 112 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk120 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 120 8 = 0 := by
  exact Landau.CertificateCell738Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check
    (recursiveAlphaBounds 738 1200) 160 120 8 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem tailRows97To128 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 96 32 = 0 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 96 16 = 0 :=
    tailJoin 96 8 8 0 0 tailChunk96 tailChunk104
  have h24 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 96 24 = 0 :=
    tailJoin 96 16 8 0 0 h16 tailChunk112
  have h32 : recursiveTailChunk (recursiveAlphaBounds 738 1200) 160 96 32 = 0 :=
    tailJoin 96 24 8 0 0 h24 tailChunk120
  exact h32

end Landau.CertificateCell738Replay

import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell747.Support

namespace Landau.CertificateCell747Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk128 : recursiveTailChunk (recursiveAlphaBounds 747 1200) 160 128 8 = 0 := by
  exact Landau.CertificateCell747Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check
    (recursiveAlphaBounds 747 1200) 160 128 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk136 : recursiveTailChunk (recursiveAlphaBounds 747 1200) 160 136 8 = 0 := by
  exact Landau.CertificateCell747Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check
    (recursiveAlphaBounds 747 1200) 160 136 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk144 : recursiveTailChunk (recursiveAlphaBounds 747 1200) 160 144 8 = 0 := by
  exact Landau.CertificateCell747Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check
    (recursiveAlphaBounds 747 1200) 160 144 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk152 : recursiveTailChunk (recursiveAlphaBounds 747 1200) 160 152 8 = 0 := by
  exact Landau.CertificateCell747Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check
    (recursiveAlphaBounds 747 1200) 160 152 8 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem tailRows129To160 : recursiveTailChunk (recursiveAlphaBounds 747 1200) 160 128 32 = 0 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 747 1200) 160 128 16 = 0 :=
    tailJoin 128 8 8 0 0 tailChunk128 tailChunk136
  have h24 : recursiveTailChunk (recursiveAlphaBounds 747 1200) 160 128 24 = 0 :=
    tailJoin 128 16 8 0 0 h16 tailChunk144
  have h32 : recursiveTailChunk (recursiveAlphaBounds 747 1200) 160 128 32 = 0 :=
    tailJoin 128 24 8 0 0 h24 tailChunk152
  exact h32

end Landau.CertificateCell747Replay

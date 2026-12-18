import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell757.Support

namespace Landau.CertificateCell757Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk64 : recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 64 8 = 0 := by
  exact Landau.CertificateCell757Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check
    (recursiveAlphaBounds 757 1200) 160 64 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk72 : recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 72 8 = 0 := by
  exact Landau.CertificateCell757Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check
    (recursiveAlphaBounds 757 1200) 160 72 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk80 : recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 80 8 = 0 := by
  exact Landau.CertificateCell757Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check
    (recursiveAlphaBounds 757 1200) 160 80 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk88 : recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 88 8 = 0 := by
  exact Landau.CertificateCell757Replay.ShortTailBound.recursiveTailChunk_eq_zero_of_check
    (recursiveAlphaBounds 757 1200) 160 88 8 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem tailRows65To96 : recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 64 32 = 0 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 64 16 = 0 :=
    tailJoin 64 8 8 0 0 tailChunk64 tailChunk72
  have h24 : recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 64 24 = 0 :=
    tailJoin 64 16 8 0 0 h16 tailChunk80
  have h32 : recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 64 32 = 0 :=
    tailJoin 64 24 8 0 0 h24 tailChunk88
  exact h32

end Landau.CertificateCell757Replay

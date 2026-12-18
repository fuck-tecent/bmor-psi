import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell761.Support

namespace Landau.CertificateCell761Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk32 : recursiveTailChunk (recursiveAlphaBounds 761 1200) 160 32 8 = 47169053259 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 761 1200) 160 32 8 = 47169053259 := by
    decide +kernel
  exact (tailFast 32 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk40 : recursiveTailChunk (recursiveAlphaBounds 761 1200) 160 40 8 = 31715777654 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 761 1200) 160 40 8 = 31715777654 := by
    decide +kernel
  exact (tailFast 40 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk48 : recursiveTailChunk (recursiveAlphaBounds 761 1200) 160 48 8 = 16685503100 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 761 1200) 160 48 8 = 16685503100 := by
    decide +kernel
  exact (tailFast 48 8).trans checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tailChunk56 : recursiveTailChunk (recursiveAlphaBounds 761 1200) 160 56 8 = 2750070137 := by
  have checked : recursiveTailChunkFast (recursiveAlphaBounds 761 1200) 160 56 8 = 2750070137 := by
    decide +kernel
  exact (tailFast 56 8).trans checked

set_option maxRecDepth 10000 in
theorem tailRows33To64 : recursiveTailChunk (recursiveAlphaBounds 761 1200) 160 32 32 = 98320404150 := by
  have h16 : recursiveTailChunk (recursiveAlphaBounds 761 1200) 160 32 16 = 78884830913 :=
    tailJoin 32 8 8 47169053259 31715777654 tailChunk32 tailChunk40
  have h24 : recursiveTailChunk (recursiveAlphaBounds 761 1200) 160 32 24 = 95570334013 :=
    tailJoin 32 16 8 78884830913 16685503100 h16 tailChunk48
  have h32 : recursiveTailChunk (recursiveAlphaBounds 761 1200) 160 32 32 = 98320404150 :=
    tailJoin 32 24 8 95570334013 2750070137 h24 tailChunk56
  exact h32

end Landau.CertificateCell761Replay

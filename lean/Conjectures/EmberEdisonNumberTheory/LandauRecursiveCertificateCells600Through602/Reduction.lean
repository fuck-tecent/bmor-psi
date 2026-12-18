import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple

namespace Landau.CertificateCells600Through602

theorem tripleChunk_eq (n b i den width start len : Nat) :
    weightedTripleChunkShared n b i den width start len =
      weightedTripleChunk n b i den width start len := by
  first
  | exact Landau.weightedTripleChunkShared_eq n b i den width start len
  | exact (Landau.weightedTripleChunkShared_eq n b i den width start len).symm
  | exact?
  | symm
    exact?
  | rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple]
    exact?

theorem tailChunk_eq (ab : RecursiveAlphaBounds) (steps start len : Nat) :
    recursiveTailChunkFast ab steps start len = recursiveTailChunk ab steps start len := by
  first
  | exact Landau.recursiveTailChunkFast_eq ab steps start len
  | exact (Landau.recursiveTailChunkFast_eq ab steps start len).symm
  | exact?
  | symm
    exact?

theorem oneCellRange (start : Nat) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := recursiveCellData 1200 300 160 start
       { savingSum := 0 + cell.saving
         tailSum := 0 + cell.tail
         a3Sum := 0 + cell.a3
         positive := 0 + if 0 < cell.saving then 1 else 0 }) := rfl

end Landau.CertificateCells600Through602

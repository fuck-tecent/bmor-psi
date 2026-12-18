import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell740.Support
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell740.TailRows1To32
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell740.TailRows33To64
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell740.TailRows65To96
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell740.TailRows97To128
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell740.TailRows129To160
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell740.TripleRows1To52
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell740.TripleRows53To96
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell740.TripleRows97To134
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell740.TripleRows135To164
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell740.TripleRows165To192
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell740.TripleRows193To218
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell740.TripleRows219To244
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell740.TripleRows245To270
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell740.TripleRows271To299

namespace Landau.CertificateCell740Replay

set_option maxRecDepth 10000 in
private theorem tripleTotal : weightedTripleLower 1200 300 740 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 740 - 3) (72 * 1200 * 300)) = 2622466669555 := by
  let lengths : List Nat := [52, 44, 38, 30, 28, 26, 26, 26, 29]
  rewrite [weightedTripleLower_eq_chunks 1200 300 740 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 740 - 3) (72 * 1200 * 300)) lengths (by decide)]
  change ([weightedTripleChunk 1200 300 740 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 740 - 3) (72 * 1200 * 300)) 0 52,
    weightedTripleChunk 1200 300 740 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 740 - 3) (72 * 1200 * 300)) 52 44,
    weightedTripleChunk 1200 300 740 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 740 - 3) (72 * 1200 * 300)) 96 38,
    weightedTripleChunk 1200 300 740 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 740 - 3) (72 * 1200 * 300)) 134 30,
    weightedTripleChunk 1200 300 740 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 740 - 3) (72 * 1200 * 300)) 164 28,
    weightedTripleChunk 1200 300 740 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 740 - 3) (72 * 1200 * 300)) 192 26,
    weightedTripleChunk 1200 300 740 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 740 - 3) (72 * 1200 * 300)) 218 26,
    weightedTripleChunk 1200 300 740 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 740 - 3) (72 * 1200 * 300)) 244 26,
    weightedTripleChunk 1200 300 740 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 740 - 3) (72 * 1200 * 300)) 270 29] : List Nat).sum = _
  have h0 : weightedTripleChunk 1200 300 740 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 740 - 3) (72 * 1200 * 300)) 0 52 = 67670162061 := Landau.CertificateCell740Replay.tripleRows1To52
  have h52 : weightedTripleChunk 1200 300 740 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 740 - 3) (72 * 1200 * 300)) 52 44 = 218491525177 := Landau.CertificateCell740Replay.tripleRows53To96
  have h96 : weightedTripleChunk 1200 300 740 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 740 - 3) (72 * 1200 * 300)) 96 38 = 299395121003 := Landau.CertificateCell740Replay.tripleRows97To134
  have h134 : weightedTripleChunk 1200 300 740 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 740 - 3) (72 * 1200 * 300)) 134 30 = 300839409652 := Landau.CertificateCell740Replay.tripleRows135To164
  have h164 : weightedTripleChunk 1200 300 740 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 740 - 3) (72 * 1200 * 300)) 164 28 = 314359416942 := Landau.CertificateCell740Replay.tripleRows165To192
  have h192 : weightedTripleChunk 1200 300 740 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 740 - 3) (72 * 1200 * 300)) 192 26 = 309541903933 := Landau.CertificateCell740Replay.tripleRows193To218
  have h218 : weightedTripleChunk 1200 300 740 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 740 - 3) (72 * 1200 * 300)) 218 26 = 338482273245 := Landau.CertificateCell740Replay.tripleRows219To244
  have h244 : weightedTripleChunk 1200 300 740 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 740 - 3) (72 * 1200 * 300)) 244 26 = 362388181470 := Landau.CertificateCell740Replay.tripleRows245To270
  have h270 : weightedTripleChunk 1200 300 740 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 740 - 3) (72 * 1200 * 300)) 270 29 = 411298676072 := Landau.CertificateCell740Replay.tripleRows271To299
  exact (congrArg List.sum (congrArg₂ List.cons h0 (congrArg₂ List.cons h52 (congrArg₂ List.cons h96 (congrArg₂ List.cons h134 (congrArg₂ List.cons h164 (congrArg₂ List.cons h192 (congrArg₂ List.cons h218 (congrArg₂ List.cons h244 (congrArg₂ List.cons h270 (rfl))))))))))).trans rfl

set_option maxRecDepth 10000 in
private theorem tailTotal : recursiveTailLower (recursiveAlphaBounds 740 1200) 160 = 441058546353 := by
  let lengths : List Nat := [32, 32, 32, 32, 32]
  rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 740 1200) 160 lengths (by decide)]
  have h : 0 < (recursiveAlphaBounds 740 1200).gammaMin ∧
      (recursiveAlphaBounds 740 1200).tauMax < (recursiveAlphaBounds 740 1200).aMin := by decide
  rewrite [ite_eq_left h]
  change ([recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 0 32,
    recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 32 32,
    recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 64 32,
    recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 96 32,
    recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 128 32] : List Nat).sum = _
  have h0 : recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 0 32 = 333820442472 := Landau.CertificateCell740Replay.tailRows1To32
  have h32 : recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 32 32 = 107238103881 := Landau.CertificateCell740Replay.tailRows33To64
  have h64 : recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 64 32 = 0 := Landau.CertificateCell740Replay.tailRows65To96
  have h96 : recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 96 32 = 0 := Landau.CertificateCell740Replay.tailRows97To128
  have h128 : recursiveTailChunk (recursiveAlphaBounds 740 1200) 160 128 32 = 0 := Landau.CertificateCell740Replay.tailRows129To160
  exact (congrArg List.sum (congrArg₂ List.cons h0 (congrArg₂ List.cons h32 (congrArg₂ List.cons h64 (congrArg₂ List.cons h96 (congrArg₂ List.cons h128 (rfl))))))).trans rfl

set_option maxRecDepth 10000 in
private theorem data : recursiveCellData 1200 300 160 740 = ⟨0, 441058546353, 3194310096109⟩ := by
  dsimp only [recursiveCellData]
  have hcut : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 740) ∨ 1200 ≤ 740 + 1) := by decide
  have hwidth : 4 * 1200 + 5 * 740 - 3 ≠ 0 := by decide
  rewrite [ite_eq_right hcut, ite_eq_right hwidth, tripleTotal, tailTotal]
  decide +kernel

theorem evaluated : Landau.recursiveCertificateDataRange 1200 300 160 740 1 = ⟨0, 441058546353, 3194310096109, 0⟩ := by
  rewrite [oneCell 740, data]
  rfl

end Landau.CertificateCell740Replay

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell740 : Landau.recursiveCertificateDataRange 1200 300 160 740 1 = ⟨0, 441058546353, 3194310096109, 0⟩ := Landau.CertificateCell740Replay.evaluated

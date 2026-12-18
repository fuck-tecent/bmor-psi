import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell742.Support
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell742.TailRows1To32
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell742.TailRows33To64
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell742.TailRows65To96
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell742.TailRows97To128
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell742.TailRows129To160
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell742.TripleRows1To52
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell742.TripleRows53To96
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell742.TripleRows97To134
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell742.TripleRows135To164
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell742.TripleRows165To192
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell742.TripleRows193To218
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell742.TripleRows219To244
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell742.TripleRows245To270
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell742.TripleRows271To299

namespace Landau.CertificateCell742Replay

set_option maxRecDepth 10000 in
private theorem tripleTotal : weightedTripleLower 1200 300 742 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 742 - 3) (72 * 1200 * 300)) = 2656087547733 := by
  let lengths : List Nat := [52, 44, 38, 30, 28, 26, 26, 26, 29]
  rewrite [weightedTripleLower_eq_chunks 1200 300 742 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 742 - 3) (72 * 1200 * 300)) lengths (by decide)]
  change ([weightedTripleChunk 1200 300 742 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 742 - 3) (72 * 1200 * 300)) 0 52,
    weightedTripleChunk 1200 300 742 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 742 - 3) (72 * 1200 * 300)) 52 44,
    weightedTripleChunk 1200 300 742 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 742 - 3) (72 * 1200 * 300)) 96 38,
    weightedTripleChunk 1200 300 742 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 742 - 3) (72 * 1200 * 300)) 134 30,
    weightedTripleChunk 1200 300 742 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 742 - 3) (72 * 1200 * 300)) 164 28,
    weightedTripleChunk 1200 300 742 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 742 - 3) (72 * 1200 * 300)) 192 26,
    weightedTripleChunk 1200 300 742 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 742 - 3) (72 * 1200 * 300)) 218 26,
    weightedTripleChunk 1200 300 742 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 742 - 3) (72 * 1200 * 300)) 244 26,
    weightedTripleChunk 1200 300 742 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 742 - 3) (72 * 1200 * 300)) 270 29] : List Nat).sum = _
  have h0 : weightedTripleChunk 1200 300 742 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 742 - 3) (72 * 1200 * 300)) 0 52 = 68899182135 := Landau.CertificateCell742Replay.tripleRows1To52
  have h52 : weightedTripleChunk 1200 300 742 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 742 - 3) (72 * 1200 * 300)) 52 44 = 222022081441 := Landau.CertificateCell742Replay.tripleRows53To96
  have h96 : weightedTripleChunk 1200 300 742 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 742 - 3) (72 * 1200 * 300)) 96 38 = 303578175285 := Landau.CertificateCell742Replay.tripleRows97To134
  have h134 : weightedTripleChunk 1200 300 742 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 742 - 3) (72 * 1200 * 300)) 134 30 = 304683564111 := Landau.CertificateCell742Replay.tripleRows135To164
  have h164 : weightedTripleChunk 1200 300 742 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 742 - 3) (72 * 1200 * 300)) 164 28 = 318511104198 := Landau.CertificateCell742Replay.tripleRows165To192
  have h192 : weightedTripleChunk 1200 300 742 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 742 - 3) (72 * 1200 * 300)) 192 26 = 313417514741 := Landau.CertificateCell742Replay.tripleRows193To218
  have h218 : weightedTripleChunk 1200 300 742 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 742 - 3) (72 * 1200 * 300)) 218 26 = 342404546486 := Landau.CertificateCell742Replay.tripleRows219To244
  have h244 : weightedTripleChunk 1200 300 742 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 742 - 3) (72 * 1200 * 300)) 244 26 = 366565582750 := Landau.CertificateCell742Replay.tripleRows245To270
  have h270 : weightedTripleChunk 1200 300 742 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 742 - 3) (72 * 1200 * 300)) 270 29 = 416005796586 := Landau.CertificateCell742Replay.tripleRows271To299
  exact (congrArg List.sum (congrArg₂ List.cons h0 (congrArg₂ List.cons h52 (congrArg₂ List.cons h96 (congrArg₂ List.cons h134 (congrArg₂ List.cons h164 (congrArg₂ List.cons h192 (congrArg₂ List.cons h218 (congrArg₂ List.cons h244 (congrArg₂ List.cons h270 (rfl))))))))))).trans rfl

set_option maxRecDepth 10000 in
private theorem tailTotal : recursiveTailLower (recursiveAlphaBounds 742 1200) 160 = 439953927236 := by
  let lengths : List Nat := [32, 32, 32, 32, 32]
  rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 742 1200) 160 lengths (by decide)]
  have h : 0 < (recursiveAlphaBounds 742 1200).gammaMin ∧
      (recursiveAlphaBounds 742 1200).tauMax < (recursiveAlphaBounds 742 1200).aMin := by decide
  rewrite [ite_eq_left h]
  change ([recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 0 32,
    recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 32 32,
    recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 64 32,
    recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 96 32,
    recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 128 32] : List Nat).sum = _
  have h0 : recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 0 32 = 333992471016 := Landau.CertificateCell742Replay.tailRows1To32
  have h32 : recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 32 32 = 105961456220 := Landau.CertificateCell742Replay.tailRows33To64
  have h64 : recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 64 32 = 0 := Landau.CertificateCell742Replay.tailRows65To96
  have h96 : recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 96 32 = 0 := Landau.CertificateCell742Replay.tailRows97To128
  have h128 : recursiveTailChunk (recursiveAlphaBounds 742 1200) 160 128 32 = 0 := Landau.CertificateCell742Replay.tailRows129To160
  exact (congrArg List.sum (congrArg₂ List.cons h0 (congrArg₂ List.cons h32 (congrArg₂ List.cons h64 (congrArg₂ List.cons h96 (congrArg₂ List.cons h128 (rfl))))))).trans rfl

set_option maxRecDepth 10000 in
private theorem data : recursiveCellData 1200 300 160 742 = ⟨0, 439953927236, 3235631094605⟩ := by
  dsimp only [recursiveCellData]
  have hcut : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 742) ∨ 1200 ≤ 742 + 1) := by decide
  have hwidth : 4 * 1200 + 5 * 742 - 3 ≠ 0 := by decide
  rewrite [ite_eq_right hcut, ite_eq_right hwidth, tripleTotal, tailTotal]
  decide +kernel

theorem evaluated : Landau.recursiveCertificateDataRange 1200 300 160 742 1 = ⟨0, 439953927236, 3235631094605, 0⟩ := by
  rewrite [oneCell 742, data]
  rfl

end Landau.CertificateCell742Replay

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell742 : Landau.recursiveCertificateDataRange 1200 300 160 742 1 = ⟨0, 439953927236, 3235631094605, 0⟩ := Landau.CertificateCell742Replay.evaluated

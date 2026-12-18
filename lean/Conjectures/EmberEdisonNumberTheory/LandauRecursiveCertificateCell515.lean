import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell515.Support
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell515.TailRows1To32
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell515.TailRows33To64
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell515.TailRows65To96
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell515.TailRows97To128
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell515.TailRows129To160
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell515.TripleRows1To52
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell515.TripleRows53To96
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell515.TripleRows97To134
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell515.TripleRows135To164
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell515.TripleRows165To192
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell515.TripleRows193To218
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell515.TripleRows219To244
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell515.TripleRows245To270
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell515.TripleRows271To299

namespace Landau.CertificateCell515Replay

set_option maxRecDepth 10000 in
private theorem tripleTotal : weightedTripleLower 1200 300 515 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 515 - 3) (72 * 1200 * 300)) = 718059526528 := by
  let lengths : List Nat := [52, 44, 38, 30, 28, 26, 26, 26, 29]
  rewrite [weightedTripleLower_eq_chunks 1200 300 515 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 515 - 3) (72 * 1200 * 300)) lengths (by decide)]
  change ([weightedTripleChunk 1200 300 515 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 515 - 3) (72 * 1200 * 300)) 0 52,
    weightedTripleChunk 1200 300 515 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 515 - 3) (72 * 1200 * 300)) 52 44,
    weightedTripleChunk 1200 300 515 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 515 - 3) (72 * 1200 * 300)) 96 38,
    weightedTripleChunk 1200 300 515 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 515 - 3) (72 * 1200 * 300)) 134 30,
    weightedTripleChunk 1200 300 515 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 515 - 3) (72 * 1200 * 300)) 164 28,
    weightedTripleChunk 1200 300 515 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 515 - 3) (72 * 1200 * 300)) 192 26,
    weightedTripleChunk 1200 300 515 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 515 - 3) (72 * 1200 * 300)) 218 26,
    weightedTripleChunk 1200 300 515 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 515 - 3) (72 * 1200 * 300)) 244 26,
    weightedTripleChunk 1200 300 515 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 515 - 3) (72 * 1200 * 300)) 270 29] : List Nat).sum = _
  have h0 : weightedTripleChunk 1200 300 515 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 515 - 3) (72 * 1200 * 300)) 0 52 = 12597927916 := Landau.CertificateCell515Replay.tripleRows1To52
  have h52 : weightedTripleChunk 1200 300 515 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 515 - 3) (72 * 1200 * 300)) 52 44 = 48622907644 := Landau.CertificateCell515Replay.tripleRows53To96
  have h96 : weightedTripleChunk 1200 300 515 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 515 - 3) (72 * 1200 * 300)) 96 38 = 69187640913 := Landau.CertificateCell515Replay.tripleRows97To134
  have h134 : weightedTripleChunk 1200 300 515 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 515 - 3) (72 * 1200 * 300)) 134 30 = 71792035975 := Landau.CertificateCell515Replay.tripleRows135To164
  have h164 : weightedTripleChunk 1200 300 515 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 515 - 3) (72 * 1200 * 300)) 164 28 = 84465393214 := Landau.CertificateCell515Replay.tripleRows165To192
  have h192 : weightedTripleChunk 1200 300 515 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 515 - 3) (72 * 1200 * 300)) 192 26 = 91028209800 := Landau.CertificateCell515Replay.tripleRows193To218
  have h218 : weightedTripleChunk 1200 300 515 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 515 - 3) (72 * 1200 * 300)) 218 26 = 101264371144 := Landau.CertificateCell515Replay.tripleRows219To244
  have h244 : weightedTripleChunk 1200 300 515 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 515 - 3) (72 * 1200 * 300)) 244 26 = 109469253135 := Landau.CertificateCell515Replay.tripleRows245To270
  have h270 : weightedTripleChunk 1200 300 515 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 515 - 3) (72 * 1200 * 300)) 270 29 = 129631786787 := Landau.CertificateCell515Replay.tripleRows271To299
  exact (congrArg List.sum (congrArg₂ List.cons h0 (congrArg₂ List.cons h52 (congrArg₂ List.cons h96 (congrArg₂ List.cons h134 (congrArg₂ List.cons h164 (congrArg₂ List.cons h192 (congrArg₂ List.cons h218 (congrArg₂ List.cons h244 (congrArg₂ List.cons h270 (rfl))))))))))).trans rfl

set_option maxRecDepth 10000 in
private theorem tailTotal : recursiveTailLower (recursiveAlphaBounds 515 1200) 160 = 421552974008 := by
  let lengths : List Nat := [32, 32, 32, 32, 32]
  rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 515 1200) 160 lengths (by decide)]
  have h : 0 < (recursiveAlphaBounds 515 1200).gammaMin ∧
      (recursiveAlphaBounds 515 1200).tauMax < (recursiveAlphaBounds 515 1200).aMin := by decide
  rewrite [ite_eq_left h]
  change ([recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 0 32,
    recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 32 32,
    recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 64 32,
    recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 96 32,
    recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 128 32] : List Nat).sum = _
  have h0 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 0 32 = 255892918222 := Landau.CertificateCell515Replay.tailRows1To32
  have h32 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 32 32 = 139566077609 := Landau.CertificateCell515Replay.tailRows33To64
  have h64 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 64 32 = 26093978177 := Landau.CertificateCell515Replay.tailRows65To96
  have h96 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 96 32 = 0 := Landau.CertificateCell515Replay.tailRows97To128
  have h128 : recursiveTailChunk (recursiveAlphaBounds 515 1200) 160 128 32 = 0 := Landau.CertificateCell515Replay.tailRows129To160
  exact (congrArg List.sum (congrArg₂ List.cons h0 (congrArg₂ List.cons h32 (congrArg₂ List.cons h64 (congrArg₂ List.cons h96 (congrArg₂ List.cons h128 (rfl))))))).trans rfl

set_option maxRecDepth 10000 in
private theorem data : recursiveCellData 1200 300 160 515 = ⟨575242208557, 421552974008, 863416715404⟩ := by
  dsimp only [recursiveCellData]
  have hcut : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 515) ∨ 1200 ≤ 515 + 1) := by decide
  have hwidth : 4 * 1200 + 5 * 515 - 3 ≠ 0 := by decide
  rewrite [ite_eq_right hcut, ite_eq_right hwidth, tripleTotal, tailTotal]
  decide +kernel

theorem evaluated : Landau.recursiveCertificateDataRange 1200 300 160 515 1 = ⟨575242208557, 421552974008, 863416715404, 1⟩ := by
  rewrite [oneCell 515, data]
  rfl

end Landau.CertificateCell515Replay

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell515 : Landau.recursiveCertificateDataRange 1200 300 160 515 1 = ⟨575242208557, 421552974008, 863416715404, 1⟩ := Landau.CertificateCell515Replay.evaluated

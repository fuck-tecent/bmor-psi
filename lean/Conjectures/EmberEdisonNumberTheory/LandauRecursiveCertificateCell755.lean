import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell755.Support
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell755.TailRows1To32
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell755.TailRows33To64
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell755.TailRows65To96
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell755.TailRows97To128
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell755.TailRows129To160
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell755.TripleRows1To52
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell755.TripleRows53To96
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell755.TripleRows97To134
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell755.TripleRows135To164
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell755.TripleRows165To192
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell755.TripleRows193To218
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell755.TripleRows219To244
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell755.TripleRows245To270
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell755.TripleRows271To299

namespace Landau.CertificateCell755Replay

set_option maxRecDepth 10000 in
private theorem tripleTotal : weightedTripleLower 1200 300 755 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 755 - 3) (72 * 1200 * 300)) = 2887548522007 := by
  let lengths : List Nat := [52, 44, 38, 30, 28, 26, 26, 26, 29]
  rewrite [weightedTripleLower_eq_chunks 1200 300 755 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 755 - 3) (72 * 1200 * 300)) lengths (by decide)]
  change ([weightedTripleChunk 1200 300 755 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 755 - 3) (72 * 1200 * 300)) 0 52,
    weightedTripleChunk 1200 300 755 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 755 - 3) (72 * 1200 * 300)) 52 44,
    weightedTripleChunk 1200 300 755 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 755 - 3) (72 * 1200 * 300)) 96 38,
    weightedTripleChunk 1200 300 755 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 755 - 3) (72 * 1200 * 300)) 134 30,
    weightedTripleChunk 1200 300 755 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 755 - 3) (72 * 1200 * 300)) 164 28,
    weightedTripleChunk 1200 300 755 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 755 - 3) (72 * 1200 * 300)) 192 26,
    weightedTripleChunk 1200 300 755 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 755 - 3) (72 * 1200 * 300)) 218 26,
    weightedTripleChunk 1200 300 755 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 755 - 3) (72 * 1200 * 300)) 244 26,
    weightedTripleChunk 1200 300 755 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 755 - 3) (72 * 1200 * 300)) 270 29] : List Nat).sum = _
  have h0 : weightedTripleChunk 1200 300 755 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 755 - 3) (72 * 1200 * 300)) 0 52 = 77548013697 := Landau.CertificateCell755Replay.tripleRows1To52
  have h52 : weightedTripleChunk 1200 300 755 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 755 - 3) (72 * 1200 * 300)) 52 44 = 246653772065 := Landau.CertificateCell755Replay.tripleRows53To96
  have h96 : weightedTripleChunk 1200 300 755 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 755 - 3) (72 * 1200 * 300)) 96 38 = 332765449505 := Landau.CertificateCell755Replay.tripleRows97To134
  have h134 : weightedTripleChunk 1200 300 755 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 755 - 3) (72 * 1200 * 300)) 134 30 = 331110217778 := Landau.CertificateCell755Replay.tripleRows135To164
  have h164 : weightedTripleChunk 1200 300 755 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 755 - 3) (72 * 1200 * 300)) 164 28 = 346881025948 := Landau.CertificateCell755Replay.tripleRows165To192
  have h192 : weightedTripleChunk 1200 300 755 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 755 - 3) (72 * 1200 * 300)) 192 26 = 340005251315 := Landau.CertificateCell755Replay.tripleRows193To218
  have h218 : weightedTripleChunk 1200 300 755 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 755 - 3) (72 * 1200 * 300)) 218 26 = 368909008570 := Landau.CertificateCell755Replay.tripleRows219To244
  have h244 : weightedTripleChunk 1200 300 755 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 755 - 3) (72 * 1200 * 300)) 244 26 = 394890109649 := Landau.CertificateCell755Replay.tripleRows245To270
  have h270 : weightedTripleChunk 1200 300 755 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 755 - 3) (72 * 1200 * 300)) 270 29 = 448785673480 := Landau.CertificateCell755Replay.tripleRows271To299
  exact (congrArg List.sum (congrArg₂ List.cons h0 (congrArg₂ List.cons h52 (congrArg₂ List.cons h96 (congrArg₂ List.cons h134 (congrArg₂ List.cons h164 (congrArg₂ List.cons h192 (congrArg₂ List.cons h218 (congrArg₂ List.cons h244 (congrArg₂ List.cons h270 (rfl))))))))))).trans rfl

set_option maxRecDepth 10000 in
private theorem tailTotal : recursiveTailLower (recursiveAlphaBounds 755 1200) 160 = 435892828836 := by
  let lengths : List Nat := [32, 32, 32, 32, 32]
  rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 755 1200) 160 lengths (by decide)]
  have h : 0 < (recursiveAlphaBounds 755 1200).gammaMin ∧
      (recursiveAlphaBounds 755 1200).tauMax < (recursiveAlphaBounds 755 1200).aMin := by decide
  rewrite [ite_eq_left h]
  change ([recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 0 32,
    recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 32 32,
    recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 64 32,
    recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 96 32,
    recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 128 32] : List Nat).sum = _
  have h0 : recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 0 32 = 335396833724 := Landau.CertificateCell755Replay.tailRows1To32
  have h32 : recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 32 32 = 100495995112 := Landau.CertificateCell755Replay.tailRows33To64
  have h64 : recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 64 32 = 0 := Landau.CertificateCell755Replay.tailRows65To96
  have h96 : recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 96 32 = 0 := Landau.CertificateCell755Replay.tailRows97To128
  have h128 : recursiveTailChunk (recursiveAlphaBounds 755 1200) 160 128 32 = 0 := Landau.CertificateCell755Replay.tailRows129To160
  exact (congrArg List.sum (congrArg₂ List.cons h0 (congrArg₂ List.cons h32 (congrArg₂ List.cons h64 (congrArg₂ List.cons h96 (congrArg₂ List.cons h128 (rfl))))))).trans rfl

set_option maxRecDepth 10000 in
private theorem data : recursiveCellData 1200 300 160 755 = ⟨0, 435892828836, 3520202382209⟩ := by
  dsimp only [recursiveCellData]
  have hcut : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 755) ∨ 1200 ≤ 755 + 1) := by decide
  have hwidth : 4 * 1200 + 5 * 755 - 3 ≠ 0 := by decide
  rewrite [ite_eq_right hcut, ite_eq_right hwidth, tripleTotal, tailTotal]
  decide +kernel

theorem evaluated : Landau.recursiveCertificateDataRange 1200 300 160 755 1 = ⟨0, 435892828836, 3520202382209, 0⟩ := by
  rewrite [oneCell 755, data]
  rfl

end Landau.CertificateCell755Replay

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell755 : Landau.recursiveCertificateDataRange 1200 300 160 755 1 = ⟨0, 435892828836, 3520202382209, 0⟩ := Landau.CertificateCell755Replay.evaluated

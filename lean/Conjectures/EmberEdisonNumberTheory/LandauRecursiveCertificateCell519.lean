import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell519.Support
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell519.TailRows1To32
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell519.TailRows33To64
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell519.TailRows65To96
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell519.TailRows97To128
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell519.TailRows129To160
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell519.TripleRows1To52
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell519.TripleRows53To96
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell519.TripleRows97To134
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell519.TripleRows135To164
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell519.TripleRows165To192
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell519.TripleRows193To218
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell519.TripleRows219To244
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell519.TripleRows245To270
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell519.TripleRows271To299

namespace Landau.CertificateCell519Replay

set_option maxRecDepth 10000 in
private theorem tripleTotal : weightedTripleLower 1200 300 519 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 519 - 3) (72 * 1200 * 300)) = 733643925735 := by
  let lengths : List Nat := [52, 44, 38, 30, 28, 26, 26, 26, 29]
  rewrite [weightedTripleLower_eq_chunks 1200 300 519 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 519 - 3) (72 * 1200 * 300)) lengths (by decide)]
  change ([weightedTripleChunk 1200 300 519 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 519 - 3) (72 * 1200 * 300)) 0 52,
    weightedTripleChunk 1200 300 519 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 519 - 3) (72 * 1200 * 300)) 52 44,
    weightedTripleChunk 1200 300 519 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 519 - 3) (72 * 1200 * 300)) 96 38,
    weightedTripleChunk 1200 300 519 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 519 - 3) (72 * 1200 * 300)) 134 30,
    weightedTripleChunk 1200 300 519 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 519 - 3) (72 * 1200 * 300)) 164 28,
    weightedTripleChunk 1200 300 519 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 519 - 3) (72 * 1200 * 300)) 192 26,
    weightedTripleChunk 1200 300 519 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 519 - 3) (72 * 1200 * 300)) 218 26,
    weightedTripleChunk 1200 300 519 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 519 - 3) (72 * 1200 * 300)) 244 26,
    weightedTripleChunk 1200 300 519 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 519 - 3) (72 * 1200 * 300)) 270 29] : List Nat).sum = _
  have h0 : weightedTripleChunk 1200 300 519 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 519 - 3) (72 * 1200 * 300)) 0 52 = 12905926266 := Landau.CertificateCell519Replay.tripleRows1To52
  have h52 : weightedTripleChunk 1200 300 519 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 519 - 3) (72 * 1200 * 300)) 52 44 = 49928792792 := Landau.CertificateCell519Replay.tripleRows53To96
  have h96 : weightedTripleChunk 1200 300 519 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 519 - 3) (72 * 1200 * 300)) 96 38 = 71292057752 := Landau.CertificateCell519Replay.tripleRows97To134
  have h134 : weightedTripleChunk 1200 300 519 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 519 - 3) (72 * 1200 * 300)) 134 30 = 73169846898 := Landau.CertificateCell519Replay.tripleRows135To164
  have h164 : weightedTripleChunk 1200 300 519 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 519 - 3) (72 * 1200 * 300)) 164 28 = 86179367978 := Landau.CertificateCell519Replay.tripleRows165To192
  have h192 : weightedTripleChunk 1200 300 519 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 519 - 3) (72 * 1200 * 300)) 192 26 = 92902347938 := Landau.CertificateCell519Replay.tripleRows193To218
  have h218 : weightedTripleChunk 1200 300 519 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 519 - 3) (72 * 1200 * 300)) 218 26 = 103349151714 := Landau.CertificateCell519Replay.tripleRows219To244
  have h244 : weightedTripleChunk 1200 300 519 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 519 - 3) (72 * 1200 * 300)) 244 26 = 111628740386 := Landau.CertificateCell519Replay.tripleRows245To270
  have h270 : weightedTripleChunk 1200 300 519 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 519 - 3) (72 * 1200 * 300)) 270 29 = 132287694011 := Landau.CertificateCell519Replay.tripleRows271To299
  exact (congrArg List.sum (congrArg₂ List.cons h0 (congrArg₂ List.cons h52 (congrArg₂ List.cons h96 (congrArg₂ List.cons h134 (congrArg₂ List.cons h164 (congrArg₂ List.cons h192 (congrArg₂ List.cons h218 (congrArg₂ List.cons h244 (congrArg₂ List.cons h270 (rfl))))))))))).trans rfl

set_option maxRecDepth 10000 in
private theorem tailTotal : recursiveTailLower (recursiveAlphaBounds 519 1200) 160 = 423286049169 := by
  let lengths : List Nat := [32, 32, 32, 32, 32]
  rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 519 1200) 160 lengths (by decide)]
  have h : 0 < (recursiveAlphaBounds 519 1200).gammaMin ∧
      (recursiveAlphaBounds 519 1200).tauMax < (recursiveAlphaBounds 519 1200).aMin := by decide
  rewrite [ite_eq_left h]
  change ([recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 0 32,
    recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 32 32,
    recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 64 32,
    recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 96 32,
    recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 128 32] : List Nat).sum = _
  have h0 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 0 32 = 258183923394 := Landau.CertificateCell519Replay.tailRows1To32
  have h32 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 32 32 = 139966597587 := Landau.CertificateCell519Replay.tailRows33To64
  have h64 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 64 32 = 25135528188 := Landau.CertificateCell519Replay.tailRows65To96
  have h96 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 96 32 = 0 := Landau.CertificateCell519Replay.tailRows97To128
  have h128 : recursiveTailChunk (recursiveAlphaBounds 519 1200) 160 128 32 = 0 := Landau.CertificateCell519Replay.tailRows129To160
  exact (congrArg List.sum (congrArg₂ List.cons h0 (congrArg₂ List.cons h32 (congrArg₂ List.cons h64 (congrArg₂ List.cons h96 (congrArg₂ List.cons h128 (rfl))))))).trans rfl

set_option maxRecDepth 10000 in
private theorem data : recursiveCellData 1200 300 160 519 = ⟨570138734828, 423286049169, 882359663180⟩ := by
  dsimp only [recursiveCellData]
  have hcut : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 519) ∨ 1200 ≤ 519 + 1) := by decide
  have hwidth : 4 * 1200 + 5 * 519 - 3 ≠ 0 := by decide
  rewrite [ite_eq_right hcut, ite_eq_right hwidth, tripleTotal, tailTotal]
  decide +kernel

theorem evaluated : Landau.recursiveCertificateDataRange 1200 300 160 519 1 = ⟨570138734828, 423286049169, 882359663180, 1⟩ := by
  rewrite [oneCell 519, data]
  rfl

end Landau.CertificateCell519Replay

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell519 : Landau.recursiveCertificateDataRange 1200 300 160 519 1 = ⟨570138734828, 423286049169, 882359663180, 1⟩ := Landau.CertificateCell519Replay.evaluated

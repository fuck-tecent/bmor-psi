import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell757.Support
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell757.TailRows1To32
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell757.TailRows33To64
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell757.TailRows65To96
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell757.TailRows97To128
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell757.TailRows129To160
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell757.TripleRows1To52
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell757.TripleRows53To96
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell757.TripleRows97To134
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell757.TripleRows135To164
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell757.TripleRows165To192
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell757.TripleRows193To218
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell757.TripleRows219To244
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell757.TripleRows245To270
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell757.TripleRows271To299

namespace Landau.CertificateCell757Replay

set_option maxRecDepth 10000 in
private theorem tripleTotal : weightedTripleLower 1200 300 757 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 757 - 3) (72 * 1200 * 300)) = 2925647843912 := by
  let lengths : List Nat := [52, 44, 38, 30, 28, 26, 26, 26, 29]
  rewrite [weightedTripleLower_eq_chunks 1200 300 757 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 757 - 3) (72 * 1200 * 300)) lengths (by decide)]
  change ([weightedTripleChunk 1200 300 757 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 757 - 3) (72 * 1200 * 300)) 0 52,
    weightedTripleChunk 1200 300 757 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 757 - 3) (72 * 1200 * 300)) 52 44,
    weightedTripleChunk 1200 300 757 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 757 - 3) (72 * 1200 * 300)) 96 38,
    weightedTripleChunk 1200 300 757 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 757 - 3) (72 * 1200 * 300)) 134 30,
    weightedTripleChunk 1200 300 757 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 757 - 3) (72 * 1200 * 300)) 164 28,
    weightedTripleChunk 1200 300 757 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 757 - 3) (72 * 1200 * 300)) 192 26,
    weightedTripleChunk 1200 300 757 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 757 - 3) (72 * 1200 * 300)) 218 26,
    weightedTripleChunk 1200 300 757 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 757 - 3) (72 * 1200 * 300)) 244 26,
    weightedTripleChunk 1200 300 757 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 757 - 3) (72 * 1200 * 300)) 270 29] : List Nat).sum = _
  have h0 : weightedTripleChunk 1200 300 757 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 757 - 3) (72 * 1200 * 300)) 0 52 = 78986976222 := Landau.CertificateCell757Replay.tripleRows1To52
  have h52 : weightedTripleChunk 1200 300 757 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 757 - 3) (72 * 1200 * 300)) 52 44 = 250716346502 := Landau.CertificateCell757Replay.tripleRows53To96
  have h96 : weightedTripleChunk 1200 300 757 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 757 - 3) (72 * 1200 * 300)) 96 38 = 337577835498 := Landau.CertificateCell757Replay.tripleRows97To134
  have h134 : weightedTripleChunk 1200 300 757 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 757 - 3) (72 * 1200 * 300)) 134 30 = 335412635980 := Landau.CertificateCell757Replay.tripleRows135To164
  have h164 : weightedTripleChunk 1200 300 757 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 757 - 3) (72 * 1200 * 300)) 164 28 = 351468064412 := Landau.CertificateCell757Replay.tripleRows165To192
  have h192 : weightedTripleChunk 1200 300 757 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 757 - 3) (72 * 1200 * 300)) 192 26 = 344379462001 := Landau.CertificateCell757Replay.tripleRows193To218
  have h218 : weightedTripleChunk 1200 300 757 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 757 - 3) (72 * 1200 * 300)) 218 26 = 373227279686 := Landau.CertificateCell757Replay.tripleRows219To244
  have h244 : weightedTripleChunk 1200 300 757 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 757 - 3) (72 * 1200 * 300)) 244 26 = 399499062999 := Landau.CertificateCell757Replay.tripleRows245To270
  have h270 : weightedTripleChunk 1200 300 757 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 757 - 3) (72 * 1200 * 300)) 270 29 = 454380180612 := Landau.CertificateCell757Replay.tripleRows271To299
  exact (congrArg List.sum (congrArg₂ List.cons h0 (congrArg₂ List.cons h52 (congrArg₂ List.cons h96 (congrArg₂ List.cons h134 (congrArg₂ List.cons h164 (congrArg₂ List.cons h192 (congrArg₂ List.cons h218 (congrArg₂ List.cons h244 (congrArg₂ List.cons h270 (rfl))))))))))).trans rfl

set_option maxRecDepth 10000 in
private theorem tailTotal : recursiveTailLower (recursiveAlphaBounds 757 1200) 160 = 435539132407 := by
  let lengths : List Nat := [32, 32, 32, 32, 32]
  rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 757 1200) 160 lengths (by decide)]
  have h : 0 < (recursiveAlphaBounds 757 1200).gammaMin ∧
      (recursiveAlphaBounds 757 1200).tauMax < (recursiveAlphaBounds 757 1200).aMin := by decide
  rewrite [ite_eq_left h]
  change ([recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 0 32,
    recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 32 32,
    recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 64 32,
    recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 96 32,
    recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 128 32] : List Nat).sum = _
  have h0 : recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 0 32 = 335747610892 := Landau.CertificateCell757Replay.tailRows1To32
  have h32 : recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 32 32 = 99791521515 := Landau.CertificateCell757Replay.tailRows33To64
  have h64 : recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 64 32 = 0 := Landau.CertificateCell757Replay.tailRows65To96
  have h96 : recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 96 32 = 0 := Landau.CertificateCell757Replay.tailRows97To128
  have h128 : recursiveTailChunk (recursiveAlphaBounds 757 1200) 160 128 32 = 0 := Landau.CertificateCell757Replay.tailRows129To160
  exact (congrArg List.sum (congrArg₂ List.cons h0 (congrArg₂ List.cons h32 (congrArg₂ List.cons h64 (congrArg₂ List.cons h96 (congrArg₂ List.cons h128 (rfl))))))).trans rfl

set_option maxRecDepth 10000 in
private theorem data : recursiveCellData 1200 300 160 757 = ⟨0, 435539132407, 3567055499691⟩ := by
  dsimp only [recursiveCellData]
  have hcut : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 757) ∨ 1200 ≤ 757 + 1) := by decide
  have hwidth : 4 * 1200 + 5 * 757 - 3 ≠ 0 := by decide
  rewrite [ite_eq_right hcut, ite_eq_right hwidth, tripleTotal, tailTotal]
  decide +kernel

theorem evaluated : Landau.recursiveCertificateDataRange 1200 300 160 757 1 = ⟨0, 435539132407, 3567055499691, 0⟩ := by
  rewrite [oneCell 757, data]
  rfl

end Landau.CertificateCell757Replay

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell757 : Landau.recursiveCertificateDataRange 1200 300 160 757 1 = ⟨0, 435539132407, 3567055499691, 0⟩ := Landau.CertificateCell757Replay.evaluated

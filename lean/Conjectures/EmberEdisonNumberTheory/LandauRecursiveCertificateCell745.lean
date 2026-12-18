import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell745.Support
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell745.TailRows1To32
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell745.TailRows33To64
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell745.TailRows65To96
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell745.TailRows97To128
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell745.TailRows129To160
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell745.TripleRows1To52
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell745.TripleRows53To96
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell745.TripleRows97To134
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell745.TripleRows135To164
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell745.TripleRows165To192
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell745.TripleRows193To218
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell745.TripleRows219To244
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell745.TripleRows245To270
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell745.TripleRows271To299

namespace Landau.CertificateCell745Replay

set_option maxRecDepth 10000 in
private theorem tripleTotal : weightedTripleLower 1200 300 745 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 745 - 3) (72 * 1200 * 300)) = 2707136420483 := by
  let lengths : List Nat := [52, 44, 38, 30, 28, 26, 26, 26, 29]
  rewrite [weightedTripleLower_eq_chunks 1200 300 745 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 745 - 3) (72 * 1200 * 300)) lengths (by decide)]
  change ([weightedTripleChunk 1200 300 745 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 745 - 3) (72 * 1200 * 300)) 0 52,
    weightedTripleChunk 1200 300 745 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 745 - 3) (72 * 1200 * 300)) 52 44,
    weightedTripleChunk 1200 300 745 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 745 - 3) (72 * 1200 * 300)) 96 38,
    weightedTripleChunk 1200 300 745 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 745 - 3) (72 * 1200 * 300)) 134 30,
    weightedTripleChunk 1200 300 745 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 745 - 3) (72 * 1200 * 300)) 164 28,
    weightedTripleChunk 1200 300 745 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 745 - 3) (72 * 1200 * 300)) 192 26,
    weightedTripleChunk 1200 300 745 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 745 - 3) (72 * 1200 * 300)) 218 26,
    weightedTripleChunk 1200 300 745 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 745 - 3) (72 * 1200 * 300)) 244 26,
    weightedTripleChunk 1200 300 745 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 745 - 3) (72 * 1200 * 300)) 270 29] : List Nat).sum = _
  have h0 : weightedTripleChunk 1200 300 745 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 745 - 3) (72 * 1200 * 300)) 0 52 = 70791352707 := Landau.CertificateCell745Replay.tripleRows1To52
  have h52 : weightedTripleChunk 1200 300 745 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 745 - 3) (72 * 1200 * 300)) 52 44 = 227442653432 := Landau.CertificateCell745Replay.tripleRows53To96
  have h96 : weightedTripleChunk 1200 300 745 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 745 - 3) (72 * 1200 * 300)) 96 38 = 310001176624 := Landau.CertificateCell745Replay.tripleRows97To134
  have h134 : weightedTripleChunk 1200 300 745 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 745 - 3) (72 * 1200 * 300)) 134 30 = 310555460976 := Landau.CertificateCell745Replay.tripleRows135To164
  have h164 : weightedTripleChunk 1200 300 745 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 745 - 3) (72 * 1200 * 300)) 164 28 = 324841579265 := Landau.CertificateCell745Replay.tripleRows165To192
  have h192 : weightedTripleChunk 1200 300 745 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 745 - 3) (72 * 1200 * 300)) 192 26 = 319184808549 := Landau.CertificateCell745Replay.tripleRows193To218
  have h218 : weightedTripleChunk 1200 300 745 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 745 - 3) (72 * 1200 * 300)) 218 26 = 348136514555 := Landau.CertificateCell745Replay.tripleRows219To244
  have h244 : weightedTripleChunk 1200 300 745 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 745 - 3) (72 * 1200 * 300)) 244 26 = 372783502667 := Landau.CertificateCell745Replay.tripleRows245To270
  have h270 : weightedTripleChunk 1200 300 745 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 745 - 3) (72 * 1200 * 300)) 270 29 = 423399371708 := Landau.CertificateCell745Replay.tripleRows271To299
  exact (congrArg List.sum (congrArg₂ List.cons h0 (congrArg₂ List.cons h52 (congrArg₂ List.cons h96 (congrArg₂ List.cons h134 (congrArg₂ List.cons h164 (congrArg₂ List.cons h192 (congrArg₂ List.cons h218 (congrArg₂ List.cons h244 (congrArg₂ List.cons h270 (rfl))))))))))).trans rfl

set_option maxRecDepth 10000 in
private theorem tailTotal : recursiveTailLower (recursiveAlphaBounds 745 1200) 160 = 438809824134 := by
  let lengths : List Nat := [32, 32, 32, 32, 32]
  rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 745 1200) 160 lengths (by decide)]
  have h : 0 < (recursiveAlphaBounds 745 1200).gammaMin ∧
      (recursiveAlphaBounds 745 1200).tauMax < (recursiveAlphaBounds 745 1200).aMin := by decide
  rewrite [ite_eq_left h]
  change ([recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 0 32,
    recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 32 32,
    recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 64 32,
    recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 96 32,
    recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 128 32] : List Nat).sum = _
  have h0 : recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 0 32 = 334370290881 := Landau.CertificateCell745Replay.tailRows1To32
  have h32 : recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 32 32 = 104439533253 := Landau.CertificateCell745Replay.tailRows33To64
  have h64 : recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 64 32 = 0 := Landau.CertificateCell745Replay.tailRows65To96
  have h96 : recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 96 32 = 0 := Landau.CertificateCell745Replay.tailRows97To128
  have h128 : recursiveTailChunk (recursiveAlphaBounds 745 1200) 160 128 32 = 0 := Landau.CertificateCell745Replay.tailRows129To160
  exact (congrArg List.sum (congrArg₂ List.cons h0 (congrArg₂ List.cons h32 (congrArg₂ List.cons h64 (congrArg₂ List.cons h96 (congrArg₂ List.cons h128 (rfl))))))).trans rfl

set_option maxRecDepth 10000 in
private theorem data : recursiveCellData 1200 300 160 745 = ⟨0, 438809824134, 3298382534537⟩ := by
  dsimp only [recursiveCellData]
  have hcut : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 745) ∨ 1200 ≤ 745 + 1) := by decide
  have hwidth : 4 * 1200 + 5 * 745 - 3 ≠ 0 := by decide
  rewrite [ite_eq_right hcut, ite_eq_right hwidth, tripleTotal, tailTotal]
  decide +kernel

theorem evaluated : Landau.recursiveCertificateDataRange 1200 300 160 745 1 = ⟨0, 438809824134, 3298382534537, 0⟩ := by
  rewrite [oneCell 745, data]
  rfl

end Landau.CertificateCell745Replay

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell745 : Landau.recursiveCertificateDataRange 1200 300 160 745 1 = ⟨0, 438809824134, 3298382534537, 0⟩ := Landau.CertificateCell745Replay.evaluated

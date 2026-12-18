import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.Support
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.TailRows1To32
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.TailRows33To64
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.TailRows65To96
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.TailRows97To128
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.TailRows129To160
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.TripleRows1To52
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.TripleRows53To96
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.TripleRows97To134
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.TripleRows135To164
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.TripleRows165To192
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.TripleRows193To218
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.TripleRows219To244
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.TripleRows245To270
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736.TripleRows271To299

namespace Landau.CertificateCell736Replay

set_option maxRecDepth 10000 in
private theorem tripleTotal : weightedTripleLower 1200 300 736 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 736 - 3) (72 * 1200 * 300)) = 2556326834956 := by
  let lengths : List Nat := [52, 44, 38, 30, 28, 26, 26, 26, 29]
  rewrite [weightedTripleLower_eq_chunks 1200 300 736 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 736 - 3) (72 * 1200 * 300)) lengths (by decide)]
  change ([weightedTripleChunk 1200 300 736 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 736 - 3) (72 * 1200 * 300)) 0 52,
    weightedTripleChunk 1200 300 736 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 736 - 3) (72 * 1200 * 300)) 52 44,
    weightedTripleChunk 1200 300 736 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 736 - 3) (72 * 1200 * 300)) 96 38,
    weightedTripleChunk 1200 300 736 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 736 - 3) (72 * 1200 * 300)) 134 30,
    weightedTripleChunk 1200 300 736 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 736 - 3) (72 * 1200 * 300)) 164 28,
    weightedTripleChunk 1200 300 736 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 736 - 3) (72 * 1200 * 300)) 192 26,
    weightedTripleChunk 1200 300 736 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 736 - 3) (72 * 1200 * 300)) 218 26,
    weightedTripleChunk 1200 300 736 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 736 - 3) (72 * 1200 * 300)) 244 26,
    weightedTripleChunk 1200 300 736 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 736 - 3) (72 * 1200 * 300)) 270 29] : List Nat).sum = _
  have h0 : weightedTripleChunk 1200 300 736 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 736 - 3) (72 * 1200 * 300)) 0 52 = 65287324897 := Landau.CertificateCell736Replay.tripleRows1To52
  have h52 : weightedTripleChunk 1200 300 736 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 736 - 3) (72 * 1200 * 300)) 52 44 = 211624436092 := Landau.CertificateCell736Replay.tripleRows53To96
  have h96 : weightedTripleChunk 1200 300 736 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 736 - 3) (72 * 1200 * 300)) 96 38 = 291260754097 := Landau.CertificateCell736Replay.tripleRows97To134
  have h134 : weightedTripleChunk 1200 300 736 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 736 - 3) (72 * 1200 * 300)) 134 30 = 293313569599 := Landau.CertificateCell736Replay.tripleRows135To164
  have h164 : weightedTripleChunk 1200 300 736 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 736 - 3) (72 * 1200 * 300)) 164 28 = 306216622765 := Landau.CertificateCell736Replay.tripleRows165To192
  have h192 : weightedTripleChunk 1200 300 736 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 736 - 3) (72 * 1200 * 300)) 192 26 = 301985021448 := Landau.CertificateCell736Replay.tripleRows193To218
  have h218 : weightedTripleChunk 1200 300 736 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 736 - 3) (72 * 1200 * 300)) 218 26 = 330784974027 := Landau.CertificateCell736Replay.tripleRows219To244
  have h244 : weightedTripleChunk 1200 300 736 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 736 - 3) (72 * 1200 * 300)) 244 26 = 354123964631 := Landau.CertificateCell736Replay.tripleRows245To270
  have h270 : weightedTripleChunk 1200 300 736 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 736 - 3) (72 * 1200 * 300)) 270 29 = 401730167400 := Landau.CertificateCell736Replay.tripleRows271To299
  exact (congrArg List.sum (congrArg₂ List.cons h0 (congrArg₂ List.cons h52 (congrArg₂ List.cons h96 (congrArg₂ List.cons h134 (congrArg₂ List.cons h164 (congrArg₂ List.cons h192 (congrArg₂ List.cons h218 (congrArg₂ List.cons h244 (congrArg₂ List.cons h270 (rfl))))))))))).trans rfl

set_option maxRecDepth 10000 in
private theorem tailTotal : recursiveTailLower (recursiveAlphaBounds 736 1200) 160 = 441986348898 := by
  let lengths : List Nat := [32, 32, 32, 32, 32]
  rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 736 1200) 160 lengths (by decide)]
  have h : 0 < (recursiveAlphaBounds 736 1200).gammaMin ∧
      (recursiveAlphaBounds 736 1200).tauMax < (recursiveAlphaBounds 736 1200).aMin := by decide
  rewrite [ite_eq_left h]
  change ([recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 0 32,
    recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 32 32,
    recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 64 32,
    recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 96 32,
    recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 128 32] : List Nat).sum = _
  have h0 : recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 0 32 = 333363123417 := Landau.CertificateCell736Replay.tailRows1To32
  have h32 : recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 32 32 = 108623225481 := Landau.CertificateCell736Replay.tailRows33To64
  have h64 : recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 64 32 = 0 := Landau.CertificateCell736Replay.tailRows65To96
  have h96 : recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 96 32 = 0 := Landau.CertificateCell736Replay.tailRows97To128
  have h128 : recursiveTailChunk (recursiveAlphaBounds 736 1200) 160 128 32 = 0 := Landau.CertificateCell736Replay.tailRows129To160
  exact (congrArg List.sum (congrArg₂ List.cons h0 (congrArg₂ List.cons h32 (congrArg₂ List.cons h64 (congrArg₂ List.cons h96 (congrArg₂ List.cons h128 (rfl))))))).trans rfl

set_option maxRecDepth 10000 in
private theorem data : recursiveCellData 1200 300 160 736 = ⟨0, 441986348898, 3113038012344⟩ := by
  dsimp only [recursiveCellData]
  have hcut : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 736) ∨ 1200 ≤ 736 + 1) := by decide
  have hwidth : 4 * 1200 + 5 * 736 - 3 ≠ 0 := by decide
  rewrite [ite_eq_right hcut, ite_eq_right hwidth, tripleTotal, tailTotal]
  decide +kernel

theorem evaluated : Landau.recursiveCertificateDataRange 1200 300 160 736 1 = ⟨0, 441986348898, 3113038012344, 0⟩ := by
  rewrite [oneCell 736, data]
  rfl

end Landau.CertificateCell736Replay

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell736 : Landau.recursiveCertificateDataRange 1200 300 160 736 1 = ⟨0, 441986348898, 3113038012344, 0⟩ := Landau.CertificateCell736Replay.evaluated

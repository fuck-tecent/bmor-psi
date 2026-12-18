import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell512.Support
import Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154
import Conjectures.EmberEdisonNumberTheory.Landau512TailR1to160
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell512.TripleRows155To164
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell512.TripleRows165To192
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell512.TripleRows193To218
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell512.TripleRows219To244
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell512.TripleRows245To270
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell512.TripleRows271To299

namespace Landau.CertificateCell512Replay

set_option maxRecDepth 10000 in
private theorem tripleTotal : weightedTripleLower 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) = 706452221830 := by
  let lengths : List Nat := [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 10, 10, 28, 26, 26, 26, 29]
  rewrite [weightedTripleLower_eq_chunks 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) lengths (by decide)]
  change ([weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 0 12,
    weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 12 12,
    weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 24 12,
    weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 36 12,
    weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 48 12,
    weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 60 12,
    weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 72 12,
    weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 84 12,
    weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 96 12,
    weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 108 12,
    weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 120 12,
    weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 132 12,
    weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 144 10,
    weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 154 10,
    weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 164 28,
    weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 192 26,
    weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 218 26,
    weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 244 26,
    weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 270 29] : List Nat).sum = _
  have h0 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 0 12 = 179262703 := (tripleShared 0 12).trans Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.1
  have h12 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 12 12 = 1203724034 := (tripleShared 12 12).trans Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.2.1
  have h24 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 24 12 = 3103641674 := (tripleShared 24 12).trans Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.2.2.1
  have h36 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 36 12 = 5472469964 := (tripleShared 36 12).trans Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.2.2.2.1
  have h48 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 48 12 = 8146540040 := (tripleShared 48 12).trans Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.2.2.2.2.1
  have h60 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 60 12 = 11013430450 := (tripleShared 60 12).trans Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.2.2.2.2.2.1
  have h72 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 72 12 = 13978736320 := (tripleShared 72 12).trans Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.2.2.2.2.2.2.1
  have h84 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 84 12 = 16933623171 := (tripleShared 84 12).trans Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.2.2.2.2.2.2.2.1
  have h96 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 96 12 = 19483457396 := (tripleShared 96 12).trans Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.2.2.2.2.2.2.2.2.1
  have h108 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 108 12 = 21440661262 := (tripleShared 108 12).trans Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.2.2.2.2.2.2.2.2.2.1
  have h120 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 120 12 = 22789089236 := (tripleShared 120 12).trans Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.2.2.2.2.2.2.2.2.2.2.1
  have h132 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 132 12 = 25181640191 := (tripleShared 132 12).trans Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.2.2.2.2.2.2.2.2.2.2.2.1
  have h144 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 144 10 = 23619920505 := (tripleShared 144 10).trans Conjectures.EmberEdisonNumberTheory.Landau512TripleR1to154.2.2.2.2.2.2.2.2.2.2.2.2
  have h154 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 154 10 = 25859056865 := Landau.CertificateCell512Replay.tripleRows155To164
  have h164 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 164 28 = 83165699683 := Landau.CertificateCell512Replay.tripleRows165To192
  have h192 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 192 26 = 89627337917 := Landau.CertificateCell512Replay.tripleRows193To218
  have h218 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 218 26 = 99717881719 := Landau.CertificateCell512Replay.tripleRows219To244
  have h244 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 244 26 = 107860487584 := Landau.CertificateCell512Replay.tripleRows245To270
  have h270 : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) 270 29 = 127675561116 := Landau.CertificateCell512Replay.tripleRows271To299
  exact (congrArg List.sum (congrArg₂ List.cons h0 (congrArg₂ List.cons h12 (congrArg₂ List.cons h24 (congrArg₂ List.cons h36 (congrArg₂ List.cons h48 (congrArg₂ List.cons h60 (congrArg₂ List.cons h72 (congrArg₂ List.cons h84 (congrArg₂ List.cons h96 (congrArg₂ List.cons h108 (congrArg₂ List.cons h120 (congrArg₂ List.cons h132 (congrArg₂ List.cons h144 (congrArg₂ List.cons h154 (congrArg₂ List.cons h164 (congrArg₂ List.cons h192 (congrArg₂ List.cons h218 (congrArg₂ List.cons h244 (congrArg₂ List.cons h270 (rfl))))))))))))))))))))).trans rfl

set_option maxRecDepth 10000 in
private theorem tailTotal : recursiveTailLower (recursiveAlphaBounds 512 1200) 160 = 420400672174 := by
  let lengths : List Nat := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
  rewrite [recursiveTailLower_eq_chunks (recursiveAlphaBounds 512 1200) 160 lengths (by decide)]
  have h : 0 < (recursiveAlphaBounds 512 1200).gammaMin ∧
      (recursiveAlphaBounds 512 1200).tauMax < (recursiveAlphaBounds 512 1200).aMin := by decide
  rewrite [ite_eq_left h]
  change ([recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 0 8,
    recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 8 8,
    recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 16 8,
    recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 24 8,
    recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 32 8,
    recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 40 8,
    recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 48 8,
    recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 56 8,
    recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 64 8,
    recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 72 8,
    recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 80 8,
    recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 88 8,
    recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 96 8,
    recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 104 8,
    recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 112 8,
    recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 120 8,
    recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 128 8,
    recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 136 8,
    recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 144 8,
    recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 152 8] : List Nat).sum = _
  have h0 : recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 0 8 = 74327192111 := (tailFast 0 8).trans Conjectures.EmberEdisonNumberTheory.Landau512TailR1to160.1
  have h8 : recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 8 8 = 67132695574 := (tailFast 8 8).trans Conjectures.EmberEdisonNumberTheory.Landau512TailR1to160.2.1
  have h16 : recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 16 8 = 59887940086 := (tailFast 16 8).trans Conjectures.EmberEdisonNumberTheory.Landau512TailR1to160.2.2.1
  have h24 : recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 24 8 = 52885468674 := (tailFast 24 8).trans Conjectures.EmberEdisonNumberTheory.Landau512TailR1to160.2.2.2.1
  have h32 : recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 32 8 = 45673675474 := (tailFast 32 8).trans Conjectures.EmberEdisonNumberTheory.Landau512TailR1to160.2.2.2.2.1
  have h40 : recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 40 8 = 38488364566 := (tailFast 40 8).trans Conjectures.EmberEdisonNumberTheory.Landau512TailR1to160.2.2.2.2.2.1
  have h48 : recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 48 8 = 31251113451 := (tailFast 48 8).trans Conjectures.EmberEdisonNumberTheory.Landau512TailR1to160.2.2.2.2.2.2.1
  have h56 : recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 56 8 = 23907787360 := (tailFast 56 8).trans Conjectures.EmberEdisonNumberTheory.Landau512TailR1to160.2.2.2.2.2.2.2.1
  have h64 : recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 64 8 = 16501770146 := (tailFast 64 8).trans Conjectures.EmberEdisonNumberTheory.Landau512TailR1to160.2.2.2.2.2.2.2.2.1
  have h72 : recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 72 8 = 8818839948 := (tailFast 72 8).trans Conjectures.EmberEdisonNumberTheory.Landau512TailR1to160.2.2.2.2.2.2.2.2.2.1
  have h80 : recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 80 8 = 1525824784 := (tailFast 80 8).trans Conjectures.EmberEdisonNumberTheory.Landau512TailR1to160.2.2.2.2.2.2.2.2.2.2.1
  have h88 : recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 88 8 = 0 := (tailFast 88 8).trans Conjectures.EmberEdisonNumberTheory.Landau512TailR1to160.2.2.2.2.2.2.2.2.2.2.2.1
  have h96 : recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 96 8 = 0 := (tailFast 96 8).trans Conjectures.EmberEdisonNumberTheory.Landau512TailR1to160.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h104 : recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 104 8 = 0 := (tailFast 104 8).trans Conjectures.EmberEdisonNumberTheory.Landau512TailR1to160.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h112 : recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 112 8 = 0 := (tailFast 112 8).trans Conjectures.EmberEdisonNumberTheory.Landau512TailR1to160.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h120 : recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 120 8 = 0 := (tailFast 120 8).trans Conjectures.EmberEdisonNumberTheory.Landau512TailR1to160.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h128 : recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 128 8 = 0 := (tailFast 128 8).trans Conjectures.EmberEdisonNumberTheory.Landau512TailR1to160.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h136 : recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 136 8 = 0 := (tailFast 136 8).trans Conjectures.EmberEdisonNumberTheory.Landau512TailR1to160.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h144 : recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 144 8 = 0 := (tailFast 144 8).trans Conjectures.EmberEdisonNumberTheory.Landau512TailR1to160.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h152 : recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 152 8 = 0 := (tailFast 152 8).trans Conjectures.EmberEdisonNumberTheory.Landau512TailR1to160.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact (congrArg List.sum (congrArg₂ List.cons h0 (congrArg₂ List.cons h8 (congrArg₂ List.cons h16 (congrArg₂ List.cons h24 (congrArg₂ List.cons h32 (congrArg₂ List.cons h40 (congrArg₂ List.cons h48 (congrArg₂ List.cons h56 (congrArg₂ List.cons h64 (congrArg₂ List.cons h72 (congrArg₂ List.cons h80 (congrArg₂ List.cons h88 (congrArg₂ List.cons h96 (congrArg₂ List.cons h104 (congrArg₂ List.cons h112 (congrArg₂ List.cons h120 (congrArg₂ List.cons h128 (congrArg₂ List.cons h136 (congrArg₂ List.cons h144 (congrArg₂ List.cons h152 (rfl)))))))))))))))))))))).trans rfl

set_option maxRecDepth 10000 in
private theorem data : recursiveCellData 1200 300 160 512 = ⟨578975455677, 420400672174, 849312560022⟩ := by
  dsimp only [recursiveCellData]
  have hcut : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 512) ∨ 1200 ≤ 512 + 1) := by decide
  have hwidth : 4 * 1200 + 5 * 512 - 3 ≠ 0 := by decide
  rewrite [ite_eq_right hcut, ite_eq_right hwidth, tripleTotal, tailTotal]
  decide +kernel

theorem evaluated : Landau.recursiveCertificateDataRange 1200 300 160 512 1 = ⟨578975455677, 420400672174, 849312560022, 1⟩ := by
  rewrite [oneCell 512, data]
  rfl

end Landau.CertificateCell512Replay

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell512 : Landau.recursiveCertificateDataRange 1200 300 160 512 1 = ⟨578975455677, 420400672174, 849312560022, 1⟩ := Landau.CertificateCell512Replay.evaluated

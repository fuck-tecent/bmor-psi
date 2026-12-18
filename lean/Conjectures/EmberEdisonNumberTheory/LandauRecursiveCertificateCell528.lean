import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.Landau528TripleR1to48
import Conjectures.EmberEdisonNumberTheory.Landau528TripleR49to96
import Conjectures.EmberEdisonNumberTheory.Landau528TripleR97to144
import Conjectures.EmberEdisonNumberTheory.Landau528TripleR145to192
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell528.Rows193to240
import Conjectures.EmberEdisonNumberTheory.Landau528TripleR241to252
import Conjectures.EmberEdisonNumberTheory.Landau528TripleR253to276
import Conjectures.EmberEdisonNumberTheory.Landau528TripleR277to299
import Conjectures.EmberEdisonNumberTheory.Landau528TailR1to80
import Conjectures.EmberEdisonNumberTheory.Landau528TailR81to160

private theorem consEq {a b : Nat} {xs ys : List Nat} (h : a = b) (t : xs = ys) :
    a :: xs = b :: ys := by
  rw [h, t]

private theorem oneCell (start : Nat) :
    Landau.recursiveCertificateDataRange 1200 300 160 start 1 =
      (let data := Landau.recursiveCellData 1200 300 160 start
       { savingSum := 0 + data.saving, tailSum := 0 + data.tail,
          a3Sum := 0 + data.a3, positive := 0 + if 0 < data.saving then 1 else 0 }) := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem tripleEq : Landau.weightedTripleLower 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) = 769804169563 := by
  let lengths : List Nat := [48, 48, 48, 48, 48, 12, 24, 23]
  have chunks : Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0 = [Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 0 48, Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 48 48, Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 96 48, Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 144 48, Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 192 48, Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 240 12, Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 252 24, Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 276 23] := rfl
  have values : [Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 0 48, Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 48 48, Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 96 48, Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 144 48, Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 192 48, Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 240 12, Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 252 24, Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 276 23] = [10902766106, 55684754304, 99205780050, 143552183403, 188128214694, 52392406947, 109545236525, 110392827534] := (consEq Conjectures.EmberEdisonNumberTheory.Landau528TripleR1to48 (consEq Conjectures.EmberEdisonNumberTheory.Landau528TripleR49to96 (consEq Conjectures.EmberEdisonNumberTheory.Landau528TripleR97to144 (consEq Conjectures.EmberEdisonNumberTheory.Landau528TripleR145to192 (consEq Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell528.Rows193to240 (consEq Conjectures.EmberEdisonNumberTheory.Landau528TripleR241to252 (consEq Conjectures.EmberEdisonNumberTheory.Landau528TripleR253to276 (consEq Conjectures.EmberEdisonNumberTheory.Landau528TripleR277to299 rfl))))))))
  have total : (Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0).sum = 769804169563 :=
    (congrArg List.sum (chunks.trans values)).trans (by rfl)
  refine (Landau.weightedTripleLower_eq_chunks 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) lengths (by decide)).trans ?_
  exact total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem tailEq : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 528 1200) 160 = 425688752482 := by
  have tailGuard : 0 < (Landau.recursiveAlphaBounds 528 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 528 1200).tauMax < (Landau.recursiveAlphaBounds 528 1200).aMin := by decide
  let lengths : List Nat := [80, 80]
  have chunks : Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 528 1200) 160) lengths 0 = [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 528 1200) 160 0 80, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 528 1200) 160 80 80] := rfl
  have values : [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 528 1200) 160 0 80, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 528 1200) 160 80 80] = [425141999098, 546753384] := (consEq Conjectures.EmberEdisonNumberTheory.Landau528TailR1to80 (consEq Conjectures.EmberEdisonNumberTheory.Landau528TailR81to160 rfl))
  have total : (Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 528 1200) 160) lengths 0).sum = 425688752482 :=
    (congrArg List.sum (chunks.trans values)).trans (by rfl)
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 528 1200) 160 lengths (by decide)).trans ?_
  exact (if_pos tailGuard).trans total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem cellEq : Landau.recursiveCellData 1200 300 160 528 = ⟨556516158113, 425688752482, 926331017373⟩ := by
  dsimp only [Landau.recursiveCellData]
  have active : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 528) ∨ 1200 ≤ 528 + 1) := by decide
  have width : 4 * 1200 + 5 * 528 - 3 ≠ 0 := by decide
  simp only [if_neg active, if_neg width, tripleEq, tailEq]
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell528 : Landau.recursiveCertificateDataRange 1200 300 160 528 1 = ⟨556516158113, 425688752482, 926331017373, 1⟩ := by
  rw [oneCell, cellEq] <;> decide +kernel

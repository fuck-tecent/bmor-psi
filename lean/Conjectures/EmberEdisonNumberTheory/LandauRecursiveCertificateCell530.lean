import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.Landau530TripleR1to64
import Conjectures.EmberEdisonNumberTheory.Landau530TripleR65to104
import Conjectures.EmberEdisonNumberTheory.Landau530TripleR105to144
import Conjectures.EmberEdisonNumberTheory.Landau530TripleR145to168
import Conjectures.EmberEdisonNumberTheory.Landau530TripleR169to192
import Conjectures.EmberEdisonNumberTheory.Landau530TripleR193to216
import Conjectures.EmberEdisonNumberTheory.Landau530TripleR217to240
import Conjectures.EmberEdisonNumberTheory.Landau530TripleR241to260
import Conjectures.EmberEdisonNumberTheory.Landau530TripleR261to280
import Conjectures.EmberEdisonNumberTheory.Landau530TripleR281to299
import Conjectures.EmberEdisonNumberTheory.Landau530TailR1to80
import Conjectures.EmberEdisonNumberTheory.Landau530TailR81to160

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
private theorem tripleEq : Landau.weightedTripleLower 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) = 778432199872 := by
  let lengths : List Nat := [64, 40, 40, 24, 24, 24, 24, 20, 20, 19]
  have chunks : Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0 = [Landau.weightedTripleChunk 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) 0 64, Landau.weightedTripleChunk 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) 64 40, Landau.weightedTripleChunk 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) 104 40, Landau.weightedTripleChunk 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) 144 24, Landau.weightedTripleChunk 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) 168 24, Landau.weightedTripleChunk 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) 192 24, Landau.weightedTripleChunk 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) 216 24, Landau.weightedTripleChunk 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) 240 20, Landau.weightedTripleChunk 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) 260 20, Landau.weightedTripleChunk 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) 280 19] := rfl
  have values : [Landau.weightedTripleChunk 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) 0 64, Landau.weightedTripleChunk 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) 64 40, Landau.weightedTripleChunk 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) 104 40, Landau.weightedTripleChunk 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) 144 24, Landau.weightedTripleChunk 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) 168 24, Landau.weightedTripleChunk 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) 192 24, Landau.weightedTripleChunk 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) 216 24, Landau.weightedTripleChunk 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) 240 20, Landau.weightedTripleChunk 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) 260 20, Landau.weightedTripleChunk 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) 280 19] = [24011491088, 57854631150, 86220063650, 66013707536, 79135292897, 90301421902, 99824469839, 89071341725, 93573381941, 92426398144] := (consEq Conjectures.EmberEdisonNumberTheory.Landau530TripleR1to64 (consEq Conjectures.EmberEdisonNumberTheory.Landau530TripleR65to104 (consEq Conjectures.EmberEdisonNumberTheory.Landau530TripleR105to144 (consEq Conjectures.EmberEdisonNumberTheory.Landau530TripleR145to168 (consEq Conjectures.EmberEdisonNumberTheory.Landau530TripleR169to192 (consEq Conjectures.EmberEdisonNumberTheory.Landau530TripleR193to216 (consEq Conjectures.EmberEdisonNumberTheory.Landau530TripleR217to240 (consEq Conjectures.EmberEdisonNumberTheory.Landau530TripleR241to260 (consEq Conjectures.EmberEdisonNumberTheory.Landau530TripleR261to280 (consEq Conjectures.EmberEdisonNumberTheory.Landau530TripleR281to299 rfl))))))))))
  have total : (Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0).sum = 778432199872 :=
    (congrArg List.sum (chunks.trans values)).trans (by rfl)
  refine (Landau.weightedTripleLower_eq_chunks 1200 300 530 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 530 - 3) (72 * 1200 * 300)) lengths (by decide)).trans ?_
  exact total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem tailEq : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 530 1200) 160 = 426448066544 := by
  have tailGuard : 0 < (Landau.recursiveAlphaBounds 530 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 530 1200).tauMax < (Landau.recursiveAlphaBounds 530 1200).aMin := by decide
  let lengths : List Nat := [80, 80]
  have chunks : Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 530 1200) 160) lengths 0 = [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 530 1200) 160 0 80, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 530 1200) 160 80 80] := rfl
  have values : [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 530 1200) 160 0 80, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 530 1200) 160 80 80] = [426042664241, 405402303] := (consEq Conjectures.EmberEdisonNumberTheory.Landau530TailR1to80 (consEq Conjectures.EmberEdisonNumberTheory.Landau530TailR81to160 rfl))
  have total : (Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 530 1200) 160) lengths 0).sum = 426448066544 :=
    (congrArg List.sum (chunks.trans values)).trans (by rfl)
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 530 1200) 160 lengths (by decide)).trans ?_
  exact (if_pos tailGuard).trans total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem cellEq : Landau.recursiveCellData 1200 300 160 530 = ⟨554045702182, 426448066544, 936821529429⟩ := by
  dsimp only [Landau.recursiveCellData]
  have active : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 530) ∨ 1200 ≤ 530 + 1) := by decide
  have width : 4 * 1200 + 5 * 530 - 3 ≠ 0 := by decide
  simp only [if_neg active, if_neg width, tripleEq, tailEq]
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell530 : Landau.recursiveCertificateDataRange 1200 300 160 530 1 = ⟨554045702182, 426448066544, 936821529429, 1⟩ := by
  rw [oneCell, cellEq] <;> decide +kernel

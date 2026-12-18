import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.Landau542TripleR1to64
import Conjectures.EmberEdisonNumberTheory.Landau542TripleR65to104
import Conjectures.EmberEdisonNumberTheory.Landau542TripleR105to144
import Conjectures.EmberEdisonNumberTheory.Landau542TripleR145to168
import Conjectures.EmberEdisonNumberTheory.Landau542TripleR169to192
import Conjectures.EmberEdisonNumberTheory.Landau542TripleR193to216
import Conjectures.EmberEdisonNumberTheory.Landau542TripleR217to240
import Conjectures.EmberEdisonNumberTheory.Landau542TripleR241to260
import Conjectures.EmberEdisonNumberTheory.Landau542TripleR261to280
import Conjectures.EmberEdisonNumberTheory.Landau542TripleR281to299
import Conjectures.EmberEdisonNumberTheory.Landau542TailR1to80
import Conjectures.EmberEdisonNumberTheory.Landau542TailR81to160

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
private theorem tripleEq : Landau.weightedTripleLower 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) = 830816871654 := by
  let lengths : List Nat := [64, 40, 40, 24, 24, 24, 24, 20, 20, 19]
  have chunks : Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0 = [Landau.weightedTripleChunk 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) 0 64, Landau.weightedTripleChunk 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) 64 40, Landau.weightedTripleChunk 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) 104 40, Landau.weightedTripleChunk 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) 144 24, Landau.weightedTripleChunk 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) 168 24, Landau.weightedTripleChunk 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) 192 24, Landau.weightedTripleChunk 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) 216 24, Landau.weightedTripleChunk 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) 240 20, Landau.weightedTripleChunk 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) 260 20, Landau.weightedTripleChunk 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) 280 19] := rfl
  have values : [Landau.weightedTripleChunk 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) 0 64, Landau.weightedTripleChunk 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) 64 40, Landau.weightedTripleChunk 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) 104 40, Landau.weightedTripleChunk 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) 144 24, Landau.weightedTripleChunk 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) 168 24, Landau.weightedTripleChunk 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) 192 24, Landau.weightedTripleChunk 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) 216 24, Landau.weightedTripleChunk 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) 240 20, Landau.weightedTripleChunk 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) 260 20, Landau.weightedTripleChunk 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) 280 19] = [25754452881, 62639258666, 93988944414, 70165876667, 84199777498, 96087727405, 106175390470, 94636332073, 98972241618, 98196869962] := (consEq Conjectures.EmberEdisonNumberTheory.Landau542TripleR1to64 (consEq Conjectures.EmberEdisonNumberTheory.Landau542TripleR65to104 (consEq Conjectures.EmberEdisonNumberTheory.Landau542TripleR105to144 (consEq Conjectures.EmberEdisonNumberTheory.Landau542TripleR145to168 (consEq Conjectures.EmberEdisonNumberTheory.Landau542TripleR169to192 (consEq Conjectures.EmberEdisonNumberTheory.Landau542TripleR193to216 (consEq Conjectures.EmberEdisonNumberTheory.Landau542TripleR217to240 (consEq Conjectures.EmberEdisonNumberTheory.Landau542TripleR241to260 (consEq Conjectures.EmberEdisonNumberTheory.Landau542TripleR261to280 (consEq Conjectures.EmberEdisonNumberTheory.Landau542TripleR281to299 rfl))))))))))
  have total : (Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0).sum = 830816871654 :=
    (congrArg List.sum (chunks.trans values)).trans (by rfl)
  refine (Landau.weightedTripleLower_eq_chunks 1200 300 542 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 542 - 3) (72 * 1200 * 300)) lengths (by decide)).trans ?_
  exact total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem tailEq : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 542 1200) 160 = 431146994541 := by
  have tailGuard : 0 < (Landau.recursiveAlphaBounds 542 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 542 1200).tauMax < (Landau.recursiveAlphaBounds 542 1200).aMin := by decide
  let lengths : List Nat := [80, 80]
  have chunks : Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 542 1200) 160) lengths 0 = [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 542 1200) 160 0 80, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 542 1200) 160 80 80] := rfl
  have values : [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 542 1200) 160 0 80, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 542 1200) 160 80 80] = [431094483361, 52511180] := (consEq Conjectures.EmberEdisonNumberTheory.Landau542TailR1to80 (consEq Conjectures.EmberEdisonNumberTheory.Landau542TailR81to160 rfl))
  have total : (Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 542 1200) 160) lengths 0).sum = 431146994541 :=
    (congrArg List.sum (chunks.trans values)).trans (by rfl)
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 542 1200) 160 lengths (by decide)).trans ?_
  exact (if_pos tailGuard).trans total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem cellEq : Landau.recursiveCellData 1200 300 160 542 = ⟨537037588569, 431146994541, 1000557374181⟩ := by
  dsimp only [Landau.recursiveCellData]
  have active : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 542) ∨ 1200 ≤ 542 + 1) := by decide
  have width : 4 * 1200 + 5 * 542 - 3 ≠ 0 := by decide
  simp only [if_neg active, if_neg width, tripleEq, tailEq]
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell542 : Landau.recursiveCertificateDataRange 1200 300 160 542 1 = ⟨537037588569, 431146994541, 1000557374181, 1⟩ := by
  rw [oneCell, cellEq] <;> decide +kernel

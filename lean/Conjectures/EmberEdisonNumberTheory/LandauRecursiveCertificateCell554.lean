import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.Landau554TripleR1to64
import Conjectures.EmberEdisonNumberTheory.Landau554TripleR65to96
import Conjectures.EmberEdisonNumberTheory.Landau554TripleR97to128
import Conjectures.EmberEdisonNumberTheory.Landau554TripleR129to152
import Conjectures.EmberEdisonNumberTheory.Landau554TripleR153to176
import Conjectures.EmberEdisonNumberTheory.Landau554TripleR177to200
import Conjectures.EmberEdisonNumberTheory.Landau554TripleR201to224
import Conjectures.EmberEdisonNumberTheory.Landau554TripleR225to244
import Conjectures.EmberEdisonNumberTheory.Landau554TripleR245to264
import Conjectures.EmberEdisonNumberTheory.Landau554TripleR265to284
import Conjectures.EmberEdisonNumberTheory.Landau554TripleR285to299
import Conjectures.EmberEdisonNumberTheory.Landau554TailR1to40
import Conjectures.EmberEdisonNumberTheory.Landau554TailR41to80
import Conjectures.EmberEdisonNumberTheory.Landau554TailR81to160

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
private theorem tripleEq : Landau.weightedTripleLower 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) = 886109817963 := by
  let lengths : List Nat := [64, 32, 32, 24, 24, 24, 24, 20, 20, 20, 15]
  have chunks : Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0 = [Landau.weightedTripleChunk 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) 0 64, Landau.weightedTripleChunk 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) 64 32, Landau.weightedTripleChunk 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) 96 32, Landau.weightedTripleChunk 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) 128 24, Landau.weightedTripleChunk 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) 152 24, Landau.weightedTripleChunk 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) 176 24, Landau.weightedTripleChunk 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) 200 24, Landau.weightedTripleChunk 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) 224 20, Landau.weightedTripleChunk 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) 244 20, Landau.weightedTripleChunk 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) 264 20, Landau.weightedTripleChunk 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) 284 15] := rfl
  have values : [Landau.weightedTripleChunk 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) 0 64, Landau.weightedTripleChunk 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) 64 32, Landau.weightedTripleChunk 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) 96 32, Landau.weightedTripleChunk 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) 128 24, Landau.weightedTripleChunk 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) 152 24, Landau.weightedTripleChunk 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) 176 24, Landau.weightedTripleChunk 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) 200 24, Landau.weightedTripleChunk 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) 224 20, Landau.weightedTripleChunk 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) 244 20, Landau.weightedTripleChunk 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) 264 20, Landau.weightedTripleChunk 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) 284 15] = [27564968093, 50829944452, 75714095686, 66816388720, 79637122642, 93896904829, 105914275923, 96085626747, 101458372466, 105687256760, 82504861645] := (consEq Conjectures.EmberEdisonNumberTheory.Landau554TripleR1to64 (consEq Conjectures.EmberEdisonNumberTheory.Landau554TripleR65to96 (consEq Conjectures.EmberEdisonNumberTheory.Landau554TripleR97to128 (consEq Conjectures.EmberEdisonNumberTheory.Landau554TripleR129to152 (consEq Conjectures.EmberEdisonNumberTheory.Landau554TripleR153to176 (consEq Conjectures.EmberEdisonNumberTheory.Landau554TripleR177to200 (consEq Conjectures.EmberEdisonNumberTheory.Landau554TripleR201to224 (consEq Conjectures.EmberEdisonNumberTheory.Landau554TripleR225to244 (consEq Conjectures.EmberEdisonNumberTheory.Landau554TripleR245to264 (consEq Conjectures.EmberEdisonNumberTheory.Landau554TripleR265to284 (consEq Conjectures.EmberEdisonNumberTheory.Landau554TripleR285to299 rfl)))))))))))
  have total : (Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0).sum = 886109817963 :=
    (congrArg List.sum (chunks.trans values)).trans (by rfl)
  refine (Landau.weightedTripleLower_eq_chunks 1200 300 554 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 554 - 3) (72 * 1200 * 300)) lengths (by decide)).trans ?_
  exact total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem tailEq : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 554 1200) 160 = 434681122852 := by
  have tailGuard : 0 < (Landau.recursiveAlphaBounds 554 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 554 1200).tauMax < (Landau.recursiveAlphaBounds 554 1200).aMin := by decide
  let lengths : List Nat := [40, 40, 80]
  have chunks : Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 554 1200) 160) lengths 0 = [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 554 1200) 160 0 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 554 1200) 160 40 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 554 1200) 160 80 80] := rfl
  have values : [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 554 1200) 160 0 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 554 1200) 160 40 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 554 1200) 160 80 80] = [324446776990, 110234345862, 0] := (consEq Conjectures.EmberEdisonNumberTheory.Landau554TailR1to40 (consEq Conjectures.EmberEdisonNumberTheory.Landau554TailR41to80 (consEq Conjectures.EmberEdisonNumberTheory.Landau554TailR81to160 rfl)))
  have total : (Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 554 1200) 160) lengths 0).sum = 434681122852 :=
    (congrArg List.sum (chunks.trans values)).trans (by rfl)
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 554 1200) 160 lengths (by decide)).trans ?_
  exact (if_pos tailGuard).trans total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem cellEq : Landau.recursiveCellData 1200 300 160 554 = ⟨516772002532, 434681122852, 1067885401452⟩ := by
  dsimp only [Landau.recursiveCellData]
  have active : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 554) ∨ 1200 ≤ 554 + 1) := by decide
  have width : 4 * 1200 + 5 * 554 - 3 ≠ 0 := by decide
  simp only [if_neg active, if_neg width, tripleEq, tailEq]
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell554 : Landau.recursiveCertificateDataRange 1200 300 160 554 1 = ⟨516772002532, 434681122852, 1067885401452, 1⟩ := by
  rw [oneCell, cellEq] <;> decide +kernel

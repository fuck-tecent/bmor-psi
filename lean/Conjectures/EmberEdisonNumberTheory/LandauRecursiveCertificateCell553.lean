import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.Landau553TripleSegments1To128.Rows1to32
import Conjectures.EmberEdisonNumberTheory.Landau553TripleSegments1To128.Rows33to64
import Conjectures.EmberEdisonNumberTheory.Landau553TripleSegments1To128.Rows65to96
import Conjectures.EmberEdisonNumberTheory.Landau553TripleSegments1To128.Rows97to128
import Conjectures.EmberEdisonNumberTheory.Landau553TripleR129to152
import Conjectures.EmberEdisonNumberTheory.Landau553TripleR153to176
import Conjectures.EmberEdisonNumberTheory.Landau553TripleSegments177To224.Rows177to200
import Conjectures.EmberEdisonNumberTheory.Landau553TripleSegments177To224.Rows201to224
import Conjectures.EmberEdisonNumberTheory.Landau553TripleR225to244
import Conjectures.EmberEdisonNumberTheory.Landau553TripleR245to264
import Conjectures.EmberEdisonNumberTheory.Landau553TripleR265to284
import Conjectures.EmberEdisonNumberTheory.Landau553TripleR285to299
import Conjectures.EmberEdisonNumberTheory.Landau553TailSegments1To160.Rows1to40
import Conjectures.EmberEdisonNumberTheory.Landau553TailSegments1To160.Rows41to80
import Conjectures.EmberEdisonNumberTheory.Landau553TailSegments1To160.Rows81to120
import Conjectures.EmberEdisonNumberTheory.Landau553TailSegments1To160.Rows121to160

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
private theorem tripleEq : Landau.weightedTripleLower 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) = 881551556075 := by
  let lengths : List Nat := [32, 32, 32, 32, 24, 24, 24, 24, 20, 20, 20, 15]
  have chunks : Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0 = [Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 0 32, Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 32 32, Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 64 32, Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 96 32, Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 128 24, Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 152 24, Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 176 24, Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 200 24, Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 224 20, Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 244 20, Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 264 20, Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 284 15] := rfl
  have values : [Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 0 32, Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 32 32, Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 64 32, Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 96 32, Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 128 24, Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 152 24, Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 176 24, Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 200 24, Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 224 20, Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 244 20, Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 264 20, Landau.weightedTripleChunk 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) 284 15] = [4029376157, 23380184550, 50503753984, 75192318782, 66376051597, 79307655555, 93465332509, 105402751112, 95611853219, 100964628737, 105201824796, 82115825077] := (consEq Conjectures.EmberEdisonNumberTheory.Landau553TripleSegments1To128.Rows1to32.value (consEq Conjectures.EmberEdisonNumberTheory.Landau553TripleSegments1To128.Rows33to64.value (consEq Conjectures.EmberEdisonNumberTheory.Landau553TripleSegments1To128.Rows65to96.value (consEq Conjectures.EmberEdisonNumberTheory.Landau553TripleSegments1To128.Rows97to128.value (consEq Conjectures.EmberEdisonNumberTheory.Landau553TripleR129to152 (consEq Conjectures.EmberEdisonNumberTheory.Landau553TripleR153to176 (consEq Conjectures.EmberEdisonNumberTheory.Landau553TripleSegments177To224.Rows177to200.value (consEq Conjectures.EmberEdisonNumberTheory.Landau553TripleSegments177To224.Rows201to224.value (consEq Conjectures.EmberEdisonNumberTheory.Landau553TripleR225to244 (consEq Conjectures.EmberEdisonNumberTheory.Landau553TripleR245to264 (consEq Conjectures.EmberEdisonNumberTheory.Landau553TripleR265to284 (consEq Conjectures.EmberEdisonNumberTheory.Landau553TripleR285to299 rfl))))))))))))
  have total : (Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0).sum = 881551556075 :=
    (congrArg List.sum (chunks.trans values)).trans (by rfl)
  refine (Landau.weightedTripleLower_eq_chunks 1200 300 553 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 553 - 3) (72 * 1200 * 300)) lengths (by decide)).trans ?_
  exact total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem tailEq : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 553 1200) 160 = 434457965011 := by
  have tailGuard : 0 < (Landau.recursiveAlphaBounds 553 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 553 1200).tauMax < (Landau.recursiveAlphaBounds 553 1200).aMin := by decide
  let lengths : List Nat := [40, 40, 40, 40]
  have chunks : Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 553 1200) 160) lengths 0 = [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 553 1200) 160 0 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 553 1200) 160 40 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 553 1200) 160 80 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 553 1200) 160 120 40] := rfl
  have values : [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 553 1200) 160 0 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 553 1200) 160 40 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 553 1200) 160 80 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 553 1200) 160 120 40] = [323857456371, 110600508640, 0, 0] := (consEq Conjectures.EmberEdisonNumberTheory.Landau553TailSegments1To160.Rows1to40.value (consEq Conjectures.EmberEdisonNumberTheory.Landau553TailSegments1To160.Rows41to80.value (consEq Conjectures.EmberEdisonNumberTheory.Landau553TailSegments1To160.Rows81to120.value (consEq Conjectures.EmberEdisonNumberTheory.Landau553TailSegments1To160.Rows121to160.value rfl))))
  have total : (Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 553 1200) 160) lengths 0).sum = 434457965011 :=
    (congrArg List.sum (chunks.trans values)).trans (by rfl)
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 553 1200) 160 lengths (by decide)).trans ?_
  exact (if_pos tailGuard).trans total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem cellEq : Landau.recursiveCellData 1200 300 160 553 = ⟨518817280614, 434457965011, 1062330843928⟩ := by
  dsimp only [Landau.recursiveCellData]
  have active : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 553) ∨ 1200 ≤ 553 + 1) := by decide
  have width : 4 * 1200 + 5 * 553 - 3 ≠ 0 := by decide
  simp only [if_neg active, if_neg width, tripleEq, tailEq]
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell553 : Landau.recursiveCertificateDataRange 1200 300 160 553 1 = ⟨518817280614, 434457965011, 1062330843928, 1⟩ := by
  rw [oneCell, cellEq] <;> decide +kernel

import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.Landau549TripleR1to32
import Conjectures.EmberEdisonNumberTheory.Landau549TripleR33to64
import Conjectures.EmberEdisonNumberTheory.Landau549TripleR65to96
import Conjectures.EmberEdisonNumberTheory.Landau549TripleR97to128
import Conjectures.EmberEdisonNumberTheory.Landau549TripleR129to152
import Conjectures.EmberEdisonNumberTheory.Landau549TripleR153to176
import Conjectures.EmberEdisonNumberTheory.Landau549TripleR177to200
import Conjectures.EmberEdisonNumberTheory.Landau549TripleR201to224
import Conjectures.EmberEdisonNumberTheory.Landau549TripleR225to244
import Conjectures.EmberEdisonNumberTheory.Landau549TripleR245to264
import Conjectures.EmberEdisonNumberTheory.Landau549TripleR265to284
import Conjectures.EmberEdisonNumberTheory.Landau549TripleR285to299
import Conjectures.EmberEdisonNumberTheory.Landau549TailR1to40
import Conjectures.EmberEdisonNumberTheory.Landau549TailR41to80
import Conjectures.EmberEdisonNumberTheory.Landau549TailR81to120
import Conjectures.EmberEdisonNumberTheory.Landau549TailR121to160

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
private theorem tripleEq : Landau.weightedTripleLower 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) = 862811513610 := by
  let lengths : List Nat := [32, 32, 32, 32, 24, 24, 24, 24, 20, 20, 20, 15]
  have chunks : Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0 = [Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 0 32, Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 32 32, Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 64 32, Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 96 32, Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 128 24, Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 152 24, Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 176 24, Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 200 24, Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 224 20, Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 244 20, Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 264 20, Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 284 15] := rfl
  have values : [Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 0 32, Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 32 32, Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 64 32, Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 96 32, Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 128 24, Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 152 24, Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 176 24, Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 200 24, Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 224 20, Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 244 20, Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 264 20, Landau.weightedTripleChunk 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) 284 15] = [3912236758, 22885089634, 49212468167, 73134436651, 64592155077, 77773038293, 91598849643, 103276320757, 93684297231, 98938210294, 103251182515, 80553228590] := (consEq Conjectures.EmberEdisonNumberTheory.Landau549TripleR1to32 (consEq Conjectures.EmberEdisonNumberTheory.Landau549TripleR33to64 (consEq Conjectures.EmberEdisonNumberTheory.Landau549TripleR65to96 (consEq Conjectures.EmberEdisonNumberTheory.Landau549TripleR97to128 (consEq Conjectures.EmberEdisonNumberTheory.Landau549TripleR129to152 (consEq Conjectures.EmberEdisonNumberTheory.Landau549TripleR153to176 (consEq Conjectures.EmberEdisonNumberTheory.Landau549TripleR177to200 (consEq Conjectures.EmberEdisonNumberTheory.Landau549TripleR201to224 (consEq Conjectures.EmberEdisonNumberTheory.Landau549TripleR225to244 (consEq Conjectures.EmberEdisonNumberTheory.Landau549TripleR245to264 (consEq Conjectures.EmberEdisonNumberTheory.Landau549TripleR265to284 (consEq Conjectures.EmberEdisonNumberTheory.Landau549TripleR285to299 rfl))))))))))))
  have total : (Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0).sum = 862811513610 :=
    (congrArg List.sum (chunks.trans values)).trans (by rfl)
  refine (Landau.weightedTripleLower_eq_chunks 1200 300 549 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 549 - 3) (72 * 1200 * 300)) lengths (by decide)).trans ?_
  exact total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem tailEq : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 549 1200) 160 = 433127752591 := by
  have tailGuard : 0 < (Landau.recursiveAlphaBounds 549 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 549 1200).tauMax < (Landau.recursiveAlphaBounds 549 1200).aMin := by decide
  let lengths : List Nat := [40, 40, 40, 40]
  have chunks : Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 549 1200) 160) lengths 0 = [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 549 1200) 160 0 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 549 1200) 160 40 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 549 1200) 160 80 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 549 1200) 160 120 40] := rfl
  have values : [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 549 1200) 160 0 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 549 1200) 160 40 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 549 1200) 160 80 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 549 1200) 160 120 40] = [321436198726, 111691553865, 0, 0] := (consEq Conjectures.EmberEdisonNumberTheory.Landau549TailR1to40 (consEq Conjectures.EmberEdisonNumberTheory.Landau549TailR41to80 (consEq Conjectures.EmberEdisonNumberTheory.Landau549TailR81to120 (consEq Conjectures.EmberEdisonNumberTheory.Landau549TailR121to160 rfl))))
  have total : (Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 549 1200) 160) lengths 0).sum = 433127752591 :=
    (congrArg List.sum (chunks.trans values)).trans (by rfl)
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 549 1200) 160 lengths (by decide)).trans ?_
  exact (if_pos tailGuard).trans total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem cellEq : Landau.recursiveCellData 1200 300 160 549 = ⟨525533092936, 433127752591, 1039508121500⟩ := by
  dsimp only [Landau.recursiveCellData]
  have active : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 549) ∨ 1200 ≤ 549 + 1) := by decide
  have width : 4 * 1200 + 5 * 549 - 3 ≠ 0 := by decide
  simp only [if_neg active, if_neg width, tripleEq, tailEq]
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell549 : Landau.recursiveCertificateDataRange 1200 300 160 549 1 = ⟨525533092936, 433127752591, 1039508121500, 1⟩ := by
  rw [oneCell, cellEq] <;> decide +kernel

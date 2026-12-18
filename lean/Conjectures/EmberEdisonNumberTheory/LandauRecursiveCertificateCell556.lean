import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.Landau556TripleR1to32
import Conjectures.EmberEdisonNumberTheory.Landau556TripleR33to64
import Conjectures.EmberEdisonNumberTheory.Landau556TripleR65to96
import Conjectures.EmberEdisonNumberTheory.Landau556TripleR97to128
import Conjectures.EmberEdisonNumberTheory.Landau556TripleR129to152
import Conjectures.EmberEdisonNumberTheory.Landau556TripleR153to176
import Conjectures.EmberEdisonNumberTheory.Landau556TripleR177to200
import Conjectures.EmberEdisonNumberTheory.Landau556TripleR201to224
import Conjectures.EmberEdisonNumberTheory.Landau556TripleR225to244
import Conjectures.EmberEdisonNumberTheory.Landau556TripleR245to264
import Conjectures.EmberEdisonNumberTheory.Landau556TripleR265to284
import Conjectures.EmberEdisonNumberTheory.Landau556TripleR285to299
import Conjectures.EmberEdisonNumberTheory.Landau556TailR1to40
import Conjectures.EmberEdisonNumberTheory.Landau556TailR41to80
import Conjectures.EmberEdisonNumberTheory.Landau556TailR81to120
import Conjectures.EmberEdisonNumberTheory.Landau556TailR121to160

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
private theorem tripleEq : Landau.weightedTripleLower 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) = 896060537493 := by
  let lengths : List Nat := [32, 32, 32, 32, 24, 24, 24, 24, 20, 20, 20, 15]
  have chunks : Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0 = [Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 0 32, Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 32 32, Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 64 32, Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 96 32, Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 128 24, Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 152 24, Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 176 24, Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 200 24, Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 224 20, Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 244 20, Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 264 20, Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 284 15] := rfl
  have values : [Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 0 32, Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 32 32, Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 64 32, Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 96 32, Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 128 24, Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 152 24, Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 176 24, Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 200 24, Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 224 20, Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 244 20, Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 264 20, Landau.weightedTripleChunk 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) 284 15] = [4121425923, 23757127243, 51485182874, 76765387124, 67786524548, 80537007126, 94930608040, 107053361527, 97098280188, 102534275787, 106708156860, 83283200253] := (consEq Conjectures.EmberEdisonNumberTheory.Landau556TripleR1to32 (consEq Conjectures.EmberEdisonNumberTheory.Landau556TripleR33to64 (consEq Conjectures.EmberEdisonNumberTheory.Landau556TripleR65to96 (consEq Conjectures.EmberEdisonNumberTheory.Landau556TripleR97to128 (consEq Conjectures.EmberEdisonNumberTheory.Landau556TripleR129to152 (consEq Conjectures.EmberEdisonNumberTheory.Landau556TripleR153to176 (consEq Conjectures.EmberEdisonNumberTheory.Landau556TripleR177to200 (consEq Conjectures.EmberEdisonNumberTheory.Landau556TripleR201to224 (consEq Conjectures.EmberEdisonNumberTheory.Landau556TripleR225to244 (consEq Conjectures.EmberEdisonNumberTheory.Landau556TripleR245to264 (consEq Conjectures.EmberEdisonNumberTheory.Landau556TripleR265to284 (consEq Conjectures.EmberEdisonNumberTheory.Landau556TripleR285to299 rfl))))))))))))
  have total : (Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0).sum = 896060537493 :=
    (congrArg List.sum (chunks.trans values)).trans (by rfl)
  refine (Landau.weightedTripleLower_eq_chunks 1200 300 556 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 556 - 3) (72 * 1200 * 300)) lengths (by decide)).trans ?_
  exact total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem tailEq : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 556 1200) 160 = 435567340884 := by
  have tailGuard : 0 < (Landau.recursiveAlphaBounds 556 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 556 1200).tauMax < (Landau.recursiveAlphaBounds 556 1200).aMin := by decide
  let lengths : List Nat := [40, 40, 40, 40]
  have chunks : Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 556 1200) 160) lengths 0 = [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 556 1200) 160 0 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 556 1200) 160 40 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 556 1200) 160 80 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 556 1200) 160 120 40] := rfl
  have values : [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 556 1200) 160 0 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 556 1200) 160 40 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 556 1200) 160 80 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 556 1200) 160 120 40] = [325690470060, 109876870824, 0, 0] := (consEq Conjectures.EmberEdisonNumberTheory.Landau556TailR1to40 (consEq Conjectures.EmberEdisonNumberTheory.Landau556TailR41to80 (consEq Conjectures.EmberEdisonNumberTheory.Landau556TailR81to120 (consEq Conjectures.EmberEdisonNumberTheory.Landau556TailR121to160 rfl))))
  have total : (Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 556 1200) 160) lengths 0).sum = 435567340884 :=
    (congrArg List.sum (chunks.trans values)).trans (by rfl)
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 556 1200) 160 lengths (by decide)).trans ?_
  exact (if_pos tailGuard).trans total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem cellEq : Landau.recursiveCellData 1200 300 160 556 = ⟨513999606483, 435567340884, 1080001853383⟩ := by
  dsimp only [Landau.recursiveCellData]
  have active : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 556) ∨ 1200 ≤ 556 + 1) := by decide
  have width : 4 * 1200 + 5 * 556 - 3 ≠ 0 := by decide
  simp only [if_neg active, if_neg width, tripleEq, tailEq]
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell556 : Landau.recursiveCertificateDataRange 1200 300 160 556 1 = ⟨513999606483, 435567340884, 1080001853383, 1⟩ := by
  rw [oneCell, cellEq] <;> decide +kernel

import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.Landau555TripleR1to32
import Conjectures.EmberEdisonNumberTheory.Landau555TripleR33to64
import Conjectures.EmberEdisonNumberTheory.Landau555TripleR65to96
import Conjectures.EmberEdisonNumberTheory.Landau555TripleR97to128
import Conjectures.EmberEdisonNumberTheory.Landau555TripleR129to152
import Conjectures.EmberEdisonNumberTheory.Landau555TripleR153to176
import Conjectures.EmberEdisonNumberTheory.Landau555TripleR177to200
import Conjectures.EmberEdisonNumberTheory.Landau555TripleR201to224
import Conjectures.EmberEdisonNumberTheory.Landau555TripleR225to244
import Conjectures.EmberEdisonNumberTheory.Landau555TripleR245to264
import Conjectures.EmberEdisonNumberTheory.Landau555TripleR265to284
import Conjectures.EmberEdisonNumberTheory.Landau555TripleR285to299
import Conjectures.EmberEdisonNumberTheory.Landau555TailR1to40
import Conjectures.EmberEdisonNumberTheory.Landau555TailR41to80
import Conjectures.EmberEdisonNumberTheory.Landau555TailR81to120
import Conjectures.EmberEdisonNumberTheory.Landau555TailR121to160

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
private theorem tripleEq : Landau.weightedTripleLower 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) = 891373197333 := by
  let lengths : List Nat := [32, 32, 32, 32, 24, 24, 24, 24, 20, 20, 20, 15]
  have chunks : Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0 = [Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 0 32, Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 32 32, Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 64 32, Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 96 32, Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 128 24, Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 152 24, Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 176 24, Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 200 24, Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 224 20, Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 244 20, Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 264 20, Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 284 15] := rfl
  have values : [Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 0 32, Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 32 32, Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 64 32, Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 96 32, Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 128 24, Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 152 24, Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 176 24, Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 200 24, Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 224 20, Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 244 20, Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 264 20, Landau.weightedTripleChunk 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) 284 15] = [4090360057, 23630727575, 51156698921, 76237834518, 67329169460, 80203584839, 94494212529, 106536304201, 96619515438, 101989705136, 106191474598, 82893610061] := (consEq Conjectures.EmberEdisonNumberTheory.Landau555TripleR1to32 (consEq Conjectures.EmberEdisonNumberTheory.Landau555TripleR33to64 (consEq Conjectures.EmberEdisonNumberTheory.Landau555TripleR65to96 (consEq Conjectures.EmberEdisonNumberTheory.Landau555TripleR97to128 (consEq Conjectures.EmberEdisonNumberTheory.Landau555TripleR129to152 (consEq Conjectures.EmberEdisonNumberTheory.Landau555TripleR153to176 (consEq Conjectures.EmberEdisonNumberTheory.Landau555TripleR177to200 (consEq Conjectures.EmberEdisonNumberTheory.Landau555TripleR201to224 (consEq Conjectures.EmberEdisonNumberTheory.Landau555TripleR225to244 (consEq Conjectures.EmberEdisonNumberTheory.Landau555TripleR245to264 (consEq Conjectures.EmberEdisonNumberTheory.Landau555TripleR265to284 (consEq Conjectures.EmberEdisonNumberTheory.Landau555TripleR285to299 rfl))))))))))))
  have total : (Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0).sum = 891373197333 :=
    (congrArg List.sum (chunks.trans values)).trans (by rfl)
  refine (Landau.weightedTripleLower_eq_chunks 1200 300 555 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 555 - 3) (72 * 1200 * 300)) lengths (by decide)).trans ?_
  exact total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem tailEq : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 555 1200) 160 = 435120082372 := by
  have tailGuard : 0 < (Landau.recursiveAlphaBounds 555 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 555 1200).tauMax < (Landau.recursiveAlphaBounds 555 1200).aMin := by decide
  let lengths : List Nat := [40, 40, 40, 40]
  have chunks : Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 555 1200) 160) lengths 0 = [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 555 1200) 160 0 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 555 1200) 160 40 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 555 1200) 160 80 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 555 1200) 160 120 40] := rfl
  have values : [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 555 1200) 160 0 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 555 1200) 160 40 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 555 1200) 160 80 40, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 555 1200) 160 120 40] = [325102246717, 110017835655, 0, 0] := (consEq Conjectures.EmberEdisonNumberTheory.Landau555TailR1to40 (consEq Conjectures.EmberEdisonNumberTheory.Landau555TailR41to80 (consEq Conjectures.EmberEdisonNumberTheory.Landau555TailR81to120 (consEq Conjectures.EmberEdisonNumberTheory.Landau555TailR121to160 rfl))))
  have total : (Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 555 1200) 160) lengths 0).sum = 435120082372 :=
    (congrArg List.sum (chunks.trans values)).trans (by rfl)
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 555 1200) 160 lengths (by decide)).trans ?_
  exact (if_pos tailGuard).trans total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem cellEq : Landau.recursiveCellData 1200 300 160 555 = ⟨515750048015, 435120082372, 1074290405535⟩ := by
  dsimp only [Landau.recursiveCellData]
  have active : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 555) ∨ 1200 ≤ 555 + 1) := by decide
  have width : 4 * 1200 + 5 * 555 - 3 ≠ 0 := by decide
  simp only [if_neg active, if_neg width, tripleEq, tailEq]
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell555 : Landau.recursiveCertificateDataRange 1200 300 160 555 1 = ⟨515750048015, 435120082372, 1074290405535, 1⟩ := by
  rw [oneCell, cellEq] <;> decide +kernel

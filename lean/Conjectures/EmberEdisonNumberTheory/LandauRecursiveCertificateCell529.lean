import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.Landau529TripleR1to64
import Conjectures.EmberEdisonNumberTheory.Landau529TripleR65to104
import Conjectures.EmberEdisonNumberTheory.Landau529TripleR105to144
import Conjectures.EmberEdisonNumberTheory.Landau529TripleR145to168
import Conjectures.EmberEdisonNumberTheory.Landau529TripleR169to192
import Conjectures.EmberEdisonNumberTheory.Landau529TripleR193to216
import Conjectures.EmberEdisonNumberTheory.Landau529TripleR217to240
import Conjectures.EmberEdisonNumberTheory.Landau529TripleR241to260
import Conjectures.EmberEdisonNumberTheory.Landau529TripleR261to280
import Conjectures.EmberEdisonNumberTheory.Landau529TripleR281to299
import Conjectures.EmberEdisonNumberTheory.Landau529TailR1to80
import Conjectures.EmberEdisonNumberTheory.Landau529TailR81to160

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
private theorem tripleEq : Landau.weightedTripleLower 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) = 774381527925 := by
  let lengths : List Nat := [64, 40, 40, 24, 24, 24, 24, 20, 20, 19]
  have chunks : Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0 = [Landau.weightedTripleChunk 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) 0 64, Landau.weightedTripleChunk 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) 64 40, Landau.weightedTripleChunk 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) 104 40, Landau.weightedTripleChunk 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) 144 24, Landau.weightedTripleChunk 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) 168 24, Landau.weightedTripleChunk 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) 192 24, Landau.weightedTripleChunk 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) 216 24, Landau.weightedTripleChunk 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) 240 20, Landau.weightedTripleChunk 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) 260 20, Landau.weightedTripleChunk 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) 280 19] := rfl
  have values : [Landau.weightedTripleChunk 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) 0 64, Landau.weightedTripleChunk 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) 64 40, Landau.weightedTripleChunk 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) 104 40, Landau.weightedTripleChunk 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) 144 24, Landau.weightedTripleChunk 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) 168 24, Landau.weightedTripleChunk 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) 192 24, Landau.weightedTripleChunk 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) 216 24, Landau.weightedTripleChunk 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) 240 20, Landau.weightedTripleChunk 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) 260 20, Landau.weightedTripleChunk 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) 280 19] = [23867195040, 57471864204, 85629359013, 65747710111, 78774153350, 89865645264, 99330656598, 88611092640, 93125895827, 91957955878] := (consEq Conjectures.EmberEdisonNumberTheory.Landau529TripleR1to64 (consEq Conjectures.EmberEdisonNumberTheory.Landau529TripleR65to104 (consEq Conjectures.EmberEdisonNumberTheory.Landau529TripleR105to144 (consEq Conjectures.EmberEdisonNumberTheory.Landau529TripleR145to168 (consEq Conjectures.EmberEdisonNumberTheory.Landau529TripleR169to192 (consEq Conjectures.EmberEdisonNumberTheory.Landau529TripleR193to216 (consEq Conjectures.EmberEdisonNumberTheory.Landau529TripleR217to240 (consEq Conjectures.EmberEdisonNumberTheory.Landau529TripleR241to260 (consEq Conjectures.EmberEdisonNumberTheory.Landau529TripleR261to280 (consEq Conjectures.EmberEdisonNumberTheory.Landau529TripleR281to299 rfl))))))))))
  have total : (Landau.chunkSums (fun j => Landau.weightedTripleRowTerm 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0).sum = 774381527925 :=
    (congrArg List.sum (chunks.trans values)).trans (by rfl)
  refine (Landau.weightedTripleLower_eq_chunks 1200 300 529 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 529 - 3) (72 * 1200 * 300)) lengths (by decide)).trans ?_
  exact total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem tailEq : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 529 1200) 160 = 426136012158 := by
  have tailGuard : 0 < (Landau.recursiveAlphaBounds 529 1200).gammaMin ∧ (Landau.recursiveAlphaBounds 529 1200).tauMax < (Landau.recursiveAlphaBounds 529 1200).aMin := by decide
  let lengths : List Nat := [80, 80]
  have chunks : Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 529 1200) 160) lengths 0 = [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 529 1200) 160 0 80, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 529 1200) 160 80 80] := rfl
  have values : [Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 529 1200) 160 0 80, Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 529 1200) 160 80 80] = [425695617414, 440394744] := (consEq Conjectures.EmberEdisonNumberTheory.Landau529TailR1to80 (consEq Conjectures.EmberEdisonNumberTheory.Landau529TailR81to160 rfl))
  have total : (Landau.chunkSums (Landau.recursiveTailRowLower (Landau.recursiveAlphaBounds 529 1200) 160) lengths 0).sum = 426136012158 :=
    (congrArg List.sum (chunks.trans values)).trans (by rfl)
  refine (Landau.recursiveTailLower_eq_chunks (Landau.recursiveAlphaBounds 529 1200) 160 lengths (by decide)).trans ?_
  exact (if_pos tailGuard).trans total

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem cellEq : Landau.recursiveCellData 1200 300 160 529 = ⟨555683168526, 426136012158, 931892881764⟩ := by
  dsimp only [Landau.recursiveCellData]
  have active : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 529) ∨ 1200 ≤ 529 + 1) := by decide
  have width : 4 * 1200 + 5 * 529 - 3 ≠ 0 := by decide
  simp only [if_neg active, if_neg width, tripleEq, tailEq]
  decide +kernel

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell529 : Landau.recursiveCertificateDataRange 1200 300 160 529 1 = ⟨555683168526, 426136012158, 931892881764, 1⟩ := by
  rw [oneCell, cellEq] <;> decide +kernel

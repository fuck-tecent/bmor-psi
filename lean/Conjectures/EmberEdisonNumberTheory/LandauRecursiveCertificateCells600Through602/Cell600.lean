import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells600Through602.Reduction
import Conjectures.EmberEdisonNumberTheory.Landau600TailR1to160
import Conjectures.EmberEdisonNumberTheory.Landau600TripleR1to154
import Conjectures.EmberEdisonNumberTheory.Landau600TripleR155to232
import Conjectures.EmberEdisonNumberTheory.Landau600TripleR233to299

namespace Landau.CertificateCells600Through602

set_option maxRecDepth 10000 in
private theorem triple600 : weightedTripleLower 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) = 1141149665128 := by
  let lengths : List Nat := [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 1]
  rw [weightedTripleLower_eq_chunks 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) lengths (by decide)]
  have chunks : chunkSums (fun j => weightedTripleRowTerm 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0 =
      [weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 0 12,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 12 12,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 24 12,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 36 12,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 48 12,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 60 12,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 72 12,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 84 12,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 96 12,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 108 12,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 120 12,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 132 12,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 144 10,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 154 8,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 162 8,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 170 8,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 178 8,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 186 8,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 194 8,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 202 8,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 210 8,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 218 8,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 226 6,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 232 6,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 238 6,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 244 6,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 250 6,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 256 6,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 262 6,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 268 6,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 274 6,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 280 6,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 286 6,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 292 6,
       weightedTripleChunk 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 298 1] := rfl
  rw [chunks]
  have proof0 := Conjectures.EmberEdisonNumberTheory.Landau600TripleR1to154
  have h0 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 0 12).symm.trans proof0.1
  have h12 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 12 12).symm.trans proof0.2.1
  have h24 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 24 12).symm.trans proof0.2.2.1
  have h36 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 36 12).symm.trans proof0.2.2.2.1
  have h48 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 48 12).symm.trans proof0.2.2.2.2.1
  have h60 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 60 12).symm.trans proof0.2.2.2.2.2.1
  have h72 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 72 12).symm.trans proof0.2.2.2.2.2.2.1
  have h84 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 84 12).symm.trans proof0.2.2.2.2.2.2.2.1
  have h96 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 96 12).symm.trans proof0.2.2.2.2.2.2.2.2.1
  have h108 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 108 12).symm.trans proof0.2.2.2.2.2.2.2.2.2.1
  have h120 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 120 12).symm.trans proof0.2.2.2.2.2.2.2.2.2.2.1
  have h132 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 132 12).symm.trans proof0.2.2.2.2.2.2.2.2.2.2.2.1
  have h144 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 144 10).symm.trans proof0.2.2.2.2.2.2.2.2.2.2.2.2
  have proof1 := Conjectures.EmberEdisonNumberTheory.Landau600TripleR155to232
  have h154 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 154 8).symm.trans proof1.1
  have h162 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 162 8).symm.trans proof1.2.1
  have h170 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 170 8).symm.trans proof1.2.2.1
  have h178 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 178 8).symm.trans proof1.2.2.2.1
  have h186 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 186 8).symm.trans proof1.2.2.2.2.1
  have h194 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 194 8).symm.trans proof1.2.2.2.2.2.1
  have h202 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 202 8).symm.trans proof1.2.2.2.2.2.2.1
  have h210 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 210 8).symm.trans proof1.2.2.2.2.2.2.2.1
  have h218 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 218 8).symm.trans proof1.2.2.2.2.2.2.2.2.1
  have h226 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 226 6).symm.trans proof1.2.2.2.2.2.2.2.2.2
  have proof2 := Conjectures.EmberEdisonNumberTheory.Landau600TripleR233to299
  have h232 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 232 6).symm.trans proof2.1
  have h238 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 238 6).symm.trans proof2.2.1
  have h244 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 244 6).symm.trans proof2.2.2.1
  have h250 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 250 6).symm.trans proof2.2.2.2.1
  have h256 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 256 6).symm.trans proof2.2.2.2.2.1
  have h262 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 262 6).symm.trans proof2.2.2.2.2.2.1
  have h268 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 268 6).symm.trans proof2.2.2.2.2.2.2.1
  have h274 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 274 6).symm.trans proof2.2.2.2.2.2.2.2.1
  have h280 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 280 6).symm.trans proof2.2.2.2.2.2.2.2.2.1
  have h286 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 286 6).symm.trans proof2.2.2.2.2.2.2.2.2.2.1
  have h292 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 292 6).symm.trans proof2.2.2.2.2.2.2.2.2.2.2.1
  have h298 := (tripleChunk_eq 1200 300 600 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 600 - 3) (72 * 1200 * 300)) 298 1).symm.trans proof2.2.2.2.2.2.2.2.2.2.2.2
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero,
    h0, h12, h24, h36, h48, h60, h72, h84, h96, h108, h120, h132, h144, h154, h162, h170, h178, h186, h194, h202, h210, h218, h226, h232, h238, h244, h250, h256, h262, h268, h274, h280, h286, h292, h298]
  all_goals decide +kernel

set_option maxRecDepth 10000 in
private theorem tail600 : recursiveTailLower (recursiveAlphaBounds 600 1200) 160 = 447225414755 := by
  let lengths : List Nat := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
  rw [recursiveTailLower_eq_chunks (recursiveAlphaBounds 600 1200) 160 lengths (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 600 1200).gammaMin ∧ (recursiveAlphaBounds 600 1200).tauMax < (recursiveAlphaBounds 600 1200).aMin := by decide
  rw [if_pos hguard]
  have chunks : chunkSums (recursiveTailRowLower (recursiveAlphaBounds 600 1200) 160) lengths 0 =
      [recursiveTailChunk (recursiveAlphaBounds 600 1200) 160 0 8,
       recursiveTailChunk (recursiveAlphaBounds 600 1200) 160 8 8,
       recursiveTailChunk (recursiveAlphaBounds 600 1200) 160 16 8,
       recursiveTailChunk (recursiveAlphaBounds 600 1200) 160 24 8,
       recursiveTailChunk (recursiveAlphaBounds 600 1200) 160 32 8,
       recursiveTailChunk (recursiveAlphaBounds 600 1200) 160 40 8,
       recursiveTailChunk (recursiveAlphaBounds 600 1200) 160 48 8,
       recursiveTailChunk (recursiveAlphaBounds 600 1200) 160 56 8,
       recursiveTailChunk (recursiveAlphaBounds 600 1200) 160 64 8,
       recursiveTailChunk (recursiveAlphaBounds 600 1200) 160 72 8,
       recursiveTailChunk (recursiveAlphaBounds 600 1200) 160 80 8,
       recursiveTailChunk (recursiveAlphaBounds 600 1200) 160 88 8,
       recursiveTailChunk (recursiveAlphaBounds 600 1200) 160 96 8,
       recursiveTailChunk (recursiveAlphaBounds 600 1200) 160 104 8,
       recursiveTailChunk (recursiveAlphaBounds 600 1200) 160 112 8,
       recursiveTailChunk (recursiveAlphaBounds 600 1200) 160 120 8,
       recursiveTailChunk (recursiveAlphaBounds 600 1200) 160 128 8,
       recursiveTailChunk (recursiveAlphaBounds 600 1200) 160 136 8,
       recursiveTailChunk (recursiveAlphaBounds 600 1200) 160 144 8,
       recursiveTailChunk (recursiveAlphaBounds 600 1200) 160 152 8] := rfl
  rw [chunks]
  have proof0 := Conjectures.EmberEdisonNumberTheory.Landau600TailR1to160
  have h0 := (tailChunk_eq (recursiveAlphaBounds 600 1200) 160 0 8).symm.trans proof0.1
  have h8 := (tailChunk_eq (recursiveAlphaBounds 600 1200) 160 8 8).symm.trans proof0.2.1
  have h16 := (tailChunk_eq (recursiveAlphaBounds 600 1200) 160 16 8).symm.trans proof0.2.2.1
  have h24 := (tailChunk_eq (recursiveAlphaBounds 600 1200) 160 24 8).symm.trans proof0.2.2.2.1
  have h32 := (tailChunk_eq (recursiveAlphaBounds 600 1200) 160 32 8).symm.trans proof0.2.2.2.2.1
  have h40 := (tailChunk_eq (recursiveAlphaBounds 600 1200) 160 40 8).symm.trans proof0.2.2.2.2.2.1
  have h48 := (tailChunk_eq (recursiveAlphaBounds 600 1200) 160 48 8).symm.trans proof0.2.2.2.2.2.2.1
  have h56 := (tailChunk_eq (recursiveAlphaBounds 600 1200) 160 56 8).symm.trans proof0.2.2.2.2.2.2.2.1
  have h64 := (tailChunk_eq (recursiveAlphaBounds 600 1200) 160 64 8).symm.trans proof0.2.2.2.2.2.2.2.2.1
  have h72 := (tailChunk_eq (recursiveAlphaBounds 600 1200) 160 72 8).symm.trans proof0.2.2.2.2.2.2.2.2.2.1
  have h80 := (tailChunk_eq (recursiveAlphaBounds 600 1200) 160 80 8).symm.trans proof0.2.2.2.2.2.2.2.2.2.2.1
  have h88 := (tailChunk_eq (recursiveAlphaBounds 600 1200) 160 88 8).symm.trans proof0.2.2.2.2.2.2.2.2.2.2.2.1
  have h96 := (tailChunk_eq (recursiveAlphaBounds 600 1200) 160 96 8).symm.trans proof0.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h104 := (tailChunk_eq (recursiveAlphaBounds 600 1200) 160 104 8).symm.trans proof0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h112 := (tailChunk_eq (recursiveAlphaBounds 600 1200) 160 112 8).symm.trans proof0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h120 := (tailChunk_eq (recursiveAlphaBounds 600 1200) 160 120 8).symm.trans proof0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h128 := (tailChunk_eq (recursiveAlphaBounds 600 1200) 160 128 8).symm.trans proof0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h136 := (tailChunk_eq (recursiveAlphaBounds 600 1200) 160 136 8).symm.trans proof0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h144 := (tailChunk_eq (recursiveAlphaBounds 600 1200) 160 144 8).symm.trans proof0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h152 := (tailChunk_eq (recursiveAlphaBounds 600 1200) 160 152 8).symm.trans proof0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero,
    h0, h8, h16, h24, h32, h40, h48, h56, h64, h72, h80, h88, h96, h104, h112, h120, h128, h136, h144, h152]
  all_goals decide +kernel

set_option maxRecDepth 10000 in
private theorem cellData600 : Landau.recursiveCellData 1200 300 160 600 =
    ⟨428612994938, 447225414755, 1378889178695⟩ := by
  dsimp only [Landau.recursiveCellData]
  have hcut : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 600) ∨ 1200 ≤ 600 + 1) := by decide
  have hwidth : 4 * 1200 + 5 * 600 - 3 ≠ 0 := by decide
  rw [if_neg hcut, if_neg hwidth, triple600, tail600] <;> decide +kernel

theorem cell600 : recursiveCertificateDataRange 1200 300 160 600 1 = ⟨428612994938, 447225414755, 1378889178695, 1⟩ := by
  rw [oneCellRange, cellData600] <;> decide +kernel

end Landau.CertificateCells600Through602

import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells496Through511.Reduction
import Conjectures.EmberEdisonNumberTheory.Landau505TailR1to160
import Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299

namespace Landau.CertificateCells496Through511

set_option maxRecDepth 10000 in
private theorem triple505 : weightedTripleLower 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) = 680285729521 := by
  let lengths : List Nat := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 3]
  rw [weightedTripleLower_eq_chunks 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) lengths (by decide)]
  have chunks : chunkSums (fun j => weightedTripleRowTerm 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) (j + 1)) lengths 0 =
      [weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 0 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 8 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 16 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 24 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 32 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 40 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 48 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 56 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 64 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 72 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 80 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 88 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 96 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 104 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 112 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 120 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 128 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 136 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 144 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 152 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 160 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 168 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 176 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 184 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 192 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 200 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 208 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 216 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 224 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 232 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 240 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 248 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 256 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 264 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 272 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 280 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 288 8,
       weightedTripleChunk 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 296 3] := rfl
  rw [chunks]
  have proof := Conjectures.EmberEdisonNumberTheory.Landau505TripleR1to299
  have h0 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 0 8).symm.trans proof.1
  have h8 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 8 8).symm.trans proof.2.1
  have h16 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 16 8).symm.trans proof.2.2.1
  have h24 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 24 8).symm.trans proof.2.2.2.1
  have h32 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 32 8).symm.trans proof.2.2.2.2.1
  have h40 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 40 8).symm.trans proof.2.2.2.2.2.1
  have h48 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 48 8).symm.trans proof.2.2.2.2.2.2.1
  have h56 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 56 8).symm.trans proof.2.2.2.2.2.2.2.1
  have h64 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 64 8).symm.trans proof.2.2.2.2.2.2.2.2.1
  have h72 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 72 8).symm.trans proof.2.2.2.2.2.2.2.2.2.1
  have h80 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 80 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.1
  have h88 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 88 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.1
  have h96 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 96 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h104 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 104 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h112 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 112 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h120 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 120 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h128 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 128 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h136 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 136 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h144 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 144 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h152 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 152 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h160 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 160 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h168 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 168 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h176 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 176 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h184 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 184 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h192 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 192 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h200 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 200 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h208 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 208 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h216 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 216 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h224 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 224 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h232 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 232 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h240 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 240 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h248 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 248 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h256 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 256 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h264 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 264 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h272 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 272 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h280 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 280 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h288 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 288 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h296 := (tripleChunk_eq 1200 300 505 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 505 - 3) (72 * 1200 * 300)) 296 3).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero,
    h0, h8, h16, h24, h32, h40, h48, h56, h64, h72, h80, h88, h96, h104, h112, h120, h128, h136, h144, h152, h160, h168, h176, h184, h192, h200, h208, h216, h224, h232, h240, h248, h256, h264, h272, h280, h288, h296]
  all_goals decide +kernel

set_option maxRecDepth 10000 in
private theorem tail505 : recursiveTailLower (recursiveAlphaBounds 505 1200) 160 = 417780679778 := by
  let lengths : List Nat := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
  rw [recursiveTailLower_eq_chunks (recursiveAlphaBounds 505 1200) 160 lengths (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 505 1200).gammaMin ∧ (recursiveAlphaBounds 505 1200).tauMax < (recursiveAlphaBounds 505 1200).aMin := by decide
  rw [if_pos hguard]
  have chunks : chunkSums (recursiveTailRowLower (recursiveAlphaBounds 505 1200) 160) lengths 0 =
      [recursiveTailChunk (recursiveAlphaBounds 505 1200) 160 0 8,
       recursiveTailChunk (recursiveAlphaBounds 505 1200) 160 8 8,
       recursiveTailChunk (recursiveAlphaBounds 505 1200) 160 16 8,
       recursiveTailChunk (recursiveAlphaBounds 505 1200) 160 24 8,
       recursiveTailChunk (recursiveAlphaBounds 505 1200) 160 32 8,
       recursiveTailChunk (recursiveAlphaBounds 505 1200) 160 40 8,
       recursiveTailChunk (recursiveAlphaBounds 505 1200) 160 48 8,
       recursiveTailChunk (recursiveAlphaBounds 505 1200) 160 56 8,
       recursiveTailChunk (recursiveAlphaBounds 505 1200) 160 64 8,
       recursiveTailChunk (recursiveAlphaBounds 505 1200) 160 72 8,
       recursiveTailChunk (recursiveAlphaBounds 505 1200) 160 80 8,
       recursiveTailChunk (recursiveAlphaBounds 505 1200) 160 88 8,
       recursiveTailChunk (recursiveAlphaBounds 505 1200) 160 96 8,
       recursiveTailChunk (recursiveAlphaBounds 505 1200) 160 104 8,
       recursiveTailChunk (recursiveAlphaBounds 505 1200) 160 112 8,
       recursiveTailChunk (recursiveAlphaBounds 505 1200) 160 120 8,
       recursiveTailChunk (recursiveAlphaBounds 505 1200) 160 128 8,
       recursiveTailChunk (recursiveAlphaBounds 505 1200) 160 136 8,
       recursiveTailChunk (recursiveAlphaBounds 505 1200) 160 144 8,
       recursiveTailChunk (recursiveAlphaBounds 505 1200) 160 152 8] := rfl
  rw [chunks]
  have proof := Conjectures.EmberEdisonNumberTheory.Landau505TailR1to160
  have h0 := (tailChunk_eq (recursiveAlphaBounds 505 1200) 160 0 8).symm.trans proof.1
  have h8 := (tailChunk_eq (recursiveAlphaBounds 505 1200) 160 8 8).symm.trans proof.2.1
  have h16 := (tailChunk_eq (recursiveAlphaBounds 505 1200) 160 16 8).symm.trans proof.2.2.1
  have h24 := (tailChunk_eq (recursiveAlphaBounds 505 1200) 160 24 8).symm.trans proof.2.2.2.1
  have h32 := (tailChunk_eq (recursiveAlphaBounds 505 1200) 160 32 8).symm.trans proof.2.2.2.2.1
  have h40 := (tailChunk_eq (recursiveAlphaBounds 505 1200) 160 40 8).symm.trans proof.2.2.2.2.2.1
  have h48 := (tailChunk_eq (recursiveAlphaBounds 505 1200) 160 48 8).symm.trans proof.2.2.2.2.2.2.1
  have h56 := (tailChunk_eq (recursiveAlphaBounds 505 1200) 160 56 8).symm.trans proof.2.2.2.2.2.2.2.1
  have h64 := (tailChunk_eq (recursiveAlphaBounds 505 1200) 160 64 8).symm.trans proof.2.2.2.2.2.2.2.2.1
  have h72 := (tailChunk_eq (recursiveAlphaBounds 505 1200) 160 72 8).symm.trans proof.2.2.2.2.2.2.2.2.2.1
  have h80 := (tailChunk_eq (recursiveAlphaBounds 505 1200) 160 80 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.1
  have h88 := (tailChunk_eq (recursiveAlphaBounds 505 1200) 160 88 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.1
  have h96 := (tailChunk_eq (recursiveAlphaBounds 505 1200) 160 96 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h104 := (tailChunk_eq (recursiveAlphaBounds 505 1200) 160 104 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h112 := (tailChunk_eq (recursiveAlphaBounds 505 1200) 160 112 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h120 := (tailChunk_eq (recursiveAlphaBounds 505 1200) 160 120 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h128 := (tailChunk_eq (recursiveAlphaBounds 505 1200) 160 128 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h136 := (tailChunk_eq (recursiveAlphaBounds 505 1200) 160 136 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h144 := (tailChunk_eq (recursiveAlphaBounds 505 1200) 160 144 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h152 := (tailChunk_eq (recursiveAlphaBounds 505 1200) 160 152 8).symm.trans proof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero,
    h0, h8, h16, h24, h32, h40, h48, h56, h64, h72, h80, h88, h96, h104, h112, h120, h128, h136, h144, h152]
  all_goals decide +kernel

set_option maxRecDepth 10000 in
private theorem cellData505 : Landau.recursiveCellData 1200 300 160 505 =
    ⟨587761961679, 417780679778, 817523927038⟩ := by
  dsimp only [Landau.recursiveCellData]
  have hcut : ¬ (122 * 12 * 1200 ≤ 100 * (14 * 1200 + 505) ∨ 1200 ≤ 505 + 1) := by decide
  have hwidth : 4 * 1200 + 5 * 505 - 3 ≠ 0 := by decide
  rw [if_neg hcut, if_neg hwidth, triple505, tail505] <;> decide +kernel

theorem cell505 : recursiveCertificateDataRange 1200 300 160 505 1 = ⟨587761961679, 417780679778, 817523927038, 1⟩ := by
  rw [oneCellRange, cellData505] <;> decide +kernel

end Landau.CertificateCells496Through511

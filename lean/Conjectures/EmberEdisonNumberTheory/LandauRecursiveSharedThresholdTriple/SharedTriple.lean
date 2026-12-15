import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail

/-
SPDX-License-Identifier: Apache-2.0
Reuse the certified fixed-point sieve thresholds in the three-prime evaluator.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau

def weightedRowBoxSumShared (n b i den i1 : Nat) : Nat :=
  let b1 : ExponentCell :=
    { lo := commonBetaNum n b i i1
      hi := commonBetaNum n b i (i1 + 1) }
  (List.range (i1 - 1)).foldl (fun total j =>
    let i2 := j + 1
    let b2 : ExponentCell :=
      { lo := commonBetaNum n b i i2
        hi := commonBetaNum n b i (i2 + 1) }
    let intervals := thirdPrimeLowerIntervalsFast b1 b2
      (commonBetaNum n b i 0) b2.lo
      ((2 * n + i + 1) * 6 * b) ((10 * n - i - 1) * 2 * b) (den / 2)
    let beta3Lower := weightedReciprocalLowerFast intervals den
    let reciprocalB1B2 := floorScaled (den * den) (b1.hi * b2.hi)
    total + mulDown beta3Lower reciprocalB1B2) 0

theorem weightedRowBoxSumShared_eq_fast (n b i den i1 : Nat) :
    weightedRowBoxSumShared n b i den i1 = weightedRowBoxSumFast n b i den i1 := by
  unfold weightedRowBoxSumShared weightedRowBoxSumFast
  simp only [thirdPrimeLowerIntervalsFast_eq]

theorem weightedRowBoxSumShared_eq (n b i den i1 : Nat) :
    weightedRowBoxSumShared n b i den i1 = weightedRowBoxSum n b i den i1 :=
  Eq.trans (weightedRowBoxSumShared_eq_fast n b i den i1)
    (weightedRowBoxSumFast_eq n b i den i1)

def weightedTripleRowTermShared (n b i den commonWidthLower i1 : Nat) : Nat :=
  mulDown (mulDown commonWidthLower commonWidthLower)
    (weightedRowBoxSumShared n b i den i1)

theorem weightedTripleRowTermShared_eq_fast
    (n b i den commonWidthLower i1 : Nat) :
    weightedTripleRowTermShared n b i den commonWidthLower i1 =
      weightedTripleRowTermFast n b i den commonWidthLower i1 := by
  simp only [weightedTripleRowTermShared, weightedTripleRowTermFast,
    weightedRowBoxSumShared_eq_fast]

theorem weightedTripleRowTermShared_eq
    (n b i den commonWidthLower i1 : Nat) :
    weightedTripleRowTermShared n b i den commonWidthLower i1 =
      weightedTripleRowTerm n b i den commonWidthLower i1 := by
  simp only [weightedTripleRowTermShared, weightedTripleRowTerm,
    weightedRowBoxSumShared_eq]

def weightedTripleChunkShared
    (n b i den commonWidthLower start len : Nat) : Nat :=
  ((List.range len).map
    (fun index =>
      weightedTripleRowTermShared n b i den commonWidthLower
        (start + index + 1))).sum

theorem weightedTripleChunkShared_eq_fast
    (n b i den commonWidthLower start len : Nat) :
    weightedTripleChunkShared n b i den commonWidthLower start len =
      weightedTripleChunkFast n b i den commonWidthLower start len := by
  simp only [weightedTripleChunkShared, weightedTripleChunkFast,
    weightedTripleRowTermShared_eq_fast]

theorem weightedTripleChunkShared_eq
    (n b i den commonWidthLower start len : Nat) :
    weightedTripleChunkShared n b i den commonWidthLower start len =
      weightedTripleChunk n b i den commonWidthLower start len :=
  Eq.trans (weightedTripleChunkShared_eq_fast n b i den commonWidthLower start len)
    (weightedTripleChunkFast_eq n b i den commonWidthLower start len)

theorem weightedTripleLower_eq_chunksShared
    (n b i den commonWidthLower : Nat) (lens : List Nat)
    (hlens : lens.sum = b - 1) :
    weightedTripleLower n b i den commonWidthLower =
      (chunkSums
        (fun index =>
          weightedTripleRowTermShared n b i den commonWidthLower (index + 1))
        lens 0).sum := by
  rw [weightedTripleLower_eq_chunksFast n b i den commonWidthLower lens hlens]
  have hfun :
      (fun index => weightedTripleRowTermFast n b i den commonWidthLower (index + 1)) =
        (fun index => weightedTripleRowTermShared n b i den commonWidthLower (index + 1)) := by
    funext index
    exact (weightedTripleRowTermShared_eq_fast n b i den commonWidthLower (index + 1)).symm
  rw [hfun]


end Landau

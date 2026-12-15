import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastWeightedTriple.FasterCoveringWeight
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple

/-
SPDX-License-Identifier: Apache-2.0
Merge-sort ordering of the weighted interval endpoints.

`Landau.sortNats` is an insertion sort, so ordering the endpoints of the
weighted intervals costs quadratic time in the number of endpoints.  This
module replaces that step by `List.mergeSort`, a stable merge sort, and
proves that the endpoint list it produces is *exactly* the list produced by
`Landau.sortNats` -- as a list, not merely up to permutation, so repeated
endpoints keep the positions they had before.  The weighted reciprocal
lower bound and the three-prime chunk computed from it are therefore
unchanged, while the ordering step drops from `O(m^2)` to `O(m log m)`.

Intended module path:
`Conjectures.EmberEdisonNumberTheory.LandauRecursiveMergeSortWeightedTriple.MergeSortWeightedTriple`

Upstream reference:
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau

/-! ### `sortNats` is the generic insertion sort on `Nat` -/

/-- `insertNat` coincides with `List.orderedInsert` for the natural order:
both insert an element in front of the first entry that is at least as
large. -/
theorem insertNat_eq_orderedInsert (x : Nat) (l : List Nat) :
    insertNat x l = List.orderedInsert (· ≤ ·) x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    show (if x ≤ y then x :: y :: ys else y :: insertNat x ys) =
      List.orderedInsert (· ≤ ·) x (y :: ys)
    by_cases h : x ≤ y
    · rw [ite_eq_left h, List.orderedInsert_cons, ite_eq_left h]
    · rw [ite_eq_right h, List.orderedInsert_cons, ite_eq_right h, ih]

/-- The two insertion functions agree, hence `sortNats` is the generic
`List.insertionSort` on the natural order. -/
theorem insertNat_eq_orderedInsertFn :
    (insertNat : Nat → List Nat → List Nat) = List.orderedInsert (· ≤ ·) := by
  funext x l
  exact insertNat_eq_orderedInsert x l

/-- `sortNats` is `List.insertionSort` for `· ≤ ·`. -/
theorem sortNats_eq_insertionSort (l : List Nat) :
    sortNats l = List.insertionSort (· ≤ ·) l := by
  show l.foldr insertNat [] = l.foldr (List.orderedInsert (· ≤ ·)) []
  rw [insertNat_eq_orderedInsertFn]

/-- `List.mergeSort` and `List.insertionSort` return the same list, so the
endpoint list of `sortNats` may be computed by the stable merge sort
instead.  This is an equality of lists, not of permutations. -/
theorem sortNats_eq_mergeSort (l : List Nat) :
    sortNats l = List.mergeSort l ((· ≤ ·) · ·) := by
  rw [sortNats_eq_insertionSort]
  exact (List.mergeSort_eq_insertionSort (· ≤ ·) l).symm

/-! ### The merge-sorted endpoint list -/

/-- The endpoints of the weighted intervals, ordered by the stable merge
sort. -/
def sortedEndpointsMerge (xs : List WeightedInterval) : List Nat :=
  List.mergeSort (xs.flatMap fun x => [x.lo, x.hi]) ((· ≤ ·) · ·)

/-- The merge-sorted endpoint list is elementwise the endpoint list of
`sortNats`; repeated endpoints keep their positions. -/
theorem sortedEndpointsMerge_eq (xs : List WeightedInterval) :
    sortedEndpointsMerge xs = sortNats (xs.flatMap fun x => [x.lo, x.hi]) := by
  unfold sortedEndpointsMerge
  exact (sortNats_eq_mergeSort _).symm

/-- In particular the multiplicities of the repeated endpoints agree. -/
theorem sortedEndpointsMerge_count (xs : List WeightedInterval) (v : Nat) :
    (sortedEndpointsMerge xs).count v =
      (sortNats (xs.flatMap fun x => [x.lo, x.hi])).count v :=
  congrArg (fun l => l.count v) (sortedEndpointsMerge_eq xs)

/-! ### The weighted reciprocal lower bound with merge-sorted endpoints -/

/-- Lower fixed-point sum for the pointwise maximum of finitely many
weighted reciprocal-square intervals, with the endpoints ordered by the
merge sort.  The cheap cutoff `maxIntervalWeight xs` and the early
termination of `weightedSegmentsLowerFast` are the ones of
`weightedReciprocalLowerFast`; only the ordering step changes. -/
def weightedReciprocalLowerMerge (xs : List WeightedInterval) (den : Nat) : Nat :=
  let limit := maxIntervalWeight xs
  let xsRev := xs.reverse
  let endpoints := sortedEndpointsMerge xs
  match endpoints with
  | [] => 0
  | first :: rest => weightedSegmentsLowerFast limit xsRev den first rest

/-- The merge-sorted variant computes the same value as the fast variant. -/
theorem weightedReciprocalLowerMerge_eq_fast (xs : List WeightedInterval) (den : Nat) :
    weightedReciprocalLowerMerge xs den = weightedReciprocalLowerFast xs den := by
  unfold weightedReciprocalLowerMerge weightedReciprocalLowerFast
  rw [sortedEndpointsMerge_eq] <;> rfl

/-- The merge-sorted variant computes the same value as the original
`weightedReciprocalLower`. -/
theorem weightedReciprocalLowerMerge_eq (xs : List WeightedInterval) (den : Nat) :
    weightedReciprocalLowerMerge xs den = weightedReciprocalLower xs den :=
  (weightedReciprocalLowerMerge_eq_fast xs den).trans
    (weightedReciprocalLowerFast_eq xs den)

/-! ### The three-prime chunk with merge-sorted endpoints -/

/-- The row box sum with merge-sorted endpoints. -/
def weightedRowBoxSumMerge (n b i den i1 : Nat) : Nat :=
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
    let beta3Lower := weightedReciprocalLowerMerge intervals den
    let reciprocalB1B2 := floorScaled (den * den) (b1.hi * b2.hi)
    total + mulDown beta3Lower reciprocalB1B2) 0

/-- The merge-sorted row box sum agrees with the shared one. -/
theorem weightedRowBoxSumMerge_eq_shared (n b i den i1 : Nat) :
    weightedRowBoxSumMerge n b i den i1 = weightedRowBoxSumShared n b i den i1 := by
  have h : weightedReciprocalLowerMerge = weightedReciprocalLowerFast := by
    funext xs den
    exact weightedReciprocalLowerMerge_eq_fast xs den
  unfold weightedRowBoxSumMerge weightedRowBoxSumShared
  rw [h]

/-- The merge-sorted row term. -/
def weightedTripleRowTermMerge (n b i den commonWidthLower i1 : Nat) : Nat :=
  mulDown (mulDown commonWidthLower commonWidthLower)
    (weightedRowBoxSumMerge n b i den i1)

/-- The merge-sorted row term agrees with the shared one. -/
theorem weightedTripleRowTermMerge_eq_shared
    (n b i den commonWidthLower i1 : Nat) :
    weightedTripleRowTermMerge n b i den commonWidthLower i1 =
      weightedTripleRowTermShared n b i den commonWidthLower i1 := by
  unfold weightedTripleRowTermMerge weightedTripleRowTermShared
  rw [weightedRowBoxSumMerge_eq_shared]

/-- The three-prime chunk with merge-sorted endpoints. -/
def weightedTripleChunkMerge
    (n b i den commonWidthLower start len : Nat) : Nat :=
  ((List.range len).map
    (fun index =>
      weightedTripleRowTermMerge n b i den commonWidthLower
        (start + index + 1))).sum

/-- The merge-sorted chunk agrees with the shared chunk for all parameters. -/
theorem weightedTripleChunkMerge_eq_shared
    (n b i den commonWidthLower start len : Nat) :
    weightedTripleChunkMerge n b i den commonWidthLower start len =
      weightedTripleChunkShared n b i den commonWidthLower start len := by
  unfold weightedTripleChunkMerge weightedTripleChunkShared
  have h :
      (fun index =>
        weightedTripleRowTermMerge n b i den commonWidthLower (start + index + 1)) =
        (fun index =>
          weightedTripleRowTermShared n b i den commonWidthLower (start + index + 1)) := by
    funext index
    exact weightedTripleRowTermMerge_eq_shared n b i den commonWidthLower (start + index + 1)
  rw [h]

/-- The merge-sorted chunk agrees with the fast chunk for all parameters. -/
theorem weightedTripleChunkMerge_eq_fast
    (n b i den commonWidthLower start len : Nat) :
    weightedTripleChunkMerge n b i den commonWidthLower start len =
      weightedTripleChunkFast n b i den commonWidthLower start len :=
  Eq.trans (weightedTripleChunkMerge_eq_shared n b i den commonWidthLower start len)
    (weightedTripleChunkShared_eq_fast n b i den commonWidthLower start len)

/-- The merge-sorted chunk agrees with the original chunk for all
parameters. -/
theorem weightedTripleChunkMerge_eq
    (n b i den commonWidthLower start len : Nat) :
    weightedTripleChunkMerge n b i den commonWidthLower start len =
      weightedTripleChunk n b i den commonWidthLower start len :=
  Eq.trans (weightedTripleChunkMerge_eq_shared n b i den commonWidthLower start len)
    (weightedTripleChunkShared_eq n b i den commonWidthLower start len)

end Landau

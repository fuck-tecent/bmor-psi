import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSortedEndpointSweep.SortedEndpoints
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple

/-
SPDX-License-Identifier: Apache-2.0
Three-prime row evaluator with merged sorted endpoints.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau

/-- The row box sum with the sweep evaluator. -/
def weightedRowBoxSumSortedSweep (n b i den i1 : Nat) : Nat :=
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
    let beta3Lower := weightedReciprocalLowerSweepSorted intervals den
    let reciprocalB1B2 := floorScaled (den * den) (b1.hi * b2.hi)
    total + mulDown beta3Lower reciprocalB1B2) 0

/-- The sweep row box sum agrees with the shared one. -/
theorem weightedRowBoxSumSortedSweep_eq_shared (n b i den i1 : Nat) :
    weightedRowBoxSumSortedSweep n b i den i1 = weightedRowBoxSumShared n b i den i1 := by
  have h : weightedReciprocalLowerSweepSorted = weightedReciprocalLowerFast := by
    funext xs den
    exact weightedReciprocalLowerSweepSorted_eq xs den
  unfold weightedRowBoxSumSortedSweep weightedRowBoxSumShared
  rw [h]

/-- The row term with the sweep evaluator. -/
def weightedTripleRowTermSortedSweep (n b i den commonWidthLower i1 : Nat) : Nat :=
  mulDown (mulDown commonWidthLower commonWidthLower)
    (weightedRowBoxSumSortedSweep n b i den i1)

/-- The sweep row term agrees with the shared one. -/
theorem weightedTripleRowTermSortedSweep_eq_shared
    (n b i den commonWidthLower i1 : Nat) :
    weightedTripleRowTermSortedSweep n b i den commonWidthLower i1 =
      weightedTripleRowTermShared n b i den commonWidthLower i1 := by
  unfold weightedTripleRowTermSortedSweep weightedTripleRowTermShared
  rw [weightedRowBoxSumSortedSweep_eq_shared]

/-- The three-prime chunk with the sweep evaluator. -/
def weightedTripleChunkSortedSweep
    (n b i den commonWidthLower start len : Nat) : Nat :=
  ((List.range len).map
    (fun index =>
      weightedTripleRowTermSortedSweep n b i den commonWidthLower
        (start + index + 1))).sum

/-- The sweep chunk agrees with the shared chunk for all parameters. -/
theorem weightedTripleChunkSortedSweep_eq_shared
    (n b i den commonWidthLower start len : Nat) :
    weightedTripleChunkSortedSweep n b i den commonWidthLower start len =
      weightedTripleChunkShared n b i den commonWidthLower start len := by
  unfold weightedTripleChunkSortedSweep weightedTripleChunkShared
  have h :
      (fun index =>
        weightedTripleRowTermSortedSweep n b i den commonWidthLower (start + index + 1)) =
        (fun index =>
          weightedTripleRowTermShared n b i den commonWidthLower (start + index + 1)) := by
    funext index
    exact weightedTripleRowTermSortedSweep_eq_shared n b i den commonWidthLower (start + index + 1)
  rw [h]

/-- The sweep chunk agrees with the fast chunk for all parameters. -/
theorem weightedTripleChunkSortedSweep_eq_fast
    (n b i den commonWidthLower start len : Nat) :
    weightedTripleChunkSortedSweep n b i den commonWidthLower start len =
      weightedTripleChunkFast n b i den commonWidthLower start len :=
  Eq.trans (weightedTripleChunkSortedSweep_eq_shared n b i den commonWidthLower start len)
    (weightedTripleChunkShared_eq_fast n b i den commonWidthLower start len)

/-- The sweep chunk agrees with the original chunk for all parameters. -/
theorem weightedTripleChunkSortedSweep_eq
    (n b i den commonWidthLower start len : Nat) :
    weightedTripleChunkSortedSweep n b i den commonWidthLower start len =
      weightedTripleChunk n b i den commonWidthLower start len :=
  Eq.trans (weightedTripleChunkSortedSweep_eq_shared n b i den commonWidthLower start len)
    (weightedTripleChunkShared_eq n b i den commonWidthLower start len)

end Landau

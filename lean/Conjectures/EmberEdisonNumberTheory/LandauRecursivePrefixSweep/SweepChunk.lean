import Conjectures.EmberEdisonNumberTheory.LandauRecursivePrefixSweep.PrefixSweep

/-
Optional wiring: the initial segment-sweep evaluator inside the archived shared
three-prime chunk `weightedTripleChunkShared`.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean

This file is independent of `PrefixSweep.lean`: it only adds chunk level
definitions built on `weightedReciprocalLowerSweep` and their equalities with
the archived `weightedRowBoxSumShared`, `weightedTripleRowTermShared` and
`weightedTripleChunkShared`.  Every proof is the one of the archived
merge-sort module with `weightedReciprocalLowerMerge` replaced by
`weightedReciprocalLowerSweep`.

Intended module path:
`Conjectures.EmberEdisonNumberTheory.LandauRecursivePrefixSweep.SweepChunk`
-/

namespace Landau

/-- The row box sum with the sweep evaluator. -/
def weightedRowBoxSumSweep (n b i den i1 : Nat) : Nat :=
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
    let beta3Lower := weightedReciprocalLowerSweep intervals den
    let reciprocalB1B2 := floorScaled (den * den) (b1.hi * b2.hi)
    total + mulDown beta3Lower reciprocalB1B2) 0

/-- The sweep row box sum agrees with the shared one. -/
theorem weightedRowBoxSumSweep_eq_shared (n b i den i1 : Nat) :
    weightedRowBoxSumSweep n b i den i1 = weightedRowBoxSumShared n b i den i1 := by
  have h : weightedReciprocalLowerSweep = weightedReciprocalLowerFast := by
    funext xs den
    exact weightedReciprocalLowerSweep_eq xs den
  unfold weightedRowBoxSumSweep weightedRowBoxSumShared
  rw [h]

/-- The row term with the sweep evaluator. -/
def weightedTripleRowTermSweep (n b i den commonWidthLower i1 : Nat) : Nat :=
  mulDown (mulDown commonWidthLower commonWidthLower)
    (weightedRowBoxSumSweep n b i den i1)

/-- The sweep row term agrees with the shared one. -/
theorem weightedTripleRowTermSweep_eq_shared
    (n b i den commonWidthLower i1 : Nat) :
    weightedTripleRowTermSweep n b i den commonWidthLower i1 =
      weightedTripleRowTermShared n b i den commonWidthLower i1 := by
  unfold weightedTripleRowTermSweep weightedTripleRowTermShared
  rw [weightedRowBoxSumSweep_eq_shared]

/-- The three-prime chunk with the sweep evaluator. -/
def weightedTripleChunkSweep
    (n b i den commonWidthLower start len : Nat) : Nat :=
  ((List.range len).map
    (fun index =>
      weightedTripleRowTermSweep n b i den commonWidthLower
        (start + index + 1))).sum

/-- The sweep chunk agrees with the shared chunk for all parameters. -/
theorem weightedTripleChunkSweep_eq_shared
    (n b i den commonWidthLower start len : Nat) :
    weightedTripleChunkSweep n b i den commonWidthLower start len =
      weightedTripleChunkShared n b i den commonWidthLower start len := by
  unfold weightedTripleChunkSweep weightedTripleChunkShared
  have h :
      (fun index =>
        weightedTripleRowTermSweep n b i den commonWidthLower (start + index + 1)) =
        (fun index =>
          weightedTripleRowTermShared n b i den commonWidthLower (start + index + 1)) := by
    funext index
    exact weightedTripleRowTermSweep_eq_shared n b i den commonWidthLower (start + index + 1)
  rw [h]

/-- The sweep chunk agrees with the fast chunk for all parameters. -/
theorem weightedTripleChunkSweep_eq_fast
    (n b i den commonWidthLower start len : Nat) :
    weightedTripleChunkSweep n b i den commonWidthLower start len =
      weightedTripleChunkFast n b i den commonWidthLower start len :=
  Eq.trans (weightedTripleChunkSweep_eq_shared n b i den commonWidthLower start len)
    (weightedTripleChunkShared_eq_fast n b i den commonWidthLower start len)

/-- The sweep chunk agrees with the original chunk for all parameters. -/
theorem weightedTripleChunkSweep_eq
    (n b i den commonWidthLower start len : Nat) :
    weightedTripleChunkSweep n b i den commonWidthLower start len =
      weightedTripleChunk n b i den commonWidthLower start len :=
  Eq.trans (weightedTripleChunkSweep_eq_shared n b i den commonWidthLower start len)
    (weightedTripleChunkShared_eq n b i den commonWidthLower start len)

end Landau

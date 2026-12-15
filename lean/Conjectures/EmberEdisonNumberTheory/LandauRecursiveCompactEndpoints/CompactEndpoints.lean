import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSortedEndpointSweep.SortedEndpoints
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple

/-
SPDX-License-Identifier: Apache-2.0
Deduplicate consecutive endpoints before exact fixed-point evaluation.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau

/-! ### Structurally recursive adjacent deduplication -/

/-- Drop every endpoint equal to `prev`, then keep the next distinct one. -/
def dedupFrom (prev : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y = prev then dedupFrom prev ys else y :: dedupFrom y ys

/-- Remove from a list every element equal to its predecessor. -/
def dedupAdjacent : List Nat → List Nat
  | [] => []
  | x :: xs => x :: dedupFrom x xs

theorem dedupAdjacent_cons (x : Nat) (xs : List Nat) :
    dedupAdjacent (x :: xs) = x :: dedupFrom x xs := rfl

/-- Deduplication never invents an endpoint. -/
theorem dedupFrom_mem (prev : Nat) : ∀ (l : List Nat) (z : Nat),
    z ∈ dedupFrom prev l → z ∈ l
  | [], _, h => h
  | y :: ys, z, h => by
    simp only [dedupFrom] at h
    by_cases hy : y = prev
    · simp only [if_pos hy] at h
      exact List.mem_cons.mpr (Or.inr (dedupFrom_mem prev ys z h))
    · simp only [if_neg hy] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (dedupFrom_mem y ys z h))

/-- Deduplication after `prev` keeps a sorted list sorted. -/
theorem dedupFrom_pairwise (prev : Nat) : ∀ (l : List Nat),
    List.Pairwise (· ≤ ·) (prev :: l) → List.Pairwise (· ≤ ·) (dedupFrom prev l)
  | [], _ => List.Pairwise.nil
  | y :: ys, h => by
    have htail : List.Pairwise (· ≤ ·) (y :: ys) := (List.pairwise_cons.mp h).2
    simp only [dedupFrom]
    by_cases hy : y = prev
    · simp only [if_pos hy]
      exact dedupFrom_pairwise prev ys (by simpa only [hy] using htail)
    · simp only [if_neg hy]
      refine List.Pairwise.cons ?_ (dedupFrom_pairwise y ys htail)
      intro z hz
      exact (List.pairwise_cons.mp htail).1 z (dedupFrom_mem y ys z hz)

/-- Adjacent deduplication keeps a sorted list sorted. -/
theorem dedupAdjacent_pairwise : ∀ (l : List Nat),
    List.Pairwise (· ≤ ·) l → List.Pairwise (· ≤ ·) (dedupAdjacent l)
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    simp only [dedupAdjacent]
    refine List.Pairwise.cons ?_ (dedupFrom_pairwise x xs h)
    intro z hz
    exact (List.pairwise_cons.mp h).1 z (dedupFrom_mem x xs z hz)

/-! ### The segment sum ignores repeated endpoints -/

/-- A segment of width zero contributes nothing, so the current endpoint may be
repeated in front of the remaining endpoints. -/
theorem weightedSegmentsLower_dupHead (xs : List WeightedInterval) (den current : Nat)
    (rest : List Nat) :
    weightedSegmentsLower xs den current rest =
      weightedSegmentsLower xs den current (current :: rest) := by
  simp only [weightedSegmentsLower]
  have hlt : ¬ (0 < current ∧ current < current ∧ 0 < maxCoveringWeight xs current current) :=
    fun hc => Nat.lt_irrefl current hc.2.1
  rw [if_neg hlt, Nat.zero_add]

/-- `weightedSegmentsLower` is invariant under dropping the endpoints equal to
`prev`. -/
theorem weightedSegmentsLower_dedupFrom (xs : List WeightedInterval) (den : Nat) :
    ∀ (l : List Nat) (prev : Nat),
      weightedSegmentsLower xs den prev (dedupFrom prev l) = weightedSegmentsLower xs den prev l
  | [], _ => rfl
  | y :: ys, prev => by
    simp only [dedupFrom]
    by_cases hy : y = prev
    · simp only [if_pos hy]
      rw [hy, weightedSegmentsLower_dedupFrom xs den ys prev,
        ← weightedSegmentsLower_dupHead xs den prev ys]
    · simp only [if_neg hy]
      simp only [weightedSegmentsLower]
      rw [weightedSegmentsLower_dedupFrom xs den ys y]

/-- `weightedSegmentsLower` is invariant under removing consecutive duplicate
endpoints. -/
theorem weightedSegmentsLower_dedupAdjacent (xs : List WeightedInterval) (den : Nat) :
    ∀ (l : List Nat) (current : Nat),
      weightedSegmentsLower xs den current (dedupAdjacent (current :: l)) =
        weightedSegmentsLower xs den current (current :: l)
  | l, current => by
    simp only [dedupAdjacent]
    rw [← weightedSegmentsLower_dupHead xs den current (dedupFrom current l),
      weightedSegmentsLower_dedupFrom xs den l current,
      weightedSegmentsLower_dupHead xs den current l]

/-! ### The cursor sweep on deduplicated endpoints -/

/-- The merged endpoints of `sortedEndpointsSweep` without adjacent duplicates. -/
def sortedEndpointsSweepCompact (L : Nat) (thr init : List WeightedInterval) : List Nat :=
  dedupAdjacent (sortedEndpointsSweep L thr init)

/-- Run the existing segment sweep on the deduplicated merged endpoints. -/
def sweepReciprocalLowerCompact (L : Nat) (thr init : List WeightedInterval) (den : Nat) : Nat :=
  match sortedEndpointsSweepCompact L thr init with
  | [] => 0
  | first :: rest => weightedSegmentsSweep init thr den first rest

/-- The deduplicated endpoints are still sorted. -/
theorem sortedEndpointsSweepCompact_sorted (L : Nat) (thr init : List WeightedInterval)
    (h : ChainCommonLeft L thr) :
    List.Pairwise (· ≤ ·) (sortedEndpointsSweepCompact L thr init) := by
  unfold sortedEndpointsSweepCompact
  apply dedupAdjacent_pairwise
  rw [sortedEndpointsSweep_eq L thr init h]
  exact sortNatsFuel_sorted ((thr ++ init).flatMap fun x => [x.lo, x.hi])

/-- The compact sweep returns the value of the sorted-endpoint sweep. -/
theorem sweepReciprocalLowerCompact_eq_sorted (L : Nat) (thr init : List WeightedInterval)
    (den : Nat) (h : ChainCommonLeft L thr) :
    sweepReciprocalLowerCompact L thr init den = sweepReciprocalLowerSorted L thr init den := by
  unfold sweepReciprocalLowerCompact sweepReciprocalLowerSorted sortedEndpointsSweepCompact
  rw [sortedEndpointsSweep_eq L thr init h]
  cases hs : sortNatsFuel ((thr ++ init).flatMap fun x => [x.lo, x.hi]) with
  | nil => rfl
  | cons first rest =>
    have hpair : List.Pairwise (· ≤ ·) (first :: rest) := by
      rw [← hs]
      exact sortNatsFuel_sorted ((thr ++ init).flatMap fun x => [x.lo, x.hi])
    have hpair' : List.Pairwise (· ≤ ·) (first :: dedupFrom first rest) :=
      dedupAdjacent_pairwise (first :: rest) hpair
    change weightedSegmentsSweep init thr den first (dedupFrom first rest) =
      weightedSegmentsSweep init thr den first rest
    rw [weightedSegmentsSweep_eq L init den (dedupFrom first rest) first thr h hpair',
      weightedSegmentsLower_dedupFrom (thr ++ init) den rest first,
      ← weightedSegmentsSweep_eq L init den rest first thr h hpair]

/-- Find the common-left chain, merge its endpoints without adjacent
duplicates, and run the cursor sweep. -/
def weightedReciprocalLowerCompact (xs : List WeightedInterval) (den : Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: _ =>
    let thr := chainOf x.lo xs
    sweepReciprocalLowerCompact x.lo thr (xs.drop thr.length) den

/-- The compact evaluator returns the same value as the sorted-endpoint one. -/
theorem weightedReciprocalLowerCompact_eq_sweepSorted (xs : List WeightedInterval) (den : Nat) :
    weightedReciprocalLowerCompact xs den = weightedReciprocalLowerSweepSorted xs den := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    exact sweepReciprocalLowerCompact_eq_sorted x.lo _ _ den
      (chainOf_commonLeft x.lo (x :: rest))

/-- The compact evaluator returns the same fixed-point value as
`weightedReciprocalLowerFast` for every list of weighted intervals and every
denominator. -/
theorem weightedReciprocalLowerCompact_eq_fast (xs : List WeightedInterval) (den : Nat) :
    weightedReciprocalLowerCompact xs den = weightedReciprocalLowerFast xs den :=
  (weightedReciprocalLowerCompact_eq_sweepSorted xs den).trans
    (weightedReciprocalLowerSweepSorted_eq xs den)

/-- The same equality against the original `weightedReciprocalLower`. -/
theorem weightedReciprocalLowerCompact_eq_lower (xs : List WeightedInterval) (den : Nat) :
    weightedReciprocalLowerCompact xs den = weightedReciprocalLower xs den :=
  (weightedReciprocalLowerCompact_eq_fast xs den).trans (weightedReciprocalLowerFast_eq xs den)

/-- A certificate can check the chain, the deduplicated merged endpoints, and
the sweep separately. -/
theorem weightedReciprocalLowerFast_eq_of_compactSweep
    (intervals thr init : List WeightedInterval) (den L : Nat)
    (firstEndpoint : Nat) (remainingEndpoints : List Nat) (value : Nat)
    (hsplit : intervals = thr ++ init)
    (hcheck : chainCommonLeftB L thr = true)
    (hendpoints : sortedEndpointsSweepCompact L thr init = firstEndpoint :: remainingEndpoints)
    (hsweep : weightedSegmentsSweep init thr den firstEndpoint remainingEndpoints = value) :
    weightedReciprocalLowerFast intervals den = value := by
  rw [hsplit, ← sweepReciprocalLower_eq_fast_of_check L thr init den hcheck,
    ← sweepReciprocalLowerSorted_eq_sweep L thr init den (chainCommonLeftB_sound L thr hcheck),
    ← sweepReciprocalLowerCompact_eq_sorted L thr init den (chainCommonLeftB_sound L thr hcheck)]
  unfold sweepReciprocalLowerCompact
  rw [hendpoints]
  exact hsweep

/-! ### The three-prime row and chunk with the compact evaluator -/

/-- The row box sum with the compact sweep evaluator. -/
def weightedRowBoxSumCompact (n b i den i1 : Nat) : Nat :=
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
    let beta3Lower := weightedReciprocalLowerCompact intervals den
    let reciprocalB1B2 := floorScaled (den * den) (b1.hi * b2.hi)
    total + mulDown beta3Lower reciprocalB1B2) 0

/-- The compact row box sum agrees with the shared one. -/
theorem weightedRowBoxSumCompact_eq_shared (n b i den i1 : Nat) :
    weightedRowBoxSumCompact n b i den i1 = weightedRowBoxSumShared n b i den i1 := by
  have h : weightedReciprocalLowerCompact = weightedReciprocalLowerFast := by
    funext xs den
    exact weightedReciprocalLowerCompact_eq_fast xs den
  unfold weightedRowBoxSumCompact weightedRowBoxSumShared
  rw [h]

/-- The row term with the compact sweep evaluator. -/
def weightedTripleRowTermCompact (n b i den commonWidthLower i1 : Nat) : Nat :=
  mulDown (mulDown commonWidthLower commonWidthLower)
    (weightedRowBoxSumCompact n b i den i1)

/-- The compact row term agrees with the shared one. -/
theorem weightedTripleRowTermCompact_eq_shared
    (n b i den commonWidthLower i1 : Nat) :
    weightedTripleRowTermCompact n b i den commonWidthLower i1 =
      weightedTripleRowTermShared n b i den commonWidthLower i1 := by
  unfold weightedTripleRowTermCompact weightedTripleRowTermShared
  rw [weightedRowBoxSumCompact_eq_shared]

/-- The three-prime chunk with the compact sweep evaluator. -/
def weightedTripleChunkCompact
    (n b i den commonWidthLower start len : Nat) : Nat :=
  ((List.range len).map
    (fun index =>
      weightedTripleRowTermCompact n b i den commonWidthLower
        (start + index + 1))).sum

/-- The compact chunk agrees with the shared chunk for all parameters. -/
theorem weightedTripleChunkCompact_eq_shared
    (n b i den commonWidthLower start len : Nat) :
    weightedTripleChunkCompact n b i den commonWidthLower start len =
      weightedTripleChunkShared n b i den commonWidthLower start len := by
  unfold weightedTripleChunkCompact weightedTripleChunkShared
  have h :
      (fun index =>
        weightedTripleRowTermCompact n b i den commonWidthLower (start + index + 1)) =
        (fun index =>
          weightedTripleRowTermShared n b i den commonWidthLower (start + index + 1)) := by
    funext index
    exact weightedTripleRowTermCompact_eq_shared n b i den commonWidthLower (start + index + 1)
  rw [h]

/-- The compact chunk agrees with the fast chunk for all parameters. -/
theorem weightedTripleChunkCompact_eq_fast
    (n b i den commonWidthLower start len : Nat) :
    weightedTripleChunkCompact n b i den commonWidthLower start len =
      weightedTripleChunkFast n b i den commonWidthLower start len :=
  Eq.trans (weightedTripleChunkCompact_eq_shared n b i den commonWidthLower start len)
    (weightedTripleChunkShared_eq_fast n b i den commonWidthLower start len)

/-- The compact chunk agrees with the original chunk for all parameters. -/
theorem weightedTripleChunkCompact_eq
    (n b i den commonWidthLower start len : Nat) :
    weightedTripleChunkCompact n b i den commonWidthLower start len =
      weightedTripleChunk n b i den commonWidthLower start len :=
  Eq.trans (weightedTripleChunkCompact_eq_shared n b i den commonWidthLower start len)
    (weightedTripleChunkShared_eq n b i den commonWidthLower start len)

end Landau

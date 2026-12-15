import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastWeightedTriple.FasterCoveringWeight
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveMergeSortWeightedTriple.MergeSortWeightedTriple
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveStructuralSortWeightedTriple.StructuralSortWeightedTriple

/-
Kernel-reducible evaluation of the Landau three-prime row with a monotone cursor.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean

`weightedReciprocalLowerSweep` is a structurally recursive evaluator for
`weightedReciprocalLowerFast`.  Every function it uses recurses structurally on
a list, so the kernel reduces it with plain `List.rec` steps.  For a list whose
head-initial part shares one left endpoint, has ascending right endpoints and
non-increasing weights, the evaluator

* strips that part with `chainOf`,
* moves the intervals whose right endpoint is below the current segment out of
  the list head with `dropExpired`, while the sorted endpoints grow,
* reads one candidate maximum weight from the remaining head with
  `cursorWeight`,
* computes the other candidate from the short remaining list with the original
  `maxCoveringWeight`,
* and rounds every non-zero-width segment with the original `floorScaled`,
  `ceilScaled` and `mulDown`; segments of zero width are skipped as before.

Moving the cursor forward is only sound when the endpoints grow: for the
segment `[current, next]` followed by the endpoints `rest`, the theorem
`weightedSegmentsSweep_eq` assumes `(current :: rest).Pairwise (· ≤ ·)`.  The
key step is `maxCoveringWeight_dropExpired_of_le`: as soon as `next ≤ hi`,
dropping the intervals whose right endpoint is below `next` does not change the
covering weight of `[lo, hi]`.  The endpoints come from `sortNats`, which is
sorted by `sortNats_pairwise` (`sortNats_eq_mergeSort` and
`List.pairwise_mergeSort'`), so `weightedReciprocalLowerSweep_eq` proves
equality with `weightedReciprocalLowerFast` for every list of weighted
intervals and every denominator, with no extra hypothesis.  Every fixed-point
output digit is therefore preserved.

`sweepReciprocalLower` is the same evaluator for an explicit decomposition
`thr ++ init`; the hypothesis `chainCommonLeftB L thr = true` of
`weightedReciprocalLowerFast_eq_of_sweep` is a kernel-checkable Boolean test.

Intended module path:
`Conjectures.EmberEdisonNumberTheory.LandauRecursivePrefixSweep.PrefixSweep`
-/

namespace Landau

/-! ### Monotone cursor -/

/-- Weight read from the head of the cursor list; zero when that head starts
to the right of the current segment. -/
def cursorWeight (current : Nat) : List WeightedInterval → Nat
  | [] => 0
  | x :: _ => if x.lo ≤ current then x.weight else 0

/-- Remove from the head of the list every interval whose right endpoint is
below `hi`. -/
def dropExpired (hi : Nat) : List WeightedInterval → List WeightedInterval
  | [] => []
  | x :: rest => if hi ≤ x.hi then x :: rest else dropExpired hi rest

theorem maxCoveringWeight_cons_of_expired (x : WeightedInterval) (rest : List WeightedInterval)
    (lo hi : Nat) (h : ¬ hi ≤ x.hi) :
    maxCoveringWeight (x :: rest) lo hi = maxCoveringWeight rest lo hi := by
  unfold maxCoveringWeight
  simp only [List.foldl_cons]
  rw [ite_eq_right (fun hc : x.lo ≤ lo ∧ hi ≤ x.hi => h hc.2)]

theorem maxCoveringWeight_cons_of_not_lo (x : WeightedInterval) (rest : List WeightedInterval)
    (lo hi : Nat) (h : ¬ x.lo ≤ lo) :
    maxCoveringWeight (x :: rest) lo hi = maxCoveringWeight rest lo hi := by
  unfold maxCoveringWeight
  simp only [List.foldl_cons]
  rw [ite_eq_right (fun hc : x.lo ≤ lo ∧ hi ≤ x.hi => h hc.1)]

theorem maxCoveringWeight_eq_zero_of_not_lo (lo hi : Nat) :
    ∀ (xs : List WeightedInterval), (∀ x ∈ xs, ¬ x.lo ≤ lo) → maxCoveringWeight xs lo hi = 0
  | [], _ => rfl
  | x :: rest, h => by
    rw [maxCoveringWeight_cons_of_not_lo x rest lo hi (h x (List.mem_cons.mpr (Or.inl rfl)))]
    exact maxCoveringWeight_eq_zero_of_not_lo lo hi rest
      (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))

/-- Same `hi` in the drop and in the segment: the intervals dropped by
`dropExpired hi` end below `hi`, so none of them covers `[lo, hi]`. -/
theorem maxCoveringWeight_dropExpired (xs : List WeightedInterval) (lo hi : Nat) :
    maxCoveringWeight (dropExpired hi xs) lo hi = maxCoveringWeight xs lo hi := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [dropExpired]
    by_cases h : hi ≤ x.hi
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h, ih, maxCoveringWeight_cons_of_expired x rest lo hi h]

/-- The cursor form of the previous lemma: when `next ≤ hi`, the intervals
dropped by `dropExpired next` end below `next ≤ hi`, so none of them covers
`[lo, hi]` and the covering weight is unchanged.  This is the form needed for
the next segment, whose right endpoint is `hi` while the drop was made for
`next`. -/
theorem maxCoveringWeight_dropExpired_of_le (xs : List WeightedInterval) (lo next hi : Nat)
    (h : next ≤ hi) :
    maxCoveringWeight (dropExpired next xs) lo hi = maxCoveringWeight xs lo hi := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [dropExpired]
    by_cases hx : next ≤ x.hi
    · simp only [ite_eq_left hx]
    · simp only [ite_eq_right hx]
      rw [ih, maxCoveringWeight_cons_of_expired x rest lo hi (fun hhi => hx (Nat.le_trans h hhi))]

theorem maxCoveringWeight_append (lo hi : Nat) (xs ys : List WeightedInterval) :
    maxCoveringWeight (xs ++ ys) lo hi =
      max (maxCoveringWeight xs lo hi) (maxCoveringWeight ys lo hi) := by
  unfold maxCoveringWeight
  rw [List.foldl_append, foldl_cover_max lo hi ys
    (xs.foldl (fun answer x => if x.lo ≤ lo ∧ hi ≤ x.hi then max answer x.weight else answer) 0)]

theorem foldl_cover_eq_of_le (lo hi : Nat) :
    ∀ (xs : List WeightedInterval) (a : Nat),
      (∀ x ∈ xs, x.lo ≤ lo ∧ hi ≤ x.hi) → (∀ x ∈ xs, x.weight ≤ a) →
      xs.foldl (fun answer x => if x.lo ≤ lo ∧ hi ≤ x.hi then max answer x.weight else answer) a = a
  | [], _, _, _ => rfl
  | x :: rest, a, hcover, hle => by
    have hx : x.lo ≤ lo ∧ hi ≤ x.hi := hcover x (List.mem_cons.mpr (Or.inl rfl))
    have hw : x.weight ≤ a := hle x (List.mem_cons.mpr (Or.inl rfl))
    simp only [List.foldl_cons]
    rw [ite_eq_left hx, Nat.max_eq_left hw]
    exact foldl_cover_eq_of_le lo hi rest a
      (fun y hy => hcover y (List.mem_cons.mpr (Or.inr hy)))
      (fun y hy => hle y (List.mem_cons.mpr (Or.inr hy)))

/-! ### Common left endpoint, ascending right endpoints, non-increasing weights -/

/-- Adjacent form of the ordering: every later interval has the common left
endpoint `L`, a right endpoint at least the one of `x`, and a weight at most
the one of `x`. -/
def ChainAdj (L : Nat) (x : WeightedInterval) : List WeightedInterval → Prop
  | [] => True
  | y :: rest => x.hi ≤ y.hi ∧ y.weight ≤ x.weight ∧ y.lo = L ∧ ChainAdj L y rest

/-- The list shares the left endpoint `L` and is ordered as in `ChainAdj`. -/
def ChainCommonLeft (L : Nat) : List WeightedInterval → Prop
  | [] => True
  | x :: rest => x.lo = L ∧ ChainAdj L x rest

theorem chainAdj_rel (L : Nat) (x : WeightedInterval) :
    ∀ (rest : List WeightedInterval), ChainAdj L x rest →
      ∀ y ∈ rest, y.lo = L ∧ x.hi ≤ y.hi ∧ y.weight ≤ x.weight
  | [], _, y, hy => False.elim (List.not_mem_nil hy)
  | z :: rest, h, y, hy => by
    simp only [ChainAdj] at h
    rcases h with ⟨hxz, hzw, hzlo, hrest⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hzlo, hxz, hzw⟩
    · obtain ⟨hylo, hzy, hyw⟩ := chainAdj_rel L z rest hrest y hy
      exact ⟨hylo, Nat.le_trans hxz hzy, Nat.le_trans hyw hzw⟩

theorem chainCommonLeft_tail (L : Nat) :
    ∀ (x : WeightedInterval) (rest : List WeightedInterval),
      ChainCommonLeft L (x :: rest) → ChainCommonLeft L rest
  | _, [], _ => True.intro
  | x, y :: rest, h => by
    simp only [ChainCommonLeft, ChainAdj] at h ⊢
    exact ⟨h.2.2.2.1, h.2.2.2.2⟩

theorem chainCommonLeft_dropExpired (L hi : Nat) :
    ∀ (thr : List WeightedInterval),
      ChainCommonLeft L thr → ChainCommonLeft L (dropExpired hi thr)
  | [], _ => True.intro
  | x :: rest, hthr => by
    simp only [dropExpired]
    by_cases h : hi ≤ x.hi
    · simp only [ite_eq_left h]
      exact hthr
    · simp only [ite_eq_right h]
      exact chainCommonLeft_dropExpired L hi rest (chainCommonLeft_tail L x rest hthr)

/-- For intervals with a common left endpoint, ascending right endpoints and
non-increasing weights, the maximum covering weight is the weight of the head
of the cursor list. -/
theorem maxCoveringWeight_cursor (L lo hi : Nat) :
    ∀ (thr : List WeightedInterval), ChainCommonLeft L thr →
      maxCoveringWeight thr lo hi = cursorWeight lo (dropExpired hi thr)
  | [], _ => rfl
  | x :: rest, hthr => by
    simp only [ChainCommonLeft] at hthr
    have hxlo : x.lo = L := hthr.1
    have htail : ChainCommonLeft L rest := chainCommonLeft_tail L x rest hthr
    simp only [dropExpired, cursorWeight]
    by_cases hhi : hi ≤ x.hi
    · simp only [ite_eq_left hhi, cursorWeight]
      by_cases hx : x.lo ≤ lo
      · simp only [ite_eq_left hx, cursorWeight]
        have hcover : ∀ y ∈ x :: rest, y.lo ≤ lo ∧ hi ≤ y.hi := by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨hx, hhi⟩
          · obtain ⟨hylo, hxy, _⟩ := chainAdj_rel L x rest hthr.2 y hy
            have hyl : y.lo ≤ lo := by
              rw [hylo, ← hxlo]
              exact hx
            exact ⟨hyl, Nat.le_trans hhi hxy⟩
        have hle : ∀ y ∈ x :: rest, y.weight ≤ x.weight := by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact Nat.le_refl _
          · obtain ⟨_, _, hyw⟩ := chainAdj_rel L x rest hthr.2 y hy
            exact hyw
        unfold maxCoveringWeight
        simp only [List.foldl_cons]
        have hc : x.lo ≤ lo ∧ hi ≤ x.hi := ⟨hx, hhi⟩
        have h0 : (if x.lo ≤ lo ∧ hi ≤ x.hi then max 0 x.weight else 0) = x.weight := by
          rw [ite_eq_left hc, Nat.zero_max]
        rw [h0]
        exact foldl_cover_eq_of_le lo hi rest x.weight
          (fun y hy => hcover y (List.mem_cons.mpr (Or.inr hy)))
          (fun y hy => hle y (List.mem_cons.mpr (Or.inr hy)))
      · simp only [ite_eq_right hx, cursorWeight]
        have hnone : ∀ y ∈ rest, ¬ y.lo ≤ lo := by
          intro y hy
          obtain ⟨hylo, _, _⟩ := chainAdj_rel L x rest hthr.2 y hy
          intro hle
          have h1 : x.lo ≤ lo := by
            rw [hxlo, ← hylo]
            exact hle
          exact hx h1
        rw [maxCoveringWeight_cons_of_not_lo x rest lo hi hx,
          maxCoveringWeight_eq_zero_of_not_lo lo hi rest hnone]
    · simp only [ite_eq_right hhi, cursorWeight]
      rw [maxCoveringWeight_cons_of_expired x rest lo hi hhi]
      exact maxCoveringWeight_cursor L lo hi rest htail

/-! ### The sweep over the endpoints -/

/-- Every endpoint after the head of a sorted endpoint list is at least the
head; this is the condition under which the next segment may use the cursor
list already shortened for the head. -/
theorem pairwise_le_of_mem {x : Nat} {l : List Nat} (h : List.Pairwise (· ≤ ·) (x :: l)) :
    ∀ e ∈ l, x ≤ e :=
  (List.pairwise_cons.mp h).1

theorem weightedSegmentsLower_congr_of_mem {xs ys : List WeightedInterval} (den : Nat) :
    ∀ (rest : List Nat) (current : Nat),
      (∀ lo hi, hi ∈ rest → maxCoveringWeight xs lo hi = maxCoveringWeight ys lo hi) →
      weightedSegmentsLower xs den current rest = weightedSegmentsLower ys den current rest
  | [], _, _ => rfl
  | next :: rest, current, h => by
    have hw : maxCoveringWeight xs current next = maxCoveringWeight ys current next :=
      h current next (List.mem_cons.mpr (Or.inl rfl))
    simp only [weightedSegmentsLower]
    rw [hw]
    rw [weightedSegmentsLower_congr_of_mem den rest next
      (fun lo hi hhi => h lo hi (List.mem_cons.mpr (Or.inr hhi)))]

/-- Segment sum with a monotone cursor on `thr` and a direct scan of `init`. -/
def weightedSegmentsSweep (init : List WeightedInterval) (thr : List WeightedInterval)
    (den current : Nat) : List Nat → Nat
  | [] => 0
  | next :: rest =>
    let weight :=
      max (cursorWeight current (dropExpired next thr)) (maxCoveringWeight init current next)
    let component :=
      if 0 < current ∧ current < next ∧ 0 < weight then
        mulDown (floorScaled den current - ceilScaled den next) weight
      else 0
    component + weightedSegmentsSweep init (dropExpired next thr) den next rest

/-- The sweep computes the original segment sum when the endpoints grow.  The
hypothesis `(current :: rest).Pairwise (· ≤ ·)` is the one missing in the
previous delivery: without it the segment `[next, hi]` with `hi < next` is
lost, because the cursor list was already shortened for `next`. -/
theorem weightedSegmentsSweep_eq (L : Nat) (init : List WeightedInterval) (den : Nat) :
    ∀ (rest : List Nat) (current : Nat) (thr : List WeightedInterval),
      ChainCommonLeft L thr →
      List.Pairwise (· ≤ ·) (current :: rest) →
      weightedSegmentsSweep init thr den current rest =
        weightedSegmentsLower (thr ++ init) den current rest
  | [], _, _, _, _ => rfl
  | next :: rest, current, thr, hthr, hpair => by
    have hrest : List.Pairwise (· ≤ ·) (next :: rest) := (List.pairwise_cons.mp hpair).2
    have hle : ∀ e ∈ rest, next ≤ e := pairwise_le_of_mem hrest
    have hthr' : ChainCommonLeft L (dropExpired next thr) :=
      chainCommonLeft_dropExpired L next thr hthr
    have hw : maxCoveringWeight (thr ++ init) current next =
        max (cursorWeight current (dropExpired next thr)) (maxCoveringWeight init current next) := by
      rw [maxCoveringWeight_append, maxCoveringWeight_cursor L current next thr hthr]
    have htail : weightedSegmentsLower (dropExpired next thr ++ init) den next rest =
        weightedSegmentsLower (thr ++ init) den next rest :=
      weightedSegmentsLower_congr_of_mem den rest next (fun lo hi hhi => by
        rw [maxCoveringWeight_append, maxCoveringWeight_append,
          maxCoveringWeight_dropExpired_of_le thr lo next hi (hle hi hhi)])
    simp only [weightedSegmentsSweep, weightedSegmentsLower]
    rw [hw, weightedSegmentsSweep_eq L init den rest next (dropExpired next thr) hthr' hrest, htail]

/-! ### Sorted endpoints -/

/-- `sortNats` returns a sorted list, so the sweep hypothesis is automatic. -/
theorem sortNats_pairwise (l : List Nat) : List.Pairwise (· ≤ ·) (sortNats l) := by
  rw [sortNats_eq_mergeSort]
  exact List.pairwise_mergeSort' (· ≤ ·) l

/-! ### The reciprocal lower bound with an explicit decomposition -/

/-- Lower fixed-point sum for the decomposition `thr ++ init`: `thr` is scanned
by the monotone cursor and `init` by the original fold. -/
def sweepReciprocalLower (thr init : List WeightedInterval) (den : Nat) : Nat :=
  match sortNatsFuel ((thr ++ init).flatMap fun x => [x.lo, x.hi]) with
  | [] => 0
  | first :: rest => weightedSegmentsSweep init thr den first rest

theorem sweepReciprocalLower_eq (L : Nat) (thr init : List WeightedInterval) (den : Nat)
    (hsort : ChainCommonLeft L thr) :
    sweepReciprocalLower thr init den = weightedReciprocalLower (thr ++ init) den := by
  unfold sweepReciprocalLower weightedReciprocalLower
  rw [sortNatsFuel_eq_sortNats]
  cases he : sortNats ((thr ++ init).flatMap fun x => [x.lo, x.hi]) with
  | nil => rfl
  | cons first rest =>
    have hpair : List.Pairwise (· ≤ ·) (first :: rest) := by
      rw [← he]
      exact sortNats_pairwise _
    exact weightedSegmentsSweep_eq L init den rest first thr hsort hpair

theorem sweepReciprocalLower_eq_fast (L : Nat) (thr init : List WeightedInterval) (den : Nat)
    (hsort : ChainCommonLeft L thr) :
    sweepReciprocalLower thr init den = weightedReciprocalLowerFast (thr ++ init) den :=
  (sweepReciprocalLower_eq L thr init den hsort).trans
    (weightedReciprocalLowerFast_eq (thr ++ init) den).symm

/-! ### Kernel-checkable Boolean test of the ordering -/

def chainAdjB (L : Nat) (x : WeightedInterval) : List WeightedInterval → Bool
  | [] => true
  | y :: rest => decide (x.hi ≤ y.hi ∧ y.weight ≤ x.weight ∧ y.lo = L) && chainAdjB L y rest

def chainCommonLeftB (L : Nat) : List WeightedInterval → Bool
  | [] => true
  | x :: rest => decide (x.lo = L) && chainAdjB L x rest

theorem chainAdjB_sound (L : Nat) (x : WeightedInterval) : ∀ (rest : List WeightedInterval),
    chainAdjB L x rest = true → ChainAdj L x rest
  | [], _ => True.intro
  | y :: rest, h => by
    simp only [chainAdjB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2.1, h.1.2.2, chainAdjB_sound L y rest h.2⟩

theorem chainCommonLeftB_sound (L : Nat) : ∀ (thr : List WeightedInterval),
    chainCommonLeftB L thr = true → ChainCommonLeft L thr
  | [], _ => True.intro
  | x :: rest, h => by
    simp only [chainCommonLeftB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, chainAdjB_sound L x rest h.2⟩

theorem sweepReciprocalLower_eq_fast_of_check (L : Nat) (thr init : List WeightedInterval)
    (den : Nat) (hcheck : chainCommonLeftB L thr = true) :
    sweepReciprocalLower thr init den = weightedReciprocalLowerFast (thr ++ init) den :=
  sweepReciprocalLower_eq_fast L thr init den (chainCommonLeftB_sound L thr hcheck)

/-- Staged form for a leaf: the interval list is `thr ++ init`, `thr` passes
the Boolean ordering test, the sorted endpoints are the staged ones, and the
sweep evaluates to `value`. -/
theorem weightedReciprocalLowerFast_eq_of_sweep
    (intervals thr init : List WeightedInterval) (den L : Nat)
    (firstEndpoint : Nat) (remainingEndpoints : List Nat) (value : Nat)
    (hsplit : intervals = thr ++ init)
    (hcheck : chainCommonLeftB L thr = true)
    (hendpoints : sortNats (intervals.flatMap fun x => [x.lo, x.hi]) =
      firstEndpoint :: remainingEndpoints)
    (hsweep : weightedSegmentsSweep init thr den firstEndpoint remainingEndpoints = value) :
    weightedReciprocalLowerFast intervals den = value := by
  rw [hsplit, ← sweepReciprocalLower_eq_fast_of_check L thr init den hcheck]
  unfold sweepReciprocalLower
  rw [sortNatsFuel_eq_sortNats]
  rw [hsplit] at hendpoints
  rw [hendpoints]
  exact hsweep

/-! ### Stripping the ordered common-left initial segment -/

/-- Prepend `x` to an ordered common-left chain when that keeps the ordering. -/
def chainCons (L : Nat) (x : WeightedInterval) : List WeightedInterval → List WeightedInterval
  | [] => if x.lo = L then [x] else []
  | y :: thr => if x.lo = L ∧ x.hi ≤ y.hi ∧ y.weight ≤ x.weight then x :: y :: thr else []

/-- Longest head-initial list that shares the left endpoint `L` and is ordered
as in `ChainAdj`. -/
def chainOf (L : Nat) : List WeightedInterval → List WeightedInterval
  | [] => []
  | x :: rest => chainCons L x (chainOf L rest)

theorem chainOf_commonLeft (L : Nat) : ∀ (xs : List WeightedInterval),
    ChainCommonLeft L (chainOf L xs)
  | [] => True.intro
  | x :: rest => by
    have ih := chainOf_commonLeft L rest
    simp only [chainOf]
    generalize chainOf L rest = p at ih ⊢
    rcases p with _ | ⟨y, thr⟩
    · simp only [chainCons]
      by_cases hx : x.lo = L
      · simp only [ite_eq_left hx]
        exact ⟨hx, True.intro⟩
      · simp only [ite_eq_right hx]
        exact True.intro
    · simp only [chainCons]
      by_cases hx : x.lo = L ∧ x.hi ≤ y.hi ∧ y.weight ≤ x.weight
      · simp only [ite_eq_left hx]
        simp only [ChainCommonLeft] at ih
        exact ⟨hx.1, hx.2.1, hx.2.2, ih.1, ih.2⟩
      · simp only [ite_eq_right hx]
        exact True.intro

theorem stripChain_append (L : Nat) : ∀ (xs : List WeightedInterval),
    chainOf L xs ++ xs.drop (chainOf L xs).length = xs
  | [] => rfl
  | x :: rest => by
    have ih := stripChain_append L rest
    simp only [chainOf]
    generalize chainOf L rest = p at ih ⊢
    rcases p with _ | ⟨y, thr⟩
    · simp only [chainCons]
      by_cases hx : x.lo = L
      · simp only [ite_eq_left hx]
        rfl
      · simp only [ite_eq_right hx]
        rfl
    · simp only [chainCons]
      by_cases hx : x.lo = L ∧ x.hi ≤ y.hi ∧ y.weight ≤ x.weight
      · simp only [ite_eq_left hx]
        rw [List.length_cons]
        exact congrArg (fun l => x :: l) ih
      · simp only [ite_eq_right hx]
        rfl

/-- Lower fixed-point sum with the ordered common-left initial segment stripped and
scanned by the monotone cursor. -/
def weightedReciprocalLowerSweep (xs : List WeightedInterval) (den : Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: _ => sweepReciprocalLower (chainOf x.lo xs) (xs.drop (chainOf x.lo xs).length) den

/-- The sweep evaluator returns the same fixed-point value as
`weightedReciprocalLowerFast` for every list of weighted intervals and every
denominator. -/
theorem weightedReciprocalLowerSweep_eq (xs : List WeightedInterval) (den : Nat) :
    weightedReciprocalLowerSweep xs den = weightedReciprocalLowerFast xs den := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    simp only [weightedReciprocalLowerSweep]
    rw [sweepReciprocalLower_eq_fast x.lo (chainOf x.lo (x :: rest))
      ((x :: rest).drop (chainOf x.lo (x :: rest)).length) den
      (chainOf_commonLeft x.lo (x :: rest)),
      stripChain_append x.lo (x :: rest)]

/-- The same equality against the original `weightedReciprocalLower`. -/
theorem weightedReciprocalLowerSweep_eq_lower (xs : List WeightedInterval) (den : Nat) :
    weightedReciprocalLowerSweep xs den = weightedReciprocalLower xs den :=
  (weightedReciprocalLowerSweep_eq xs den).trans (weightedReciprocalLowerFast_eq xs den)

end Landau

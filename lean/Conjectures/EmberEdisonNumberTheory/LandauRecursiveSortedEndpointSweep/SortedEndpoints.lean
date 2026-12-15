import Conjectures.EmberEdisonNumberTheory.LandauRecursivePrefixSweep.PrefixSweep

namespace Landau

/-- Insert all copies of `L` at the first right endpoint at least `L`. -/
private def insertLeftEndpoints (L count : Nat) : List Nat → List Nat
  | [] => List.replicate count L
  | hi :: rest =>
    if L ≤ hi then List.replicate count L ++ (hi :: rest)
    else hi :: insertLeftEndpoints L count rest

private theorem insertLeftEndpoints_perm (L count : Nat) (his : List Nat) :
    (insertLeftEndpoints L count his).Perm (List.replicate count L ++ his) := by
  induction his with
  | nil =>
    simpa only [insertLeftEndpoints, List.append_nil] using
      List.Perm.refl (List.replicate count L)
  | cons hi rest ih =>
    by_cases h : L ≤ hi
    · simpa only [insertLeftEndpoints, if_pos h] using
        List.Perm.refl (List.replicate count L ++ (hi :: rest))
    · rw [insertLeftEndpoints, if_neg h]
      exact (ih.cons hi).trans
        (List.perm_middle (a := hi) (l₁ := List.replicate count L) (l₂ := rest)).symm

private theorem insertLeftEndpoints_sorted (L count : Nat) (his : List Nat)
    (h : his.Pairwise (· ≤ ·)) :
    (insertLeftEndpoints L count his).Pairwise (· ≤ ·) := by
  induction his with
  | nil =>
    exact List.pairwise_replicate.mpr (Or.inr (Nat.le_refl _))
  | cons hi rest ih =>
    obtain ⟨hle, hrest⟩ := List.pairwise_cons.mp h
    by_cases hhi : L ≤ hi
    · rw [insertLeftEndpoints, if_pos hhi, List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (Or.inr (Nat.le_refl _)), h, ?_⟩
      intro x hx y hy
      have hxL : x = L := List.eq_of_mem_replicate hx
      subst x
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hhi
      · exact Nat.le_trans hhi (hle y hy)
    · rw [insertLeftEndpoints, if_neg hhi]
      refine List.Pairwise.cons ?_ (ih hrest)
      intro y hy
      rcases List.mem_append.mp ((insertLeftEndpoints_perm L count rest).mem_iff.mp hy) with
        hy | hy
      · have hyL : y = L := List.eq_of_mem_replicate hy
        subst y
        exact Nat.le_of_not_le hhi
      · exact hle y hy

private theorem commonLeftRightEndpoints_sorted (L : Nat) :
    ∀ (thr : List WeightedInterval), ChainCommonLeft L thr →
      (thr.map WeightedInterval.hi).Pairwise (· ≤ ·)
  | [], _ => List.Pairwise.nil
  | x :: rest, h => by
    simp only [ChainCommonLeft] at h
    rw [List.map_cons]
    refine List.Pairwise.cons ?_
      (commonLeftRightEndpoints_sorted L rest (chainCommonLeft_tail L x rest h))
    intro hi hhi
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hhi
    exact (chainAdj_rel L x rest h.2 y hy).2.1

private theorem commonLeftEndpointRuns_perm (L : Nat) :
    ∀ (thr : List WeightedInterval), ChainCommonLeft L thr →
      (List.replicate thr.length L ++ thr.map WeightedInterval.hi).Perm
        (thr.flatMap fun x => [x.lo, x.hi])
  | [], _ => List.Perm.refl []
  | x :: rest, h => by
    simp only [ChainCommonLeft] at h
    have ih := commonLeftEndpointRuns_perm L rest (chainCommonLeft_tail L x rest h)
    simp only [List.length_cons, List.replicate_succ, List.map_cons, List.cons_append,
      List.flatMap_cons, List.nil_append, h.1]
    exact ((List.perm_middle (a := x.hi) (l₁ := List.replicate rest.length L)
      (l₂ := rest.map WeightedInterval.hi)).trans (ih.cons x.hi)).cons L

/-- Endpoints of a common-left chain, with one copy of `L` per interval. -/
def commonLeftEndpoints (L : Nat) (thr : List WeightedInterval) : List Nat :=
  insertLeftEndpoints L thr.length (thr.map WeightedInterval.hi)

theorem commonLeftEndpoints_sorted (L : Nat) (thr : List WeightedInterval)
    (h : ChainCommonLeft L thr) : (commonLeftEndpoints L thr).Pairwise (· ≤ ·) :=
  insertLeftEndpoints_sorted L thr.length (thr.map WeightedInterval.hi)
    (commonLeftRightEndpoints_sorted L thr h)

theorem commonLeftEndpoints_perm (L : Nat) (thr : List WeightedInterval)
    (h : ChainCommonLeft L thr) :
    (commonLeftEndpoints L thr).Perm (thr.flatMap fun x => [x.lo, x.hi]) :=
  (insertLeftEndpoints_perm L thr.length (thr.map WeightedInterval.hi)).trans
    (commonLeftEndpointRuns_perm L thr h)

/-- Merge the endpoints of the common-left chain with the sorted endpoints of `init`. -/
def sortedEndpointsSweep (L : Nat) (thr init : List WeightedInterval) : List Nat :=
  mergeRuns (commonLeftEndpoints L thr) (sortedEndpointsFuel init)

theorem sortedEndpointsSweep_eq (L : Nat) (thr init : List WeightedInterval)
    (h : ChainCommonLeft L thr) :
    sortedEndpointsSweep L thr init = sortNatsFuel ((thr ++ init).flatMap fun x => [x.lo, x.hi]) := by
  let xs := commonLeftEndpoints L thr
  let ys := sortedEndpointsFuel init
  have hsorted : (mergeRuns xs ys).Pairwise (· ≤ ·) :=
    mergeFuel_sorted (xs.length + ys.length) xs ys (Nat.le_refl _)
      (commonLeftEndpoints_sorted L thr h) (sortNatsFuel_sorted _)
  have hperm : (mergeRuns xs ys).Perm ((thr ++ init).flatMap fun x => [x.lo, x.hi]) := by
    rw [List.flatMap_append]
    exact (mergeFuel_perm (xs.length + ys.length) xs ys (Nat.le_refl _)).trans
      ((commonLeftEndpoints_perm L thr h).append (sortNatsFuel_perm _))
  exact List.Perm.eq_of_pairwise' hsorted (sortNatsFuel_sorted _)
    (hperm.trans (sortNatsFuel_perm _).symm)

/-- Run the existing segment sweep on the merged endpoints. -/
def sweepReciprocalLowerSorted (L : Nat) (thr init : List WeightedInterval) (den : Nat) : Nat :=
  match sortedEndpointsSweep L thr init with
  | [] => 0
  | first :: rest => weightedSegmentsSweep init thr den first rest

theorem sweepReciprocalLowerSorted_eq_sweep (L : Nat) (thr init : List WeightedInterval)
    (den : Nat) (h : ChainCommonLeft L thr) :
    sweepReciprocalLowerSorted L thr init den = sweepReciprocalLower thr init den := by
  unfold sweepReciprocalLowerSorted sweepReciprocalLower
  rw [sortedEndpointsSweep_eq L thr init h] <;> rfl

/-- Find the common-left chain and merge its endpoints before the segment sweep. -/
def weightedReciprocalLowerSweepSorted (xs : List WeightedInterval) (den : Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: _ =>
    let thr := chainOf x.lo xs
    sweepReciprocalLowerSorted x.lo thr (xs.drop thr.length) den

theorem weightedReciprocalLowerSweepSorted_eq_sweep (xs : List WeightedInterval) (den : Nat) :
    weightedReciprocalLowerSweepSorted xs den = weightedReciprocalLowerSweep xs den := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    exact sweepReciprocalLowerSorted_eq_sweep x.lo _ _ den
      (chainOf_commonLeft x.lo (x :: rest))

theorem weightedReciprocalLowerSweepSorted_eq (xs : List WeightedInterval) (den : Nat) :
    weightedReciprocalLowerSweepSorted xs den = weightedReciprocalLowerFast xs den :=
  (weightedReciprocalLowerSweepSorted_eq_sweep xs den).trans
    (weightedReciprocalLowerSweep_eq xs den)

/-- A certificate can check the chain, the merged endpoints, and the sweep separately. -/
theorem weightedReciprocalLowerFast_eq_of_sortedSweep
    (intervals thr init : List WeightedInterval) (den L : Nat)
    (firstEndpoint : Nat) (remainingEndpoints : List Nat) (value : Nat)
    (hsplit : intervals = thr ++ init)
    (hcheck : chainCommonLeftB L thr = true)
    (hendpoints : sortedEndpointsSweep L thr init = firstEndpoint :: remainingEndpoints)
    (hsweep : weightedSegmentsSweep init thr den firstEndpoint remainingEndpoints = value) :
    weightedReciprocalLowerFast intervals den = value := by
  rw [hsplit, ← sweepReciprocalLower_eq_fast_of_check L thr init den hcheck,
    ← sweepReciprocalLowerSorted_eq_sweep L thr init den (chainCommonLeftB_sound L thr hcheck)]
  unfold sweepReciprocalLowerSorted
  rw [hendpoints]
  exact hsweep

end Landau

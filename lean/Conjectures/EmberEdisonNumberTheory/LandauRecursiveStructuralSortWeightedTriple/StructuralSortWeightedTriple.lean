import Conjectures.EmberEdisonNumberTheory.LandauRecursiveMergeSortWeightedTriple.MergeSortWeightedTriple

/-
SPDX-License-Identifier: Apache-2.0
Kernel-reducible ordering of the weighted interval endpoints.

`List.mergeSort` is defined by well-founded recursion, so the kernel cannot
unfold it and `decide` stalls on any numerical certificate that contains it.
This module adds `sortNatsFuel`, a bottom-up merge sort whose inner merge and
whose outer loop are both structurally recursive on a `Nat` fuel, so the
kernel reduces it by plain `Nat.rec`/`List.rec` steps.  Its output is proved
to be sorted and to be *exactly* `Landau.sortNats` -- an equality of lists,
not of permutations, so repeated endpoints keep their multiplicity and the
input list is unchanged.

The fuel sort then takes the place of `List.mergeSort` in the equality chain
of `MergeSortWeightedTriple`, which is why that module is imported.  The
piecewise fixed-point rounding is not touched: the sorted endpoints are fed
to `weightedSegmentsLowerFast` unchanged.

Intended module path:
`Conjectures.EmberEdisonNumberTheory.LandauRecursiveStructuralSortWeightedTriple.StructuralSortWeightedTriple`
-/

namespace Landau

/-! ### A kernel-reducible bottom-up merge sort -/

/-- Merge two runs.  The recursion is structural on the fuel, so the kernel
reduces it by `Nat.rec`; a fuel of `xs.length + ys.length` is enough. -/
def mergeFuel : Nat → List Nat → List Nat → List Nat
  | 0, _, ys => ys
  | fuel + 1, [], ys => ys
  | fuel + 1, x :: xs, [] => x :: xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeFuel fuel xs (y :: ys)
    else y :: mergeFuel fuel (x :: xs) ys

/-- Merge two runs with exactly the fuel the merge needs. -/
def mergeRuns (xs ys : List Nat) : List Nat :=
  mergeFuel (xs.length + ys.length) xs ys

/-- One bottom-up pass: merge the adjacent runs pairwise. -/
def mergePairs : List (List Nat) → List (List Nat)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => mergeRuns a b :: mergePairs rest

/-- Repeated pairwise passes, structurally recursive on the fuel. -/
def mergeAll : Nat → List (List Nat) → List Nat
  | 0, [] => []
  | 0, a :: _ => a
  | fuel + 1, [] => []
  | fuel + 1, [a] => a
  | fuel + 1, a :: b :: rest => mergeAll fuel (mergeRuns a b :: mergePairs rest)

/-- Kernel-reducible counterpart of `sortNats`: start from singleton runs and
merge pairwise for `xs.length` passes. -/
def sortNatsFuel (xs : List Nat) : List Nat :=
  mergeAll xs.length (xs.map (fun x => [x]))

/-- Smoke test that the kernel itself evaluates the entry point: this is the
kind of reduction the numerical certificate relies on. -/
theorem sortNatsFuel_kernel_demo :
    sortNatsFuel [5, 3, 5, 1, 4, 1, 3] = [1, 1, 3, 3, 4, 5, 5] := by
  decide

/-! ### Correctness of the fuel merge -/

/-- Every element of a fuel merge comes from one of the two runs. -/
theorem mergeFuel_mem : ∀ (fuel : Nat) (xs ys : List Nat) (z : Nat),
    z ∈ mergeFuel fuel xs ys → z ∈ xs ∨ z ∈ ys
  | 0, _, _, _, hz => Or.inr hz
  | _ + 1, [], _, _, hz => Or.inr hz
  | _ + 1, _ :: _, [], _, hz => Or.inl hz
  | fuel + 1, x :: xs, y :: ys, z, hz => by
    simp only [mergeFuel] at hz
    by_cases hxy : x ≤ y
    · rw [ite_eq_left hxy] at hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inl (List.mem_cons.mpr (Or.inl rfl))
      · rcases mergeFuel_mem fuel xs (y :: ys) z hz with h | h
        · exact Or.inl (List.mem_cons.mpr (Or.inr h))
        · exact Or.inr h
    · rw [ite_eq_right hxy] at hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inr (List.mem_cons.mpr (Or.inl rfl))
      · rcases mergeFuel_mem fuel (x :: xs) ys z hz with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons.mpr (Or.inr h))

/-- The fuel merge is a permutation of the concatenation of its two runs. -/
theorem mergeFuel_perm : ∀ (fuel : Nat) (xs ys : List Nat),
    xs.length + ys.length ≤ fuel → (mergeFuel fuel xs ys).Perm (xs ++ ys)
  | 0, [], [], _ => List.Perm.refl []
  | 0, [], _ :: _, h => by
    simp only [List.length_cons] at h
    omega
  | 0, _ :: _, _, h => by
    simp only [List.length_cons] at h
    omega
  | _ + 1, [], ys, _ => by
    simp only [mergeFuel, List.nil_append]
    exact List.Perm.refl ys
  | _ + 1, x :: xs, [], _ => by
    simp only [mergeFuel, List.append_nil]
    exact List.Perm.refl (x :: xs)
  | fuel + 1, x :: xs, y :: ys, h => by
    simp only [mergeFuel]
    by_cases hxy : x ≤ y
    · rw [ite_eq_left hxy]
      have hlen : xs.length + (y :: ys).length ≤ fuel := by
        simp only [List.length_cons] at h ⊢
        omega
      exact (mergeFuel_perm fuel xs (y :: ys) hlen).cons x
    · rw [ite_eq_right hxy]
      have hlen : (x :: xs).length + ys.length ≤ fuel := by
        simp only [List.length_cons] at h ⊢
        omega
      refine (List.Perm.cons y (mergeFuel_perm fuel (x :: xs) ys hlen)).trans
        (List.perm_middle (a := y) (l₁ := x :: xs) (l₂ := ys)).symm

/-- The fuel merge of two sorted runs is sorted. -/
theorem mergeFuel_sorted : ∀ (fuel : Nat) (xs ys : List Nat),
    xs.length + ys.length ≤ fuel → List.Pairwise (· ≤ ·) xs → List.Pairwise (· ≤ ·) ys →
    List.Pairwise (· ≤ ·) (mergeFuel fuel xs ys)
  | 0, [], [], _, _, _ => List.Pairwise.nil
  | 0, [], _ :: _, h, _, _ => by
    simp only [List.length_cons] at h
    omega
  | 0, _ :: _, _, h, _, _ => by
    simp only [List.length_cons] at h
    omega
  | _ + 1, [], _, _, _, hys => hys
  | _ + 1, _ :: _, [], _, hxs, _ => hxs
  | fuel + 1, x :: xs, y :: ys, h, hxs, hys => by
    cases hxs with
    | cons hx hxs =>
      cases hys with
      | cons hy hys =>
        simp only [mergeFuel]
        by_cases hxy : x ≤ y
        · rw [ite_eq_left hxy]
          have hlen : xs.length + (y :: ys).length ≤ fuel := by
            simp only [List.length_cons] at h ⊢
            omega
          refine List.Pairwise.cons ?_ (mergeFuel_sorted fuel xs (y :: ys) hlen hxs
            (List.Pairwise.cons hy hys))
          intro z hz
          rcases mergeFuel_mem fuel xs (y :: ys) z hz with h | h
          · exact hx z h
          · rcases List.mem_cons.mp h with rfl | h
            · exact hxy
            · exact Nat.le_trans hxy (hy z h)
        · rw [ite_eq_right hxy]
          have hlen : (x :: xs).length + ys.length ≤ fuel := by
            simp only [List.length_cons] at h ⊢
            omega
          refine List.Pairwise.cons ?_ (mergeFuel_sorted fuel (x :: xs) ys hlen
            (List.Pairwise.cons hx hxs) hys)
          intro z hz
          rcases mergeFuel_mem fuel (x :: xs) ys z hz with h | h
          · rcases List.mem_cons.mp h with rfl | h
            · exact Nat.le_of_not_le hxy
            · exact Nat.le_trans (Nat.le_of_not_le hxy) (hx z h)
          · exact hy z h

/-! ### Correctness of the passes and of the entry point -/

/-- Every run of a list of runs is sorted. -/
def RunsSorted (xss : List (List Nat)) : Prop :=
  ∀ l ∈ xss, List.Pairwise (· ≤ ·) l

/-- The concatenation of a list of runs. -/
def joinRuns : List (List Nat) → List Nat
  | [] => []
  | l :: ls => l ++ joinRuns ls

/-- A pairwise pass keeps every run sorted. -/
theorem mergePairs_sorted : ∀ (xss : List (List Nat)),
    RunsSorted xss → RunsSorted (mergePairs xss)
  | [], _ => by
    intro _ hl
    simp only [mergePairs] at hl
    cases hl
  | [_], h => fun l hl => h l hl
  | a :: b :: rest, h => by
    intro l hl
    simp only [mergePairs, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact mergeFuel_sorted (a.length + b.length) a b (Nat.le_refl _)
        (h a (List.mem_cons.mpr (Or.inl rfl)))
        (h b (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
    · exact mergePairs_sorted rest
        (fun l' hl' => h l' (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hl')))))
        l hl

/-- A pairwise pass never increases the number of runs. -/
theorem mergePairs_length_le : ∀ (xss : List (List Nat)),
    (mergePairs xss).length ≤ xss.length
  | [] => Nat.le_refl 0
  | [_] => Nat.le_refl 1
  | _ :: _ :: rest => by
    simp only [mergePairs, List.length_cons]
    have hle := mergePairs_length_le rest
    omega

/-- A pairwise pass only regroups the runs. -/
theorem mergePairs_joinRuns_perm : ∀ (xss : List (List Nat)),
    (joinRuns (mergePairs xss)).Perm (joinRuns xss)
  | [] => List.Perm.refl []
  | [_] => List.Perm.refl _
  | a :: b :: rest => by
    simp only [mergePairs, joinRuns]
    have hperm := (mergeFuel_perm (a.length + b.length) a b (Nat.le_refl _)).append
      (mergePairs_joinRuns_perm rest)
    rw [List.append_assoc] at hperm
    exact hperm

/-- With enough fuel the passes return a sorted list. -/
theorem mergeAll_sorted : ∀ (fuel : Nat) (xss : List (List Nat)),
    xss.length ≤ fuel → RunsSorted xss → List.Pairwise (· ≤ ·) (mergeAll fuel xss)
  | 0, [], _, _ => List.Pairwise.nil
  | 0, _ :: _, h, _ => by
    simp only [List.length_cons] at h
    omega
  | _ + 1, [], _, _ => List.Pairwise.nil
  | _ + 1, [a], _, hr => hr a (List.mem_cons.mpr (Or.inl rfl))
  | fuel + 1, a :: b :: rest, h, hr => by
    have hlen : (mergeRuns a b :: mergePairs rest).length ≤ fuel := by
      simp only [List.length_cons]
      have hle := mergePairs_length_le rest
      simp only [List.length_cons] at h
      omega
    have hrun : RunsSorted (mergeRuns a b :: mergePairs rest) := by
      intro l hl
      simp only [List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact mergeFuel_sorted (a.length + b.length) a b (Nat.le_refl _)
          (hr a (List.mem_cons.mpr (Or.inl rfl)))
          (hr b (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
      · exact mergePairs_sorted rest
          (fun l' hl' => hr l' (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hl')))))
          l hl
    simp only [mergeAll]
    exact mergeAll_sorted fuel (mergeRuns a b :: mergePairs rest) hlen hrun

/-- With enough fuel the passes permute the concatenation of the runs. -/
theorem mergeAll_perm : ∀ (fuel : Nat) (xss : List (List Nat)),
    xss.length ≤ fuel → (mergeAll fuel xss).Perm (joinRuns xss)
  | 0, [], _ => List.Perm.refl []
  | 0, _ :: _, h => by
    simp only [List.length_cons] at h
    omega
  | _ + 1, [], _ => List.Perm.refl []
  | _ + 1, [a], _ => by
    simp only [mergeAll, joinRuns, List.append_nil]
    exact List.Perm.refl a
  | fuel + 1, a :: b :: rest, h => by
    have hlen : (mergeRuns a b :: mergePairs rest).length ≤ fuel := by
      simp only [List.length_cons]
      have hle := mergePairs_length_le rest
      simp only [List.length_cons] at h
      omega
    simp only [mergeAll]
    exact (mergeAll_perm fuel (mergeRuns a b :: mergePairs rest) hlen).trans
      (mergePairs_joinRuns_perm (a :: b :: rest))

/-- The singleton runs concatenate back to the input list. -/
theorem joinRuns_singletons : ∀ (xs : List Nat), joinRuns (xs.map (fun x => [x])) = xs
  | [] => rfl
  | x :: xs => by
    simp only [List.map, joinRuns, List.cons_append, List.nil_append]
    rw [joinRuns_singletons xs]

/-- The fuel sort returns a permutation of its input. -/
theorem sortNatsFuel_perm (xs : List Nat) : (sortNatsFuel xs).Perm xs := by
  unfold sortNatsFuel
  have h := mergeAll_perm xs.length (xs.map (fun x => [x]))
    (by rw [List.length_map])
  rwa [joinRuns_singletons] at h

/-- The fuel sort returns a sorted list. -/
theorem sortNatsFuel_sorted (xs : List Nat) : List.Pairwise (· ≤ ·) (sortNatsFuel xs) := by
  unfold sortNatsFuel
  apply mergeAll_sorted xs.length (xs.map (fun x => [x]))
  · rw [List.length_map]
  · intro l hl
    simp only [List.mem_map] at hl
    rcases hl with ⟨x, _, rfl⟩
    exact List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil

/-! ### The fuel sort is exactly `sortNats` -/

/-- `sortNats` returns a permutation of its input. -/
theorem sortNats_perm (l : List Nat) : (sortNats l).Perm l := by
  rw [sortNats_eq_insertionSort]
  exact List.perm_insertionSort (· ≤ ·) l

/-- `sortNats` returns a sorted list. -/
theorem sortNats_sorted (l : List Nat) : List.Pairwise (· ≤ ·) (sortNats l) := by
  rw [sortNats_eq_insertionSort]
  exact List.pairwise_insertionSort (· ≤ ·) l

/-- The fuel sort and `sortNats` return the same list.  Sorted lists that are
permutations of one another are equal for an antisymmetric order, so this is
an equality of lists: repeated entries keep their positions. -/
theorem sortNatsFuel_eq_sortNats (l : List Nat) : sortNatsFuel l = sortNats l :=
  List.Perm.eq_of_pairwise' (sortNatsFuel_sorted l) (sortNats_sorted l)
    ((sortNatsFuel_perm l).trans (sortNats_perm l).symm)

/-! ### The fuel-sorted endpoint list -/

/-- The endpoints of the weighted intervals, ordered by the fuel sort. -/
def sortedEndpointsFuel (xs : List WeightedInterval) : List Nat :=
  sortNatsFuel (xs.flatMap fun x => [x.lo, x.hi])

/-- The fuel-sorted endpoint list is elementwise the endpoint list of
`sortNats`; repeated endpoints keep their positions. -/
theorem sortedEndpointsFuel_eq (xs : List WeightedInterval) :
    sortedEndpointsFuel xs = sortNats (xs.flatMap fun x => [x.lo, x.hi]) :=
  sortNatsFuel_eq_sortNats _

/-- The fuel-sorted endpoint list is the merge-sorted one. -/
theorem sortedEndpointsFuel_eq_merge (xs : List WeightedInterval) :
    sortedEndpointsFuel xs = sortedEndpointsMerge xs :=
  (sortedEndpointsFuel_eq xs).trans (sortedEndpointsMerge_eq xs).symm

/-- In particular the multiplicities of the repeated endpoints agree. -/
theorem sortedEndpointsFuel_count (xs : List WeightedInterval) (v : Nat) :
    (sortedEndpointsFuel xs).count v =
      (sortNats (xs.flatMap fun x => [x.lo, x.hi])).count v :=
  congrArg (fun l => l.count v) (sortedEndpointsFuel_eq xs)

/-! ### The weighted reciprocal lower bound with fuel-sorted endpoints -/

/-- Lower fixed-point sum for the pointwise maximum of finitely many
weighted reciprocal-square intervals, with the endpoints ordered by the fuel
sort.  The cutoff, the early termination and the piecewise rounding are the
ones of `weightedReciprocalLowerFast`; only the ordering step changes. -/
def weightedReciprocalLowerFuel (xs : List WeightedInterval) (den : Nat) : Nat :=
  let limit := maxIntervalWeight xs
  let xsRev := xs.reverse
  let endpoints := sortedEndpointsFuel xs
  match endpoints with
  | [] => 0
  | first :: rest => weightedSegmentsLowerFast limit xsRev den first rest

/-- The fuel-sorted variant computes the same value as the merge-sorted one. -/
theorem weightedReciprocalLowerFuel_eq_merge (xs : List WeightedInterval) (den : Nat) :
    weightedReciprocalLowerFuel xs den = weightedReciprocalLowerMerge xs den := by
  let evaluate (endpoints : List Nat) : Nat :=
    match endpoints with
    | [] => 0
    | first :: rest =>
      weightedSegmentsLowerFast (maxIntervalWeight xs) xs.reverse den first rest
  change evaluate (sortedEndpointsFuel xs) = evaluate (sortedEndpointsMerge xs)
  exact congrArg evaluate (sortedEndpointsFuel_eq_merge xs)

/-! ### The three-prime chunk with fuel-sorted endpoints -/

/-- The row box sum with fuel-sorted endpoints. -/
def weightedRowBoxSumFuel (n b i den i1 : Nat) : Nat :=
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
    let beta3Lower := weightedReciprocalLowerFuel intervals den
    let reciprocalB1B2 := floorScaled (den * den) (b1.hi * b2.hi)
    total + mulDown beta3Lower reciprocalB1B2) 0

/-- The fuel-sorted row box sum agrees with the merge-sorted one. -/
theorem weightedRowBoxSumFuel_eq_merge (n b i den i1 : Nat) :
    weightedRowBoxSumFuel n b i den i1 = weightedRowBoxSumMerge n b i den i1 := by
  have h : weightedReciprocalLowerFuel = weightedReciprocalLowerMerge := by
    funext xs den
    exact weightedReciprocalLowerFuel_eq_merge xs den
  unfold weightedRowBoxSumFuel weightedRowBoxSumMerge
  rw [h]

/-- The fuel-sorted row term. -/
def weightedTripleRowTermFuel (n b i den commonWidthLower i1 : Nat) : Nat :=
  mulDown (mulDown commonWidthLower commonWidthLower)
    (weightedRowBoxSumFuel n b i den i1)

/-- The fuel-sorted row term agrees with the merge-sorted one. -/
theorem weightedTripleRowTermFuel_eq_merge (n b i den commonWidthLower i1 : Nat) :
    weightedTripleRowTermFuel n b i den commonWidthLower i1 =
      weightedTripleRowTermMerge n b i den commonWidthLower i1 := by
  unfold weightedTripleRowTermFuel weightedTripleRowTermMerge
  rw [weightedRowBoxSumFuel_eq_merge]

/-- The three-prime chunk with fuel-sorted endpoints. -/
def weightedTripleChunkFuel
    (n b i den commonWidthLower start len : Nat) : Nat :=
  ((List.range len).map
    (fun index =>
      weightedTripleRowTermFuel n b i den commonWidthLower
        (start + index + 1))).sum

/-- The fuel-sorted chunk agrees with the merge-sorted chunk for all
parameters. -/
theorem weightedTripleChunkFuel_eq_merge
    (n b i den commonWidthLower start len : Nat) :
    weightedTripleChunkFuel n b i den commonWidthLower start len =
      weightedTripleChunkMerge n b i den commonWidthLower start len := by
  unfold weightedTripleChunkFuel weightedTripleChunkMerge
  have h :
      (fun index =>
        weightedTripleRowTermFuel n b i den commonWidthLower (start + index + 1)) =
        (fun index =>
          weightedTripleRowTermMerge n b i den commonWidthLower (start + index + 1)) := by
    funext index
    exact weightedTripleRowTermFuel_eq_merge n b i den commonWidthLower (start + index + 1)
  rw [h]

/-- Through the equality chain of `MergeSortWeightedTriple` the fuel-sorted
chunk is the original three-prime chunk, for all parameters. -/
theorem weightedTripleChunkFuel_eq
    (n b i den commonWidthLower start len : Nat) :
    weightedTripleChunkFuel n b i den commonWidthLower start len =
      weightedTripleChunk n b i den commonWidthLower start len :=
  Eq.trans (weightedTripleChunkFuel_eq_merge n b i den commonWidthLower start len)
    (weightedTripleChunkMerge_eq n b i den commonWidthLower start len)

end Landau

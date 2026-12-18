import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastWeightedTriple.FasterCoveringWeight
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveSharedThresholdTriple.SharedTriple
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

namespace Landau.CertificateCell512Replay

theorem tripleShared (start length : Nat) :
    weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) start length =
      weightedTripleChunkShared 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) start length :=
  (Landau.weightedTripleChunkShared_eq 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) start length).symm

theorem tailFast (start length : Nat) :
    recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 start length =
      recursiveTailChunkFast (recursiveAlphaBounds 512 1200) 160 start length :=
  (Landau.recursiveTailChunkFast_eq (recursiveAlphaBounds 512 1200) 160 start length).symm

private theorem tripleAdd (n b cell den width start left right : Nat) :
    weightedTripleChunk n b cell den width start (left + right) =
      weightedTripleChunk n b cell den width start left +
        weightedTripleChunk n b cell den width (start + left) right := by
  unfold weightedTripleChunk
  simpa only [Nat.add_assoc] using
    range_map_sum_add (fun j => weightedTripleRowTerm n b cell den width (start + j + 1)) left right

private theorem tailAdd (ab : RecursiveAlphaBounds) (steps start left right : Nat) :
    recursiveTailChunk ab steps start (left + right) =
      recursiveTailChunk ab steps start left +
        recursiveTailChunk ab steps (start + left) right := by
  unfold recursiveTailChunk
  simpa only [Nat.add_assoc] using
    range_map_sum_add (fun j => recursiveTailRowLower ab steps (start + j)) left right

theorem tripleJoin (start left right x y : Nat)
    (hleft : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) start left = x)
    (hright : weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) (start + left) right = y) :
    weightedTripleChunk 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) start (left + right) = x + y :=
  (tripleAdd 1200 300 512 (72 * 1200 * 300) (floorScaled (4 * 1200 + 5 * 512 - 3) (72 * 1200 * 300)) start left right).trans (congrArg₂ Nat.add hleft hright)

theorem tailJoin (start left right x y : Nat)
    (hleft : recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 start left = x)
    (hright : recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 (start + left) right = y) :
    recursiveTailChunk (recursiveAlphaBounds 512 1200) 160 start (left + right) = x + y :=
  (tailAdd (recursiveAlphaBounds 512 1200) 160 start left right).trans
    (congrArg₂ Nat.add hleft hright)

theorem oneCell (start : Nat) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let c := recursiveCellData 1200 300 160 start
       RecursiveCertificateData.mk (0 + c.saving) (0 + c.tail) (0 + c.a3)
         (0 + if 0 < c.saving then 1 else 0)) := rfl

end Landau.CertificateCell512Replay

namespace Landau.CertificateCell512Replay.DistinctEndpoints

private def insertDistinct (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      if x < y then x :: y :: ys
      else if x = y then y :: ys
      else y :: insertDistinct x ys

private theorem mem_insertDistinct (x a : Nat) (xs : List Nat) :
    a ∈ insertDistinct x xs ↔ a = x ∨ a ∈ xs := by
  induction xs with
  | nil => simp [insertDistinct]
  | cons y ys ih =>
    by_cases hxy : x < y
    · simp [insertDistinct, hxy]
    · by_cases he : x = y
      · subst y
        simp [insertDistinct]
      · simp only [insertDistinct, hxy, he, if_false, List.mem_cons, ih]
        exact or_left_comm

private theorem pairwise_insertDistinct (x : Nat) (xs : List Nat)
    (h : xs.Pairwise (· < ·)) : (insertDistinct x xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [insertDistinct]
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp h
    by_cases hxy : x < y
    · rw [insertDistinct, if_pos hxy, List.pairwise_cons]
      refine ⟨?_, h⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hxy
      · exact Nat.lt_trans hxy (hy a ha)
    · by_cases he : x = y
      · simpa [insertDistinct, hxy, he] using h
      · simp only [insertDistinct, hxy, he, if_false, List.pairwise_cons]
        refine ⟨?_, ih hys⟩
        intro a ha
        rcases (mem_insertDistinct x a ys).mp ha with rfl | ha
        · omega
        · exact hy a ha

private def sortDistinct (xs : List Nat) : List Nat := xs.foldr insertDistinct []

private theorem sorted_sortDistinct (xs : List Nat) : (sortDistinct xs).Pairwise (· < ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact pairwise_insertDistinct x _ ih

private theorem mem_sortDistinct (a : Nat) (xs : List Nat) :
    a ∈ sortDistinct xs ↔ a ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change a ∈ insertDistinct x (sortDistinct xs) ↔ a ∈ x :: xs
    rw [mem_insertDistinct, ih, List.mem_cons]

private theorem mem_insertNat (x a : Nat) (xs : List Nat) :
    a ∈ insertNat x xs ↔ a = x ∨ a ∈ xs := by
  induction xs with
  | nil => simp [insertNat]
  | cons y ys ih =>
    by_cases hxy : x ≤ y
    · simp [insertNat, hxy]
    · simp only [insertNat, hxy, if_false, List.mem_cons, ih]
      exact or_left_comm

private theorem sorted_insertNat (x : Nat) (xs : List Nat)
    (h : xs.Pairwise (· ≤ ·)) : (insertNat x xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [insertNat]
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp h
    by_cases hxy : x ≤ y
    · rw [insertNat, if_pos hxy, List.pairwise_cons]
      refine ⟨?_, h⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hxy
      · exact Nat.le_trans hxy (hy a ha)
    · simp only [insertNat, if_neg hxy, List.pairwise_cons]
      refine ⟨?_, ih hys⟩
      intro a ha
      rcases (mem_insertNat x a ys).mp ha with rfl | ha
      · omega
      · exact hy a ha

private theorem sorted_sortNats (xs : List Nat) : (sortNats xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact sorted_insertNat x _ ih

private theorem mem_sortNats (a : Nat) (xs : List Nat) : a ∈ sortNats xs ↔ a ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change a ∈ insertNat x (sortNats xs) ↔ a ∈ x :: xs
    rw [mem_insertNat, ih, List.mem_cons]

private def dropRepeatsAfter (current : Nat) : List Nat → List Nat
  | [] => []
  | next :: rest =>
      if current = next then dropRepeatsAfter current rest
      else next :: dropRepeatsAfter next rest

private def dropRepeats : List Nat → List Nat
  | [] => []
  | current :: rest => current :: dropRepeatsAfter current rest

private theorem mem_dropRepeatsAfter (a current : Nat) (rest : List Nat) :
    a = current ∨ a ∈ dropRepeatsAfter current rest ↔ a = current ∨ a ∈ rest := by
  induction rest generalizing current with
  | nil => rfl
  | cons next rest ih =>
    by_cases he : current = next
    · subst next
      simp only [dropRepeatsAfter, if_true, List.mem_cons, ih, ← or_assoc, or_self]
    · simp only [dropRepeatsAfter, if_neg he, List.mem_cons, ih next]

private theorem mem_dropRepeats (a : Nat) (xs : List Nat) : a ∈ dropRepeats xs ↔ a ∈ xs := by
  cases xs with
  | nil => rfl
  | cons current rest => simpa only [dropRepeats, List.mem_cons] using mem_dropRepeatsAfter a current rest

private theorem mem_dropRepeatsAfter_subset (a current : Nat) (rest : List Nat)
    (h : a ∈ dropRepeatsAfter current rest) : a ∈ rest := by
  induction rest generalizing current with
  | nil => exact h
  | cons next rest ih =>
    by_cases he : current = next
    · simp only [dropRepeatsAfter, if_pos he] at h
      exact List.mem_cons_of_mem _ (ih _ h)
    · simp only [dropRepeatsAfter, if_neg he, List.mem_cons] at h ⊢
      exact h.imp id (ih _)

private theorem sorted_dropRepeats_cons (current : Nat) (rest : List Nat)
    (h : (current :: rest).Pairwise (· ≤ ·)) :
    (current :: dropRepeatsAfter current rest).Pairwise (· < ·) := by
  induction rest generalizing current with
  | nil => simp [dropRepeatsAfter]
  | cons next rest ih =>
    obtain ⟨hcur, hnext⟩ := List.pairwise_cons.mp h
    by_cases he : current = next
    · subst next
      simpa only [dropRepeatsAfter, if_true] using ih current hnext
    · have hlt : current < next := by
        have := hcur next List.mem_cons_self
        omega
      simp only [dropRepeatsAfter, if_neg he, List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mp (ih next hnext)⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hlt
      · exact Nat.lt_of_lt_of_le hlt ((List.pairwise_cons.mp hnext).1 a
          (mem_dropRepeatsAfter_subset a next rest ha))

private theorem sorted_dropRepeats (xs : List Nat) (h : xs.Pairwise (· ≤ ·)) :
    (dropRepeats xs).Pairwise (· < ·) := by
  cases xs with
  | nil => exact List.Pairwise.nil
  | cons current rest => exact sorted_dropRepeats_cons current rest h

private theorem eq_of_sorted_of_mem (xs ys : List Nat)
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (hm : ∀ a, a ∈ xs ↔ a ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact False.elim (List.not_mem_nil ((hm y).mpr List.mem_cons_self))
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (List.not_mem_nil ((hm x).mp List.mem_cons_self))
    | cons y ys =>
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hx
      obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hy
      have hxy : x = y := by
        rcases List.mem_cons.mp ((hm x).mp List.mem_cons_self) with hxy | hxy
        · exact hxy
        rcases List.mem_cons.mp ((hm y).mpr List.mem_cons_self) with hyx | hyx
        · exact hyx.symm
        have := hx _ hyx
        have := hy _ hxy
        omega
      subst y
      congr 1
      apply ih _ hxs hys
      intro a
      constructor
      · intro ha
        rcases List.mem_cons.mp ((hm a).mp (List.mem_cons_of_mem x ha)) with he | h
        · have := hx _ ha
          omega
        · exact h
      · intro ha
        rcases List.mem_cons.mp ((hm a).mpr (List.mem_cons_of_mem x ha)) with he | h
        · have := hy _ ha
          omega
        · exact h

private theorem sortDistinct_eq (xs : List Nat) :
    sortDistinct xs = dropRepeats (sortNats xs) := by
  apply eq_of_sorted_of_mem _ _ (sorted_sortDistinct _) (sorted_dropRepeats _ (sorted_sortNats _))
  intro a
  simp only [mem_sortDistinct, mem_dropRepeats, mem_sortNats]

private theorem segments_dropRepeatsAfter (xs : List WeightedInterval) (den current : Nat)
    (rest : List Nat) :
    weightedSegmentsLower xs den current (dropRepeatsAfter current rest) =
      weightedSegmentsLower xs den current rest := by
  induction rest generalizing current with
  | nil => rfl
  | cons next rest ih =>
    by_cases he : current = next
    · subst next
      have h : ¬ (0 < current ∧ current < current ∧ 0 < maxCoveringWeight xs current current) := by omega
      simp only [dropRepeatsAfter, if_true, weightedSegmentsLower, if_neg h, Nat.zero_add, ih]
    · simp only [dropRepeatsAfter, if_neg he, weightedSegmentsLower, ih]

end Landau.CertificateCell512Replay.DistinctEndpoints

namespace Landau.CertificateCell512Replay.OrderedCover

private def withValue {α : Type} (value : Nat) (f : Nat → α) : α :=
  match value with
  | 0 => f 0
  | n + 1 => f (n + 1)

private theorem withValue_eq {α : Type} (value : Nat) (f : Nat → α) :
    withValue value f = f value := by cases value <;> rfl

private def clipped (lo hi weight domainLo domainHi : Nat) : Option WeightedInterval :=
  withValue (max lo domainLo) fun lo' =>
  withValue (min hi domainHi) fun hi' =>
  withValue weight fun w =>
    if lo' < hi' ∧ 0 < w then some ⟨lo', hi', w⟩ else none

private theorem addWeightedClipped_eq (lo hi w l h : Nat) (xs : List WeightedInterval) :
    addWeightedClipped lo hi w l h xs = (clipped lo hi w l h).toList ++ xs := by
  simp only [addWeightedClipped, clipped, withValue_eq]
  split <;> rfl

private theorem clipped_weight (lo hi w l h : Nat) (x : WeightedInterval)
    (hx : clipped lo hi w l h = some x) : x.weight = w := by
  simp only [clipped, withValue_eq] at hx
  split at hx
  · cases hx
    rfl
  · contradiction

private def typeIntervals (b1 b2 : ExponentCell) (lo hi aMax sigmaMin : Nat) :
    List WeightedInterval :=
  if aMax ≤ b1.lo + b2.lo ∧ b1.hi + b2.hi ≤ sigmaMin then
    (clipped lo hi omegaLower lo hi).toList
  else
    (clipped (aMax - b1.lo - b2.lo) (sigmaMin - b1.hi - b2.hi) omegaLower lo hi).toList ++
      (clipped (aMax - b2.lo) (sigmaMin - b2.hi) omegaLower lo hi).toList ++
      (clipped (aMax - b1.lo) (sigmaMin - b1.hi) omegaLower lo hi).toList

private theorem typeIntervals_weight (b1 b2 : ExponentCell) (lo hi aMax sigmaMin : Nat)
    (x : WeightedInterval) (hx : x ∈ typeIntervals b1 b2 lo hi aMax sigmaMin) :
    x.weight = omegaLower := by
  unfold typeIntervals at hx
  split at hx
  · exact clipped_weight _ _ _ _ _ _ (Option.mem_toList.mp hx)
  · simp only [List.mem_append, Option.mem_toList] at hx
    rcases hx with (h | h) | h <;> exact clipped_weight _ _ _ _ _ _ h

private def sieveClip (lo hi residual : Nat) (t : SieveThreshold) : Option WeightedInterval :=
  clipped lo (t.q * residual / (t.p + t.q)) t.weight lo hi

private theorem sieveFold_eq (lo hi residual : Nat) (ts : List SieveThreshold)
    (xs : List WeightedInterval) :
    ts.foldl (fun xs t =>
      addWeightedClipped lo (t.q * residual / (t.p + t.q)) t.weight lo hi xs) xs =
        ts.reverse.filterMap (sieveClip lo hi residual) ++ xs := by
  induction ts generalizing xs with
  | nil => rfl
  | cons t ts ih =>
    rewrite [List.foldl_cons, ih, addWeightedClipped_eq]
    simp only [List.reverse_cons, List.filterMap_append, List.append_assoc]
    have singleton : List.filterMap (sieveClip lo hi residual) [t] =
        (sieveClip lo hi residual t).toList := by
      simp only [List.filterMap_cons, List.filterMap_nil]
      cases sieveClip lo hi residual t <;> rfl
    rewrite [singleton]
    rfl

private theorem thirdPrime_eq (b1 b2 : ExponentCell) (lo hi aMax sigmaMin half : Nat) :
    thirdPrimeLowerIntervals b1 b2 lo hi aMax sigmaMin half =
      (sieveThresholds.reverse.filterMap (sieveClip lo hi (half - b1.hi - b2.hi))) ++
      typeIntervals b1 b2 lo hi aMax sigmaMin := by
  unfold thirdPrimeLowerIntervals
  rewrite [sieveFold_eq]
  simp only [typeIntervals, addWeightedClipped_eq, List.append_nil, List.append_assoc]

private theorem descending_thresholds :
    sieveThresholds.reverse.Pairwise (fun a b => b.weight ≤ a.weight) := by
  decide +kernel

private theorem threshold_le_omega (t : SieveThreshold) (ht : t ∈ sieveThresholds.reverse) :
    t.weight ≤ omegaLower := by
  have h : (sieveThresholds.reverse.all
      (fun t => decide (t.weight ≤ omegaLower))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h t ht)

private theorem sieve_sorted (lo hi residual : Nat) :
    (sieveThresholds.reverse.filterMap (sieveClip lo hi residual)).Pairwise
      (fun a b => b.weight ≤ a.weight) := by
  apply List.Pairwise.filterMap _ _ descending_thresholds
  intro t u htu x hx y hy
  have wx := clipped_weight _ _ _ _ _ _ hx
  have wy := clipped_weight _ _ _ _ _ _ hy
  exact wx.symm ▸ wy.symm ▸ htu

private theorem sieve_le_omega (lo hi residual : Nat) (x : WeightedInterval)
    (hx : x ∈ sieveThresholds.reverse.filterMap (sieveClip lo hi residual)) : x.weight ≤ omegaLower := by
  obtain ⟨t, ht, h⟩ := List.mem_filterMap.mp hx
  rw [clipped_weight _ _ _ _ _ _ h]
  exact threshold_le_omega t ht

private theorem all_sorted (b1 b2 : ExponentCell) (lo hi aMax sigmaMin residual : Nat) :
    (typeIntervals b1 b2 lo hi aMax sigmaMin ++
      sieveThresholds.reverse.filterMap (sieveClip lo hi residual)).Pairwise
      (fun a b => b.weight ≤ a.weight) := by
  rw [List.pairwise_append]
  refine ⟨?_, sieve_sorted _ _ _, ?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj _
    rewrite [typeIntervals_weight _ _ _ _ _ _ _ (List.getElem_mem hi),
      typeIntervals_weight _ _ _ _ _ _ _ (List.getElem_mem hj)]
    exact Nat.le_refl _
  · intro x hx y hy
    rw [typeIntervals_weight _ _ _ _ _ _ _ hx]
    exact sieve_le_omega _ _ _ _ hy

private def firstCover (lo hi : Nat) : List WeightedInterval → Nat
  | [] => 0
  | x :: xs => if x.lo ≤ lo ∧ hi ≤ x.hi then x.weight else firstCover lo hi xs

private theorem firstCover_eq (lo hi : Nat) (xs : List WeightedInterval)
    (hs : xs.Pairwise (fun a b => b.weight ≤ a.weight)) :
    firstCover lo hi xs = maxCoveringWeight xs lo hi := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hs
    unfold maxCoveringWeight at *
    simp only [firstCover, List.foldl_cons]
    by_cases hc : x.lo ≤ lo ∧ hi ≤ x.hi
    · simp only [if_pos hc, Nat.zero_max, foldl_cover_max lo hi xs x.weight]
      exact (Nat.max_eq_left (foldl_cover_le lo hi x.weight xs 0 (Nat.zero_le _) hx)).symm
    · simp only [if_neg hc]
      exact ih hxs

private theorem covering_append_comm (xs ys : List WeightedInterval) (lo hi : Nat) :
    maxCoveringWeight (xs ++ ys) lo hi = maxCoveringWeight (ys ++ xs) lo hi := by
  unfold maxCoveringWeight
  simp only [List.foldl_append, foldl_cover_max lo hi ys (xs.foldl _ 0),
    foldl_cover_max lo hi xs (ys.foldl _ 0), Nat.max_comm]

private def segments (xs : List WeightedInterval) (den current : Nat) : List Nat → Nat
  | [] => 0
  | next :: rest =>
    if 0 < current ∧ current < next then
      withValue (firstCover current next xs) fun weight =>
        (if 0 < weight then mulDown (floorScaled den current - ceilScaled den next) weight else 0) +
          segments xs den next rest
    else segments xs den next rest

private theorem segments_eq (xs ys : List WeightedInterval) (den current : Nat) (rest : List Nat)
    (hs : (xs ++ ys).Pairwise (fun a b => b.weight ≤ a.weight)) :
    segments (xs ++ ys) den current rest = weightedSegmentsLower (ys ++ xs) den current rest := by
  induction rest generalizing current with
  | nil => rfl
  | cons next rest ih =>
    simp only [segments, weightedSegmentsLower, withValue_eq, firstCover_eq _ _ _ hs,
      covering_append_comm xs ys, ih]
    by_cases hv : 0 < current ∧ current < next
    · obtain ⟨hp, hn⟩ := hv
      simp only [hp, hn, true_and, if_true]
    · have hn : ¬ (0 < current ∧ current < next ∧ 0 < maxCoveringWeight (ys ++ xs) current next) :=
        fun h => hv ⟨h.1, h.2.1⟩
      simp only [if_neg hv, if_neg hn, Nat.zero_add]

def reciprocal (b1 b2 : ExponentCell) (lo hi aMax sigmaMin half den : Nat) : Nat :=
  withValue (half - b1.hi - b2.hi) fun residual =>
    let xs := typeIntervals b1 b2 lo hi aMax sigmaMin
    let ys := sieveThresholds.reverse.filterMap (sieveClip lo hi residual)
    match Landau.CertificateCell512Replay.DistinctEndpoints.sortDistinct ((ys ++ xs).flatMap (fun x => [x.lo, x.hi])) with
    | [] => 0
    | first :: rest => segments (xs ++ ys) den first rest

theorem reciprocal_eq (b1 b2 : ExponentCell) (lo hi aMax sigmaMin half den : Nat) :
    reciprocal b1 b2 lo hi aMax sigmaMin half den =
      weightedReciprocalLower (thirdPrimeLowerIntervals b1 b2 lo hi aMax sigmaMin half) den := by
  rw [thirdPrime_eq]
  unfold reciprocal weightedReciprocalLower
  simp only [withValue_eq, Landau.CertificateCell512Replay.DistinctEndpoints.sortDistinct_eq]
  let xs := typeIntervals b1 b2 lo hi aMax sigmaMin
  let ys := sieveThresholds.reverse.filterMap (sieveClip lo hi (half - b1.hi - b2.hi))
  change (match Landau.CertificateCell512Replay.DistinctEndpoints.dropRepeats (sortNats ((ys ++ xs).flatMap
    (fun x => [x.lo, x.hi]))) with
    | [] => 0
    | first :: rest => segments (xs ++ ys) den first rest) = _
  cases sortNats ((ys ++ xs).flatMap (fun x => [x.lo, x.hi])) with
  | nil => rfl
  | cons first rest =>
    change segments (xs ++ ys) den first (Landau.CertificateCell512Replay.DistinctEndpoints.dropRepeatsAfter first rest) =
      weightedSegmentsLower (ys ++ xs) den first rest
    rw [segments_eq _ _ _ _ _ (all_sorted _ _ _ _ _ _ _),
      Landau.CertificateCell512Replay.DistinctEndpoints.segments_dropRepeatsAfter]

def rowBoxes (n b i den i1 : Nat) : Nat :=
  withValue (commonBetaNum n b i i1) fun b1lo =>
  withValue (commonBetaNum n b i (i1 + 1)) fun b1hi =>
  withValue (commonBetaNum n b i 0) fun domainLo =>
  withValue ((2 * n + i + 1) * 6 * b) fun aMax =>
  withValue ((10 * n - i - 1) * 2 * b) fun sigmaMin =>
  withValue (den / 2) fun half =>
    (List.range (i1 - 1)).foldl (fun total j =>
      withValue (commonBetaNum n b i (j + 1)) fun b2lo =>
      withValue (commonBetaNum n b i (j + 1 + 1)) fun b2hi =>
        let lower := reciprocal ⟨b1lo, b1hi⟩ ⟨b2lo,b2hi⟩ domainLo b2lo aMax sigmaMin half den
        total + mulDown lower (floorScaled (den * den) (b1hi * b2hi))) 0

theorem rowBoxes_eq (n b i den i1 : Nat) :
    rowBoxes n b i den i1 = weightedRowBoxSum n b i den i1 := by
  simp only [rowBoxes, withValue_eq, reciprocal_eq, weightedRowBoxSum]

def tripleChunk (n b i den width start len : Nat) : Nat :=
  withValue (mulDown width width) fun square =>
    ((List.range len).map (fun j =>
      mulDown square (rowBoxes n b i den (start + j + 1)))).sum

theorem tripleChunk_eq (n b i den width start len : Nat) :
    tripleChunk n b i den width start len = weightedTripleChunk n b i den width start len := by
  simp only [tripleChunk, withValue_eq, rowBoxes_eq, weightedTripleChunk, weightedTripleRowTerm]

end Landau.CertificateCell512Replay.OrderedCover

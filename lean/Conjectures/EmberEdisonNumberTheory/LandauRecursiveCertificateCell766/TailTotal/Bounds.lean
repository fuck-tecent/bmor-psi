import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau.WholeCell766.BoundedTail

private def InDomain (lo hi : Nat) (x : WeightedInterval) : Prop :=
  lo ≤ x.lo ∧ x.lo ≤ x.hi ∧ x.hi ≤ hi ∧ x.weight ≤ omegaLower

private theorem clippedInDomain {lo hi a b w : Nat} {xs : List WeightedInterval}
    (hw : w ≤ omegaLower) (hxs : ∀ x ∈ xs, InDomain lo hi x) :
    ∀ x ∈ addWeightedClipped a b w lo hi xs, InDomain lo hi x := by
  unfold addWeightedClipped
  dsimp only
  split
  · rename_i h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨Nat.le_max_right _ _, Nat.le_of_lt h.1, Nat.min_le_right _ _, hw⟩
    · exact hxs x hx
  · exact hxs

private theorem thresholdsInDomain (lo hi residual : Nat)
    (ts : List SieveThreshold) (ht : ∀ t ∈ ts, t.weight ≤ omegaLower)
    (xs : List WeightedInterval) (hxs : ∀ x ∈ xs, InDomain lo hi x) :
    ∀ x ∈ ts.foldl (fun ys t =>
      addWeightedClipped lo (t.q * residual / (t.p + t.q)) t.weight lo hi ys) xs,
      InDomain lo hi x := by
  induction ts generalizing xs with
  | nil => exact hxs
  | cons t ts ih =>
    exact ih (fun y hy => ht y (List.mem_cons_of_mem _ hy)) _
      (clippedInDomain (ht t List.mem_cons_self) hxs)

private theorem thirdPrimeInDomain (b1 b2 : ExponentCell) (lo hi aMax sigmaMin half : Nat) :
    ∀ x ∈ thirdPrimeLowerIntervals b1 b2 lo hi aMax sigmaMin half, InDomain lo hi x := by
  unfold thirdPrimeLowerIntervals
  dsimp only
  apply thresholdsInDomain
  · intro t ht
    have h : sieveThresholds.all (fun t => decide (t.weight ≤ omegaLower)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h t ht)
  · split
    · exact clippedInDomain (Nat.le_refl _) (by simp)
    · exact clippedInDomain (Nat.le_refl _) (clippedInDomain (Nat.le_refl _)
        (clippedInDomain (Nat.le_refl _) (by simp)))

private theorem coveringWeight_le (xs : List WeightedInterval) (lo hi : Nat)
    (hx : ∀ x ∈ xs, x.weight ≤ omegaLower) : maxCoveringWeight xs lo hi ≤ omegaLower := by
  unfold maxCoveringWeight
  generalize h : 0 = current
  have hc : current ≤ omegaLower := by rw [← h]; exact Nat.zero_le _
  clear h
  induction xs generalizing current with
  | nil => exact hc
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    by_cases covers : x.lo ≤ lo ∧ hi ≤ x.hi
    · simp only [if_pos covers]
      exact Nat.max_le.mpr ⟨hc, hx x List.mem_cons_self⟩
    · simpa only [if_neg covers] using hc

private theorem insert_mem (a b : Nat) (xs : List Nat) :
    a ∈ insertNat b xs ↔ a = b ∨ a ∈ xs := by
  induction xs with
  | nil => simp [insertNat]
  | cons x xs ih =>
    by_cases h : b ≤ x
    · simp [insertNat, h]
    · simp only [insertNat, if_neg h, List.mem_cons, ih]
      exact ⟨fun h => h.elim (fun hx => Or.inr (Or.inl hx))
          (fun h' => h'.elim Or.inl (fun hx => Or.inr (Or.inr hx))),
        fun h => h.elim (fun hx => Or.inr (Or.inl hx))
          (fun h' => h'.elim Or.inl (fun hx => Or.inr (Or.inr hx)))⟩

private theorem insert_pairwise {xs : List Nat} (hxs : xs.Pairwise (· ≤ ·)) (a : Nat) :
    (insertNat a xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [insertNat]
  | cons x xs ih =>
    obtain ⟨hx, hrest⟩ := List.pairwise_cons.mp hxs
    by_cases h : a ≤ x
    · simp only [insertNat, if_pos h]
      apply List.pairwise_cons.mpr
      exact ⟨fun z hz => (List.mem_cons.mp hz).elim
        (fun hz => hz.symm ▸ h) (fun hz => Nat.le_trans h (hx z hz)), hxs⟩
    · simp only [insertNat, if_neg h]
      apply List.pairwise_cons.mpr
      exact ⟨fun z hz => (insert_mem z a xs).mp hz |>.elim
        (fun hz => hz.symm ▸ Nat.le_of_lt (Nat.lt_of_not_ge h)) (fun hz => hx z hz),
        ih hrest⟩

private theorem sort_pairwise (xs : List Nat) : (sortNats xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs h =>
    change (insertNat x (sortNats xs)).Pairwise (· ≤ ·)
    exact insert_pairwise h x

private theorem sort_mem (a : Nat) (xs : List Nat) : a ∈ sortNats xs ↔ a ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs h =>
    change a ∈ insertNat x (sortNats xs) ↔ a ∈ x :: xs
    rw [insert_mem, h, List.mem_cons]

private theorem segmentUpper (xs : List WeightedInterval) (den hi : Nat)
    (hWeights : ∀ x ∈ xs, x.weight ≤ omegaLower) :
    ∀ (rest : List Nat) (first : Nat), 0 < first → first ≤ hi →
      (∀ x ∈ rest, x ≤ hi) → (first :: rest).Pairwise (· ≤ ·) →
      weightedSegmentsLower xs den first rest ≤
        mulDown (floorScaled den first - floorScaled den hi) omegaLower := by
  intro rest
  induction rest with
  | nil =>
    intro first _ _ _ _
    exact Nat.zero_le _
  | cons y ys ih =>
    intro first hpos hle hrest hsort
    have hfy := (List.pairwise_cons.mp hsort).1 y List.mem_cons_self
    have hypos := Nat.lt_of_lt_of_le hpos hfy
    have hyle := hrest y List.mem_cons_self
    have hsort' := (List.pairwise_cons.mp hsort).2
    have hrest' : ∀ x ∈ ys, x ≤ hi := fun x hx => hrest x (List.mem_cons_of_mem _ hx)
    have hf1 : floorScaled den y ≤ floorScaled den first :=
      Nat.div_le_div_left hfy hpos
    have hf2 : floorScaled den hi ≤ floorScaled den y :=
      Nat.div_le_div_left hyle hypos
    have hfc : floorScaled den y ≤ ceilScaled den y := by
      unfold floorScaled ceilScaled
      apply Nat.div_le_div_right
      omega
    have hmul :
        mulDown (floorScaled den first - ceilScaled den y) (maxCoveringWeight xs first y) ≤
          mulDown (floorScaled den first - floorScaled den y) omegaLower :=
      Nat.div_le_div_right (Nat.mul_le_mul (Nat.sub_le_sub_left hfc _) (coveringWeight_le xs first y hWeights))
    have hsegment :
        (if 0 < first ∧ first < y ∧ 0 < maxCoveringWeight xs first y then
          mulDown (floorScaled den first - ceilScaled den y) (maxCoveringWeight xs first y)
        else 0) ≤ mulDown (floorScaled den first - floorScaled den y) omegaLower := by
      split
      · exact hmul
      · exact Nat.zero_le _
    have hadd :
        floorScaled den first - floorScaled den hi =
          (floorScaled den first - floorScaled den y) +
          (floorScaled den y - floorScaled den hi) := by omega
    rw [weightedSegmentsLower]
    refine Nat.le_trans (Nat.add_le_add hsegment (ih y hypos hyle hrest' hsort')) ?_
    rw [hadd]
    unfold mulDown
    rw [Nat.add_mul]
    exact Nat.div_add_div_le_add_div

private theorem integralUpper (xs : List WeightedInterval) (den lo hi : Nat)
    (hlo : 0 < lo) (hxs : ∀ x ∈ xs, InDomain lo hi x) :
    weightedReciprocalLower xs den ≤ mulDown (floorScaled den lo - floorScaled den hi) omegaLower := by
  let ends := sortNats (xs.flatMap fun x => [x.lo, x.hi])
  have hEnds : ∀ p ∈ ends, lo ≤ p ∧ p ≤ hi := by
    intro p hp
    change p ∈ sortNats (xs.flatMap fun x => [x.lo, x.hi]) at hp
    rw [sort_mem] at hp
    obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨hxlo, hs, hxhi, _⟩ := hxs x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨hxlo, Nat.le_trans hs hxhi⟩
    · exact ⟨Nat.le_trans hxlo hs, hxhi⟩
  have hsort := sort_pairwise (xs.flatMap fun x => [x.lo, x.hi])
  change ends.Pairwise (· ≤ ·) at hsort
  unfold weightedReciprocalLower
  change (match ends with
    | [] => 0
    | first :: rest => weightedSegmentsLower xs den first rest) ≤ _
  generalize hends : ends = endpoints at hEnds hsort ⊢
  cases endpoints with
  | nil => exact Nat.zero_le _
  | cons first rest =>
    obtain ⟨hleft, hright⟩ := hEnds first List.mem_cons_self
    apply Nat.le_trans (segmentUpper xs den hi (fun x hx => (hxs x hx).2.2.2)
      rest first (Nat.lt_of_lt_of_le hlo hleft) hright
      (fun x hx => (hEnds x (List.mem_cons_of_mem _ hx)).2) hsort)
    unfold mulDown
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _
      (Nat.sub_le_sub_right (Nat.div_le_div_left hleft hlo) _))

theorem thirdPrimeIntegralUpper (b1 b2 : ExponentCell) (den lo hi aMax sigmaMin half : Nat)
    (hlo : 0 < lo) :
    weightedReciprocalLower (thirdPrimeLowerIntervals b1 b2 lo hi aMax sigmaMin half) den ≤
      mulDown (floorScaled den lo - floorScaled den hi) omegaLower :=
  integralUpper _ den lo hi hlo (thirdPrimeInDomain b1 b2 lo hi aMax sigmaMin half)

end Landau.WholeCell766.BoundedTail


namespace Landau.WholeCell766.ShortTailBound

private def pairChildLower (ab : RecursiveAlphaBounds) (b1 b2 : ExponentCell) : Nat :=
  let selectedHi := b1.hi + b2.hi
  let byDelta := ceilScaled (2 * scale) (scale / 2 - selectedHi)
  let byBeta := ceilScaled (2 * scale) (3 * b2.lo)
  let direct := max byDelta byBeta
  if ab.aMax ≤ b1.lo + b2.lo ∧ selectedHi ≤ ab.sigmaMin then
    min direct (ceilScaled omegaUpper b2.lo)
  else if selectedHi ≤ ab.xiMin ∧ 0 < ab.gammaMin ∧ ab.gammaMax < b2.lo then
    if 0 < ab.gammaMax then
      let maxChildren := mulDown (floorScaled scale ab.gammaMax - floorScaled scale b2.lo) omegaLower
      min direct (ceilScaled omegaUpper ab.gammaMin - maxChildren)
    else 0
  else direct

private theorem pairChildLower_le (ab : RecursiveAlphaBounds) (b1 b2 : ExponentCell)
    (upper : Nat) (h : pairChildUpper ab b1 b2 = some upper) :
    pairChildLower ab b1 b2 ≤ upper := by
  by_cases hvalid : 0 < b2.lo ∧ b2.lo < b2.hi
  · by_cases hdelta : scale / 2 - (b1.hi + b2.hi) = 0
    · simp only [pairChildUpper, if_pos hvalid, if_pos hdelta, reduceCtorEq] at h
    · by_cases htype : ab.aMax ≤ b1.lo + b2.lo ∧ b1.hi + b2.hi ≤ ab.sigmaMin
      · simp only [pairChildUpper, if_pos hvalid, if_neg hdelta, if_pos htype,
          Option.some.injEq] at h
        simp only [pairChildLower, if_pos htype, h, Nat.le_refl]
      · by_cases hrec : b1.hi + b2.hi ≤ ab.xiMin ∧
            0 < ab.gammaMin ∧ ab.gammaMax < b2.lo
        · by_cases hmax : 0 < ab.gammaMax
          · let delta := scale / 2 - (b1.hi + b2.hi)
            let direct := max (ceilScaled (2 * scale) delta) (ceilScaled (2 * scale) (3 * b2.lo))
            let weighted := weightedReciprocalLower (thirdPrimeLowerIntervals b1 b2
              ab.gammaMax b2.lo ab.aMax ab.sigmaMin (scale / 2)) scale
            let estimate := mulDown (floorScaled scale ab.gammaMax - floorScaled scale b2.lo) omegaLower
            let base := ceilScaled omegaUpper ab.gammaMin
            simp only [pairChildUpper, if_pos hvalid, if_neg hdelta, if_neg htype, if_pos hrec] at h
            change
              (if weighted ≤ base then some (min direct (base - weighted)) else some direct) =
                some upper at h
            simp only [pairChildLower, if_neg htype, if_pos hrec, if_pos hmax]
            change min direct (base - estimate) ≤ upper
            have hgamma : 0 < ab.gammaMax := hmax
            have hbound : weighted ≤ estimate :=
              Landau.WholeCell766.BoundedTail.thirdPrimeIntegralUpper b1 b2 scale ab.gammaMax b2.lo
                ab.aMax ab.sigmaMin (scale / 2) hgamma
            by_cases hcut : weighted ≤ base
            · rw [if_pos hcut] at h
              rw [← Option.some.inj h]
              omega
            · rw [if_neg hcut] at h
              rw [← Option.some.inj h]
              exact Nat.min_le_left _ _
          · simp only [pairChildLower, if_neg htype, if_pos hrec, if_neg hmax, Nat.zero_le]
        · simp only [pairChildUpper, if_pos hvalid, if_neg hdelta, if_neg htype,
            if_neg hrec, Option.some.injEq] at h
          simp only [pairChildLower, if_neg htype, if_neg hrec, h, Nat.le_refl]
  · simp only [pairChildUpper, if_neg hvalid, reduceCtorEq] at h

private theorem mulUp_mono_left {a b : Nat} (h : a ≤ b) (c : Nat) :
    mulUp a c ≤ mulUp b c := by
  unfold mulUp
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right c h) scale) 1)

private def childStep (ab : RecursiveAlphaBounds) (b1 : ExponentCell) (steps : Nat)
    (answer : Option Nat) (i : Nat) : Option Nat :=
  match answer with
  | none => none
  | some subtotal =>
    let b2 := equalExponentCell ab.gammaMin b1.hi i steps
    match pairChildUpper ab b1 b2 with
    | none => none
    | some upper =>
      let logUpper := ceilScaled (b2.hi - b2.lo) b2.lo
      some (subtotal + mulUp upper logUpper)

private theorem childFoldl_none (ab : RecursiveAlphaBounds) (b1 : ExponentCell)
    (steps : Nat) (xs : List Nat) :
    xs.foldl (childStep ab b1 steps) none = none := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simpa only [List.foldl_cons, childStep] using ih

private def childTermLower (ab : RecursiveAlphaBounds) (b1 : ExponentCell) (steps i : Nat) :
    Nat :=
  let b2 := equalExponentCell ab.gammaMin b1.hi i steps
  mulUp (pairChildLower ab b1 b2) (ceilScaled (b2.hi - b2.lo) b2.lo)

private theorem childFoldl_lower_bound (ab : RecursiveAlphaBounds) (b1 : ExponentCell)
    (steps : Nat) (xs : List Nat) (subtotal total : Nat)
    (h : xs.foldl (childStep ab b1 steps) (some subtotal) = some total) :
    subtotal + (xs.map (childTermLower ab b1 steps)).sum ≤ total := by
  induction xs generalizing subtotal total with
  | nil =>
    simp only [List.foldl_nil, Option.some.injEq] at h
    simp [h]
  | cons i xs ih =>
    rw [List.foldl_cons] at h
    cases hv : pairChildUpper ab b1 (equalExponentCell ab.gammaMin b1.hi i steps) with
    | none => simp only [childStep, hv, childFoldl_none, reduceCtorEq] at h
    | some w =>
      let b2 := equalExponentCell ab.gammaMin b1.hi i steps
      let logUpper := ceilScaled (b2.hi - b2.lo) b2.lo
      have h' : xs.foldl (childStep ab b1 steps) (some (subtotal + mulUp w logUpper)) =
          some total := by
        simpa only [childStep, hv] using h
      have hs := ih _ _ h'
      have hl : childTermLower ab b1 steps i ≤ mulUp w logUpper :=
        mulUp_mono_left (pairChildLower_le ab b1 b2 w hv) logUpper
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Omit the children whose evaluation uses recursive interval weights. -/
def childrenLower (ab : RecursiveAlphaBounds) (steps row : Nat) : Nat :=
  let b1 := equalExponentCell ab.tauMax ab.aMin row steps
  ((List.range steps).map (childTermLower ab b1 steps)).sum

private theorem childrenLower_le (ab : RecursiveAlphaBounds) (steps row upper : Nat)
    (h : tailChildrenUpper ab steps row = some upper) :
    childrenLower ab steps row ≤ upper := by
  let b1 := equalExponentCell ab.tauMax ab.aMin row steps
  change (List.range steps).foldl (childStep ab b1 steps) (some 0) = some upper at h
  simpa only [childrenLower, Nat.zero_add] using
    childFoldl_lower_bound ab b1 steps (List.range steps) 0 upper h

theorem recursiveTailRowLower_eq_zero (ab : RecursiveAlphaBounds) (steps row : Nat)
    (h : floorScaled omegaLower ab.gammaMax ≤ childrenLower ab steps row) :
    recursiveTailRowLower ab steps row = 0 := by
  dsimp only [recursiveTailRowLower]
  by_cases hvalid : 0 < (equalExponentCell ab.tauMax ab.aMin row steps).lo ∧
      (equalExponentCell ab.tauMax ab.aMin row steps).lo <
        (equalExponentCell ab.tauMax ab.aMin row steps).hi
  · rw [if_pos hvalid]
    cases hv : tailChildrenUpper ab steps row with
    | none => rfl
    | some upper =>
      have hUpper := Nat.le_trans h (childrenLower_le ab steps row upper hv)
      simp only [tailContribution, if_neg (Nat.not_lt.mpr hUpper)]
  · rw [if_neg hvalid]

theorem recursiveTailChunk_eq_zero_of_check (ab : RecursiveAlphaBounds)
    (steps start len : Nat)
    (hcheck : (List.range len).all (fun row =>
      decide (floorScaled omegaLower ab.gammaMax ≤ childrenLower ab steps (start + row))) =
        true) :
    recursiveTailChunk ab steps start len = 0 := by
  unfold recursiveTailChunk
  have hmap :
      (List.range len).map (fun i => recursiveTailRowLower ab steps (start + i)) =
        (List.range len).map (fun _ => (0 : Nat)) := by
    apply List.map_congr_left
    intro i hi
    exact recursiveTailRowLower_eq_zero ab steps (start + i)
      (of_decide_eq_true (List.all_eq_true.mp hcheck i hi))
  rw [hmap]
  generalize List.range len = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add, ih]

theorem recursiveTailChunk_eq_zero (ab : RecursiveAlphaBounds) (steps start len : Nat)
    (h : ∀ row : Fin len,
      floorScaled omegaLower ab.gammaMax ≤ childrenLower ab steps (start + row.val)) :
    recursiveTailChunk ab steps start len = 0 := by
  unfold recursiveTailChunk
  have hmap :
      (List.range len).map (fun i => recursiveTailRowLower ab steps (start + i)) =
        (List.range len).map (fun _ => (0 : Nat)) := by
    apply List.map_congr_left
    intro i hi
    exact recursiveTailRowLower_eq_zero ab steps (start + i) (h ⟨i, List.mem_range.mp hi⟩)
  rw [hmap]
  generalize List.range len = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add, ih]

end Landau.WholeCell766.ShortTailBound

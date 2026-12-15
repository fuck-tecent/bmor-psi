import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCompactEndpoints.CompactEndpoints

/-
SPDX-License-Identifier: Apache-2.0
Skip sieve thresholds whose clipped interval is empty. Keep only the heaviest
interval among thresholds clipped to the same domain endpoint.
-/

namespace Landau

private def intervalEndpoints (xs : List WeightedInterval) : List Nat :=
  xs.flatMap fun x => [x.lo, x.hi]

private abbrev SameSweepData (xs ys : List WeightedInterval) : Prop :=
  (∀ e, e ∈ intervalEndpoints xs ↔ e ∈ intervalEndpoints ys) ∧
    (∀ lo hi, maxCoveringWeight xs lo hi = maxCoveringWeight ys lo hi)

private theorem sameSweepData_refl (xs : List WeightedInterval) : SameSweepData xs xs :=
  ⟨fun _ => Iff.rfl, fun _ _ => rfl⟩

private theorem sameSweepData_symm {xs ys : List WeightedInterval}
    (h : SameSweepData xs ys) : SameSweepData ys xs :=
  ⟨fun e => (h.1 e).symm, fun lo hi => (h.2 lo hi).symm⟩

private theorem sameSweepData_trans {xs ys zs : List WeightedInterval}
    (hxy : SameSweepData xs ys) (hyz : SameSweepData ys zs) : SameSweepData xs zs :=
  ⟨fun e => (hxy.1 e).trans (hyz.1 e), fun lo hi => (hxy.2 lo hi).trans (hyz.2 lo hi)⟩

private theorem mem_intervalEndpoints_cons (e : Nat) (x : WeightedInterval)
    (xs : List WeightedInterval) :
    e ∈ intervalEndpoints (x :: xs) ↔ e = x.lo ∨ e = x.hi ∨ e ∈ intervalEndpoints xs := by
  simp only [intervalEndpoints, List.flatMap_cons, List.cons_append, List.nil_append,
    List.mem_cons]

private theorem coveringWeight_cons (x : WeightedInterval) (xs : List WeightedInterval)
    (lo hi : Nat) :
    maxCoveringWeight (x :: xs) lo hi =
      max (if x.lo ≤ lo ∧ hi ≤ x.hi then x.weight else 0) (maxCoveringWeight xs lo hi) := by
  change maxCoveringWeight ([x] ++ xs) lo hi = _
  rw [maxCoveringWeight_append]
  simp only [maxCoveringWeight, List.foldl_cons, List.foldl_nil, Nat.zero_max]

private theorem sameSweepData_cons (x : WeightedInterval) {xs ys : List WeightedInterval}
    (h : SameSweepData xs ys) : SameSweepData (x :: xs) (x :: ys) := by
  constructor
  · intro e
    simp only [mem_intervalEndpoints_cons, h.1 e]
  · intro lo hi
    simp only [coveringWeight_cons, h.2 lo hi]

private theorem sameSweepData_drop (strong weak : WeightedInterval) (xs : List WeightedInterval)
    (hlo : weak.lo = strong.lo) (hhi : weak.hi = strong.hi) (hw : weak.weight ≤ strong.weight) :
    SameSweepData (strong :: weak :: xs) (strong :: xs) := by
  constructor
  · intro e
    simp only [mem_intervalEndpoints_cons, hlo, hhi]
    tauto
  · intro lo hi
    simp only [coveringWeight_cons, hlo, hhi]
    by_cases h : strong.lo ≤ lo ∧ hi ≤ strong.hi
    · simp only [if_pos h, ← max_assoc, Nat.max_eq_left hw]
    · simp only [if_neg h, Nat.zero_max]

private theorem mem_dedupFrom_cons (e : Nat) (xs : List Nat) (previous : Nat) :
    e ∈ previous :: dedupFrom previous xs ↔ e ∈ previous :: xs := by
  induction xs generalizing previous with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = previous
    · subst x
      rw [dedupFrom, if_pos rfl, ih]
      simp only [List.mem_cons, ← or_assoc, or_self]
    · rw [dedupFrom, if_neg h]
      simpa only [List.mem_cons] using (or_congr_right (a := e = previous) (ih x))

private theorem mem_dedupAdjacent_iff (e : Nat) (xs : List Nat) :
    e ∈ dedupAdjacent xs ↔ e ∈ xs := by
  cases xs with
  | nil => rfl
  | cons x xs => exact mem_dedupFrom_cons e xs x

private theorem dedupFrom_strictlySorted (xs : List Nat) (previous : Nat)
    (h : (previous :: xs).Pairwise (· ≤ ·)) :
    (previous :: dedupFrom previous xs).Pairwise (· < ·) := by
  induction xs generalizing previous with
  | nil =>
    change (previous :: []).Pairwise (· < ·)
    exact List.Pairwise.cons (fun _ h => False.elim (List.not_mem_nil h)) List.Pairwise.nil
  | cons x xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    by_cases he : x = previous
    · subst x
      rw [dedupFrom, if_pos rfl]
      exact ih previous htail
    · simp only [dedupFrom, if_neg he]
      have hlt : previous < x :=
        Nat.lt_of_le_of_ne (hhead x List.mem_cons_self) (Ne.symm he)
      have hrest := ih x htail
      refine List.Pairwise.cons ?_ hrest
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hlt
      · exact Nat.lt_trans hlt ((List.pairwise_cons.mp hrest).1 z hz)

private theorem dedupSortedEndpoints_eq {xs ys : List Nat}
    (h : ∀ e, e ∈ xs ↔ e ∈ ys) :
    dedupAdjacent (sortNats xs) = dedupAdjacent (sortNats ys) := by
  have hs (zs : List Nat) : (dedupAdjacent (sortNats zs)).Pairwise (· < ·) := by
    cases hsort : sortNats zs with
    | nil => exact List.Pairwise.nil
    | cons z rest =>
      have hzs : (z :: rest).Pairwise (· ≤ ·) := by
        rw [← hsort]
        exact sortNats_pairwise zs
      exact dedupFrom_strictlySorted rest z hzs
  have hm (zs : List Nat) (e : Nat) : e ∈ dedupAdjacent (sortNats zs) ↔ e ∈ zs := by
    rw [mem_dedupAdjacent_iff]
    exact (sortNats_perm zs).mem_iff
  have hd (zs : List Nat) : (dedupAdjacent (sortNats zs)).Nodup :=
    (hs zs).imp (fun hab => Nat.ne_of_lt hab)
  apply List.Perm.eq_of_pairwise' ((hs xs).imp (fun hab => Nat.le_of_lt hab))
    ((hs ys).imp (fun hab => Nat.le_of_lt hab))
  apply (List.perm_ext_iff_of_nodup (hd xs) (hd ys)).mpr
  intro e
  exact (hm xs e).trans ((h e).trans (hm ys e).symm)

private def integrateEndpoints (xs : List WeightedInterval) (den : Nat) : List Nat → Nat
  | [] => 0
  | first :: rest => weightedSegmentsLower xs den first rest

private theorem integrateEndpoints_dedup (xs : List WeightedInterval) (den : Nat) (es : List Nat) :
    integrateEndpoints xs den (dedupAdjacent es) = integrateEndpoints xs den es := by
  cases es with
  | nil => rfl
  | cons first rest => exact weightedSegmentsLower_dedupFrom xs den rest first

private theorem weightedReciprocalLowerCompact_eq_of_sameSweepData
    {xs ys : List WeightedInterval} (den : Nat) (h : SameSweepData xs ys) :
    weightedReciprocalLowerCompact xs den = weightedReciprocalLowerCompact ys den := by
  rw [weightedReciprocalLowerCompact_eq_lower, weightedReciprocalLowerCompact_eq_lower]
  change integrateEndpoints xs den (sortNats (intervalEndpoints xs)) =
    integrateEndpoints ys den (sortNats (intervalEndpoints ys))
  rw [← integrateEndpoints_dedup xs den (sortNats (intervalEndpoints xs)),
    ← integrateEndpoints_dedup ys den (sortNats (intervalEndpoints ys)),
    dedupSortedEndpoints_eq h.1]
  cases dedupAdjacent (sortNats (intervalEndpoints ys)) with
  | nil => rfl
  | cons first rest =>
    exact weightedSegmentsLower_congr_of_mem den rest first (fun lo hi _ => h.2 lo hi)

private def thresholdDenominator (t : SieveThreshold) : Nat :=
  t.p + t.q

private def thresholdUpper (residual : Nat) (t : SieveThreshold) : Nat :=
  t.q * residual / thresholdDenominator t

private abbrev thresholdOrder (a b : SieveThreshold) : Prop :=
  b.q * thresholdDenominator a ≤ a.q * thresholdDenominator b ∧ a.weight ≤ b.weight

private instance : DecidableRel thresholdOrder := fun a b => by
  unfold thresholdOrder
  infer_instance

private abbrev validThreshold (t : SieveThreshold) : Prop :=
  0 < thresholdDenominator t ∧ 0 < t.weight

private instance : DecidablePred validThreshold := fun t => by
  unfold validThreshold
  infer_instance

set_option maxRecDepth 4096 in
private theorem sieveThresholdsFast_ordered : sieveThresholdsFast.Pairwise thresholdOrder := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem sieveThresholdsFast_valid : ∀ t ∈ sieveThresholdsFast, validThreshold t := by
  decide +kernel

private theorem thresholdUpper_antitone (residual : Nat) {a b : SieveThreshold}
    (ha : validThreshold a) (hb : validThreshold b) (h : thresholdOrder a b) :
    thresholdUpper residual b ≤ thresholdUpper residual a := by
  change thresholdUpper residual b ≤ a.q * residual / thresholdDenominator a
  apply (Nat.le_div_iff_mul_le ha.1).mpr
  refine Nat.le_of_mul_le_mul_right ?_ hb.1
  calc
    thresholdUpper residual b * thresholdDenominator a * thresholdDenominator b =
        (thresholdUpper residual b * thresholdDenominator b) * thresholdDenominator a := by
      ac_rfl
    _ ≤ (b.q * residual) * thresholdDenominator a :=
      Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = (b.q * thresholdDenominator a) * residual := by ac_rfl
    _ ≤ (a.q * thresholdDenominator b) * residual := Nat.mul_le_mul_right _ h.1
    _ = (a.q * residual) * thresholdDenominator b := by ac_rfl

private def thresholdStep (domainLo domainHi residual : Nat)
    (xs : List WeightedInterval) (t : SieveThreshold) : List WeightedInterval :=
  addWeightedClipped domainLo (thresholdUpper residual t) t.weight domainLo domainHi xs

private theorem thresholdStep_of_expired (domainLo domainHi residual : Nat)
    (xs : List WeightedInterval) (t : SieveThreshold) (ht : thresholdUpper residual t ≤ domainLo) :
    thresholdStep domainLo domainHi residual xs t = xs := by
  have h : ¬ (max domainLo domainLo < min (thresholdUpper residual t) domainHi ∧
      0 < t.weight) := fun hc =>
    (Nat.not_lt_of_ge (Nat.le_trans (min_le_left _ _) ht))
      (Nat.lt_of_le_of_lt (le_max_left _ _) hc.1)
  simp only [thresholdStep, addWeightedClipped, if_neg h]

private theorem thresholdStep_of_capped (domainLo domainHi residual : Nat)
    (xs : List WeightedInterval) (t : SieveThreshold)
    (hDomain : domainLo < domainHi) (hWeight : 0 < t.weight)
    (ht : domainHi ≤ thresholdUpper residual t) :
    thresholdStep domainLo domainHi residual xs t = ⟨domainLo, domainHi, t.weight⟩ :: xs := by
  simp only [thresholdStep, addWeightedClipped, max_self, min_eq_right ht]
  rw [if_pos (show domainLo < domainHi ∧ 0 < t.weight from ⟨hDomain, hWeight⟩)]

private theorem thresholdStep_of_interior (domainLo domainHi residual : Nat)
    (xs : List WeightedInterval) (t : SieveThreshold) (hWeight : 0 < t.weight)
    (hLo : domainLo < thresholdUpper residual t) (hHi : thresholdUpper residual t < domainHi) :
    thresholdStep domainLo domainHi residual xs t =
      ⟨domainLo, thresholdUpper residual t, t.weight⟩ :: xs := by
  simp only [thresholdStep, addWeightedClipped, max_self, min_eq_left (Nat.le_of_lt hHi)]
  rw [if_pos (show domainLo < thresholdUpper residual t ∧ 0 < t.weight from ⟨hLo, hWeight⟩)]

private theorem thresholdFoldl_of_expired (domainLo domainHi residual : Nat)
    (ts : List SieveThreshold) (xs : List WeightedInterval)
    (h : ∀ t ∈ ts, thresholdUpper residual t ≤ domainLo) :
    ts.foldl (thresholdStep domainLo domainHi residual) xs = xs := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldl_cons, thresholdStep_of_expired _ _ _ _ _ (h t List.mem_cons_self)]
    exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu))

private theorem thresholdFoldl_of_emptyDomain (domainLo domainHi residual : Nat)
    (ts : List SieveThreshold) (xs : List WeightedInterval) (h : domainHi ≤ domainLo) :
    ts.foldl (thresholdStep domainLo domainHi residual) xs = xs := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have hlt : ¬ (max domainLo domainLo < min (thresholdUpper residual t) domainHi ∧
        0 < t.weight) := fun hc =>
      (Nat.not_lt_of_ge (Nat.le_trans (min_le_right _ _) h))
        (Nat.lt_of_le_of_lt (le_max_left _ _) hc.1)
    rw [List.foldl_cons]
    simp only [thresholdStep, addWeightedClipped, if_neg hlt]
    exact ih

private theorem sameSweepData_thresholdFoldl (domainLo domainHi residual : Nat)
    (ts : List SieveThreshold) {xs ys : List WeightedInterval} (h : SameSweepData xs ys) :
    SameSweepData (ts.foldl (thresholdStep domainLo domainHi residual) xs)
      (ts.foldl (thresholdStep domainLo domainHi residual) ys) := by
  induction ts generalizing xs ys with
  | nil => exact h
  | cons t ts ih =>
    simp only [List.foldl_cons]
    apply ih
    dsimp only [thresholdStep, addWeightedClipped]
    by_cases hc : max domainLo domainLo < min (thresholdUpper residual t) domainHi ∧
        0 < t.weight
    · simp only [if_pos hc]
      exact sameSweepData_cons _ h
    · simp only [if_neg hc]
      exact h

private def flushCappedThreshold (domainLo domainHi : Nat) (pending : Option Nat)
    (xs : List WeightedInterval) : List WeightedInterval :=
  match pending with
  | none => xs
  | some weight => ⟨domainLo, domainHi, weight⟩ :: xs

/-- The thresholds are processed in order of decreasing upper endpoint. An expired
threshold ends the scan. For a threshold clipped to the top of the domain,
remember its weight until the scan reaches a distinct endpoint. -/
private def foldClippedThresholds (domainLo domainHi residual : Nat) :
    List SieveThreshold → Option Nat → List WeightedInterval → List WeightedInterval
  | [], pending, xs => flushCappedThreshold domainLo domainHi pending xs
  | t :: ts, pending, xs =>
    let numerator := t.q * residual
    let denominator := thresholdDenominator t
    if numerator < (domainLo + 1) * denominator then
      flushCappedThreshold domainLo domainHi pending xs
    else if domainHi * denominator ≤ numerator then
      foldClippedThresholds domainLo domainHi residual ts (some t.weight) xs
    else
      foldClippedThresholds domainLo domainHi residual ts none
        (⟨domainLo, thresholdUpper residual t, t.weight⟩ ::
          flushCappedThreshold domainLo domainHi pending xs)

private theorem foldClippedThresholds_sound (domainLo domainHi residual : Nat)
    (hDomain : domainLo < domainHi) (ts : List SieveThreshold) (pending : Option Nat)
    (xs : List WeightedInterval) (hSorted : ts.Pairwise thresholdOrder)
    (hValid : ∀ t ∈ ts, validThreshold t)
    (hPending : ∀ w, pending = some w → ∀ t ∈ ts, w ≤ t.weight) :
    SameSweepData (foldClippedThresholds domainLo domainHi residual ts pending xs)
      (ts.foldl (thresholdStep domainLo domainHi residual)
        (flushCappedThreshold domainLo domainHi pending xs)) := by
  induction ts generalizing pending xs with
  | nil => exact sameSweepData_refl _
  | cons t ts ih =>
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hSorted
    have ht := hValid t List.mem_cons_self
    have hRest : ∀ u ∈ ts, validThreshold u := fun u hu => hValid u (List.mem_cons_of_mem _ hu)
    simp only [foldClippedThresholds]
    by_cases hExpired : t.q * residual < (domainLo + 1) * thresholdDenominator t
    · rw [if_pos hExpired]
      have hlt : thresholdUpper residual t < domainLo + 1 :=
        (Nat.div_lt_iff_lt_mul ht.1).mpr hExpired
      have hAll : ∀ u ∈ t :: ts, thresholdUpper residual u ≤ domainLo := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact Nat.le_of_lt_succ hlt
        · exact Nat.le_trans (thresholdUpper_antitone residual ht (hRest u hu) (hHead u hu))
            (Nat.le_of_lt_succ hlt)
      rw [thresholdFoldl_of_expired _ _ _ _ _ hAll]
      exact sameSweepData_refl _
    · rw [if_neg hExpired, List.foldl_cons]
      by_cases hCapped : domainHi * thresholdDenominator t ≤ t.q * residual
      · rw [if_pos hCapped]
        have hCap : domainHi ≤ thresholdUpper residual t :=
          (Nat.le_div_iff_mul_le ht.1).mpr hCapped
        rw [thresholdStep_of_capped _ _ _ _ _ hDomain ht.2 hCap]
        refine sameSweepData_trans (ih (some t.weight) xs hTail hRest ?_) ?_
        · intro w hw u hu
          have hw' : t.weight = w := Option.some.inj hw
          rw [← hw']
          exact (hHead u hu).2
        · apply sameSweepData_thresholdFoldl
          cases pending with
          | none => exact sameSweepData_refl _
          | some w =>
            exact sameSweepData_symm (sameSweepData_drop _ _ xs rfl rfl
              (hPending w rfl t List.mem_cons_self))
      · rw [if_neg hCapped]
        have hLo : domainLo < thresholdUpper residual t :=
          Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le ht.1).mpr (Nat.le_of_not_lt hExpired))
        have hHi : thresholdUpper residual t < domainHi :=
          (Nat.div_lt_iff_lt_mul ht.1).mpr (Nat.lt_of_not_ge hCapped)
        rw [thresholdStep_of_interior _ _ _ _ _ ht.2 hLo hHi]
        exact ih none _ hTail hRest (by intro w hw; cases hw)

private def lastSieveThreshold : SieveThreshold :=
  { p := 4, q := 1, weight := 500000000000 }

set_option maxRecDepth 4096 in
private theorem sieveThresholdsFast_le_last :
    ∀ t ∈ sieveThresholdsFast, thresholdOrder t lastSieveThreshold := by
  decide +kernel

private theorem sieveThresholdsFast_append_last :
    sieveThresholdsFast = sieveThresholdsFast.dropLast ++ [lastSieveThreshold] := by
  rfl

private theorem sameSweepData_of_all_capped (domainLo domainHi residual : Nat)
    (hDomain : domainLo < domainHi) (ts : List SieveThreshold) (xs : List WeightedInterval)
    (weight : Nat)
    (h : ∀ t ∈ ts, domainHi ≤ thresholdUpper residual t ∧ 0 < t.weight ∧ t.weight ≤ weight) :
    SameSweepData (⟨domainLo, domainHi, weight⟩ :: ts.foldl
        (thresholdStep domainLo domainHi residual) xs)
      (⟨domainLo, domainHi, weight⟩ :: xs) := by
  induction ts generalizing xs with
  | nil => exact sameSweepData_refl _
  | cons t ts ih =>
    obtain ⟨hCap, hWeight, hMax⟩ := h t List.mem_cons_self
    rw [List.foldl_cons, thresholdStep_of_capped _ _ _ _ _ hDomain hWeight hCap]
    exact sameSweepData_trans
      (ih _ (fun u hu => h u (List.mem_cons_of_mem _ hu)))
      (sameSweepData_drop _ _ xs rfl rfl hMax)

private theorem sieveThresholdsFast_all_capped (domainLo domainHi residual : Nat)
    (xs : List WeightedInterval) (hDomain : domainLo < domainHi) (hCap : 5 * domainHi ≤ residual) :
    SameSweepData (⟨domainLo, domainHi, lastSieveThreshold.weight⟩ :: xs)
      (sieveThresholdsFast.foldl (thresholdStep domainLo domainHi residual) xs) := by
  have hLastValid : validThreshold lastSieveThreshold := by decide +kernel
  have hLastCap : domainHi ≤ thresholdUpper residual lastSieveThreshold := by
    have h : domainHi ≤ residual / 5 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < (5 : Nat))).mpr (by
      simpa only [Nat.mul_comm] using hCap)
    simpa only [thresholdUpper, thresholdDenominator, lastSieveThreshold, Nat.one_mul] using h
  have hCfg : ∀ t ∈ sieveThresholdsFast.dropLast,
      domainHi ≤ thresholdUpper residual t ∧ 0 < t.weight ∧ t.weight ≤ lastSieveThreshold.weight := by
    intro t ht
    have ht' : t ∈ sieveThresholdsFast := by
      exact List.mem_of_mem_dropLast ht
    have hValid := sieveThresholdsFast_valid t ht'
    have hOrder := sieveThresholdsFast_le_last t ht'
    exact ⟨Nat.le_trans hLastCap (thresholdUpper_antitone residual hValid hLastValid hOrder),
      hValid.2, hOrder.2⟩
  rw [sieveThresholdsFast_append_last, List.foldl_append]
  change SameSweepData (⟨domainLo, domainHi, lastSieveThreshold.weight⟩ :: xs)
    (thresholdStep domainLo domainHi residual
      (sieveThresholdsFast.dropLast.foldl (thresholdStep domainLo domainHi residual) xs)
      lastSieveThreshold)
  rw [thresholdStep_of_capped _ _ _ _ _ hDomain hLastValid.2 hLastCap]
  exact sameSweepData_symm (sameSweepData_of_all_capped domainLo domainHi residual hDomain
    sieveThresholdsFast.dropLast xs lastSieveThreshold.weight hCfg)

private def thirdPrimeInitialIntervals (b1 b2 : ExponentCell)
    (domainLo domainHi aMax sigmaMin : Nat) : List WeightedInterval :=
  if aMax ≤ b1.lo + b2.lo ∧ b1.hi + b2.hi ≤ sigmaMin then
    addWeightedClipped domainLo domainHi omegaLower domainLo domainHi []
  else
    let xs := addWeightedClipped (aMax - b1.lo) (sigmaMin - b1.hi)
      omegaLower domainLo domainHi []
    let xs := addWeightedClipped (aMax - b2.lo) (sigmaMin - b2.hi)
      omegaLower domainLo domainHi xs
    addWeightedClipped (aMax - b1.lo - b2.lo)
      (sigmaMin - b1.hi - b2.hi) omegaLower domainLo domainHi xs

private theorem addWeightedClipped_of_emptyDomain
    (lo hi weight domainLo domainHi : Nat) (xs : List WeightedInterval)
    (h : domainHi ≤ domainLo) :
    addWeightedClipped lo hi weight domainLo domainHi xs = xs := by
  have hlt : ¬ (max lo domainLo < min hi domainHi ∧ 0 < weight) := fun hc =>
    (Nat.not_lt_of_ge (Nat.le_trans (min_le_right _ _) h))
      (Nat.lt_of_le_of_lt (le_max_right _ _) hc.1)
  simp only [addWeightedClipped, if_neg hlt]

/-- Clip the threshold list before evaluating any rounded reciprocals. -/
def thirdPrimeLowerIntervalsPruned (b1 b2 : ExponentCell)
    (domainLo domainHi aMax sigmaMin half : Nat) : List WeightedInterval :=
  if domainLo < domainHi then
    let initial := thirdPrimeInitialIntervals b1 b2 domainLo domainHi aMax sigmaMin
    let residual := half - b1.hi - b2.hi
    if 5 * domainHi ≤ residual then
      ⟨domainLo, domainHi, lastSieveThreshold.weight⟩ :: initial
    else
      foldClippedThresholds domainLo domainHi residual sieveThresholdsFast none initial
  else []

theorem thirdPrimeLowerIntervalsPruned_eq (b1 b2 : ExponentCell)
    (domainLo domainHi aMax sigmaMin half den : Nat) :
    weightedReciprocalLowerCompact
        (thirdPrimeLowerIntervalsPruned b1 b2 domainLo domainHi aMax sigmaMin half) den =
      weightedReciprocalLowerCompact
        (thirdPrimeLowerIntervalsFast b1 b2 domainLo domainHi aMax sigmaMin half) den := by
  apply weightedReciprocalLowerCompact_eq_of_sameSweepData
  unfold thirdPrimeLowerIntervalsPruned
  by_cases hDomain : domainLo < domainHi
  · rw [if_pos hDomain]
    let initial := thirdPrimeInitialIntervals b1 b2 domainLo domainHi aMax sigmaMin
    let residual := half - b1.hi - b2.hi
    change SameSweepData
      (if 5 * domainHi ≤ residual then ⟨domainLo, domainHi, lastSieveThreshold.weight⟩ :: initial
        else foldClippedThresholds domainLo domainHi residual sieveThresholdsFast none initial)
      (sieveThresholdsFast.foldl (thresholdStep domainLo domainHi residual) initial)
    by_cases hCap : 5 * domainHi ≤ residual
    · rw [if_pos hCap]
      exact sieveThresholdsFast_all_capped domainLo domainHi residual initial hDomain hCap
    · rw [if_neg hCap]
      exact foldClippedThresholds_sound domainLo domainHi residual hDomain sieveThresholdsFast
        none initial sieveThresholdsFast_ordered sieveThresholdsFast_valid
        (by intro weight h; cases h)
  · rw [if_neg hDomain]
    change SameSweepData [] (sieveThresholdsFast.foldl
      (thresholdStep domainLo domainHi (half - b1.hi - b2.hi))
      (thirdPrimeInitialIntervals b1 b2 domainLo domainHi aMax sigmaMin))
    have hEmpty := Nat.le_of_not_lt hDomain
    rw [thresholdFoldl_of_emptyDomain _ _ _ _ _ hEmpty]
    have hClip (lo hi weight : Nat) (xs : List WeightedInterval) :
        addWeightedClipped lo hi weight domainLo domainHi xs = xs :=
      addWeightedClipped_of_emptyDomain lo hi weight domainLo domainHi xs hEmpty
    simpa only [thirdPrimeInitialIntervals, hClip, ite_self] using (sameSweepData_refl [])

/-- Three-prime box sum with clipping during threshold generation. -/
def weightedRowBoxSumPruned (n b i den i1 : Nat) : Nat :=
  let b1 : ExponentCell :=
    { lo := commonBetaNum n b i i1
      hi := commonBetaNum n b i (i1 + 1) }
  let domainLo := commonBetaNum n b i 0
  let aMax := (2 * n + i + 1) * 6 * b
  let sigmaMin := (10 * n - i - 1) * 2 * b
  let half := den / 2
  let squaredDen := den * den
  (List.range (i1 - 1)).foldl (fun total j =>
    let i2 := j + 1
    let b2 : ExponentCell :=
      { lo := commonBetaNum n b i i2
        hi := commonBetaNum n b i (i2 + 1) }
    let intervals := thirdPrimeLowerIntervalsPruned b1 b2 domainLo b2.lo aMax sigmaMin half
    let beta3Lower := weightedReciprocalLowerCompact intervals den
    let reciprocalB1B2 := floorScaled squaredDen (b1.hi * b2.hi)
    total + mulDown beta3Lower reciprocalB1B2) 0

theorem weightedRowBoxSumPruned_eq_compact (n b i den i1 : Nat) :
    weightedRowBoxSumPruned n b i den i1 = weightedRowBoxSumCompact n b i den i1 := by
  simp only [weightedRowBoxSumPruned, weightedRowBoxSumCompact, thirdPrimeLowerIntervalsPruned_eq]

def weightedTripleRowTermPruned (n b i den commonWidthLower i1 : Nat) : Nat :=
  mulDown (mulDown commonWidthLower commonWidthLower)
    (weightedRowBoxSumPruned n b i den i1)

theorem weightedTripleRowTermPruned_eq_compact (n b i den commonWidthLower i1 : Nat) :
    weightedTripleRowTermPruned n b i den commonWidthLower i1 =
      weightedTripleRowTermCompact n b i den commonWidthLower i1 := by
  simp only [weightedTripleRowTermPruned, weightedTripleRowTermCompact,
    weightedRowBoxSumPruned_eq_compact]

def weightedTripleChunkPruned (n b i den commonWidthLower start len : Nat) : Nat :=
  ((List.range len).map fun index =>
    weightedTripleRowTermPruned n b i den commonWidthLower (start + index + 1)).sum

theorem weightedTripleChunkPruned_eq_compact (n b i den commonWidthLower start len : Nat) :
    weightedTripleChunkPruned n b i den commonWidthLower start len =
      weightedTripleChunkCompact n b i den commonWidthLower start len := by
  simp only [weightedTripleChunkPruned, weightedTripleChunkCompact,
    weightedTripleRowTermPruned_eq_compact]

theorem weightedTripleChunkPruned_eq_shared (n b i den commonWidthLower start len : Nat) :
    weightedTripleChunkPruned n b i den commonWidthLower start len =
      weightedTripleChunkShared n b i den commonWidthLower start len :=
  (weightedTripleChunkPruned_eq_compact n b i den commonWidthLower start len).trans
    (weightedTripleChunkCompact_eq_shared n b i den commonWidthLower start len)

theorem weightedTripleChunkPruned_eq (n b i den commonWidthLower start len : Nat) :
    weightedTripleChunkPruned n b i den commonWidthLower start len =
      weightedTripleChunk n b i den commonWidthLower start len :=
  (weightedTripleChunkPruned_eq_compact n b i den commonWidthLower start len).trans
    (weightedTripleChunkCompact_eq n b i den commonWidthLower start len)

end Landau

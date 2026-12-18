import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction

namespace Landau.Landau512TailR1to160Bounds

private def pairChildLower (ab : RecursiveAlphaBounds) (b1 b2 : ExponentCell) : Nat :=
  let selectedHi := b1.hi + b2.hi
  let byDelta := ceilScaled (2 * scale) (scale / 2 - selectedHi)
  let byBeta := ceilScaled (2 * scale) (3 * b2.lo)
  let direct := max byDelta byBeta
  if ab.aMax ≤ b1.lo + b2.lo ∧ selectedHi ≤ ab.sigmaMin then
    min direct (ceilScaled omegaUpper b2.lo)
  else if selectedHi ≤ ab.xiMin ∧ 0 < ab.gammaMin ∧ ab.gammaMax < b2.lo then
    0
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
        · simp only [pairChildLower, if_neg htype, if_pos hrec, Nat.zero_le]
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

end Landau.Landau512TailR1to160Bounds

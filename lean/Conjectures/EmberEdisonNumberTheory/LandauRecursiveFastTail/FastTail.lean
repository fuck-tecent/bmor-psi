import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastWeightedTriple.FasterCoveringWeight

/-
SPDX-License-Identifier: Apache-2.0
Fast exact evaluation of the archived Landau recursive tail.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau

def sieveThresholdsFast : List SieveThreshold :=
  [{ p := 201, q := 100, weight := 9900745031 },
   { p := 21, q := 10, weight := 90702947845 },
   { p := 11, q := 5, weight := 165289256198 },
   { p := 23, q := 10, weight := 226843100189 },
   { p := 12, q := 5, weight := 277777777777 },
   { p := 5, q := 2, weight := 320000000000 },
   { p := 13, q := 5, weight := 355029585798 },
   { p := 27, q := 10, weight := 384087791495 },
   { p := 14, q := 5, weight := 408163265306 },
   { p := 29, q := 10, weight := 428061831153 },
   { p := 3, q := 1, weight := 444444444444 },
   { p := 31, q := 10, weight := 457856399583 },
   { p := 16, q := 5, weight := 468750000000 },
   { p := 33, q := 10, weight := 477502295684 },
   { p := 17, q := 5, weight := 484429065743 },
   { p := 7, q := 2, weight := 489795918367 },
   { p := 18, q := 5, weight := 493827160493 },
   { p := 37, q := 10, weight := 496712929145 },
   { p := 19, q := 5, weight := 498614958448 },
   { p := 39, q := 10, weight := 499671268902 },
   { p := 4, q := 1, weight := 500000000000 }]

set_option maxRecDepth 4096 in
theorem sieveThresholdsFast_eq : sieveThresholdsFast = sieveThresholds := by
  rfl

def thirdPrimeLowerIntervalsFast (b1 b2 : ExponentCell)
    (domainLo domainHi aMax sigmaMin half : Nat) : List WeightedInterval :=
  let initial :=
    if aMax ≤ b1.lo + b2.lo ∧ b1.hi + b2.hi ≤ sigmaMin then
      addWeightedClipped domainLo domainHi omegaLower domainLo domainHi []
    else
      let xs := addWeightedClipped (aMax - b1.lo) (sigmaMin - b1.hi)
        omegaLower domainLo domainHi []
      let xs := addWeightedClipped (aMax - b2.lo) (sigmaMin - b2.hi)
        omegaLower domainLo domainHi xs
      addWeightedClipped (aMax - b1.lo - b2.lo)
        (sigmaMin - b1.hi - b2.hi) omegaLower domainLo domainHi xs
  let residual := half - b1.hi - b2.hi
  sieveThresholdsFast.foldl (fun xs threshold =>
    let upper := threshold.q * residual / (threshold.p + threshold.q)
    addWeightedClipped domainLo upper threshold.weight domainLo domainHi xs)
    initial

theorem thirdPrimeLowerIntervalsFast_eq (b1 b2 : ExponentCell)
    (domainLo domainHi aMax sigmaMin half : Nat) :
    thirdPrimeLowerIntervalsFast b1 b2 domainLo domainHi aMax sigmaMin half =
      thirdPrimeLowerIntervals b1 b2 domainLo domainHi aMax sigmaMin half := by
  unfold thirdPrimeLowerIntervalsFast thirdPrimeLowerIntervals
  rw [sieveThresholdsFast_eq]

def pairChildUpperFast (ab : RecursiveAlphaBounds)
    (b1 b2 : ExponentCell) : Option Nat :=
  if 0 < b2.lo ∧ b2.lo < b2.hi then
    let selectedHi := b1.hi + b2.hi
    let deltaMin := scale / 2 - selectedHi
    if deltaMin = 0 then none
    else
      let byDelta := ceilScaled (2 * scale) deltaMin
      let byBeta := ceilScaled (2 * scale) (3 * b2.lo)
      let direct := max byDelta byBeta
      if ab.aMax ≤ b1.lo + b2.lo ∧ b1.hi + b2.hi ≤ ab.sigmaMin then
        some (min direct (ceilScaled omegaUpper b2.lo))
      else if selectedHi ≤ ab.xiMin ∧ 0 < ab.gammaMin ∧ ab.gammaMax < b2.lo then
        let intervals := thirdPrimeLowerIntervalsFast b1 b2 ab.gammaMax b2.lo
          ab.aMax ab.sigmaMin (scale / 2)
        let childrenLower := weightedReciprocalLowerFast intervals scale
        let baseUpper := ceilScaled omegaUpper ab.gammaMin
        if childrenLower ≤ baseUpper then
          some (min direct (baseUpper - childrenLower))
        else some direct
      else some direct
  else none

theorem pairChildUpperFast_eq (ab : RecursiveAlphaBounds)
    (b1 b2 : ExponentCell) :
    pairChildUpperFast ab b1 b2 = pairChildUpper ab b1 b2 := by
  unfold pairChildUpperFast pairChildUpper
  simp only [thirdPrimeLowerIntervalsFast_eq, weightedReciprocalLowerFast_eq]

def tailChildrenUpperFast (ab : RecursiveAlphaBounds) (steps rowIndex : Nat) : Option Nat :=
  let b1 := equalExponentCell ab.tauMax ab.aMin rowIndex steps
  (List.range steps).foldl (fun answer columnIndex =>
    match answer with
    | none => none
    | some subtotal =>
        let b2 := equalExponentCell ab.gammaMin b1.hi columnIndex steps
        match pairChildUpperFast ab b1 b2 with
        | none => none
        | some upper =>
            let logUpper := ceilScaled (b2.hi - b2.lo) b2.lo
            some (subtotal + mulUp upper logUpper)) (some 0)

theorem tailChildrenUpperFast_eq (ab : RecursiveAlphaBounds) (steps rowIndex : Nat) :
    tailChildrenUpperFast ab steps rowIndex = tailChildrenUpper ab steps rowIndex := by
  dsimp only [tailChildrenUpperFast, tailChildrenUpper]
  apply congrArg (fun step : Option Nat → Nat → Option Nat =>
    (List.range steps).foldl step (some 0))
  funext answer columnIndex
  cases answer with
  | none => rfl
  | some subtotal =>
    simp only [pairChildUpperFast_eq]
    let b1 := equalExponentCell ab.tauMax ab.aMin rowIndex steps
    let b2 := equalExponentCell ab.gammaMin b1.hi columnIndex steps
    show (match pairChildUpper ab b1 b2 with
        | none => none
        | some upper => some (subtotal + mulUp upper (ceilScaled (b2.hi - b2.lo) b2.lo))) = _
    cases pairChildUpper ab b1 b2 <;> rfl

def recursiveTailRowLowerFast (ab : RecursiveAlphaBounds)
    (steps rowIndex : Nat) : Nat :=
  let b1 := equalExponentCell ab.tauMax ab.aMin rowIndex steps
  if 0 < b1.lo ∧ b1.lo < b1.hi then
    match tailChildrenUpperFast ab steps rowIndex with
    | none => 0
    | some childrenUpper => tailContribution ab steps rowIndex childrenUpper
  else 0

theorem recursiveTailRowLowerFast_eq (ab : RecursiveAlphaBounds)
    (steps rowIndex : Nat) :
    recursiveTailRowLowerFast ab steps rowIndex =
      recursiveTailRowLower ab steps rowIndex := by
  unfold recursiveTailRowLowerFast recursiveTailRowLower
  by_cases h : 0 < (equalExponentCell ab.tauMax ab.aMin rowIndex steps).lo ∧
      (equalExponentCell ab.tauMax ab.aMin rowIndex steps).lo <
        (equalExponentCell ab.tauMax ab.aMin rowIndex steps).hi
  · simp only [if_pos h]
    rw [tailChildrenUpperFast_eq]
    cases tailChildrenUpper ab steps rowIndex <;> rfl
  · simp only [if_neg h]

def recursiveTailLowerFast (ab : RecursiveAlphaBounds) (steps : Nat) : Nat :=
  if 0 < ab.gammaMin ∧ ab.tauMax < ab.aMin then
    ((List.range steps).map (recursiveTailRowLowerFast ab steps)).sum
  else 0

theorem recursiveTailLowerFast_eq (ab : RecursiveAlphaBounds) (steps : Nat) :
    recursiveTailLowerFast ab steps = recursiveTailLower ab steps := by
  unfold recursiveTailLowerFast
  rw [recursiveTailLower_eq_sum]
  by_cases h : 0 < ab.gammaMin ∧ ab.tauMax < ab.aMin
  · simp only [if_pos h]
    have heq : recursiveTailRowLowerFast ab steps = recursiveTailRowLower ab steps := by
      funext i
      exact recursiveTailRowLowerFast_eq ab steps i
    rw [heq]
  · simp only [if_neg h]

def recursiveTailChunkFast (ab : RecursiveAlphaBounds)
    (steps start len : Nat) : Nat :=
  ((List.range len).map
    (fun index => recursiveTailRowLowerFast ab steps (start + index))).sum

theorem recursiveTailChunkFast_eq (ab : RecursiveAlphaBounds)
    (steps start len : Nat) :
    recursiveTailChunkFast ab steps start len =
      recursiveTailChunk ab steps start len := by
  simp only [recursiveTailChunkFast, recursiveTailChunk, recursiveTailRowLowerFast_eq]

theorem recursiveTailChunkFast_add (ab : RecursiveAlphaBounds)
    (steps start left right : Nat) :
    recursiveTailChunkFast ab steps start (left + right) =
      recursiveTailChunkFast ab steps start left +
        recursiveTailChunkFast ab steps (start + left) right := by
  unfold recursiveTailChunkFast
  rw [range_map_sum_add
    (fun index => recursiveTailRowLowerFast ab steps (start + index)) left right]
  simp only [Nat.add_assoc]

theorem recursiveTailLower_eq_chunksFast (ab : RecursiveAlphaBounds)
    (steps : Nat) (lens : List Nat) (hlens : lens.sum = steps) :
    recursiveTailLower ab steps =
      if 0 < ab.gammaMin ∧ ab.tauMax < ab.aMin then
        (chunkSums (recursiveTailRowLowerFast ab steps) lens 0).sum
      else 0 := by
  rw [recursiveTailLower_eq_chunks ab steps lens hlens]
  by_cases h : 0 < ab.gammaMin ∧ ab.tauMax < ab.aMin
  · simp only [if_pos h]
    have hfun : recursiveTailRowLower ab steps = recursiveTailRowLowerFast ab steps := by
      funext index
      exact (recursiveTailRowLowerFast_eq ab steps index).symm
    rw [hfun]
  · simp only [if_neg h]

theorem recursiveTailLowerFast_eq_chunks (ab : RecursiveAlphaBounds)
    (steps : Nat) (lens : List Nat) (hlens : lens.sum = steps) :
    recursiveTailLowerFast ab steps =
      if 0 < ab.gammaMin ∧ ab.tauMax < ab.aMin then
        (chunkSums (recursiveTailRowLowerFast ab steps) lens 0).sum
      else 0 := by
  rw [recursiveTailLowerFast_eq, recursiveTailLower_eq_chunksFast ab steps lens hlens]

end Landau

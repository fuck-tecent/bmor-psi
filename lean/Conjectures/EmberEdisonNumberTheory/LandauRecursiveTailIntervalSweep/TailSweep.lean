import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.LandauRecursivePrefixSweep.PrefixSweep

/-
SPDX-License-Identifier: Apache-2.0
Exact evaluation of the Landau recursive tail with the interval sweep.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau

def pairChildUpperSweep (ab : RecursiveAlphaBounds)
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
        let childrenLower := weightedReciprocalLowerSweep intervals scale
        let baseUpper := ceilScaled omegaUpper ab.gammaMin
        if childrenLower ≤ baseUpper then
          some (min direct (baseUpper - childrenLower))
        else some direct
      else some direct
  else none

theorem pairChildUpperSweep_eq (ab : RecursiveAlphaBounds)
    (b1 b2 : ExponentCell) :
    pairChildUpperSweep ab b1 b2 = pairChildUpperFast ab b1 b2 := by
  simp only [pairChildUpperSweep, pairChildUpperFast, weightedReciprocalLowerSweep_eq]

def tailChildrenUpperSweep (ab : RecursiveAlphaBounds) (steps rowIndex : Nat) : Option Nat :=
  let b1 := equalExponentCell ab.tauMax ab.aMin rowIndex steps
  (List.range steps).foldl (fun answer columnIndex =>
    match answer with
    | none => none
    | some subtotal =>
        let b2 := equalExponentCell ab.gammaMin b1.hi columnIndex steps
        match pairChildUpperSweep ab b1 b2 with
        | none => none
        | some upper =>
            let logUpper := ceilScaled (b2.hi - b2.lo) b2.lo
            some (subtotal + mulUp upper logUpper)) (some 0)

theorem tailChildrenUpperSweep_eq (ab : RecursiveAlphaBounds) (steps rowIndex : Nat) :
    tailChildrenUpperSweep ab steps rowIndex = tailChildrenUpperFast ab steps rowIndex := by
  dsimp only [tailChildrenUpperSweep, tailChildrenUpperFast]
  apply congrArg (fun step : Option Nat → Nat → Option Nat =>
    (List.range steps).foldl step (some 0))
  funext answer columnIndex
  cases answer with
  | none => rfl
  | some subtotal =>
    let b1 := equalExponentCell ab.tauMax ab.aMin rowIndex steps
    let b2 := equalExponentCell ab.gammaMin b1.hi columnIndex steps
    rw [pairChildUpperSweep_eq]
    cases pairChildUpperFast ab b1 b2 <;> rfl

def recursiveTailRowLowerSweep (ab : RecursiveAlphaBounds)
    (steps rowIndex : Nat) : Nat :=
  let b1 := equalExponentCell ab.tauMax ab.aMin rowIndex steps
  if 0 < b1.lo ∧ b1.lo < b1.hi then
    match tailChildrenUpperSweep ab steps rowIndex with
    | none => 0
    | some childrenUpper => tailContribution ab steps rowIndex childrenUpper
  else 0

theorem recursiveTailRowLowerSweep_eq (ab : RecursiveAlphaBounds) (steps rowIndex : Nat) :
    recursiveTailRowLowerSweep ab steps rowIndex = recursiveTailRowLowerFast ab steps rowIndex := by
  unfold recursiveTailRowLowerSweep recursiveTailRowLowerFast
  by_cases h : 0 < (equalExponentCell ab.tauMax ab.aMin rowIndex steps).lo ∧
    (equalExponentCell ab.tauMax ab.aMin rowIndex steps).lo <
      (equalExponentCell ab.tauMax ab.aMin rowIndex steps).hi
  · simp only [if_pos h]
    rw [tailChildrenUpperSweep_eq]
    cases tailChildrenUpperFast ab steps rowIndex <;> rfl
  · simp only [if_neg h]

/-- Sum the lower contributions of `len` consecutive rows starting at `start`. -/
def recursiveTailChunkSweep (ab : RecursiveAlphaBounds) (steps start len : Nat) : Nat :=
  ((List.range len).map
    (fun index => recursiveTailRowLowerSweep ab steps (start + index))).sum

theorem recursiveTailChunkSweep_eq (ab : RecursiveAlphaBounds) (steps start len : Nat) :
    recursiveTailChunkSweep ab steps start len = recursiveTailChunkFast ab steps start len := by
  simp only [recursiveTailChunkSweep, recursiveTailChunkFast, recursiveTailRowLowerSweep_eq]

end Landau

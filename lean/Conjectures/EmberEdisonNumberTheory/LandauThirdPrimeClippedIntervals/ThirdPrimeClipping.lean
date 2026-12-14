import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate

/-
SPDX-License-Identifier: Apache-2.0
Domain invariant for the archived third-prime interval evaluator.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Port

/-!
# Domain preservation for the third-prime clipping program

The statements in this file are purely about the actual natural-number
program.  They do not assert an analytic lower-sieve estimate.
-/

/-- One clipping step preserves the closed domain invariant.  The hypotheses
are intentionally absent: clipping also handles an empty input, a reversed
input interval, and a zero weight by returning the old list unchanged. -/
theorem addWeightedClipped_domain
    (lo hi weight domainLo domainHi : Nat)
    (xs : List Landau.WeightedInterval)
    (hxs : ∀ weighted ∈ xs,
      domainLo ≤ weighted.lo ∧ weighted.lo ≤ weighted.hi ∧
        weighted.hi ≤ domainHi) :
    ∀ weighted ∈ Landau.addWeightedClipped lo hi weight domainLo domainHi xs,
      domainLo ≤ weighted.lo ∧ weighted.lo ≤ weighted.hi ∧
        weighted.hi ≤ domainHi := by
  unfold Landau.addWeightedClipped
  dsimp only
  by_cases hnew : max lo domainLo < min hi domainHi ∧ 0 < weight
  · simp only [hnew, ↓reduceIte]
    intro weighted hweighted
    rcases List.mem_cons.mp hweighted with rfl | hweighted
    · exact ⟨le_max_right lo domainLo, hnew.1.le, min_le_right hi domainHi⟩
    · exact hxs weighted hweighted
  · simp only [hnew, ↓reduceIte]
    exact hxs

/-- Every threshold step in the actual lower-sieve fold preserves the domain
invariant. -/
theorem thirdPrimeThresholdFold_domain
    (thresholds : List Landau.SieveThreshold)
    (b1 b2 : Landau.ExponentCell)
    (domainLo domainHi half : Nat)
    (xs : List Landau.WeightedInterval)
    (hxs : ∀ weighted ∈ xs,
      domainLo ≤ weighted.lo ∧ weighted.lo ≤ weighted.hi ∧
        weighted.hi ≤ domainHi) :
    ∀ weighted ∈ thresholds.foldl (fun current threshold =>
      let residual := half - b1.hi - b2.hi
      let upper := threshold.q * residual / (threshold.p + threshold.q)
      Landau.addWeightedClipped domainLo upper threshold.weight
        domainLo domainHi current) xs,
      domainLo ≤ weighted.lo ∧ weighted.lo ≤ weighted.hi ∧
        weighted.hi ≤ domainHi := by
  induction thresholds generalizing xs with
  | nil =>
    simpa using hxs
  | cons threshold thresholds ih =>
    simp only [List.foldl_cons]
    apply ih
    apply addWeightedClipped_domain
    exact hxs

/-- The initial Type-II branch and the three subset branches both preserve the
domain invariant. -/
theorem thirdPrimeInitial_domain
    (b1 b2 : Landau.ExponentCell)
    (domainLo domainHi aMax sigmaMin : Nat) :
    ∀ weighted ∈
      (if aMax ≤ b1.lo + b2.lo ∧ b1.hi + b2.hi ≤ sigmaMin then
        Landau.addWeightedClipped domainLo domainHi Landau.omegaLower
          domainLo domainHi []
      else
        let xs := Landau.addWeightedClipped (aMax - b1.lo)
          (sigmaMin - b1.hi) Landau.omegaLower domainLo domainHi []
        let xs := Landau.addWeightedClipped (aMax - b2.lo)
          (sigmaMin - b2.hi) Landau.omegaLower domainLo domainHi xs
        Landau.addWeightedClipped (aMax - b1.lo - b2.lo)
          (sigmaMin - b1.hi - b2.hi) Landau.omegaLower domainLo domainHi xs),
      domainLo ≤ weighted.lo ∧ weighted.lo ≤ weighted.hi ∧
        weighted.hi ≤ domainHi := by
  by_cases hpair : aMax ≤ b1.lo + b2.lo ∧ b1.hi + b2.hi ≤ sigmaMin
  · simp only [hpair, ↓reduceIte]
    apply addWeightedClipped_domain
    intro weighted hweighted
    cases hweighted
  · simp only [hpair, ↓reduceIte]
    apply addWeightedClipped_domain
    apply addWeightedClipped_domain
    apply addWeightedClipped_domain
    intro weighted hweighted
    cases hweighted

/-- The actual `thirdPrimeLowerIntervals` program always returns intervals
inside `[domainLo,domainHi]`; deleted, reversed, and zero-weight candidates
therefore cannot leak outside the analytic integration domain. -/
theorem thirdPrimeLowerIntervals_domain
    (b1 b2 : Landau.ExponentCell)
    (domainLo domainHi aMax sigmaMin half : Nat) :
    ∀ weighted ∈ Landau.thirdPrimeLowerIntervals b1 b2
      domainLo domainHi aMax sigmaMin half,
      domainLo ≤ weighted.lo ∧ weighted.lo ≤ weighted.hi ∧
        weighted.hi ≤ domainHi := by
  unfold Landau.thirdPrimeLowerIntervals
  dsimp only
  apply thirdPrimeThresholdFold_domain
  exact thirdPrimeInitial_domain b1 b2 domainLo domainHi aMax sigmaMin

end Landau.Port

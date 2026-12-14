import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauThirdPrimeClippedIntervals.ThirdPrimeClipping

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauThirdPrimeClippedIntervals : (∀ (b1 b2 : Landau.ExponentCell)
      (domainLo domainHi aMax sigmaMin half : ℕ),
      ∀ weighted ∈ Landau.thirdPrimeLowerIntervals b1 b2 domainLo domainHi aMax sigmaMin half,
        domainLo ≤ weighted.lo ∧ weighted.lo ≤ weighted.hi ∧ weighted.hi ≤ domainHi) := by
  exact Landau.Port.thirdPrimeLowerIntervals_domain

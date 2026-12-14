import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastWeightedTriple.FasterCoveringWeight

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastWeightedTriple : (∀ (xs : List Landau.WeightedInterval) (lo hi limit : ℕ),
      (∀ x ∈ xs, x.weight ≤ limit) →
      (xs.reverse.foldr (fun x next current =>
        if limit ≤ current then current
        else next (if x.lo ≤ lo ∧ hi ≤ x.hi then max current x.weight else current))
        (id : ℕ → ℕ)) 0 = Landau.maxCoveringWeight xs lo hi) := by
  intro xs lo hi limit hlimit
  exact (Landau.coveringWeightFrom_eq_foldr limit lo hi xs.reverse 0).symm.trans
    (Landau.coveringWeightFrom_reverse_eq limit xs lo hi hlimit)

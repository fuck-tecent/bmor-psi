import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionQuantitativeMarker.DivisorDensity
import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionQuantitativeMarker.MarkedGroupingUnits

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337

 
theorem marked_grouping_units_fin (m q K B X : ℕ) (hm : 2 ≤ m)
    (hq : 0 < q) (hK : 0 < K) (hXq : X ≤ q)
    (hdensity : HasMarkedDivisorDensity m q)
    (hsupply : HasRationalDivisorSupply m K B) :
    ∃ k : ℕ, ∃ n : Fin k → ℕ,
      (∀ i, 0 < n i) ∧
      (∑ i : Fin k, (1 : ℚ) / (n i : ℚ)) = (X : ℚ) / ((q : ℚ) * K) ∧
      (k : ℝ) ≤ (B : ℝ) * (Real.log (X : ℝ) / (2 * Real.log (m : ℝ)) + 1) := by
  obtain ⟨den, hlen, hpos, hsum⟩ := marked_grouping_units_from_list_supply m q K B X hm hq hK hXq hdensity hsupply
  refine ⟨den.length, den.get, fun i => hpos _ (List.get_mem den i), ?_, hlen⟩
  rw [← List.sum_ofFn]
  change (List.ofFn ((fun n : ℕ => (1 : ℚ) / (n : ℚ)) ∘ den.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]
  exact hsum

 
theorem GreedyDenominator.grouping_units_fin {m q K B X : ℕ}
    (hq : GreedyDenominator m q) (hm : 2 ≤ m) (hK : 0 < K) (hXq : X ≤ q)
    (hsupply : HasRationalDivisorSupply m K B) :
    ∃ k : ℕ, ∃ n : Fin k → ℕ,
      (∀ i, 0 < n i) ∧
      (∑ i : Fin k, (1 : ℚ) / (n i : ℚ)) = (X : ℚ) / ((q : ℚ) * K) ∧
      (k : ℝ) ≤ (B : ℝ) * (Real.log (X : ℝ) / (2 * Real.log (m : ℝ)) + 1) :=
  marked_grouping_units_fin m q K B X hm (hq.positive (by omega)) hK hXq
    (hq.divisorDense hm) hsupply

end Problem337

end

end OAI

import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionQuantitativeMarker.CompositeSupplySize
import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionQuantitativeMarker.MarkedPrefixBridge

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI
noncomputable section
open Filter

namespace Problem337.CompositeSupply

 



theorem quantitative_marked_length_of_supply
    (hsupply : ∀ᶠ m : ℕ in atTop, HasRationalDivisorSupply m (multiplier m) 16) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 2 ≤ M ∧
      ∀ m : ℕ, M ≤ m → ∃ k : ℕ, ∃ n : Fin k → ℕ,
        IsOneExpansion n ∧ (∃ i, n i = m) ∧
        (k : ℝ) ≤ (257 / Real.log 2 + ε) * Real.log (Real.log (m : ℝ)) := by
  apply quantitative_marked_length_of_supply_and_prefix multiplier
    (Eventually.of_forall multiplier_pos) eventually_log_multiplier_le hsupply
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with m hm
  exact hasQuantitativeMarkedPrefix_of_le m (multiplier m) hm
    (marker_lt_multiplier m (by omega)).le

end Problem337.CompositeSupply

end

end OAI

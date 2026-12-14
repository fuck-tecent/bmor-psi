import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionQuantitativeMarker.RoughPart
import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionQuantitativeMarker.RoughDivisorAsymptotic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI
noncomputable section
open Filter

namespace Problem337

 


theorem eventually_rough_divisor_card_subpower
    (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, n ≠ 0 →
      Real.log (n : ℝ) ≤ A * Real.log X * Real.log (Real.log X) →
      ∀ R : ℝ, Real.log X ≤ R → ∀ s : Finset ℕ,
      (∀ d ∈ s, d ∣ n) → (∀ d ∈ s, (d : ℝ) ≤ X) →
      (∀ d ∈ s, ∀ p ∈ d.primeFactorsList, R ≤ (p : ℝ)) →
      (s.card : ℝ) ≤ X ^ ε := by
  filter_upwards [eventually_truncatedDivisorCount_rough_subpower A ε hA hε]
    with X hX
  intro n hn hsize R hR s hdiv hsmall hrough
  have hcount := hX (roughPart R n) (roughPart_pos R n).ne'
    ((roughPart_log_le R hn).trans hsize)
    (fun p hp => hR.trans (roughPart_large R n p hp))
  exact (show (s.card : ℝ) ≤ truncatedDivisorCount X (roughPart R n) by
    exact_mod_cast rough_divisor_card_le_truncated_roughPart R X hn s
      hdiv hsmall hrough).trans hcount

 
theorem eventually_card_rough_divisors_subpower
    (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, n ≠ 0 →
      Real.log (n : ℝ) ≤ A * Real.log X * Real.log (Real.log X) →
      ∀ R : ℝ, Real.log X ≤ R →
      ((n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ X ∧
        ∀ p ∈ d.primeFactorsList, R ≤ (p : ℝ))).card : ℝ) ≤ X ^ ε := by
  classical
  filter_upwards [eventually_rough_divisor_card_subpower A ε hA hε] with X hX
  intro n hn hsize R hR
  apply hX n hn hsize R hR
  · intro d hd
    exact Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
  · intro d hd
    exact (Finset.mem_filter.mp hd).2.1
  · intro d hd
    exact (Finset.mem_filter.mp hd).2.2

end Problem337

end

end OAI

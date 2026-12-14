import Conjectures.EmberEdisonNumberTheory.FrontierDigitRestrictedPrimeSum.Goldbach.DigitsSet
import Conjectures.EmberEdisonNumberTheory.FrontierDigitRestrictedPrimeSum.Goldbach.DigitsMoment
import Conjectures.EmberEdisonNumberTheory.FrontierDigitRestrictedPrimeSum.Goldbach.DigitsError
import Conjectures.EmberEdisonNumberTheory.FrontierDigitRestrictedPrimeSum.Goldbach.DigitsRamanujan
import Conjectures.EmberEdisonNumberTheory.FrontierDigitRestrictedPrimeSum.Goldbach.DigitsPointwise
import Conjectures.EmberEdisonNumberTheory.FrontierDigitRestrictedPrimeSum.Goldbach.DigitsSieve
import Conjectures.EmberEdisonNumberTheory.FrontierDigitRestrictedPrimeSum.Goldbach.DigitsMain
import Conjectures.EmberEdisonNumberTheory.FrontierDigitRestrictedPrimeSum.Goldbach.DigitsAssembly

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.Digits (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

theorem dg_inputs_error : dg_error :=
  dg_error_of (dg_moment_of dg_split_of) dg_local_l1_of dg_digits_of

theorem dg_inputs_main : dg_main :=
  dg_main_of dg_digits_of dg_model_ramanujan_of dg_kluyver_of (dg_local_main_of dg_digits_of)
    (dg_pointwise_of dg_split_of dg_digits_of)
    (dg_large_sieve_of dg_split_of dg_digits_of (dg_moment_of dg_split_of))
    dg_local_l1_of dg_threshold_of

theorem goldbach_digit_restricted_count : dg_quantitative :=
  dg_quantitative_of dg_inputs_error dg_inputs_main dg_threshold_of

theorem goldbach_digit_restricted : DirichletLZerosOnLine → ∀ g b : ℕ, 10 ^ 5 ≤ g → b < g →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ p a : ℕ, p.Prime ∧ b ∉ Nat.digits g a ∧ p + a = N :=
  dg_target_of dg_digits_of dg_inputs_error dg_inputs_main dg_threshold_of dg_singular_pos_of

end Goldbach

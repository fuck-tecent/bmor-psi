import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors. Selected the ideal count and adapted imports.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/NumberField/PrimeIdeal.lean
-/

open NumberField Ideal
open scoped NumberField

namespace TauCeti.NumberField
variable {K : Type*} [Field K] [NumberField K]

theorem card_primesOverFinset_le_finrank{p : Ideal ℤ} [p.IsMaximal] :
    (IsDedekindDomain.primesOverFinset p (𝓞 K)).card ≤ Module.finrank ℚ K := by
  have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField ‹p.IsMaximal› Int.not_isField
  calc
    (IsDedekindDomain.primesOverFinset p (𝓞 K)).card = ∑ _q : p.primesOver (𝓞 K), 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        ← IsDedekindDomain.coe_primesOverFinset hp0 (𝓞 K), Set.ncard_coe_finset]
    _ ≤ ∑ q : p.primesOver (𝓞 K), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ :=
      Finset.sum_le_sum fun q _ => Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (Ideal.ramificationIdx_pos ℤ q.1).ne'
          (Ideal.inertiaDeg_pos q.1 ℤ).ne')
    _ = Module.finrank ℤ (𝓞 K) := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 K)
    _ = Module.finrank ℚ K := RingOfIntegers.rank K

end TauCeti.NumberField

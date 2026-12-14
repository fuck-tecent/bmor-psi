import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.VisioRoughLiouvilleRamare.Upstream

/-
SPDX-License-Identifier: Apache-2.0
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/WeightedSieveDualsAndRoughChowla.lean#L36-L86
-/

theorem Conjectures.EmberEdisonNumberTheory.VisioRoughLiouvilleRamare :
    (let R := fun (z n : ℕ) => if n ≠ 0 ∧ (∀ p ∈ n.primeFactorsList, z < p) then (1 : ℤ) else 0
let W := fun (z n : ℕ) => (-1 : ℤ) ^ n.primeFactorsList.length * R z n
∀ z a q : ℕ, a ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ a → z < p) →
  R z (a * q) = R z q ∧
  W z (a * q) = (-1 : ℤ) ^ a.primeFactorsList.length * W z q) := by
  intro R W z a q ha hprime
  have h : SieveParity.WeightedSieveDualsAndRoughChowla.IsRough z a := ⟨ha, hprime⟩
  exact ⟨SieveParity.WeightedSieveDualsAndRoughChowla.roughIndicator_ramare_absorption z a q h,
    SieveParity.WeightedSieveDualsAndRoughChowla.roughLiouville_ramare_absorption z a q h⟩

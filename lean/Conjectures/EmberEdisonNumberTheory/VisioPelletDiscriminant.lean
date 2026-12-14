import Mathlib
import Conjectures.EmberEdisonNumberTheory.VisioPelletDiscriminant.Identities

/-
SPDX-License-Identifier: Apache-2.0
Copyright Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/AlgebraicIdentities.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.VisioPelletDiscriminant :
    ((∀ n : ℤ, (-16 : ℤ) * (4 * (-27 : ℤ) ^ 3 + 27 * (54 + n) ^ 2) = -432 * n * (n + 108)) ∧
(∀ n ℓ : ℤ, ℓ ∣ n → ℓ ∣ -((-864 : ℤ) * (54 + n)) - (6 : ℤ) ^ 2 * ((-48 : ℤ) * (-27 : ℤ))) ∧
(∀ n ℓ : ℤ, ℓ ∣ n + 108 → ℓ ∣ -((-864 : ℤ) * (54 + n)) + (6 : ℤ) ^ 2 * ((-48 : ℤ) * (-27 : ℤ)))) := by
  exact ⟨SieveParity.elliptic_pellet_discriminant,
    fun _ _ h => SieveParity.elliptic_pellet_split_mult h,
    fun _ _ h => SieveParity.elliptic_pellet_shift_fiber h⟩

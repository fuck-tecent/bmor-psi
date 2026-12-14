import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/AlgebraicIdentities.lean
-/

namespace SieveParity

theorem elliptic_pellet_discriminant (n : ℤ) :
    (-16 : ℤ) * (4 * (-27 : ℤ) ^ 3 + 27 * (54 + n) ^ 2) = -432 * n * (n + 108) := by
  ring

/-- Universal split-multiplicative condition for `Eₙ`: `-c₆(Eₙ) - 6² · c₄(Eₙ) = 864 * n`,
so for EVERY `ℓ ∣ n`, `-c₆(Eₙ) ≡ 6² · c₄(Eₙ) (mod ℓ)` (split multiplicative reduction
`w_ℓ = -1` for every prime `ℓ ≥ 5` dividing `n`, yielding `∏_{ℓ ∣ n} w_ℓ = μ(n)`). -/
theorem elliptic_pellet_split_mult {n ℓ : ℤ} (hℓ : ℓ ∣ n) :
    ℓ ∣ -((-864 : ℤ) * (54 + n)) - (6 : ℤ) ^ 2 * ((-48 : ℤ) * (-27 : ℤ)) := by
  have hid : -((-864 : ℤ) * (54 + n)) - (6 : ℤ) ^ 2 * ((-48 : ℤ) * (-27 : ℤ)) = 864 * n := by
    ring
  rw [hid]
  exact dvd_mul_of_dvd_right hℓ 864

/-- Shift-fiber reduction identity for `Eₙ`: for every `ℓ ∣ (n + 108)`,
`-c₆(Eₙ) ≡ -6² · c₄(Eₙ) (mod ℓ)` (so `w_ℓ(Eₙ) = -(-1/ℓ)` on the shifted factor `n + 108`). -/
theorem elliptic_pellet_shift_fiber {n ℓ : ℤ} (hℓ : ℓ ∣ n + 108) :
    ℓ ∣ -((-864 : ℤ) * (54 + n)) + (6 : ℤ) ^ 2 * ((-48 : ℤ) * (-27 : ℤ)) := by
  have hid : -((-864 : ℤ) * (54 + n)) + (6 : ℤ) ^ 2 * ((-48 : ℤ) * (-27 : ℤ)) = 864 * (n + 108) := by
    ring
  rw [hid]
  exact dvd_mul_of_dvd_right hℓ 864

end SieveParity

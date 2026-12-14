import Mathlib
import Conjectures.EmberEdisonNumberTheory.VisioAgCeilingArithmetic.Identities

/-
SPDX-License-Identifier: Apache-2.0
Copyright Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/AlgebraicIdentities.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.VisioAgCeilingArithmetic :
    ((∀ g : ℕ, 1 ≤ g → 6 * (2 * g ^ 2 + 3 * g) ≤ 5 * (4 * g ^ 2 + 2 * g)) ∧
(∀ d : ℕ, 3 ≤ d → 6 * (d ^ 2 + d - 2) ≤ 5 * (2 * d ^ 2 - 2 * d)) ∧
(∀ m d : ℕ, 2 ≤ m → 3 ≤ d → 6 * Nat.choose (m + d) m ≤ 5 * ((m + 1) * (d - 1) ^ m))) := by
  exact ⟨fun _ hg => SieveParity.ag_ceiling_hyperelliptic hg,
    fun _ hd => SieveParity.ag_ceiling_artin hd,
    fun _ _ hm hd => SieveParity.ag_ceiling_hypersurface hm hd⟩

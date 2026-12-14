import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSoundness
import Conjectures.EmberEdisonNumberTheory.FrontierDs4MassNonnegative.Goldbach.Ds4MassFiniteNonnegative

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs4MassNonnegative :
    (∀ τ : Goldbach.DSTable,
      0 ≤ Goldbach.ds4RMassK τ 2 ∧ 0 ≤ Goldbach.ds4RMassK τ 5) := by
  intro τ
  exact ⟨Goldbach.Ds4Am.rmass2_nonneg τ, Goldbach.Ds4Am.rmass5_nonneg τ⟩

import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSoundness
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateTables
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateFields.Goldbach.DoubleSieve4SignDataWF

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateFields :
    (∀ f : ℕ, 274877906944 ≤ f → f ≤ 275877906944 →
      Goldbach.DS4Sign.ds4FieldVal f = (f : ℤ) - 275377906944) := by
  intro f hlo hhi
  exact Goldbach.DS4Sign.ds4FieldVal_wf ⟨hlo, hhi⟩

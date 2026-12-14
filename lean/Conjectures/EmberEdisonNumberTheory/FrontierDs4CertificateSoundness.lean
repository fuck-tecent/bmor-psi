import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSoundness.Goldbach.DoubleSieve4MeanDataSound
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSoundness.Goldbach.DoubleSieve4SignAuxSplit

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSoundness :
    (∀ f : ℕ,
      |((min (f - 274877906944) 1000000000 : ℕ) : ℤ) - 500000000| ≤ 500000000) := by
  exact Goldbach.DS4Sign.ds4FieldVal_abs

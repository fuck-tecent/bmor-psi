import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSoundness
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateTables.Goldbach.DoubleSieve4Table
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateTables.Goldbach.DoubleSieve4MeanDataGrid

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateTables :
    (∀ f : ℕ, f < 274877906944 →
      ((min (f - 274877906944) 1000000000 : ℕ) : ℤ) - 500000000 = -500000000) := by
  intro f hf
  rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hf)]
  norm_num

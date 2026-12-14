import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSoundness
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateTables
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateFields
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateMass.Goldbach.Ds4FixedMassVerification

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateMass :
    (Goldbach.ds4RMass Goldbach.dsTau4Minus ≤ (118197464654907115231168242737 : ℝ) / 10 ^ 30) := by
  exact Goldbach.ds4RMass_dsTau4Minus_le

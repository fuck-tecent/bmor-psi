import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSoundness
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateTables
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateFields
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSignPlus.Goldbach.Ds4FixedPVerification

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSignPlus :
    (Goldbach.ds4SignPlus Goldbach.dsTau4Plus) := by
  exact Goldbach.DS4Sign.ds4SignPlus_of_chunks Goldbach.DS4Sign.wfP Goldbach.DS4Sign.allP

import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSoundness
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateTables
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateFields
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSignMinus.Goldbach.Ds4FixedMVerification

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSignMinus :
    (Goldbach.ds4SignMinus Goldbach.dsTau4Minus) := by
  exact Goldbach.DS4Sign.ds4SignMinus_of_chunks Goldbach.DS4Sign.wfM Goldbach.DS4Sign.allM

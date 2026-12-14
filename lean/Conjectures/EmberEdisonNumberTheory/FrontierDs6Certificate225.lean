import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs6Certificate225 :
    (Goldbach.DS6.Certificate Goldbach.DS6.Finite.compact225) := by
  apply Goldbach.DS6.Finite.compact225_certificate_of_degrees
  · intro n hn₁ hn₂ b
    by_cases h : n ≤ 4
    · exact (Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5 n hn₁ h).1 b
    interval_cases n
    · exact (Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6 5 (by decide) (by decide)).1 b
    · exact (Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7 6 (by decide) (by decide)).1 b
  · intro k hk₁ hk₂ u hu
    interval_cases k
    · exact (Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5 1 (by decide) (by decide)).2 u hu
    · exact (Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5 2 (by decide) (by decide)).2 u hu
    · exact (Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5 3 (by decide) (by decide)).2 u hu
    · exact (Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5 4 (by decide) (by decide)).2 u hu
    · exact (Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6 5 (by decide) (by decide)).2 u hu
    · exact (Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7 6 (by decide) (by decide)).2 u hu

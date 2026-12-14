import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6PortDegrees2To5

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5 :
    (∀ (n : ℕ), 1 ≤ n → n ≤ 4 →
      (∀ b : Goldbach.DS6.Finite.CompactComponent,
        (Goldbach.DS6.Finite.compactDegreeInterval n b).Contains
          (∫ y : Fin n → ℝ in Goldbach.DS6.sortedSlice Goldbach.DS6.Finite.compact225.exponent n,
            Goldbach.DS6.Finite.compactFunction b (.composite (n + 1) (Goldbach.DS5Plan.closeSlice y)) /
              ∏ i, Goldbach.DS5Plan.closeSlice y i)) ∧
      (∀ u : Fin (n + 1) → ℝ, Goldbach.DS6.Finite.compactGrid.openType (.composite (n + 1) u) →
        Goldbach.DS6.Finite.compactFunction .residual3 (.composite (n + 1) u) ≤ 6)) := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨Goldbach.DS6.Finite.port225_priceD2, Goldbach.DS6.Finite.port225_peakD2⟩
  · exact ⟨Goldbach.DS6.Finite.port225_priceD3, Goldbach.DS6.Finite.port225_peakD3⟩
  · exact ⟨Goldbach.DS6.Finite.port225_priceD4, Goldbach.DS6.Finite.port225_peakD4⟩
  · exact ⟨Goldbach.DS6.Finite.port225_priceD5, Goldbach.DS6.Finite.port225_peakD5⟩

import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs6CertificateD7_Goldbach_DoubleSieve6PortDegrees7To7

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7 :
    (∀ (n : ℕ), 6 ≤ n → n ≤ 6 →
      (∀ b : Goldbach.DS6.Finite.CompactComponent,
        (Goldbach.DS6.Finite.compactDegreeInterval n b).Contains
          (∫ y : Fin n → ℝ in Goldbach.DS6.sortedSlice Goldbach.DS6.Finite.compact225.exponent n,
            Goldbach.DS6.Finite.compactFunction b (.composite (n + 1) (Goldbach.DS5Plan.closeSlice y)) /
              ∏ i, Goldbach.DS5Plan.closeSlice y i)) ∧
      (∀ u : Fin (n + 1) → ℝ, Goldbach.DS6.Finite.compactGrid.openType (.composite (n + 1) u) →
        Goldbach.DS6.Finite.compactFunction .residual3 (.composite (n + 1) u) ≤ 6)) := by
  intro n hlo hhi
  have hn : n = 6 := le_antisymm hhi hlo
  subst n
  exact ⟨Goldbach.DS6.Finite.port225_priceD7, Goldbach.DS6.Finite.port225_peakD7⟩

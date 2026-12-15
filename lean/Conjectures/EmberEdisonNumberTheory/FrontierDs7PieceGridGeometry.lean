import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierDs7PieceGridGeometry.Goldbach.DoubleSieve7PieceBins

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7PieceBins (v0.2.0).
Adapted for Goldbach Proofs.
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierDs7PieceGridGeometry :
    ∀ (N : ℕ) (g : Goldbach.DS6.Grid) (t : ℚ),
      0 < N → Goldbach.DS7.Grid.Valid g t → t ≤ 1 / 6 →
      let trimmed : Goldbach.DS6.Grid :=
        { denominator := N * g.denominator
          rough := N * g.rough
          typeILimit := N * g.typeILimit
          shortLimit := N * g.shortLimit - 1
          primeKnots := g.primeKnots.map (N * ·)
          groupKnots := g.groupKnots.map (N * ·)
          aggregateKnots := g.aggregateKnots.map (N * ·)
          sideKnots := g.sideKnots.map (N * ·) }
      Goldbach.DS6.Grid.Valid (Goldbach.DS7.typeIGrid trimmed) t ∧
        (trimmed.shortLimit : ℝ) / (trimmed.denominator : ℝ) < 1 / 4 := by
  intro N g t hN hg ht
  exact ⟨Goldbach.DS7.trimGrid_typeI_valid hN hg ht,
    Goldbach.DS7.trimGrid_short_lt_quarter hN hg⟩

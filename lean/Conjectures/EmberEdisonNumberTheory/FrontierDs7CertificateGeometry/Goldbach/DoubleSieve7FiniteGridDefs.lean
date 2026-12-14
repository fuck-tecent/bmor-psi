import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6Defs

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7FiniteGridDefs (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7

open DS6
noncomputable section

structure Grid.Valid (g : DS6.Grid) (t : ℚ) : Prop where
  denominator_pos : 0 < g.denominator
  exponent_eq : g.exponent = t
  typeI : (g.typeILimit : ℚ) / g.denominator ≤ (1 + t) / 2
  short : (g.shortLimit : ℚ) / g.denominator ≤ 1 / 4
  prime_order : g.primeKnots.Pairwise (· < ·)
  group_order : g.groupKnots.Pairwise (· < ·)
  aggregate_order : g.aggregateKnots.Pairwise (· < ·)
  side_order : g.sideKnots.Pairwise (· < ·)
  first_prime : g.primeKnots.head? = some g.rough
  knots_le : ∀ b ∈ g.primeKnots ++ g.groupKnots, b ≤ g.denominator
  typeI_wall : g.typeILimit ∈ g.groupKnots
  short_wall : g.shortLimit ≤ g.rough ∨ g.shortLimit ∈ g.primeKnots
  aggregate_walls : ∀ b ∈ g.aggregateKnots, b ∈ g.groupKnots
  side_walls : ∀ b ∈ g.sideKnots, b ∈ g.groupKnots

structure Certificate (w : DS6.Witness) : Prop where
  range : (1 / 8 : ℚ) < w.exponent ∧ w.exponent < 1 / 7
  leftGrid : Grid.Valid w.leftGrid w.exponent
  rightGrid : Grid.Valid w.rightGrid w.exponent
  firstScale : w.tables.first.Valid
  pairScales : ∀ pair ∈ w.tables.pairs, pair.1.Valid ∧ pair.2.Valid
  lastScale : ∀ D ∈ w.tables.lastRight.toList, D.Valid
  prime : DS6.Table.score w.leftGrid w.tables.first .prime = 1
  peak : 0 ≤ w.peak
  terminal : w.state.terminalBound w.terminalSlot w.peak w.leftGrid.openType w.rightGrid.openType
  margin : 0 < w.margin ∧ (w.margin : ℝ) ≤ w.net
def typeIGrid (g : DS6.Grid) : DS6.Grid :=
  { g with shortLimit := g.rough }

theorem typeIGrid_valid {g : DS6.Grid} {t : ℚ} (hg : Grid.Valid g t)
    (ht : t ≤ 1 / 6) : (typeIGrid g).Valid t := by
  have hcut : (g.rough : ℚ) / g.denominator ≤ 1 / 8 + t / 4 := by
    change g.exponent ≤ _
    rw [hg.exponent_eq]
    linarith
  exact ⟨hg.denominator_pos, hg.exponent_eq, hg.typeI, hcut, hg.prime_order, hg.group_order,
    hg.aggregate_order, hg.side_order, hg.first_prime, hg.knots_le, hg.typeI_wall,
    Or.inl le_rfl, hg.aggregate_walls, hg.side_walls⟩

end
end Goldbach.DS7

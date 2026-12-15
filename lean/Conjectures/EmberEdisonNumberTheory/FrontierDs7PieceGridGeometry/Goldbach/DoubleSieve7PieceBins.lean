import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry.Goldbach.DoubleSieve7FiniteGridDefs

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7PieceBins (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7

open Finset DS6

def scaleGrid (N : ℕ) (g : DS6.Grid) : DS6.Grid where
  denominator := N * g.denominator
  rough := N * g.rough
  typeILimit := N * g.typeILimit
  shortLimit := N * g.shortLimit
  primeKnots := g.primeKnots.map (N * ·)
  groupKnots := g.groupKnots.map (N * ·)
  aggregateKnots := g.aggregateKnots.map (N * ·)
  sideKnots := g.sideKnots.map (N * ·)

def trimGrid (N : ℕ) (g : DS6.Grid) : DS6.Grid :=
  { scaleGrid N g with shortLimit := N * g.shortLimit - 1 }

theorem scaleGrid_exponent {N : ℕ} (hN : 0 < N) (g : DS6.Grid) :
    (scaleGrid N g).exponent = g.exponent := by
  have h : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [scaleGrid, DS6.Grid.exponent, Nat.cast_mul]
  exact mul_div_mul_left _ _ h

theorem scaleGrid_valid {N : ℕ} (hN : 0 < N) {g : DS6.Grid} {t : ℚ}
    (hg : Grid.Valid g t) : Grid.Valid (scaleGrid N g) t := by
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hmap (l : List ℕ) (h : l.Pairwise (· < ·)) :
      (l.map (N * ·)).Pairwise (· < ·) :=
    List.pairwise_map.mpr (h.imp fun hab => Nat.mul_lt_mul_of_pos_left hab hN)
  refine ⟨Nat.mul_pos hN hg.denominator_pos, (scaleGrid_exponent hN g).trans hg.exponent_eq,
    ?_, ?_, hmap _ hg.prime_order, hmap _ hg.group_order, hmap _ hg.aggregate_order,
    hmap _ hg.side_order, ?_, ?_, List.mem_map_of_mem hg.typeI_wall, ?_, ?_, ?_⟩
  · simpa only [scaleGrid, Nat.cast_mul, mul_div_mul_left _ _ hNq] using hg.typeI
  · simpa only [scaleGrid, Nat.cast_mul, mul_div_mul_left _ _ hNq] using hg.short
  · simp [scaleGrid, List.head?_map, hg.first_prime]
  · intro b hb
    change b ∈ _ at hb
    rw [scaleGrid, ← List.map_append] at hb
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    exact Nat.mul_le_mul_left N (hg.knots_le v hv)
  · exact hg.short_wall.imp (Nat.mul_le_mul_left N) (fun hb => List.mem_map_of_mem hb)
  · intro b hb
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    exact List.mem_map_of_mem (hg.aggregate_walls v hv)
  · intro b hb
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    exact List.mem_map_of_mem (hg.side_walls v hv)

theorem trimGrid_typeI_valid {N : ℕ} (hN : 0 < N) {g : DS6.Grid} {t : ℚ}
    (hg : Goldbach.DS7.Grid.Valid g t) (ht : t ≤ 1 / 6) :
    Goldbach.DS6.Grid.Valid (typeIGrid (trimGrid N g)) t :=
  typeIGrid_valid (g := scaleGrid N g) (scaleGrid_valid hN hg) ht

theorem trimGrid_short_lt_quarter {N : ℕ} (hN : 0 < N) {g : DS6.Grid} {t : ℚ}
    (hg : Goldbach.DS7.Grid.Valid g t) :
    ((trimGrid N g).shortLimit : ℝ) / ((trimGrid N g).denominator : ℝ) < 1 / 4 := by
  have hQuarter : (g.shortLimit : ℝ) / (g.denominator : ℝ) ≤ 1 / 4 := by
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hg.short
  by_cases hZero : g.shortLimit = 0
  · norm_num [trimGrid, scaleGrid, hZero]
  have hCutoff := Nat.mul_pos hN (Nat.pos_of_ne_zero hZero)
  have hLowered : N * g.shortLimit - 1 < N * g.shortLimit :=
    Nat.sub_lt hCutoff Nat.one_pos
  have hLoweredReal :
      ((N * g.shortLimit - 1 : ℕ) : ℝ) < ((N * g.shortLimit : ℕ) : ℝ) :=
    Nat.cast_lt.mpr hLowered
  have hDenominator : 0 < ((N * g.denominator : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hN hg.denominator_pos)
  have hScaleReal : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  change ((N * g.shortLimit - 1 : ℕ) : ℝ) / ((N * g.denominator : ℕ) : ℝ) < 1 / 4
  refine (div_lt_div_of_pos_right hLoweredReal hDenominator).trans_le ?_
  simpa only [Nat.cast_mul, mul_div_mul_left _ _ hScaleReal] using hQuarter

end Goldbach.DS7

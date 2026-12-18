import Conjectures.EmberEdisonNumberTheory.FrontierDs6WholeFactor
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional225.Goldbach.DoubleSieve6Pieces

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6Analytic (Migrated snapshot after v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6

open scoped BigOperators

/-- Use the archived whole factor and the Type I/II grid bound for the same branches. -/
theorem analyticInputs_of_whole_and_grid (hgrid : DS5Plan.typeI2Grid) (w : Witness) :
    analyticInputs w := by
  intro H hc a ha haSixth
  have htCast : ((1 / 8 : ℚ) : ℝ) < (w.exponent : ℝ) := by exact_mod_cast hc.range.1
  have ht : (1 / 8 : ℝ) < (w.exponent : ℝ) := by simpa using htCast
  obtain ⟨p, hpt, _, hBranch⟩ := Pieces.choose_ramp_branches hgrid H ht ha haSixth
  obtain ⟨B, hPhysical, hTables, hModels⟩ := Conjectures.EmberEdisonNumberTheory.FrontierDs6WholeFactor H w hc
  obtain ⟨hModel, _, hWhole⟩ := hModels p
  have hGrid (s : Slot) : (w.gridIn s).Valid w.exponent := by
    cases s
    · exact hc.leftGrid
    · exact hc.rightGrid
  have hBranches (i : w.GuardedIndex) : branchBound (B i) p.primeSide a := by
    obtain ⟨D, hD, hWeight⟩ := hTables i
    have hRamp := hWeight.trans (ramped_sharpWeight_eq_rampWeight _ _ _ _)
    exact hBranch (B i) _ D (hGrid (B i).slot) hD (by simpa only [hpt] using hRamp) (hWhole i)
  let e := (Fintype.equivFin w.GuardedIndex).symm
  have hMargin : (0 : ℝ) < (w.margin : ℝ) := by exact_mod_cast hc.margin.1
  refine ⟨Fintype.card w.GuardedIndex, B ∘ e, p.primeSide, (w.margin : ℝ) / 8,
    div_pos hMargin (by norm_num), ?_, ?_, fun i => hBranches (e i)⟩
  · obtain ⟨X₀, hX₀, hAt⟩ := hPhysical
    refine ⟨X₀, hX₀, fun X hX n hn => ?_⟩
    let summand (i : w.GuardedIndex) :=
      (B i).coefficient * (B i).correlation (dsWC (B i).whole X) X n
    change (∑ i, summand (e i)) ≤ 0
    rw [e.sum_comp summand]
    exact hAt X hX n hn
  · obtain ⟨X₀, hX₀, hAt⟩ := hModel
    refine ⟨X₀, hX₀, fun X hX n hn => ?_⟩
    let summand (i : w.GuardedIndex) := (B i).coefficient *
      ((B i).correlation (dsWC (B i).whole X) X n -
        (B i).correlation ((B i).center p.primeSide X) X n)
    change (w.margin : ℝ) / 8 * x X ≤ ∑ i, summand (e i)
    rw [e.sum_comp summand]
    exact hAt X hX n hn

end Goldbach.DS6

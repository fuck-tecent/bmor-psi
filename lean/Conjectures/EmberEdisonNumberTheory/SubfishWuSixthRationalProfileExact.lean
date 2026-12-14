import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthRationalProfileExact.SixthRationalProfile

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source research/wu2008/src/WR2XiSixthRationalH.lean:12
-/

open Real Set MeasureTheory
open scoped Classical Interval

/-- Sixth-gain t-profile carrier: exact panel evaluation of the clipped rational profile integral. -/
theorem Conjectures.EmberEdisonNumberTheory.SubfishWuSixthRationalProfileExact :
    (∀ {s : ℝ}, s ≤ 41/10 →
      let rNode : ℕ → ℝ := fun i => 2 + (i : ℝ) / 10
      let upperLower : ℕ → ℝ := fun i => match i with
        | 2 => 11133/500000
        | 3 => 21591/1000000
        | 4 => 20159/1000000
        | 5 => 563/31250
        | 6 => 3939/250000
        | 7 => 6447/500000
        | 8 => 9961/1000000
        | 9 => 3841/500000
        | 10 => 7139/1000000
        | 11 => 61150104/10000000000
        | 12 => 51820373/10000000000
        | 13 => 43726568/10000000000
        | 14 => 36703695/10000000000
        | 15 => 30615051/10000000000
        | 16 => 25346254/10000000000
        | 17 => 20800762/10000000000
        | 18 => 16896457/10000000000
        | 19 => 13563001/10000000000
        | 20 => 10739764/10000000000
        | 21 => 8374182/10000000000
        | 22 => 6420445/10000000000
        | 23 => 4833811/10000000000
        | 24 => 3565810/10000000000
        | 25 => 2565457/10000000000
        | 26 => 1783875/10000000000
        | 27 => 1174988/10000000000
        | 28 => 695497/10000000000
        | 29 => 310497/10000000000
        | _ => 0
      let rationalProfile : ℝ → ℝ := fun t =>
        (Set.Ioc 1 (rNode 2)).indicator (fun _ => upperLower 2) t +
          ∑ i ∈ Finset.Icc 3 29,
            (Set.Ioc (rNode (i-1)) (rNode i)).indicator (fun _ => upperLower i) t
      let logCell : ℝ → ℝ → ℝ → ℝ := fun a b s =>
        if max a (s-1) ≤ b then Real.log (b / max a (s-1)) else 0
      (∫ t in (s-1)..rNode 29, rationalProfile t / t) =
        upperLower 2 * logCell 1 (rNode 2) s +
          ∑ i ∈ Finset.Icc 3 29, upperLower i * logCell (rNode (i-1)) (rNode i) s) := by
  intro s hs
  exact WuPaper.R2Xi.SixthContinuous.rationalH_exact hs

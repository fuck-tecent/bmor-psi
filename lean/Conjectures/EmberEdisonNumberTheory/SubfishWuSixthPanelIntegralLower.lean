import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart102
import Conjectures.EmberEdisonNumberTheory.SubfishWuSourceLogTailPanels
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthRationalProfileExact.SixthRationalProfile
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthPanelIntegralLower.Panel

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source research/wu2008/src/WR2XiSixthContinuousPanel.lean:18-32
-/

open Real Set MeasureTheory
open scoped Classical Interval

/-- Actual sixth-gain s-kernel panel integral lower bound; not a classical slot integral. -/
theorem Conjectures.EmberEdisonNumberTheory.SubfishWuSixthPanelIntegralLower :
    ∀ {a b d : ℝ},
      let alpha : ℝ := 100 / 1327
      let beta : ℝ := 25 / 206
      let endpoint : ℝ := (1/2-alpha-beta)/alpha
      let lowerX : ℝ → ℝ := fun z => max alpha (z-1/4)
      let upperX : ℝ → ℝ := fun z => min beta (z-beta)
      let density : ℝ → ℝ := fun s =>
        let z := 1/2-alpha*s
        Real.log (upperX z*(z-lowerX z)/(lowerX z*(z-upperX z)))/(s*(1-2*alpha*s))
      let lowerH : Fin 9 → ℝ :=
        ![11133/500000, 21591/1000000, 20159/1000000, 563/31250, 3939/250000,
          6447/500000, 9961/1000000, 3841/500000, 7139/1000000]
      let upperNumerator : ℕ → ℕ := fun i => match i with
        | 11 => 61150104
        | 12 => 51820373
        | 13 => 43726568
        | 14 => 36703695
        | 15 => 30615051
        | 16 => 25346254
        | 17 => 20800762
        | 18 => 16896457
        | 19 => 13563001
        | 20 => 10739764
        | 21 => 8374182
        | 22 => 6420445
        | 23 => 4833811
        | 24 => 3565810
        | 25 => 2565457
        | 26 => 1783875
        | 27 => 1174988
        | 28 => 695497
        | 29 => 310497
        | _ => 0
      let upperLower : ℕ → ℝ := fun i =>
        if h : 2 ≤ i ∧ i ≤ 10 then lowerH ⟨i-2, by omega⟩
        else (upperNumerator i : ℝ)/10000000000
      let lowerLogCell : ℝ → ℝ → ℝ → ℝ := fun a b s =>
        if max a (s-1) ≤ b then
          WuPaper.SourceLogRational.lower (b/max a (s-1))
        else 0
      let pointLower : ℝ → ℝ := fun s =>
        upperLower 2*lowerLogCell 1 (NodeExtension.rNode 2) s +
          ∑ i ∈ Finset.Icc 3 29,
            upperLower i*lowerLogCell (NodeExtension.rNode (i-1)) (NodeExtension.rNode i) s
      let upperProfile : ℝ → ℝ := fun t =>
        (Set.Icc 1 (NodeExtension.rNode 2)).indicator (fun _ => lowerH 0) t +
          ∑ i ∈ Finset.Icc 3 29,
            (Set.Ioc (NodeExtension.rNode (i-1)) (NodeExtension.rNode i)).indicator
              (fun _ => NodeExtension.extendedNode lowerH i) t
      let hContinuous : ℝ → ℝ := fun s =>
        ∫ t in (s-1)..NodeExtension.rNode 29, upperProfile t/t
      2 ≤ a → a ≤ b → b ≤ endpoint → 0 ≤ d →
        (∀ s ∈ Set.Icc a b, d ≤ density s) →
        (b-a)*(d*pointLower b) ≤
          ∫ s in a..b, density s*hContinuous s := by
  exact @WuPaper.R2Xi.SixthContinuous.panel_integral_lower

import Mathlib
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthLogCellIntegral

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Sources: research/wu2008/src/WR2XiSixthLogCell.lean, WR2XiSixthRationalProfile.lean,
WR2XiSixthRationalH.lean, NodeGrid.lean, WR2XiSourceUpperRational.lean,
WR2XiRationalCandidate.lean.
-/

noncomputable section
namespace WuPaper.R2Xi.SixthContinuous
open Real Set MeasureTheory Finset
open scoped Classical Interval

/-- The profile grid `NodeExtension.rNode`, copied from NodeGrid.lean:7. -/
def rNode (i : ℕ) : ℝ := 2 + (i : ℝ) / 10

theorem rNode_mono : Monotone rNode := by
  intro i j hij
  have h : (i : ℝ) ≤ j := by exact_mod_cast hij
  dsimp [rNode]
  linarith

theorem rNode_pos (i : ℕ) : 0 < rNode i := by
  have h := Nat.cast_nonneg (α := ℝ) i
  dsimp [rNode]
  linarith

/-- `WuPaper.R2Xi.SourceRational.upperLower` (WR2XiSourceUpperRational.lean:48) with the
`RationalCandidate.lowerH` vector (WR2XiRationalCandidate.lean:25) and `upperNumerator`
(WR2XiSourceUpperRational.lean:26) written as one flat table; every value is the upstream one. -/
def upperLower : ℕ → ℝ := fun i => match i with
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

theorem reciprocal_indicator_integrable {a b q : ℝ} (ha : 0 < a) :
    Integrable ((Ioc a b).indicator (fun t : ℝ => q/t)) := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  apply IntegrableOn.mono_set _ Set.Ioc_subset_Icc_self
  apply ContinuousOn.integrableOn_Icc
  exact continuousOn_const.div continuousOn_id (fun t ht => (ha.trans_le ht.1).ne')

def rationalProfile (t : ℝ) : ℝ :=
  (Ioc 1 (rNode 2)).indicator (fun _ => upperLower 2) t+
    ∑ i ∈ Icc 3 29, (Ioc (rNode (i-1)) (rNode i)).indicator (fun _ => upperLower i) t

theorem rationalProfile_div_expansion (t : ℝ) : rationalProfile t/t =
    (Ioc 1 (rNode 2)).indicator (fun t => upperLower 2/t) t+
      ∑ i ∈ Icc 3 29, (Ioc (rNode (i-1)) (rNode i)).indicator (fun t => upperLower i/t) t := by
  simp only [rationalProfile,add_div,Finset.sum_div]
  congr 1
  · by_cases ht : t ∈ Ioc 1 (rNode 2) <;> simp [ht]
  · apply sum_congr rfl
    intro i _
    by_cases ht : t ∈ Ioc (rNode (i-1)) (rNode i) <;> simp [ht]

def rationalH (s : ℝ) : ℝ := ∫ t in (s-1)..rNode 29, rationalProfile t/t

def logCell (a b s : ℝ) : ℝ :=
  if max a (s-1) ≤ b then log (b/max a (s-1)) else 0

theorem rationalH_exact {s : ℝ} (hs4 : s ≤ 41/10) : rationalH s =
    upperLower 2*logCell 1 (rNode 2) s+
      ∑ i ∈ Icc 3 29, upperLower i*logCell (rNode (i-1)) (rNode i) s := by
  have hc : s-1 ≤ rNode 29 := by norm_num [rNode]; linarith
  have hi (i : ℕ) : IntervalIntegrable
      ((Ioc (rNode (i-1)) (rNode i)).indicator (fun t : ℝ => upperLower i/t))
      volume (s-1) (rNode 29) :=
    (reciprocal_indicator_integrable (rNode_pos _)).intervalIntegrable
  have hiSum : IntervalIntegrable (fun t => ∑ i ∈ Icc 3 29,
      (Ioc (rNode (i-1)) (rNode i)).indicator (fun t : ℝ => upperLower i/t) t)
      volume (s-1) (rNode 29) := by
    apply Integrable.intervalIntegrable
    apply integrable_finsetSum
    intro i _
    exact reciprocal_indicator_integrable (rNode_pos _)
  unfold rationalH
  simp_rw [rationalProfile_div_expansion]
  rw [intervalIntegral.integral_add
    (reciprocal_indicator_integrable (by norm_num : (0:ℝ) < 1)).intervalIntegrable
    hiSum,
    intervalIntegral.integral_finsetSum (fun i _ => hi i)]
  rw [Conjectures.EmberEdisonNumberTheory.SubfishWuSixthLogCellIntegral (by norm_num) (rNode_mono (by omega : 2 ≤ 29)) hc]
  unfold logCell
  simp only [mul_ite,mul_zero]
  congr 1
  apply sum_congr rfl
  intro i hi'
  exact Conjectures.EmberEdisonNumberTheory.SubfishWuSixthLogCellIntegral (rNode_pos _) (rNode_mono (mem_Icc.mp hi').2) hc

end WuPaper.R2Xi.SixthContinuous

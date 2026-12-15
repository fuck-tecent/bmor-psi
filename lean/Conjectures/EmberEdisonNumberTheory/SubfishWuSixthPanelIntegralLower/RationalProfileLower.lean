import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthPanelIntegralLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.CandidateData
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthPanelIntegralLower.ContinuousProfile
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthPanelIntegralLower.SourceUpperRational

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Sources: research/wu2008/src/WR2XiSixthRationalProfile.lean:10-67 and
research/wu2008/src/WR2XiSixthRationalH.lean:9-70.

The archived SixthRationalProfile support supplies rationalProfile, rationalH,
logCell, and rationalH_exact.  This module transports that exact evaluation to
the source upperLower/rNode spelling and adds only the actual-consumer lower
profile declarations.
-/

noncomputable section
namespace WuPaper.R2Xi.SixthContinuous
open Real Set MeasureTheory NodeExtension WuTarget.W01Continuous Finset
open scoped Classical Interval

def sourceRationalProfile (t : ℝ) : ℝ :=
  (Ioc 1 (NodeExtension.rNode 2)).indicator
    (fun _ => WuPaper.R2Xi.SourceRational.upperLower 2) t +
    ∑ i ∈ Icc 3 29,
      (Ioc (NodeExtension.rNode (i-1)) (NodeExtension.rNode i)).indicator
        (fun _ => WuPaper.R2Xi.SourceRational.upperLower i) t

def sourceRationalH (s : ℝ) : ℝ :=
  ∫ t in (s-1)..NodeExtension.rNode 29, sourceRationalProfile t/t

theorem archived_rNode_eq (i : ℕ) : rNode i = NodeExtension.rNode i := by
  rfl

theorem flat_upperLower_eq_source {i : ℕ} (hi : 2 ≤ i) (hi29 : i ≤ 29) :
    upperLower i = WuPaper.R2Xi.SourceRational.upperLower i := by
  interval_cases i <;>
    norm_num [upperLower, WuPaper.R2Xi.SourceRational.upperLower,
      WuPaper.R2Xi.SourceRational.upperNumerator, WuPaper.R2Xi.RationalCandidate.lowerH]

theorem sourceRationalProfile_eq (t : ℝ) :
    sourceRationalProfile t = rationalProfile t := by
  unfold sourceRationalProfile rationalProfile
  simp only [archived_rNode_eq]
  rw [flat_upperLower_eq_source (by omega) (by omega)]
  congr 1 <;> exact Finset.sum_congr rfl (fun i hi => by
    rw [flat_upperLower_eq_source (by have := (Finset.mem_Icc.mp hi).1; omega)
      (Finset.mem_Icc.mp hi).2])

theorem rationalProfile_div_integrable : Integrable (fun t => rationalProfile t/t) := by
  simp_rw [rationalProfile_div_expansion]
  apply Integrable.add (reciprocal_indicator_integrable (by norm_num))
  apply integrable_finsetSum
  intro i _
  exact reciprocal_indicator_integrable (rNode_pos _)

theorem sourceRationalProfile_div_integrable :
    Integrable (fun t => sourceRationalProfile t/t) := by
  have h : (fun t => sourceRationalProfile t/t) = fun t => rationalProfile t/t := by
    funext t
    rw [sourceRationalProfile_eq]
  rw [h]
  exact rationalProfile_div_integrable

theorem sourceRationalProfile_le (t : ℝ) :
    sourceRationalProfile t ≤ upperProfile WuPaper.R2Xi.RationalCandidate.lowerH t := by
  unfold sourceRationalProfile upperProfile
  apply add_le_add
  · by_cases ht : t ∈ Ioc 1 (NodeExtension.rNode 2)
    · rw [indicator_of_mem ht,indicator_of_mem (Set.Ioc_subset_Icc_self ht)]
      simp [WuPaper.R2Xi.SourceRational.upperLower,
        WuPaper.R2Xi.RationalCandidate.lowerH]
    · rw [indicator_of_notMem ht]
      exact indicator_nonneg
        (fun _ _ => WuPaper.R2Xi.RationalCandidate.lowerH_nonneg 0) t
  · apply Finset.sum_le_sum
    intro i hi
    by_cases ht : t ∈ Ioc (NodeExtension.rNode (i-1)) (NodeExtension.rNode i)
    · rw [indicator_of_mem ht,indicator_of_mem ht]
      exact WuPaper.R2Xi.SourceRational.upperLower_le_extended
        (by have := (Finset.mem_Icc.mp hi).1; omega) (Finset.mem_Icc.mp hi).2
    · simp only [indicator_of_notMem ht,le_refl]

theorem sourceRationalH_le {s : ℝ} (hs : 2 ≤ s) (hs4 : s ≤ 41/10) :
    sourceRationalH s ≤ hContinuous WuPaper.R2Xi.RationalCandidate.lowerH s := by
  apply intervalIntegral.integral_mono_on (by norm_num [NodeExtension.rNode]; linarith)
    sourceRationalProfile_div_integrable.intervalIntegrable
    (upperProfile_div_integrable WuPaper.R2Xi.RationalCandidate.lowerH).intervalIntegrable
  intro t ht
  exact div_le_div_of_nonneg_right (sourceRationalProfile_le t) (by linarith [ht.1])

theorem sourceRationalH_eq (s : ℝ) : sourceRationalH s = rationalH s := by
  unfold sourceRationalH rationalH
  apply intervalIntegral.integral_congr
  intro t _
  exact congrArg (fun v : ℝ => v / t) (sourceRationalProfile_eq t)

theorem sourceRationalH_exact {s : ℝ} (hs4 : s ≤ 41/10) :
    sourceRationalH s =
      WuPaper.R2Xi.SourceRational.upperLower 2 *
        logCell 1 (NodeExtension.rNode 2) s +
      ∑ i ∈ Icc 3 29,
        WuPaper.R2Xi.SourceRational.upperLower i *
          logCell (NodeExtension.rNode (i-1)) (NodeExtension.rNode i) s := by
  rw [sourceRationalH_eq, rationalH_exact hs4]
  simp only [archived_rNode_eq]
  rw [flat_upperLower_eq_source (by omega) (by omega)]
  congr 1 <;> exact Finset.sum_congr rfl (fun i hi => by
    rw [flat_upperLower_eq_source (by have := (Finset.mem_Icc.mp hi).1; omega)
      (Finset.mem_Icc.mp hi).2])

def lowerLogCell (a b s : ℝ) : ℝ :=
  if max a (s-1) ≤ b then WuPaper.SourceLogRational.lower (b/max a (s-1)) else 0

theorem lowerLogCell_bounds {a b s : ℝ} (ha : 0 < a) :
    0 ≤ lowerLogCell a b s ∧ lowerLogCell a b s ≤ logCell a b s := by
  unfold lowerLogCell logCell
  split_ifs with hab
  · have hm : 0 < max a (s-1) := ha.trans_le (le_max_left _ _)
    have hr := (one_le_div hm).mpr hab
    exact ⟨WuPaper.SourceLogRational.lower_nonneg hr,
      WuPaper.SourceLogRational.lower_le_log hr⟩
  · exact ⟨le_rfl,le_rfl⟩

def pointLower (s : ℝ) : ℝ :=
  WuPaper.R2Xi.SourceRational.upperLower 2 *
    lowerLogCell 1 (NodeExtension.rNode 2) s +
    ∑ i ∈ Icc 3 29,
      WuPaper.R2Xi.SourceRational.upperLower i *
        lowerLogCell (NodeExtension.rNode (i-1)) (NodeExtension.rNode i) s

theorem pointLower_nonneg (s : ℝ) : 0 ≤ pointLower s := by
  apply add_nonneg
  · exact mul_nonneg (WuPaper.R2Xi.SourceRational.upperLower_nonneg _)
      (lowerLogCell_bounds (by norm_num)).1
  · exact sum_nonneg (fun i _ => mul_nonneg
      (WuPaper.R2Xi.SourceRational.upperLower_nonneg _)
      (lowerLogCell_bounds (NodeExtension.rNode_pos _)).1)

theorem pointLower_le {s : ℝ} (hs : 2 ≤ s) (hs4 : s ≤ 41/10) :
    pointLower s ≤ hContinuous WuPaper.R2Xi.RationalCandidate.lowerH s := by
  apply le_trans _ (sourceRationalH_le hs hs4)
  rw [sourceRationalH_exact hs4]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (lowerLogCell_bounds (by norm_num)).2
      (WuPaper.R2Xi.SourceRational.upperLower_nonneg _)
  · exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (lowerLogCell_bounds (NodeExtension.rNode_pos _)).2
      (WuPaper.R2Xi.SourceRational.upperLower_nonneg _))

end WuPaper.R2Xi.SixthContinuous

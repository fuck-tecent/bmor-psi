import Conjectures.EmberEdisonNumberTheory.LandauRecursiveReciprocalCellBound.ReciprocalCell
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate

/-
SPDX-License-Identifier: Apache-2.0
Interval integral comparison for the archived Landau weighted-segment evaluator.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Port

def coverStep (lo hi answer : Nat) (weighted : WeightedInterval) : Nat :=
  if weighted.lo ≤ lo ∧ hi ≤ weighted.hi then max answer weighted.weight else answer

theorem maxCoveringWeight_eq_foldl (xs : List WeightedInterval) (lo hi : Nat) :
    maxCoveringWeight xs lo hi = xs.foldl (coverStep lo hi) 0 := rfl

theorem fold_coverStep_eq_initial_or_exists
    (xs : List WeightedInterval) (lo hi answer : Nat) :
    xs.foldl (coverStep lo hi) answer = answer ∨
      ∃ weighted ∈ xs, weighted.lo ≤ lo ∧ hi ≤ weighted.hi ∧
        weighted.weight = xs.foldl (coverStep lo hi) answer := by
  induction xs generalizing answer with
  | nil =>
    left
    rfl
  | cons weighted ws ih =>
    simp only [List.foldl_cons]
    rcases ih (coverStep lo hi answer weighted) with hrest |
        ⟨candidate, hcandidate, hcoverLo, hcoverHi, hweight⟩
    · by_cases hweighted : weighted.lo ≤ lo ∧ hi ≤ weighted.hi
      · by_cases hle : answer ≤ weighted.weight
        · right
          refine ⟨weighted, by simp, hweighted.1, hweighted.2, ?_⟩
          rw [hrest]
          rw [coverStep, if_pos hweighted, max_eq_right hle]
        · left
          have hle' : weighted.weight ≤ answer := by omega
          rw [hrest]
          rw [coverStep, if_pos hweighted, max_eq_left hle']
      · left
        rw [hrest]
        rw [coverStep, if_neg hweighted]
    · right
      refine ⟨candidate, by simp [hcandidate], hcoverLo, hcoverHi, hweight⟩

theorem maxCoveringWeight_eq_zero_or_exists
    (xs : List WeightedInterval) (lo hi : Nat) :
    maxCoveringWeight xs lo hi = 0 ∨
      ∃ weighted ∈ xs, weighted.lo ≤ lo ∧ hi ≤ weighted.hi ∧
        weighted.weight = maxCoveringWeight xs lo hi := by
  rw [maxCoveringWeight_eq_foldl]
  exact fold_coverStep_eq_initial_or_exists xs lo hi 0

noncomputable def weightedIntervalDensity (weighted : WeightedInterval) (point : ℝ) : ℝ :=
  ((weighted.weight : ℝ) / scale) * (point ^ 2)⁻¹

theorem weightedIntervalDensity_intervalIntegrable
    (weighted : WeightedInterval) (den left right : Nat)
    (hden : 0 < den) (hleft : 0 < left) (hleftRight : left ≤ right) :
    IntervalIntegrable (weightedIntervalDensity weighted) MeasureTheory.volume
      ((left : ℝ) / den) ((right : ℝ) / den) := by
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  have hleft' : (0 : ℝ) < left := by exact_mod_cast hleft
  have hleftRight' : (left : ℝ) ≤ right := by exact_mod_cast hleftRight
  have hab : (left : ℝ) / den ≤ (right : ℝ) / den :=
    div_le_div_of_nonneg_right hleftRight' hden'.le
  have hcont : ContinuousOn (weightedIntervalDensity weighted)
      (Set.uIcc ((left : ℝ) / den) ((right : ℝ) / den)) := by
    rw [Set.uIcc_of_le hab]
    unfold weightedIntervalDensity
    refine continuous_const.continuousOn.mul ?_
    refine (continuous_id.pow 2).continuousOn.inv₀ ?_
    intro point hpoint
    exact pow_ne_zero 2 ((div_pos hleft' hden').trans_le hpoint.1).ne'
  exact hcont.intervalIntegrable

theorem weightedSegment_le_integral
    (xs : List WeightedInterval) (envelope : ℝ → ℝ)
    (den current next : Nat)
    (hd : 0 < den) (hc : 0 < current) (hcn : current ≤ next)
    (hint : IntervalIntegrable envelope MeasureTheory.volume
      ((current : ℝ) / den) ((next : ℝ) / den))
    (hnonneg : ∀ point ∈ Set.Icc ((current : ℝ) / den) ((next : ℝ) / den),
      0 ≤ envelope point)
    (hdensity : ∀ weighted ∈ xs, ∀ point ∈
      Set.Icc ((weighted.lo : ℝ) / den) ((weighted.hi : ℝ) / den),
      weightedIntervalDensity weighted point ≤ envelope point) :
    (((if 0 < current ∧ current < next ∧
          0 < maxCoveringWeight xs current next then
        mulDown (floorScaled den current - ceilScaled den next)
          (maxCoveringWeight xs current next)
      else 0 : Nat) : ℝ) / scale) ≤
      ∫ point in ((current : ℝ) / den)..((next : ℝ) / den), envelope point := by
  by_cases hseg : 0 < current ∧ current < next ∧
      0 < maxCoveringWeight xs current next
  · simp only [hseg, ↓reduceIte]
    rcases maxCoveringWeight_eq_zero_or_exists xs current next with hzero |
        ⟨weighted, hweighted, hcoverLo, hcoverHi, hweightMax⟩
    · omega
    · have hcell := weightedReciprocalCell_le den current next weighted.weight
        hd hseg.1 hseg.2.1.le
      have hd' : (0 : ℝ) < den := by exact_mod_cast hd
      have hlo : (weighted.lo : ℝ) ≤ current := by exact_mod_cast hcoverLo
      have hhi : (next : ℝ) ≤ weighted.hi := by exact_mod_cast hcoverHi
      have hcellLo : (weighted.lo : ℝ) / den ≤ (current : ℝ) / den :=
        div_le_div_of_nonneg_right hlo hd'.le
      have hcellHi : (next : ℝ) / den ≤ (weighted.hi : ℝ) / den :=
        div_le_div_of_nonneg_right hhi hd'.le
      have hpoint : ∀ point ∈
          Set.Icc ((current : ℝ) / den) ((next : ℝ) / den),
          weightedIntervalDensity weighted point ≤ envelope point := by
        intro point hpoint
        exact hdensity weighted hweighted point
          ⟨hcellLo.trans hpoint.1, hpoint.2.trans hcellHi⟩
      have hmono :
          (∫ point in ((current : ℝ) / den)..((next : ℝ) / den),
            weightedIntervalDensity weighted point) ≤
          ∫ point in ((current : ℝ) / den)..((next : ℝ) / den), envelope point :=
        intervalIntegral.integral_mono_on
          (div_le_div_of_nonneg_right (by exact_mod_cast hseg.2.1.le) hd'.le)
          (weightedIntervalDensity_intervalIntegrable weighted den current next
            hd hseg.1 hseg.2.1.le)
          hint hpoint
      have hcell' :
          ((mulDown (floorScaled den current - ceilScaled den next)
            (maxCoveringWeight xs current next) : Nat) : ℝ) / scale ≤
          ∫ point in ((current : ℝ) / den)..((next : ℝ) / den),
            weightedIntervalDensity weighted point := by
        unfold weightedIntervalDensity
        rw [← hweightMax]
        exact hcell
      exact hcell'.trans hmono
  · simp only [hseg, ↓reduceIte, Nat.cast_zero, zero_div]
    have hd' : (0 : ℝ) < den := by exact_mod_cast hd
    have hcn' : (current : ℝ) ≤ next := by exact_mod_cast hcn
    exact intervalIntegral.integral_nonneg
      (div_le_div_of_nonneg_right hcn' hd'.le) hnonneg

def lastEndpoint (current : Nat) : List Nat → Nat
  | [] => current
  | next :: rest => lastEndpoint next rest

theorem le_lastEndpoint {current : Nat} {ends : List Nat}
    (hends : List.Pairwise
      (fun left right : Nat => left ≤ right) (current :: ends)) :
    current ≤ lastEndpoint current ends := by
  induction ends generalizing current with
  | nil =>
    exact le_rfl
  | cons next rest ih =>
    obtain ⟨hcn, hrest⟩ := List.pairwise_cons_cons_iff_of_trans.mp hends
    exact hcn.trans (ih hrest)

theorem weightedSegmentsLower_le_integral
    (xs : List WeightedInterval) (envelope : ℝ → ℝ)
    (den current : Nat) (ends : List Nat)
    (hd : 0 < den) (hc : 0 < current)
    (hends : List.Pairwise
      (fun left right : Nat => left ≤ right) (current :: ends))
    (hint : IntervalIntegrable envelope MeasureTheory.volume
      ((current : ℝ) / den)
      (((lastEndpoint current ends : Nat) : ℝ) / den))
    (hnonneg : ∀ point ∈ Set.Icc ((current : ℝ) / den)
      (((lastEndpoint current ends : Nat) : ℝ) / den), 0 ≤ envelope point)
    (hdensity : ∀ weighted ∈ xs, ∀ point ∈
      Set.Icc ((weighted.lo : ℝ) / den) ((weighted.hi : ℝ) / den),
      weightedIntervalDensity weighted point ≤ envelope point) :
    ((weightedSegmentsLower xs den current ends : Nat) : ℝ) / scale ≤
      ∫ point in ((current : ℝ) / den)..
        (((lastEndpoint current ends : Nat) : ℝ) / den), envelope point := by
  revert hc hends hint hnonneg
  induction ends generalizing current with
  | nil =>
    intro hc hends hint hnonneg
    simp [weightedSegmentsLower, lastEndpoint]
  | cons next rest ih =>
    intro hc hends hint hnonneg
    obtain ⟨hcn, hrest⟩ := List.pairwise_cons_cons_iff_of_trans.mp hends
    let last := lastEndpoint next rest
    have hnextpos : 0 < next := hc.trans_le hcn
    have hnextLast : next ≤ last := le_lastEndpoint hrest
    have hd' : (0 : ℝ) < den := by exact_mod_cast hd
    have hcn' : (current : ℝ) ≤ next := by exact_mod_cast hcn
    have hnextLast' : (next : ℝ) ≤ last := by exact_mod_cast hnextLast
    have hcell : (current : ℝ) / den ≤ (next : ℝ) / den :=
      div_le_div_of_nonneg_right hcn' hd'.le
    have htail : (next : ℝ) / den ≤ (last : ℝ) / den :=
      div_le_div_of_nonneg_right hnextLast' hd'.le
    have hfull : (current : ℝ) / den ≤ (last : ℝ) / den := hcell.trans htail
    change IntervalIntegrable envelope MeasureTheory.volume
      ((current : ℝ) / den) ((last : ℝ) / den) at hint
    have hintCell : IntervalIntegrable envelope MeasureTheory.volume
        ((current : ℝ) / den) ((next : ℝ) / den) := by
      apply hint.mono_set
      rw [Set.uIcc_of_le hcell, Set.uIcc_of_le hfull]
      exact Set.Icc_subset_Icc le_rfl htail
    have hintTail : IntervalIntegrable envelope MeasureTheory.volume
        ((next : ℝ) / den) ((last : ℝ) / den) := by
      apply hint.mono_set
      rw [Set.uIcc_of_le htail, Set.uIcc_of_le hfull]
      exact Set.Icc_subset_Icc hcell le_rfl
    have hnonnegCell : ∀ point ∈
        Set.Icc ((current : ℝ) / den) ((next : ℝ) / den),
        0 ≤ envelope point := by
      intro point hpoint
      exact hnonneg point ⟨hpoint.1, hpoint.2.trans htail⟩
    have hnonnegTail : ∀ point ∈
        Set.Icc ((next : ℝ) / den) ((last : ℝ) / den),
        0 ≤ envelope point := by
      intro point hpoint
      exact hnonneg point ⟨hcell.trans hpoint.1, hpoint.2⟩
    let component : Nat :=
      if 0 < current ∧ current < next ∧
          0 < maxCoveringWeight xs current next then
        mulDown (floorScaled den current - ceilScaled den next)
          (maxCoveringWeight xs current next)
      else 0
    have hhead : (((component : Nat) : ℝ) / scale) ≤
        ∫ point in ((current : ℝ) / den)..((next : ℝ) / den), envelope point := by
      exact weightedSegment_le_integral xs envelope den current next
        hd hc hcn hintCell hnonnegCell hdensity
    have htailBound :
        ((weightedSegmentsLower xs den next rest : Nat) : ℝ) / scale ≤
          ∫ point in ((next : ℝ) / den)..((last : ℝ) / den), envelope point := by
      exact ih next hnextpos hrest hintTail hnonnegTail
    have heval : weightedSegmentsLower xs den current (next :: rest) =
        component + weightedSegmentsLower xs den next rest := rfl
    calc
      ((weightedSegmentsLower xs den current (next :: rest) : Nat) : ℝ) / scale
        = (((component + weightedSegmentsLower xs den next rest : Nat) : ℝ) /
            scale) := by
          rw [heval]
      _ = (((component : Nat) : ℝ) / scale) +
            (((weightedSegmentsLower xs den next rest : Nat) : ℝ) / scale) := by
          simp only [Nat.cast_add, add_div]
      _ ≤ (∫ point in ((current : ℝ) / den)..((next : ℝ) / den), envelope point) +
            (∫ point in ((next : ℝ) / den)..((last : ℝ) / den), envelope point) :=
          (add_le_add hhead htailBound)
      _ = ∫ point in ((current : ℝ) / den)..((last : ℝ) / den), envelope point :=
          intervalIntegral.integral_add_adjacent_intervals hintCell hintTail

theorem lastEndpoint_eq_getLastD (current : ℕ) (ends : List ℕ) :
    lastEndpoint current ends = ends.getLastD current := by
  induction ends generalizing current with
  | nil => rfl
  | cons next rest ih =>
    rw [List.getLastD_cons]
    exact ih next

end Landau.Port

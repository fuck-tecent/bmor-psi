import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthPanelIntegralLower.ArchivedBase

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/W01ContinuousProfile.lean:8-14,68-88,116-173
-/

noncomputable section
namespace WuTarget.W01Continuous
open Real Set MeasureTheory NodeExtension
open scoped Classical BigOperators

def upperProfile (x : Fin 9 → ℝ) (t : ℝ) : ℝ :=
  (Icc 1 (rNode 2)).indicator (fun _ => x 0) t +
    ∑ i ∈ Finset.Icc 3 29,
      (Ioc (rNode (i-1)) (rNode i)).indicator (fun _ => extendedNode x i) t

def hContinuous (x : Fin 9 → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (s-1)..rNode 29, upperProfile x t / t

theorem upperProfile_nonneg {x : Fin 9 → ℝ} (hx : ∀ i, 0 ≤ x i) (t : ℝ) :
    0 ≤ upperProfile x t := by
  apply add_nonneg (indicator_nonneg (fun _ _ => hx 0) t)
  apply Finset.sum_nonneg
  intro i hi
  exact indicator_nonneg (fun _ _ =>
    extendedNode_nonneg hx (by have := (Finset.mem_Icc.mp hi).1; omega)
      (Finset.mem_Icc.mp hi).2) t

theorem upperProfile_zero_outside (x : Fin 9 → ℝ) {t : ℝ}
    (ht : t ∉ Icc 1 (rNode 29)) : upperProfile x t = 0 := by
  unfold upperProfile
  have hnot : t ∉ Icc 1 (rNode 2) := fun h => ht ⟨h.1,h.2.trans (rNode_mono (by omega))⟩
  rw [indicator_of_notMem hnot]
  rw [zero_add]
  apply Finset.sum_eq_zero
  intro i hi
  apply indicator_of_notMem
  intro h
  exact ht ⟨(rNode_bounds (show i-1 ≤ 29 by have := (Finset.mem_Icc.mp hi).2; omega)).1.trans h.1.le,
    h.2.trans (rNode_mono (Finset.mem_Icc.mp hi).2)⟩

private theorem indicator_const_div {s : Set ℝ} (c t : ℝ) :
    s.indicator (fun _ => c) t / t = s.indicator (fun t => c / t) t := by
  by_cases ht : t ∈ s
  · rw [indicator_of_mem ht, indicator_of_mem ht]
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, zero_div]

private theorem upperProfile_div_apply (x : Fin 9 → ℝ) (t : ℝ) :
    upperProfile x t / t =
      (Icc 1 (rNode 2)).indicator (fun t => x 0 / t) t +
        ∑ i ∈ Finset.Icc 3 29,
          (Ioc (rNode (i-1)) (rNode i)).indicator (fun t => extendedNode x i / t) t := by
  unfold upperProfile
  rw [add_div, Finset.sum_div]
  congr 1
  · exact indicator_const_div (x 0) t
  · apply Finset.sum_congr rfl
    intro i _
    exact indicator_const_div (extendedNode x i) t

private theorem const_div_integrableOn (a b c : ℝ) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => c / t) (Icc a b) := by
  apply ContinuousOn.integrableOn_Icc
  exact continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (ha.trans_le ht.1))

private theorem finset_sum_fn_eq {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) :
    (∑ i ∈ s, f i) = fun t => ∑ i ∈ s, f i t := by
  funext t
  simp only [Finset.sum_apply]

private theorem upperProfile_div_sum_integrable (x : Fin 9 → ℝ) :
    Integrable (∑ i ∈ Finset.Icc 3 29,
      (Ioc (rNode (i-1)) (rNode i)).indicator (fun t => extendedNode x i / t)) := by
  rw [finset_sum_fn_eq]
  apply integrable_finsetSum
  intro i _
  exact (integrable_indicator_iff measurableSet_Ioc).mpr
    ((const_div_integrableOn _ _ _ (rNode_pos _)).mono_set Ioc_subset_Icc_self)

theorem upperProfile_div_integrable (x : Fin 9 → ℝ) :
    Integrable (fun t => upperProfile x t / t) := by
  have he : (fun t => upperProfile x t / t) =
      (Icc 1 (rNode 2)).indicator (fun t => x 0 / t) +
        ∑ i ∈ Finset.Icc 3 29,
          (Ioc (rNode (i-1)) (rNode i)).indicator (fun t => extendedNode x i / t) := by
    funext t
    rw [upperProfile_div_apply x t, Pi.add_apply, Finset.sum_apply]
  rw [he]
  apply Integrable.add
  · exact (integrable_indicator_iff measurableSet_Icc).mpr
      (const_div_integrableOn _ _ _ (by norm_num))
  · exact upperProfile_div_sum_integrable x

theorem upperProfile_div_nonneg {x : Fin 9 → ℝ} (hx : ∀ i, 0 ≤ x i) (t : ℝ) :
    0 ≤ upperProfile x t / t := by
  by_cases ht : t ∈ Icc 1 (rNode 29)
  · exact div_nonneg (upperProfile_nonneg hx t) (by linarith [ht.1])
  · rw [upperProfile_zero_outside x ht,zero_div]

theorem hContinuous_continuous (x : Fin 9 → ℝ) : Continuous (hContinuous x) := by
  have hc := (intervalIntegral.continuous_primitive
    (fun _ _ => (upperProfile_div_integrable x).intervalIntegrable) (rNode 29)).neg
  have he : hContinuous x = fun s => -(∫ t in rNode 29..(s-1), upperProfile x t/t) := by
    funext s
    exact intervalIntegral.integral_symm _ _
  rw [he]
  exact hc.comp (continuous_id.sub continuous_const)

theorem hContinuous_antitone {x : Fin 9 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Antitone (hContinuous x) := by
  intro a b hab
  have hi := upperProfile_div_integrable x
  have hj := intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (a := a-1) (b := b-1))
    (hi.intervalIntegrable (a := b-1) (b := rNode 29))
  have hn := intervalIntegral.integral_nonneg (μ := volume) (show a-1 ≤ b-1 by linarith)
    (fun t _ => upperProfile_div_nonneg hx t)
  dsimp [hContinuous]
  linarith only [hj,hn]

end WuTarget.W01Continuous

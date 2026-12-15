import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.Hf4QuadAggregate
import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.ActualSigma
import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.D0Lower
import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.MomentData

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
Based on subfish-zhou/goldbach-lean, including the Wu Hf4 constructive certificate candidate.
Adapted for Goldbach Proofs.
-/

noncomputable section
namespace WuHf4Actual.Moment
open Real NodeExtension FirstFeedbackIntegrals
open scoped BigOperators

theorem massLower_pos (k : Fin 9) : 0 < massLower k := by
  fin_cases k <;> norm_num [massLower]

theorem massLower_le (k : Fin 9) :
    massLower k ≤ WuHf4Actual.endpointCellMass (upperLeft k) (upperNode k) := by
  fin_cases k <;> norm_num [massLower, upperLeft, upperNode]
  · exact WuHf4Actual.cell0_bounds.1
  · exact WuHf4Actual.cell1_bounds.1
  · exact WuHf4Actual.cell2_bounds.1
  · exact WuHf4Actual.cell3_bounds.1
  · exact WuHf4Actual.cell4_bounds.1
  · exact WuHf4Actual.cell5_bounds.1
  · exact WuHf4Actual.cell6_bounds.1
  · exact WuHf4Actual.cell7_bounds.1
  · exact WuHf4Actual.cell8_bounds.1

def numeratorLower (z : Fin 9 → ℝ) : ℝ := ∑ k, z k * massLower k

theorem numeratorLower_nonneg {z : Fin 9 → ℝ} (hz : ∀ k, 0 ≤ z k) :
    0 ≤ numeratorLower z :=
  Finset.sum_nonneg (fun k _ => mul_nonneg (hz k) (massLower_pos k).le)

theorem numeratorLower_le_endpoint {z : Fin 9 → ℝ} (hz : ∀ k, 0 ≤ z k) :
    numeratorLower z ≤ Actual.endpointNumerator z :=
  Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (massLower_le k) (hz k))

theorem numeratorLower_le_actual {z : Fin 9 → ℝ} (hz : ∀ k, 0 ≤ z k) :
    numeratorLower z ≤
      ∫ t in (1 : ℝ)..3, nineProfile z t / t * NodeExtension.sigma 3 (t + 2) (t + 1) :=
  (numeratorLower_le_endpoint hz).trans (Actual.endpointNumerator_le_actual hz)

theorem denominatorLower_le : denominatorLower ≤ NodeExtension.D0 :=
  D0Lower.denominatorLower_le_D0

theorem denominator_pos : 0 < 1 - denominatorLower := by
  norm_num [denominatorLower]

def sigmaLower (z : Fin 9 → ℝ) : ℝ := ∑ k, sigmaCoeff k * z k

theorem sigmaCoeff_pos (k : Fin 9) : 0 < sigmaCoeff k :=
  div_pos (massLower_pos k) denominator_pos

theorem sigmaLower_nonneg {z : Fin 9 → ℝ} (hz : ∀ k, 0 ≤ z k) :
    0 ≤ sigmaLower z :=
  Finset.sum_nonneg (fun k _ => mul_nonneg (sigmaCoeff_pos k).le (hz k))

theorem sigmaLower_eq (z : Fin 9 → ℝ) :
    sigmaLower z = numeratorLower z / (1 - denominatorLower) := by
  unfold sigmaLower sigmaCoeff numeratorLower
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem sigmaLower_le_aProfile {z : Fin 9 → ℝ} (hz : ∀ k, 0 ≤ z k) :
    sigmaLower z ≤ aProfile (nineProfile z) := by
  rw [sigmaLower_eq, aProfile_eq]
  calc
    _ ≤ numeratorLower z / (1 - D0) :=
      div_le_div_of_nonneg_left (numeratorLower_nonneg hz)
        (sub_pos.mpr D0_lt_one) (by linarith only [denominatorLower_le])
    _ ≤ _ := div_le_div_of_nonneg_right (numeratorLower_le_actual hz)
      (sub_pos.mpr D0_lt_one).le

end WuHf4Actual.Moment

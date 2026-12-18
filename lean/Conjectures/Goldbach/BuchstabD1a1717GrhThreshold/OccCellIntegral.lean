import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccMesh

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/CellIntegral.lean.
The last cut has moved to one third.
-/

/-! Each term of the upper sum integrates to its value times the volume
of its half-open rectangle, including the empty product in dimension zero. -/

open Finset MeasureTheory
noncomputable section
namespace OC.Grid

variable {d : ℕ}

private theorem rect_measure {n : ℕ} (hn : 0 < n) (i : Fin d → ℕ) :
    MeasurableSet (rect n i) ∧ volume (rect n i) ≠ ⊤ ∧
      volume.real (rect n i) = ∏ j, (right n i j - left n i j) := by
  have h : left n i ≤ right n i := by
    intro j
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity : 0 ≤ (n:ℝ))
  unfold rect
  refine ⟨MeasurableSet.univ_pi (fun _ => measurableSet_Ico), ?_, ?_⟩
  · rw [Real.volume_pi_Ico]
    exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  · exact Real.volume_pi_Ico_toReal h

private theorem integrable_cell {n : ℕ} (hn : 0 < n) (i : Fin d → ℕ) :
    Integrable ((rect n i).indicator (fun _ => value n i)) :=
  (integrable_indicator_iff (rect_measure hn i).1).mpr
    (integrableOn_const (rect_measure hn i).2.1)

theorem integrable_approx (g : Fin (d+1) → ℕ) {n : ℕ} (hn : 0 < n) : Integrable (approx g n) :=
  integrable_finsetSum (active g n) fun i _ => integrable_cell hn i

theorem integral_approx (g : Fin (d+1) → ℕ) {n : ℕ} (hn : 0 < n) :
    (∫ t, approx g n t) = total g n := by
  unfold approx total
  rw [integral_finsetSum _ (fun i _ => integrable_cell hn i)]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨hs,_,hvol⟩ := rect_measure hn i
  rw [integral_indicator hs, setIntegral_const, hvol, smul_eq_mul, value, fee,
    ← mul_assoc, ← prod_mul_distrib]
  simp only [mul_one_div]

end OC.Grid
end

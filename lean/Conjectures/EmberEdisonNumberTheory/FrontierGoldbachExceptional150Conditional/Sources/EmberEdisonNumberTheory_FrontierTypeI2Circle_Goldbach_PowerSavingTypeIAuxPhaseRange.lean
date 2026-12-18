import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierTypeI2GridCells
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierWeakGoldbachSemiprimeCount

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.PowerSavingTypeIAuxEstimate (v0.2.0), lines 13-23 and 83-148:
the two private phase-range estimates with their private helpers, re-based on the
FrontierTypeI2GridCells / FrontierWeakGoldbachSemiprimeCount definitions.
Adapted for Goldbach Proofs.
-/

namespace Goldbach.TypeI

open Finset
open scoped Classical

noncomputable section

private theorem port_one_le_logScale (X : ℕ) : 1 ≤ L X := by
  have hy : (2 * x X) = (Y X : ℝ) := by simp [Y, x]
  rw [L, hy]
  linarith only [Real.log_natCast_nonneg (Y X)]

private theorem log_le_L {X n : ℕ} (hn : 1 ≤ n) (hnY : n ≤ Y X) : Real.log n ≤ L X := by
  have hy : (2 * x X) = (Y X : ℝ) := by simp [Y, x]
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hn : 0 < (n : ℝ))
    (Nat.cast_le.mpr hnY : (n : ℝ) ≤ Y X)
  rw [L, hy]
  linarith only [hlog]

/-- Reindex a translated interval by natural numbers starting at zero. -/
theorem circlePhaseRangeNormLe (hgeom : ps_interval_geom) (lo length cap : ℕ) (y : ℝ)
    (hlen : length ≤ cap) :
    ‖∑ j ∈ range length, e (((lo + j : ℕ) : ℝ) * y)‖ ≤ geomMajorant cap y := by
  have he : intervalGeom lo length y =
      ∑ j ∈ range length, e (((lo + j : ℕ) : ℝ) * y) := by
    rw [intervalGeom, Int.Ico_eq_finset_map, sum_map, add_sub_cancel_left, Int.toNat_natCast]
    apply sum_congr rfl
    intro j _
    congr 2
  rw [← he]
  obtain ⟨htriv, hrecip⟩ := hgeom lo length y
  have hcap := htriv.trans (Nat.cast_le.mpr hlen)
  rw [geomMajorant]
  split
  · exact hcap
  · rename_i hne
    exact le_min hcap (hrecip (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)))

/-- The variation in summation by parts is bounded by the last logarithm. -/
theorem circleLogPhaseRangeNormLe (hgeom : ps_interval_geom) {X lo length cap : ℕ} (y : ℝ)
    (hlo : 1 ≤ lo) (hlen : length ≤ cap) (hhi : lo + length ≤ Y X + 1) :
    ‖∑ j ∈ range length, (Real.log (lo + j : ℕ) : ℂ) * e (((lo + j : ℕ) : ℝ) * y)‖ ≤
      2 * L X * geomMajorant cap y := by
  by_cases hz : length = 0
  · rw [hz, range_zero, sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (port_one_le_logScale X)))
      (geomMajorant_nonneg _ _)
  let w (j : ℕ) := Real.log (lo + j : ℕ)
  let g (j : ℕ) := e (((lo + j : ℕ) : ℝ) * y)
  let G (j : ℕ) := ∑ i ∈ range j, g i
  let U := geomMajorant cap y
  have hU : 0 ≤ U := geomMajorant_nonneg _ _
  have hL : 0 ≤ L X := zero_le_one.trans (port_one_le_logScale X)
  have hG {j : ℕ} (hj : j ≤ length) : ‖G j‖ ≤ U :=
    circlePhaseRangeNormLe hgeom lo j cap y (hj.trans hlen)
  have hw (j : ℕ) : 0 ≤ w j := Real.log_natCast_nonneg _
  have hmon (j : ℕ) : w j ≤ w (j + 1) := by
    apply Real.log_le_log (Nat.cast_pos.mpr (show 0 < lo + j by omega))
    exact Nat.cast_le.mpr (by omega)
  have hlast : w (length - 1) ≤ L X := log_le_L (by omega) (by omega)
  change ‖∑ j ∈ range length, w j • g j‖ ≤ 2 * L X * U
  rw [sum_range_by_parts]
  change ‖w (length - 1) • G length -
    ∑ j ∈ range (length - 1), (w (j + 1) - w j) • G (j + 1)‖ ≤ 2 * L X * U
  calc
    _ ≤ ‖w (length - 1) • G length‖ +
        ∑ j ∈ range (length - 1), ‖(w (j + 1) - w j) • G (j + 1)‖ := by
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ L X * U + ∑ j ∈ range (length - 1), (w (j + 1) - w j) * U := by
      apply add_le_add
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw _)]
        exact mul_le_mul hlast (hG le_rfl) (norm_nonneg _) hL
      · apply sum_le_sum
        intro j hj
        have hdiff := sub_nonneg.mpr (hmon j)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hdiff]
        apply mul_le_mul_of_nonneg_left (hG _) hdiff
        have hj' := mem_range.mp hj
        omega
    _ = L X * U + (w (length - 1) - w 0) * U := by
      rw [← sum_mul, sum_range_sub]
    _ ≤ _ := by
      have hvar : w (length - 1) - w 0 ≤ L X := by linarith only [hlast, hw 0]
      have h := mul_le_mul_of_nonneg_right hvar hU
      linarith only [h]

end

end Goldbach.TypeI

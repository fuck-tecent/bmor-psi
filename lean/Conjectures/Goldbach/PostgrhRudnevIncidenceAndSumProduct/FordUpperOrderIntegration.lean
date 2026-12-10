import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordUpperOrderPeaks
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi

namespace Conjectures.Goldbach.Ford.Order

open Finset Real MeasureTheory Set
open scoped BigOperators

noncomputable def kernel (v : ℕ) (j : Fin (v+1)) (t : ℝ) : ℝ :=
  if v * t ≤ j.val then exp (log 2 * (v*t-j.val)) else 0

theorem kernel_nonneg (v : ℕ) (j : Fin (v+1)) (t : ℝ) : 0 ≤ kernel v j t := by
  unfold kernel
  split <;> positivity

theorem kernel_le_one (v : ℕ) (j : Fin (v+1)) (t : ℝ) : kernel v j t ≤ 1 := by
  unfold kernel
  split
  · next h => exact exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (log_nonneg (by norm_num)) (sub_nonpos.mpr h))
  · norm_num

theorem measurable_kernel (v : ℕ) (j : Fin (v+1)) : Measurable (kernel v j) := by
  unfold kernel
  apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) <;> fun_prop

theorem height_insert {k v : ℕ} (i : Fin (k+1)) (t : ℝ) (y : Fin k → ℝ)
    (j : Fin (v+1)) :
    height v (i.insertNth t y) j = height v y j + if v*t ≤ j.val then 1 else 0 := by
  classical
  unfold height
  rw [← Finset.sum_boole, ← Finset.sum_boole, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

theorem measurable_height {k : ℕ} (v : ℕ) :
    Measurable (height (k := k) v) := by
  classical
  apply Measurable.of_eval
  intro j
  unfold height
  simp only [← Finset.sum_boole]
  apply Measurable.sub _ measurable_const
  apply Finset.measurable_fun_sum _ fun i _ => ?_
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    measurable_const measurable_const

theorem integral_kernel_bound {v : ℕ} (hv : 0 < v) (j : Fin (v+1)) :
    ∫ t in Set.Icc (0:ℝ) 1, kernel v j t ≤ 1 / ((v:ℝ) * log 2) := by
  let a := log 2 * (v:ℝ)
  let c := (j.val : ℝ) / v
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have ha : 0 < a := mul_pos (log_pos (by norm_num)) hv'
  have heq : kernel v j = (Iic c).indicator (fun t => exp (-(log 2*j.val)) * exp (a*t)) := by
    funext t
    unfold kernel
    have hiff : (v:ℝ)*t ≤ j.val ↔ t ∈ Iic c := by
      rw [mul_comm]; exact (le_div_iff₀ hv').symm
    by_cases ht : t ∈ Iic c
    · simp only [hiff, ht, ↓reduceIte, indicator_of_mem]
      rw [← exp_add]; congr 1; dsimp [a]; ring
    · rw [Set.indicator_of_notMem ht]
      simp [hiff, ht]
  have hi : Integrable (kernel v j) := by
    rw [heq, integrable_indicator_iff measurableSet_Iic]
    exact (integrableOn_exp_mul_Iic ha c).const_mul _
  calc
    _ ≤ ∫ t, kernel v j t := setIntegral_le_integral hi (Filter.Eventually.of_forall (kernel_nonneg v j))
    _ = exp (-(log 2*j.val)) * (exp (a*c) / a) := by
      rw [heq, integral_indicator measurableSet_Iic, integral_const_mul, integral_exp_mul_Iic ha]
    _ = _ := by
      rw [mul_div_assoc', ← exp_add, show -(log 2*j.val) + a*c = 0 by dsimp [a,c]; field_simp; ring]
      simp [a, mul_comm]

abbrev unitCube (k : ℕ) : Set (Fin k → ℝ) := Set.Icc (fun _ => 0) (fun _ => 1)

theorem cube_integral_split {k : ℕ} (i : Fin (k+1)) (f : (Fin (k+1) → ℝ) → ℝ)
    (hf : IntegrableOn f (unitCube (k+1))) :
    ∫ x in unitCube (k+1), f x = ∫ y in unitCube k, ∫ t in Set.Icc (0:ℝ) 1, f (i.insertNth t y) := by
  let e : ℝ × (Fin k → ℝ) ≃ᵐ (Fin (k+1) → ℝ) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) i).symm _
  have hbox : e ⁻¹' unitCube (k+1) = Set.Icc (0:ℝ) 1 ×ˢ unitCube k :=
    ((Fin.insertNthOrderIso (fun _ => ℝ) i).preimage_Icc _ _).trans (Icc_prod_eq _ _)
  rw [← he.map_eq, setIntegral_map_equiv, hbox, Measure.volume_eq_prod, ← Measure.prod_restrict]
  apply integral_prod_symm
  rw [← he.integrableOn_comp_preimage e.measurableEmbedding, hbox,
    Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict] at hf
  exact hf

theorem kernel_integrable_interval (v : ℕ) (j : Fin (v+1)) :
    IntegrableOn (kernel v j) (Set.Icc (0:ℝ) 1) := by
  apply Measure.integrableOn_of_bounded (isCompact_Icc.measure_ne_top) (measurable_kernel v j).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => (Real.norm_of_nonneg (kernel_nonneg v j x)).symm ▸ kernel_le_one v j x

end Conjectures.Goldbach.Ford.Order

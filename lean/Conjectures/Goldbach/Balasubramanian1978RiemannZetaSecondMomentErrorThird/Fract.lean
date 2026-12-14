import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Order.Floor

/- Derived from TauCeti.Analysis.Calculus.Deriv.Fract at v4.36.0.
Adapted to the project module layout for this proof. Apache License 2.0; see the entry file.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
-/
section
open Set Filter
namespace Int
theorem continuous_fract_sq_sub_fract : Continuous fun t : ℝ ↦ fract t ^ 2 - fract t :=
  ContinuousOn.comp_fract'' (f := fun x : ℝ ↦ x ^ 2 - x) (by fun_prop) (by norm_num)
theorem hasDerivWithinAt_fract_sq_sub_fract (t : ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ fract u ^ 2 - fract u) (2 * fract t - 1) (Ioi t) t := by
  have hp : HasDerivAt (fun u : ℝ ↦ (u - ⌊t⌋) ^ 2 - (u - ⌊t⌋)) (2 * fract t - 1) t := by
    have h := (((hasDerivAt_id' t).sub_const (⌊t⌋ : ℝ)).pow 2).sub
      ((hasDerivAt_id' t).sub_const (⌊t⌋ : ℝ))
    refine h.congr_deriv ?_
    rw [← self_sub_floor]
    ring
  refine hp.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [← self_sub_floor])
  filter_upwards [Ioo_mem_nhdsGT (lt_floor_add_one t)] with u hu
  have hfl : ⌊u⌋ = ⌊t⌋ := by
    rw [floor_eq_iff]
    exact ⟨(floor_le t).trans hu.1.le, hu.2⟩
  rw [← self_sub_floor, hfl]
theorem abs_fract_sq_sub_fract_le (t : ℝ) : |fract t ^ 2 - fract t| ≤ 1 / 4 := by
  have h0 := fract_nonneg t
  have h1 := fract_lt_one t
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (fract t - 1 / 2)]
end Int

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory
open scoped Interval
namespace SignedArcs

theorem wrap_unit_arc (f : ℝ → ℂ) (hf : Continuous f) (hp : Function.Periodic f 1)
    (w : ℝ) :
    (∫ t in (-w)..w, f t) = (∫ t in (1-w)..1, f t) + (∫ t in (0:ℝ)..w, f t) := by
  have hshift : (∫ t in (-w)..(0:ℝ), f t) = ∫ t in (1-w)..1, f t := by
    simpa only [show ∀ t : ℝ, f (t + 1) = f t from hp, zero_add, sub_eq_add_neg, add_comm (-w) 1]
      using (intervalIntegral.integral_comp_add_right (a := -w) (b := 0) (f := f) 1)
  rw [← hshift]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-w) 0) (hf.intervalIntegrable 0 w)).symm

theorem wrap_unit_annulus (f : ℝ → ℂ) (hp : Function.Periodic f 1)
    (W w : ℝ) :
    (∫ t in (-W)..(-w), f t) + (∫ t in w..W, f t) =
      (∫ t in (1-W)..(1-w), f t) + (∫ t in w..W, f t) := by
  congr 1
  simpa only [show ∀ t : ℝ, f (t + 1) = f t from hp, sub_eq_add_neg, add_comm (-W) 1, add_comm (-w) 1]
    using (intervalIntegral.integral_comp_add_right (a := -W) (b := -w) (f := f) 1)

end SignedArcs

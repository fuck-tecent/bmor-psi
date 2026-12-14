import Conjectures.Tfc.Tf022Part01.SpherePolarOrbit
import Conjectures.Tfc.Tf022Part01.InversionMeasure
open TfcTf000 EuclideanGeometry MeasureTheory
namespace CriticalScale

theorem kelvin_power {N : ℕ} {s t R : ℝ} (hR : 0<R) (c : Space N)
    (f : Profile N) (hf : ∀ x, 0≤f x) (hst : s*t=2*(N:ℝ)) (x : Space N) :
    (kelvin s c R f x)^t = ((R/dist x c)^2)^N * (f (inversion c R x))^t := by
  have h := div_nonneg hR.le (dist_nonneg (x:=x) (y:=c))
  rw [kelvin,Real.mul_rpow (Real.rpow_nonneg h _) (hf _),←Real.rpow_mul h,hst,
    Real.rpow_mul h,Real.rpow_two,Real.rpow_natCast]

theorem spherePolar_pair_mass {N : ℕ} {s t R : ℝ} (hR : 0<R) (c : Space N)
    (f : Profile N) {x : Space N} (hx : x≠c) :
    (spherePolar s c R f x)^t + (kelvin s c R (spherePolar s c R f) x)^t =
      (f x)^t + (kelvin s c R f x)^t := by
  rw [kelvin_spherePolar s c hR f hx]
  unfold spherePolar
  split_ifs <;> rcases le_total (f x) (kelvin s c R f x) with h|h <;>
    simp [max_eq_left, max_eq_right, min_eq_left, min_eq_right,h,add_comm]
theorem measurable_spherePolar {N : ℕ} (s : ℝ) (c : Space N) (R : ℝ) {f : Profile N}
    (hf : Measurable f) : Measurable (spherePolar s c R f) := by
  have hI : Measurable (inversion c R) := by
    change Measurable (fun x : Space N => (R/dist x c)^2 • (x-c)+c)
    fun_prop
  have hk : Measurable (kelvin s c R f) :=
    (((measurable_const.div (measurable_id.dist measurable_const)).pow_const _).mul (hf.comp hI))
  exact Measurable.ite (measurableSet_le measurable_const (measurable_id.dist measurable_const))
    (hf.max hk) (hf.min hk)
end CriticalScale

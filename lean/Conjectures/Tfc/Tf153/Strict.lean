import Conjectures.Tfc.Tf153.Base
import Conjectures.Tfc.Tf153.Existence

open TF153Prior TF153Prior.TfcTf000 MeasureTheory Filter Topology

namespace Gap153
-- The stretch derivatives and balance identity are from Conjectures.Tfc.Tf031.Existence
-- by kamyururi (712124b5f), included via the local Existence module.
open Tf031Proof.Direct057

/-- Stationarity at equality in the sharp estimate, tested on arbitrary measurable sets. -/
private theorem sharp_stationary (h : Sharp) {u : Profile 3} (hu : IsGroundState A u)
    (he : J * (D u)^3 = (B u)^4) :
    (fun x => (B u)^3 * absPow (9/4) u x) =ᵐ[volume]
      (fun x => J * (D u)^2 * (potential A u x * absPow A.p u x)) := by
  have hc := hu.2.2.1
  have hi := hc.1.absPow_integrable_between adm (s := 9/4) (by norm_num) (by norm_num [A])
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => (hi.const_mul _).integrableOn)
    (fun _ _ _ => ((hc.outer_integrable adm).const_mul _).integrableOn) ?_
  intro S hS _
  rw [integral_const_mul, integral_const_mul]
  have hm : IsLocalMin (fun t => (B (stretch u S t))^4 - J * (D (stretch u S t))^3) 1 := by
    refine Eventually.of_forall fun t => ?_
    simp only [stretch_one, he, sub_self]
    exact sub_nonneg.mpr (h _ (stretch_adm hc.1 hS t))
  have hb := integral_stretch_deriv hS hi
  have hd := inter_stretch_deriv adm hc.1 hS
  have hz := hm.hasDerivAt_eq_zero ((hb.fun_pow 4).fun_sub ((hd.fun_pow 3).const_mul J))
  rw [stretch_one, show 2 * A.p = 3 by norm_num [A]] at hz
  unfold lebesgue at hz
  norm_num only [Nat.cast_ofNat, Nat.reduceSub] at hz
  unfold B D
  linear_combination hz / 9

/-- The power gap is 1/4, so the eighth power yields a lower bound in the mass integrand. -/
private theorem mass_lower_of_stationary {a b x y : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hy : 0 ≤ y) (he : b * x^((9:ℝ)/4) = a * (x^2 + y)) :
    a^8 ≤ b^8 * x^2 := by
  have h : a ≤ b * x^((1:ℝ)/4) := by
    apply le_of_mul_le_mul_right _ (pow_pos hx 2)
    calc
      a * x^2 ≤ a * (x^2 + y) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy) ha.le
      _ = b * x^((1:ℝ)/4) * x^2 := by
        rw [← he, show (9:ℝ)/4 = 1/4 + 2 by norm_num, Real.rpow_add hx, Real.rpow_two, mul_assoc]
  have h8 := pow_le_pow_left₀ ha.le h 8
  rwa [mul_pow, ← Real.rpow_mul_natCast hx.le, show (1:ℝ)/4 * ↑(8:ℕ) = 2 by norm_num,
    Real.rpow_two] at h8

theorem strict (h : Sharp) : Strict := by
  intro u hu hpos
  have hc := hu.2.2.1
  refine lt_of_le_of_ne (h u hc.1) ?_
  intro he
  have hd : 0 < D u := hc.interaction_pos adm
  have ha : 0 < J * (D u)^2 := by unfold J; positivity
  have hi : Integrable (fun _ : X => (J * (D u)^2)^8) volume := by
    refine (hc.1.massL2_integrable.const_mul (((B u)^3)^8)).mono' aestronglyMeasurable_const ?_
    filter_upwards [hpos, sharp_stationary h hu he, balance_ae adm hc hu.2.2.2] with x hx hs hb
    rw [← hb] at hs
    simp only [absPow, abs_of_pos hx, Real.rpow_two] at hs
    rw [Real.norm_eq_abs, abs_of_pos (pow_pos ha 8), abs_of_pos hx]
    exact mass_lower_of_stationary ha hx (Real.rpow_nonneg hx.le A.q) hs
  have hf := (integrable_const_iff_isFiniteMeasure (pow_pos ha 8).ne').mp hi
  exact (measure_lt_top (volume : Measure X) Set.univ).ne (measure_univ_of_isAddLeftInvariant _)

end Gap153

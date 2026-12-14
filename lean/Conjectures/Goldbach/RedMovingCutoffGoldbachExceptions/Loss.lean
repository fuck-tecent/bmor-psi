import Mathlib
import Conjectures.Goldbach.RedMovingCutoffGoldbachExceptions.Full
import Conjectures.Goldbach.MinorArcMovingPrefixCoefficientEnergy

open Finset Filter MeasureTheory ComplementPowerError

namespace Sesame7.Moving

theorem budget {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ X : ℕ in atTop, 4 * Real.sqrt X * (Real.log X)^2 ≤ γ * X / 2 := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually (gt_mem_nhds (show 0 < (γ/8)^2 by positivity)),
      eventually_ge_atTop 1] with X hX hx
  have pos : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  simp only [Function.comp_apply, one_mul, add_zero] at hX
  have hlog := (div_lt_iff₀ pos).mp hX
  have sq : (4 * Real.sqrt X * (Real.log X)^2)^2 ≤ (γ * X / 2)^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt pos.le]
    linarith only [mul_lt_mul_of_pos_left hlog pos]
  exact le_of_sq_le_sq sq (by positivity)

theorem loss {X t n : ℕ} (hx : 1 ≤ X) (ht : t ≤ X)
    (miss : ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n)
    {γ : ℝ} (small : 4 * Real.sqrt X * (Real.log X)^2 ≤ γ * X / 2)
    (big : γ * X ≤ (∫ x in unitI \ ArcEnergy.arcs X,
       (F (Icc 1 t) x)^2 * E (-(n:ℝ)*x)).re) :
    γ * X / 2 ≤ ‖∫ x in ArcEnergy.arcs X, (F (Icc 1 t) x)^2 * E (-(n:ℝ)*x)‖ := by
  have integ : IntegrableOn (fun x => (F (Icc 1 t) x)^2 * E (-(n:ℝ)*x)) unitI :=
    (((Fcont _).pow 2).mul (Econt.comp (by fun_prop))).integrableOn_Icc
  rw [setIntegral_sdiff (ArcEnergy.arcs_measurable X) integ (fun _ h => h.1),
    Complex.sub_re] at big
  have h := (full_small hx ht n miss).trans small
  generalize (∫ x in unitI, (F (Icc 1 t) x)^2 * E (-(n:ℝ)*x)) = A at h big
  generalize (∫ x in ArcEnergy.arcs X, (F (Icc 1 t) x)^2 * E (-(n:ℝ)*x)) = B at big ⊢
  linarith only [big,h,Complex.re_le_norm A,neg_le_abs B.re, Complex.abs_re_le_norm B]

end Sesame7.Moving

import Conjectures.Tfc.Tf081.Mellin
import Conjectures.Tfc.Tf081.NormBase

open MeasureTheory Real TfcTf000 TF082Q
open Tf086LocalProof.TF086compact (ampl ampl_sq polar3)
noncomputable section
/- Mellin transport as in Tf080, now for the index k * e^2. -/
namespace TF081

private lemma lift_scalar {k e t s x : ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0<e) (he' : e≤1/3) (ht : 0<t)
    (hx : 0≤x) (hb : 0<x → s+2/3*log x ≤ 1) :
    exp (k*e^2*s)*x^2 ≤ exp (k*e^2) * (|x|^(2-e)+|x|^(2+t*e)) := by
  have hk0 : 0 < k := by linarith
  have hk2 := mul_le_mul_of_nonneg_right hk' (sq_nonneg e)
  rcases hx.eq_or_lt with h|h
  · subst x
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    positivity
  have hm := mul_le_mul_of_nonneg_left (hb h) (mul_nonneg hk0.le (sq_nonneg e))
  rw [abs_of_pos h]
  have eq : x^2 = exp (log x*2) := by rw [mul_two,exp_add,exp_log h,sq]
  rw [eq,← exp_add]
  rcases le_total (log x) 0 with hl|hl
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (exp_pos _).le)
    rw [Real.rpow_def_of_pos h,← exp_add, exp_le_exp]
    have hp := mul_nonneg_of_nonpos_of_nonpos hl (show 2/3*k*e^2-e ≤ 0 by nlinarith)
    linarith only [hm,hp]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (exp_pos _).le)
    rw [Real.rpow_def_of_pos h,← exp_add, exp_le_exp]
    linarith only [hm,mul_nonneg hl (show 0 ≤ 2/3*k*e^2+t*e by positivity)]

lemma lift_sq (a s : ℝ) (F : ℝ → ℝ) :
    liftM a F s ^ 2 = exp (a*s) * (ampl F s)^2 := by
  rw [liftM,mul_pow,sq (exp _),← exp_add,add_halves]

lemma lift_mem {k e t : ℝ} {u : X → ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0<e) (he' : e≤1/3) (ht : 0<t)
    (hu : IsGroundState (params k e t) u) (F : ℝ → ℝ)
    (hf : ∀ᵐ x, normF k e t u x = F ‖x‖) (hm : Measurable F)
    (hF : ∀ s, 0 < F (exp s) → s+2/3*log (F (exp s)) ≤ 1) :
    MemLp (liftM (k*e^2) F) 2 volume := by
  have hnn : ∀ᵐ s, 0 ≤ F (exp s) := by
    apply Tf086Main.polar_ae (fun r => 0 ≤ F r)
    filter_upwards [hf] with x hx
    rw [← hx,normF,absPow]
    positivity
  obtain ⟨h1,h2,_⟩ := norm_moments hk hk' he (by linarith) ht hu
  have hh (p : ℝ) (hp : (∫ x, |normF k e t u x|^p) = 1) :
      Integrable (fun x : X => |F ‖x‖|^p) volume := by
    have hi : Integrable (fun x => |normF k e t u x|^p) volume := by
      by_contra h
      rw [integral_undef h] at hp
      exact zero_ne_one hp
    exact hi.congr (hf.mono fun x hx => by dsimp only; rw [hx])
  let B := fun r => |F r|^(2-e)+|F r|^(2+t*e)
  have hi := (polar3 B).2 ((hh _ h1).add (hh _ h2))
  have hme : Measurable (liftM (k*e^2) F) := by unfold liftM ampl; fun_prop
  apply (memLp_two_iff_integrable_sq hme.aestronglyMeasurable).mpr
  refine (hi.const_mul (exp (k*e^2))).mono' (hme.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hnn] with s hs
  rw [Real.norm_of_nonneg (sq_nonneg _),lift_sq,ampl_sq]
  have hh' := mul_le_mul_of_nonneg_left (lift_scalar hk hk' he he' ht hs (hF s))
    (show 0 ≤ 4*Real.pi * exp s ^ 3 by positivity)
  unfold B
  linarith only [hh']


lemma lift_nonzero {k e t : ℝ} {u v : X → ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0<e) (he' : e≤1/3) (ht : 0<t)
    (hu : IsGroundState (params k e t) u) (hv : IsGroundState (params k e t) v)
    (F G : ℝ → ℝ) (hf : ∀ᵐ x, normF k e t u x = F ‖x‖)
    (hg : ∀ᵐ x, normF k e t v x = G ‖x‖)
    (hne : ¬ normF k e t u =ᵐ[volume] normF k e t v) :
    ¬ liftM (k*e^2) (fun r => F r - G r) =ᵐ[volume] (fun _ => 0) := by
  intro hz
  have hI (w : X → ℝ) (hw : IsGroundState (params k e t) w) :
      Integrable (fun x => |normF k e t w x|^(2-e)) volume := by
    by_contra h
    have hh := (norm_moments hk hk' he (by linarith) ht hw).1
    rw [integral_undef h] at hh
    exact zero_ne_one hh
  let D := fun r => |(|F r|^(2-e) - |G r|^(2-e))|
  have hE : (fun x : X => |(|normF k e t u x|^(2-e) - |normF k e t v x|^(2-e))|) =ᵐ[volume]
      (fun x => D ‖x‖) := by
    filter_upwards [hf,hg] with x hx hy
    simp only [D,hx,hy]
  have hdi : Integrable (fun x : X => D ‖x‖) volume :=
    ((hI u hu).sub (hI v hv)).abs.congr hE
  have hdz : (∫ x : X, D ‖x‖) = 0 := by
    rw [(polar3 D).1]
    refine (integral_congr_ae (g:=fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [hz] with s hs
    have hfg : F (exp s) = G (exp s) := by
      simp only [liftM,ampl,mul_eq_zero,(exp_pos _).ne',false_or,
        (Real.sqrt_pos.mpr (show 0 < 4*Real.pi by positivity)).ne'] at hs
      exact sub_eq_zero.mp hs
    simp only [D,hfg,sub_self,abs_zero,mul_zero]
  have hi := (integral_eq_zero_iff_of_nonneg (fun x : X => show 0 ≤ D ‖x‖ from abs_nonneg _) hdi).mp hdz
  apply hne
  filter_upwards [hE,hi] with x hx hy
  have hp := sub_eq_zero.mp (abs_eq_zero.mp (hx.trans hy))
  have hp' := (Real.rpow_left_inj (abs_nonneg _) (abs_nonneg _)
    (show 2-e ≠ 0 by linarith)).mp hp
  unfold normF absPow at hp' ⊢
  rwa [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
       abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at hp'
end TF081

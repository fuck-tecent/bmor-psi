import Mathlib

/- Split the bilateral exponential Green kernel into two Volterra primitives. Differentiate each primitive separately, cancelling the moving endpoint terms in the first derivative. -/


open MeasureTheory Set Real
noncomputable section

namespace Green77

def L (F : ℝ → ℝ) (u : ℝ) := exp (-2*u) * ∫ t in Iic u, exp (2*t) * F t
def R (F : ℝ → ℝ) (u : ℝ) := exp (2*u) * ∫ t in Ioi u, exp (-2*t) * F t
def P (F : ℝ → ℝ) (u : ℝ) := ∫ t : ℝ, exp (-2*|t-u|) * F t

variable {F : ℝ → ℝ} {B : ℝ}

lemma l_int (hc : Continuous F) (hb : ∀ t, ‖F t‖ ≤ B) (u : ℝ) :
    IntegrableOn (fun t => exp (2*t) * F t) (Iic u) :=
  Integrable.mul_bdd (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ)<2) u)
    hc.aestronglyMeasurable (Filter.Eventually.of_forall hb)

lemma r_int (hc : Continuous F) (hb : ∀ t, ‖F t‖ ≤ B) (u : ℝ) :
    IntegrableOn (fun t => exp (-2*t) * F t) (Ioi u) :=
  Integrable.mul_bdd (integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ)<0) u)
    hc.aestronglyMeasurable (Filter.Eventually.of_forall hb)

lemma split (hc : Continuous F) (hb : ∀ t, ‖F t‖ ≤ B) (u : ℝ) :
    P F u = L F u + R F u := by
  let f := fun t : ℝ => exp (-2*|t-u|) * F t
  have hl : EqOn (fun t => exp (-2*u) * (exp (2*t) * F t)) f (Iic u) := by
    intro t ht
    dsimp only [f]
    rw [← mul_assoc, ← exp_add, abs_of_nonpos (sub_nonpos.mpr ht)]
    ring_nf
  have hr : EqOn (fun t => exp (2*u) * (exp (-2*t) * F t)) f (Ioi u) := by
    intro t ht
    dsimp only [f]
    rw [← mul_assoc, ← exp_add, abs_of_nonneg (sub_nonneg.mpr (le_of_lt ht))]
    ring_nf
  have il : IntegrableOn f (Iic u) := IntegrableOn.congr_fun
    (Integrable.const_mul (l_int hc hb u) _) hl measurableSet_Iic
  have ir : IntegrableOn f (Ioi u) := IntegrableOn.congr_fun
    (Integrable.const_mul (r_int hc hb u) _) hr measurableSet_Ioi
  change (∫ t, f t) = _
  rw [← intervalIntegral.integral_Iic_add_Ioi il ir,
    ← setIntegral_congr_fun measurableSet_Iic hl,
    ← setIntegral_congr_fun measurableSet_Ioi hr, integral_const_mul, integral_const_mul]
  rfl

lemma dL (hc : Continuous F) (hb : ∀ t, ‖F t‖ ≤ B) (u : ℝ) :
    HasDerivAt (L F) (-2*L F u + F u) u := by
  let g := fun t => exp (2*t) * F t
  have hg : Continuous g := by unfold g; fun_prop
  have h := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 u)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have h' : HasDerivAt (fun x => ∫ t in Iic x, g t) (g u) u := by
    have heq : (fun x => ∫ t in Iic x, g t) = fun x =>
        (∫ t in Iic (0:ℝ), g t) + ∫ t in (0:ℝ)..x, g t := by
      funext x
      exact sub_eq_iff_eq_add'.mp (intervalIntegral.integral_Iic_sub_Iic
        (l_int hc hb 0) (l_int hc hb x))
    rw [heq]
    exact h.const_add _
  have he := ((hasDerivAt_id' u).const_mul (-2:ℝ)).exp
  convert he.mul h' using 1
  · rfl
  unfold L g
  rw [← mul_assoc (exp (-2*u)) (exp (2*u)), ← exp_add, show -2*u+2*u = 0 by ring, exp_zero]
  ring

lemma dR (hc : Continuous F) (hb : ∀ t, ‖F t‖ ≤ B) (u : ℝ) :
    HasDerivAt (R F) (2*R F u - F u) u := by
  let g := fun t => exp (-2*t) * F t
  have hg : Continuous g := by unfold g; fun_prop
  have h := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 u)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have h' : HasDerivAt (fun x => ∫ t in Ioi x, g t) (-(g u)) u := by
    have heq : (fun x => ∫ t in Ioi x, g t) = fun x =>
        (∫ t in Ioi (0:ℝ), g t) - ∫ t in (0:ℝ)..x, g t := by
      funext x
      have h0 : IntegrableOn g (Ioi 0) := r_int hc hb 0
      have hx : IntegrableOn g (Ioi x) := r_int hc hb x
      rw [← intervalIntegral.integral_Ioi_sub_Ioi' h0 hx, sub_sub_cancel]
    rw [heq]
    exact h.const_sub _
  have he := ((hasDerivAt_id' u).const_mul (2:ℝ)).exp
  convert he.mul h' using 1
  · rfl
  unfold R g
  rw [mul_neg, ← mul_assoc (exp (2*u)) (exp (-2*u)), ← exp_add,
    show 2*u+ -2*u = 0 by ring, exp_zero]
  ring

end Green77

end

open MeasureTheory Set Real

namespace Green77

theorem main {F : ℝ → ℝ} {B : ℝ} (hc : Continuous F) (hp : ∀ t, 0 ≤ F t)
    (hb : ∀ t, ‖F t‖ ≤ B) :
    ContDiff ℝ 2 (P F) ∧ ∀ u : ℝ, deriv (deriv (P F)) u = 4*(P F u-F u) ∧
      |deriv (P F) u| ≤ 2*P F u := by
  have hP : ∀ u, HasDerivAt (P F) (2*R F u - 2*L F u) u := by
    intro u
    rw [show P F = fun x => L F x + R F x from funext (split hc hb)]
    convert (dL hc hb u).add (dR hc hb u) using 1
    ring
  have hd : deriv (P F) = fun u => 2*R F u - 2*L F u :=
    funext fun u => (hP u).deriv
  have hP' : ∀ u, HasDerivAt (deriv (P F)) (4*(P F u-F u)) u := by
    intro u
    rw [hd, split hc hb u]
    convert ((dR hc hb u).const_mul 2).sub ((dL hc hb u).const_mul 2) using 1
    ring
  constructor
  · have hf : Differentiable ℝ (P F) := fun u => (hP u).differentiableAt
    refine (contDiff_succ_iff_deriv (n := 1)).mpr ⟨hf, fun h => by simp at h, ?_⟩
    refine contDiff_one_iff_deriv.mpr ⟨fun u => (hP' u).differentiableAt, ?_⟩
    rw [show deriv (deriv (P F)) = fun u => 4*(P F u-F u) from funext fun u => (hP' u).deriv]
    exact continuous_const.mul (hf.continuous.sub hc)
  · intro u
    refine ⟨(hP' u).deriv, ?_⟩
    have l : 0 ≤ L F u := mul_nonneg (exp_pos _).le
      (integral_nonneg fun t => mul_nonneg (exp_pos _).le (hp t))
    have r : 0 ≤ R F u := mul_nonneg (exp_pos _).le
      (integral_nonneg fun t => mul_nonneg (exp_pos _).le (hp t))
    rw [hd, split hc hb u]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem trig (n : ℕ) (a : Fin n → ℂ) (γ : Fin n → ℝ) :
    let F := fun t : ℝ => ‖∑ j, a j * Complex.exp (Complex.I*((γ j*t:ℝ):ℂ))‖^2
    ContDiff ℝ 2 (P F) ∧ ∀ u : ℝ, deriv (deriv (P F)) u = 4*(P F u-F u) ∧
      |deriv (P F) u| ≤ 2*P F u := by
  intro F
  refine main (B := (∑ j, ‖a j‖)^2) (by unfold F; fun_prop) (fun t => sq_nonneg _) ?_
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F t from sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  simp [Complex.norm_exp]

end Green77

theorem Conjectures.TriangleLogSaving.Am77 : open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

∀ (n : ℕ) (a : Fin n → ℂ) (γ : Fin n → ℝ),
 let F := fun t : ℝ => ‖∑ j, a j * e (γ j*t)‖^2
 let P := fun u : ℝ => ∫ t : ℝ, Real.exp (-2*|t-u|)*F t
 ContDiff ℝ 2 P ∧ ∀ u : ℝ, deriv (deriv P) u = 4*(P u-F u) ∧
 |deriv P u| ≤ 2*P u := by
  intro e n a γ
  exact Green77.trig n a γ

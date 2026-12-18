import Mathlib
import Conjectures.Goldbach.ZetaZeroCountExplicit



namespace AM23
open MeasureTheory

lemma solve (f D : ℝ → ℂ) (hf : ∀ x, HasDerivAt f (f x * D x) x) (hc : Continuous D)
    (u h : ℝ) : f (u+h) = f u * Complex.exp (∫ x in u..u+h, D x) := by
  let I := fun t : ℝ => ∫ x in u..t, D x
  let g := fun t => f t * Complex.exp (-I t)
  have hi (x : ℝ) : HasDerivAt I (D x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable u x)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hg (x : ℝ) : HasDerivAt g 0 x := by
    convert (hf x).mul (hi x).neg.cexp using 1
    ring
  have he := is_const_of_deriv_eq_zero
    (fun x => (hg x).differentiableAt) (fun x => (hg x).deriv) (u+h) u
  have h0 : I u = 0 := by simp [I]
  unfold g at he
  rw [h0,neg_zero,Complex.exp_zero,mul_one,Complex.exp_neg,← div_eq_mul_inv] at he
  exact (div_eq_iff (Complex.exp_ne_zero _)).mp he

lemma remainder (D : ℝ → ℂ) (hc : Continuous D) (u h : ℝ) (_hu : 10 ≤ u)
    (_hh : |h| ≤ 1/10) (hD : ∀ x : ℝ, |x-u| ≤ |h| → ‖D x-D u‖ ≤ |h| * (8/u)) :
    ‖(∫ x in u..u+h, D x) - (h:ℂ)*D u‖ ≤ 8*h^2/u := by
  have he : (∫ _ in u..u+h, D u) = (h:ℂ)*D u := by
    rw [intervalIntegral.integral_const,add_sub_cancel_left,Complex.real_smul]
  rw [← he, ← intervalIntegral.integral_sub (hc.intervalIntegrable u (u+h)) intervalIntegrable_const]
  have hb : ∀ x ∈ Set.uIoc u (u+h), ‖D x-D u‖ ≤ |h| * (8/u) := by
    intro x hx
    apply hD
    rw [abs_le]
    rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hx) with h' | h' <;>
      constructor <;> linarith [le_abs_self h,neg_le_abs h,abs_nonneg h]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun x => D x-D u) hb).trans_eq ?_
  rw [add_sub_cancel_left,mul_right_comm,← sq,sq_abs]
  ring

end AM23


namespace AM23
noncomputable section

lemma exp_smallre {z : ℂ} (hz : z.re ≤ 2) : ‖Complex.exp z‖ ≤ 9 := by
  rw [Complex.norm_exp]
  apply (Real.exp_le_exp.mpr hz).trans
  rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
  have h : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  exact (mul_self_le_mul_self (Real.exp_pos 1).le h).trans (by norm_num)

lemma exp_quad {z : ℂ} (hz : z.re ≤ 2) :
    ‖Complex.exp z - (1+z+z^2/2)‖ ≤ 20*‖z‖^3 := by
  rcases le_total ‖z‖ 1 with h|h
  · have hb := Complex.exp_bound h (by decide : 0 < 3)
    norm_num [Finset.sum_range_succ,Nat.factorial] at hb
    linarith only [hb, show (0:ℝ) ≤ ‖z‖^3 by positivity]
  have hh : ‖z‖ ≤ ‖z‖^2 := le_self_pow₀ h (by decide)
  have h3 : ‖z‖^2 ≤ ‖z‖^3 := pow_le_pow_right₀ h (by decide)
  calc
    _ ≤ ‖Complex.exp z‖ + ‖1+z+z^2/2‖ := norm_sub_le _ _
    _ ≤ 9 + ((‖(1:ℂ)‖+‖z‖)+‖z^2/2‖) := add_le_add (exp_smallre hz)
      ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
    _ ≤ _ := by
      rw [norm_one,norm_div,norm_pow,Complex.norm_ofNat]
      linarith

lemma taylor : ∃ C : ℝ, 0 < C ∧ ∀ z e : ℂ, z.re ≤ 2 → ‖e‖ ≤ 1 →
    ‖Complex.exp (z+e) - (1+z+z^2/2)‖ ≤ C*(‖e‖+‖z‖^3) := by
  refine ⟨20,by norm_num,?_⟩
  intro z e hz he
  have he' : ‖Complex.exp (z+e) - Complex.exp z‖ ≤ 9 * (2 * ‖e‖) := by
    rw [Complex.exp_add, ←mul_sub_one,norm_mul]
    exact mul_le_mul (exp_smallre hz) (Complex.norm_exp_sub_one_le he) (norm_nonneg _) (by norm_num)
  calc
    _ ≤ ‖Complex.exp (z+e) - Complex.exp z‖ + ‖Complex.exp z - (1+z+z^2/2)‖ :=
      by
        rw [show Complex.exp (z+e) - (1+z+z^2/2) =
          (Complex.exp (z+e) - Complex.exp z) + (Complex.exp z - (1+z+z^2/2)) by abel]
        exact norm_add_le _ _
    _ ≤ _ := by linarith [norm_nonneg e,exp_quad hz]

end
end AM23



namespace AM23
noncomputable section

def F (t x : ℝ) : ℂ := Complex.exp ((-Real.pi*x/2:ℝ) + Complex.I*t*x) /
    Complex.Gamma (2+Complex.I*x)
def D (t x : ℝ) : ℂ := (-(Real.pi:ℂ)/2+Complex.I*t) - Complex.digamma (2+Complex.I*x)*Complex.I

lemma gamma_posRe (x : ℝ) : 0 < (2+Complex.I*x).re := by simp

lemma f_nz (t x : ℝ) : F t x ≠ 0 :=
  div_ne_zero (Complex.exp_ne_zero _) (Complex.Gamma_ne_zero_of_re_pos (gamma_posRe x))


lemma e_deriv (t x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp ((-Real.pi*y/2:ℝ) + Complex.I*t*y))
      (Complex.exp ((-Real.pi*x/2:ℝ) + Complex.I*t*x) * (-(Real.pi:ℂ)/2+Complex.I*t)) x := by
  have hx : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  have h1 : HasDerivAt (fun y : ℝ => ((-Real.pi*y/2:ℝ):ℂ)) (-(Real.pi:ℂ)/2) x := by
    simpa using (((hasDerivAt_id' x).const_mul (-Real.pi)).div_const 2).ofReal_comp
  have h2 : HasDerivAt (fun y : ℝ => Complex.I*t*y) (Complex.I*t) x := by
    simpa only [mul_one] using hx.const_mul (Complex.I*t)
  exact (h1.add h2).cexp

lemma ga_deriv (x : ℝ) : HasDerivAt (fun y : ℝ => Complex.Gamma (2+Complex.I*y))
      (deriv Complex.Gamma (2+Complex.I*x)*Complex.I) x := by
  have hx : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  have hv : HasDerivAt (fun y : ℝ => 2+Complex.I*y) Complex.I x := by
    simpa only [mul_one] using (hx.const_mul Complex.I).const_add 2
  have hd : DifferentiableAt ℂ Complex.Gamma (2+Complex.I*x) := by
    apply Complex.differentiableAt_Gamma
    intro n he
    have hh := gamma_posRe x
    rw [he] at hh
    simp at hh
    exact (not_lt.mpr (Nat.cast_nonneg _)) hh
  exact HasDerivAt.comp_of_eq x hd.hasDerivAt hv rfl

lemma deriv_ratio (a b c d : ℂ) (hn : c ≠ 0) :
    (a*b*c-a*d*Complex.I)/c^2 = (a/c)*(b-d/c*Complex.I) := by
  field_simp

lemma f_deriv (t x : ℝ) : HasDerivAt (F t) (F t x * D t x) x := by
  have hn := Complex.Gamma_ne_zero_of_re_pos (gamma_posRe x)
  have h := (e_deriv t x).div (ga_deriv x) hn
  unfold F D
  rw [Complex.digamma_def,logDeriv_apply]
  simp only [←mul_assoc] at h
  rw [deriv_ratio _ _ _ _ hn] at h
  exact h

end
end AM23


noncomputable section
namespace AM23
open Conjectures.Goldbach.ZetaZeroCountExplicitAux
open TernaryGoldbach.RSBounds

private def z (u : ℝ) := (2:ℂ)+Complex.I*u

private lemma z_re (u : ℝ) : (z u).re = 2 := by simp [z]

private lemma z_im (u : ℝ) : (z u).im = u := by simp [z]

private lemma z_pos (u : ℝ) : 0 < (z u).re := by rw [z_re]; norm_num

private lemma psi_d (x : ℝ) : HasDerivAt (fun t : ℝ => Complex.digamma (z t))
    (deriv Complex.digamma (z x)*Complex.I) x := by
  have hdz : HasDerivAt z Complex.I x := by
    unfold z
    simpa only [Complex.ofReal_one,mul_one] using
      (((hasDerivAt_id' x).ofReal_comp.const_mul Complex.I).const_add (2:ℂ))
  exact (BacklundGammaPhase.differentiableAt_digamma (z_pos x)).hasDerivAt.comp x hdz

-- Holomorphicity transfers the horizontal digamma bound to the vertical derivative.
private lemma psi_d_bound (x : ℝ) (hx : 2 ≤ x) :
    ‖deriv Complex.digamma (z x)‖ ≤ 4/x := by
  have hx0 : 0 < x := by linarith
  have h : HasDerivAt (fun r : ℝ => Complex.digamma (z x+r))
      (deriv Complex.digamma (z x)) 0 := by
    have h' := (BacklundGammaPhase.differentiableAt_digamma (z_pos x)).hasDerivAt
    have hg : HasDerivAt (fun r : ℝ => z x+r) 1 0 := by
      simpa only [Complex.ofReal_one] using ((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_add (z x))
    have hj : HasDerivAt Complex.digamma (deriv Complex.digamma (z x))
        ((fun r : ℝ => z x+r) 0) := by simpa using h'
    simpa only [Function.comp_def,mul_one] using hj.comp (0:ℝ) hg
  apply h.le_of_lip' (by positivity)
  filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with r hr
  have hr' : 0 < (z x+(r:ℂ)).re := by rw [Complex.add_re,z_re,Complex.ofReal_re];linarith
  have hi : (z x+(r:ℂ)).im = (z x).im := by simp
  have he := CH2Section81.norm_digamma_sub_le hr' (z_pos x) hi (by rw [hi,z_im];exact hx)
  simpa only [Complex.ofReal_zero,add_zero,sub_zero,hi,z_im,add_sub_cancel_left,
    Complex.norm_real,mul_comm] using he

private lemma psi_diff (u h x : ℝ) (hu : 10 ≤ u) (hh : |h| ≤ 1/10)
    (hx : |x-u| ≤ |h|) :
    ‖Complex.digamma (z x)-Complex.digamma (z u)‖ ≤ |h| * (8/u) := by
  have hu0 : 0 < u := by linarith
  have hb (r : ℝ) (hr : r ∈ Set.Ici (u/2)) :
      ‖deriv Complex.digamma (z r)*Complex.I‖ ≤ 8/u := by
    change u/2 ≤ r at hr
    have hr' : 2 ≤ r := by linarith
    rw [norm_mul,Complex.norm_I,mul_one]
    exact (psi_d_bound r hr').trans ((div_le_div_iff₀ (by linarith) hu0).mpr (by linarith))
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (psi_d t).hasDerivWithinAt) hb (convex_Ici _) (x:=u) (y:=x)
    (show u/2 ≤ u by linarith) (show u/2 ≤ x by linarith [(abs_le.mp hx).1])
  rw [Real.norm_eq_abs,mul_comm] at he
  exact he.trans (mul_le_mul_of_nonneg_right hx (by positivity))

private lemma psi_est (u : ℝ) (hu : 10 ≤ u) :
    ‖Complex.digamma (z u)‖ ≤ Real.log u + 6 ∧ |(Complex.digamma (z u)).im| ≤ 5 := by
  have hu0 : 0 < u := by linarith
  have hz : u ≤ ‖z u‖ := by
    simpa only [z_im,abs_of_pos hu0] using Complex.abs_im_le_norm (z u)
  have hz' : ‖z u‖ ≤ 2*u := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [z_re,z_im,abs_of_pos hu0,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have hs := BacklundZeta23.StirlingVert.digamma_stirling (z_pos u)
    (by rw [z_im,abs_of_pos hu0];linarith)
  rw [z_im] at hs
  have hf : ‖(1/2:ℂ)/z u‖ ≤ 1/2 := by
    rw [norm_div,norm_div,norm_one,Complex.norm_two]
    exact div_le_self (by norm_num) (by linarith)
  have ha : 3/u^2 ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hd : ‖Complex.digamma (z u)-Complex.log (z u)‖ ≤ 1 := by
    have ht := norm_sub_le (Complex.digamma (z u)-Complex.log (z u)+(1/2:ℂ)/z u)
      ((1/2:ℂ)/z u)
    rw [add_sub_cancel_right] at ht
    linarith
  have hli : |(Complex.log (z u)).im| ≤ 4 := by
    rw [Complex.log_im]
    exact (Complex.abs_arg_le_pi _).trans Real.pi_lt_four.le
  have hlr : |(Complex.log (z u)).re| ≤ Real.log u+1 := by
    rw [Complex.log_re,abs_of_nonneg (Real.log_nonneg (by linarith))]
    refine (Real.log_le_log (by linarith) hz').trans ?_
    rw [Real.log_mul (by norm_num) hu0.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  constructor
  · have ht := norm_add_le (Complex.digamma (z u)-Complex.log (z u)) (Complex.log (z u))
    rw [sub_add_cancel] at ht
    linarith [Complex.norm_le_abs_re_add_abs_im (Complex.log (z u))]
  · have ht := (Complex.abs_im_le_norm _).trans hd
    rw [Complex.sub_im,abs_le] at ht
    rw [abs_le] at hli ⊢
    constructor <;> linarith

private lemma D_cont (t : ℝ) : Continuous (D t) := by
  have hd : Continuous (fun x : ℝ => Complex.digamma (z x)) :=
    continuous_iff_continuousAt.mpr (fun x => (psi_d x).continuousAt)
  exact continuous_const.sub (hd.mul continuous_const)

private lemma D_est (u t : ℝ) (hu : 10 ≤ u) :
    ‖D t u‖ ≤ 20*(1+|t|+Real.log u) ∧ |(D t u).re| ≤ 20 := by
  obtain ⟨hp,hi⟩ := psi_est u hu
  change ‖(-(Real.pi:ℂ)/2+Complex.I*t)-Complex.digamma (z u)*Complex.I‖ ≤ _ ∧
      |((-(Real.pi:ℂ)/2+Complex.I*t)-Complex.digamma (z u)*Complex.I).re| ≤ _
  constructor
  · refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    rw [norm_div,norm_neg,Complex.norm_real,Complex.norm_two,norm_mul,norm_mul,
      Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    linarith [Real.pi_lt_four,Real.log_nonneg (show 1 ≤ u by linarith),abs_nonneg t]
  · simp only [Complex.sub_re,Complex.add_re,Complex.div_ofNat_re,Complex.neg_re,
      Complex.ofReal_re,Complex.I_mul_re,Complex.ofReal_im,Complex.mul_I_re]
    rw [abs_le] at hi ⊢
    constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_four]

private lemma D_diff (t u h : ℝ) (hu : 10 ≤ u) (hh : |h| ≤ 1/10)
    (x : ℝ) (hx : |x-u| ≤ |h|) : ‖D t x-D t u‖ ≤ |h| * (8/u) := by
  unfold D
  rw [sub_sub_sub_cancel_left,← sub_mul,norm_mul,Complex.norm_I,mul_one,norm_sub_rev]
  exact psi_diff u h x hu hh hx

end AM23
end

open AM23

theorem Conjectures.TriangleLogSaving.Am23 : (open MeasureTheory in
open scoped Classical in
let f := fun (t u : ℝ) =>
  Complex.exp ((-Real.pi*u/2:ℝ) + Complex.I*t*u) /
    Complex.Gamma (2+Complex.I*u)
∃ C : ℝ, 0 < C ∧ ∀ u t h : ℝ, 10 ≤ u → |h| ≤ 1/10 →
let D := deriv (f t) u / f t u
f t u ≠ 0 ∧ DifferentiableAt ℝ (f t) u ∧
‖f t (u+h) - f t u * (1 + (h:ℂ)*D + ((h:ℂ)*D)^2/2)‖ ≤
 C * ‖f t u‖ * (h^2/u + |h|^3*(1+|t|+Real.log u)^3)) := by
  intro f
  obtain ⟨C,hC,hc⟩ := taylor
  refine ⟨C*8000,by positivity,?_⟩
  intro u t h hu hh d
  have hu0 : 0 < u := by linarith
  have hn := f_nz t u
  have hd := f_deriv t u
  refine ⟨hn,hd.differentiableAt,?_⟩
  have hde : d = D t u := by
    change deriv (F t) u / F t u = _
    rw [hd.deriv,mul_div_cancel_left₀ _ hn]
  rw [hde]
  let w := (h:ℂ)*D t u
  let r := (∫ x in u..u+h, D t x) - w
  let A := 1+|t|+Real.log u
  have hA : 0 ≤ A := by
    unfold A
    have := Real.log_nonneg (show 1 ≤ u by linarith)
    positivity
  obtain ⟨hdn,hdr⟩ := D_est u t hu
  have hr : ‖r‖ ≤ 8*h^2/u := remainder (D t) (D_cont t) u h hu hh (D_diff t u h hu hh)
  have hr1 : ‖r‖ ≤ 1 := by
    apply hr.trans
    rw [div_le_iff₀ hu0]
    nlinarith [(abs_le.mp hh).1,(abs_le.mp hh).2]
  have hw : w.re ≤ 2 := by
    have he : w.re = h*(D t u).re := by simp [w,Complex.mul_re]
    rw [he]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul hh hdr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hwp : ‖w‖^3 ≤ 8000*(|h|^3*A^3) := by
    have hb : ‖w‖ ≤ |h| * (20*A) := by
      rw [show w = (h:ℂ)*D t u from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hdn (abs_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 3).trans_eq (by ring)
  have hbound := hc w r hw hr1
  rw [show w+r = (∫ x in u..u+h, D t x) by unfold r; abel] at hbound
  have hsmall : ‖r‖+‖w‖^3 ≤ 8000*(h^2/u + |h|^3*A^3) := by
    rw [mul_div_assoc] at hr
    linarith only [hwp,hr,show 0 ≤ h^2/u by positivity]
  change ‖F t (u+h)-F t u*(1+w+w^2/2)‖ ≤ C*8000*‖F t u‖*(h^2/u+|h|^3*A^3)
  rw [solve (F t) (D t) (f_deriv t) (D_cont t) u h,← mul_sub,norm_mul]
  refine (mul_le_mul_of_nonneg_left (hbound.trans (mul_le_mul_of_nonneg_left hsmall hC.le))
    (norm_nonneg _)).trans_eq ?_
  ring


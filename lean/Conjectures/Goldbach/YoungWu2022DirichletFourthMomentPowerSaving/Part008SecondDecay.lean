import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part001SymmetricContour
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual
import Mathlib.NumberTheory.LSeries.Nonvanishing

-- SecondDecay
section
open Complex MeasureTheory
namespace YoungWu

noncomputable def hurwitzSecondNumerator (κ : ℕ) (y : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (z^2)*(Gammaℝ (1/2+z+κ)/Gammaℝ (1/2+(κ:ℂ)))^2*(y:ℂ)^(-z)

noncomputable def hurwitzSecondIntegrand (κ : ℕ) (y : ℝ) (z : ℂ) : ℂ :=
  hurwitzSecondNumerator κ y z/z

lemma hurwitzSecondNumerator_analytic {κ : ℕ} {y : ℝ} (hy : 0 < y) {z : ℂ} (hz : -(1/2)<z.re) :
    AnalyticAt ℂ (hurwitzSecondNumerator κ y) z := by
  have hpos : 0 < (1/2+z+(κ:ℂ)).re := by simp; have := Nat.cast_nonneg (α := ℝ) κ; linarith
  let u (w : ℂ) := 1/2+w+(κ:ℂ)
  have hG : AnalyticAt ℂ Gammaℝ (u z) := by
    simpa only [Pi.inv_def,inv_inv] using (differentiable_Gammaℝ_inv.analyticAt (1/2+z+(κ:ℂ))).inv
      (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hpos))
  have hf : AnalyticAt ℂ u z := by dsimp [u]; fun_prop
  have hD := ((hG.comp hf).div (analyticAt_const (v := Gammaℝ (1/2+(κ:ℂ))))
    (Gammaℝ_ne_zero_of_re_pos (by simp; positivity))).pow 2
  have hpow : AnalyticAt ℂ (fun w : ℂ => (y:ℂ)^(-w)) z := by
    simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')]
    fun_prop
  exact ((show AnalyticAt ℂ (fun w : ℂ => Complex.exp (w^2)) z by fun_prop).mul hD).mul hpow

theorem hurwitz_second_strip_bound (κ : ℕ) {a b δ : ℝ} (ha : -(1/2)<a) (hab : a ≤ b) (hδ : 0<δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {y : ℝ}, 0 < y → ∀ x t : ℝ, a ≤ x → x ≤ b → δ ≤ ‖vertical x t‖ →
      ‖hurwitzSecondIntegrand κ y (vertical x t)‖ ≤ C*y^(-x)*Real.exp (-t^2) := by
  obtain ⟨G,hG,hΓ⟩ := gammaR_strip_bound (a := 1/2+a+(κ:ℝ)) (b := 1/2+b+(κ:ℝ))
    (by have := Nat.cast_nonneg (α := ℝ) κ; linarith) (by linarith)
  let H := (G/‖Gammaℝ (1/2+(κ:ℂ))‖)^2
  let M := a^2+b^2
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  refine ⟨Real.exp M*H/δ,by positivity,fun {y} hy x t hx₁ hx₂ hz => ?_⟩
  let z := vertical x t
  have h1 : ‖Complex.exp (z^2)‖ ≤ Real.exp M*Real.exp (-t^2) := by
    rw [norm_exp,← Real.exp_add,show (z^2).re=x^2-t^2 by simp [z,pow_two]]
    apply Real.exp_le_exp.mpr; dsimp only [M]
    by_cases h : 0≤x
    · nlinarith [sq_nonneg a,mul_nonneg (sub_nonneg.mpr hx₂) (show 0≤b+x by linarith)]
    · nlinarith [sq_nonneg b,mul_nonneg (sub_nonneg.mpr hx₁) (show 0≤-(x+a) by linarith)]
  have h2 : (‖Gammaℝ (1/2+z+(κ:ℂ))‖/‖Gammaℝ (1/2+(κ:ℂ))‖)^2 ≤ H := by
    dsimp only [H]; gcongr
    exact hΓ _ (by simp [z]; linarith) (by simp [z]; linarith)
  have he : ‖(y:ℂ)^(-z)‖ = y^(-z).re := Complex.norm_cpow_eq_rpow_re_of_pos hy (-z)
  change ‖hurwitzSecondIntegrand κ _ z‖ ≤ _
  rw [hurwitzSecondIntegrand,hurwitzSecondNumerator,norm_div,norm_mul,norm_mul,norm_pow,norm_div,he,neg_re,show z.re=x from vertical_re ..]
  calc
    _ ≤ ((Real.exp M*Real.exp (-t^2))*H*y^(-x))/δ := by gcongr
    _ = _ := by ring

lemma hurwitz_second_line_integrable (κ : ℕ) {y x : ℝ} (hy : 0<y) (hx : -(1/2)<x) (hn : x ≠ 0) :
    Integrable (fun t : ℝ => hurwitzSecondIntegrand κ y (vertical x t)) := by
  obtain ⟨C,hC,hb⟩ := hurwitz_second_strip_bound κ hx le_rfl (abs_pos.mpr hn)
  have hc : Continuous (fun t : ℝ => hurwitzSecondIntegrand κ y (vertical x t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hz : vertical x t ≠ 0 := fun e => hn (by simpa using congrArg Complex.re e)
    have hv : Continuous (vertical x) := by unfold vertical; fun_prop
    exact ((hurwitzSecondNumerator_analytic (κ := κ) hy (z := vertical x t) (by simpa using hx)).continuousAt.div
      continuousAt_id hz).comp hv.continuousAt
  have hi : Integrable (fun t : ℝ => C*y^(-x)*Real.exp (-t^2)) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul (C*y^(-x))
  exact hi.mono' hc.aestronglyMeasurable (.of_forall fun t => hb hy x t le_rfl le_rfl
    (by simpa using abs_re_le_norm (vertical x t)))

lemma hurwitz_second_on_line (κ : ℕ) (y t : ℝ) :
    hurwitzSecondGammaKernel κ t*(y:ℂ)^(-line t) = hurwitzSecondIntegrand κ y (vertical 1 t) := by
  simp only [hurwitzSecondGammaKernel,hurwitzSecondNumerator,hurwitzSecondIntegrand,argLine,line,vertical,Complex.ofReal_one]
  ring

theorem hurwitz_second_weight_decay (κ : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {y : ℝ}, 1 ≤ y → ‖hurwitzSecondWeight κ y‖ ≤ K*y^(-A) := by
  obtain ⟨C,hC,hb⟩ := hurwitz_second_strip_bound κ (by norm_num : -(1/2:ℝ)<1) hA (by norm_num : (0:ℝ)<1)
  let G := ∫ t : ℝ, Real.exp (-t^2)
  let k := ‖(2*(Real.pi:ℂ))⁻¹‖
  have hk : 0 ≤ k := norm_nonneg _
  have hG : 0 ≤ G := integral_nonneg (fun t => (Real.exp_pos _).le)
  refine ⟨k*C*G,by positivity,fun {y} hy => ?_⟩
  have hy₀ : 0<y := by linarith
  have shift := mellin_regular_shift hA (hurwitzSecondIntegrand κ y) (by
    intro z hz _
    exact (hurwitzSecondNumerator_analytic hy₀ (by linarith)).div analyticAt_id (fun e => by simp [e] at hz; linarith))
    (hurwitz_second_line_integrable κ hy₀ (by norm_num) one_ne_zero)
    (hurwitz_second_line_integrable κ hy₀ (by linarith) (by linarith)) C (by
      intro x t hx hx' ht
      have he := hb hy₀ x t hx hx' (ht.trans (by simpa using abs_im_le_norm (vertical x t)))
      have hp := Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith : -x ≤ 0)
      have hd : Real.exp (-t^2) ≤ Real.exp (-(1/2)*t^2) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
      calc
        _ ≤ C*y^(-x)*Real.exp (-t^2) := he
        _ ≤ C*1*Real.exp (-(1/2)*t^2) := by gcongr
        _ = _ := by ring)
  have hI : Integrable (fun t : ℝ => Real.exp (-t^2)) := by simpa using integrable_exp_neg_mul_sq (b := 1) zero_lt_one
  have h := norm_integral_le_of_norm_le (hI.const_mul (C*y^(-A))) (.of_forall fun t =>
    hb hy₀ A t hA le_rfl (hA.trans (by simpa using re_le_norm (vertical A t))))
  rw [integral_const_mul] at h
  unfold hurwitzSecondWeight
  simp_rw [hurwitz_second_on_line]; rw [← shift,norm_mul]
  exact (mul_le_mul_of_nonneg_left h hk).trans_eq (by dsimp only [k,G]; ring)

end YoungWu
end

-- SecondWeightCenter
section
open Complex MeasureTheory
namespace YoungWu

theorem hurwitz_second_weight_shift (κ : ℕ) {y δ : ℝ} (hy : 0<y) (hd : 0<δ) (dl : δ<1/2) :
    hurwitzSecondWeight κ y-1=(2*(Real.pi:ℂ))⁻¹*
      ∫ t : ℝ,hurwitzSecondIntegrand κ y (vertical (-δ) t) := by
  let A := hurwitzSecondNumerator κ y
  have left : -(1/2:ℝ)< -δ := by linarith
  have band : -δ≤(1:ℝ) := by linarith
  obtain ⟨C,c0,est⟩ := hurwitz_second_strip_bound κ left band (by norm_num : (0:ℝ)<1)
  let B := max (y^δ) (y^(-(1:ℝ)))
  have bound {x : ℝ} (xl : -δ≤x) (xu : x≤1) : y^(-x)≤B := by
    by_cases h : 1≤y
    · exact (Real.rpow_le_rpow_of_exponent_le h (by linarith : -x≤δ)).trans (le_max_left ..)
    · exact (Real.rpow_le_rpow_of_exponent_ge hy (le_of_not_ge h) (by linarith : -(1:ℝ)≤ -x)).trans (le_max_right ..)
  have int (x : ℝ) (xs : -(1/2)<x) (xn : x≠0) :
      Integrable (fun t : ℝ => A (vertical x t)/(vertical x t)^(0+1)) := by
    simpa only [Nat.zero_add,pow_one,A,hurwitzSecondIntegrand] using hurwitz_second_line_integrable κ hy xs xn
  have s := mellin_strip_shift_decay (a:= -δ) (b:=1) (by linarith) (by norm_num) 0 A
    (fun z hz _ => hurwitzSecondNumerator_analytic hy (left.trans_le hz))
    (int _ left (neg_ne_zero.mpr hd.ne')) (int 1 (by norm_num) one_ne_zero) 1 (by norm_num) (C*B) (by
      intro x t hx hx' ht
      have b := est hy x t hx hx' (ht.trans (by simpa using abs_im_le_norm (vertical x t)))
      simp only [Nat.zero_add,pow_one,neg_one_mul]
      apply b.trans
      gcongr
      exact bound hx hx')
  have gamma : Gammaℝ (1/2+(κ:ℂ))≠0 := Gammaℝ_ne_zero_of_re_pos (by simp;positivity)
  have az : A 0=1 := by simp only [A,hurwitzSecondNumerator,zero_pow (by decide : 2≠0),Complex.exp_zero,add_zero,div_self gamma,one_pow,one_mul,neg_zero,Complex.cpow_zero]
  simp only [Nat.zero_add,pow_one,Nat.factorial_zero,Nat.cast_one,div_one,iteratedDeriv_zero,az,mul_one] at s
  unfold hurwitzSecondWeight
  simp_rw [hurwitz_second_on_line]
  change (2*(Real.pi:ℂ))⁻¹ * (∫ t : ℝ,A (vertical 1 t)/(vertical 1 t))-1=_
  rw [s]
  have pn : (2*(Real.pi:ℂ))≠0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [mul_add,inv_mul_cancel₀ pn]
  change 1+_ - 1=_
  rw [add_sub_cancel_left]
  rfl

theorem hurwitz_second_weight_center (κ : ℕ) {δ : ℝ} (hd : 0<δ) (dl : δ<1/2) :
    ∃ C : ℝ,0≤C ∧ ∀ {y : ℝ},0<y → ‖hurwitzSecondWeight κ y-1‖≤C*y^δ := by
  have left : -(1/2:ℝ)< -δ := by linarith
  obtain ⟨C,c0,est⟩ := hurwitz_second_strip_bound κ left le_rfl hd
  let G := ∫ t : ℝ,Real.exp (-t^2)
  have g0 : 0≤G := integral_nonneg (fun t => (Real.exp_pos _).le)
  let k := ‖(2*(Real.pi:ℂ))⁻¹‖
  have k0 : 0≤k := norm_nonneg _
  refine ⟨k*C*G,by positivity,fun {y} hy => ?_⟩
  have hi : Integrable (fun t : ℝ => Real.exp (-t^2)) := by simpa using integrable_exp_neg_mul_sq (b:=1) zero_lt_one
  have b := norm_integral_le_of_norm_le (hi.const_mul (C*y^δ)) (.of_forall fun t => by
    have z : δ≤‖vertical (-δ) t‖ := by simpa only [vertical_re,abs_neg,abs_of_pos hd] using abs_re_le_norm (vertical (-δ) t)
    simpa only [neg_neg] using est hy (-δ) t le_rfl le_rfl z)
  rw [integral_const_mul] at b
  rw [hurwitz_second_weight_shift κ hy hd dl,norm_mul]
  exact (mul_le_mul_of_nonneg_left b k0).trans_eq (by dsimp only [k,G];ring)

theorem hurwitz_second_weight_bounded (κ : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ {y : ℝ},0<y → ‖hurwitzSecondWeight κ y‖≤C := by
  obtain ⟨C,c0,c⟩ := hurwitz_second_weight_center κ (by norm_num : (0:ℝ)<1/4) (by norm_num)
  obtain ⟨D,d0,d⟩ := hurwitz_second_weight_decay κ (A:=1) le_rfl
  refine ⟨C+1+D,by positivity,fun {y} hy => ?_⟩
  by_cases h : 1≤y
  · have e := (d h).trans (mul_le_of_le_one_right d0 (Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)))
    linarith
  · have e := (c hy).trans (mul_le_of_le_one_right c0 (Real.rpow_le_one hy.le (le_of_not_ge h) (by norm_num)))
    have a := norm_add_le (hurwitzSecondWeight κ y-1) 1
    rw [sub_add_cancel,norm_one] at a
    linarith

end YoungWu
end

-- ReciprocityGainGamma
section
open Complex Finset
namespace YoungWu

noncomputable def reciprocityFourthCut (κ : ℕ) (w : ℂ) : ℂ :=
  let a := 1/2+(κ : ℂ)
  exp (w^2) * (Gammaℝ a ^ 2 * (Gammaℝ (a+w))⁻¹ * (Gammaℝ (a-w))⁻¹)^2

noncomputable def reciprocityFourthWeight (κ : ℕ) (w : ℂ) : ℂ :=
  let a := 1/2+(κ : ℂ)
  reciprocityFourthCut κ w * (Gammaℝ (a+w) / Gammaℝ a)^4

theorem reciprocity_fourth_cut (κ : ℕ) :
    Differentiable ℂ (reciprocityFourthCut κ) ∧
    (∀ w, reciprocityFourthCut κ (-w) = reciprocityFourthCut κ w) ∧
    reciprocityFourthCut κ 0 = 1 := by
  let a := 1/2+(κ : ℂ)
  have ha := Gammaℝ_ne_zero_of_re_pos (show 0 < a.re by dsimp [a]; simp; positivity)
  refine ⟨?_,?_,?_⟩
  · have g : Differentiable ℂ (fun z => (Gammaℝ z)⁻¹) := differentiable_Gammaℝ_inv
    have h₁ : Differentiable ℂ (fun w => (Gammaℝ (a+w))⁻¹) :=
      g.comp (differentiable_const a |>.add differentiable_id)
    have h₂ : Differentiable ℂ (fun w => (Gammaℝ (a-w))⁻¹) :=
      g.comp (differentiable_const a |>.sub differentiable_id)
    exact ((differentiable_id.pow 2).cexp).mul
      ((((differentiable_const (Gammaℝ a ^ 2)).mul h₁).mul h₂).pow 2)
  · intro w
    simp only [reciprocityFourthCut,neg_sq,sub_neg_eq_add,← sub_eq_add_neg]
    ring
  · simp only [reciprocityFourthCut,sub_zero,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,exp_zero,one_mul]
    have aux (v : ℂ) (hv : v ≠ 0) : (v^2*v⁻¹*v⁻¹)^2 = 1 := by
      rw [sq v,mul_assoc v v,mul_inv_cancel₀ hv,mul_one,mul_inv_cancel₀ hv,one_pow]
    exact aux _ ha

private lemma weight_ratio (κ : ℕ) (w : ℂ) :
    let a := 1/2+(κ : ℂ)
    reciprocityFourthWeight κ w = exp (w^2) * (Gammaℝ (a+w) / Gammaℝ (a-w))^2 := by
  intro a
  have ha := Gammaℝ_ne_zero_of_re_pos (show 0 < a.re by dsimp [a]; simp; positivity)
  change exp (w^2) * (Gammaℝ a ^ 2 * (Gammaℝ (a+w))⁻¹ * (Gammaℝ (a-w))⁻¹)^2 *
    (Gammaℝ (a+w) / Gammaℝ a)^4 = _
  by_cases h : Gammaℝ (a+w) = 0
  · simp [h]
  have aux (u v t : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
      (u^2 * v⁻¹ * t)^2 * (v/u)^4 = (v*t)^2 := by
    field_simp [hu,hv]
  rw [mul_assoc,aux _ _ _ ha h,div_eq_mul_inv (Gammaℝ (a+w))]

private lemma reciprocal_angle (v : ℂ) (hm : Gammaℝ (1-v) ≠ 0) (hp : Gammaℝ (1+v) ≠ 0) :
    (Gammaℝ (1-v)*Gammaℝ (1+v))^2 * (1+cos ((Real.pi:ℂ)*v)) = 2 := by
  have hd := Gammaℝ_one_sub_mul_Gammaℝ_one_add v
  have h : cos ((Real.pi:ℂ)*v/2) ≠ 0 := by
    intro e
    rw [e,inv_zero] at hd
    exact mul_ne_zero hm hp hd
  rw [hd,show (Real.pi:ℂ)*v=2*((Real.pi:ℂ)*v/2) by ring,Complex.cos_two_mul]
  ring_nf
  field_simp [h]

private lemma gammaR_strip_nonzero {z : ℂ} (hp : -1 < z.re) (hz0 : z ≠ 0) :
    Gammaℝ z ≠ 0 := by
  intro e
  obtain ⟨n,hn⟩ := Gammaℝ_eq_zero_iff.mp e
  cases n with
  | zero => exact hz0 (by simpa using hn)
  | succ m =>
    rw [two_mul] at hn
    have h := congrArg Complex.re hn
    simp only [neg_re,add_re,natCast_re] at h
    push_cast at h
    linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma reciprocal_strip {z : ℂ} (hp : -1 < z.re) (hu : z.re < 2)
    (hz0 : z ≠ 0) (hne : z ≠ 1) :
    Gammaℝ z ≠ 0 ∧ Gammaℝ (z+1) ≠ 0 ∧
    Gammaℝ (1-z) ≠ 0 ∧ Gammaℝ (1+(1-z)) ≠ 0 := by
  exact ⟨gammaR_strip_nonzero hp hz0, Gammaℝ_ne_zero_of_re_pos (by simp; linarith),
    gammaR_strip_nonzero (by simp; linarith) (sub_ne_zero.mpr hne.symm),
    Gammaℝ_ne_zero_of_re_pos (by simp; linarith)⟩

private lemma angle_cancel (E u v x c : ℂ) (hv : v ≠ 0) (h : (u*x)^2*c = 2) :
    E*(u/v)^2*(v*x)^2*c = 2*E := by
  have hEq : (u/v)^2*(v*x)^2 = (u*x)^2 := by
    rw [← mul_pow,← mul_assoc,div_mul_cancel₀ _ hv]
  rw [mul_assoc E,hEq,mul_assoc E,h,mul_comm]

set_option maxHeartbeats 800000 in

theorem reciprocity_fourth_gamma {z : ℂ} (hp : -1 < z.re) (hu : z.re < 2) (hz0 : z ≠ 0) (hne : z ≠ 1) :
    let w := 1/2-z
    (reciprocityFourthWeight 0 w * Gammaℂ z ^ 2 * (1+cos ((Real.pi:ℂ)*z)) = 2*exp (w^2)) ∧
    (reciprocityFourthWeight 1 w * Gammaℂ z ^ 2 * (1-cos ((Real.pi:ℂ)*z)) = 2*exp (w^2)) := by
  intro w
  obtain ⟨hz,hz',hm,hp'⟩ := reciprocal_strip hp hu hz0 hne
  have e := reciprocal_angle z hm (by rw [add_comm 1 z]; exact hz')
  have o := reciprocal_angle (1-z) (by rw [show (1:ℂ)-(1-z) = z by ring]; exact hz) hp'
  rw [show (1:ℂ)-(1-z) = z by ring,show (Real.pi:ℂ)*(1-z)=Real.pi-(Real.pi:ℂ)*z by ring,
    Complex.cos_pi_sub,← sub_eq_add_neg] at o
  rw [add_comm 1 z] at e
  have he := weight_ratio 0 w
  have ho := weight_ratio 1 w
  simp only [Nat.cast_zero,add_zero] at he
  simp only [Nat.cast_one] at ho
  rw [show (1:ℂ)/2 + w = 1-z by dsimp [w]; ring,
    show (1:ℂ)/2 - w = z by dsimp [w]; ring] at he
  rw [show (1:ℂ)/2 + 1 + w = 1+(1-z) by dsimp [w]; ring,
    show (1:ℂ)/2 + 1 - w = z+1 by dsimp [w]; ring] at ho
  constructor
  · rw [he,← Gammaℝ_mul_Gammaℝ_add_one z]
    exact angle_cancel _ _ _ _ _ hz e
  · rw [ho,← Gammaℝ_mul_Gammaℝ_add_one z,mul_comm (Gammaℝ z) (Gammaℝ (z+1))]
    rw [mul_comm (Gammaℝ z) (Gammaℝ (1+(1-z)))] at o
    exact angle_cancel _ _ _ _ _ hz' o

private lemma dual_flip {q : ℕ} [NeZero q] (r b : ZMod q) (z : ℂ) :
    estDualSum (-r) b z = estDualSum r (-b) z := by
  unfold estDualSum
  refine sum_bij' (fun u _ => -u) (fun u _ => -u) (by simp) (by simp) (by simp) (by simp) ?_
  intro u _
  simp

private lemma arch_exp (z : ℂ) :
    exp (-(Real.pi:ℂ)*I*z) + exp ((Real.pi:ℂ)*I*z) = 2*cos ((Real.pi:ℂ)*z) := by
  rw [Complex.cos, show -(Real.pi:ℂ)*I*z = -((Real.pi:ℂ)*z)*I by ring,
    show (Real.pi:ℂ)*I*z = (Real.pi:ℂ)*z*I by ring]
  ring

private lemma gamma_normalize (q : ℕ) (z : ℂ) :
    estGamma q z ^ 2 * (q:ℂ) =
      (((q:ℂ)^(z-1))^2 * (q:ℂ)) * (Gammaℂ z ^ 2/4) := by
  rw [estGamma,Gammaℂ_def]
  ring

private lemma parity_join (A B C D K E P N : ℂ)
    (hA : A*C*(1+D)=2*E) (hB : B*C*(1-D)=2*E) :
    let F := K*(C/4)*(2*D*N+2*P)
    let G := K*(C/4)*(2*D*P+2*N)
    A*(F+G)+B*(F-G) = 2*E*K*P := by
  dsimp only
  linear_combination K*(P+N)/2*hA + K*(P-N)/2*hB

theorem reciprocity_fourth_primitive {q : ℕ} [NeZero q] (r : ℤ) {z : ℂ}
    (hp : -1 < z.re) (hu : z.re < 2) (hz0 : z ≠ 0) (hne : z ≠ 1) :
    let w := 1/2-z
    let F := primitiveEst q (-r) (1-z)
    let G := primitiveEst q r (1-z)
    reciprocityFourthWeight 0 w * (F+G) + reciprocityFourthWeight 1 w * (F-G) =
      2 * exp (w^2) * (((q:ℂ)^(z-1))^2*(q:ℂ)) * estDualSum (r:ZMod q) 1 z := by
  intro w F G
  have hn : ∀ n : ℕ, z ≠ -n := by
    intro n h
    cases n with
    | zero => exact hz0 (by simpa using h)
    | succ m =>
      rw [h,neg_re,natCast_re] at hp
      push_cast at hp
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have f := est_primitive_reciprocity (r:ZMod q) hn hne
  have g := est_primitive_reciprocity (-(r:ZMod q)) hn hne
  dsimp only [F,G]
  simp only [primitiveEst,dite_eq_right (NeZero.ne q),Int.cast_neg,neg_neg]
  rw [f,g,dual_flip _ (-1),dual_flip _ 1,neg_neg,arch_exp,gamma_normalize]
  exact parity_join (reciprocityFourthWeight 0 w) (reciprocityFourthWeight 1 w)
    (Gammaℂ z^2) (cos ((Real.pi:ℂ)*z)) (((q:ℂ)^(z-1))^2*(q:ℂ)) (exp (w^2))
    (estDualSum (r:ZMod q) 1 z) (estDualSum (r:ZMod q) (-1) z)
    (reciprocity_fourth_gamma hp hu hz0 hne).1 (reciprocity_fourth_gamma hp hu hz0 hne).2

noncomputable def reciprocityFourthDual (r : ℤ) (z : ℂ) (q : ℕ) : ℂ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    2 * exp ((1/2-z)^2) * (((q:ℂ)^(z-1))^2*(q:ℂ)) * estDualSum (r:ZMod q) 1 z

theorem reciprocity_fourth_progression (q : ℕ) (r : ℤ) {z : ℂ}
    (hp : -1 < z.re) (hu : z.re < 2) (hz0 : z ≠ 0) (hne : z ≠ 1) :
    let w := 1/2-z
    let F := progressionEst q (-r) (1-z)
    let G := progressionEst q r (1-z)
    reciprocityFourthWeight 0 w * (F+G) + reciprocityFourthWeight 1 w * (F-G) =
      (q:ℂ)⁻¹ * ∑ d ∈ q.divisors, reciprocityFourthDual r z d := by
  dsimp only [progressionEst]
  rw [← mul_add,← mul_sub,← sum_add_distrib,← sum_sub_distrib]
  rw [mul_left_comm (reciprocityFourthWeight 0 _),mul_left_comm (reciprocityFourthWeight 1 _),
    ← mul_add]
  apply congrArg ((q:ℂ)⁻¹ * ·)
  simp only [mul_sum]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have hd0 := (Nat.pos_of_mem_divisors hd).ne'
  let _ : NeZero d := ⟨hd0⟩
  rw [reciprocityFourthDual,dite_eq_right hd0]
  exact reciprocity_fourth_primitive (q := d) r hp hu hz0 hne

theorem reciprocity_fourth_series (r : ℤ) {z : ℂ} (hz : 1 < z.re)
    (q : ℕ) [NeZero q] :
    LSeriesHasSum (fun n : ℕ => (n.divisors.card:ℂ) * estKloosterman (r:ZMod q) (n:ZMod q))
      z (estDualSum (r:ZMod q) 1 z) := by
  simpa only [one_mul] using est_dual_kloosterman_series (r:ZMod q) 1 hz

noncomputable def reciprocityFourthRegularCut (κ : ℕ) (w : ℂ) : ℂ :=
  (1-4*w^2)^2 * reciprocityFourthCut κ w

theorem reciprocity_fourth_regular_cut (κ : ℕ) :
    Differentiable ℂ (reciprocityFourthRegularCut κ) ∧
    (∀ w, reciprocityFourthRegularCut κ (-w) = reciprocityFourthRegularCut κ w) ∧
    reciprocityFourthRegularCut κ 0 = 1 := by
  obtain ⟨hd,he,hz⟩ := reciprocity_fourth_cut κ
  unfold reciprocityFourthRegularCut
  have hpoly : Differentiable ℂ (fun w : ℂ => (1-4*w^2)^2) := by fun_prop
  refine ⟨hpoly.mul hd,?_,?_⟩
  · intro w
    rw [neg_sq,he]
  · simp [hz]

noncomputable def reciprocityFourthEntireRow (r : ℤ) (d : ℕ) (z : ℂ) : ℂ :=
  if h : d = 0 then 0 else
    letI : NeZero d := ⟨h⟩
    2 * exp ((1/2-z)^2) * (((d:ℂ)^(z-1))^2*(d:ℂ)) * (16*z^2) *
      ∑ u : (ZMod d)ˣ, ZMod.stdAddChar ((r:ZMod d)*(u:ZMod d)) * estermannNumerator (u⁻¹) z

noncomputable def reciprocityFourthEntire (q : ℕ) (r : ℤ) (z : ℂ) : ℂ :=
  (q:ℂ)⁻¹ * ∑ d ∈ q.divisors, reciprocityFourthEntireRow r d z

theorem reciprocity_fourth_entire (q : ℕ) (r : ℤ) :
    Differentiable ℂ (reciprocityFourthEntire q r) := by
  intro z
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.fun_sum
  intro d hd
  have hd0 := (Nat.pos_of_mem_divisors hd).ne'
  let _ : NeZero d := ⟨hd0⟩
  change DifferentiableAt ℂ (fun w => reciprocityFourthEntireRow r d w) z
  simp only [reciprocityFourthEntireRow,dite_eq_right hd0]
  apply DifferentiableAt.mul
  · have hd' : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    fun_prop (disch := first | exact Or.inl hd' | exact hd')
  · apply DifferentiableAt.fun_sum
    intro u _
    exact (estermann_numerator_entire (u⁻¹) z).const_mul _

private lemma regular_row (r : ℤ) (d : ℕ) [NeZero d] {z : ℂ} (hz : z ≠ 1) :
    (1-4*(1/2-z)^2)^2 * reciprocityFourthDual r z d = reciprocityFourthEntireRow r d z := by
  simp only [reciprocityFourthDual,reciprocityFourthEntireRow,dite_eq_right (NeZero.ne d),
    estDualSum,one_mul,estermann_numerator_eq _ hz,mul_sum]
  apply sum_congr rfl
  intro u _
  ring

theorem reciprocity_fourth_after_reflection (q : ℕ) (r : ℤ) {z : ℂ}
    (hp : -1 < z.re) (hu : z.re < 2) (hz0 : z ≠ 0) (hne : z ≠ 1) :
    let w := 1/2-z
    let F := progressionEst q (-r) (1-z)
    let G := progressionEst q r (1-z)
    (1-4*w^2)^2 * (reciprocityFourthWeight 0 w * (F+G) +
      reciprocityFourthWeight 1 w * (F-G)) = reciprocityFourthEntire q r z := by
  dsimp only
  rw [reciprocity_fourth_progression q r hp hu hz0 hne,reciprocityFourthEntire,
    mul_left_comm ((1-4*(1/2-z)^2)^2) (q:ℂ)⁻¹]
  apply congrArg ((q:ℂ)⁻¹ * ·)
  rw [mul_sum]
  apply sum_congr rfl
  intro d hd
  let _ : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
  exact regular_row r d hne

theorem reciprocity_fourth_input_line (q : ℕ) (r : ℤ) {w : ℂ} (hw : w.re = 1) :
    let F := progressionEst q (-r) (1/2+w)
    let G := progressionEst q r (1/2+w)
    reciprocityFourthRegularCut 0 w * (Gammaℝ (1/2+w) / Gammaℝ (1/2))^4 * (F+G) +
    reciprocityFourthRegularCut 1 w * (Gammaℝ (1/2+1+w) / Gammaℝ (1/2+1))^4 * (F-G) =
      reciprocityFourthEntire q r (1/2-w) := by
  let z := 1/2-w
  have h : z.re = -(1/2 : ℝ) := by dsimp [z]; simp [hw]; ring
  have h0 : z ≠ 0 := by intro e; rw [e,zero_re] at h; norm_num at h
  have h1 : z ≠ 1 := by intro e; rw [e,one_re] at h; norm_num at h
  have hi := reciprocity_fourth_after_reflection q r (z := z) (by rw [h]; norm_num)
    (by rw [h]; norm_num) h0 h1
  dsimp only at hi ⊢
  rw [show (1:ℂ)/2-z=w by dsimp [z]; ring,show (1:ℂ)-z=1/2+w by dsimp [z]; ring] at hi
  simp only [reciprocityFourthRegularCut,reciprocityFourthWeight,Nat.cast_zero,Nat.cast_one, add_zero] at hi ⊢
  dsimp only [z] at hi
  rw [← hi]
  ring

open MeasureTheory
open Conjectures.Goldbach.GmDirichletZeroCountAux

set_option maxHeartbeats 800000 in

theorem reciprocity_fourth_cut_strip {κ : ℕ} (hk : κ ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, |z.re| ≤ 1 → ‖reciprocityFourthRegularCut κ z‖ ≤ B := by
  let a : ℂ := 1/2+(κ:ℂ)
  obtain ⟨C,A,hC,_,hΓ⟩ := GammaRatioAllT.norm_Gammaℝ_inv_strip_le
    (σ₁ := -1) (σ₂ := 3) le_rfl le_rfl
  let B := (9 * ‖Gammaℝ a‖^2 * C * C)^2 * Real.exp (1+4*(A+1)^2)
  have compact := (isCompact_Icc (α := ℝ) (a := -1) (b := 1)).reProdIm
    (isCompact_Icc (α := ℝ) (a := -1) (b := 1))
  obtain ⟨E,hE⟩ := compact.exists_bound_of_continuousOn
    (reciprocity_fourth_regular_cut κ).1.continuous.continuousOn
  refine ⟨max E B,(show 0 ≤ B by dsimp [B]; positivity).trans (le_max_right ..),?_⟩
  intro z hz
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
  by_cases h : |z.im| ≤ 1
  · exact (hE z ⟨⟨hz₁,hz₂⟩,abs_le.mp h⟩).trans (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  let y := |z.im|
  have hy : 1 ≤ y := le_of_not_ge h
  have hy0 : 0 ≤ y := abs_nonneg _
  have hκ : (κ:ℝ) ≤ 1 := by exact_mod_cast hk
  have hr : z.re^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz₂) (show 0 ≤ 1+z.re by linarith)]
  have h₁ : ‖(Gammaℝ (a+z))⁻¹‖ ≤ C*Real.exp (A*y) := by
    have ha : (a+z).im = z.im := by simp [a]
    simpa only [ha] using hΓ (a+z) (by simp [a]; linarith [Nat.cast_nonneg (α:=ℝ) κ])
      (by simp [a]; linarith) (by rw [ha]; exact hy)
  have h₂ : ‖(Gammaℝ (a-z))⁻¹‖ ≤ C*Real.exp (A*y) := by
    have ha : (a-z).im = -z.im := by simp [a]
    simpa only [ha,abs_neg] using hΓ (a-z) (by simp [a]; linarith [Nat.cast_nonneg (α:=ℝ) κ])
      (by simp [a]; linarith) (by rw [ha,abs_neg]; exact hy)
  have hp : ‖1-4*z^2‖ ≤ 9*Real.exp (y+y) := by
    calc
      _ ≤ ‖(1:ℂ)‖+‖4*z^2‖ := norm_sub_le ..
      _ = 1+4*(z.re^2+y^2) := by
        rw [norm_one,norm_mul,norm_pow,Complex.sq_norm,Complex.normSq_apply]
        dsimp only [y]
        rw [sq_abs]
        norm_num; ring
      _ ≤ 9*y^2 := by nlinarith
      _ ≤ 9*Real.exp (y+y) := by
        rw [Real.exp_add,← pow_two]
        gcongr
        linarith [Real.add_one_le_exp y]
  have hx : ‖exp (z^2)‖ ≤ Real.exp (1-y^2) := by
    rw [Complex.norm_exp,Real.exp_le_exp]
    dsimp only [y]
    rw [sq_abs,show (z^2).re=z.re^2-z.im^2 by simp [pow_two]]
    linarith
  change ‖(1-4*z^2)^2*(exp (z^2)*(Gammaℝ a^2*(Gammaℝ (a+z))⁻¹*(Gammaℝ (a-z))⁻¹)^2)‖ ≤ B
  simp only [norm_mul,norm_pow]
  calc
    _ ≤ (9*Real.exp (y+y))^2 * (Real.exp (1-y^2) *
        (‖Gammaℝ a‖^2*(C*Real.exp (A*y))*(C*Real.exp (A*y)))^2) := by gcongr
    _ = (9*‖Gammaℝ a‖^2*C*C)^2 *
        Real.exp ((y+y)+(y+y)+(1-y^2)+((A*y+A*y)+(A*y+A*y))) := by
          simp only [Real.exp_add]
          ring
    _ ≤ B := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (y-2*(A+1))])

noncomputable def reciprocityFourthKernel (κ : ℕ) (t : ℝ) : ℂ :=
  reciprocityFourthRegularCut κ (line t) * gammaKernel κ t

noncomputable def reciprocityFourthMellin (κ : ℕ) (x : ℝ) : ℂ :=
  (2*(Real.pi:ℂ))⁻¹ * ∫ t : ℝ, reciprocityFourthKernel κ t * (x:ℂ)^(-line t)

theorem reciprocity_fourth_afe_input (q : ℕ) (r : ℤ) (t : ℝ) :
    let F := progressionEst q (-r) (argLine t)
    let G := progressionEst q r (argLine t)
    reciprocityFourthKernel 0 t * (F+G) + reciprocityFourthKernel 1 t * (F-G) =
      exp ((line t)^2) / line t * reciprocityFourthEntire q r (1/2-line t) := by
  dsimp only [reciprocityFourthKernel,gammaKernel,argLine]
  rw [← reciprocity_fourth_input_line q r (re_line t)]
  simp only [Nat.cast_zero,Nat.cast_one,add_zero]
  rw [show (1:ℂ)/2+line t+1 = 1/2+1+line t by ring]
  ring

end YoungWu
end

-- BandCore
section
open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace YoungWu.Band
open Conjectures.Goldbach.GmDirichletZeroCountAux

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ}

noncomputable def pol (z : ℂ) : ℂ := (1-4*z^2)^2

noncomputable def gauss (z : ℂ) : ℂ := exp (2*z^2) * pol z

noncomputable def base (κ : ℕ) : ℂ := 1/2+(κ:ℂ)

noncomputable def coeff (κ : ℕ) (u : ℂ) : ℂ :=
  gauss u * (Gammaℝ (base κ+u)*(Gammaℝ (base κ-u))⁻¹)^2

noncomputable def shift (χ : DirichletCharacter ℂ q) (z w : ℂ) : ℂ :=
  (q:ℂ)^w * (χ.completedLFunction (1/2+w+z) * χ⁻¹.completedLFunction (1/2+w-z))

noncomputable def amplitude (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  pol z * shift χ z 0 * ((Gammaℝ (base (parity χ)+z))⁻¹)^2

noncomputable def second (κ : ℕ) (z w : ℂ) : ℂ :=
  exp (w^2) / w * (pol z * ((Gammaℝ (base κ+z))⁻¹)^2) *
    (Gammaℝ (base κ+w+z) * Gammaℝ (base κ+w-z))

noncomputable def fourth (κ : ℕ) (z w : ℂ) : ℂ :=
  coeff κ (w-z) * gauss (w+z) / w

noncomputable def secondKernel (κ : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  second κ z (line t)

noncomputable def fourthKernel (κ : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  fourth κ z (line t)

noncomputable def window (T₀ T₁ : ℝ) (z : ℂ) : ℂ :=
  ((T₁:ℂ)^(2*z) - (T₀:ℂ)^(2*z)) / z

noncomputable def projection (T₀ T₁ : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  (2*(Real.pi:ℂ))⁻¹ * ∫ t : ℝ, window T₀ T₁ (vertical 0 t) *
    (exp (4*(vertical 0 t)^2) * amplitude χ (vertical 0 t)^2)

@[simp] theorem pol_zero : pol 0 = 1 := by simp [pol]
@[simp] theorem pol_neg (w : ℂ) : pol (-w) = pol w := by simp [pol]
@[simp] theorem gauss_neg (w : ℂ) : gauss (-w) = gauss w := by simp [gauss]

noncomputable def secondMellin (κ : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  (2*(Real.pi:ℂ))⁻¹ * ∫ t : ℝ, secondKernel κ z t * (x:ℂ)^(-line t)

noncomputable def fourthMellin (κ : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  (2*(Real.pi:ℂ))⁻¹ * ∫ t : ℝ, fourthKernel κ z t * (x:ℂ)^(-line t)

noncomputable def secondTerm (p κ : ℕ) (z : ℂ) (n m : ℕ) : ℂ :=
  2 * ((n:ℂ)*m)^(-(1/2:ℂ)) * (((n:ℂ)/m)^(-z)) *
    secondMellin κ z (((n*m:ℕ):ℝ)/(p:ℝ))

noncomputable def fourthTerm (p κ : ℕ) (z : ℂ) (n m : ℕ) : ℂ :=
  2 * ((n:ℂ)*m)^(-(1/2:ℂ)) * (((n:ℂ)/m)^(-z)) *
    fourthMellin κ z (((n*m:ℕ):ℝ)/(p:ℝ)^2)

noncomputable def folded (κ : ℕ) (T₀ T₁ p n m : ℝ) : ℂ :=
  (2*(Real.pi:ℂ))⁻¹ * ∫ t : ℝ, window T₀ T₁ (vertical 0 t) *
    (((n:ℂ)/m)^(-vertical 0 t)) * fourthMellin κ (vertical 0 t) (n*m/p^2)

end YoungWu.Band
end

-- BandSeries
section
open Complex MeasureTheory

namespace YoungWu.Band

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ}

theorem integrated (a b : ℕ → ℂ) (F G : ℂ → ℂ)
    (ha : ∀ s : ℂ, 1 < s.re → HasSum (LSeries.term a s) (F s))
    (hb : ∀ s : ℂ, 1 < s.re → HasSum (LSeries.term b s) (G s))
    (hz : z.re = 0) (K : ℝ → ℂ) (hK : Integrable K) :
    HasSum (fun v : ℕ × ℕ => ∫ t : ℝ, K t *
      (LSeries.term a (argLine t+z) v.1 * LSeries.term b (argLine t-z) v.2))
      (∫ t : ℝ, K t * (F (argLine t+z) * G (argLine t-z))) := by
  let f (t : ℝ) := LSeries.term a (argLine t + z)
  let g (t : ℝ) := LSeries.term b (argLine t - z)
  let d (v : ℕ × ℕ) := ‖f 0 v.1‖ * ‖g 0 v.2‖
  have hf (t : ℝ) := ha (argLine t+z) (by simp [hz]; norm_num)
  have hg (t : ℝ) := hb (argLine t-z) (by simp [hz]; norm_num)
  have fnorm (n : ℕ) (t : ℝ) : ‖f t n‖ = ‖f 0 n‖ := by
    simp only [f,LSeries.norm_term_eq,add_re,re_argLine]
  have gnorm (n : ℕ) (t : ℝ) : ‖g t n‖ = ‖g 0 n‖ := by
    simp only [g,LSeries.norm_term_eq,sub_re,re_argLine]
  have hd : Summable d := by
    simpa only [d,f,g,norm_mul] using (hf 0).summable.norm.mul_norm (hg 0).summable.norm
  have hc (e : ℕ → ℂ) (r : ℝ → ℂ) (hr : Continuous r) (n : ℕ) :
      Continuous (fun t => LSeries.term e (r t) n) := by
    by_cases hn : n = 0
    · subst n; simp [continuous_const]
    simp only [LSeries.term_of_ne_zero hn,div_eq_mul_inv,← Complex.cpow_neg]
    exact continuous_const.mul (continuous_const.cpow hr.neg
      (fun _ => .inl (by simp; exact_mod_cast Nat.pos_of_ne_zero hn)))
  apply hasSum_integral_of_dominated_convergence (fun v t => ‖K t‖ * d v)
  · intro v
    exact hK.aestronglyMeasurable.mul ((hc a (fun t => argLine t+z)
      (by unfold argLine line; fun_prop) v.1).mul (hc b (fun t => argLine t-z)
        (by unfold argLine line; fun_prop) v.2)).aestronglyMeasurable
  · intro v
    apply Filter.Eventually.of_forall
    intro t
    change ‖K t*(f t v.1 * g t v.2)‖ ≤ _
    simp only [norm_mul,fnorm,gnorm,d,le_refl]
  · exact .of_forall fun t => hd.mul_left _
  · simpa only [tsum_mul_left] using hK.norm.mul_const (∑' v, d v)
  · apply Filter.Eventually.of_forall
    intro t
    exact ((hf t).mul (hg t)
      (summable_mul_of_summable_norm (hf t).summable.norm (hg t).summable.norm)).mul_left _

theorem nat_ratio (m n : ℕ) (z : ℂ) :
    ((m:ℂ)/n)^z = (m:ℂ)^z / (n:ℂ)^z := by
  simpa only [Complex.ofReal_natCast] using
    div_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) z

theorem ratio_scale (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (z v A : ℂ) :
    A / ((m:ℂ)^(v+z) * (n:ℂ)^(v-z)) =
      ((m:ℂ)/n)^(-z) * (A / ((m:ℂ)^v * (n:ℂ)^v)) := by
  have hmc : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hnc : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [cpow_add _ _ hmc,cpow_sub _ _ hnc,nat_ratio,cpow_neg,cpow_neg]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem integrated_scaled (a b : ℕ → ℂ) (F G : ℂ → ℂ)
    (ha : ∀ s : ℂ, 1 < s.re → HasSum (LSeries.term a s) (F s))
    (hb : ∀ s : ℂ, 1 < s.re → HasSum (LSeries.term b s) (G s))
    (hz : z.re = 0)
    (K A : ℝ → ℂ) (x : ℕ → ℕ → ℝ)
    (hK : Integrable (fun t => K t * A t))
    (sc : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → ∀ t : ℝ,
      A t / ((m:ℂ)^argLine t * (n:ℂ)^argLine t) =
        ((m:ℂ)*(n:ℂ))^(-(1/2:ℂ)) * (x m n:ℂ)^(-line t)) :
    HasSum (fun v : ℕ × ℕ => a v.1 * b v.2 * (2 * ((v.1:ℂ)*v.2)^(-(1/2:ℂ)) *
      (((v.1:ℂ)/v.2)^(-z)) * ((2*(Real.pi:ℂ))⁻¹ * ∫ t : ℝ, K t * (x v.1 v.2:ℂ)^(-line t))))
      ((Real.pi:ℂ)⁻¹ * ∫ t : ℝ, (K t * A t) * (F (argLine t+z) * G (argLine t-z))) := by
  have hs := (integrated a b F G ha hb hz _ hK).mul_left (Real.pi:ℂ)⁻¹
  apply hs.congr_fun
  rintro ⟨m,n⟩
  symm
  by_cases hm : m = 0
  · subst m; simp
  by_cases hn : n = 0
  · subst n; simp
  let N := ((m:ℂ)*n)^(-(1/2:ℂ))
  let D := a m * b n * ((m:ℂ)/n)^(-z)
  have factor (t : ℝ) : (K t * A t) *
      (LSeries.term a (argLine t+z) m * LSeries.term b (argLine t-z) n) =
      (D*N) * (K t * (x m n:ℂ)^(-line t)) := by
    rw [LSeries.term_of_ne_zero hm,LSeries.term_of_ne_zero hn]
    dsimp only [D]
    calc
      _ = (a m * b n * K t) *
        (A t / ((m:ℂ)^(argLine t+z) * (n:ℂ)^(argLine t-z))) := by ring
      _ = _ := by rw [ratio_scale m n hm hn,sc m n hm hn]; dsimp only [N];ring
  simp_rw [factor]
  rw [integral_const_mul]
  dsimp only [D,N]
  rw [mul_inv_rev]
  ring

theorem characters (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : 1 < s.re) :
    HasSum (LSeries.term (fun n : ℕ => χ (n:ZMod q)) s) (χ.LFunction s) := by
  simpa only [LSeriesHasSum,χ.LFunction_eq_LSeries hs] using
    (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs).LSeriesHasSum

theorem second_series (χ : DirichletCharacter ℂ q) (κ : ℕ) (hz : z.re = 0)
    (hi : Integrable (fun t => secondKernel κ z t * (q:ℂ)^line t)) :
    HasSum (fun v : ℕ × ℕ => χ (v.1:ZMod q) * χ⁻¹ (v.2:ZMod q) *
      secondTerm q κ z v.1 v.2)
      ((Real.pi:ℂ)⁻¹ * ∫ t : ℝ, (secondKernel κ z t * (q:ℂ)^line t) *
        (χ.LFunction (argLine t+z) * χ⁻¹.LFunction (argLine t-z))) := by
  refine integrated_scaled (fun n : ℕ => χ (n:ZMod q)) (fun n : ℕ => χ⁻¹ (n:ZMod q))
    _ _ (characters χ) (characters χ⁻¹) hz
    (secondKernel κ z) (fun t => (q:ℂ)^line t)
    (fun m n => ((m*n:ℕ):ℝ)/(q:ℝ)) hi ?_
  exact fun m n hm hn t => hurwitz_second_scale m n q hm hn (line t)

theorem fourth_series (χ : DirichletCharacter ℂ q) (κ : ℕ) (hz : z.re = 0)
    (hi : Integrable (fun t => fourthKernel κ z t * ((q:ℂ)^line t)^2)) :
    HasSum (fun v : ℕ × ℕ => divisorCoeff χ v.1 * divisorCoeff χ⁻¹ v.2 *
      fourthTerm q κ z v.1 v.2)
      ((Real.pi:ℂ)⁻¹ * ∫ t : ℝ, (fourthKernel κ z t * ((q:ℂ)^line t)^2) *
        (χ.LFunction (argLine t+z)^2 * χ⁻¹.LFunction (argLine t-z)^2)) := by
  refine integrated_scaled (divisorCoeff χ) (divisorCoeff χ⁻¹) (fun s => χ.LFunction s ^ 2)
    (fun s => χ⁻¹.LFunction s ^ 2) (fun _ h => divisor_square_series χ h)
    (fun _ h => divisor_square_series χ⁻¹ h) hz
    (fourthKernel κ z) (fun t => ((q:ℂ)^line t)^2)
    (fun m n => ((m*n:ℕ):ℝ)/(q:ℝ)^2) hi ?_
  exact fun m n hm hn t => conductor_scale m n q hm hn (line t)

end YoungWu.Band

namespace YoungWu.Band

theorem cost_eq (a b : ℕ → ℂ) {m n : ℕ} {x : ℝ} {R : ℂ}
    (hm : m ≠ 0) (hn : n ≠ 0)
    (hs : R / ((m:ℂ)^argLine 0 * (n:ℂ)^argLine 0) =
      ((m:ℂ)*(n:ℂ))^(-(1/2:ℂ)) * (x:ℂ)^(-line 0))
    {z : ℂ} (hz : z.re = 0) :
    ‖a m * b n * (2 * ((m:ℂ)*n)^(-(1/2:ℂ)) * (((m:ℂ)/n)^(-z)))‖ * ‖(x:ℂ)^(-line 0)‖ =
    2 * ‖R‖ * (‖LSeries.term a (argLine 0) m‖ * ‖LSeries.term b (argLine 0) n‖) := by
  have r : ‖((m:ℂ)/n)^(-z)‖ = 1 := by
    rw [nat_ratio,norm_div,norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm),
      norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),neg_re,hz]
    simp
  rw [← norm_mul,LSeries.term_of_ne_zero hm,LSeries.term_of_ne_zero hn]
  rw [show a m * b n * (2 * ((m:ℂ)*n)^(-(1/2:ℂ)) * (((m:ℂ)/n)^(-z))) *
      (x:ℂ)^(-line 0) =
      2 * (((m:ℂ)/n)^(-z)) * (a m * b n) *
        (((m:ℂ)*n)^(-(1/2:ℂ)) * (x:ℂ)^(-line 0)) by ring,← hs]
  simp only [norm_mul,norm_div,norm_ofNat,r]
  ring

theorem cost_sum (a b : ℕ → ℂ) (F G : ℂ → ℂ)
    (ha : ∀ s : ℂ, 1 < s.re → HasSum (LSeries.term a s) (F s))
    (hb : ∀ s : ℂ, 1 < s.re → HasSum (LSeries.term b s) (G s)) :
    Summable fun v : ℕ × ℕ =>
      ‖LSeries.term a (argLine 0) v.1‖ * ‖LSeries.term b (argLine 0) v.2‖ := by
  have h : 1 < (argLine 0).re := by rw [re_argLine]; norm_num
  simpa only [norm_mul] using (ha _ h).summable.norm.mul_norm (hb _ h).summable.norm

end YoungWu.Band
end

-- BandShift
section
open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace YoungWu.Band
open Conjectures.Goldbach.GmDirichletZeroCountAux

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ}

theorem shift_even (hχ : χ.IsPrimitive) (z w : ℂ) : shift χ z (-w) = shift χ z w := by
  have h₁ : 1/2+ -w+z = 1-(1/2+w-z) := by ring
  have h₂ : 1/2+ -w-z = 1-(1/2+w+z) := by ring
  simp only [shift,h₁,h₂,hχ.completedLFunction_one_sub (1/2+w-z),
    hχ.inv.completedLFunction_one_sub (1/2+w+z),inv_inv,
    show 1/2+w-z-1/2=w-z by ring,show 1/2+w+z-1/2=w+z by ring,cpow_neg]
  have nq : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have nw : (q:ℂ)^w ≠ 0 := cpow_ne_zero_iff.mpr (.inl nq)
  have nz : (q:ℂ)^z ≠ 0 := cpow_ne_zero_iff.mpr (.inl nq)
  rw [cpow_sub _ _ nq,cpow_add _ _ nq]
  calc
    _ = (χ.rootNumber * χ⁻¹.rootNumber) * ((q:ℂ)^w *
      (χ.completedLFunction (1/2+w+z) * χ⁻¹.completedLFunction (1/2+w-z))) := by field_simp
    _ = _ := by rw [DirichletCharacter.rootNumber_mul_rootNumber_inv hχ,one_mul]

theorem shift_entire (hn : χ ≠ 1) (z : ℂ) : Differentiable ℂ (shift χ z) := by
  have hi : χ⁻¹ ≠ 1 := inv_ne_one.mpr hn
  have hq : Differentiable ℂ (fun w : ℂ => (q:ℂ)^w) :=
    differentiable_id.const_cpow (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  exact hq.mul (((DirichletCharacter.differentiable_completedLFunction hn).comp
    (by fun_prop : Differentiable ℂ (fun w : ℂ => 1/2+w+z))).mul
    ((DirichletCharacter.differentiable_completedLFunction hi).comp
      (by fun_prop : Differentiable ℂ (fun w : ℂ => 1/2+w-z))))

theorem completed_bound (hn : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -(1/2) ≤ s.re → s.re ≤ 3/2 → ‖χ.completedLFunction s‖ ≤ C := by
  obtain ⟨C,hC⟩ := GammaRatioAllT.norm_completedLFunction_strip_bounded χ
    (by norm_num : -(1/2 : ℝ) ≤ 3/2)
  have compact := (isCompact_Icc (α := ℝ) (a := -(1/2)) (b := 3/2)).reProdIm
    (isCompact_Icc (α := ℝ) (a := -1) (b := 1))
  obtain ⟨D,hD⟩ := compact.exists_bound_of_continuousOn
    (DirichletCharacter.differentiable_completedLFunction hn).continuous.continuousOn
  refine ⟨max |C| D,(abs_nonneg _).trans (le_max_left ..),?_⟩
  intro s sl su
  rcases le_total 1 |s.im| with h|h
  · exact ((hC s sl su h).trans (le_abs_self _)).trans (le_max_left ..)
  exact (hD s ⟨⟨sl,su⟩,abs_le.mp h⟩).trans (le_max_right ..)

theorem shift_bounded (hn : χ ≠ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z w : ℂ, z.re = 0 → |w.re| ≤ 1 → ‖shift χ z w‖ ≤ B := by
  obtain ⟨C,c,hC⟩ := completed_bound hn
  obtain ⟨D,d,hD⟩ := completed_bound (inv_ne_one.mpr hn)
  refine ⟨(q:ℝ)*(C*D),by positivity,?_⟩
  intro z w hz hw
  have hq : ‖(q:ℂ)^w‖ ≤ (q:ℝ) := by
    rw [norm_natCast_cpow_of_pos (NeZero.pos q)]
    simpa using Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ (q : ℝ) by exact_mod_cast (NeZero.pos q)) (abs_le.mp hw).2
  obtain ⟨l,r⟩ := abs_le.mp hw
  rw [shift,norm_mul,norm_mul]
  refine mul_le_mul hq (mul_le_mul (hC _ ?_ ?_) (hD _ ?_ ?_) (norm_nonneg _) c)
    (by positivity) (Nat.cast_nonneg _) <;> simp [hz] <;> linarith

theorem second_zero (κ : ℕ) (t : ℝ) :
    secondKernel κ 0 t = hurwitzSecondGammaKernel κ t := by
  rw [secondKernel,second,pol_zero,hurwitzSecondGammaKernel]
  simp only [base,argLine,add_zero,sub_zero,div_eq_mul_inv,
    show 1/2 + (κ:ℂ) + line t = 1/2 + line t + κ by ring]
  ring

theorem secondMellin_zero (κ : ℕ) (x : ℝ) :
    secondMellin κ 0 x = hurwitzSecondWeight κ x := by
  simp only [secondMellin,second_zero,hurwitzSecondWeight]

end YoungWu.Band

namespace YoungWu.Band


theorem coeff_eq (κ : ℕ) (w : ℂ) :
    coeff κ w = exp (w^2) * pol w * reciprocityFourthWeight κ w := by
  rw [weight_ratio,coeff,gauss,show (2:ℂ)*w^2=w^2+w^2 by ring,Complex.exp_add]
  dsimp only [base]
  rw [div_eq_mul_inv (Gammaℝ _)]
  ring

theorem coeff_line (κ : ℕ) (t : ℝ) :
    coeff κ (line t) / line t = reciprocityFourthKernel κ t := by
  rw [coeff_eq,reciprocityFourthKernel,reciprocityFourthRegularCut,reciprocityFourthWeight,
    gammaKernel,pol,show argLine t+κ=1/2+(κ:ℂ)+line t by dsimp [argLine];ring]
  ring

end YoungWu.Band
end

-- BandKernel
section
open Complex MeasureTheory Set

namespace YoungWu.Band
open Conjectures.Goldbach.GmDirichletZeroCountAux

variable {κ : ℕ} {z : ℂ}

noncomputable def damp (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  exp (w^2) * pol w * (f w)^2

noncomputable def invFactor (κ : ℕ) (w : ℂ) : ℂ :=
  (Gammaℝ (base κ-w))⁻¹

noncomputable def regular (κ : ℕ) : ℂ → ℂ := damp (invFactor κ)

theorem damp_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (damp f) := by
  unfold damp pol
  fun_prop

theorem invFactor_entire (κ : ℕ) : Differentiable ℂ (invFactor κ) :=
  differentiable_Gammaℝ_inv.comp (differentiable_const (base κ) |>.sub differentiable_id)

theorem regular_entire (κ : ℕ) : Differentiable ℂ (regular κ) :=
  damp_entire (invFactor_entire κ)

theorem re_sq (w : ℂ) : (w^2).re = w.re^2-w.im^2 := by simp [pow_two]

theorem exp_sq (w : ℂ) : ‖exp (w^2)‖ = Real.exp (w.re^2-w.im^2) := by
  rw [Complex.norm_exp,re_sq]

set_option maxHeartbeats 600000 in
theorem damp_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {C A : ℝ} (hC : 0 ≤ C)
    (hg : ∀ w : ℂ, |w.re| ≤ 1 → 1 ≤ |w.im| → ‖f w‖ ≤ C * Real.exp (A * |w.im|)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : ℂ, |w.re| ≤ 1 → ‖damp f w‖ ≤ B := by
  let B := 9^2 * C^2 * Real.exp (1+(A+2)^2)
  have compact := (isCompact_Icc (α := ℝ) (a := -1) (b := 1)).reProdIm
    (isCompact_Icc (α := ℝ) (a := -1) (b := 1))
  obtain ⟨E,hE⟩ := compact.exists_bound_of_continuousOn (damp_entire hf).continuous.continuousOn
  refine ⟨max E B,(show 0 ≤ B by dsimp [B]; positivity).trans (le_max_right ..),?_⟩
  intro w hw
  by_cases h : |w.im| ≤ 1
  · exact (hE w ⟨abs_le.mp hw,abs_le.mp h⟩).trans (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  let y := |w.im|
  have hy : 1 ≤ y := le_of_not_ge h
  have hr : w.re^2 ≤ 1 := by
    obtain ⟨l,r⟩ := abs_le.mp hw
    nlinarith [mul_nonneg (sub_nonneg.mpr r) (show 0 ≤ 1+w.re by linarith)]
  have hp : ‖1-4*w^2‖ ≤ 9*Real.exp (y+y) := by
    calc
      _ ≤ ‖(1:ℂ)‖+‖4*w^2‖ := norm_sub_le ..
      _ = 1+4*(w.re^2+y^2) := by
        rw [norm_one,norm_mul,norm_pow,Complex.sq_norm,Complex.normSq_apply]
        dsimp only [y]
        rw [sq_abs]
        norm_num; ring
      _ ≤ 9*y^2 := by nlinarith
      _ ≤ 9*Real.exp (y+y) := by
        rw [Real.exp_add,← pow_two]
        gcongr
        linarith [Real.add_one_le_exp y]
  have hx : ‖exp (w^2)‖ ≤ Real.exp (1-y^2) := by
    rw [exp_sq,Real.exp_le_exp]
    dsimp only [y]; rw [sq_abs]; linarith
  rw [damp,pol,norm_mul,norm_mul,norm_pow,norm_pow]
  have hw' : ‖f w‖ ≤ C * Real.exp (A*y) := hg w hw hy
  calc
    _ ≤ Real.exp (1-y^2) * (9*Real.exp (y+y))^2 * (C * Real.exp (A*y))^2 := by gcongr
    _ = 9^2 * C^2 * Real.exp ((1-y^2)+(y+y)+(y+y)+A*y+A*y) := by
      simp only [Real.exp_add]; ring
    _ ≤ B := by
      unfold B
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [sq_nonneg (y-(A+2))]

theorem regular_bound (hk : κ ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : ℂ, |w.re| ≤ 1 → ‖regular κ w‖ ≤ B := by
  obtain ⟨C,A,hC,_,hΓ⟩ := GammaRatioAllT.norm_Gammaℝ_inv_strip_le
    (σ₁ := -1) (σ₂ := 3) le_rfl le_rfl
  refine damp_bound (invFactor_entire κ) (A := A) hC ?_
  intro w hw hi
  obtain ⟨l,r⟩ := abs_le.mp hw
  have hκ : (κ:ℝ) ≤ 1 := by exact_mod_cast hk
  have ha : (base κ-w).im = -w.im := by simp [base]
  simpa only [invFactor,ha,abs_neg] using hΓ (base κ-w)
    (by simp [base]; linarith [Nat.cast_nonneg (α:=ℝ) κ])
    (by simp [base]; linarith) (by rw [ha,abs_neg]; exact hi)

theorem gauss_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : ℂ, |w.re| ≤ 1 →
      ‖gauss w‖ ≤ B * Real.exp (w.re^2-w.im^2) := by
  obtain ⟨B,b,h⟩ := damp_bound (f := fun _ => 1) (differentiable_const _)
    (A := 0) zero_le_one (by intro w _ _; simp)
  refine ⟨B,b,?_⟩
  intro w hw
  have e : gauss w = damp (fun _ => 1) w * exp (w^2) := by
    rw [gauss,damp,show (2:ℂ)*w^2=w^2+w^2 by ring,Complex.exp_add]
    ring
  rw [e,norm_mul,exp_sq]
  exact mul_le_mul_of_nonneg_right (h w hw) (Real.exp_pos _).le

theorem coeff_bound (hk : κ ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : ℂ, w.re = 1 →
      ‖coeff κ w‖ ≤ B * Real.exp (w.re^2-w.im^2) := by
  obtain ⟨C,c,h⟩ := regular_bound hk
  have ap : 0 < 3/2+(κ:ℝ) := by positivity
  obtain ⟨G,g,gb⟩ := gammaR_strip_bound ap le_rfl
  refine ⟨C*G^2,by positivity,?_⟩
  intro w hw
  have aw : (base κ+w).re = 3/2+(κ:ℝ) := by simp [base,hw];ring
  have e : coeff κ w = regular κ w * Gammaℝ (base κ+w)^2 * exp (w^2) := by
    rw [coeff,gauss,regular,damp,invFactor,show (2:ℂ)*w^2=w^2+w^2 by ring,Complex.exp_add]
    ring
  rw [e,norm_mul,norm_mul,norm_pow,exp_sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (h w (by rw [hw];norm_num))
    (pow_le_pow_left₀ (norm_nonneg _) (gb _ aw.ge aw.le) 2) (sq_nonneg _) c) (Real.exp_pos _).le

theorem fourth_bound (hk : κ ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, z.re = 0 → ∀ t : ℝ,
      ‖fourthKernel κ z t‖ ≤ B * Real.exp (-2*z.im^2) * Real.exp (-2*t^2) := by
  obtain ⟨C,c,h⟩ := coeff_bound hk
  obtain ⟨D,d,g⟩ := gauss_bound
  refine ⟨C*D*Real.exp 2,by positivity,?_⟩
  intro z hz t
  have hl : 1 ≤ ‖line t‖ := by simpa using re_le_norm (line t)
  have hi : (line t).im = t := by simp [line]
  have u : (line t-z).re = 1 := by simp [hz]
  have v : (line t+z).re = 1 := by simp [hz]
  rw [fourthKernel,fourth,norm_div,norm_mul]
  apply (div_le_self (by positivity) hl).trans
  apply (mul_le_mul (h _ u) (g (line t+z) (by rw [v];norm_num)) (norm_nonneg _)
    (by positivity)).trans_eq
  rw [u,v,sub_im,add_im,hi]
  rw [show C * Real.exp (1^2 - (t-z.im)^2) * (D * Real.exp (1^2 - (t+z.im)^2)) =
    C*D*(Real.exp (1^2 - (t-z.im)^2) * Real.exp (1^2 - (t+z.im)^2)) by ring,
    ← Real.exp_add,show 1^2 - (t-z.im)^2 + (1^2 - (t+z.im)^2) = 2 + -2*z.im^2 + -2*t^2 by ring,
    Real.exp_add,Real.exp_add]
  ring

end YoungWu.Band
end

-- BandContour
section
open Complex MeasureTheory

namespace YoungWu.Band

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ} {κ : ℕ}

noncomputable def cut (κ : ℕ) (z w : ℂ) : ℂ :=
  exp (w^2+2*z^2) * (regular κ (w-z) * regular κ (-w-z))

theorem cut_entire (κ : ℕ) (z : ℂ) : Differentiable ℂ (cut κ z) := by
  have hd := regular_entire κ
  exact (show Differentiable ℂ (fun w : ℂ => exp (w^2+2*z^2)) by fun_prop).mul
    ((hd.comp (by fun_prop : Differentiable ℂ (fun w : ℂ => w-z))).mul
      (hd.comp (by fun_prop : Differentiable ℂ (fun w : ℂ => -w-z))))

theorem cut_even (κ : ℕ) (z w : ℂ) : cut κ z (-w) = cut κ z w := by
  rw [cut,cut,neg_sq,neg_neg,mul_comm (regular κ (-w-z))]

theorem cut_bounded (hk : κ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z w : ℂ, z.re = 0 → |w.re| ≤ 1 → ‖cut κ z w‖ ≤ C := by
  obtain ⟨B,b,h⟩ := regular_bound hk
  refine ⟨Real.exp 1 * (B*B),by positivity,?_⟩
  intro z w hz hw
  have hh : ‖exp (w^2+2*z^2)‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp,Real.exp_le_exp,two_mul (z^2),add_re,add_re,re_sq,re_sq,hz]
    obtain ⟨l,r⟩ := abs_le.mp hw
    nlinarith [mul_nonneg (sub_nonneg.mpr r) (show 0 ≤ 1+w.re by linarith),sq_nonneg w.im,
      sq_nonneg z.im]
  rw [cut,norm_mul,norm_mul]
  exact mul_le_mul hh (mul_le_mul (h (w-z) (by simpa [hz] using hw)) (h (-w-z) (by simpa [hz] using hw))
    (norm_nonneg _) b) (by positivity) (Real.exp_pos _).le

theorem center (χ : DirichletCharacter ℂ q) (z : ℂ) :
    cut (parity χ) z 0 * shift χ z 0 ^ 2 =
      exp (4*z^2) * amplitude χ z ^ 2 := by
  simp only [cut,regular,damp,invFactor,amplitude,neg_zero,zero_sub,neg_sq,
    pol_neg,sub_neg_eq_add]
  rw [show (0:ℂ)^2+2*z^2 = 2*z^2 by ring,
    show (4:ℂ)*z^2=2*z^2+z^2+z^2 by ring,Complex.exp_add,Complex.exp_add]
  ring

theorem cut_on_line (κ : ℕ) (z w : ℂ) (h : Gammaℝ (base κ+w+z) ≠ 0) :
    exp (w^2) * cut κ z w * (Gammaℝ (base κ+w+z) * Gammaℝ (base κ+w-z))^2 =
      coeff κ (w-z) * gauss (w+z) := by
  have ex : exp (w^2) * exp (w^2+2*z^2) * exp ((w-z)^2) * exp ((-w-z)^2) =
      exp (2*(w-z)^2) * exp (2*(w+z)^2) := by
    simp only [← Complex.exp_add]; congr 1; ring
  have sqr {a b : ℂ} (ha : a ≠ 0) : a⁻¹^2 * (a*b)^2 = b^2 := by
    rw [← mul_pow,← mul_assoc,inv_mul_cancel₀ ha,one_mul]
  simp only [cut,regular,damp,invFactor,coeff,gauss]
  rw [show base κ-(w-z)=base κ-w+z by ring,
    show base κ-(-w-z)=base κ+w+z by ring,
    show base κ+(w-z)=base κ+w-z by ring,
    show -w-z=-(w+z) by ring,pol_neg]
  rw [show (- (w+z))^2 = (-w-z)^2 by ring]
  calc
    _ = (exp (w^2) * exp (w^2+2*z^2) * exp ((w-z)^2) * exp ((-w-z)^2)) *
      (pol (w-z) * pol (w+z)) * ((Gammaℝ (base κ-w+z))⁻¹)^2 *
      (((Gammaℝ (base κ+w+z))⁻¹)^2 * (Gammaℝ (base κ+w+z) * Gammaℝ (base κ+w-z))^2) := by ring
    _ = _ := by rw [ex,sqr h]; ring

theorem on_line (χ : DirichletCharacter ℂ q) (hz : z.re = 0) (t : ℝ) :
    shift χ z (line t) = (q:ℂ)^line t *
      (Gammaℝ (base (parity χ)+line t+z) * Gammaℝ (base (parity χ)+line t-z)) *
      (χ.LFunction (argLine t+z) * χ⁻¹.LFunction (argLine t-z)) := by
  have h₁ : 0 < (argLine t+z).re := by simp [hz]
  have h₂ : 0 < (argLine t-z).re := by simp [hz]
  unfold shift
  change _ * (χ.completedLFunction (argLine t+z) * χ⁻¹.completedLFunction (argLine t-z)) = _
  rw [completed_eq_gamma_mul χ h₁,completed_eq_gamma_mul χ⁻¹ h₂,
    gamma_eq_parity,gamma_eq_parity,parity_inv,base,argLine,
    show 1/2+line t+z+parity χ=1/2+(parity χ:ℂ)+line t+z by ring,
    show 1/2+line t-z+parity χ=1/2+(parity χ:ℂ)+line t-z by ring]
  ring

theorem second_contour (hχ : χ.IsPrimitive) (hn : χ ≠ 1) (hz : z.re = 0) :
    (∫ t : ℝ, (secondKernel (parity χ) z t * (q:ℂ)^line t) *
      (χ.LFunction (argLine t+z) * χ⁻¹.LFunction (argLine t-z))) =
      (Real.pi:ℂ) * amplitude χ z := by
  obtain ⟨B,b,h⟩ := shift_bounded hn
  have he := symmetric_contour (shift_entire hn z) (shift_even hχ z) b (fun w => h z w hz)
  let R := pol z * ((Gammaℝ (base (parity χ)+z))⁻¹)^2
  have e (t : ℝ) : (secondKernel (parity χ) z t * (q:ℂ)^line t) *
      (χ.LFunction (argLine t+z) * χ⁻¹.LFunction (argLine t-z)) =
        R * (exp ((line t)^2) * shift χ z (line t) / line t) := by
    rw [secondKernel,second,on_line χ hz]
    dsimp only [R]; ring
  change (∫ t : ℝ, exp ((line t)^2) * shift χ z (line t) / line t) = _ at he
  simp_rw [e]
  rw [integral_const_mul,he,amplitude]
  dsimp only [R];ring

set_option maxHeartbeats 900000 in
theorem fourth_contour (hχ : χ.IsPrimitive) (hn : χ ≠ 1) (hz : z.re = 0) :
    (∫ t : ℝ, (fourthKernel (parity χ) z t * ((q:ℂ)^line t)^2) *
      (χ.LFunction (argLine t+z)^2 * χ⁻¹.LFunction (argLine t-z)^2)) =
      (Real.pi:ℂ) * (exp (4*z^2) * amplitude χ z ^ 2) := by
  have hk : parity χ ≤ 1 := by unfold parity;split <;> decide
  obtain ⟨B,b,h⟩ := shift_bounded hn
  obtain ⟨C,c,g⟩ := cut_bounded hk
  let A := fun w => cut (parity χ) z w * shift χ z w ^ 2
  have hd : Differentiable ℂ A := (cut_entire _ _).mul ((shift_entire hn z).pow 2)
  have he := symmetric_contour hd
    (by intro w; simp only [A,cut_even,shift_even hχ])
    (mul_nonneg c (sq_nonneg B)) (by
      intro w hw; dsimp only [A]; rw [norm_mul,norm_pow]
      exact mul_le_mul (g z w hz hw) (pow_le_pow_left₀ (norm_nonneg _) (h z w hz hw) _)
        (sq_nonneg _) c)
  have e (t : ℝ) : exp ((line t)^2) * A (line t) / line t =
      (fourthKernel (parity χ) z t * ((q:ℂ)^line t)^2) *
      (χ.LFunction (argLine t+z)^2 * χ⁻¹.LFunction (argLine t-z)^2) := by
    have hg : Gammaℝ (base (parity χ)+line t+z) ≠ 0 :=
      Gammaℝ_ne_zero_of_re_pos (by simp [base,hz];positivity)
    dsimp only [A]
    rw [on_line χ hz,fourthKernel,fourth,← cut_on_line _ _ _ hg]
    ring
  change (∫ t : ℝ, exp ((line t)^2) * A (line t) / line t) = _ at he
  simp_rw [e] at he
  exact he.trans (congrArg ((Real.pi:ℂ) * ·) (center χ z))

end YoungWu.Band

open Complex MeasureTheory

namespace YoungWu.Band
open private gammaR_cont_pos from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part001SymmetricContour

variable {q : ℕ} [NeZero q] {κ : ℕ} {z : ℂ}

theorem gamma_cont {X : Type} [TopologicalSpace X] {a : X → ℂ}
    (c : Continuous a) (h : ∀ x, 0 < (a x).re) :
    Continuous (fun x => Gammaℝ (a x)) := by
  rw [continuous_iff_continuousAt]
  exact fun x => (gammaR_cont_pos (h x)).comp c.continuousAt

theorem gauss_cont : Continuous gauss := by unfold gauss pol; fun_prop

theorem coeff_cont (κ : ℕ) {X : Type} [TopologicalSpace X] {a : X → ℂ}
    (c : Continuous a) (h : ∀ x, (a x).re = 1) :
    Continuous (fun x => coeff κ (a x)) := by
  have hg : Continuous (fun x => Gammaℝ (base κ+a x)) :=
    gamma_cont (continuous_const.add c) (by intro x;simp [base,h];positivity)
  exact (gauss_cont.comp c).mul ((hg.mul ((invFactor_entire κ).continuous.comp c)).pow 2)

theorem fourth_continuous (κ : ℕ) {X : Type} [TopologicalSpace X]
    {Z : X → ℂ} {t : X → ℝ} (zc : Continuous Z) (tc : Continuous t)
    (zr : ∀ x, (Z x).re = 0) :
    Continuous (fun x => fourthKernel κ (Z x) (t x)) := by
  have l : Continuous (fun x => line (t x)) := by unfold line;fun_prop
  exact ((coeff_cont κ (l.sub zc) (by intro x; simp [zr])).mul
    (gauss_cont.comp (l.add zc))).div l (fun x => line_ne_zero (t x))

theorem second_continuous (κ : ℕ) {X : Type} [TopologicalSpace X]
    {Z : X → ℂ} {t : X → ℝ} (zc : Continuous Z) (tc : Continuous t)
    (zr : ∀ x, (Z x).re = 0) :
    Continuous (fun x => secondKernel κ (Z x) (t x)) := by
  have l : Continuous (fun x => line (t x)) := by unfold line; fun_prop
  have g : Continuous (fun x => (Gammaℝ (base κ+Z x))⁻¹) :=
    differentiable_Gammaℝ_inv.continuous.comp (continuous_const.add zc)
  have h : Continuous (fun x => pol (Z x)) := by unfold pol; fun_prop
  exact ((((l.pow 2).cexp.div l (fun x => line_ne_zero _)).mul
    (h.mul (g.pow 2))).mul ((gamma_cont ((continuous_const.add l).add zc)
      (by intro x;simp [base,zr];positivity)).mul
      (gamma_cont ((continuous_const.add l).sub zc) (by intro x;simp [base,zr];positivity))))

theorem second_bound (hk : κ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re = 0 → ∀ t : ℝ,
    ‖secondKernel κ z t‖ ≤ C * Real.exp (z.im^2) * Real.exp (-t^2) := by
  obtain ⟨D,d,h⟩ := regular_bound hk
  have ap : 0 < 3/2+(κ:ℝ) := by positivity
  obtain ⟨G,g,gb⟩ := gammaR_strip_bound ap le_rfl
  refine ⟨Real.exp 1 * D * (G * G),by positivity,?_⟩
  intro z hz t
  have aux : pol z * ((Gammaℝ (base κ+z))⁻¹)^2 = exp (-z^2) * regular κ (-z) := by
    rw [regular,damp,invFactor,neg_sq,pol_neg,sub_neg_eq_add,← mul_assoc,← mul_assoc,
      ← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]
  have hz' : ‖exp (-z^2)‖ = Real.exp (z.im^2) := by
    rw [Complex.norm_exp,neg_re,re_sq,hz]; ring_nf
  have hl : 1 ≤ ‖line t‖ := by simpa using re_le_norm (line t)
  have e : ‖exp ((line t)^2) / line t‖ ≤ Real.exp 1 * Real.exp (-t^2) := by
    rw [norm_div,exp_sq,re_line,show (line t).im=t by simp [line],one_pow,sub_eq_add_neg,Real.exp_add]
    exact div_le_self (by positivity) hl
  have h₁ : (base κ+line t+z).re = 3/2+(κ:ℝ) := by simp [base,hz];ring
  have h₂ : (base κ+line t-z).re = 3/2+(κ:ℝ) := by simp [base,hz];ring
  rw [secondKernel,second,aux,norm_mul,norm_mul,norm_mul,norm_mul,hz']
  apply (mul_le_mul (mul_le_mul e
    (mul_le_mul_of_nonneg_left (h (-z) (by simp [hz])) (Real.exp_pos _).le)
    (by positivity) (by positivity)) (mul_le_mul (gb _ h₁.ge h₁.le)
      (gb _ h₂.ge h₂.le) (norm_nonneg _) g) (by positivity) (by positivity)).trans_eq
  ring

theorem conductor_cont (q : ℕ) [NeZero q] :
    Continuous fun t : ℝ => (q:ℂ)^line t := by
  have hq : 0 < (q:ℂ).re := by simpa using (show (0:ℝ)<q by exact_mod_cast NeZero.pos q)
  exact continuous_const.cpow (by unfold line; fun_prop) (fun _ => .inl hq)

theorem second_integrable (q : ℕ) [NeZero q] (hk : κ ≤ 1) (hz : z.re = 0) :
    Integrable (fun t => secondKernel κ z t * (q:ℂ)^line t) := by
  obtain ⟨C,c,h⟩ := second_bound hk
  have hi : Integrable (fun t : ℝ => C * Real.exp (z.im^2) * Real.exp (-t^2) * (q:ℝ)) := by
    simpa using ((integrable_exp_neg_mul_sq (b:=1) zero_lt_one).const_mul
      (C * Real.exp (z.im^2))).mul_const (q:ℝ)
  refine hi.mono' (((second_continuous κ continuous_const continuous_id
    (fun _ => hz)).mul (conductor_cont q)).aestronglyMeasurable) (.of_forall fun t => ?_)
  rw [norm_mul,norm_natCast_cpow_of_pos (NeZero.pos q),re_line,Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (h z hz t) (Nat.cast_nonneg q)

theorem fourth_integrable (q : ℕ) [NeZero q] (hk : κ ≤ 1) (hz : z.re = 0) :
    Integrable (fun t => fourthKernel κ z t * ((q:ℂ)^line t)^2) := by
  obtain ⟨C,c,h⟩ := fourth_bound hk
  have hi : Integrable (fun t : ℝ => C * Real.exp (-2*z.im^2) * Real.exp (-2*t^2) * (q:ℝ)^2) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<2)).const_mul
      (C * Real.exp (-2*z.im^2))).mul_const ((q:ℝ)^2)
  refine hi.mono' (((fourth_continuous κ continuous_const continuous_id
    (fun _ => hz)).mul ((conductor_cont q).pow 2)).aestronglyMeasurable) (.of_forall fun t => ?_)
  rw [norm_mul,norm_pow,norm_natCast_cpow_of_pos (NeZero.pos q),re_line,Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (h z hz t) (sq_nonneg _)

end YoungWu.Band

open Complex MeasureTheory

namespace YoungWu.Band

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ} {κ : ℕ}

theorem second_afe (hχ : χ.IsPrimitive) (hn : χ ≠ 1) (hz : z.re = 0) :
    HasSum (fun v : ℕ × ℕ => χ (v.1:ZMod q) * χ⁻¹ (v.2:ZMod q) *
      secondTerm q (parity χ) z v.1 v.2) (amplitude χ z) := by
  have hk : parity χ ≤ 1 := by unfold parity;split <;> decide
  simpa only [second_contour hχ hn hz,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    using second_series χ (parity χ) hz (second_integrable q hk hz)

theorem fourth_afe (hχ : χ.IsPrimitive) (hn : χ ≠ 1) (hz : z.re = 0) :
    HasSum (fun v : ℕ × ℕ => divisorCoeff χ v.1 * divisorCoeff χ⁻¹ v.2 *
      fourthTerm q (parity χ) z v.1 v.2) (exp (4*z^2) * amplitude χ z ^ 2) := by
  have hk : parity χ ≤ 1 := by unfold parity;split <;> decide
  simpa only [fourth_contour hχ hn hz,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    using fourth_series χ (parity χ) hz (fourth_integrable q hk hz)

open scoped Classical

noncomputable def average (T₀ T₁ : ℝ) (p : ℕ) [Fact p.Prime] : ℂ :=
  ((p-1:ℕ):ℂ)⁻¹ * ∑ χ∈(Finset.univ : Finset (DirichletCharacter ℂ p)).erase 1,
    projection T₀ T₁ χ

theorem prime_primitive {p : ℕ} [Fact p.Prime] {ψ : DirichletCharacter ℂ p} (hn : ψ ≠ 1) :
    ψ.IsPrimitive :=
  ((Nat.dvd_prime (Fact.out : p.Prime)).mp ψ.conductor_dvd_level).resolve_left
    (fun e => hn (ψ.eq_one_iff_conductor_eq_one.mpr e))

variable {T₀ T₁ : ℝ}

theorem window_measurable (h₀ : 0 < T₀) (h₁ : 0 < T₁) :
    Measurable fun t : ℝ => window T₀ T₁ (vertical 0 t) := by
  have l : Continuous fun t : ℝ => vertical 0 t := by unfold vertical;fun_prop
  have a : Continuous fun t : ℝ => (T₁:ℂ)^(2*vertical 0 t) :=
    continuous_const.cpow (continuous_const.mul l) (fun _ => .inl (by simpa using h₁))
  have b : Continuous fun t : ℝ => (T₀:ℂ)^(2*vertical 0 t) :=
    continuous_const.cpow (continuous_const.mul l) (fun _ => .inl (by simpa using h₀))
  exact (a.sub b).measurable.div l.measurable

theorem edge_bound {T : ℝ} (hp : 0 < T) (t : ℝ) :
    ‖(T:ℂ)^(2*vertical 0 t) - 1‖ ≤ ‖2*Real.log T‖ * ‖t‖ := by
  have nt : (T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [Complex.cpow_def_of_ne_zero nt,← Complex.ofReal_log hp.le]
  rw [show (Real.log T:ℂ)*(2*vertical 0 t)=Complex.I*((2*Real.log T*t:ℝ):ℂ) by
    unfold vertical;push_cast;ring,← norm_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem window_bound (h₀ : 0 < T₀) (h₁ : 0 < T₁) (t : ℝ) :
    ‖window T₀ T₁ (vertical 0 t)‖ ≤ ‖2*Real.log T₁‖ + ‖2*Real.log T₀‖ := by
  by_cases e : t = 0
  · simp [window,e,vertical]; positivity
  rw [window,norm_div,show ‖vertical 0 t‖ = ‖t‖ by simp [vertical],
    div_le_iff₀ (norm_pos_iff.mpr e),add_mul]
  have shift_one (a b : ℂ) : a-b = (a-1)-(b-1) := by ring
  rw [shift_one]
  exact (norm_sub_le ..).trans (add_le_add (edge_bound h₁ t) (edge_bound h₀ t))

noncomputable def kernelIntegral (K : ℂ → ℝ → ℂ) (z : ℂ) (x : ℝ) : ℂ :=
  (2*(Real.pi:ℂ))⁻¹ * ∫ t : ℝ, K z t * (x:ℂ)^(-line t)

theorem norm_line (x : ℝ) (xp : 0 < x) (t : ℝ) :
    ‖(x:ℂ)^(-line t)‖ = ‖(x:ℂ)^(-line 0)‖ := by
  simp only [Complex.norm_cpow_eq_rpow_re_of_pos xp,neg_re,re_line]

theorem integral_continuous (K : ℂ → ℝ → ℂ) {C : ℝ}
    (kr : ∀ z : ℂ, z.re = 0 → Continuous (K z))
    (kc : ∀ t : ℝ, Continuous (fun u => K (vertical 0 u) t))
    (kb : ∀ u t : ℝ, ‖K (vertical 0 u) t‖ ≤ C * Real.exp (-t^2))
    {x : ℝ} (xp : 0 < x) :
    Continuous fun u : ℝ => kernelIntegral K (vertical 0 u) x := by
  have c : Continuous (fun t => (x:ℂ)^(-line t)) :=
    continuous_const.cpow (by unfold line;fun_prop) (fun _ => .inl (by simpa using xp))
  have gi : Integrable (fun t : ℝ => C * Real.exp (-t^2) * ‖(x:ℂ)^(-line 0)‖) := by
    simpa using ((integrable_exp_neg_mul_sq (b:=1) zero_lt_one).const_mul C).mul_const
      ‖(x:ℂ)^(-line 0)‖
  refine continuous_const.mul (continuous_of_dominated
    (fun u => ((kr (vertical 0 u) (by simp)).mul c).aestronglyMeasurable) ?_ gi ?_)
  · intro u;apply Filter.Eventually.of_forall;intro t
    rw [norm_mul,norm_line x xp t]
    exact mul_le_mul_of_nonneg_right (kb u t) (norm_nonneg _)
  exact Filter.Eventually.of_forall fun t => (kc t).mul continuous_const

theorem integral_bound (K : ℂ → ℝ → ℂ) (_c : Continuous (K z)) {C : ℝ}
    (kb : ∀ t : ℝ, ‖K z t‖ ≤ C * Real.exp (-t^2)) {x : ℝ} (xp : 0 < x) :
    ‖kernelIntegral K z x‖ ≤ ‖(2*(Real.pi:ℂ))⁻¹‖ *
      (C * (∫ t : ℝ, Real.exp (-t^2)) * ‖(x:ℂ)^(-line 0)‖) := by
  have cc : Continuous (fun t => (x:ℂ)^(-line t)) :=
    continuous_const.cpow (by unfold line;fun_prop) (fun _ => .inl (by simpa using xp))
  have gi : Integrable (fun t : ℝ => C * Real.exp (-t^2) * ‖(x:ℂ)^(-line 0)‖) := by
    simpa using ((integrable_exp_neg_mul_sq (b:=1) zero_lt_one).const_mul C).mul_const
      ‖(x:ℂ)^(-line 0)‖
  rw [kernelIntegral,norm_mul,← integral_const_mul,← integral_mul_const]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le gi ?_) (norm_nonneg _)
  apply Filter.Eventually.of_forall
  intro t
  rw [norm_mul,norm_line x xp t]
  exact mul_le_mul_of_nonneg_right (kb t) (norm_nonneg _)

end YoungWu.Band
end

-- BandIntegrable
section
open Complex MeasureTheory

namespace YoungWu.Band

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {κ : ℕ}
  {T₀ T₁ : ℝ} {ι J : Type*}

structure Damped (f : ℝ → ι → ℂ) : Prop where
  cont : ∀ v : ι, Continuous (fun t => f t v)
  bound : ∃ B : ι → ℝ, Summable B ∧ ∀ v t, ‖f t v‖ ≤ B v * Real.exp (-t^2)

theorem Damped.mul {f : ℝ → ι → ℂ} {g : ℝ → J → ℂ} (a : Damped f) (b : Damped g) :
    Damped (fun (t : ℝ) (v : ι × J) => f t v.1 * g t v.2) := by
  obtain ⟨B,s,h⟩ := a.bound
  obtain ⟨C,r,k⟩ := b.bound
  refine ⟨fun v => (a.cont v.1).mul (b.cont v.2),
    fun v => ‖B v.1‖ * ‖C v.2‖,?_,?_⟩
  · simpa only [norm_mul] using s.norm.mul_norm r.norm
  intro v t
  have x : ‖f t v.1‖ ≤ ‖B v.1‖ * Real.exp (-t^2) :=
    (h v.1 t).trans (mul_le_mul_of_nonneg_right (show B v.1 ≤ ‖B v.1‖ by rw [Real.norm_eq_abs]; exact le_abs_self _)
      (Real.exp_pos _).le)
  have y : ‖g t v.2‖ ≤ ‖C v.2‖ :=
    (k v.2 t).trans ((mul_le_mul_of_nonneg_right
      (show C v.2 ≤ ‖C v.2‖ by rw [Real.norm_eq_abs]; exact le_abs_self _) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg t)))))
  rw [norm_mul,mul_right_comm ‖B v.1‖]
  exact mul_le_mul x y (norm_nonneg _) (by positivity)

theorem Damped.project [Countable ι] {f : ℝ → ι → ℂ} {S : ℝ → ℂ} (a : Damped f)
    (sum : ∀ t, HasSum (f t) (S t)) (h₀ : 0 < T₀) (h₁ : 0 < T₁) :
    HasSum (fun v => (2*(Real.pi:ℂ))⁻¹ * ∫ t : ℝ, window T₀ T₁ (vertical 0 t) * f t v)
      ((2*(Real.pi:ℂ))⁻¹ * ∫ t : ℝ, window T₀ T₁ (vertical 0 t) * S t) := by
  obtain ⟨B,s,h⟩ := a.bound
  let C := ‖2*Real.log T₁‖ + ‖2*Real.log T₀‖
  have c : 0 ≤ C := by dsimp [C]; positivity
  apply HasSum.mul_left
  apply hasSum_integral_of_dominated_convergence (fun v t => C * Real.exp (-t^2) * B v)
  · intro v
    exact ((window_measurable h₀ h₁).mul (a.cont v).measurable).aestronglyMeasurable
  · intro v
    apply Filter.Eventually.of_forall
    intro t
    rw [norm_mul,mul_assoc C,mul_comm (Real.exp _)]
    exact mul_le_mul (window_bound h₀ h₁ t) (h v t) (norm_nonneg _) c
  · exact .of_forall fun t => s.mul_left _
  · have hi : Integrable (fun t : ℝ => Real.exp (-t^2)) := by
      simpa using integrable_exp_neg_mul_sq (b:=1) zero_lt_one
    simpa only [tsum_mul_left] using (hi.const_mul C).mul_const (∑' v, B v)
  exact .of_forall fun t => (sum t).mul_left _

noncomputable def shiftedTerm (a b : ℕ → ℂ) (x : ℕ → ℕ → ℝ) (K : ℂ → ℝ → ℂ)
    (u : ℝ) (v : ℕ × ℕ) : ℂ :=
  a v.1 * b v.2 * (2 * ((v.1:ℂ)*v.2)^(-(1/2:ℂ)) * (((v.1:ℂ)/v.2)^(-vertical 0 u)) *
    kernelIntegral K (vertical 0 u) (x v.1 v.2))

theorem shifted_zero (a b : ℕ → ℂ) (x : ℕ → ℕ → ℝ) (K : ℂ → ℝ → ℂ) (u : ℝ)
    {v : ℕ × ℕ} (h : v.1 = 0 ∨ v.2 = 0) : shiftedTerm a b x K u v = 0 := by
  rcases h with h|h <;> simp [shiftedTerm,h]

set_option maxHeartbeats 700000 in
theorem damped_of_kernel (a b : ℕ → ℂ) (x : ℕ → ℕ → ℝ) (K : ℂ → ℝ → ℂ)
    (xp : ∀ m n, m ≠ 0 → n ≠ 0 → 0 < x m n)
    (R : ℂ)
    (sc : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 →
      R / ((m:ℂ)^argLine 0 * (n:ℂ)^argLine 0) =
        ((m:ℂ)*(n:ℂ))^(-(1/2:ℂ)) * (x m n:ℂ)^(-line 0))
    (s : Summable fun v : ℕ × ℕ =>
      ‖LSeries.term a (argLine 0) v.1‖ * ‖LSeries.term b (argLine 0) v.2‖)
    (kr : ∀ z : ℂ, z.re = 0 → Continuous (K z))
    (kc : ∀ t : ℝ, Continuous (fun u => K (vertical 0 u) t))
    {C : ℝ} (cp : 0 ≤ C)
    (kb : ∀ u t : ℝ, ‖K (vertical 0 u) t‖ ≤ C * Real.exp (-u^2) * Real.exp (-t^2)) :
    Damped (shiftedTerm a b x K) := by
  let D := ‖(2*(Real.pi:ℂ))⁻¹‖ * C * (∫ t : ℝ, Real.exp (-t^2))
  let bnd (v : ℕ × ℕ) := ‖LSeries.term a (argLine 0) v.1‖ * ‖LSeries.term b (argLine 0) v.2‖
  have dp : 0 ≤ D := by
    unfold D
    exact mul_nonneg (mul_nonneg (norm_nonneg _) cp) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have cb (u t : ℝ) : ‖K (vertical 0 u) t‖ ≤ C * Real.exp (-t^2) :=
    (kb u t).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right cp (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg u))))
      (Real.exp_pos _).le)
  refine ⟨?_,fun v => (D * (2*‖R‖)) * bnd v,s.mul_left _,?_⟩
  · intro v
    by_cases h : v.1 = 0 ∨ v.2 = 0
    · simp_rw [shifted_zero a b x K _ h];exact continuous_const
    obtain ⟨hm,hn⟩ := not_or.mp h
    have ic := integral_continuous K kr kc cb (xp _ _ hm hn)
    have rc : Continuous fun u => (((v.1:ℂ)/v.2)^(-vertical 0 u)) := by
      have ht : 0 < ((v.1:ℝ)/(v.2:ℝ)) := by positivity
      have eq : ((v.1:ℂ)/v.2) = (((v.1:ℝ)/(v.2:ℝ):ℝ):ℂ) := by simp
      rw [eq]
      exact continuous_const.cpow (by unfold vertical;fun_prop) (fun _ => .inl (by simpa using ht))
    exact continuous_const.mul ((continuous_const.mul rc).mul ic)
  intro v u
  by_cases h : v.1 = 0 ∨ v.2 = 0
  · rw [shifted_zero _ _ _ _ _ h,norm_zero]
    unfold bnd; positivity
  obtain ⟨hm,hn⟩ := not_or.mp h
  have ib := integral_bound K (kr _ (vertical_re 0 u)) (kb u) (xp _ _ hm hn)
  have eq := cost_eq a b hm hn (sc _ _ hm hn) (vertical_re 0 u)
  rw [shiftedTerm,← mul_assoc,norm_mul]
  apply (mul_le_mul_of_nonneg_left ib (norm_nonneg _)).trans_eq
  dsimp only [D,bnd]
  calc
    _ = (‖(2*(Real.pi:ℂ))⁻¹‖ * C * (∫ t : ℝ, Real.exp (-t^2))) *
        (‖a v.1 * b v.2 * (2 * ((v.1:ℂ)*v.2)^(-(1/2:ℂ)) * (((v.1:ℂ)/v.2)^(-vertical 0 u)))‖ *
          ‖(x v.1 v.2:ℂ)^(-line 0)‖) * Real.exp (-u^2) := by ring
    _ = _ := by rw [eq]; ring

end YoungWu.Band

open Complex MeasureTheory

namespace YoungWu.Band

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {κ : ℕ}
  {T₀ T₁ : ℝ}

noncomputable def fourthRow (χ : DirichletCharacter ℂ q) (κ : ℕ)
    (u : ℝ) (v : ℕ × ℕ) : ℂ :=
  divisorCoeff χ v.1 * divisorCoeff χ⁻¹ v.2 * fourthTerm q κ (vertical 0 u) v.1 v.2

set_option maxHeartbeats 700000 in
theorem fourth_damped (χ : DirichletCharacter ℂ q) (hk : κ ≤ 1) :
    Damped (fourthRow χ κ) := by
  obtain ⟨C,c,h⟩ := fourth_bound hk
  apply damped_of_kernel (divisorCoeff χ) (divisorCoeff χ⁻¹)
    (fun m n => ((m*n:ℕ):ℝ)/(q:ℝ)^2) (fourthKernel κ)
    (by
      intro m n hm hn
      apply div_pos (Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)))
      have qp : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
      positivity) (((q:ℂ)^line 0)^2)
    (fun m n hm hn => conductor_scale m n q hm hn (line 0))
    (cost_sum (divisorCoeff χ) (divisorCoeff χ⁻¹) (fun s => χ.LFunction s ^ 2)
      (fun s => χ⁻¹.LFunction s ^ 2) (fun _ h => divisor_square_series χ h)
      (fun _ h => divisor_square_series χ⁻¹ h))
    (fun z hz => fourth_continuous κ continuous_const continuous_id (fun _ => hz))
    (fun t => fourth_continuous κ (by unfold vertical;fun_prop) continuous_const
      (fun _ => by simp)) c
  intro u t
  apply (h _ (vertical_re 0 u) t).trans
  rw [vertical_im]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])) c)
    (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])) (by positivity) (by positivity)

set_option maxHeartbeats 700000 in
theorem fourth_projection (hχ : χ.IsPrimitive) (hn : χ ≠ 1) (h₀ : 0 < T₀) (h₁ : 0 < T₁) :
    HasSum (fun v : ℕ × ℕ => divisorCoeff χ v.1 * divisorCoeff χ⁻¹ v.2 *
      (2 * ((v.1:ℂ)*v.2)^(-(1/2:ℂ)) *
        folded (parity χ) T₀ T₁ q v.1 v.2)) (projection T₀ T₁ χ) := by
  have hk : parity χ ≤ 1 := by unfold parity;split <;> decide
  have h := (fourth_damped χ hk).project (S := fun t =>
      exp (4*(vertical 0 t)^2) * amplitude χ (vertical 0 t) ^ 2)
    (fun t => fourth_afe hχ hn (vertical_re 0 t)) h₀ h₁
  apply h.congr_fun
  rintro ⟨n,m⟩
  let c := divisorCoeff χ n * divisorCoeff χ⁻¹ m * (2 * ((n:ℂ)*m)^(-(1/2:ℂ)))
  have e (t : ℝ) : window T₀ T₁ (vertical 0 t) * fourthRow χ (parity χ) t (n,m) =
      c * (window T₀ T₁ (vertical 0 t) * (((n:ℂ)/m)^(-vertical 0 t)) *
        fourthMellin (parity χ) (vertical 0 t) ((n:ℝ)*m/(q:ℝ)^2)) := by
    simp only [fourthRow,fourthTerm,c,Nat.cast_mul]
    ring
  simp_rw [e]
  rw [integral_const_mul]
  dsimp only [folded,c]
  simp only [Complex.ofReal_natCast]
  ring

end YoungWu.Band
end

-- BandAnalytic
section
open Complex MeasureTheory Set Filter
open scoped Topology

namespace YoungWu.Band

theorem analytic_gamma {z : ℂ} (h : 0 < z.re) : AnalyticAt ℂ Gammaℝ z := by
  simpa only [Pi.inv_def,inv_inv] using (differentiable_Gammaℝ_inv.analyticAt z).inv
    (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos h))

theorem gamma_strip :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ z : ℂ, 1/2 ≤ z.re → z.re ≤ 7/2 →
      ‖Gammaℝ z‖ ≤ G ∧ ‖deriv Gammaℝ z‖ ≤ G := by
  obtain ⟨C,c,b⟩ := gammaR_strip_bound (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4 ≤ 4)
  refine ⟨C/(1/4),by positivity,?_⟩
  intro z l r
  have ball : ∀ w ∈ Metric.closedBall z (1/4), 1/4 ≤ w.re ∧ w.re ≤ 4 := by
    intro w hw
    rw [Metric.mem_closedBall,dist_eq_norm] at hw
    obtain ⟨i,j⟩ := abs_le.mp ((Complex.abs_re_le_norm (w-z)).trans hw)
    rw [sub_re] at i j
    constructor <;> linarith
  have a : DifferentiableOn ℂ Gammaℝ (Metric.closedBall z (1/4)) := by
    intro w mem
    exact (analytic_gamma ((by norm_num : (0:ℝ)<1/4).trans_le
      (ball w mem).1)).differentiableAt.differentiableWithinAt
  have h : DiffContOnCl ℂ Gammaℝ (Metric.ball z (1/4)) :=
    ⟨a.mono Metric.ball_subset_closedBall,
      a.continuousOn.mono (by rw [closure_ball _ (by norm_num : (1:ℝ)/4 ≠ 0)])⟩
  refine ⟨(b z (by linarith) (by linarith)).trans (by linarith),?_⟩
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1/4)
    h (fun w hw => ?_)
  obtain ⟨wl,wr⟩ := ball w (Metric.sphere_subset_closedBall hw)
  exact b w wl wr

variable {κ : ℕ} {z : ℂ} {x : ℝ}

noncomputable def lineWeight (x t : ℝ) : ℂ :=
  exp ((line t)^2) / line t * (x:ℂ)^(-line t)

noncomputable def product (κ : ℕ) (x : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  lineWeight x t * (Gammaℝ (base κ+line t+z) * Gammaℝ (base κ+line t-z))

noncomputable def productDeriv (κ : ℕ) (x : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  lineWeight x t * (deriv Gammaℝ (base κ+line t+z) * Gammaℝ (base κ+line t-z) +
    Gammaℝ (base κ+line t+z) * (deriv Gammaℝ (base κ+line t-z) * (-1)))

theorem lineWeight_cont (xp : 0 < x) : Continuous (lineWeight x) := by
  have lc : Continuous line := by unfold line;fun_prop
  exact (((lc.pow 2).cexp).div lc line_ne_zero).mul
    (continuous_const.cpow lc.neg (fun _ => .inl (by simpa using xp)))

theorem lineWeight_bound (xp : 0 < x) (t : ℝ) :
    ‖lineWeight x t‖ ≤ Real.exp 1 * x⁻¹ * Real.exp (-t^2) := by
  have hl : 1 ≤ ‖line t‖ := by simpa using re_le_norm (line t)
  rw [lineWeight,norm_mul,norm_div,Complex.norm_cpow_eq_rpow_re_of_pos xp,neg_re,re_line,
    Real.rpow_neg_one]
  apply (mul_le_mul_of_nonneg_right (div_le_self (norm_nonneg _) hl) (by positivity)).trans_eq
  rw [exp_sq,re_line,show (line t).im=t by simp [line],one_pow,sub_eq_add_neg,Real.exp_add]
  ring

theorem arguments (hk : κ ≤ 1) (hz : |z.re| < 1) (t : ℝ) :
    (1/2 ≤ (base κ+line t+z).re ∧ (base κ+line t+z).re ≤ 7/2) ∧
    (1/2 ≤ (base κ+line t-z).re ∧ (base κ+line t-z).re ≤ 7/2) := by
  have k : (κ:ℝ) ≤ 1 := by exact_mod_cast hk
  obtain ⟨l,r⟩ := abs_lt.mp hz
  simp [base];constructor <;> constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) κ]

theorem product_deriv (hk : κ ≤ 1) (x : ℝ) (hz : |z.re| < 1) (t : ℝ) :
    HasDerivAt (fun z => product κ x z t) (productDeriv κ x z t) z := by
  obtain ⟨⟨l,_⟩,⟨r,_⟩⟩ := arguments hk hz t
  have g := (analytic_gamma ((by norm_num : (0:ℝ)<1/2).trans_le l)).differentiableAt.hasDerivAt
  have h := (analytic_gamma ((by norm_num : (0:ℝ)<1/2).trans_le r)).differentiableAt.hasDerivAt
  have a := g.comp z ((hasDerivAt_id' z).const_add (base κ+line t))
  have b := h.comp z ((hasDerivAt_id' z).const_sub (base κ+line t))
  simpa only [product,productDeriv,Function.comp_def,Pi.mul_apply,mul_one] using!
    (a.mul b).const_mul (lineWeight x t)

theorem product_cont (hk : κ ≤ 1) (xp : 0 < x) (hz : |z.re| < 1) :
    Continuous (product κ x z) ∧ Continuous (productDeriv κ x z) := by
  have a {p : ℝ → ℂ} (c : Continuous p) (l : ∀ t, 1/2 ≤ (p t).re) :
      Continuous (fun t => Gammaℝ (p t)) ∧ Continuous (fun t => deriv Gammaℝ (p t)) := by
    have h t := analytic_gamma ((by norm_num : (0:ℝ)<1/2).trans_le (l t))
    exact ⟨continuous_iff_continuousAt.mpr (fun t =>
      (h t).continuousAt.comp c.continuousAt),continuous_iff_continuousAt.mpr (fun t =>
      (h t).deriv.continuousAt.comp c.continuousAt)⟩
  have lc : Continuous line := by unfold line;fun_prop
  obtain ⟨p,p'⟩ := a ((continuous_const.add lc).add continuous_const)
    (fun t => (arguments hk hz t).1.1)
  obtain ⟨n,n'⟩ := a ((continuous_const.add lc).sub continuous_const)
    (fun t => (arguments hk hz t).2.1)
  exact ⟨(lineWeight_cont xp).mul (p.mul n),
    (lineWeight_cont xp).mul ((p'.mul n).add (p.mul (n'.mul continuous_const)))⟩

theorem product_bounds (hk : κ ≤ 1) (xp : 0 < x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, |z.re| < 1 → ∀ t : ℝ,
      ‖product κ x z t‖ ≤ B * Real.exp (-t^2) ∧
      ‖productDeriv κ x z t‖ ≤ B * Real.exp (-t^2) := by
  obtain ⟨G,g,b⟩ := gamma_strip
  refine ⟨Real.exp 1*x⁻¹*(G*G+G*G),by positivity,?_⟩
  intro z hz t
  obtain ⟨⟨l,u⟩,⟨l',u'⟩⟩ := arguments hk hz t
  obtain ⟨p,p'⟩ := b _ l u
  obtain ⟨n,n'⟩ := b _ l' u'
  have a {v : ℂ} (e : ‖v‖ ≤ G*G+G*G) :
      ‖lineWeight x t * v‖ ≤ Real.exp 1*x⁻¹*(G*G+G*G)*Real.exp (-t^2) := by
    rw [norm_mul]
    exact (mul_le_mul (lineWeight_bound xp t) e (norm_nonneg _) (by positivity)).trans_eq (by ring)
  constructor
  · apply a
    rw [norm_mul]
    exact (mul_le_mul p n (norm_nonneg _) g).trans (le_add_of_nonneg_right (by positivity))
  apply a
  apply (norm_add_le ..).trans
  simp only [norm_mul,norm_neg,norm_one,mul_one]
  exact add_le_add (mul_le_mul p' n (norm_nonneg _) g) (mul_le_mul p n' (norm_nonneg _) g)

theorem product_analytic (hk : κ ≤ 1) (xp : 0 < x) (hz : |z.re| < 1) :
    AnalyticAt ℂ (fun w => ∫ t : ℝ, product κ x w t) z := by
  let U := {w : ℂ | |w.re| < 1}
  have op : IsOpen U := isOpen_lt Complex.continuous_re.abs continuous_const
  obtain ⟨C,c,h⟩ := product_bounds hk xp
  have gi : Integrable (fun t : ℝ => C * Real.exp (-t^2)) := by
    simpa using (integrable_exp_neg_mul_sq (b:=1) zero_lt_one).const_mul C
  apply DifferentiableOn.analyticAt (s:=U) _ (op.mem_nhds hz)
  intro w hw
  have me : ∀ᶠ y in 𝓝 w, AEStronglyMeasurable (product κ x y) volume := by
    filter_upwards [op.mem_nhds hw] with y hy
    exact (product_cont hk xp hy).1.aestronglyMeasurable
  obtain ⟨cc,dc⟩ := product_cont hk xp hw
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=product κ x)
    (F':=productDeriv κ x) (op.mem_nhds hw) me
    (gi.mono' cc.aestronglyMeasurable (.of_forall (fun t => (h w hw t).1)))
    dc.aestronglyMeasurable (.of_forall (fun t y hy => (h y hy t).2)) gi
    (.of_forall (fun t y hy => product_deriv hk x hy t))
  exact d.2.differentiableAt.differentiableWithinAt

theorem second_product (κ : ℕ) (x : ℝ) (z : ℂ) :
    secondMellin κ z x = (2*(Real.pi:ℂ))⁻¹ * (pol z * ((Gammaℝ (base κ+z))⁻¹)^2) *
      ∫ t : ℝ, product κ x z t := by
  have e (t : ℝ) : secondKernel κ z t * (x:ℂ)^(-line t) =
      (pol z * ((Gammaℝ (base κ+z))⁻¹)^2) * product κ x z t := by
    rw [secondKernel,second,product,lineWeight]
    ring
  simp_rw [secondMellin,e,integral_const_mul]
  ring

theorem mellin_analytic (hk : κ ≤ 1) (xp : 0 < x) (hz : |z.re| < 1) :
    AnalyticAt ℂ (fun w => secondMellin κ w x) z := by
  have hg := (differentiable_Gammaℝ_inv.analyticAt (base κ+z)).comp
    (show AnalyticAt ℂ (fun w => base κ+w) z by fun_prop)
  have p : AnalyticAt ℂ pol z := by unfold pol;fun_prop
  simp_rw [second_product]
  exact (analyticAt_const.mul (p.mul (hg.pow 2))).mul (product_analytic hk xp hz)

end YoungWu.Band
end

-- BandAngular
section
open Complex MeasureTheory

namespace YoungWu.Band

variable {κ : ℕ} {x a b σ : ℝ} {z w : ℂ}

noncomputable def smooth (κ : ℕ) (z w : ℂ) : ℂ :=
  exp (2*z^2) * second κ z w

noncomputable def radial (κ : ℕ) (z : ℂ) (x : ℝ) (w : ℂ) : ℂ :=
  smooth κ z w * (x:ℂ)^(-w)

noncomputable def tiltMellin (κ : ℕ) (x : ℝ) (z : ℂ) : ℂ :=
  exp (2*z^2) * secondMellin κ z x

theorem smooth_eq (κ : ℕ) (z w : ℂ) :
    smooth κ z w = exp (z^2) * regular κ (-z) * (exp (w^2)/w) *
      (Gammaℝ (base κ+w+z) * Gammaℝ (base κ+w-z)) := by
  rw [smooth,second,regular,damp,invFactor,pol_neg,neg_sq,sub_neg_eq_add,
    two_mul,Complex.exp_add];ring

private theorem argument_interval (hk : κ ≤ 1) (hz : |z.re| ≤ 1/2)
    (ha : a ≤ w.re) (hb : w.re ≤ b) :
    (a ≤ (base κ+w+z).re ∧ (base κ+w+z).re ≤ b+2) ∧
    (a ≤ (base κ+w-z).re ∧ (base κ+w-z).re ≤ b+2) := by
  obtain ⟨l,r⟩ := abs_le.mp hz
  have ub : (κ:ℝ) ≤ 1 := by exact_mod_cast hk
  have lb := Nat.cast_nonneg (α:=ℝ) κ
  simp [base]
  constructor <;> constructor <;> linarith

set_option maxHeartbeats 450000 in
theorem smooth_analytic (hk : κ ≤ 1) (hz : |z.re| ≤ 1/2) (hw : 0 < w.re) :
    AnalyticAt ℂ (smooth κ z) w := by
  have wn : w ≠ 0 := by intro e;simp [e] at hw
  obtain ⟨⟨p,_⟩,⟨m,_⟩⟩ := argument_interval hk hz (w:=w) le_rfl le_rfl
  have compΓ (g : ℂ → ℂ) (f : AnalyticAt ℂ g w) (x : 0 < (g w).re) :
      AnalyticAt ℂ (fun u => Gammaℝ (g u)) w := (analytic_gamma x).comp f
  have hp := compΓ (fun u => base κ+u+z) (by fun_prop) (hw.trans_le p)
  have hm := compΓ (fun u => base κ+u-z) (by fun_prop) (hw.trans_le m)
  have e : AnalyticAt ℂ (fun u : ℂ => exp (u^2)) w := by fun_prop
  rw [show smooth κ z = _ from funext (smooth_eq κ z)]
  have cc : AnalyticAt ℂ (fun _ : ℂ => exp (z^2) * regular κ (-z)) w := analyticAt_const
  exact (cc.mul (e.div analyticAt_id wn)).mul (hp.mul hm)

theorem radial_analytic (hk : κ ≤ 1) (hz : |z.re| ≤ 1/2) (xp : 0 < x) (hw : 0 < w.re) :
    AnalyticAt ℂ (radial κ z x) w := by
  have c : AnalyticAt ℂ (fun u : ℂ => (x:ℂ)^(-u)) w := by
    simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr xp.ne')]
    fun_prop
  exact (smooth_analytic hk hz hw).mul c

theorem smooth_bound (hk : κ ≤ 1) (ap : 0 < a) (ab : a ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {z w : ℂ}, |z.re| ≤ 1/2 → a ≤ w.re → w.re ≤ b →
      ‖smooth κ z w‖ ≤ C * Real.exp (-z.im^2) * Real.exp (-w.im^2) := by
  obtain ⟨G,g,h⟩ := gammaR_strip_bound ap (b:=b+2) (by linarith)
  obtain ⟨B,c,f⟩ := regular_bound hk
  refine ⟨Real.exp 1 * B * (Real.exp (b^2)/a) * (G*G),by positivity,?_⟩
  intro z w hz la ub
  have ez : ‖exp (z^2)‖ ≤ Real.exp 1 * Real.exp (-z.im^2) := by
    rw [exp_sq,← Real.exp_add]
    have k := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs] at k
    exact Real.exp_le_exp.mpr (by linarith)
  have ew : ‖exp (w^2)‖ ≤ Real.exp (b^2) * Real.exp (-w.im^2) := by
    rw [exp_sq,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [pow_le_pow_left₀ (ap.le.trans la) ub 2])
  have fr := f (-z) (by rw [neg_re,abs_neg];linarith)
  have nn : a ≤ ‖w‖ := la.trans (re_le_norm _)
  obtain ⟨⟨l,r⟩,⟨s,t⟩⟩ := argument_interval hk hz la ub
  have p := h _ l r
  have q := h _ s t
  simp only [smooth_eq,norm_mul,norm_div]
  calc
    _ ≤ Real.exp 1 * Real.exp (-z.im^2) * B *
        (Real.exp (b^2) * Real.exp (-w.im^2)/a) * (G*G) := by gcongr
    _ = _ := by ring

theorem radial_bound (hk : κ ≤ 1) (ap : 0 < a) (ab : a ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {z : ℂ}, |z.re| ≤ 1/2 → ∀ {x : ℝ}, 0 < x →
      ∀ σ t : ℝ, a ≤ σ → σ ≤ b → ‖radial κ z x (vertical σ t)‖ ≤
        C * Real.exp (-z.im^2) * x^(-σ) * Real.exp (-t^2) := by
  obtain ⟨C,c,h⟩ := smooth_bound hk ap ab
  refine ⟨C,c,?_⟩
  intro z hz x xp σ t la ub
  have hw := h (w:=vertical σ t) hz (by simpa using la) (by simpa using ub)
  rw [vertical_im] at hw
  rw [radial,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos xp,neg_re,vertical_re]
  exact (mul_le_mul_of_nonneg_right hw (Real.rpow_pos_of_pos xp _).le).trans_eq (by ring)

theorem radial_integrable (hk : κ ≤ 1) (hz : |z.re| ≤ 1/2) (xp : 0 < x) (sp : 0 < σ) :
    Integrable fun t : ℝ => radial κ z x (vertical σ t) := by
  obtain ⟨C,c,h⟩ := radial_bound hk sp le_rfl
  have vc : Continuous (vertical σ) := by unfold vertical;fun_prop
  have rc : Continuous (fun t : ℝ => radial κ z x (vertical σ t)) :=
    continuous_iff_continuousAt.mpr fun t => (radial_analytic hk hz xp
      (show 0 < (vertical σ t).re by simpa using sp)).continuousAt.comp vc.continuousAt
  have gi : Integrable (fun t : ℝ => Real.exp (-t^2)) := by
    simpa using (integrable_exp_neg_mul_sq (b:=1) zero_lt_one)
  exact (gi.const_mul (C*Real.exp (-z.im^2)*x^(-σ))).mono' rc.aestronglyMeasurable
    (.of_forall fun t => h hz xp σ t le_rfl le_rfl)

theorem radial_move (hk : κ ≤ 1) (hz : |z.re| ≤ 1/2) (xp : 0 < x)
    (ap : 0 < a) (ab : a ≤ b) :
    (∫ t : ℝ, radial κ z x (vertical b t)) = ∫ t : ℝ, radial κ z x (vertical a t) := by
  obtain ⟨C,c,h⟩ := radial_bound hk ap ab
  refine mellin_regular_shift ab _ (fun w l _ => radial_analytic hk hz xp (ap.trans_le l))
    (radial_integrable hk hz xp ap) (radial_integrable hk hz xp (ap.trans_le ab))
    (C*Real.exp (-z.im^2)*max (x^(-a)) (x^(-b))) ?_
  intro σ t l r _
  apply (h hz xp σ t l r).trans
  have m : x^(-σ) ≤ max (x^(-a)) (x^(-b)) := by
    rcases le_total 1 x with big|small
    · exact le_max_of_le_left (Real.rpow_le_rpow_of_exponent_le big (by linarith))
    exact le_max_of_le_right (Real.rpow_le_rpow_of_exponent_ge xp small (by linarith))
  have e := Real.exp_le_exp.mpr (show -t^2 ≤ -(1/2)*t^2 by nlinarith [sq_nonneg t])
  exact mul_le_mul (mul_le_mul_of_nonneg_left m (by positivity)) e (by positivity) (by positivity)

theorem radial_eq (hk : κ ≤ 1) (hz : |z.re| ≤ 1/2) (xp : 0 < x) (sp : 0 < σ) :
    tiltMellin κ x z = (2*(Real.pi:ℂ))⁻¹ * ∫ t : ℝ, radial κ z x (vertical σ t) := by
  have e : (∫ t : ℝ, radial κ z x (vertical 1 t)) = ∫ t : ℝ, radial κ z x (vertical σ t) := by
    rcases le_total σ 1 with l|r
    · exact radial_move hk hz xp sp l
    exact (radial_move hk hz xp one_pos r).symm
  rw [← e]
  have v (t : ℝ) : vertical 1 t = line t := by simp [vertical,line]
  simp_rw [tiltMellin,secondMellin,secondKernel,radial,smooth,v,mul_assoc]
  rw [integral_const_mul]
  ring

theorem tilt_bound (hk : κ ≤ 1) (sp : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {z : ℂ}, |z.re| ≤ 1/2 → ∀ {x : ℝ}, 0 < x →
      ‖tiltMellin κ x z‖ ≤ C * x^(-σ) * Real.exp (-z.im^2) := by
  obtain ⟨C,c,h⟩ := radial_bound hk sp le_rfl
  have gi : Integrable (fun t : ℝ => Real.exp (-t^2)) := by
    simpa using (integrable_exp_neg_mul_sq (b:=1) zero_lt_one)
  have gn : 0 ≤ ∫ t : ℝ, Real.exp (-t^2) := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨‖(2*(Real.pi:ℂ))⁻¹‖ * C * (∫ t : ℝ, Real.exp (-t^2)),by positivity,?_⟩
  intro z hz x xp
  have b := norm_integral_le_of_norm_le (gi.const_mul (C*Real.exp (-z.im^2)*x^(-σ)))
    (.of_forall fun t => h hz xp σ t le_rfl le_rfl)
  rw [integral_const_mul] at b
  rw [radial_eq hk hz xp sp,norm_mul]
  exact (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans_eq (by ring)

end YoungWu.Band

open Complex MeasureTheory Set Filter

namespace YoungWu.Band

structure Strip (F : ℂ → ℂ) : Prop where
  analytic : ∀ z : ℂ, |z.re| ≤ 1/2 → AnalyticAt ℂ F z
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |z.re| ≤ 1/2 → ‖F z‖ ≤ C*Real.exp (-z.im^2)

noncomputable def avg (a : ℝ) (F : ℂ → ℂ) : ℂ :=
  (2*(Real.pi:ℂ))⁻¹ * ∫ t : ℝ, F (vertical a t)

noncomputable def high (T δ : ℝ) (F : ℂ → ℂ) : ℂ :=
  -avg (-δ) (fun z => ((T:ℂ)^(2*z)*F z)/z)

noncomputable def low (T δ : ℝ) (F : ℂ → ℂ) : ℂ :=
  avg δ (fun z => ((T:ℂ)^(2*z)*F z)/z)

noncomputable def angular (T₀ T₁ : ℝ) (F : ℂ → ℂ) : ℂ :=
  avg 0 (fun z => window T₀ T₁ z * F z)

variable {F G : ℂ → ℂ} {a b T T₀ T₁ δ : ℝ}

theorem Strip.const_mul (s : Strip F) (c : ℂ) : Strip (fun z => c * F z) := by
  obtain ⟨D,d,h⟩ := s.bound
  refine ⟨fun z hz => analyticAt_const.mul (s.analytic z hz),‖c‖*D,by positivity,?_⟩
  intro z hz
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h z hz) (norm_nonneg _)

theorem Strip.mul (s : Strip F) (r : Strip G) : Strip (fun z => F z * G z) := by
  obtain ⟨D,d,h⟩ := s.bound
  obtain ⟨E,e,g⟩ := r.bound
  refine ⟨fun z hz => (s.analytic z hz).mul (r.analytic z hz),D*E,by positivity,?_⟩
  intro z hz
  have hu : ‖F z‖ ≤ D := (h z hz).trans (mul_le_of_le_one_right d
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))))
  rw [norm_mul,mul_assoc]
  exact mul_le_mul hu (g z hz) (norm_nonneg _) d

theorem Strip.power (s : Strip F) (tp : 0 < T) (c : ℝ) :
    Strip (fun z => (T:ℂ)^((c:ℂ)*z)*F z) := by
  obtain ⟨D,d,h⟩ := s.bound
  let B := Real.exp (|Real.log T*c|)
  have ca (z : ℂ) : AnalyticAt ℂ (fun w : ℂ => (T:ℂ)^((c:ℂ)*w)) z := by
    simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr tp.ne')]
    fun_prop
  refine ⟨fun z hz => (ca z).mul (s.analytic z hz),B*D,by unfold B;positivity,?_⟩
  intro z hz
  have p : ‖(T:ℂ)^((c:ℂ)*z)‖ ≤ B := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr tp.ne'),
      ← Complex.ofReal_log tp.le,Complex.norm_exp,← mul_assoc,← Complex.ofReal_mul,
      mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  rw [norm_mul,mul_assoc]
  exact mul_le_mul p (h z hz) (norm_nonneg _) (Real.exp_pos _).le

theorem Strip.tilt (s : Strip F) (tp : 0 < T) :
    Strip (fun z => (T:ℂ)^(2*z)*F z) := by
  simpa only [Complex.ofReal_ofNat] using s.power tp 2

theorem Strip.vertical_int (s : Strip F) (ha : |a| ≤ 1/2) :
    Integrable fun t : ℝ => F (vertical a t) := by
  obtain ⟨C,c,h⟩ := s.bound
  have cont : Continuous (fun t : ℝ => F (vertical a t)) := by
    have cv : Continuous (vertical a) := by unfold vertical;fun_prop
    exact continuous_iff_continuousAt.mpr fun t =>
      (s.analytic _ (by simpa using ha : |(vertical a t).re| ≤ 1/2)).continuousAt.comp cv.continuousAt
  have gi : Integrable (fun t : ℝ => C * Real.exp (-t^2)) := by
    simpa using (integrable_exp_neg_mul_sq (b:=1) zero_lt_one).const_mul C
  exact gi.mono' cont.aestronglyMeasurable (.of_forall fun t => by
    simpa only [vertical_im] using h (vertical a t) (by simpa using ha))

theorem Strip.pole_int (s : Strip F) (ha : |a| ≤ 1/2) (an : a ≠ 0) :
    Integrable fun t : ℝ => F (vertical a t)/vertical a t := by
  have ca : Continuous (fun t => (vertical a t)⁻¹) := by
    have cv : Continuous (vertical a) := by unfold vertical;fun_prop
    exact cv.inv₀ (fun t h => an (by simpa using congrArg Complex.re h))
  simp only [div_eq_mul_inv]
  refine (s.vertical_int ha).mul_bdd ca.aestronglyMeasurable (c := |a|⁻¹) (.of_forall fun t => ?_)
  rw [norm_inv]
  exact inv_anti₀ (abs_pos.mpr an) (by simpa using abs_re_le_norm (vertical a t))

theorem Strip.move (s : Strip F) (ab : a ≤ b) (ha : -(1/2) ≤ a) (hb : b ≤ 1/2) :
    avg b F = avg a F := by
  obtain ⟨C,c,h⟩ := s.bound
  have inb {x : ℝ} (l : a ≤ x) (r : x ≤ b) : |x| ≤ 1/2 :=
    abs_le.mpr ⟨ha.trans l,r.trans hb⟩
  unfold avg;congr 1
  refine mellin_regular_shift ab F (fun z l r => s.analytic z (inb l r))
    (s.vertical_int (inb le_rfl ab)) (s.vertical_int (inb ab le_rfl)) C ?_
  intro x t l r _
  apply (h (vertical x t) (by simpa using inb l r)).trans
  rw [vertical_im]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])) c

theorem Strip.cross (s : Strip F) (ha : -(1/2) ≤ a) (la : a < 0)
    (hb : b ≤ 1/2) (lb : 0 < b) :
    avg b (fun z => F z/z) = F 0 + avg a (fun z => F z/z) := by
  obtain ⟨C,c,h⟩ := s.bound
  have inb {x : ℝ} (l : a ≤ x) (r : x ≤ b) : |x| ≤ 1/2 :=
    abs_le.mpr ⟨ha.trans l,r.trans hb⟩
  have ab := la.le.trans lb.le
  have l := s.pole_int (inb le_rfl ab) la.ne
  have r := s.pole_int (inb ab le_rfl) lb.ne'
  have e := mellin_strip_shift_decay la lb 0 F (fun z i j => s.analytic z (inb i j))
    (by simpa using l) (by simpa using r) 1 one_pos C (by
      intro x t i j ht
      simp only [Nat.zero_add,pow_one,norm_div,neg_one_mul]
      have n : 1 ≤ ‖vertical x t‖ := ht.trans (by simpa using abs_im_le_norm (vertical x t))
      apply (div_le_self (norm_nonneg _) n).trans
      simpa using h (vertical x t) (by simpa using inb i j))
  simp only [Nat.zero_add,pow_one,Nat.factorial_zero,Nat.cast_one,div_one,iteratedDeriv_zero] at e
  have pn : (2*(Real.pi:ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [avg,avg,e,mul_add,inv_mul_cancel_left₀ pn]

theorem Strip.high_low (s : Strip F) (tp : 0 < T) (dp : 0 < δ) (ds : δ ≤ 1/2) :
    high T δ F = F 0 - low T δ F := by
  have h := (s.tilt tp).cross (a := -δ) (by linarith) (by linarith) ds dp
  simp only [mul_zero,cpow_zero,one_mul] at h
  unfold high low
  rw [h];ring

theorem Strip.high_same (s : Strip F) (tp : 0 < T) (dp : 0 < δ) (ds : δ ≤ 1/2) :
    high T δ F = high T (1/2) F := by
  have h := (s.tilt tp).cross (a := -δ) (by linarith) (by linarith)
    (b := 1/2) le_rfl (by norm_num)
  have k := (s.tilt tp).cross (a := -(1/2)) le_rfl (by norm_num)
    (b := 1/2) le_rfl (by norm_num)
  exact congrArg Neg.neg (add_left_cancel (h.symm.trans k))

end YoungWu.Band

namespace YoungWu.Band
open Filter

variable {F : ℂ → ℂ} {T₀ T₁ : ℝ}

noncomputable def rise (T : ℝ) (z : ℂ) : ℂ := (T:ℂ)^(2*z)
noncomputable def divided (T₀ T₁ : ℝ) : ℂ → ℂ :=
  dslope (fun z => rise T₁ z - rise T₀ z) 0

theorem divided_holomorphic (h₀ : 0 < T₀) (h₁ : 0 < T₁) (z : ℂ) :
    AnalyticAt ℂ (divided T₀ T₁) z := by
  have an (T : ℝ) (h : 0 < T) : AnalyticAt ℂ (rise T) z := by
    unfold rise
    simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h.ne')]
    fun_prop
  exact ((an _ h₁).sub (an _ h₀)).dslope _

theorem divided_eq (T₀ T₁ : ℝ) {z : ℂ} (nz : z ≠ 0) :
    divided T₀ T₁ z = window T₀ T₁ z := by
  rw [divided,dslope_of_ne _ nz,slope_def_field]
  simp [rise,window]

theorem Strip.divided (s : Strip F) (h₀ : 0 < T₀) (h₁ : 0 < T₁) :
    Strip (fun z => Band.divided T₀ T₁ z * F z) := by
  obtain ⟨A,a,ha⟩ := (s.tilt h₀).bound
  obtain ⟨B,b,hb⟩ := (s.tilt h₁).bound
  let g := fun z => Band.divided T₀ T₁ z * F z
  have hol (z : ℂ) (hz : |z.re| ≤ 1/2) : AnalyticAt ℂ g z :=
    (divided_holomorphic h₀ h₁ z).mul (s.analytic z hz)
  let K := (Icc (-(1/2):ℝ) (1/2)) ×ℂ Icc (-1) 1
  have comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have cont : ContinuousOn g K := by
    intro z hz
    exact (hol z (abs_le.mpr hz.1)).continuousAt.continuousWithinAt
  obtain ⟨E,hE⟩ := comp.exists_bound_of_continuousOn cont
  refine ⟨hol,max (B+A) (|E| * Real.exp 1), (by positivity),?_⟩
  intro z hz
  rcases le_total 1 |z.im| with large|small
  · have n : 1 ≤ ‖z‖ := large.trans (abs_im_le_norm _)
    have zn : z ≠ 0 := norm_pos_iff.mp (one_pos.trans_le n)
    rw [divided_eq _ _ zn,window,div_mul_eq_mul_div,sub_mul,norm_div]
    apply (div_le_self (norm_nonneg _) n).trans
    apply (norm_sub_le ..).trans
    apply (add_le_add (hb z hz) (ha z hz)).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le
  have k : z ∈ K := ⟨abs_le.mp hz,abs_le.mp small⟩
  have e := (hE z k).trans (le_abs_self E)
  have low : 1 ≤ Real.exp (1 + -z.im^2) := Real.one_le_exp_iff.mpr (by
    have hh := pow_le_pow_left₀ (abs_nonneg _) small 2
    rw [sq_abs,one_pow] at hh; linarith)
  apply e.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le)
  rw [mul_assoc,← Real.exp_add]
  exact le_mul_of_one_le_right (abs_nonneg _) low

theorem Strip.angular_eq (s : Strip F) (h₀ : 0 < T₀) (h₁ : 0 < T₁) :
    angular T₀ T₁ F = high T₀ (1/2) F - high T₁ (1/2) F := by
  let G := fun z => Band.divided T₀ T₁ z * F z
  have d : angular T₀ T₁ F = avg 0 G := by
    simp only [angular,avg];congr 1
    have nz : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff];simp
    apply integral_congr_ae
    filter_upwards [nz] with t ht
    have nn : vertical 0 t ≠ 0 := fun e => ht (by simpa using congrArg Complex.im e)
    dsimp only [G]
    rw [divided_eq _ _ nn]
  let a : ℝ := -(1/2)
  have an : a ≠ 0 := by unfold a;norm_num
  have ha : |a| ≤ 1/2 := by unfold a;norm_num
  have l := (s.tilt h₀).pole_int ha an
  have r := (s.tilt h₁).pole_int ha an
  have eq (t : ℝ) : G (vertical a t) =
      (T₁:ℂ)^(2*vertical a t) * F (vertical a t) / vertical a t -
      (T₀:ℂ)^(2*vertical a t) * F (vertical a t) / vertical a t := by
    have nn : vertical a t ≠ 0 := fun e => an (by simpa using congrArg Complex.re e)
    dsimp only [G];rw [divided_eq _ _ nn,window];ring
  rw [d,show avg 0 G = avg a G from
    (s.divided h₀ h₁).move (a:=a) (b:=0) (by unfold a;norm_num) le_rfl (by norm_num)]
  rw [avg]
  simp_rw [eq]
  rw [integral_sub r l]
  dsimp only [high,avg,a]
  ring

end YoungWu.Band
end

-- BandProjection
section
open Complex MeasureTheory Finset
open scoped Classical

namespace YoungWu.Band

variable {q p : ℕ} [NeZero q] [Fact p.Prime] {χ : DirichletCharacter ℂ q}
  {κ : ℕ} {x T₀ T₁ T δ : ℝ}

noncomputable def tilt (κ : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  exp (2*z^2) * secondKernel κ z t

noncomputable def secondRow (χ : DirichletCharacter ℂ q) (κ : ℕ)
    (u : ℝ) (v : ℕ × ℕ) : ℂ :=
  shiftedTerm (fun n => χ (n:ZMod q)) (fun n => χ⁻¹ (n:ZMod q))
    (fun m n => ((m*n:ℕ):ℝ)/(q:ℝ)) (tilt κ) u v

theorem tilt_weight (κ : ℕ) (z : ℂ) (x : ℝ) :
    kernelIntegral (tilt κ) z x = exp (2*z^2) * secondMellin κ z x := by
  simp only [kernelIntegral,tilt,secondMellin,mul_assoc]
  rw [integral_const_mul];ring

omit [NeZero q] in
theorem secondRow_eq (χ : DirichletCharacter ℂ q) (κ : ℕ) (u : ℝ) (v : ℕ × ℕ) :
    secondRow χ κ u v = exp (2*(vertical 0 u)^2) *
      (χ (v.1:ZMod q) * χ⁻¹ (v.2:ZMod q) *
        secondTerm q κ (vertical 0 u) v.1 v.2) := by
  rw [secondRow,shiftedTerm,tilt_weight,secondTerm];ring

set_option maxHeartbeats 700000 in
theorem second_damped (χ : DirichletCharacter ℂ q) (hk : κ ≤ 1) :
    Damped (secondRow χ κ) := by
  obtain ⟨C,c,h⟩ := second_bound hk
  refine damped_of_kernel (fun n => χ (n:ZMod q)) (fun n => χ⁻¹ (n:ZMod q))
    (fun m n => ((m*n:ℕ):ℝ)/(q:ℝ)) (tilt κ)
    (by
      intro m n hm hn
      apply div_pos (Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)))
      have qp : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
      positivity) ((q:ℂ)^line 0)
    (fun m n hm hn => hurwitz_second_scale m n q hm hn (line 0))
    (cost_sum _ _ _ _ (characters χ) (characters χ⁻¹)) ?_ ?_ c ?_
  · intro z hz
    exact continuous_const.mul (second_continuous κ continuous_const continuous_id (fun _ => hz))
  · intro t
    have cv : Continuous (fun u : ℝ => vertical 0 u) := by unfold vertical;fun_prop
    exact (show Continuous (fun u => exp (2*(vertical 0 u)^2)) by fun_prop).mul
      (second_continuous κ cv continuous_const (fun _ => by simp))
  intro u t
  rw [tilt,norm_mul]
  apply (mul_le_mul_of_nonneg_left (h _ (vertical_re 0 u) t) (norm_nonneg _)).trans_eq
  have he : ((2:ℂ)*(vertical 0 u)^2).re = -2*u^2 := by
    rw [two_mul,add_re,re_sq,vertical_re,vertical_im];ring
  rw [vertical_im,Complex.norm_exp,he]
  rw [show -2*u^2= -u^2 + -(u^2) by ring,Real.exp_add,Real.exp_neg]
  have pe := (Real.exp_pos (u^2)).ne'
  field_simp <;> ring

theorem square_sum {ι : Type} {f : ι → ℂ} {a : ℂ} (h : HasSum f a) :
    HasSum (fun v : ι × ι => f v.1 * f v.2) (a^2) := by
  rw [sq]
  exact h.mul h (summable_mul_of_summable_norm h.summable.norm h.summable.norm)

set_option maxHeartbeats 700000 in
theorem second_projection (hχ : χ.IsPrimitive) (hn : χ ≠ 1) (h₀ : 0 < T₀) (h₁ : 0 < T₁) :
    HasSum (fun v : (ℕ × ℕ) × (ℕ × ℕ) =>
      (2*(Real.pi:ℂ))⁻¹ * ∫ t : ℝ, window T₀ T₁ (vertical 0 t) *
        (secondRow χ (parity χ) t v.1 * secondRow χ (parity χ) t v.2))
      (projection T₀ T₁ χ) := by
  have hk : parity χ ≤ 1 := by unfold parity;split <;> decide
  have d := second_damped χ hk
  refine (d.mul d).project (S := fun t =>
    exp (4*(vertical 0 t)^2) * amplitude χ (vertical 0 t)^2) ?_ h₀ h₁
  intro t
  have b := (square_sum (second_afe hχ hn (vertical_re 0 t))).mul_left (exp (4*(vertical 0 t)^2))
  apply b.congr_fun
  intro v
  rw [secondRow_eq,secondRow_eq,show 4*(vertical 0 t)^2 =
    2*(vertical 0 t)^2+2*(vertical 0 t)^2 by ring,Complex.exp_add]
  ring

end YoungWu.Band

namespace YoungWu.Band

variable {q p : ℕ} [NeZero q] [Fact p.Prime] {χ : DirichletCharacter ℂ q}
  {κ : ℕ} {x T₀ T₁ T δ : ℝ}

abbrev Pair := ℕ × ℕ
abbrev Quad := Pair × Pair

noncomputable def physical (q κ : ℕ) (v : Pair) (z : ℂ) : ℂ :=
  exp (2*z^2) * secondTerm q κ z v.1 v.2

noncomputable def box (q κ : ℕ) (v : Quad) (z : ℂ) : ℂ :=
  physical q κ v.1 z * physical q κ v.2 z

theorem tilt_strip (hk : κ ≤ 1) (xp : 0 < x) : Strip (tiltMellin κ x) := by
  obtain ⟨C,c,h⟩ := tilt_bound hk one_pos
  refine ⟨?_,C*x^(-(1:ℝ)),by positivity,fun _ hz => h hz xp⟩
  intro z hz
  have e : AnalyticAt ℂ (fun u : ℂ => exp (2*u^2)) z := by fun_prop
  exact e.mul (mellin_analytic hk xp (by linarith))

theorem physical_eq (q κ : ℕ) (v : Pair) (z : ℂ) :
    physical q κ v z = 2 * ((v.1:ℂ)*v.2)^(-(1/2:ℂ)) *
      ((((v.1:ℝ)/v.2:ℝ):ℂ)^(((-1:ℝ):ℂ)*z) * tiltMellin κ (((v.1*v.2:ℕ):ℝ)/q) z) := by
  simp only [physical,secondTerm,tiltMellin,ofReal_div,ofReal_natCast,ofReal_neg,ofReal_one,neg_one_mul]
  ring

theorem physical_strip (hk : κ ≤ 1) (v : Pair) : Strip (physical q κ v) := by
  by_cases e : v.1 = 0 ∨ v.2 = 0
  · have h : physical q κ v = fun _ => 0 := by
      funext z
      rcases e with e|e <;> simp [physical,secondTerm,e]
    rw [h]
    exact ⟨fun _ _ => analyticAt_const,0,le_rfl,by intros;simp⟩
  obtain ⟨l,r⟩ := not_or.mp e
  have pos : 0 < (((v.1*v.2:ℕ):ℝ)/q) :=
    div_pos (Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero l) (Nat.pos_of_ne_zero r)))
      (Nat.cast_pos.mpr (NeZero.pos q))
  have rat : 0 < ((v.1:ℝ)/v.2) := by positivity
  rw [show physical q κ v = _ from funext (physical_eq q κ v)]
  exact (((tilt_strip hk pos).power rat (-1)).const_mul _)

theorem box_strip (hk : κ ≤ 1) (v : Quad) : Strip (box q κ v) :=
  (physical_strip hk v.1).mul (physical_strip hk v.2)

@[simp] theorem physical_zero (q κ : ℕ) (v : Pair) :
    physical q κ v 0 = hurwitzSecondCoefficient q κ v.1 v.2 := by
  simp [physical,secondTerm,hurwitzSecondCoefficient,secondMellin_zero]

theorem box_zero (q κ : ℕ) (v : Quad) :
    box q κ v 0 = hurwitzSecondCoefficient q κ v.1.1 v.1.2 *
      hurwitzSecondCoefficient q κ v.2.1 v.2.2 := by simp [box]

noncomputable def side (q : ℕ) (T : ℝ) (κ : ℕ) (v : Quad) : ℂ :=
  high T (1/2) (box q κ v)

noncomputable def raw (q : ℕ) (T₀ T₁ : ℝ) (κ : ℕ) (v : Quad) : ℂ :=
  side q T₀ κ v - side q T₁ κ v

noncomputable def top (q : ℕ) (v : Quad) : ZMod q :=
  (v.1.1 : ZMod q) * (v.2.1 : ZMod q)

noncomputable def bottom (q : ℕ) (v : Quad) : ZMod q :=
  (v.1.2 : ZMod q) * (v.2.2 : ZMod q)

theorem pair_rows (χ : DirichletCharacter ℂ q) (κ : ℕ) (v : Quad) (t : ℝ) :
    secondRow χ κ t v.1 * secondRow χ κ t v.2 =
      χ (top q v) * χ⁻¹ (bottom q v) * box q κ v (vertical 0 t) := by
  rw [secondRow_eq,secondRow_eq,box,physical,physical,top,bottom,map_mul,map_mul]
  ring

theorem physical_projection (hχ : χ.IsPrimitive) (hn : χ ≠ 1)
    (h₀ : 0 < T₀) (h₁ : 0 < T₁) :
    HasSum (fun v : Quad => χ (top q v)*χ⁻¹ (bottom q v)*raw q T₀ T₁ (parity χ) v)
      (projection T₀ T₁ χ) := by
  have hk : parity χ ≤ 1 := by unfold parity;split <;> decide
  apply (second_projection hχ hn h₀ h₁).congr_fun
  intro v
  have e : raw q T₀ T₁ (parity χ) v = angular T₀ T₁ (box q (parity χ) v) :=
    ((box_strip hk v).angular_eq h₀ h₁).symm
  have point (t : ℝ) : window T₀ T₁ (vertical 0 t) *
      (secondRow χ (parity χ) t v.1 * secondRow χ (parity χ) t v.2) =
      χ (top q v)*χ⁻¹ (bottom q v) *
        (window T₀ T₁ (vertical 0 t) * box q (parity χ) v (vertical 0 t)) := by
    rw [pair_rows];ring
  rw [e,angular,avg]
  simp_rw [point]
  rw [integral_const_mul];ring

noncomputable def pairKernel (p : ℕ) [Fact p.Prime] (v : Quad) (W : ℕ → ℂ) : ℂ :=
  ((p-1:ℕ):ℂ)⁻¹ * primeParityKernel (top p v) (bottom p v) W

theorem average_projection (p : ℕ) [Fact p.Prime] (h₀ : 0 < T₀) (h₁ : 0 < T₁) :
    HasSum (fun v : Quad => pairKernel p v (fun κ => raw p T₀ T₁ κ v))
      (average T₀ T₁ p) := by
  let S := (univ : Finset (DirichletCharacter ℂ p)).erase 1
  have row (χ : DirichletCharacter ℂ p) (mem : χ ∈ S) :=
    physical_projection (prime_primitive (mem_erase.mp mem).1) (mem_erase.mp mem).1 h₀ h₁
  have all := (hasSum_sum row).mul_left (((p-1:ℕ):ℂ)⁻¹)
  apply all.congr_fun
  intro v
  rw [pairKernel,←sum_prime_parity]

end YoungWu.Band
end

-- GlobalEstermannMoment
section
open Complex Finset
open scoped ComplexConjugate FourierTransform
namespace YoungWu

private theorem char_residue_series {p : ℕ} [NeZero p] (χ : DirichletCharacter ℂ p) (s : ℂ) :
    χ.LFunction s=∑ a : ZMod p,χ a*residueL a s := by
  simp only [DirichletCharacter.LFunction,ZMod.LFunction,residueL,mul_sum]
  apply sum_congr rfl;intro a _;ring

set_option maxHeartbeats 160000 in
private theorem unit_parseval {p : ℕ} [Fact p.Prime] (f : ZMod p→ℂ) :
    (∑ χ : DirichletCharacter ℂ p,‖∑ a∈(univ : Finset (ZMod p)).erase 0,χ⁻¹ a*f a‖^2)=
      ((p-1:ℕ):ℝ)*∑ a∈(univ : Finset (ZMod p)).erase 0,‖f a‖^2 := by
  classical
  let S := (univ : Finset (ZMod p)).erase 0
  have conjinv (χ : DirichletCharacter ℂ p) (b : ZMod p) : conj (χ⁻¹ b)=χ b := by
    simpa only [starRingEnd_apply,inv_inv] using (MulChar.star_apply' χ⁻¹ b)
  have orth {a : ZMod p} (ha : a∈S) (b : ZMod p) : (∑ χ : DirichletCharacter ℂ p,χ⁻¹ a*χ b)=
      if a=b then ((p-1:ℕ):ℂ) else 0 := by
    have hz : a≠0 := (mem_erase.mp ha).1
    simpa only [MulChar.inv_apply',Nat.totient_prime (Fact.out : p.Prime)] using
      (DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_iff_ne_zero.mpr hz) b)
  have castNorm (w : ℂ) : ((‖w‖^2:ℝ):ℂ)=w*conj w := by rw [←Complex.normSq_eq_norm_sq,Complex.mul_conj]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,castNorm,Complex.ofReal_natCast,map_sum,map_mul,conjinv,sum_mul,mul_sum]
  conv_lhs => enter [2,χ];rw [sum_comm]
  change (∑ χ : DirichletCharacter ℂ p,∑ a∈S,∑ b∈S,(χ⁻¹ a*f a)*(χ b*conj (f b)))=_
  rw [sum_comm];apply sum_congr rfl;intro a ha;rw [sum_comm]
  have inner (b : ZMod p) : (∑ χ : DirichletCharacter ℂ p,(χ⁻¹ a*f a)*(χ b*conj (f b)))=
      (if a=b then ((p-1:ℕ):ℂ) else 0)*(f a*conj (f b)) := by
    rw [←orth ha b,sum_mul];apply sum_congr rfl;intro χ _;ring
  simp only [inner,ite_mul,zero_mul];simp [ha]

end YoungWu
end

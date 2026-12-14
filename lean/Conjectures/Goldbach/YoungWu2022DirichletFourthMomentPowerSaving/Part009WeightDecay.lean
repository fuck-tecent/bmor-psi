import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part001SymmetricContour
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Conjectures.SieveParity.KuznetsovGeometricSecondMoment
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Totient
import Conjectures.Cuts.Taskaff37cc2582121318628cf4b
import Mathlib.NumberTheory.LSeries.SumCoeff

-- WeightDecay
section
open Complex MeasureTheory
namespace YoungWu

noncomputable def weightNumerator (κ : ℕ) (y : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (z^2)*(Gammaℝ (1/2+z+κ)/Gammaℝ (1/2+(κ:ℂ)))^4*(y:ℂ)^(-z)

noncomputable def weightIntegrand (κ : ℕ) (y : ℝ) (z : ℂ) : ℂ :=
  weightNumerator κ y z/z

lemma weightNumerator_analytic {κ : ℕ} {y : ℝ} (hy : 0 < y) {z : ℂ} (hz : -(1/2)<z.re) :
    AnalyticAt ℂ (weightNumerator κ y) z := by
  have hpos : 0 < (1/2+z+(κ:ℂ)).re := by simp; have := Nat.cast_nonneg (α := ℝ) κ; linarith
  let u (w : ℂ) := 1/2+w+(κ:ℂ)
  have hG : AnalyticAt ℂ Gammaℝ (u z) := by
    simpa only [Pi.inv_def,inv_inv] using (differentiable_Gammaℝ_inv.analyticAt (1/2+z+(κ:ℂ))).inv
      (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hpos))
  have hf : AnalyticAt ℂ u z := by dsimp [u]; fun_prop
  have hD := ((hG.comp hf).div (analyticAt_const (v := Gammaℝ (1/2+(κ:ℂ))))
    (Gammaℝ_ne_zero_of_re_pos (by simp; positivity))).pow 4
  have hpow : AnalyticAt ℂ (fun w : ℂ => (y:ℂ)^(-w)) z := by
    simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')]
    fun_prop
  exact ((show AnalyticAt ℂ (fun w : ℂ => Complex.exp (w^2)) z by fun_prop).mul hD).mul hpow

theorem weight_strip_bound (κ : ℕ) {a b δ : ℝ} (ha : -(1/2)<a) (hab : a ≤ b) (hδ : 0<δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {y : ℝ}, 0 < y → ∀ x t : ℝ, a ≤ x → x ≤ b → δ ≤ ‖vertical x t‖ →
      ‖weightIntegrand κ y (vertical x t)‖ ≤ C*y^(-x)*Real.exp (-t^2) := by
  obtain ⟨G,hG,hΓ⟩ := gammaR_strip_bound (a := 1/2+a+(κ:ℝ)) (b := 1/2+b+(κ:ℝ))
    (by have := Nat.cast_nonneg (α := ℝ) κ; linarith) (by linarith)
  let H := (G/‖Gammaℝ (1/2+(κ:ℂ))‖)^4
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
  have h2 : (‖Gammaℝ (1/2+z+(κ:ℂ))‖/‖Gammaℝ (1/2+(κ:ℂ))‖)^4 ≤ H := by
    dsimp only [H]; gcongr
    exact hΓ _ (by simp [z]; linarith) (by simp [z]; linarith)
  have he : ‖(y:ℂ)^(-z)‖ = y^(-z).re := Complex.norm_cpow_eq_rpow_re_of_pos hy (-z)
  change ‖weightIntegrand κ _ z‖ ≤ _
  rw [weightIntegrand,weightNumerator,norm_div,norm_mul,norm_mul,norm_pow,norm_div,he,neg_re,show z.re=x from vertical_re ..]
  calc
    _ ≤ ((Real.exp M*Real.exp (-t^2))*H*y^(-x))/δ := by gcongr
    _ = _ := by ring

lemma weight_line_integrable (κ : ℕ) {y x : ℝ} (hy : 0<y) (hx : -(1/2)<x) (hn : x ≠ 0) :
    Integrable (fun t : ℝ => weightIntegrand κ y (vertical x t)) := by
  obtain ⟨C,hC,hb⟩ := weight_strip_bound κ hx le_rfl (abs_pos.mpr hn)
  have hc : Continuous (fun t : ℝ => weightIntegrand κ y (vertical x t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hz : vertical x t ≠ 0 := fun e => hn (by simpa using congrArg Complex.re e)
    have hv : Continuous (vertical x) := by unfold vertical; fun_prop
    exact ((weightNumerator_analytic (κ := κ) hy (z := vertical x t) (by simpa using hx)).continuousAt.div
      continuousAt_id hz).comp hv.continuousAt
  have hi : Integrable (fun t : ℝ => C*y^(-x)*Real.exp (-t^2)) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul (C*y^(-x))
  exact hi.mono' hc.aestronglyMeasurable (.of_forall fun t => hb hy x t le_rfl le_rfl
    (by simpa using abs_re_le_norm (vertical x t)))

lemma weight_on_line (κ : ℕ) (y t : ℝ) :
    gammaKernel κ t*(y:ℂ)^(-line t) = weightIntegrand κ y (vertical 1 t) := by
  simp only [gammaKernel,weightNumerator,weightIntegrand,argLine,line,vertical,Complex.ofReal_one]
  ring

theorem mellin_weight_decay (κ : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {y : ℝ}, 1 ≤ y → ‖mellinWeight κ y‖ ≤ K*y^(-A) := by
  obtain ⟨C,hC,hb⟩ := weight_strip_bound κ (by norm_num : -(1/2:ℝ)<1) hA (by norm_num : (0:ℝ)<1)
  let G := ∫ t : ℝ, Real.exp (-t^2)
  let k := ‖(2*(Real.pi:ℂ))⁻¹‖
  have hk : 0 ≤ k := norm_nonneg _
  have hG : 0 ≤ G := integral_nonneg (fun t => (Real.exp_pos _).le)
  refine ⟨k*C*G,by positivity,fun {y} hy => ?_⟩
  have hy₀ : 0<y := by linarith
  have shift := mellin_regular_shift hA (weightIntegrand κ y) (by
    intro z hz _
    exact (weightNumerator_analytic hy₀ (by linarith)).div analyticAt_id (fun e => by simp [e] at hz; linarith))
    (weight_line_integrable κ hy₀ (by norm_num) one_ne_zero)
    (weight_line_integrable κ hy₀ (by linarith) (by linarith)) C (by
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
  unfold mellinWeight
  simp_rw [weight_on_line]; rw [← shift,norm_mul]
  exact (mul_le_mul_of_nonneg_left h hk).trans_eq (by dsimp only [k,G]; ring)

theorem weight_positive_line (κ : ℕ) {σ y : ℝ} (hσ : 0<σ) (hσ₁ : σ≤1) (hy : 0<y) :
    mellinWeight κ y = (2*(Real.pi:ℂ))⁻¹ *
      ∫ t : ℝ,weightIntegrand κ y (vertical σ t) := by
  obtain ⟨C,hC,hb⟩ := weight_strip_bound κ (by linarith : -(1/2)<σ) hσ₁ (by norm_num : (0:ℝ)<1)
  have he := mellin_regular_shift hσ₁ (weightIntegrand κ y) (by
    intro z hz _
    exact (weightNumerator_analytic hy (by linarith)).div analyticAt_id (fun e => by simp [e] at hz; linarith))
    (weight_line_integrable κ hy (by linarith) hσ.ne')
    (weight_line_integrable κ hy (by norm_num) one_ne_zero) (C*(1+y^(-(1:ℝ)))) (by
      intro x t hx hx' ht
      have hpow : y^(-x) ≤ 1+y^(-(1:ℝ)) := by
        by_cases hy₁ : 1≤y
        · have := Real.rpow_le_one_of_one_le_of_nonpos hy₁ (by linarith : -x ≤ 0)
          linarith [Real.rpow_nonneg hy.le (-(1:ℝ))]
        · have := Real.rpow_le_rpow_of_exponent_ge hy (le_of_not_ge hy₁) (by linarith : -(1:ℝ) ≤ -x)
          linarith
      have hd : Real.exp (-t^2) ≤ Real.exp (-(1/2)*t^2) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
      apply (hb hy x t hx hx' (ht.trans (by simpa using abs_im_le_norm (vertical x t)))).trans
      gcongr)
  unfold mellinWeight
  simp_rw [weight_on_line]
  rw [he]

end YoungWu
end

-- PrincipalContour
section
open Complex
open Conjectures.Goldbach.GmDirichletZeroCountAux.TernaryGoldbach.Explicit
namespace YoungWu

noncomputable def principalNumerator (z : ℂ) : ℂ :=
  Complex.exp ((z+1/2)^2)*(Gammaℝ (1+z)/Gammaℝ (1/2))^4*zetaF (1+z)^4/(z+1/2)

noncomputable def principalContour (p : ℕ) (z : ℂ) : ℂ :=
  Complex.exp ((2*(Real.log p:ℂ))*z)*principalNumerator z/z^4

theorem principal_analytic {z : ℂ} (hz : -(1/4) ≤ z.re) : AnalyticAt ℂ principalNumerator z := by
  have hp : 0 < (1+z).re := by simp; linarith
  have hn : z+1/2 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hΓ : AnalyticAt ℂ Gammaℝ (1+z) := by
    simpa only [Pi.inv_def,inv_inv] using (differentiable_Gammaℝ_inv.analyticAt (1+z)).inv
      (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hp))
  have hf : AnalyticAt ℂ (fun w : ℂ => 1+w) z := by fun_prop
  have hdiv := ((hΓ.comp hf).div (analyticAt_const (v := Gammaℝ (1/2)))
    (Gammaℝ_ne_zero_of_re_pos (by norm_num))).pow 4
  have hexp : AnalyticAt ℂ (fun w : ℂ => Complex.exp ((w+1/2)^2)) z := by fun_prop
  exact (((hexp.mul hdiv).mul (((differentiable_zetaF.analyticAt (1+z)).comp hf).pow 4)).div
    (show AnalyticAt ℂ (fun w : ℂ => w+1/2) z by fun_prop) hn)

lemma principalContour_off_zero (p : ℕ) {z : ℂ} (hz : z ≠ 0) :
    principalContour p z = Complex.exp ((2*(Real.log p:ℂ))*z) *
      (Complex.exp ((z+1/2)^2)*(Gammaℝ (1+z)/Gammaℝ (1/2))^4/(z+1/2))*riemannZeta (1+z)^4 := by
  have hn : 1+z ≠ 1 := by simpa
  unfold principalContour principalNumerator
  rw [zetaF_of_ne hn,add_sub_cancel_left]
  field_simp [hz]

theorem principal_contour_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (x t : ℝ),
      -(1/4) ≤ x → x ≤ 1/2 → 1/4 ≤ ‖vertical x t‖ →
      ‖principalContour p (vertical x t)‖ ≤ C*(p:ℝ)^(2*x)*Real.exp (-(1/2)*t^2) := by
  obtain ⟨G,hG,hΓ⟩ := gammaR_strip_bound (a := 3/4) (b := 3/2) (by norm_num) (by norm_num)
  let H := (G/‖Gammaℝ (1/2)‖)^4
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨Real.exp 1*H*4*18^4*729,by positivity,fun p _ x t hx₁ hx₂ hz => ?_⟩
  let z := vertical x t
  have hzn : z ≠ 0 := fun e => by change 1/4 ≤ ‖z‖ at hz; simp [e] at hz; linarith
  have he : ‖Complex.exp ((2*(Real.log p:ℂ))*z)‖ = (p:ℝ)^(2*x) := by
    rw [Complex.norm_exp,Real.rpow_def_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos)]
    congr 1
    simp only [z,mul_re,mul_im,show (2:ℂ).re=2 by norm_num,show (2:ℂ).im=0 by norm_num,ofReal_re,ofReal_im,vertical_re,vertical_im]; ring
  have hgau : ‖Complex.exp ((z+1/2)^2)‖ ≤ Real.exp 1*Real.exp (-t^2) := by
    rw [Complex.norm_exp,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e : ((z+1/2)^2).re = (x+1/2)^2-t^2 := by simp [z,pow_two]
    rw [e]
    nlinarith [mul_nonneg (by linarith : 0≤1-(x+1/2)) (by linarith : 0≤1+(x+1/2))]
  have hg : (‖Gammaℝ (1+z)‖/‖Gammaℝ (1/2)‖)^4 ≤ H := by
    dsimp only [H]; gcongr
    exact hΓ _ (by simp [z]; linarith) (by simp [z]; linarith)
  have hζ : ‖riemannZeta (1+z)‖ ≤ 18*(1+|2*t|) := by
    have h := zeta_away_from_pole (s := 1+z) (by simp [z]; linarith) (by simp [z]; linarith)
      (by simpa only [add_sub_cancel_left] using hz)
    simp only [add_im,one_im,zero_add,z,vertical_im] at h
    rw [abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
    linarith [abs_nonneg t]
  have hd : 1/4 ≤ ‖z+1/2‖ := by
    have h := re_le_norm (z+1/2)
    have he : (z+1/2).re = x+1/2 := by simp [z]
    rw [he] at h
    linarith
  have hpos : 0 < ‖z+1/2‖ := by linarith
  change ‖principalContour p z‖ ≤ _
  rw [principalContour_off_zero p hzn]
  simp only [norm_mul,norm_pow,norm_div,he]
  calc
    _ ≤ (p:ℝ)^(2*x) * ((Real.exp 1*Real.exp (-t^2))*H*4) * (18*(1+|2*t|))^4 := by
      gcongr
      calc
        _ ≤ (Real.exp 1*Real.exp (-t^2)*H)/‖z+1/2‖ := by gcongr
        _ ≤ _ := (div_le_iff₀ hpos).mpr (by
          have h4 : 1 ≤ 4*‖z+1/2‖ := by linarith
          nlinarith only [mul_le_mul_of_nonneg_left h4 (show 0 ≤ Real.exp 1*Real.exp (-t^2)*H by positivity)])
    _ = (Real.exp 1*H*4*18^4*(p:ℝ)^(2*x))*(Real.exp (-t^2)*(1+|2*t|)^4) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (gaussian_quartic t) (by positivity)).trans_eq (by ring)

end YoungWu
end

-- UniversalDiagonal
section
open Complex DirichletCharacter Set
open Conjectures.Goldbach.GmDirichletZeroCountAux.TernaryGoldbach.Explicit
namespace YoungWu

noncomputable def universalNumerator (κ : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (z^2)*(Gammaℝ (1/2+z+κ)/Gammaℝ (1/2+(κ:ℂ)))^4 *
    (zetaF (1+2*z)^4 / riemannZeta (2*(1+2*z)))/16

noncomputable def removedEuler (p : ℕ) (s : ℂ) : ℂ :=
  (1-(p:ℂ)^(-s))^3/(1+(p:ℂ)^(-s))

theorem universal_analytic (κ : ℕ) {z : ℂ} (hz : -(1/8) ≤ z.re) :
    AnalyticAt ℂ (universalNumerator κ) z := by
  let u (w : ℂ) := 1/2+w+κ
  let v (w : ℂ) := 1+2*w
  let d (w : ℂ) := 2*v w
  have hu : AnalyticAt ℂ u z := by dsimp [u]; fun_prop
  have hv : AnalyticAt ℂ v z := by dsimp [v]; fun_prop
  have hd : AnalyticAt ℂ d z := by dsimp [d,v]; fun_prop
  have hpos : 0 < (u z).re := by simp [u]; have : (0:ℝ) ≤ κ := Nat.cast_nonneg κ; linarith
  have hgt : 1 < (d z).re := by simp [d,v]; linarith
  have hne : d z ≠ 1 := fun e => by simp [e] at hgt
  have hζ : AnalyticAt ℂ riemannZeta (d z) :=
    DifferentiableOn.analyticAt (s := ({1}ᶜ : Set ℂ))
      (fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt)
      (isOpen_compl_singleton.mem_nhds hne)
  have hG : AnalyticAt ℂ Gammaℝ (u z) := by
    simpa only [Pi.inv_def,inv_inv] using (differentiable_Gammaℝ_inv.analyticAt (u z)).inv
      (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hpos))
  have hG0 : Gammaℝ (1/2+(κ:ℂ)) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; positivity)
  have hG4 := ((hG.comp hu).div (analyticAt_const (v := Gammaℝ (1/2+(κ:ℂ)))) hG0).pow 4
  have hZ := (((differentiable_zetaF.analyticAt (v z)).comp hv).pow 4).div (hζ.comp hd)
    (riemannZeta_ne_zero_of_one_lt_re hgt)
  have hE : AnalyticAt ℂ (fun w : ℂ => Complex.exp (w^2)) z := by fun_prop
  exact (((hE.mul hG4).mul hZ).div (analyticAt_const (v := (16:ℂ))) (by norm_num))

theorem numerator_factor (p κ : ℕ) [Fact p.Prime] {z : ℂ} (hz : z ≠ 0) (hlo : -(1/8) ≤ z.re) :
    diagonalNumerator p κ z = universalNumerator κ z * removedEuler p (1+2*z) := by
  let s := 1+2*z
  have hs : s ≠ 1 := by
    intro e
    have e' : 2*z = 0 := by dsimp [s] at e; linear_combination e
    simp [hz] at e'
  have hspos : 0 < s.re := by simp [s]; linarith
  have h2 : 1 < (2*s).re := by simp [s]; linarith
  have hp : p.Prime := Fact.out
  have hp₀ : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let r := (p:ℂ)^(-s)
  have hr : ‖r‖ < 1 := by
    rw [show ‖r‖ = (p:ℝ)^(-s.re) by simp [r,norm_natCast_cpow_of_pos hp.pos]]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have hneg : 1-r ≠ 0 := sub_ne_zero.mpr fun e => by simp [← e] at hr
  have hplus : 1+r ≠ 0 := by intro e; have h : r = -1 := by linear_combination e
                             simp [h] at hr
  have hlocal : LFunctionTrivChar p s = (1-r)*riemannZeta s := by
    rw [LFunctionTrivChar_eq_mul_riemannZeta hs,hp.primeFactors,Finset.prod_singleton]
  have hlocal₂ : LFunctionTrivChar p (2*s) = ((1-r)*(1+r))*riemannZeta (2*s) := by
    rw [LFunctionTrivChar_eq_mul_riemannZeta (by intro e; simp [e] at h2),hp.primeFactors,Finset.prod_singleton,
      show -(2*s) = -s + -s by ring,Complex.cpow_add _ _ hp₀]
    dsimp only [r]; ring
  have hreg : regularDiagonal p s = (zetaF s ^ 4 / riemannZeta (2*s)) * removedEuler p s := by
    simp only [regularDiagonal,Function.update_of_ne hs,primeDiagonalSeries,hlocal,hlocal₂,zetaF_of_ne hs,removedEuler]
    change (s-1)^4*(((1-r)*riemannZeta s)^4/((1-r)*(1+r)*riemannZeta (2*s))) = _*((1-r)^3/(1+r))
    field_simp [hneg,hplus,riemannZeta_ne_zero_of_one_lt_re h2]
  unfold diagonalNumerator universalNumerator
  rw [show 1+2*z=s from rfl,hreg]; ring

theorem local_factor_error :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (p : ℕ) [Fact p.Prime] (s : ℂ), 1/2 ≤ s.re →
      ‖removedEuler p s-1‖ ≤ D*(p:ℝ)^(-(1/2:ℝ)) := by
  let b := (2:ℝ)^(-(1/2:ℝ))
  have hb : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  refine ⟨8/(1-b),by positivity [sub_pos.mpr hb],fun p _ s hs => ?_⟩
  have hp : p.Prime := Fact.out
  let r := (p:ℂ)^(-s)
  have hr : ‖r‖ ≤ (p:ℝ)^(-(1/2:ℝ)) := by
    rw [show ‖r‖ = (p:ℝ)^(-s.re) by simp [r,norm_natCast_cpow_of_pos hp.pos]]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (by linarith)
  have hrb := hr.trans (Real.rpow_le_rpow_of_nonpos (by norm_num : 0<(2:ℝ))
    (by exact_mod_cast hp.two_le) (by norm_num))
  have hden : 1-b ≤ ‖1+r‖ := by
    have h := norm_sub_le (1+r) r
    simp only [add_sub_cancel_right,norm_one] at h
    linarith
  have hn : 1+r ≠ 0 := norm_pos_iff.mp ((sub_pos.mpr hb).trans_le hden)
  have hr₁ := hrb.trans hb.le
  have hc : ‖(-4:ℂ)+3*r-r^2‖ ≤ 8 := by
    apply (norm_sub_le ..).trans
    apply (add_le_add (norm_add_le ..) le_rfl).trans
    rw [norm_mul,norm_pow]; norm_num
    nlinarith [(show ‖r‖^2 ≤ 1 from pow_le_one₀ (norm_nonneg r) hr₁)]
  rw [show removedEuler p s-1 = ((-4+3*r-r^2)*r)/(1+r) by
    change (1-r)^3/(1+r)-1 = _; field_simp; ring,norm_div,norm_mul]
  calc
    _ ≤ (8*(p:ℝ)^(-(1/2:ℝ)))/(1-b) := by gcongr
    _ = _ := by ring

end YoungWu
end

-- CommonResidue
section
open Complex Set Metric
open Conjectures.Goldbach.GmDirichletZeroCountAux.TernaryGoldbach.Explicit
namespace YoungWu

noncomputable def universalTaylor (κ : ℕ) (X : ℂ) : ℂ :=
  iteratedDeriv 4 ((fun z => Complex.exp ((2*X)*z)) * universalNumerator κ) 0 / 24

theorem universalTaylor_polynomial (κ : ℕ) :
    ∃ a₃ a₂ a₁ a₀ : ℂ, ∀ X : ℂ, universalTaylor κ X =
      (1/(4*(Real.pi:ℂ)^2))*X^4 + a₃*X^3 + a₂*X^2 + a₁*X + a₀ := by
  let A := universalNumerator κ
  refine ⟨(4/3)*iteratedDeriv 1 A 0,iteratedDeriv 2 A 0,
    (1/3)*iteratedDeriv 3 A 0,iteratedDeriv 4 A 0/24,fun X => ?_⟩
  have hA := (universal_analytic κ (z := 0) (by norm_num)).contDiffAt (n := 4)
  have h0 : A 0 = (6/(Real.pi:ℂ)^2)/16 := by
    have hΓ : Gammaℝ (1/2+(κ:ℂ)) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; positivity)
    simp only [A,universalNumerator,zero_pow (by decide : 2 ≠ 0), Complex.exp_zero,add_zero, div_self hΓ,one_pow,one_mul,mul_zero,mul_one,zetaF,Function.update_self,riemannZeta_two]
    ring
  unfold universalTaylor
  rw [iteratedDeriv_mul (by fun_prop) hA]
  change (∑ i ∈ Finset.range (4+1), _ * iteratedDeriv i (fun z => Complex.exp ((2*X)*z)) 0 *
    iteratedDeriv (4-i) A 0)/24 = _
  simp only [iteratedDeriv_cexp_const_mul,mul_zero,Complex.exp_zero,mul_one]
  norm_num [Finset.sum_range_succ,Nat.choose,iteratedDeriv_zero,h0]
  ring

private lemma re_disk {z : ℂ} (hz : z ∈ closedBall (0:ℂ) (1/16)) :
    -(1/16) ≤ z.re ∧ z.re ≤ 1/16 := by
  have h : ‖z‖ ≤ 1/16 := by simpa [mem_closedBall,dist_zero_right] using hz
  exact abs_le.mp ((abs_re_le_norm z).trans h)

private lemma circle_residue_bound (κ : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime] (w z : ℂ),
      ‖w‖ ≤ 2 → ‖w-1‖ ≤ 3/(p:ℝ) → z ∈ sphere (0:ℂ) (1/16) →
      ‖w*contourNumerator p κ z - Complex.exp ((2*(Real.log p:ℂ))*z)*universalNumerator κ z‖
        ≤ B*(p:ℝ)^(-(3/8:ℝ)) := by
  obtain ⟨D,hD,hlocal⟩ := local_factor_error
  have hc : ContinuousOn (fun z => ‖universalNumerator κ z‖) (closedBall (0:ℂ) (1/16)) :=
    fun z hz => (universal_analytic κ (by linarith [(re_disk hz).1])).continuousAt.norm.continuousWithinAt
  obtain ⟨a,_,ha⟩ := (isCompact_closedBall (0:ℂ) (1/16)).exists_isMaxOn
    ⟨0,mem_closedBall_self (by norm_num)⟩ hc
  let H := ‖universalNumerator κ a‖
  have hH : 0 ≤ H := norm_nonneg _
  refine ⟨H*(2*D+3),by positivity,fun p _ w z hw hwp hz => ?_⟩
  have hzb := sphere_subset_closedBall hz
  obtain ⟨hlo,hhi⟩ := re_disk hzb
  have hzn : z ≠ 0 := fun e => by simp [e,mem_sphere] at hz
  have hp : p.Prime := Fact.out
  have hp₁ : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  let r := removedEuler p (1+2*z)
  have hr := hlocal p (1+2*z) (by simp; linarith)
  have h₁ := Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num : (-1:ℝ)≤ -(1/2))
  rw [Real.rpow_neg_one] at h₁
  have hwr : ‖w*r-1‖ ≤ (2*D+3)*(p:ℝ)^(-(1/2:ℝ)) := by
    rw [show w*r-1 = w*(r-1)+(w-1) by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul]
    calc
      _ ≤ 2*(D*(p:ℝ)^(-(1/2:ℝ))) + 3*(p:ℝ)⁻¹ := by
        apply add_le_add (mul_le_mul hw hr (norm_nonneg _) (by norm_num)) (by simpa [div_eq_mul_inv] using hwp)
      _ ≤ 2*(D*(p:ℝ)^(-(1/2:ℝ))) + 3*(p:ℝ)^(-(1/2:ℝ)) := by gcongr
      _ = _ := by ring
  let E := Complex.exp ((2*(Real.log p:ℂ))*z)
  have hE : ‖E‖ ≤ (p:ℝ)^(1/8:ℝ) := by
    have he : ‖E‖ = (p:ℝ)^(2*z.re) := by
      rw [show ‖E‖ = Real.exp (((2*(Real.log p:ℂ))*z).re) from Complex.norm_exp _,Real.rpow_def_of_pos hp₀]
      congr 1
      simp only [mul_re,mul_im,show (2:ℂ).re=2 by norm_num,show (2:ℂ).im=0 by norm_num,ofReal_re,ofReal_im]; ring
    exact he.trans_le (Real.rpow_le_rpow_of_exponent_le hp₁ (by linarith))
  have hU : ‖universalNumerator κ z‖ ≤ H := ha hzb
  rw [show w*contourNumerator p κ z - _ = E*universalNumerator κ z*(w*r-1) by
    unfold contourNumerator; rw [numerator_factor p κ hzn (by linarith)]; dsimp only [r,E]; ring]
  simp only [norm_mul]
  calc
    _ ≤ (p:ℝ)^(1/8:ℝ)*H*((2*D+3)*(p:ℝ)^(-(1/2:ℝ))) := by gcongr
    _ = H*(2*D+3)*((p:ℝ)^(1/8:ℝ)*(p:ℝ)^(-(1/2:ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add hp₀]; norm_num

theorem weighted_residue_error (κ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (w : ℂ),
      ‖w‖ ≤ 2 → ‖w-1‖ ≤ 3/(p:ℝ) →
      ‖w*diagonalTaylor p κ (Real.log p)-universalTaylor κ (Real.log p)‖ ≤ C*(p:ℝ)^(-(3/8:ℝ)) := by
  obtain ⟨B,hB,hb⟩ := circle_residue_bound κ
  refine ⟨16^4*B,by positivity,fun p _ w hw hwp => ?_⟩
  let f := contourNumerator p κ
  let g := (fun z => Complex.exp ((2*(Real.log p:ℂ))*z)) * universalNumerator κ
  let d := (fun z => w*f z) - g
  have hf {z : ℂ} (hz : -(1/8) ≤ z.re) : AnalyticAt ℂ f z := contourNumerator_analytic p κ hz
  have hg {z : ℂ} (hz : -(1/8) ≤ z.re) : AnalyticAt ℂ g z := by
    exact (show AnalyticAt ℂ (fun z => Complex.exp ((2*(Real.log p:ℂ))*z)) z by fun_prop).mul (universal_analytic κ hz)
  have hd : DifferentiableOn ℂ d (closedBall (0:ℂ) (1/16)) := by
    intro z hz
    have h : -(1/8) ≤ z.re := by linarith [(re_disk hz).1]
    exact (((analyticAt_const (v := w)).mul (hf h)).sub (hg h)).differentiableAt.differentiableWithinAt
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 4 (by norm_num : (0:ℝ)<1/16)
    (hd.mono closure_ball_subset_closedBall).diffContOnCl (hb p w · hw hwp)
  have h0 : -(1/8) ≤ (0:ℂ).re := by norm_num
  have he : w*diagonalTaylor p κ (Real.log p)-universalTaylor κ (Real.log p) = iteratedDeriv 4 d 0/24 := by
    dsimp only [d]
    have hwf : ContDiffAt ℂ 4 (fun z => w*f z) 0 := ((analyticAt_const (v := w)).mul (hf h0)).contDiffAt
    rw [iteratedDeriv_sub hwf (hg h0).contDiffAt,
      iteratedDeriv_const_mul w (hf h0).contDiffAt]
    change w*(iteratedDeriv 4 f 0/24)-iteratedDeriv 4 g 0/24 = _
    ring
  rw [he,norm_div]
  norm_num [Nat.factorial] at h ⊢
  linarith

end YoungWu
end

-- DiagonalShift
section
open Complex MeasureTheory Filter Set
open scoped Topology Interval
namespace YoungWu

private lemma line_integrable (p κ : ℕ) [Fact p.Prime] {x : ℝ}
    (hx₁ : -(1/8) ≤ x) (hx₂ : x ≤ 1) (hx : 1/8 ≤ |x|) :
    Integrable (fun t : ℝ => diagonalContour p κ (vertical x t)) := by
  obtain ⟨C,hC,hb⟩ := diagonal_contour_bound κ
  have hz (t : ℝ) : 1/8 ≤ ‖vertical x t‖ := hx.trans (by simpa using abs_re_le_norm (vertical x t))
  have hc : Continuous (fun t : ℝ => diagonalContour p κ (vertical x t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hn : vertical x t ≠ 0 := fun e => by have h := hz t; simp [e] at h; linarith
    have hv : Continuous (vertical x) := by unfold vertical; fun_prop
    exact ((contourNumerator_analytic p κ (z := vertical x t) (by simpa using hx₁)).continuousAt.div
      (continuousAt_id.pow 5) (pow_ne_zero _ hn)).comp hv.continuousAt
  have hi := (integrable_exp_neg_mul_sq (b := 1/2) (by norm_num)).const_mul (C*(p:ℝ)^(2*x))
  exact hi.mono' hc.aestronglyMeasurable (.of_forall fun t => hb p x t hx₁ hx₂ (hz t))

noncomputable def leftDiagonal (p κ : ℕ) [NeZero p] : ℂ :=
  (2*(Real.pi:ℂ))⁻¹ * ∫ t : ℝ, diagonalContour p κ (vertical (-(1/8)) t)

theorem left_diagonal_error (κ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime], ‖leftDiagonal p κ‖ ≤ C*(p:ℝ)^(-(1/4:ℝ)) := by
  obtain ⟨B,hB,hb⟩ := diagonal_contour_bound κ
  let G (t : ℝ) := Real.exp (-(1/2)*t^2)
  let k := ‖(2*(Real.pi:ℂ))⁻¹‖
  have hk : 0 ≤ k := norm_nonneg _
  have hG : 0 ≤ ∫ t, G t := integral_nonneg (fun t => (Real.exp_pos _).le)
  refine ⟨k*B*(∫ t, G t),mul_nonneg (mul_nonneg hk hB) hG,fun p _ => ?_⟩
  let P := (p:ℝ)^(-(1/4:ℝ))
  have hi : Integrable G := integrable_exp_neg_mul_sq (b := 1/2) (by norm_num)
  have h := norm_integral_le_of_norm_le ((hi.const_mul (B*P))) (.of_forall fun t =>
    (show ‖diagonalContour p κ (vertical (-(1/8)) t)‖ ≤ (B*P)*G t by
      have hz : 1/8 ≤ ‖vertical (-(1/8)) t‖ := by
        simpa only [vertical_re,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤1/8)] using abs_re_le_norm (vertical (-(1/8)) t)
      simpa only [P,G,show (2:ℝ)*(-(1/8))= -(1/4) by norm_num] using hb p _ t le_rfl (by norm_num) hz))
  rw [integral_const_mul] at h
  rw [leftDiagonal,norm_mul]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by dsimp only [k,P]; ring)

theorem diagonal_integral_shift (p κ : ℕ) [Fact p.Prime] :
    diagonalIntegral p κ = diagonalTaylor p κ (Real.log p) + leftDiagonal p κ := by
  let a : ℝ := -(1/8)
  let J := diagonalContour p κ
  obtain ⟨C,hC,hb⟩ := diagonal_contour_bound κ
  have h := mellin_strip_shift (a := a) (b := 1) (by norm_num [a]) (by norm_num) 4
    (contourNumerator p κ) (fun z hz _ => contourNumerator_analytic p κ hz)
    (line_integrable p κ le_rfl (by norm_num [a]) (by norm_num [a]))
    (line_integrable p κ (by norm_num [a]) le_rfl (by norm_num)) (C*(p:ℝ)^2) (by
      intro x t hx₁ hx₂ ht
      have hz := abs_im_le_norm (vertical x t)
      have hh := hb p x t hx₁ hx₂ (by simp only [vertical_im] at hz; linarith)
      apply hh.trans
      have hh' : (p:ℝ)^(2*x) ≤ (p:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (Fact.out : p.Prime).one_le) (by linarith)
      rw [Real.rpow_two] at hh'
      gcongr)
  have hR : (∫ t : ℝ, J (vertical 1 t)) = (2*(Real.pi:ℂ))*diagonalTaylor p κ (Real.log p) +
      ∫ t : ℝ, J (vertical a t) := by
    refine h.trans ?_
    apply congrArg (fun q : ℂ => q + ∫ t : ℝ, J (vertical a t))
    change (2*(Real.pi:ℂ)/((4:ℕ).factorial:ℂ))*iteratedDeriv 4 (contourNumerator p κ) 0 =
      _*(iteratedDeriv 4 (contourNumerator p κ) 0/24)
    norm_num [Nat.factorial]; ring
  have he (t : ℝ) : (gammaKernel κ t*((p:ℂ)^line t)^2)*primeDiagonalSeries p (1+2*line t) =
      J (vertical 1 t) := by simpa [J,vertical,line,diagonalContour,contourNumerator] using numerator_on_line p κ t
  unfold diagonalIntegral
  simp_rw [he]
  change (2*(Real.pi:ℂ))⁻¹*_ = _ + (2*(Real.pi:ℂ))⁻¹*_
  rw [hR]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> rfl

end YoungWu
end

-- DiagonalAsymptotic
section
open Complex
namespace YoungWu

lemma family_weight_bounds {p k : ℕ} (hp : 3 ≤ p) (hk : k = 3 ∨ k = 1) :
    let w := ((p-k:ℕ):ℂ)/((p-2:ℕ):ℂ)
    ‖w‖ ≤ 2 ∧ ‖w-1‖ ≤ 3/(p:ℝ) := by
  have hp' : 3 ≤ (p:ℝ) := by exact_mod_cast hp
  have hden : 0 < (p:ℝ)-2 := by linarith
  have hP : 0 < (p:ℝ) := by linarith
  have hk' : k ≤ p := by omega
  let u := ((p:ℝ)-k)/((p:ℝ)-2)
  have hreal : ((p-k:ℕ):ℂ)/((p-2:ℕ):ℂ) = (u:ℂ) := by
    simp [u,Nat.cast_sub hk',Nat.cast_sub (by omega : 2 ≤ p)]
  dsimp only
  rw [hreal,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real]
  change |u| ≤ 2 ∧ |u-1| ≤ _
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk')) hden.le
  rw [abs_of_nonneg hu]
  have he : u-1 = (2-(k:ℝ))/((p:ℝ)-2) := by dsimp only [u]; field_simp; ring
  constructor
  · apply (div_le_iff₀ hden).mpr
    rcases hk with rfl | rfl <;> push_cast <;> linarith
  · rw [he,abs_div,abs_of_pos hden]
    apply (div_le_div_iff₀ hden hP).mpr
    rcases hk with rfl | rfl <;> norm_num <;> linarith

lemma weighted_integral_error (κ : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p : ℕ) [Fact p.Prime] (w : ℂ),
      ‖w‖ ≤ 2 → ‖w-1‖ ≤ 3/(p:ℝ) →
      ‖w*diagonalIntegral p κ-universalTaylor κ (Real.log p)‖ ≤ K*(p:ℝ)^(-(1/4:ℝ)) := by
  obtain ⟨C,hC,hres⟩ := weighted_residue_error κ
  obtain ⟨D,hD,hleft⟩ := left_diagonal_error κ
  refine ⟨C+2*D,by positivity,fun p _ w hw hwp => ?_⟩
  have h := hres p w hw hwp
  have hpow := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ p by exact_mod_cast (Fact.out : p.Prime).one_le)
    (by norm_num : -(3/8:ℝ) ≤ -(1/4))
  rw [diagonal_integral_shift p κ,show w*(_+leftDiagonal p κ)-universalTaylor κ (Real.log p) =
    (w*diagonalTaylor p κ (Real.log p)-universalTaylor κ (Real.log p))+w*leftDiagonal p κ by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,add_mul,mul_assoc]
  exact add_le_add (h.trans (mul_le_mul_of_nonneg_left hpow hC)) (mul_le_mul hw (hleft p) (norm_nonneg _) (by norm_num))

theorem diagonal_asymptotic :
    ∃ a b c d K : ℝ, 0 ≤ K ∧ ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p →
      |(∑' n, diagonalTerm p n).re-mainTerm a b c d p| ≤ K*(p:ℝ)^(-(1/4:ℝ)) := by
  obtain ⟨a,b,c,d,h₀⟩ := universalTaylor_polynomial 0
  obtain ⟨e,f,g,h,h₁⟩ := universalTaylor_polynomial 1
  obtain ⟨C,hC,H₀⟩ := weighted_integral_error 0
  obtain ⟨D,hD,H₁⟩ := weighted_integral_error 1
  refine ⟨(a+e).re,(b+f).re,(c+g).re,(d+h).re,C+D,add_nonneg hC hD,fun p _ hp => ?_⟩
  let X := Real.log p
  let u := ((p-3:ℕ):ℂ)/((p-2:ℕ):ℂ)
  let v := ((p-1:ℕ):ℂ)/((p-2:ℕ):ℂ)
  have hu := family_weight_bounds (k := 3) hp (Or.inl rfl)
  have hv := family_weight_bounds (k := 1) hp (Or.inr rfl)
  have hE := add_le_add (H₀ p u hu.1 hu.2) (H₁ p v hv.1 hv.2)
  let S := universalTaylor 0 (X:ℂ)+universalTaylor 1 (X:ℂ)
  have hS : S = (((1/(2*Real.pi^2)):ℝ):ℂ)*(X:ℂ)^4 +
      (a+e)*(X:ℂ)^3 + (b+f)*(X:ℂ)^2 + (c+g)*(X:ℂ) + (d+h) := by
    dsimp only [S]; rw [h₀,h₁]; push_cast; ring
  have hre : S.re = mainTerm (a+e).re (b+f).re (c+g).re (d+h).re p := by
    rw [hS]; simp only [← Complex.ofReal_pow,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]; rfl
  rw [← hre,← Complex.sub_re]
  apply (abs_re_le_norm _).trans
  rw [(diagonal_mellin p).tsum_eq,show _-S =
    (u*diagonalIntegral p 0-universalTaylor 0 (X:ℂ))+(v*diagonalIntegral p 1-universalTaylor 1 (X:ℂ)) by
    dsimp only [S,u,v]; ring]
  exact (norm_add_le ..).trans (hE.trans_eq (by ring))

end YoungWu
end

-- UnequalPairs
section
open Complex
namespace YoungWu

noncomputable def unequalPairs (p : ℕ) [Fact p.Prime] : ℝ :=
  (∑' v : {x : ℕ × ℕ // x.1 ≠ x.2}, smoothedTerm p v).re

noncomputable def lowerTerms (a b c d : ℝ) (p : ℕ) : ℝ :=
  a*(Real.log p)^3 + b*(Real.log p)^2 + c*Real.log p + d

end YoungWu
end

-- CongruenceSums
section
open Complex DirichletCharacter MeasureTheory
namespace YoungWu

noncomputable def coprimeWeight (p κ : ℕ) [Fact p.Prime] (v : ℕ × ℕ) : ℂ :=
  divisorCoeff (1 : DirichletCharacter ℂ p) v.1 * divisorCoeff (1 : DirichletCharacter ℂ p) v.2 *
    weightedDivisor p κ v.1 v.2

noncomputable def congruenceTerm (p : ℕ) [Fact p.Prime] (v : ℕ × ℕ) : ℂ :=
  ((p-1:ℕ):ℂ)/(2*((p-2:ℕ):ℂ)) *
    ((if (v.2:ZMod p) = (v.1:ZMod p) then coprimeWeight p 0 v + coprimeWeight p 1 v else 0) +
     (if (v.2:ZMod p) = -(v.1:ZMod p) then coprimeWeight p 0 v - coprimeWeight p 1 v else 0))

noncomputable def principalIntegral (p : ℕ) [NeZero p] : ℂ :=
  (Real.pi:ℂ)⁻¹ * ∫ t : ℝ, (gammaKernel 0 t * ((p:ℂ)^line t)^2) * LFunctionTrivChar p (argLine t)^4

theorem principal_mellin (p : ℕ) [Fact p.Prime] :
    HasSum (coprimeWeight p 0) (principalIntegral p) := by
  unfold coprimeWeight principalIntegral
  simpa only [inv_one,LFunctionTrivChar,← pow_add,show 2+2=4 by decide]
    using weighted_divisor_series (1 : DirichletCharacter ℂ p) 0

theorem congruence_term_split (p : ℕ) [Fact p.Prime] (v : ℕ × ℕ) :
    smoothedTerm p v = congruenceTerm p v - ((p-2:ℕ):ℂ)⁻¹*coprimeWeight p 0 v := by
  classical
  by_cases ha : (v.1:ZMod p) = 0
  · simp [congruenceTerm,coprimeWeight,smoothedTerm,primeParityKernel,divisorCoeff,ha,MulChar.map_zero]
  by_cases hb : (v.2:ZMod p) = 0
  · simp [congruenceTerm,coprimeWeight,smoothedTerm,primeParityKernel,divisorCoeff,hb,MulChar.map_zero]
  simp only [smoothedTerm,congruenceTerm,primeParityKernel,coprimeWeight,divisorCoeff,
    ite_eq_right (show ¬ ((v.1:ZMod p)=0 ∨ (v.2:ZMod p)=0) from not_or.mpr ⟨ha,hb⟩),
    MulChar.one_apply (isUnit_iff_ne_zero.mpr ha),MulChar.one_apply (isUnit_iff_ne_zero.mpr hb),mul_one]
  split_ifs <;> ring

private lemma principal_diagonal (p : ℕ) [Fact p.Prime] :
    HasSum (fun n => coprimeWeight p 0 (n,n)) (2*diagonalIntegral p 0) := by
  apply ((diagonal_weight_series (p := p) 0).mul_left 2).congr_fun
  intro n
  by_cases hd : p ∣ n
  · have he := (CharP.cast_eq_zero_iff (ZMod p) p n).2 hd
    simp [coprimeWeight,divisorCoeff,hd,he,MulChar.map_zero]
  have hn : (n:ZMod p) ≠ 0 := fun e => hd ((CharP.cast_eq_zero_iff (ZMod p) p n).1 e)
  have hnc : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr fun h => hd (h ▸ dvd_zero p)
  have hpow : ((n:ℂ)*n)^(-(1/2:ℂ)) = (n:ℂ)⁻¹ := by
    rw [Complex.natCast_mul_natCast_cpow,← Complex.cpow_add _ _ hnc,
      show -(1/2:ℂ)+ -(1/2:ℂ) = -1 by norm_num,Complex.cpow_neg_one]
  simp only [coprimeWeight,divisorCoeff,MulChar.one_apply (isUnit_iff_ne_zero.mpr hn),
    mul_one,weightedDivisor,hpow,ite_eq_right hd]; ring

theorem unequal_congruence_sums {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    unequalPairs p =
      ((∑' v : {x : ℕ × ℕ // x.1 ≠ x.2}, congruenceTerm p v) -
        ((p-2:ℕ):ℂ)⁻¹*(principalIntegral p-2*diagonalIntegral p 0)).re := by
  let s : Set (ℕ × ℕ) := {v | v.1 = v.2}
  let e : ℕ ≃ s :=
    { toFun := fun n => ⟨(n,n),rfl⟩
      invFun := fun v => v.1.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨m,n⟩,h⟩ => by change m=n at h; subst n; rfl }
  have hT := principal_mellin p
  have hcom : (∑' v : ↥(sᶜ : Set (ℕ × ℕ)), coprimeWeight p 0 v) = principalIntegral p-2*diagonalIntegral p 0 := by
    have h := hT.summable.tsum_subtype_add_tsum_subtype_compl s
    rw [hT.tsum_eq,← e.tsum_eq (fun v : s => coprimeWeight p 0 v)] at h
    have hdiag : (∑' n, coprimeWeight p 0 (e n)) = 2*diagonalIntegral p 0 := (principal_diagonal p).tsum_eq
    rw [hdiag] at h
    linear_combination h
  have hS := (smoothed_moment_sum hp).summable.subtype (fun v => v ∈ (sᶜ : Set (ℕ × ℕ)))
  have hP := ((hT.summable.subtype (fun v => v ∈ (sᶜ : Set (ℕ × ℕ)))).mul_left (((p-2:ℕ):ℂ)⁻¹)).hasSum
  have h := hS.hasSum.add hP
  have ht : HasSum (fun v : ↥(sᶜ : Set (ℕ × ℕ)) => congruenceTerm p v) _ := h.congr_fun (by
    intro v
    change congruenceTerm p v = smoothedTerm p v + _
    change congruenceTerm p v = smoothedTerm p v + ((p-2:ℕ):ℂ)⁻¹*coprimeWeight p 0 v
    rw [congruence_term_split p v]; ring)
  rw [tsum_mul_left] at ht
  simp only [Function.comp_apply] at ht
  rw [hcom] at ht
  apply congrArg Complex.re
  change (∑' v : ↥(sᶜ : Set (ℕ × ℕ)), smoothedTerm p v) = (∑' v : ↥(sᶜ : Set (ℕ × ℕ)), congruenceTerm p v) - _
  rw [ht.tsum_eq]
  ring

end YoungWu
end

-- PrincipalEuler
section
open Complex DirichletCharacter MeasureTheory
open Conjectures.Goldbach.GmDirichletZeroCountAux.TernaryGoldbach.RSBounds.BacklundZetaBoundary
namespace YoungWu

noncomputable def zetaMomentIntegral (p : ℕ) : ℂ :=
  (Real.pi:ℂ)⁻¹ * ∫ t : ℝ, (gammaKernel 0 t * ((p:ℂ)^line t)^2) * riemannZeta (argLine t)^4

private lemma fourth_local {u : ℂ} (hu : ‖u‖ ≤ 1) : ‖(1-u)^4-1‖ ≤ 15*‖u‖ := by
  let v := 1-u
  have hv : ‖v‖ ≤ 2 := (norm_sub_le ..).trans (by rw [norm_one]; linarith)
  rw [show (1-u)^4-1 = -(u*(v^3+v^2+v+1)) by dsimp only [v]; ring,norm_neg,norm_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ (‖v^3+v^2+v‖+‖(1:ℂ)‖) := norm_add_le ..
    _ ≤ ((‖v^3‖+‖v^2‖)+‖v‖)+1 := by grw [norm_add_le (v^3+v^2) v,norm_add_le (v^3) (v^2),norm_one]
    _ ≤ 15 := by
      simp only [norm_pow]
      have h₂ : ‖v‖^2 ≤ 2^2 := by gcongr
      have h₃ : ‖v‖^3 ≤ 2^3 := by gcongr
      linarith

set_option maxHeartbeats 600000 in

theorem principal_euler_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime],
      ‖principalIntegral p-zetaMomentIntegral p‖ ≤ C*(p:ℝ)^(1/2:ℝ) := by
  let k := ‖(Real.pi:ℂ)⁻¹‖
  let G := ∫ t : ℝ, ‖gammaKernel 0 t‖
  have hk : 0 ≤ k := norm_nonneg _
  have hG : 0 ≤ G := integral_nonneg (fun t => norm_nonneg _)
  refine ⟨k*G*(15*3^4),by positivity,fun p _ => ?_⟩
  have hp : p.Prime := Fact.out
  have hp₀ : (0:ℝ)<p := by exact_mod_cast hp.pos
  let K := fun t => gammaKernel 0 t * ((p:ℂ)^line t)^2
  let Z := fun t => riemannZeta (argLine t)
  let L := fun t => LFunctionTrivChar p (argLine t)
  let u := fun t => (p:ℂ)^(-argLine t)
  have hZ (t : ℝ) : ‖Z t‖ ≤ 3 := zeta_norm_le_three (by simp)
  have hne (t : ℝ) : argLine t ≠ 1 := by
    intro e; have h := re_argLine t; rw [e] at h; norm_num at h
  have he (t : ℝ) : L t = (1-u t)*Z t := by
    simp only [L,Z,u,LFunctionTrivChar_eq_mul_riemannZeta (hne t),hp.primeFactors,Finset.prod_singleton]
  have hu (t : ℝ) : ‖u t‖ = (p:ℝ)^(-(3/2:ℝ)) := by
    simp [u,norm_natCast_cpow_of_pos hp.pos]
  have hu' (t : ℝ) : ‖u t‖ ≤ 1 := by
    rw [hu]; exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_le) (by norm_num)
  have hL (t : ℝ) : ‖L t‖ ≤ 6 := by
    rw [he,norm_mul]
    have hh : ‖1-u t‖ ≤ 2 := (norm_sub_le ..).trans (by rw [norm_one]; linarith [hu' t])
    exact (mul_le_mul hh (hZ t) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hc : Continuous argLine := by unfold argLine line; fun_prop
  have hcZ : Continuous Z := continuous_iff_continuousAt.mpr fun t =>
    (differentiableAt_riemannZeta (hne t)).continuousAt.comp hc.continuousAt
  have hcL : Continuous L := continuous_iff_continuousAt.mpr fun t =>
    (differentiableAt_LFunction (1 : DirichletCharacter ℂ p) _ (.inl (hne t))).continuousAt.comp hc.continuousAt
  have hi := weighted_conductor_integrable 0 p
  have int (f : ℝ → ℂ) (B : ℝ) (hf : Continuous f) (hb : ∀ t, ‖f t‖ ≤ B) :
      Integrable (fun t => K t*f t^4) := by
    exact hi.mul_bdd (g := fun t => f t^4) (hf.pow 4).aestronglyMeasurable (.of_forall fun t =>
      (norm_pow (f t) 4).trans_le (pow_le_pow_left₀ (norm_nonneg _) (hb t) 4))
  let M := 15*3^4*(p:ℝ)^(1/2:ℝ)
  have bound (t : ℝ) : ‖K t*L t^4-K t*Z t^4‖ ≤ ‖gammaKernel 0 t‖*M := by
    have hK : ‖K t‖ = ‖gammaKernel 0 t‖*(p:ℝ)^(2:ℝ) := by
      simp [K,norm_natCast_cpow_of_pos hp.pos]
    rw [show K t*L t^4-K t*Z t^4 = K t*((1-u t)^4-1)*Z t^4 by rw [he]; ring]
    simp only [norm_mul,norm_pow,hK]
    have hloc := fourth_local (hu' t)
    rw [hu] at hloc
    calc
      _ ≤ ‖gammaKernel 0 t‖*(p:ℝ)^(2:ℝ)*(15*(p:ℝ)^(-(3/2:ℝ)))*3^4 := by gcongr; exact hZ t
      _ = ‖gammaKernel 0 t‖ * ((15*3^4)*((p:ℝ)^(2:ℝ)*(p:ℝ)^(-(3/2:ℝ)))) := by ring
      _ = _ := by rw [← Real.rpow_add hp₀]; norm_num [M]
  have h := norm_integral_le_of_norm_le ((gammaKernel_integrable 0).norm.mul_const M) (.of_forall bound)
  rw [integral_mul_const] at h
  change ‖(Real.pi:ℂ)⁻¹*(∫ t, K t*L t^4) - (Real.pi:ℂ)⁻¹*(∫ t, K t*Z t^4)‖ ≤ _
  rw [← mul_sub,← integral_sub (int L 6 hcL hL) (int Z 3 hcZ hZ),norm_mul]
  exact (mul_le_mul_of_nonneg_left h hk).trans_eq (by dsimp only [M,k,G]; ring)

end YoungWu
end

-- PrincipalResidue
section
open Complex MeasureTheory
namespace YoungWu

noncomputable def principalTaylor (X : ℂ) : ℂ :=
  iteratedDeriv 3 ((fun z => Complex.exp ((2*X)*z)) * principalNumerator) 0 / 3

theorem principalTaylor_polynomial :
    ∃ a b c d : ℂ, ∀ X : ℂ, principalTaylor X = a*X^3+b*X^2+c*X+d := by
  let A := principalNumerator
  refine ⟨(8/3)*A 0,4*iteratedDeriv 1 A 0,2*iteratedDeriv 2 A 0,iteratedDeriv 3 A 0/3,fun X => ?_⟩
  have hA := (principal_analytic (z := 0) (by norm_num)).contDiffAt (n := 3)
  unfold principalTaylor
  rw [iteratedDeriv_mul (by fun_prop) hA]
  change (∑ i ∈ Finset.range (3+1), _ * iteratedDeriv i (fun z => Complex.exp ((2*X)*z)) 0 *
    iteratedDeriv (3-i) A 0)/3 = _
  simp only [iteratedDeriv_cexp_const_mul,mul_zero,Complex.exp_zero,mul_one]
  norm_num [Finset.sum_range_succ,Nat.choose,iteratedDeriv_zero]
  ring

private lemma top_line (p : ℕ) [Fact p.Prime] (t : ℝ) :
    (gammaKernel 0 t * ((p:ℂ)^line t)^2) * riemannZeta (argLine t)^4 =
      (p:ℂ)*principalContour p (vertical (1/2) t) := by
  let w := vertical (1/2) t
  have hw : w ≠ 0 := by intro e; have h : w.re = 1/2 := vertical_re ..; simp [e] at h
  have hl : line t = w+1/2 := by dsimp only [w,vertical,line]; push_cast; ring
  have ha : argLine t = 1+w := by unfold argLine; rw [hl]; ring
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have he : ((p:ℂ)^line t)^2 = (p:ℂ)*Complex.exp ((2*(Real.log p:ℂ))*w) := by
    rw [Complex.cpow_def_of_ne_zero hp,pow_two,← Complex.exp_add,← Complex.ofReal_natCast p,
      ← Complex.ofReal_log (Nat.cast_nonneg p)]
    have hex : ((p:ℝ):ℂ) = Complex.exp (Real.log (p:ℝ):ℂ) := by
      rw [← Complex.ofReal_exp,Real.exp_log (by exact_mod_cast (Fact.out : p.Prime).pos)]
    conv_rhs => lhs; rw [hex]
    rw [← Complex.exp_add,hl]; congr 1; push_cast; ring
  change _ = (p:ℂ)*principalContour p w
  rw [principalContour_off_zero p hw,he]
  unfold gammaKernel; rw [hl,ha]; push_cast; ring

private lemma principal_line_integrable {p : ℕ} [Fact p.Prime] {x : ℝ}
    (hx₁ : -(1/4) ≤ x) (hx₂ : x ≤ 1/2) (hx : 1/4 ≤ |x|) :
    Integrable (fun t : ℝ => principalContour p (vertical x t)) := by
  obtain ⟨C,hC,hb⟩ := principal_contour_bound
  have hz (t : ℝ) : 1/4 ≤ ‖vertical x t‖ := hx.trans (by simpa using abs_re_le_norm (vertical x t))
  have hc : Continuous (fun t : ℝ => principalContour p (vertical x t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hn : vertical x t ≠ 0 := by intro e; have h := hz t; simp [e] at h; linarith
    have hv : Continuous (vertical x) := by unfold vertical; fun_prop
    have hE : AnalyticAt ℂ (fun z => Complex.exp ((2*(Real.log p:ℂ))*z)) (vertical x t) := by fun_prop
    exact ((hE.mul (principal_analytic (by simpa using hx₁))).continuousAt.div
      (continuousAt_id.pow 4) (pow_ne_zero _ hn)).comp hv.continuousAt
  have hi := (integrable_exp_neg_mul_sq (b := 1/2) (by norm_num)).const_mul (C*(p:ℝ)^(2*x))
  exact hi.mono' hc.aestronglyMeasurable (.of_forall fun t => hb p x t hx₁ hx₂ (hz t))

private theorem zeta_integral_shift (p : ℕ) [Fact p.Prime] :
    zetaMomentIntegral p = (p:ℂ)*(principalTaylor (Real.log p) +
      (Real.pi:ℂ)⁻¹*∫ t : ℝ, principalContour p (vertical (-(1/4)) t)) := by
  let A := (fun z => Complex.exp ((2*(Real.log p:ℂ))*z)) * principalNumerator
  let a : ℝ := -(1/4)
  let b : ℝ := 1/2
  obtain ⟨C,hC,hb⟩ := principal_contour_bound
  have h := mellin_strip_shift (a := a) (b := b) (by norm_num [a]) (by norm_num [b]) 3 A (by
    intro z hz _
    exact (show AnalyticAt ℂ (fun z => Complex.exp ((2*(Real.log p:ℂ))*z)) z by fun_prop).mul (principal_analytic hz))
    (principal_line_integrable (p := p) le_rfl (by norm_num [a]) (by norm_num [a]))
    (principal_line_integrable (p := p) (by norm_num [b]) le_rfl (by norm_num [b])) (C*(p:ℝ)) (by
      intro x t hx₁ hx₂ ht
      have hz := abs_im_le_norm (vertical x t)
      have hh := hb p x t hx₁ hx₂ (by simp only [vertical_im] at hz; linarith)
      apply hh.trans
      have hh' := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤p by exact_mod_cast (Fact.out : p.Prime).one_le)
        (show 2*x ≤ 1 by dsimp [b] at hx₂; linarith)
      rw [Real.rpow_one] at hh'; gcongr)
  change (∫ t : ℝ, principalContour p (vertical b t)) =
    (2*(Real.pi:ℂ)/((3:ℕ).factorial:ℂ))*iteratedDeriv 3 A 0 + ∫ t : ℝ, principalContour p (vertical a t) at h
  unfold zetaMomentIntegral; simp_rw [top_line p]; rw [integral_const_mul,h]
  change _ = (p:ℂ)*(iteratedDeriv 3 A 0/3 + (Real.pi:ℂ)⁻¹*∫ t : ℝ, principalContour p (vertical a t))
  norm_num only [Nat.factorial,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring

theorem principal_cubic_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime],
      ‖principalIntegral p-(p:ℂ)*principalTaylor (Real.log p)‖ ≤ C*(p:ℝ)^(1/2:ℝ) := by
  obtain ⟨B,hB,hb⟩ := principal_contour_bound
  obtain ⟨D,hD,hd⟩ := principal_euler_error
  let G (t : ℝ) := Real.exp (-(1/2)*t^2)
  let k := ‖(Real.pi:ℂ)⁻¹‖
  let M := k*B*∫ t, G t
  have hk : 0 ≤ k := norm_nonneg _
  have hG : 0 ≤ ∫ t, G t := integral_nonneg (fun t => (Real.exp_pos _).le)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨D+M,by positivity,fun p _ => ?_⟩
  have hp₀ : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  let L := ∫ t : ℝ, principalContour p (vertical (-(1/4)) t)
  have hi : Integrable G := integrable_exp_neg_mul_sq (b := 1/2) (by norm_num)
  have hL : ‖L‖ ≤ B*(p:ℝ)^(-(1/2:ℝ))*(∫ t, G t) := by
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hi.const_mul _)
    apply Filter.Eventually.of_forall
    intro t
    apply (hb p _ t le_rfl (by norm_num) ?_).trans_eq
    · dsimp only [G]; norm_num
    · simpa using abs_re_le_norm (vertical (-(1/4)) t)
  have he : principalIntegral p - (p:ℂ)*principalTaylor (Real.log p) =
      (principalIntegral p-zetaMomentIntegral p) + (p:ℂ)*((Real.pi:ℂ)⁻¹*L) := by
    rw [zeta_integral_shift p]; dsimp only [L]; ring
  rw [he,add_mul]
  apply (norm_add_le ..).trans
  apply add_le_add (hd p)
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  calc
    _ ≤ (p:ℝ)*(k*(B*(p:ℝ)^(-(1/2:ℝ))*(∫ t, G t))) := by gcongr
    _ = M*((p:ℝ)^(1:ℝ)*(p:ℝ)^(-(1/2:ℝ))) := by rw [Real.rpow_one]; dsimp only [M]; ring
    _ = _ := by rw [← Real.rpow_add hp₀]; norm_num

end YoungWu
end

-- PrincipalCorrection
section
open Complex
namespace YoungWu

theorem conductor_polynomial_growth (a b c d e : ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : ℕ, 1 ≤ p →
      let X := (Real.log p:ℂ)
      ‖a*X^4+b*X^3+c*X^2+d*X+e‖ ≤ K*(p:ℝ)^(1/2:ℝ) := by
  refine ⟨(‖a‖+‖b‖+‖c‖+‖d‖+‖e‖)*4096,by positivity,fun p hp => ?_⟩
  let X := (Real.log p:ℂ)
  let B := 4096*(p:ℝ)^(1/2:ℝ)
  have term (v : ℂ) (k : ℕ) (hk : k≤4) : ‖v*X^k‖ ≤ ‖v‖*B := by
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [X,← Complex.ofReal_pow,Complex.norm_real,Real.norm_eq_abs] using log_power_bound (x := (p:ℝ)) (by exact_mod_cast hp) k hk
  have add {u v : ℂ} {U V : ℝ} (hu : ‖u‖ ≤ U) (hv : ‖v‖ ≤ V) :
      ‖u+v‖ ≤ U+V := (norm_add_le ..).trans (add_le_add hu hv)
  have h := add (add (add (add (term a 4 (by decide)) (term b 3 (by decide))) (term c 2 (by decide))) (term d 1 (by decide))) (term e 0 (by decide))
  simp only [pow_one,pow_zero,mul_one] at h
  exact h.trans_eq (by dsimp only [B]; ring)

private theorem diagonal_integral_growth :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime], ‖diagonalIntegral p 0‖ ≤ C*(p:ℝ)^(1/2:ℝ) := by
  obtain ⟨a,b,c,d,hpoly⟩ := universalTaylor_polynomial 0
  obtain ⟨K,hK,hb⟩ := conductor_polynomial_growth (1/(4*(Real.pi:ℂ)^2)) a b c d
  obtain ⟨D,hD,hd⟩ := weighted_integral_error 0
  refine ⟨D+K,by positivity,fun p _ => ?_⟩
  have hp := (Fact.out : p.Prime).one_le
  have h := hd p 1 (by norm_num) (by simp; positivity)
  rw [one_mul] at h
  have hU := hb p hp
  dsimp only at hU
  rw [← hpoly] at hU
  have hpw := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤p by exact_mod_cast hp)
    (by norm_num : -(1/4:ℝ) ≤ 1/2)
  rw [add_mul]
  have hh := norm_add_le (diagonalIntegral p 0-universalTaylor 0 (Real.log p)) (universalTaylor 0 (Real.log p))
  rw [sub_add_cancel] at hh
  exact hh.trans (add_le_add (h.trans (mul_le_mul_of_nonneg_left hpw hD)) hU)

theorem principal_correction_error :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p →
      ‖((p-2:ℕ):ℂ)⁻¹*(principalIntegral p-2*diagonalIntegral p 0) - principalTaylor (Real.log p)‖
        ≤ K*(p:ℝ)^(-(1/2:ℝ)) := by
  obtain ⟨a,b,c,d,hpoly⟩ := principalTaylor_polynomial
  obtain ⟨H,hH,hb⟩ := conductor_polynomial_growth 0 a b c d
  obtain ⟨B,hB,hdiag⟩ := diagonal_integral_growth
  obtain ⟨D,hD,hpr⟩ := principal_cubic_error
  refine ⟨3*(D+2*H+2*B),by positivity,fun p _ hp => ?_⟩
  have hp' : 3 ≤ (p:ℝ) := by exact_mod_cast hp
  have hp₀ : (0:ℝ) < p := by linarith
  let P := principalTaylor (Real.log p)
  have hP : ‖P‖ ≤ H*(p:ℝ)^(1/2:ℝ) := by
    simpa only [P,hpoly,zero_mul,zero_add] using hb p (by omega)
  let q := ((p-2:ℕ):ℂ)
  have hq : q = (p:ℂ)-2 := by simp [q,Nat.cast_sub (by omega : 2 ≤ p)]
  have hqn : q ≠ 0 := Nat.cast_ne_zero.mpr (by omega : p-2≠0)
  have hinv : ‖q⁻¹‖ ≤ 3/(p:ℝ) := by
    rw [norm_inv,show ‖q‖ = (p:ℝ)-2 by dsimp only [q]; rw [Complex.norm_natCast,Nat.cast_sub (by omega : 2≤p),Nat.cast_ofNat]]
    rw [inv_eq_one_div]
    exact (div_le_div_iff₀ (by linarith) hp₀).mpr (by linarith)
  change ‖q⁻¹*(principalIntegral p-2*diagonalIntegral p 0)-P‖ ≤ _
  rw [show q⁻¹*(principalIntegral p-2*diagonalIntegral p 0)-P =
    q⁻¹*((principalIntegral p-(p:ℂ)*P)+2*P-2*diagonalIntegral p 0) by
      field_simp [hqn]; rw [hq]; ring,norm_mul]
  have hsum := (norm_sub_le ((principalIntegral p-(p:ℂ)*P)+2*P) (2*diagonalIntegral p 0)).trans
    (add_le_add (norm_add_le (principalIntegral p-(p:ℂ)*P) (2*P)) le_rfl)
  simp only [norm_mul (2:ℂ),show ‖(2:ℂ)‖ = 2 by norm_num] at hsum
  have hN : ‖(principalIntegral p-(p:ℂ)*P)+2*P-2*diagonalIntegral p 0‖ ≤
      (D+2*H+2*B)*(p:ℝ)^(1/2:ℝ) := by
    apply hsum.trans
    have hh := hdiag p
    have hd := hpr p
    dsimp only [P] at *
    linarith
  calc
    _ ≤ 3/(p:ℝ)*((D+2*H+2*B)*(p:ℝ)^(1/2:ℝ)) := mul_le_mul hinv hN (norm_nonneg _) (by positivity)
    _ = (3*(D+2*H+2*B))*((p:ℝ)^(1/2:ℝ)/p) := by ring
    _ = _ := by rw [← Real.rpow_sub_one hp₀.ne']; norm_num

end YoungWu
end

-- SparsePairs
section
open Complex
namespace YoungWu

noncomputable def sparsePairs (p : ℕ) [Fact p.Prime] : ℝ :=
  (∑' v : {x : ℕ × ℕ // x.1 ≠ x.2}, congruenceTerm p v).re

theorem sparse_correction :
    ∃ A B C D K : ℝ, 0 ≤ K ∧ ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p →
      |(sparsePairs p-unequalPairs p)-lowerTerms A B C D p| ≤ K*(p:ℝ)^(-(1/2:ℝ)) := by
  obtain ⟨a,b,c,d,ht⟩ := principalTaylor_polynomial
  obtain ⟨K,hK,hb⟩ := principal_correction_error
  refine ⟨a.re,b.re,c.re,d.re,K,hK,fun p _ hp => ?_⟩
  let X := Real.log p
  have hP : (principalTaylor (X:ℂ)).re = lowerTerms a.re b.re c.re d.re p := by
    rw [ht]; simp only [← Complex.ofReal_pow,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]; rfl
  have he := unequal_congruence_sums hp
  rw [Complex.sub_re] at he
  change unequalPairs p = sparsePairs p - _ at he
  rw [he,sub_sub_cancel,← hP,← Complex.sub_re]
  exact (abs_re_le_norm _).trans (hb p hp)

end YoungWu
end

-- ProductTail
section
open Complex
namespace YoungWu

private lemma tail_scale {P X δ B : ℝ} (hP : 1 ≤ P) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hX : P^(2+δ) ≤ X) :
    1 ≤ X/P^2 ∧ X*(X/P^2)^(-(3+(6+B)/δ)) ≤ P^(-B)*X^(-(2:ℝ)) := by
  have hp : 0<P := by linarith
  have he : P^(2+δ) = P^2*P^δ := by rw [Real.rpow_add hp,Real.rpow_two]
  have hy : P^δ ≤ X/P^2 := (le_div_iff₀ (sq_pos_of_pos hp)).mpr (by rw [he] at hX; linarith)
  have hx : 0<X := (Real.rpow_pos_of_pos hp _).trans_le hX
  let y := X/P^2
  have hy₀ : 0<y := div_pos hx (sq_pos_of_pos hp)
  have hr : 0 ≤ (6+B)/δ := by positivity
  have hsave := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hp δ) hy (neg_nonpos.mpr hr)
  rw [← Real.rpow_mul hp.le,show δ * -((6+B)/δ) = -(6+B) by field_simp] at hsave
  refine ⟨(Real.one_le_rpow hP hδ.le).trans hy,?_⟩
  change X*y^_ ≤ _
  rw [show -(3+(6+B)/δ) = -(3:ℝ) + -((6+B)/δ) by ring,Real.rpow_add hy₀]
  calc
    _ ≤ X*(y^(-(3:ℝ))*P^(-(6+B))) := by gcongr
    _ = P^(-B)*X^(-(2:ℝ)) := by
      rw [show -(6+B) = -(6:ℝ) + -B by ring,Real.rpow_add hp]
      dsimp only [y]
      rw [Real.rpow_neg (by positivity : 0≤X/P^2),Real.rpow_neg hp.le,Real.rpow_neg hx.le]
      norm_num only [Real.rpow_ofNat]
      field_simp

private lemma divisorCoeff_norm (p n : ℕ) [Fact p.Prime] :
    ‖divisorCoeff (1 : DirichletCharacter ℂ p) n‖ ≤ (n:ℝ) := by
  rw [divisorCoeff,norm_mul,Complex.norm_natCast]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) ((1 : DirichletCharacter ℂ p).norm_le_one _)).trans
    (by exact_mod_cast Nat.card_divisors_le_self n)

private lemma coprime_tail (κ : ℕ) {δ B : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (p : ℕ) [Fact p.Prime] (m n : ℕ), (p:ℝ)^(2+δ) ≤ (m:ℝ)*n →
      ‖coprimeWeight p κ (m,n)‖ ≤ D*((p:ℝ)^(-B))*(((m:ℝ)*n)^(-(2:ℝ))) := by
  let A := 3+(6+B)/δ
  have hr : 0 ≤ (6+B)/δ := by positivity
  obtain ⟨K,hK,hweight⟩ := mellin_weight_decay κ (A := A) (by dsimp only [A]; linarith)
  refine ⟨2*K,by positivity,fun p _ m n hlarge => ?_⟩
  have hp : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
  let X := (m:ℝ)*n
  have hx : 1 ≤ X := (Real.one_le_rpow hp (by linarith : 0 ≤ 2+δ)).trans hlarge
  have hx₀ : 0<X := by linarith
  obtain ⟨hy,hscale⟩ := tail_scale hp hδ hB hlarge
  have hs : ‖((m:ℂ)*n)^(-(1/2:ℂ))‖ ≤ 1 := by
    change ‖((m:ℂ)*n)^(-(1/2:ℂ))‖ ≤ _
    rw [show (m:ℂ)*n = (X:ℂ) by simp [X],Complex.norm_cpow_eq_rpow_re_of_pos hx₀]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have hw := hweight hy
  have hd := mul_le_mul (divisorCoeff_norm p m) (divisorCoeff_norm p n) (norm_nonneg _) (Nat.cast_nonneg _)
  simp only [coprimeWeight,weightedDivisor,norm_mul,Complex.norm_ofNat,Nat.cast_mul]
  calc
    _ ≤ X*(2*1*(K*(X/(p:ℝ)^2)^(-A))) := by
      apply mul_le_mul hd _ (by positivity) (by positivity : 0 ≤ X)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) hw (norm_nonneg _) (by norm_num)
    _ = (2*K)*(X*(X/(p:ℝ)^2)^(-A)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hscale (by positivity : 0≤2*K)).trans_eq (by ring)

theorem congruence_term_tail {δ B : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (m n : ℕ),
      (p:ℝ)^(2+δ) ≤ (m:ℝ)*n → ‖congruenceTerm p (m,n)‖ ≤
        D*(p:ℝ)^(-B)*((m:ℝ)^(-(2:ℝ))*(n:ℝ)^(-(2:ℝ))) := by
  obtain ⟨C,hC,h₀⟩ := coprime_tail 0 hδ hB
  obtain ⟨D,hD,h₁⟩ := coprime_tail 1 hδ hB
  refine ⟨2*(C+D),by positivity,fun p _ hp m n hmn => ?_⟩
  let u := coprimeWeight p 0 (m,n)
  let v := coprimeWeight p 1 (m,n)
  have hfactor : ‖((p-1:ℕ):ℂ)/(2*((p-2:ℕ):ℂ))‖ ≤ 1 := by
    rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,show ‖(2:ℂ)‖ = 2 by norm_num,
      Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_sub (by omega : 2 ≤ p)]
    push_cast
    have h : 3≤(p:ℝ) := by exact_mod_cast hp
    exact (div_le_one (by linarith)).mpr (by linarith)
  let T := (p:ℝ)^(-B)*((m:ℝ)^(-(2:ℝ))*(n:ℝ)^(-(2:ℝ)))
  have H₀ : ‖u‖ ≤ C*T := by simpa only [T,← mul_assoc,Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n),u] using h₀ p m n hmn
  have H₁ : ‖v‖ ≤ D*T := by simpa only [T,← mul_assoc,Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n),v] using h₁ p m n hmn
  have H : 0 ≤ ‖u‖+‖v‖ := by positivity
  unfold congruenceTerm
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) hfactor).trans
  apply (norm_add_le ..).trans
  have ha : ‖(if (n:ZMod p) = (m:ZMod p) then u+v else 0)‖ ≤ ‖u‖+‖v‖ := by
    split_ifs
    · exact norm_add_le ..
    · simpa using H
  have hb : ‖(if (n:ZMod p) = -(m:ZMod p) then u-v else 0)‖ ≤ ‖u‖+‖v‖ := by
    split_ifs
    · exact norm_sub_le ..
    · simpa using H
  apply (add_le_add ha hb).trans
  change _ ≤ 2*(C+D)*_*_
  calc
    _ ≤ (C*T+D*T)+(C*T+D*T) := add_le_add (add_le_add H₀ H₁) (add_le_add H₀ H₁)
    _ = _ := by dsimp only [T]; ring

end YoungWu
end

-- FiniteSparse
section
open Complex
open Finset hiding tsum_subtype
namespace YoungWu

def productPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun v => v.1 ≠ v.2 ∧ v.1*v.2 ≤ N)

lemma mem_productPairs {m n N : ℕ} :
    (m,n) ∈ productPairs N ↔ 0 < m ∧ 0 < n ∧ m ≠ n ∧ m*n ≤ N := by
  simp only [productPairs,mem_filter,mem_product,mem_Icc]
  constructor
  · rintro ⟨⟨⟨hm,_⟩,⟨hn,_⟩⟩,he,hN⟩; exact ⟨hm,hn,he,hN⟩
  · rintro ⟨hm,hn,he,hN⟩
    exact ⟨⟨⟨hm,(Nat.le_mul_of_pos_right m hn).trans hN⟩,⟨hn,(Nat.le_mul_of_pos_left n hm).trans hN⟩⟩,he,hN⟩

noncomputable def finiteSparse (p N : ℕ) [Fact p.Prime] : ℝ :=
  (∑ v ∈ productPairs N, congruenceTerm p v).re

private lemma congruence_zero (p : ℕ) [Fact p.Prime] (n : ℕ) :
    congruenceTerm p (0,n) = 0 ∧ congruenceTerm p (n,0) = 0 := by
  simp [congruenceTerm,coprimeWeight,divisorCoeff]

theorem finite_sparse_error {δ B : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p →
      |sparsePairs p-finiteSparse p ⌊(p:ℝ)^(2+δ)⌋₊| ≤ K*(p:ℝ)^(-B) := by
  classical
  obtain ⟨D,hD,hb⟩ := congruence_term_tail hδ hB
  let w (n : ℕ) := (n:ℝ)^(-(2:ℝ))
  let W (v : ℕ × ℕ) := w v.1*w v.2
  have hw : ∀ n, 0 ≤ w n := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hw' : Summable w := Real.summable_nat_rpow.mpr (by norm_num)
  have hW : Summable W := hw'.mul_of_nonneg hw' hw hw
  have hW' : ∀ v, 0 ≤ W v := fun v => mul_nonneg (hw v.1) (hw v.2)
  refine ⟨D*(∑' v, W v),mul_nonneg hD (tsum_nonneg hW'),fun p _ hp => ?_⟩
  let N := ⌊(p:ℝ)^(2+δ)⌋₊
  let F := productPairs N
  let f (v : ℕ × ℕ) := if v.1 ≠ v.2 then congruenceTerm p v else 0
  let small (v : ℕ × ℕ) := if v ∈ F then congruenceTerm p v else 0
  let big := f-small
  have hf : sparsePairs p = (∑' v, f v).re := by
    apply congrArg Complex.re
    refine (tsum_subtype {x : ℕ × ℕ | x.1 ≠ x.2} (congruenceTerm p)).trans (tsum_congr fun v => ?_)
    by_cases he : v.1 ≠ v.2 <;> simp [f,he]
  have hsmall : HasSum small (∑ v ∈ F, congruenceTerm p v) := by
    have h : HasSum small (∑ v ∈ F, small v) := hasSum_sum_of_ne_finset_zero (s := F) (fun v hv => by simp [small,hv])
    rwa [sum_congr rfl (fun v hv => show small v=congruenceTerm p v by simp [small,hv])] at h
  have hbig (v : ℕ × ℕ) : ‖big v‖ ≤ (D*(p:ℝ)^(-B))*W v := by
    have hnon : 0 ≤ (D*(p:ℝ)^(-B))*W v := mul_nonneg (mul_nonneg hD (Real.rpow_nonneg (Nat.cast_nonneg p) _)) (hW' v)
    rcases v with ⟨m,n⟩
    by_cases hs : (m,n) ∈ F
    · obtain ⟨_,_,he,_⟩ := mem_productPairs.mp hs
      simpa [big,small,f,hs,he] using hnon
    by_cases he : m=n
    · subst n; simpa [big,small,f,hs] using hnon
    by_cases hm : m=0
    · subst m; simpa [big,small,f,hs,he,(congruence_zero p n).1] using hnon
    by_cases hn : n=0
    · subst n; simpa [big,small,f,hs,he,(congruence_zero p m).2] using hnon
    have hN : N < m*n := lt_of_not_ge fun h => hs (mem_productPairs.mpr ⟨Nat.pos_of_ne_zero hm,Nat.pos_of_ne_zero hn,he,h⟩)
    have hl : (p:ℝ)^(2+δ) < ((m*n:ℕ):ℝ) := (Nat.floor_lt' (mul_ne_zero hm hn)).mp hN
    simp only [big,Pi.sub_apply,f,small,ite_eq_left he,ite_eq_right hs,sub_zero]
    exact hb p hp m n (by simpa only [Nat.cast_mul] using hl.le)
  have hmaj := hW.mul_left (D*(p:ℝ)^(-B))
  have hnorm := Summable.of_nonneg_of_le (fun v => norm_nonneg (big v)) hbig hmaj
  have ht := hsmall.add hnorm.of_norm.hasSum
  have hsum : HasSum f ((∑ v ∈ F, congruenceTerm p v)+∑' v, big v) := ht.congr_fun (by
    intro v; change f v = small v+(f v-small v); ring)
  rw [hf,hsum.tsum_eq]
  change |((∑ v ∈ F, congruenceTerm p v)+(∑' v, big v)).re-(∑ v ∈ F, congruenceTerm p v).re| ≤ _
  rw [add_re,add_sub_cancel_left]
  apply (abs_re_le_norm _).trans
  apply (norm_tsum_le_tsum_norm hnorm).trans
  exact (hnorm.tsum_le_tsum hbig hmaj).trans_eq (by rw [tsum_mul_left]; ring)

end YoungWu
end

-- SparseHarmonic
section
open Finset Real

namespace YoungWu

private theorem hz_harm (N : ℕ) : (∑ n∈Icc 1 N,(n:ℝ)⁻¹)≤1+log N := by
  convert harmonic_le_one_add_log N using 1
  rw [harmonic_eq_sum_Icc];push_cast;rfl

private theorem hz_residue_harm (p N : ℕ) [NeZero p] (r : ZMod p) :
    (∑ n∈(Icc 1 N).filter (fun n : ℕ => p≤2*n ∧ (n:ZMod p)=r),(n:ℝ)⁻¹)≤
      (3/(p:ℝ))*(1+log (N+1:ℕ)) := by
  classical
  let S := (Icc 1 N).filter (fun n : ℕ => p≤2*n ∧ (n:ZMod p)=r)
  let f (n : ℕ) := n/p+1
  have p0 : 0<(p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have le (n : ℕ) (hn : n∈S) : (n:ℝ)⁻¹≤(3/(p:ℝ))*(f n:ℝ)⁻¹ := by
    obtain ⟨l,large,_⟩ := mem_filter.mp hn
    have np : 0<(n:ℝ) := by exact_mod_cast (mem_Icc.mp l).1
    have fp : 0<(f n:ℝ) := by dsimp [f];positivity
    rw [←one_div,←one_div (f n:ℝ),div_mul_div_comm,div_le_div_iff₀ np (mul_pos p0 fp)]
    have t := Nat.mul_div_le n p
    have e : p*f n≤3*n := by dsimp [f];rw [Nat.mul_add,Nat.mul_one];omega
    exact_mod_cast (by simpa using e : 1*(p*f n)≤3*1*n)
  have inj : Set.InjOn f S := by
    intro n hn m hm he
    have eq := congrArg ZMod.val ((mem_filter.mp hn).2.2.trans (mem_filter.mp hm).2.2.symm)
    simp only [ZMod.val_natCast] at eq
    have d : n/p=m/p := by simpa [f] using he
    calc
      n=n % p+p*(n/p) := (Nat.mod_add_div ..).symm
      _=m % p+p*(m/p) := by rw [eq,d]
      _=m := Nat.mod_add_div ..
  have sub : S.image f⊆Icc 1 (N+1) := by
    intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨Nat.succ_pos _,Nat.succ_le_succ ((Nat.div_le_self ..).trans (mem_Icc.mp (mem_filter.mp hn).1).2)⟩
  apply (sum_le_sum le).trans
  rw [←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _=∑ t∈S.image f,(t:ℝ)⁻¹ := (sum_image inj).symm
    _≤∑ t∈Icc 1 (N+1),(t:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _≤_ := hz_harm _

private def hz_sign {p : ℕ} (neg : Bool) (m : ℕ) : ZMod p :=
  if neg then -(m:ZMod p) else m

private noncomputable def hz_major (p : ℕ) (neg : Bool) (m n : ℕ) : ℝ :=
  if p≤2*n ∧ (n:ZMod p)=hz_sign neg m then ((m:ℝ)*n)⁻¹ else 0

private theorem hz_full_box (p N : ℕ) [NeZero p] (s : Bool) :
    (∑ z∈(Icc 1 N)×ˢ(Icc 1 N),hz_major p s z.1 z.2)≤
       (3/(p:ℝ))*(1+log (N+1:ℕ))^2 := by
  let I := Icc 1 N
  let L := 1+log (N+1:ℕ)
  have L0 : 0≤L := by dsimp [L];have := log_nonneg (by exact_mod_cast (show 1≤N+1 by omega) : 1≤((N+1:ℕ):ℝ));linarith
  have inner (m : ℕ) : (∑ n∈I,hz_major p s m n)≤(m:ℝ)⁻¹*((3/(p:ℝ))*L) := by
    unfold hz_major
    rw [←sum_filter]
    simp_rw [mul_inv_rev,mul_comm _ (m:ℝ)⁻¹,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hz_residue_harm ..) (by positivity)
  rw [Finset.sum_product]
  apply (sum_le_sum (fun m _ => inner m)).trans
  rw [←Finset.sum_mul]
  have m : (∑ n∈I,(n:ℝ)⁻¹)≤L := by
    apply (sum_le_sum_of_subset_of_nonneg (t:=Icc 1 (N+1)) (f:=fun n : ℕ => (n:ℝ)⁻¹) _ (fun _ _ _ => by positivity)).trans (hz_harm _)
    exact Icc_subset_Icc_right (Nat.le_succ _)
  exact (mul_le_mul_of_nonneg_right m (by positivity)).trans_eq (by dsimp [L];ring)

private theorem hz_swap_box (p N : ℕ) (s : Bool) :
    (∑ z∈(Icc 1 N)×ˢ(Icc 1 N),hz_major p s z.2 z.1)=
    (∑ z∈(Icc 1 N)×ˢ(Icc 1 N),hz_major p s z.1 z.2) := by
  simp only [sum_product];exact sum_comm

theorem hurwitz_sparse_harmonic (p N : ℕ) [NeZero p] (s : Bool) :
    (∑ z∈productPairs N,if (z.2:ZMod p)=(if s then -(z.1:ZMod p) else z.1) then
      ((z.1:ℝ)*z.2)⁻¹ else 0)≤(6/(p:ℝ))*(1+log (N+1:ℕ))^2 := by
  let B := (Icc 1 N)×ˢ(Icc 1 N)
  let f (z : ℕ×ℕ) := hz_major p s z.1 z.2+hz_major p s z.2 z.1
  have pos (m n : ℕ) : 0≤hz_major p s m n := by unfold hz_major;split <;> positivity
  have point (z : ℕ×ℕ) (hz : z∈productPairs N) :
      (if (z.2:ZMod p)=hz_sign s z.1 then ((z.1:ℝ)*z.2)⁻¹ else 0)≤f z := by
    obtain ⟨a,b,ne,_⟩ := mem_productPairs.mp hz
    by_cases h : (z.2:ZMod p)=hz_sign s z.1
    · rw [ite_eq_left h]
      have rev : (z.1:ZMod p)=hz_sign s z.2 := by
        cases s <;> simp [hz_sign] at h ⊢ <;> simp [h]
      have u : p≤2*z.2 ∨ p≤2*z.1 := by
        by_contra! e
        cases s with
        | false =>
          have g := congrArg ZMod.val h
          change (z.2:ZMod p).val=(z.1:ZMod p).val at g
          rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at g
          omega
        | true =>
          have z0 : ((z.2+z.1:ℕ):ZMod p)=0 := by push_cast;apply add_eq_zero_iff_eq_neg.mpr h
          have d := (ZMod.natCast_eq_zero_iff ..).mp z0
          exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) d
      rcases u with left|right
      · apply le_add_of_nonneg_right (pos ..) |>.trans_eq'
        simp [hz_major,h,left]
      · apply (le_add_of_nonneg_left (pos ..)).trans_eq'
        rw [hz_major,ite_eq_left ⟨right,rev⟩,mul_comm (z.2:ℝ)]
    · rw [ite_eq_right h];exact add_nonneg (pos ..) (pos ..)
  apply (sum_le_sum point).trans
  apply (sum_le_sum_of_subset_of_nonneg (show productPairs N⊆B from filter_subset ..)
    (fun z _ _ => add_nonneg (pos ..) (pos ..))).trans
  dsimp only [B,f]
  rw [sum_add_distrib,hz_swap_box]
  have h := hz_full_box p N s
  exact (add_le_add h h).trans_eq (by ring)

end YoungWu
end

-- SparsePower
section
open Finset Real

namespace YoungWu

theorem hurwitz_residue_power_tail {δ : ℝ} (dp : 0<δ) :
    ∃ C : ℝ,0≤C ∧ ∀ (d : ℕ) [NeZero d] (r : ZMod d) (S : Finset ℕ),
      (∀ n∈S,d≤2*n ∧ (n:ZMod d)=r) →
      (∑ n∈S,(n:ℝ)^(-(1+δ)))≤C*(d:ℝ)^(-(1+δ)) := by
  let w (n : ℕ) := (n:ℝ)^(-(1+δ))
  have summ : Summable w := Real.summable_nat_rpow.mpr (by linarith)
  have wn (i : ℕ) : 0≤w i := rpow_nonneg (Nat.cast_nonneg _) _
  let K := (3:ℝ)^(1+δ)
  have k0 : 0≤K := rpow_nonneg (by norm_num) _
  refine ⟨K*∑' n,w n,mul_nonneg k0 (tsum_nonneg wn),fun d _ r S all => ?_⟩
  classical
  let f (n : ℕ) := n/d+1
  have d0 := Nat.cast_pos (α:=ℝ).mpr (NeZero.pos d)
  have inj : Set.InjOn f S := by
    intro n hn m hm he
    have eq := congrArg ZMod.val ((all n hn).2.trans (all m hm).2.symm)
    simp only [ZMod.val_natCast] at eq
    have e : n/d=m/d := by simpa [f] using he
    calc
      n=n % d+d*(n/d) := (Nat.mod_add_div ..).symm
      _=m % d+d*(m/d) := by rw [e,eq]
      _=m := Nat.mod_add_div ..
  have point (n : ℕ) (hn : n∈S) : w n≤(K*(d:ℝ)^(-(1+δ)))*w (f n) := by
    have bound := (all n hn).1
    have f0 : 0<(f n:ℝ) := by dsimp [f];positivity
    have t := Nat.mul_div_le n d
    have sz : d*f n≤3*n := by dsimp [f];rw [Nat.mul_add,Nat.mul_one];omega
    have x : (d:ℝ)*(f n:ℝ)/3≤n := by rw [div_le_iff₀ (by norm_num : (0:ℝ)<3)];exact_mod_cast (by omega : d*f n≤n*3)
    apply (rpow_le_rpow_of_nonpos (by positivity : 0<(d:ℝ)*(f n:ℝ)/3) x (by linarith : -(1+δ)≤0)).trans_eq
    rw [div_rpow (mul_nonneg d0.le f0.le) (by norm_num),mul_rpow d0.le f0.le]
    dsimp [K,w];rw [rpow_neg (by norm_num : 0≤(3:ℝ)),div_inv_eq_mul];ring
  apply (sum_le_sum point).trans
  rw [←Finset.mul_sum]
  have h : (∑ n∈S,w (f n))≤∑' n,w n := by
    rw [←sum_image inj]
    exact summ.sum_le_tsum _ (fun n _ => wn n)
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg k0 (rpow_nonneg d0.le _))).trans_eq (by ring)

end YoungWu
end

-- SparseDoublePower
section
open Finset Real
namespace YoungWu

theorem hurwitz_sparse_double_power {t : ℝ} (tp : 0<t) :
    ∃ B : ℝ,0≤B ∧ ∀ (d : ℕ) [NeZero d] (s : Bool) (P : Finset (ℕ×ℕ)),
    (∀ z∈P,0<z.1 ∧ 0<z.2 ∧ z.1≠z.2) →
    (∑ z∈P,if (z.2:ZMod d)=(if s then -(z.1:ZMod d) else z.1) then
      (z.1:ℝ)^(-(1+t))*(z.2:ℝ)^(-(1+t)) else 0)≤B*(d:ℝ)^(-(1+t)) := by
  classical
  obtain ⟨C,cp,U⟩ := hurwitz_residue_power_tail tp
  let f (n : ℕ) := (n:ℝ)^(-(1+t))
  have nn (n : ℕ) : 0≤f n := rpow_nonneg (Nat.cast_nonneg _) _
  have su : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  refine ⟨2*C*(∑' n,f n),mul_nonneg (by positivity) (tsum_nonneg nn),fun d _ s P ok => ?_⟩
  let I := P.image Prod.fst ∪ P.image Prod.snd
  let r (m : ℕ) : ZMod d := if s then -(m:ZMod d) else m
  let g (m n : ℕ) := if d≤2*n ∧ (n:ZMod d)=r m then f m*f n else 0
  have g0 (m n : ℕ) : 0≤g m n := by dsimp [g];split <;> positivity
  have box : P⊆I×ˢI := by
    intro z hz
    exact mem_product.mpr ⟨mem_union_left _ (mem_image_of_mem _ hz),mem_union_right _ (mem_image_of_mem _ hz)⟩
  have one (m : ℕ) : (∑ n∈I,g m n)≤f m*(C*(d:ℝ)^(-(1+t))) := by
    dsimp only [g];rw [←sum_filter,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (U d (r m) _ (fun _ hn => (mem_filter.mp hn).2)) (nn m)
  have both : (∑ z∈I×ˢI,g z.1 z.2)≤(∑' n,f n)*(C*(d:ℝ)^(-(1+t))) := by
    rw [sum_product]
    apply (sum_le_sum (fun m _ => one m)).trans
    rw [←sum_mul];exact mul_le_mul_of_nonneg_right (su.sum_le_tsum I (fun n _ => nn n)) (by positivity)
  have major (z : ℕ×ℕ) (hz : z∈P) :
      (if (z.2:ZMod d)=r z.1 then f z.1*f z.2 else 0)≤g z.1 z.2+g z.2 z.1 := by
    obtain ⟨mp,np,ne⟩ := ok z hz
    by_cases eq : (z.2:ZMod d)=r z.1
    · rw [ite_eq_left eq]
      have rev : (z.1:ZMod d)=r z.2 := by cases s <;> simp [r] at eq ⊢ <;> simp [eq]
      have large : d≤2*z.2 ∨ d≤2*z.1 := by
        by_contra! e
        cases s with
        | false =>
          have h := congrArg ZMod.val eq
          change (z.2:ZMod d).val=(z.1:ZMod d).val at h
          rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at h
          omega
        | true =>
          have h : ((z.2+z.1:ℕ):ZMod d)=0 := by push_cast;exact add_eq_zero_iff_eq_neg.mpr eq
          exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff ..).mp h)
      rcases large with h|h
      · apply (le_add_of_nonneg_right (g0 ..)).trans_eq'
        dsimp only [g];rw [ite_eq_left ⟨h,eq⟩]
      · apply (le_add_of_nonneg_left (g0 ..)).trans_eq'
        dsimp only [g];rw [ite_eq_left ⟨h,rev⟩,mul_comm]
    · rw [ite_eq_right eq];exact add_nonneg (g0 ..) (g0 ..)
  have swap : (∑ z∈I×ˢI,g z.2 z.1)=∑ z∈I×ˢI,g z.1 z.2 := by simp only [sum_product];exact sum_comm
  apply (sum_le_sum major).trans ((sum_le_sum_of_subset_of_nonneg box (fun _ _ _ => add_nonneg (g0 ..) (g0 ..))).trans ?_)
  rw [sum_add_distrib,swap]
  exact (add_le_add both both).trans_eq (by ring)

end YoungWu
end

-- WeightFourier
section
open Complex MeasureTheory
open scoped ContDiff FourierTransform
namespace YoungWu

noncomputable def weightKernel (κ : ℕ) (σ t : ℝ) := weightIntegrand κ 1 (vertical σ t)

lemma weight_kernel_moments (κ : ℕ) {σ : ℝ} (hσ : 0<σ) (k : ℕ) :
    Integrable (fun t : ℝ => ‖t‖^k*‖weightKernel κ σ t‖) := by
  obtain ⟨C,hC,H⟩ := weight_strip_bound κ (by linarith : -(1/2)<σ) le_rfl hσ
  have hK := (weight_line_integrable κ one_pos (by linarith : -(1/2)<σ) hσ.ne').aestronglyMeasurable
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (k:ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k])).norm
  have hi : Integrable (fun t : ℝ => ‖t‖^k * Real.exp (-t^2)) := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (Real.exp_pos _),neg_one_mul] using h
  apply (hi.const_mul C).mono' (((continuous_norm.pow k).aestronglyMeasurable).mul hK.norm)
  apply Filter.Eventually.of_forall; intro t
  have hb := H (y := 1) one_pos σ t le_rfl le_rfl (by simpa using re_le_norm (vertical σ t))
  simp only [Real.one_rpow,mul_one] at hb
  change ‖‖t‖^k*‖weightKernel κ σ t‖‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) k) (norm_nonneg _))]
  change ‖t‖^k*‖weightIntegrand κ 1 (vertical σ t)‖ ≤ _
  calc
    _ ≤ ‖t‖^k*(C*Real.exp (-t^2)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

noncomputable def weightFourier (κ : ℕ) (σ : ℝ) : ℝ → ℂ := 𝓕 (weightKernel κ σ)

theorem weight_fourier_derivatives (κ : ℕ) {σ : ℝ} (hσ : 0<σ) (j : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ v : ℝ, ‖iteratedDeriv j (weightFourier κ σ) v‖ ≤ C := by
  let K := weightKernel κ σ
  let f (t : ℝ) := (-2*(Real.pi:ℂ)*I*t)^j • K t
  refine ⟨∫ t : ℝ,‖f t‖,integral_nonneg (fun _ => norm_nonneg _),fun v => ?_⟩
  have hK := (weight_line_integrable κ one_pos (by linarith : -(1/2)<σ) hσ.ne').aestronglyMeasurable
  have hi (k : ℕ) (_ : (k:ℕ∞)≤⊤) : Integrable (fun t : ℝ => t^k • K t) := by
    apply (weight_kernel_moments κ hσ k).mono' ((continuous_pow k).aestronglyMeasurable.smul hK)
    exact Filter.Eventually.of_forall fun t => by simp [K,weightKernel,norm_smul]
  change ‖iteratedDeriv j (𝓕 K) v‖ ≤ _
  rw [Real.iteratedDeriv_fourier hi le_top]
  exact Real.norm_fourier_le_integral_norm f v

theorem mellin_weight_fourier (κ : ℕ) {σ y : ℝ} (hσ : 0<σ) (hσ' : σ≤1) (hy : 0<y) :
    mellinWeight κ y = (2*(Real.pi:ℂ))⁻¹*(y^(-σ):ℝ)*
      weightFourier κ σ (Real.log y/(2*Real.pi)) := by
  rw [weight_positive_line κ hσ hσ' hy]
  unfold weightFourier
  rw [Real.fourier_real_eq_integral_exp_smul,mul_assoc]
  apply congrArg (fun z : ℂ => (2*(Real.pi:ℂ))⁻¹*z)
  rw [← integral_const_mul]; apply integral_congr_ae; apply Filter.Eventually.of_forall; intro t
  have hpow : (y:ℂ)^(-vertical σ t) =
      (y^(-σ):ℝ)*Complex.exp (((-2*Real.pi*t*(Real.log y/(2*Real.pi)):ℝ):ℂ)*I) := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy.ne'),← Complex.ofReal_log hy.le,
      Real.rpow_def_of_pos hy,Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    push_cast [vertical]; field_simp; ring
  simp only [weightKernel,weightIntegrand,weightNumerator,Complex.ofReal_one,Complex.one_cpow,mul_one,hpow,smul_eq_mul]; ring

end YoungWu
end

-- MoebiusTail
section
open Finset Real

namespace YoungWu

private theorem hz_coeff_weight (f : ℝ→ℝ) {B : ℝ} (bp : 0≤B)
    (h : ∀ z : ℝ,0≤z → |f z|≤B*(1+z)^4) {k : ℕ} (hk : 1≤k) :
    |(ArithmeticFunction.moebius k:ℝ)/(k:ℝ)^2*f (log k)|≤(B*17^4)*(k:ℝ)^(-(7/4:ℝ)) := by
  have k1 : (1:ℝ)≤k := by exact_mod_cast hk
  have k0 := zero_lt_one.trans_le k1
  have lp := Real.log_nonneg k1
  have a := log_le_rpow_div k0.le (by norm_num : 0<(1/16:ℝ))
  have b := one_le_rpow k1 (by norm_num : 0≤(1/16:ℝ))
  have e : 1+log k≤17*(k:ℝ)^(1/16:ℝ) := by linarith
  have mu : |(ArithmeticFunction.moebius k:ℝ)|≤1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=k)
  rw [abs_mul,abs_div,abs_of_nonneg (sq_nonneg (k:ℝ))]
  apply (mul_le_mul (div_le_div_of_nonneg_right mu (sq_nonneg _))
    ((h _ lp).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0≤1+log k) e 4) bp)) (abs_nonneg _) (by positivity)).trans_eq
  rw [mul_pow,←rpow_mul_natCast k0.le,show (1/16:ℝ)*(4:ℕ)=1/4 by norm_num,
      show -(7/4:ℝ)=1/4-2 by norm_num,rpow_sub k0,rpow_two]
  ring

end YoungWu
end

-- ShiftedDivisorRows
section
open Complex Finset
open scoped ContDiff
namespace YoungWu

noncomputable def divisorShare (d : ℕ) (x : ℝ) : ℝ :=
  (1+Real.smoothTransition (x/(d:ℝ)^2-1)-Real.smoothTransition ((d:ℝ)^2/x-1))/2

lemma divisor_share_smooth (d : ℕ) {x : ℝ} (hx : 0<x) :
    ContDiffAt ℝ ∞ (divisorShare d) x := by
  unfold divisorShare
  fun_prop (disch := positivity)

end YoungWu
end

-- SmallProduct
section
open Complex Finset
namespace YoungWu

private lemma central_point_bound (κ : ℕ) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime], ∀ (m n : ℕ), 0 < m → 0 < n →
      ‖coprimeWeight p κ (m,n)‖ ≤ C*(p:ℝ)^(2*σ)/Real.sqrt ((m:ℝ)*n) := by
  obtain ⟨A,hA,H⟩ := weight_fourier_derivatives κ hσ 0
  obtain ⟨D,hD,hτ⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow hσ
  let c := ‖(2*(Real.pi:ℂ))⁻¹‖
  have hc : 0 ≤ c := norm_nonneg _
  refine ⟨2*D^2*c*A,by positivity,fun p _ m n hm hn => ?_⟩
  let X := (m:ℝ)*n
  have hx : 0 < X := mul_pos (by exact_mod_cast hm) (by exact_mod_cast hn)
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hd (u : ℕ) (hu : 0 < u) : ‖divisorCoeff (1 : DirichletCharacter ℂ p) u‖ ≤ D*(u:ℝ)^σ := by
    rw [divisorCoeff,norm_mul,Complex.norm_natCast]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) ((1 : DirichletCharacter ℂ p).norm_le_one _)).trans (hτ u hu.ne')
  have hcoeff : ‖divisorCoeff (1 : DirichletCharacter ℂ p) m‖*‖divisorCoeff (1 : DirichletCharacter ℂ p) n‖ ≤ D^2*X^σ :=
    (mul_le_mul (hd m hm) (hd n hn) (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [X]; rw [Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]; ring)
  have hw : ‖mellinWeight κ (X/(p:ℝ)^2)‖ ≤ c*(X/(p:ℝ)^2)^(-σ)*A := by
    rw [mellin_weight_fourier κ hσ hσ' (div_pos hx (sq_pos_of_pos hp)),norm_mul,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using H (Real.log (X/(p:ℝ)^2)/(2*Real.pi))
  have hcpx : (m:ℂ)*n=(X:ℂ) := by simp [X]
  have hpow : ‖((m:ℂ)*n)^(-(1/2:ℂ))‖ = (Real.sqrt X)⁻¹ := by
    rw [hcpx,Complex.norm_cpow_eq_rpow_re_of_pos hx,show (-(1/2:ℂ)).re=-(1/2:ℝ) by norm_num,
      Real.rpow_neg hx.le,← Real.sqrt_eq_rpow]
  have cancel : X^σ*(X/(p:ℝ)^2)^(-σ)=(p:ℝ)^(2*σ) := by
    rw [Real.rpow_neg (by positivity),Real.div_rpow hx.le (sq_nonneg _),inv_div,← Real.rpow_natCast_mul hp.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hx σ)]; congr 1; push_cast; ring
  simp only [coprimeWeight,weightedDivisor,norm_mul,Complex.norm_ofNat,Nat.cast_mul,hpow]
  calc
    _ ≤ D^2*X^σ*(2*(Real.sqrt X)⁻¹*(c*(X/(p:ℝ)^2)^(-σ)*A)) := by
      apply mul_le_mul hcoeff _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by change _ = _/Real.sqrt X; rw [← cancel]; ring

end YoungWu
end

-- CongruenceSize
section
open Complex
namespace YoungWu

theorem hurwitz_congruence_size_strong {σ : ℝ} (hσ : 0<σ) (hs : σ≤1) :
    ∃ C : ℝ,0≤C ∧ ∀ (p m n : ℕ) [Fact p.Prime],3≤p → 0 < m → 0<n →
      ‖congruenceTerm p (m,n)‖≤C*(p:ℝ)^(2*σ)/Real.sqrt ((m:ℝ)*n)*
        ((if (n:ZMod p)=(m:ZMod p) then 1 else 0)+(if (n:ZMod p)=-(m:ZMod p) then 1 else 0)) := by
  obtain ⟨A,ap,even⟩ := YoungWu.central_point_bound 0 hσ hs
  obtain ⟨D,dp,odd⟩ := YoungWu.central_point_bound 1 hσ hs
  refine ⟨A+D,add_nonneg ap dp,fun p m n _ hp mp np => ?_⟩
  let u := coprimeWeight p 0 (m,n)
  let v := coprimeWeight p 1 (m,n)
  let B := (A+D)*(p:ℝ)^(2*σ)/Real.sqrt ((m:ℝ)*n)
  have bound : ‖u‖+‖v‖≤B := (add_le_add (even p m n mp np) (odd p m n mp np)).trans_eq (by dsimp only [B];ring)
  have factor : ‖((p-1:ℕ):ℂ)/(2*((p-2:ℕ):ℂ))‖≤1 := by
    rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,show ‖(2:ℂ)‖=2 by norm_num,
      Nat.cast_sub (by omega : 1≤p),Nat.cast_sub (by omega : 2≤p)]
    push_cast
    have hp' : 3≤(p:ℝ) := by exact_mod_cast hp
    exact (div_le_one (by linarith)).mpr (by linarith)
  have plus : ‖if (n:ZMod p)=(m:ZMod p) then u+v else 0‖≤B*(if (n:ZMod p)=(m:ZMod p) then 1 else 0) := by
    split_ifs <;> simp only [mul_one,mul_zero,norm_zero,le_refl];exact (norm_add_le ..).trans bound
  have minus : ‖if (n:ZMod p)=-(m:ZMod p) then u-v else 0‖≤B*(if (n:ZMod p)=-(m:ZMod p) then 1 else 0) := by
    split_ifs <;> simp only [mul_one,mul_zero,norm_zero,le_refl];exact (norm_sub_le ..).trans bound
  unfold congruenceTerm;rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) factor).trans
  apply (norm_add_le ..).trans
  exact (add_le_add plus minus).trans_eq (by ring)

theorem hurwitz_congruence_size {σ : ℝ} (hσ : 0<σ) (hs : σ≤1) :
    ∃ C : ℝ,0≤C ∧ ∀ (p m n : ℕ) [Fact p.Prime],3≤p → 0 < m → 0<n → m ≤ p^3 → n≤p^3 →
      ‖congruenceTerm p (m,n)‖≤C*(p:ℝ)^(8*σ)/Real.sqrt ((m:ℝ)*n)*
        ((if (n:ZMod p)=(m:ZMod p) then 1 else 0)+(if (n:ZMod p)=-(m:ZMod p) then 1 else 0)) := by
  obtain ⟨C,cp,h⟩ := hurwitz_congruence_size_strong hσ hs
  refine ⟨C,cp,fun p m n _ hp mp np _ _ => ?_⟩
  apply (h p m n hp mp np).trans
  have one : (1:ℝ)≤p := by exact_mod_cast (Fact.out : Nat.Prime p).one_le
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by linarith)) cp) (Real.sqrt_nonneg _)

end YoungWu
end

-- CoprimeShortMean
section
open Real Finset Filter
open scoped Topology
namespace YoungWu
open private inverse_square_tail from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual

noncomputable def hurwitzCoprimePrefix (A B : ℕ) : ℝ :=
  ∑ k∈Ioc 0 A,∑ _l∈(Ioc 0 B).filter (fun l=>l.Coprime k),(1:ℝ)

private theorem expand (A B : ℕ) : hurwitzCoprimePrefix A B=
    ∑ d∈Icc 1 A,(ArithmeticFunction.moebius d:ℝ)*(A/d:ℕ)*(B/d:ℕ) := by
  rw [hurwitzCoprimePrefix,hurwitz_fkm_pair_inversion 0 A 0 B (fun _ _=>(1:ℝ))]
  simp [mul_assoc,mul_comm,mul_left_comm]

private theorem symm_prefix (A B : ℕ) : hurwitzCoprimePrefix A B=hurwitzCoprimePrefix B A := by
  unfold hurwitzCoprimePrefix
  simp only [sum_filter]
  rw [sum_comm]
  simp_rw [Nat.coprime_comm]

private theorem harmonic_bound (A : ℕ) : (∑ d∈Icc 1 A,(d:ℝ)⁻¹)≤1+log A := by
  have e : (harmonic A:ℝ)=∑ d∈Icc 1 A,(d:ℝ)⁻¹ := by rw [harmonic_eq_sum_Icc];push_cast;rfl
  rw [←e];exact harmonic_le_one_add_log A

private theorem density_tail {A : ℕ} (ap : 0<A) :
    |(6/π^2)-(∑ d∈Icc 1 A,(ArithmeticFunction.moebius d:ℝ)/(d:ℝ)^2)|≤1/(A:ℝ) := by
  let f (d : ℕ) := (ArithmeticFunction.moebius d:ℝ)/(d:ℝ)^2
  let T (n : ℕ) := ∑ d∈Icc 1 n,f d
  have eq (n : ℕ) : T n=∑ d∈range (n+1),f d := by
    have s : range (n+1)=insert 0 (Icc 1 n) := by ext;simp;omega
    rw [s,sum_insert (by simp)];simp [T,f]
  have lim : Tendsto T atTop (𝓝 (6/π^2)) := by
    have h:=hurwitz_moebius_density.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact h.congr (fun n=>(eq n).symm)
  apply le_of_tendsto ((lim.sub_const (T A)).abs)
  filter_upwards [eventually_ge_atTop A] with M hm
  have eq' : T M-T A=∑ d∈Ioc A M,f d := by
    have s : Icc 1 M=Icc 1 A ∪ Ioc A M := by ext;simp;omega
    have dis : Disjoint (Icc 1 A) (Ioc A M) := by rw [disjoint_left];simp;omega
    dsimp only [T];rw [s,sum_union dis];ring
  rw [eq']
  apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun d _=>?_)).trans (inverse_square_tail (N:=M) ap))
  simp only [f,abs_div,abs_of_nonneg (sq_nonneg (d:ℝ))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)

private theorem floor_diff (A d : ℕ) (dp : 0<d) :
    0≤(A:ℝ)/d-(A/d:ℕ) ∧ (A:ℝ)/d-(A/d:ℕ)≤1 := by
  have dd := Nat.cast_pos (α:=ℝ).mpr dp
  have h1 := Nat.div_mul_le_self A d
  have h2 := Nat.lt_mul_div_succ A dp
  constructor
  · apply sub_nonneg.mpr ((le_div_iff₀ dd).mpr (by exact_mod_cast h1))
  · have h : (A:ℝ)<((A/d:ℕ)+1:ℝ)*d := by exact_mod_cast (by simpa [mul_comm] using h2 : A<(A/d+1)*d)
    linarith only [(div_lt_iff₀ dd).mpr h]

private theorem ordered {A B : ℕ} (ab : A≤B) :
    |hurwitzCoprimePrefix A B-(6/π^2)*(A:ℝ)*B|≤((A:ℝ)+B)*(2+log (A+B:ℝ)) := by
  rcases Nat.eq_zero_or_pos A with rfl|ap
  · simp only [hurwitzCoprimePrefix,Ioc_eq_empty_of_le (le_refl 0),sum_empty,Nat.cast_zero,mul_zero,zero_mul,sub_zero,abs_zero,zero_add]
    rcases Nat.eq_zero_or_pos B with rfl|bp
    · norm_num
    · have h:=log_nonneg (by exact_mod_cast bp : (1:ℝ)≤B);positivity
  let V:= (A:ℝ)*B
  let μ (d : ℕ) : ℝ := ArithmeticFunction.moebius d
  have va : 0≤V := by dsimp [V];positivity
  have divb (d : ℕ) (hd : d∈Icc 1 A) :
      |μ d*(A/d:ℕ)*(B/d:ℕ)-V*(μ d/(d:ℝ)^2)|≤((A:ℝ)+B)*(d:ℝ)⁻¹ := by
    have dp := (mem_Icc.mp hd).1
    have a:=floor_diff A d dp
    have c:=floor_diff B d dp
    let X:ℝ:=A/d
    let Y:ℝ:=B/d
    let U:ℝ:=(A/d:ℕ)
    let W:ℝ:=(B/d:ℕ)
    have xp : 0≤X := by dsimp [X];positivity
    have yp : 0≤Y := by dsimp [Y];positivity
    have un : 0≤U := Nat.cast_nonneg _
    have wn : 0≤W := Nat.cast_nonneg _
    change 0≤X-U ∧ X-U≤1 at a
    change 0≤Y-W ∧ Y-W≤1 at c
    have low := mul_le_mul (sub_nonneg.mp a.1) (sub_nonneg.mp c.1) wn xp
    have up : X*Y-U*W≤X+Y := by
      nlinarith only [mul_le_mul_of_nonneg_right a.2 yp,mul_le_mul_of_nonneg_left c.2 un,a.1]
    have mu0 : |μ d|≤1 := by dsimp [μ];exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
    rw [show μ d*(A/d:ℕ)*(B/d:ℕ)-V*(μ d/(d:ℝ)^2)=μ d*(U*W-X*Y) by dsimp [V,U,W,X,Y];ring,
      abs_mul,abs_of_nonpos (sub_nonpos.mpr low)]
    apply (mul_le_mul mu0 (show -(U*W-X*Y)≤X+Y by linarith only [up]) (by linarith only [low]) zero_le_one).trans_eq
    dsimp [X,Y];ring
  let B0:=V*∑ d∈Icc 1 A,μ d/(d:ℝ)^2
  have e : |hurwitzCoprimePrefix A B-B0|≤((A:ℝ)+B)*(1+log A) := by
    dsimp only [B0];rw [expand,mul_sum,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum divb).trans ?_)
    rw [←mul_sum];exact mul_le_mul_of_nonneg_left (harmonic_bound A) (by positivity)
  have t : |B0-(6/π^2)*(A:ℝ)*B|≤(B:ℝ) := by
    change |V*_-_|≤_
    rw [show (6/π^2)*(A:ℝ)*B=V*(6/π^2) by dsimp [V];ring,←mul_sub,abs_mul,abs_of_nonneg va,abs_sub_comm]
    apply (mul_le_mul_of_nonneg_left (density_tail ap) va).trans_eq
    dsimp [V];field_simp [show (A:ℝ)≠0 by positivity]
  apply (abs_sub_le _ B0 _).trans ((add_le_add e t).trans ?_)
  have logb:=log_le_log (Nat.cast_pos.mpr ap) (show (A:ℝ)≤A+B by linarith [Nat.cast_nonneg (α:=ℝ) B])
  nlinarith only [mul_le_mul_of_nonneg_left logb (show 0≤(A:ℝ)+B by positivity),Nat.cast_nonneg (α:=ℝ) A]

theorem hurwitz_coprime_prefix_mean (A B : ℕ) :
    |hurwitzCoprimePrefix A B-(6/π^2)*(A:ℝ)*B|≤((A:ℝ)+B)*(2+log (A+B:ℝ)) := by
  rcases le_total A B with h|h
  · exact ordered h
  · simpa only [symm_prefix B A,add_comm (B:ℝ) A,mul_right_comm _ (B:ℝ) A] using ordered h

end YoungWu
end

-- DeterminantMass
section
open Finset Real
open scoped Classical
namespace YoungWu

theorem hurwitz_totient_moebius_fraction {n : ℕ} (np : 0<n) :
    (∑ m∈n.divisors,(ArithmeticFunction.moebius m:ℝ)/(m:ℝ))=(n.totient:ℝ)/n := by
  have h:=hurwitz_primitive_window_moebius np 0 n (fun _=>(1:ℝ))
  have id : (Ioc 0 n).filter (fun h=>h.Coprime n)=(Ico 1 (1+n)).filter (fun h=>n.Coprime h) := by
    ext x;simp only [mem_filter,mem_Ioc,mem_Ico,@Nat.coprime_comm x n];omega
  rw [id] at h
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.zero_div,Nat.card_Ioc,Nat.sub_zero,Nat.filter_coprime_Ico_eq_totient] at h
  rw [h,Finset.sum_div]
  apply sum_congr rfl;intro m hm
  have p : (m:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hm).ne'
  have q : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr np.ne'
  have eq : ((n/m:ℕ):ℝ)*m=n := by exact_mod_cast Nat.div_mul_cancel (Nat.mem_divisors.mp hm).1
  field_simp [p,q];linear_combination -(ArithmeticFunction.moebius m:ℝ)*eq

private theorem moebius_sum (j : ℕ) : (∑ e∈j.divisors,(ArithmeticFunction.moebius e:ℝ))=if j=1 then 1 else 0 := by
  have h:=DFunLike.congr_fun (ArithmeticFunction.coe_moebius_mul_coe_zeta (R:=ℝ)) j
  simpa only [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply,ArithmeticFunction.intCoe_apply] using h

private theorem primitive_divisor_mass {m : ℕ} (mp : 0 < m) :
    (∑ d∈m.divisors,∑ e∈(m/d).divisors,(ArithmeticFunction.moebius d:ℝ)*(ArithmeticFunction.moebius e:ℝ)/m)=
      (ArithmeticFunction.moebius m:ℝ)/m := by
  have v (d : ℕ) (hd : d∈m.divisors) :
      (∑ e∈(m/d).divisors,(ArithmeticFunction.moebius d:ℝ)*(ArithmeticFunction.moebius e:ℝ)/m)=
        if d=m then (ArithmeticFunction.moebius m:ℝ)/m else 0 := by
    rw [←sum_div,←mul_sum,moebius_sum]
    have eq : m/d=1 ↔ d=m := by
      have a:=Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
      constructor
      · intro h;simpa [h] using a
      · rintro rfl;exact Nat.div_self mp
    by_cases dm : d=m
    · subst d;simp [Nat.div_self mp]
    · simp [mt eq.mp dm,dm]
  rw [sum_congr rfl v]
  simp [mp.ne']

theorem hurwitz_determinant_triple_mass {n : ℕ} (np : 0<n) :
    (∑ z∈hurwitzDeterminantTriples n,hurwitzDeterminantWeight z/
      (((z.2.1*hurwitzDeterminantG z:ℕ):ℝ)*((z.2.2*hurwitzDeterminantG z:ℕ):ℝ)))=(n.totient:ℝ)/n := by
  rw [←hurwitz_totient_moebius_fraction np]
  trans ∑ z∈hurwitzDeterminantTriples n,(ArithmeticFunction.moebius z.2.1:ℝ)*(ArithmeticFunction.moebius z.2.2:ℝ)/z.1
  · apply sum_congr rfl;intro z hz
    obtain ⟨dp,ep,gp,id,_⟩:=hurwitz_determinant_index_facts hz
    simp only [hurwitzDeterminantWeight,Nat.cast_mul]
    have eq : (z.2.1:ℝ)*z.2.2*hurwitzDeterminantG z=z.1 := by exact_mod_cast id
    rw [←eq];field_simp [show (z.2.1:ℝ)≠0 by positivity,show (z.2.2:ℝ)≠0 by positivity,show (hurwitzDeterminantG z:ℝ)≠0 by positivity]
  · simp only [hurwitzDeterminantTriples,sum_sigma]
    exact sum_congr rfl (fun m hm=>primitive_divisor_mass (Nat.pos_of_mem_divisors hm))

private theorem count_hit (z : HurwitzDeterminantIndex) (K L : ℕ) {n : ℕ} (hz : z∈hurwitzDeterminantTriples n) :
    (∑ k∈Ioc 0 K,∑ l∈Ioc 0 L,if hurwitzDeterminantHit k l z then hurwitzDeterminantWeight z else 0)=
      hurwitzDeterminantWeight z*hurwitzCoprimePrefix (K/(z.2.1*hurwitzDeterminantG z)) (L/(z.2.2*hurwitzDeterminantG z)) := by
  let a:=z.2.1*hurwitzDeterminantG z
  let b:=z.2.2*hurwitzDeterminantG z
  let w:=hurwitzDeterminantWeight z
  obtain ⟨dp,ep,gp,_,_⟩:=hurwitz_determinant_index_facts hz
  have ap : 0<a:=Nat.mul_pos dp gp
  have bp : 0<b:=Nat.mul_pos ep gp
  let C (u v : ℕ) := if v.Coprime u then w else 0
  have rw' (u v : ℕ) : (if hurwitzDeterminantHit u v z then hurwitzDeterminantWeight z else 0)=
      if a∣u then (if b∣v then C (u/a) (v/b) else 0) else 0 := by
    by_cases hit : hurwitzDeterminantHit u v z
    · obtain ⟨da,db,co⟩ := (show a∣u ∧ b∣v ∧ (u/a).Coprime (v/b) from hit)
      rw [ite_eq_left hit,ite_eq_left da,ite_eq_left db]
      exact (ite_eq_left co.symm).symm
    · rw [ite_eq_right hit]
      by_cases da : a∣u
      · rw [ite_eq_left da];by_cases db : b∣v
        · rw [ite_eq_left db];exact (ite_eq_right (fun co : (v/b).Coprime (u/a)=>hit ⟨da,db,co.symm⟩)).symm
        · rw [ite_eq_right db]
      · rw [ite_eq_right da]
  simp_rw [rw']
  rw [show (∑ k∈Ioc 0 K,∑ l∈Ioc 0 L,if a∣k then (if b∣l then C (k/a) (l/b) else 0) else 0)=
    ∑ k∈(Ioc 0 K).filter (fun k=>a∣k),∑ l∈Ioc 0 L,if b∣l then C (k/a) (l/b) else 0 by
      rw [sum_filter];apply sum_congr rfl;intro k _;split_ifs <;> simp_all]
  rw [hurwitz_divisor_window ap]
  simp_rw [←sum_filter,hurwitz_divisor_window bp]
  simp only [Nat.zero_div,Nat.mul_div_cancel_left _ ap,Nat.mul_div_cancel_left _ bp]
  unfold hurwitzCoprimePrefix
  simp only [mul_sum,sum_filter,mul_ite,mul_one,mul_zero,C,w,a,b]

theorem hurwitz_determinant_prefix {n : ℕ} (np : 0<n) (K L : ℕ) :
    (∑ k∈Ioc 0 K,∑ l∈Ioc 0 L,hurwitzDeterminantDensity n k l)=
    ∑ z∈hurwitzDeterminantTriples n,hurwitzDeterminantWeight z*
      hurwitzCoprimePrefix (K/(z.2.1*hurwitzDeterminantG z)) (L/(z.2.2*hurwitzDeterminantG z)) := by
  let T:=hurwitzDeterminantTriples n
  have reform (k l : ℕ) (kp : 0<k) (lp : 0<l) :
      hurwitzDeterminantDensity n k l=∑ z∈T,if hurwitzDeterminantHit k l z then hurwitzDeterminantWeight z else 0 := by
    rw [hurwitz_determinant_triples_formula np kp lp,sum_filter]
  trans ∑ k∈Ioc 0 K,∑ l∈Ioc 0 L,∑ z∈T,if hurwitzDeterminantHit k l z then hurwitzDeterminantWeight z else 0
  · exact sum_congr rfl (fun k hk=>sum_congr rfl (fun l hl=>reform k l (mem_Ioc.mp hk).1 (mem_Ioc.mp hl).1))
  · simp_rw [sum_comm (s:=Ioc 0 L) (t:=T)]
    rw [sum_comm]
    exact sum_congr rfl (fun z hz=>count_hit z K L hz)

end YoungWu
end

-- DeterminantMean
section
open Finset Real
open scoped Classical
namespace YoungWu


private theorem card_budget (n : ℕ) :
    (hurwitzDeterminantTriples n).card≤n.divisors.card^3 := by
  let T:=hurwitzDeterminantTriples n
  let f (z : HurwitzDeterminantIndex) : ℕ×ℕ×ℕ := (z.1,z.2.1,z.2.2)
  have inj : Function.Injective f := by
    rintro ⟨m,d,e⟩ ⟨j,a,b⟩ h;simp only [f,Prod.mk.injEq] at h;obtain ⟨rfl,rfl,rfl⟩:=h;rfl
  have sub : T.image f⊆n.divisors×ˢ(n.divisors×ˢn.divisors) := by
    intro v hv;obtain ⟨z,hz,rfl⟩:=mem_image.mp hv
    obtain ⟨m,d,e⟩:=z
    obtain ⟨hm,hd,he⟩:=show m∈n.divisors ∧ d∈m.divisors ∧ e∈(m/d).divisors by simpa [T,hurwitzDeterminantTriples] using hz
    obtain ⟨mn,nn⟩:=Nat.mem_divisors.mp hm
    have dm := (Nat.mem_divisors.mp hd).1
    have en := (((Nat.mem_divisors.mp he).1.trans (Nat.div_dvd_of_dvd dm)).trans mn)
    exact mem_product.mpr ⟨hm,mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dm.trans mn,nn⟩,Nat.mem_divisors.mpr ⟨en,nn⟩⟩⟩
  have h:=card_le_card sub
  rw [card_image_of_injective _ inj,card_product,card_product] at h
  exact h.trans_eq (by ring)

private theorem scale_error {g a b : ℕ} (gp : 0<g) (ga : g≤a) (gb : g≤b) (K L : ℕ) :
    let U:ℕ:=K/a
    let V:ℕ:=L/b
    let Z:ℝ:=6/π^2
    (g:ℝ)*|hurwitzCoprimePrefix U V-Z*((K:ℝ)*L/((a:ℝ)*b))| ≤
      ((K:ℝ)+L)*(2+Z+log (1+(K:ℝ)+L)) := by
  intro U V Z
  have ap:=gp.trans_le ga
  have bp:=gp.trans_le gb
  have ar:=Nat.cast_pos (α:=ℝ).mpr ap
  have br:=Nat.cast_pos (α:=ℝ).mpr bp
  let X:ℝ:=(K:ℝ)/a
  let Y:ℝ:=(L:ℝ)/b
  have x:=floor_diff K a ap
  have y:=floor_diff L b bp
  change 0≤X-U ∧ X-U≤1 at x
  change 0≤Y-V ∧ Y-V≤1 at y
  have xn : 0≤X := by dsimp [X];positivity
  have yn : 0≤Y := by dsimp [Y];positivity
  have un : 0≤(U:ℝ) := Nat.cast_nonneg _
  have vn : 0≤(V:ℝ) := Nat.cast_nonneg _
  have gn : 0≤(g:ℝ) := Nat.cast_nonneg _
  have zn : 0≤Z := by dsimp [Z];positivity
  have gx : (g:ℝ)*X≤K := by
    dsimp only [X];rw [←mul_div_assoc,div_le_iff₀ ar]
    nlinarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ga : (g:ℝ)≤a) (Nat.cast_nonneg (α:=ℝ) K)]
  have gy : (g:ℝ)*Y≤L := by
    dsimp only [Y];rw [←mul_div_assoc,div_le_iff₀ br]
    nlinarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr gb : (g:ℝ)≤b) (Nat.cast_nonneg (α:=ℝ) L)]
  have sum : (g:ℝ)*(U+V:ℝ)≤(K:ℝ)+L := by
    nlinarith only [mul_le_mul_of_nonneg_left (sub_nonneg.mp x.1) gn,mul_le_mul_of_nonneg_left (sub_nonneg.mp y.1) gn,gx,gy]
  have small : (U:ℝ)+V≤(K:ℝ)+L := by
    exact add_le_add (Nat.cast_le.mpr (Nat.div_le_self ..)) (Nat.cast_le.mpr (Nat.div_le_self ..))
  have logb : log ((U:ℝ)+V)≤log (1+(K:ℝ)+L) := by
    rcases eq_or_lt_of_le (add_nonneg un vn) with h|h
    · rw [←h,log_zero];apply log_nonneg;linarith [Nat.cast_nonneg (α:=ℝ) K,Nat.cast_nonneg (α:=ℝ) L]
    · exact log_le_log h (by linarith)
  have lg : 0≤2+log (1+(K:ℝ)+L) := by
    have h:=log_nonneg (show 1≤1+(K:ℝ)+L by linarith [Nat.cast_nonneg (α:=ℝ) K,Nat.cast_nonneg (α:=ℝ) L]);linarith
  have disc := hurwitz_coprime_prefix_mean U V
  have q : (g:ℝ)*|hurwitzCoprimePrefix U V-Z*(U:ℝ)*V|≤((K:ℝ)+L)*(2+log (1+(K:ℝ)+L)) := by
    apply (mul_le_mul_of_nonneg_left disc gn).trans
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_left (add_le_add (le_refl 2) logb) (mul_nonneg gn (add_nonneg un vn))).trans (mul_le_mul_of_nonneg_right sum lg)
  have prod := mul_le_mul (sub_nonneg.mp x.1) (sub_nonneg.mp y.1) vn xn
  have dif : X*Y-(U:ℝ)*V≤X+Y := by
    nlinarith only [mul_le_mul_of_nonneg_right x.2 yn,mul_le_mul_of_nonneg_left y.2 un,x.1]
  have e : (g:ℝ)*|Z*(U:ℝ)*V-Z*((K:ℝ)*L/((a:ℝ)*b))|≤Z*((K:ℝ)+L) := by
    rw [show Z*(U:ℝ)*V-Z*((K:ℝ)*L/((a:ℝ)*b))=Z*((U:ℝ)*V-X*Y) by dsimp [X,Y];ring,
      abs_mul,abs_of_nonneg zn,abs_of_nonpos (sub_nonpos.mpr prod)]
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left dif gn) zn,
      mul_le_mul_of_nonneg_left (add_le_add gx gy) zn]
  apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (Z*(U:ℝ)*V) _) gn).trans
  rw [mul_add]
  exact (add_le_add q e).trans_eq (by ring)

set_option maxHeartbeats 800000 in

theorem hurwitz_determinant_prefix_mean {ε : ℝ} (ep : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ (n K L : ℕ),0<n →
    |(∑ k∈Ioc 0 K,∑ l∈Ioc 0 L,hurwitzDeterminantDensity n k l)-
      (6/π^2)*((n.totient:ℝ)/n)*K*L| ≤
      C*(n:ℝ)^ε*((K:ℝ)+L)*(2+6/π^2+log (1+(K:ℝ)+L)) := by
  obtain ⟨C,cp,divs⟩:=QuarticEqualGapDivisors.card_divisors_le_rpow (by positivity : 0<ε/3)
  refine ⟨C^3,by positivity,fun n K L np=>?_⟩
  let T:=hurwitzDeterminantTriples n
  let a (z : HurwitzDeterminantIndex):=z.2.1*hurwitzDeterminantG z
  let b (z : HurwitzDeterminantIndex):=z.2.2*hurwitzDeterminantG z
  let w:=hurwitzDeterminantWeight
  let Z:ℝ:=6/π^2
  let E:=((K:ℝ)+L)*(2+Z+log (1+(K:ℝ)+L))
  have E0 : 0≤E := by
    have h:=log_nonneg (show 1≤1+(K:ℝ)+L by linarith [Nat.cast_nonneg (α:=ℝ) K,Nat.cast_nonneg (α:=ℝ) L])
    dsimp [E,Z];positivity
  have one (z : HurwitzDeterminantIndex) (hz : z∈T) :
      |w z*hurwitzCoprimePrefix (K/a z) (L/b z)-Z*(w z/((a z:ℝ)*b z))*K*L|≤E := by
    obtain ⟨dp,ep,gp,_,_⟩:=hurwitz_determinant_index_facts hz
    let g:=hurwitzDeterminantG z
    have ga : g≤a z:=Nat.le_mul_of_pos_left _ dp
    have gb : g≤b z:=Nat.le_mul_of_pos_left _ ep
    have m (i : ℕ) : |(ArithmeticFunction.moebius i:ℝ)|≤1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=i)
    have wt : |w z|≤(g:ℝ) := by
      change |(ArithmeticFunction.moebius z.2.1:ℝ)*(ArithmeticFunction.moebius z.2.2:ℝ)*(g:ℝ)|≤g
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) g)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul (m z.2.1) (m z.2.2) (abs_nonneg _) zero_le_one) (Nat.cast_nonneg (α:=ℝ) g)).trans_eq (by ring)
    rw [show w z*hurwitzCoprimePrefix (K/a z) (L/b z)-Z*(w z/((a z:ℝ)*b z))*K*L=
      w z*(hurwitzCoprimePrefix (K/a z) (L/b z)-Z*((K:ℝ)*L/((a z:ℝ)*b z))) by ring,abs_mul]
    exact (mul_le_mul_of_nonneg_right wt (abs_nonneg _)).trans (scale_error gp ga gb K L)
  have num : (T.card:ℝ)≤C^3*(n:ℝ)^ε := by
    have t:=pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) (divs n np.ne') 3
    rw [mul_pow,←rpow_mul_natCast (Nat.cast_nonneg n),show ε/3*(3:ℕ)=ε by push_cast;ring] at t
    apply le_trans _ t;exact_mod_cast card_budget n
  rw [hurwitz_determinant_prefix np,←hurwitz_determinant_triple_mass np,mul_sum,sum_mul,sum_mul,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun z hz=>one z hz)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right num E0).trans_eq (by dsimp [E,Z];ring)

end YoungWu
end

-- DeterminantRectangles
section
open Finset Real
namespace YoungWu

noncomputable def hurwitzMeanDeterminant (n : ℕ) : ℝ := (6/π^2)*((n.totient:ℝ)/n)
noncomputable def hurwitzShortDeterminantError (n k l : ℕ) : ℝ := hurwitzDeterminantDensity n k l-hurwitzMeanDeterminant n

theorem hurwitz_mean_determinant_bounds (n : ℕ) : 0≤hurwitzMeanDeterminant n ∧ hurwitzMeanDeterminant n≤1 := by
  have z : (6:ℝ)/π^2≤1 := (div_le_one (sq_pos_of_pos pi_pos)).mpr (by nlinarith [pi_gt_three])
  unfold hurwitzMeanDeterminant
  refine ⟨by positivity,?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|np
  · simp
  · have q : (n.totient:ℝ)/n≤1 := (div_le_one (Nat.cast_pos.mpr np)).mpr (Nat.cast_le.mpr (Nat.totient_le n))
    exact (mul_le_mul z q (by positivity) zero_le_one).trans_eq (one_mul _)

private def rectangle (f : ℕ→ℕ→ℝ) (a b c d : ℕ) := ∑ i∈Ioc a b,∑ j∈Ioc c d,f i j

private theorem split_rect (f : ℕ→ℕ→ℝ) {a b c d : ℕ} (ab : a≤b) (cd : c≤d) :
    rectangle f a b c d=(rectangle f 0 b 0 d-rectangle f 0 a 0 d)-
      (rectangle f 0 b 0 c-rectangle f 0 a 0 c) := by
  have row (i : ℕ) : (∑ j∈Ioc c d,f i j)=(∑ j∈Ioc 0 d,f i j)-∑ j∈Ioc 0 c,f i j :=
    by linarith only [sum_Ioc_consecutive (f i) (Nat.zero_le c) cd]
  unfold rectangle;simp_rw [row]
  rw [sum_sub_distrib]
  have e (N : ℕ) := sum_Ioc_consecutive (fun i=>∑ j∈Ioc 0 N,f i j) (Nat.zero_le a) ab
  linarith only [e d,e c]

theorem hurwitz_determinant_rectangle_estimate {ε : ℝ} (ep : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ (n N : ℕ),0<n → ∀ {a b c d : ℕ},a≤b → b≤N → c≤d → d≤N →
    |∑ k∈Ioc a b,∑ l∈Ioc c d,hurwitzShortDeterminantError n k l|≤
      C*(n:ℝ)^ε*N*(2+6/π^2+log (1+2*N:ℝ)) := by
  obtain ⟨C,c0,H⟩:=hurwitz_determinant_prefix_mean ep
  refine ⟨8*C,by positivity,fun n N np a b c d ab bn cd dn=>?_⟩
  let f:=hurwitzShortDeterminantError n
  let S:=2+6/π^2+log (1+2*N:ℝ)
  let E:=C*(n:ℝ)^ε*(2*N:ℝ)*S
  have sp : 0≤S := by
    dsimp [S];have h:=log_nonneg (show (1:ℝ)≤1+2*N by linarith [Nat.cast_nonneg (α:=ℝ) N]);positivity
  have pre (u v : ℕ) (un : u≤N) (vn : v≤N) : |rectangle f 0 u 0 v|≤E := by
    have e : rectangle f 0 u 0 v=(∑ k∈Ioc 0 u,∑ l∈Ioc 0 v,hurwitzDeterminantDensity n k l)-hurwitzMeanDeterminant n*u*v := by
      simp only [rectangle,f,hurwitzShortDeterminantError,sum_sub_distrib,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul];ring
    rw [e]
    apply (H n u v np).trans
    have ub : (u:ℝ)+v≤2*N := by linarith only [(Nat.cast_le.mpr un : (u:ℝ)≤N),(Nat.cast_le.mpr vn : (v:ℝ)≤N)]
    have lg:=log_le_log (by positivity : 0<1+(u:ℝ)+v) (show (1:ℝ)+u+v≤1+2*N by linarith)
    have lp:=log_nonneg (show (1:ℝ)≤1+u+v by linarith [Nat.cast_nonneg (α:=ℝ) u,Nat.cast_nonneg (α:=ℝ) v])
    exact mul_le_mul (mul_le_mul_of_nonneg_left ub (by positivity)) (by dsimp [S];linarith only [lg]) (by positivity) (by positivity)
  change |rectangle f a b c d|≤_
  rw [split_rect _ ab cd]
  have x:=pre b d bn dn;have y:=pre a d (ab.trans bn) dn
  have z:=pre b c bn (cd.trans dn);have w:=pre a c (ab.trans bn) (cd.trans dn)
  apply (abs_sub ..).trans ((add_le_add ((abs_sub ..).trans (add_le_add x y)) ((abs_sub ..).trans (add_le_add z w))).trans_eq ?_)
  dsimp only [E,S];ring

end YoungWu
end

-- TotientDiscrepancy
section
open Real Finset MeasureTheory Set
open scoped Classical
namespace YoungWu


noncomputable def hurwitzTotientCount (N:ℕ) : ℝ := ∑ n∈Finset.Icc 1 N,(n.totient:ℝ)/n

noncomputable def hurwitzTotientDiscrepancy (t:ℝ) : ℝ := hurwitzTotientCount ⌊t⌋₊-(6/π^2)*t

theorem hurwitz_totient_floor_sum (N:ℕ) :
    hurwitzTotientCount N=∑ d∈Finset.Icc 1 N,((ArithmeticFunction.moebius d:ℝ)/d)*(N/d:ℕ) := by
  let I:=Finset.Icc 1 N
  let w (d:ℕ):=(ArithmeticFunction.moebius d:ℝ)/d
  have fs (n:ℕ) (hn:n∈I) : n.divisors=I.filter (fun d=>d∣n):=by
    have hn' : 0<n:= (Finset.mem_Icc.mp hn).1
    ext d
    simp only [Nat.mem_divisors,Finset.mem_filter,ne_eq,hn'.ne',not_false_eq_true,and_true]
    exact ⟨fun e=>⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos e hn',(Nat.le_of_dvd hn' e).trans (Finset.mem_Icc.mp hn).2⟩,e⟩,And.right⟩
  have vals (n:ℕ) (hn:n∈I) : (n.totient:ℝ)/n=∑ d∈I,if d∣n then w d else 0:=by
    rw [←hurwitz_totient_moebius_fraction (Finset.mem_Icc.mp hn).1,fs n hn,sum_filter]
  unfold hurwitzTotientCount
  rw [sum_congr rfl vals,sum_comm]
  apply sum_congr rfl;intro d hd
  have eq : I=Finset.Ioc 0 N:=by ext;simp [I];omega
  rw [←sum_filter,eq,hurwitz_divisor_window (Finset.mem_Icc.mp hd).1]
  simp [w,mul_comm]

theorem hurwitz_totient_prefix_error (N:ℕ) (np:0<N) :
    |hurwitzTotientCount N-(6/π^2)*N|≤2+log N := by
  let w (d:ℕ):=(ArithmeticFunction.moebius d:ℝ)
  let B:=(N:ℝ)*(∑ d∈Finset.Icc 1 N,w d/(d:ℝ)^2)
  have floor (d:ℕ) (hd:d∈Finset.Icc 1 N) :
      |w d/(d:ℝ)*(N/d:ℕ)-(N:ℝ)*(w d/(d:ℝ)^2)|≤(d:ℝ)⁻¹:=by
    have dp:= (Finset.mem_Icc.mp hd).1
    have f:=floor_diff N d dp
    have mw : |w d|≤1:=by dsimp only [w];exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
    rw [show w d/(d:ℝ)*(N/d:ℕ)-(N:ℝ)*(w d/(d:ℝ)^2)=-(w d*((N:ℝ)/d-(N/d:ℕ))*(d:ℝ)⁻¹) by ring,
      abs_neg,abs_mul,abs_mul,abs_of_nonneg f.1,abs_of_nonneg ((inv_nonneg.mpr (Nat.cast_nonneg d)) : 0≤(d:ℝ)⁻¹)]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul mw f.2 f.1 zero_le_one) (inv_nonneg.mpr (Nat.cast_nonneg d))).trans_eq
    ring
  have first : |hurwitzTotientCount N-B|≤1+log N := by
    rw [hurwitz_totient_floor_sum];dsimp only [B];rw [mul_sum,←sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum floor).trans (harmonic_bound N))
  have sec : |B-(6/π^2)*N|≤1 := by
    dsimp only [B];rw [mul_comm (6/π^2) (N:ℝ),←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_sub_comm]
    apply (mul_le_mul_of_nonneg_left (density_tail np) (Nat.cast_nonneg (α:=ℝ) N)).trans_eq
    field_simp [show (N:ℝ)≠0 by positivity]
  exact (abs_sub_le _ B _).trans ((add_le_add first sec).trans_eq (by ring))

theorem hurwitz_totient_small {t:ℝ} (tl:t<1) : hurwitzTotientDiscrepancy t= -(6/π^2)*t := by
  simp [hurwitzTotientDiscrepancy,hurwitzTotientCount,Nat.floor_eq_zero.mpr tl]

theorem hurwitz_totient_large {t:ℝ} (h:1≤t) : |hurwitzTotientDiscrepancy t|≤3+log t := by
  let n:=⌊t⌋₊
  have np : 0<n:=Nat.floor_pos.mpr h
  have nn : (n:ℝ)≤t:=Nat.floor_le (zero_le_one.trans h)
  have err:=hurwitz_totient_prefix_error n np
  have c1:6/π^2≤(1:ℝ):=by have pi:=pi_gt_three;rw [div_le_iff₀ (by positivity : 0<π^2)];nlinarith
  have e : |(6/π^2)*(n:ℝ)-(6/π^2)*t|≤1:=by
    rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0≤6/π^2),abs_of_nonpos (sub_nonpos.mpr nn)]
    apply (mul_le_mul c1 (by linarith [Nat.lt_floor_add_one t] : -((n:ℝ)-t)≤1) (by linarith) zero_le_one).trans_eq
    norm_num
  apply (abs_sub_le _ ((6/π^2)*(n:ℝ)) _).trans ((add_le_add err e).trans ?_)
  linarith only [log_le_log (Nat.cast_pos.mpr np) nn]

theorem hurwitz_totient_discrepancy_measurable : Measurable hurwitzTotientDiscrepancy := by
  unfold hurwitzTotientDiscrepancy
  exact ((measurable_of_countable hurwitzTotientCount).comp Nat.measurable_floor).sub (measurable_const.mul measurable_id)

end YoungWu
end

-- ShortAbelMask
section
open Real Finset
namespace YoungWu

private noncomputable def weight (K i : ℕ) : ℂ := ((K:ℝ)/(i:ℝ):ℝ)

private theorem inv_variation {K a b : ℕ} (kp : 0<K) (ka : K≤a) (ab : a≤b) (bk : b≤K+K) :
    hurwitzWindowVariation a b (weight K)≤2 := by
  have hK : (0:ℝ)<K:=Nat.cast_pos.mpr kp
  let w (i : ℕ):=(K:ℝ)/i
  have wb : w b≤1 := (div_le_one (Nat.cast_pos.mpr (lt_of_lt_of_le kp (ka.trans ab)))).mpr (Nat.cast_le.mpr (ka.trans ab))
  have step {i : ℕ} (hi : i∈Ioc a (b-1)) : ‖weight K (i+1)-weight K i‖≤1/(K:ℝ) := by
    have ik : K ≤ i :=ka.trans (mem_Ioc.mp hi).1.le
    have ip : (0:ℝ) < i:=Nat.cast_pos.mpr (lt_of_lt_of_le kp ik)
    have ir : (K:ℝ) ≤ i:=Nat.cast_le.mpr ik
    have eq : w (i+1)-w i= -(K:ℝ)/((i:ℝ)*(i+1)) := by dsimp only [w];push_cast;field_simp;ring
    change ‖((w (i+1):ℝ):ℂ)-((w i:ℝ):ℂ)‖≤_
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,eq,abs_div,abs_neg,abs_of_pos hK,abs_of_pos (by positivity)]
    rw [div_le_div_iff₀ (by positivity) hK,one_mul]
    nlinarith only [mul_le_mul ir ir hK.le ip.le,ip.le]
  unfold hurwitzWindowVariation
  have wb' : ‖weight K b‖≤1:=by simpa [weight,w,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(K:ℝ)/b)] using wb
  apply (add_le_add wb' (sum_le_sum (fun i hi=>step hi))).trans
  simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc]
  have n : b-1-a≤K := by omega
  have t : ((b-1-a:ℕ):ℝ)*(1/(K:ℝ))≤1:=by rw [←div_eq_mul_one_div,div_le_one hK];exact_mod_cast n
  linarith only [t]

end YoungWu
end

import Conjectures.Goldbach.AlpogeRouteRatiosWideBoxFrequencyResidual.Coefficients
import Conjectures.Goldbach.AlpogeRouteRatiosWideBoxFrequencyResidual.Bounds
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEnvelope

-- Adapted from the wide-box estimates by fboostr (eed62c2958ab) and Gou parity recovery.
section

open Complex MeasureTheory Set GouMellinSelector GouMellinUniform GouParityRecovery
open scoped Classical Topology

namespace AlpogeGammaBeta

private theorem beta_half_le_two {z : ℂ} (hz : 1 ≤ z.re) :
    ‖Complex.betaIntegral z (1/2)‖ ≤ 2 := by
  let f (x : ℝ) : ℂ := (x : ℂ)^(z-1)*(1-(x : ℂ))^((1/2 : ℂ)-1)
  let g (x : ℝ) : ℂ := (x : ℂ)^((1 : ℂ)-1)*(1-(x : ℂ))^((1/2 : ℂ)-1)
  have hf : IntegrableOn f (Ioo 0 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp
    exact Complex.betaIntegral_convergent (show 0 < z.re by linarith) (by norm_num)
  have hg : IntegrableOn g (Ioo 0 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp
    exact Complex.betaIntegral_convergent (u := (1 : ℂ)) (v := (1/2 : ℂ)) (by norm_num) (by norm_num)
  have hf_eq : Complex.betaIntegral z (1/2) = ∫ x in Ioo 0 1, f x := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hg_eq : Complex.betaIntegral 1 (1/2) = ∫ x in Ioo 0 1, g x := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hnorm_le (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : ‖f x‖ ≤ ‖g x‖ := by
    simp only [f, g, sub_self, cpow_zero, one_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.sub_re, Complex.one_re]
      exact Real.rpow_le_one hx.1.le hx.2.le (sub_nonneg.mpr hz))
  have hgre (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : ‖g x‖ = (g x).re := by
    have he : (1 : ℂ)-(x : ℂ) = ((1-x : ℝ) : ℂ) := by push_cast; rfl
    have he' : (1/2 : ℂ)-1 = ((1/2-1 : ℝ) : ℂ) := by push_cast; rfl
    simp only [g, sub_self, cpow_zero, one_mul, he, he']
    rw [← Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le), Complex.ofReal_re, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)]
  calc
    ‖Complex.betaIntegral z (1/2)‖ ≤ ∫ x in Ioo 0 1, ‖f x‖ := by
      rw [hf_eq]
      exact norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioo 0 1, ‖g x‖ := setIntegral_mono_on hf.norm hg.norm measurableSet_Ioo hnorm_le
    _ = (Complex.betaIntegral 1 (1/2)).re := by
      rw [hg_eq, ← RCLike.re_to_complex, ← integral_re hg]
      exact setIntegral_congr_fun measurableSet_Ioo hgre
    _ = 2 := by
      rw [← Complex.betaIntegral_symm, Complex.betaIntegral_eval_one_right (by norm_num)]
      norm_num

theorem gamma_half_ratio_le {s : ℂ} (hs : 1/2 ≤ s.re) (hs' : s.re ≤ 1) :
    ‖Complex.Gamma (s+1/2) / Complex.Gamma s‖ ≤ Real.exp 2 * (1+|s.im|) := by
  have hs0 : 0 < s.re := by linarith
  have hG := Complex.Gamma_ne_zero_of_re_pos hs0
  have hh : (1/2 : ℂ).re > 0 := by norm_num
  have hGhalf := Complex.Gamma_ne_zero_of_re_pos hh
  have hB := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := s+1/2) (t := (1/2 : ℂ)) (by simp; linarith) hh
  rw [show s + 1/2 + 1/2 = s + 1 by ring,
    Complex.Gamma_add_one s (by intro h; rw [h] at hs0; simp at hs0)] at hB
  have hratio : Complex.Gamma (s+1/2) / Complex.Gamma s =
      s * Complex.betaIntegral (s+1/2) (1/2) / Complex.Gamma (1/2) := by
    apply (div_eq_div_iff hG hGhalf).mpr
    rw [hB]
    ring
  have hnormHalf : (1 : ℝ) ≤ ‖Complex.Gamma (1/2)‖ := by
    rw [Complex.Gamma_one_half_eq]
    have hcast : ((Real.pi ^ (1/2 : ℝ) : ℝ) : ℂ) = (Real.pi : ℂ) ^ (1/2 : ℂ) := by
      simpa using Complex.ofReal_cpow Real.pi_pos.le (1/2 : ℝ)
    rw [← hcast, ← Real.sqrt_eq_rpow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.le_sqrt (by norm_num) Real.pi_pos.le).2 (by nlinarith [Real.pi_gt_three])
  have hnormS : ‖s‖ ≤ 1+|s.im| := (Complex.norm_le_abs_re_add_abs_im s).trans (by
    rw [abs_of_pos hs0]
    linarith)
  have hbeta := beta_half_le_two (z := s+1/2) (by simp; linarith)
  have hexp : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  rw [hratio, norm_div, norm_mul]
  calc
    _ ≤ ‖s‖ * ‖Complex.betaIntegral (s+1/2) (1/2)‖ :=
      div_le_self (by positivity) hnormHalf
    _ ≤ (1+|s.im|)*2 :=
      mul_le_mul hnormS hbeta (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hexp (by positivity)

end AlpogeGammaBeta

namespace AlpogeSqrtWideCoefficients
noncomputable section

open ResidualFrequencyCoefficients

def sinc (x : ℝ) : ℝ :=
  if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))

def damp (x : ℝ) : ℂ := ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)

def mellinW (s t : ℂ) : ℂ :=
  Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) / Complex.Gamma (s+t+1) * mellin damp (s+t+1)

private theorem exact_selector :
    (fun x : ℝ => (GouExactSelector.select x : ℂ)) = damp := by
  funext x
  have hs : Real.sinc (Real.pi*(x-1)) = sinc x := by
    by_cases hx : x = 1
    · simp [sinc,hx]
    · rw [sinc, ite_eq_right hx,
        Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx))]
  simp only [GouExactSelector.select,damp,hs]

private theorem real_mellin {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    mellinW s t = Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) * mixing (s+t+1) := by
  have hst : 0 < (s+t+1).re := by simp; linarith
  have hG := Complex.Gamma_ne_zero_of_re_pos hst
  rw [mellinW, ← exact_selector, mellin_selector hst, integral_mul_const, mixing]
  let J : ℂ := ∫ p, Complex.exp (-(freq p:ℂ)*Complex.I)*
    (GouLaplaceDecay.rate (freq p))^(-(s+t+1)) ∂box
  change Complex.Gamma (s+1/2)*Complex.Gamma (t+1/2)/Complex.Gamma (s+t+1) *
    (Complex.exp 20/4 * (J * Complex.Gamma (s+t+1))) =
      Complex.Gamma (s+1/2)*Complex.Gamma (t+1/2)*(Complex.exp 20/4*J)
  field_simp [hG]

private def arch (q : ℕ) (a b : ℂ) :=
  (2*Real.pi:ℂ)^(a+b)/(4*(q:ℂ)^(a+b-1))

private theorem inverse_eq {q : ℕ} [NeZero q] {a b s t : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hs : 0 < s.re) (ht : 0 < t.re) :
    mellinW s t / (h q 0 a b-h q 1 a b)=
      (Complex.Gamma (s+1/2)/Complex.Gamma a)*(Complex.Gamma (t+1/2)/Complex.Gamma b)*
      arch q a b*mixing (s+t+1)/cosAt (a+b) := by
  rw [real_mellin hs ht,parity_denominator a b ha hb,Complex.Gammaℂ_def,Complex.Gammaℂ_def]
  have hp : (2*Real.pi:ℂ)≠0 := by exact_mod_cast (ne_of_gt (mul_pos (by norm_num) Real.pi_pos))
  have hga := Complex.Gamma_ne_zero_of_re_pos ha
  have hgb := Complex.Gamma_ne_zero_of_re_pos hb
  have hpow : (2*Real.pi:ℂ)^(-a)*(2*Real.pi:ℂ)^(-b)=(2*Real.pi:ℂ)^(-(a+b)) := by
    rw [← Complex.cpow_add _ _ hp]
    congr 1
    ring
  have hid : (q:ℂ)^(a+b-1)*(2*(2*Real.pi:ℂ)^(-a)*Complex.Gamma a)*
      (2*(2*Real.pi:ℂ)^(-b)*Complex.Gamma b)=
      4*(q:ℂ)^(a+b-1)*(2*Real.pi:ℂ)^(-(a+b))*Complex.Gamma a*Complex.Gamma b := by
    calc
      _ = 4*(q:ℂ)^(a+b-1)*((2*Real.pi:ℂ)^(-a)*(2*Real.pi:ℂ)^(-b))*Complex.Gamma a*Complex.Gamma b := by ring
      _ = _ := by rw [hpow]
  rw [hid,Complex.cpow_neg]
  unfold arch cosAt
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp

private theorem arch_bound (q : ℕ) (hq : 3 ≤ q) (a b : ℂ) (η : ℝ)
    (hlo : 1+(3/2)*η ≤ a.re+b.re) (hhi : a.re+b.re ≤ 2) :
    ‖arch q a b‖ ≤ (2*Real.pi)^2 * (q:ℝ)^(-(3/2)*η) := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 : (0:ℝ) < q := zero_lt_one.trans_le hq1
  have h2π : 0 < 2*Real.pi := by positivity
  have h2π1 : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  unfold arch
  rw [norm_div,norm_mul]
  simp only [show ‖(4:ℂ)‖=(4:ℝ) by norm_num]
  rw [show (2*Real.pi:ℂ)=((2*Real.pi:ℝ):ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos h2π, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_re]
  have hb : ((2*Real.pi) ^ (a.re+b.re)) / 4 ≤ (2*Real.pi)^2 := by
    refine (div_le_self (Real.rpow_nonneg h2π.le _) (by norm_num)).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le h2π1 hhi).trans_eq (Real.rpow_two _)
  calc
    _ = ((2*Real.pi) ^ (a.re+b.re) / 4) * (q:ℝ)^(-(a.re+b.re-1)) := by
      rw [Real.rpow_neg hq0.le]
      ring
    _ ≤ _ := mul_le_mul hb (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
      (Real.rpow_nonneg hq0.le _) (by positivity)

private def Lconst : ℝ := 2*Real.exp (20+Real.pi)

private theorem mixed_height {η : ℝ} {w z : ℂ} (hη : 0 < η) (hw : 0 ≤ w.re)
    (hlo : 1+η ≤ z.re) (hhi : z.re ≤ 2) (hh : |w.im| ≤ |z.im|+2) :
    ‖mixing (w+1)‖ * ‖(cosAt z)⁻¹‖ ≤
      Lconst/η * Real.exp (-(Real.pi/3)*|w.im|) := by
  have hM : ‖mixing (w+1)‖ ≤ Real.exp 20 * Real.exp (Real.pi/6*|(w+1).im|) :=
    mixing_bound (by rw [Complex.add_re,Complex.one_re]; linarith)
  simp only [Complex.add_im, Complex.one_im, add_zero] at hM
  have hC := cos_at_inv_bound hη hlo hhi
  have he : Real.exp (Real.pi/6*|w.im|) * Real.exp (-(Real.pi/2)*|z.im|) ≤
      Real.exp (Real.pi) * Real.exp (-(Real.pi/3)*|w.im|) := by
    rw [← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0 ≤ Real.pi/2 by positivity) (show 0 ≤ |z.im|+2-|w.im| by linarith)]
  calc
    _ ≤ (Real.exp 20*Real.exp (Real.pi/6*|w.im|))*(2/η*Real.exp (-(Real.pi/2)*|z.im|)) :=
      mul_le_mul hM hC (norm_nonneg _) (by positivity)
    _ = (Real.exp 20 * (2/η)) *
        (Real.exp (Real.pi/6*|w.im|) * Real.exp (-(Real.pi/2)*|z.im|)) := by ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq
      unfold Lconst
      rw [Real.exp_add]
      ring

private theorem gamma_cos_bound {C η : ℝ} (hC : 0 < C) (hΓ : Γbound C) {s t a b : ℂ}
    (hη : 0 < η) (hη₁ : η ≤ 1/16) (hs : s.re = 1/2+η) (ht : t.re = 1/2+η)
    (hδ : |(a-b).im| ≤ |s.im|+|t.im|+2) :
    ‖Complex.Gamma s‖ * ‖Complex.Gamma t‖ * ‖cosAt (a-b)‖ ≤
      (C^2*Real.exp Real.pi) * height s ^ η * height t ^ η := by
  have h₁ := (hΓ s (by linarith) (by linarith)).1
  have h₂ := (hΓ t (by linarith) (by linarith)).1
  have h₃ := cos_at_upper (a-b)
  have he : Real.exp (-(Real.pi/2)*|s.im|) * Real.exp (-(Real.pi/2)*|t.im|) *
      Real.exp (Real.pi/2*|(a-b).im|) ≤ Real.exp Real.pi := by
    rw [← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0 ≤ Real.pi/2 by positivity) (show 0 ≤ |s.im|+|t.im|+2-|(a-b).im| by linarith)]
  calc
    _ ≤ (C*weight s)*(C*weight t)*Real.exp (Real.pi/2*|(a-b).im|) :=
      mul_le_mul
        (mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg hC.le (weight_pos s).le))
        h₃ (norm_nonneg _) (mul_nonneg (mul_nonneg hC.le (weight_pos s).le) (mul_nonneg hC.le (weight_pos t).le))
    _ = (C^2 * height s ^ η * height t ^ η) *
      (Real.exp (-(Real.pi/2)*|s.im|) * Real.exp (-(Real.pi/2)*|t.im|) *
        Real.exp (Real.pi/2*|(a-b).im|)) := by
      unfold weight
      rw [show s.re - 1/2 = η by linarith, show t.re - 1/2 = η by linarith]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left he (mul_nonneg
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (height_pos s).le _))
      (Real.rpow_nonneg (height_pos t).le _))).trans_eq (by ring)

private theorem mixed_geometry {s t u v : ℂ} {ρ : ℝ} (hρ : ρ ≤ 1)
    (hu : ‖u‖ ≤ ρ) (hv : ‖v‖ ≤ ρ) :
    |(s+t).im| ≤ |(s+u+(t+v)).im|+2 ∧
      |(s+u-(t+v)).im| ≤ |s.im|+|t.im|+2 := by
  have huI := (Complex.abs_im_le_norm u).trans hu
  have hvI := (Complex.abs_im_le_norm v).trans hv
  constructor
  · have hj := abs_add_le (s+u+(t+v)).im (-(u.im + v.im))
    rw [show (s+u+(t+v)).im + -(u.im+v.im) = (s+t).im by simp [Complex.add_im]; ring,
      abs_neg] at hj
    linarith [abs_add_le u.im v.im]
  · have h₁ := abs_add_le s.im u.im
    have h₂ := abs_add_le t.im v.im
    rw [Complex.sub_im, Complex.add_im, Complex.add_im]
    linarith [abs_sub (s.im+u.im) (t.im+v.im)]

private theorem gamma_shift_norm {s : ℂ} (hs : 1/2 ≤ s.re) (hs' : s.re ≤ 1) :
    ‖Complex.Gamma (s+1/2)‖ ≤ (Real.exp 2 * height s) * ‖Complex.Gamma s‖ := by
  have hn := Complex.Gamma_ne_zero_of_re_pos (show 0 < s.re by linarith)
  have he := AlpogeGammaBeta.gamma_half_ratio_le hs hs'
  rw [norm_div] at he
  exact (div_le_iff₀ (norm_pos_iff.mpr hn)).mp he

private theorem gamma_near_shift {s a : ℂ} {ρ R : ℝ} (hs : 1/2 ≤ s.re) (hs' : s.re ≤ 1)
    (h : ‖Complex.Gamma s / Complex.Gamma a‖ ≤ R * height s^ρ) :
    ‖Complex.Gamma (s+1/2) / Complex.Gamma a‖ ≤ (Real.exp 2 * R) * height s^(1+ρ) := by
  rw [norm_div] at h ⊢
  calc
    _ ≤ ((Real.exp 2 * height s)*‖Complex.Gamma s‖)/‖Complex.Gamma a‖ :=
      div_le_div_of_nonneg_right (gamma_shift_norm hs hs') (norm_nonneg _)
    _ = (Real.exp 2 * height s)*(‖Complex.Gamma s‖/‖Complex.Gamma a‖) := by ring
    _ ≤ (Real.exp 2 * height s)*(R*height s^ρ) :=
      mul_le_mul_of_nonneg_left h (mul_nonneg (Real.exp_pos _).le (height_pos s).le)
    _ = _ := by
      rw [Real.rpow_add (height_pos s), Real.rpow_one]
      ring

private theorem gamma_cos_shift {C η : ℝ} (hC : 0 < C) (hΓ : Γbound C) {s t a b : ℂ}
    (hη : 0 < η) (hη₁ : η ≤ 1/16) (hs : s.re = 1/2+η) (ht : t.re = 1/2+η)
    (hδ : |(a-b).im| ≤ |s.im|+|t.im|+2) :
    ‖Complex.Gamma (s+1/2)‖ * ‖Complex.Gamma (t+1/2)‖ * ‖cosAt (a-b)‖ ≤
      ((Real.exp 2)^2*C^2*Real.exp Real.pi) * height s ^ (1+η) * height t ^ (1+η) := by
  have hS := gamma_shift_norm (s:=s) (by linarith) (by linarith)
  have hT := gamma_shift_norm (s:=t) (by linarith) (by linarith)
  have hC0 := gamma_cos_bound hC hΓ hη hη₁ hs ht hδ
  calc
    _ ≤ ((Real.exp 2*height s)*‖Complex.Gamma s‖) *
         ((Real.exp 2*height t)*‖Complex.Gamma t‖) * ‖cosAt (a-b)‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hS hT (norm_nonneg _)
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le (height_pos s).le) (norm_nonneg _)))
        (norm_nonneg _)
    _ = ((Real.exp 2)^2*height s*height t) *
         (‖Complex.Gamma s‖ * ‖Complex.Gamma t‖ * ‖cosAt (a-b)‖) := by ring
    _ ≤ ((Real.exp 2)^2*height s*height t) *
         ((C^2*Real.exp Real.pi)*height s^η*height t^η) :=
      mul_le_mul_of_nonneg_left hC0
        (mul_nonneg (mul_nonneg (sq_nonneg _) (height_pos s).le) (height_pos t).le)
    _ = _ := by
      rw [Real.rpow_add (height_pos s), Real.rpow_add (height_pos t), Real.rpow_one,
        Real.rpow_one]
      ring

theorem both_coefficients :
    ∃ K : ℝ, 0 < K ∧ ∀ (η ρ : ℝ), 0 < η → η ≤ 1/16 → 0 ≤ ρ → ρ ≤ η/4 →
      ∀ (q : ℕ), 3 ≤ q → ∀ (s t u v : ℂ), s.re = 1/2+η → t.re = 1/2+η →
        ‖u‖ ≤ ρ → ‖v‖ ≤ ρ →
        let a := s+u
        let b := t+v
        let D := h q 0 a b-h q 1 a b
        let J := Real.exp (-(Real.pi/3)*|(s+t).im|)
        D ≠ 0 ∧
        ‖mellinW s t / D‖ ≤ (K/η) * (q : ℝ)^(-(3/2)*η) *
          (height s)^(1+ρ) * (height t)^(1+ρ) * J ∧
        ‖mellinW s t * (h q 0 a b+h q 1 a b) / D‖ ≤
          (K/η) * (height s)^(1+η) * (height t)^(1+η) * J := by
  obtain ⟨C,hC,hΓ⟩ := gamma_envelope
  let R := Real.exp 2 * (C^2 * (2 * Real.exp (Real.pi/2)))
  let A := (2*Real.pi)^2
  let K₁ := R^2*A*Lconst
  let K₂ := (Real.exp 2)^2*C^2*Real.exp Real.pi*Lconst
  have hR : 0 < R := by dsimp [R]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hL : 0 < Lconst := by unfold Lconst; positivity
  have hK₁ : 0 < K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0 < K₂ := by dsimp [K₂]; positivity
  refine ⟨K₁+K₂,by positivity,?_⟩
  intro η ρ hη hη₁ _hρ₀ hρ q hq s t u v hs ht hu hv
  dsimp only
  let a := s+u
  let b := t+v
  let D := h q 0 a b-h q 1 a b
  let J := Real.exp (-(Real.pi/3)*|(s+t).im|)
  have huR := abs_le.mp ((Complex.abs_re_le_norm u).trans hu)
  have hvR := abs_le.mp ((Complex.abs_re_le_norm v).trans hv)
  have huI := (Complex.abs_im_le_norm u).trans hu
  have hvI := (Complex.abs_im_le_norm v).trans hv
  have ha : a.re=s.re+u.re := rfl
  have hb : b.re=t.re+v.re := rfl
  have ha₀ : 1/2 ≤ a.re := by linarith [huR.1]
  have ha₁ : a.re ≤ 3/4 := by linarith [huR.2]
  have hb₀ : 1/2 ≤ b.re := by linarith [hvR.1]
  have hb₁ : b.re ≤ 3/4 := by linarith [hvR.2]
  have hlo : 1+(3/2)*η ≤ a.re+b.re := by linarith [huR.1,hvR.1]
  have hhi : a.re+b.re < 2 := by linarith [ha₁,hb₁]
  have hρ₁ : ρ ≤ 1 := by linarith
  have has : |s.im-a.im| ≤ ρ := by
    simpa [a, Complex.add_im, show s.im-(s.im+u.im) = -u.im by ring] using huI
  have hbt : |t.im-b.im| ≤ ρ := by
    simpa [b, Complex.add_im, show t.im-(t.im+v.im) = -v.im by ring] using hvI
  have hg := mixed_geometry (s:=s) (t:=t) hρ₁ hu hv
  have hInv := mixed_height hη (w:=s+t) (z:=a+b)
    (by rw [Complex.add_re]; linarith) (by rw [Complex.add_re]; linarith) (by rw [Complex.add_re]; linarith) hg.1
  have hs' : 0 < s.re := by linarith
  have ht' : 0 < t.re := by linarith
  have ha' : 0 < a.re := by linarith
  have hb' : 0 < b.re := by linarith
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hJ : 0 < J := Real.exp_pos _
  have hpow (x : ℂ) (e : ℝ) : 0 ≤ height x ^ e := Real.rpow_nonneg (height_pos x).le _
  let : NeZero q := ⟨by omega⟩
  refine ⟨parity_denominator_ne ha' hb' (by linarith) hhi, ?_, ?_⟩
  · change ‖mellinW s t / D‖ ≤ ((K₁+K₂)/η) * (q:ℝ)^(-(3/2)*η)*height s^(1+ρ)*height t^(1+ρ)*J
    have hRs : ‖Complex.Gamma (s+1/2) / Complex.Gamma a‖ ≤ R * height s^(1+ρ) :=
      gamma_near_shift (by linarith) (by linarith)
        (gamma_near hC hΓ (by linarith) (by linarith) ha₀ ha₁ hρ₁ (by linarith [huR.1]) has)
    have hRt : ‖Complex.Gamma (t+1/2) / Complex.Gamma b‖ ≤ R * height t^(1+ρ) :=
      gamma_near_shift (by linarith) (by linarith)
        (gamma_near hC hΓ (by linarith) (by linarith) hb₀ hb₁ hρ₁ (by linarith [hvR.1]) hbt)
    calc
      _ = ‖Complex.Gamma (s+1/2)/Complex.Gamma a‖ * ‖Complex.Gamma (t+1/2)/Complex.Gamma b‖ *
        ‖arch q a b‖ * (‖mixing (s+t+1)‖ * ‖(cosAt (a+b))⁻¹‖) := by
        dsimp only [D]
        rw [inverse_eq ha' hb' hs' ht', div_eq_mul_inv]
        simp only [norm_mul]
        ring
      _ ≤ (R*height s^(1+ρ))*(R*height t^(1+ρ))*(A*(q:ℝ)^(-(3/2)*η))*(Lconst/η*J) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul hRs hRt (norm_nonneg _) ?_)
            (arch_bound q hq a b η hlo hhi.le) (norm_nonneg _) ?_) hInv (by positivity) ?_
        · exact mul_nonneg hR.le (hpow s (1+ρ))
        · exact mul_nonneg (mul_nonneg hR.le (hpow s (1+ρ))) (mul_nonneg hR.le (hpow t (1+ρ)))
        · exact mul_nonneg (mul_nonneg (mul_nonneg hR.le (hpow s (1+ρ))) (mul_nonneg hR.le (hpow t (1+ρ))))
            (mul_nonneg hA.le (Real.rpow_nonneg hq'.le _))
      _ = K₁/η * (q:ℝ)^(-(3/2)*η)*height s^(1+ρ)*height t^(1+ρ)*J := by
        unfold K₁
        ring
      _ ≤ _ := by
        have h := div_le_div_of_nonneg_right (le_add_of_nonneg_right hK₂.le : K₁ ≤ K₁+K₂) hη.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hq'.le _)) (hpow s (1+ρ))) (hpow t (1+ρ))) hJ.le
  · change ‖mellinW s t * (h q 0 a b+h q 1 a b)/D‖ ≤ ((K₁+K₂)/η)*height s^(1+η)*height t^(1+η)*J
    have hΓcos := gamma_cos_shift hC hΓ hη hη₁ hs ht hg.2
    calc
      _ = ‖Complex.Gamma (s+1/2)‖*‖Complex.Gamma (t+1/2)‖*‖cosAt (a-b)‖*
          (‖mixing (s+t+1)‖ * ‖(cosAt (a+b))⁻¹‖) := by
        dsimp only [D]
        rw [mul_div_assoc,parity_quotient (q:=q) ha' hb',real_mellin hs' ht',div_eq_mul_inv]
        simp only [norm_mul,cosAt]
        ring_nf
        simp only [norm_mul, mul_assoc]
      _ ≤ (((Real.exp 2)^2*C^2*Real.exp Real.pi)*height s^(1+η)*height t^(1+η))*(Lconst/η*J) :=
        mul_le_mul hΓcos hInv (by positivity)
          (mul_nonneg (mul_nonneg (by positivity) (hpow s (1+η))) (hpow t (1+η)))
      _ = K₂/η*height s^(1+η)*height t^(1+η)*J := by
        unfold K₂
        ring
      _ ≤ _ := by
        have h := div_le_div_of_nonneg_right (le_add_of_nonneg_left hK₁.le : K₂ ≤ K₁+K₂) hη.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h (hpow s (1+η))) (hpow t (1+η))) hJ.le

end
end AlpogeSqrtWideCoefficients

end
open scoped Topology Classical
open Complex Set Metric GouParityRecovery GouMainAnalytic GouDoubleMellin GouParityError GouMainParity GouDirectKernelBound
namespace SqrtWideCore
noncomputable section
def sw (s t : ℂ) : ℂ :=
  Complex.Gamma (s+1/2)*Complex.Gamma (t+1/2)/Complex.Gamma (s+t+1)*
    mellin (fun x : ℝ => ((Real.exp (20*(1-x))*(if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1)))^2 : ℝ):ℂ)) (s+t+1)

def shiftedError (q:ℕ) [NeZero q] (a b s t:ℂ) : ℂ :=
  2*(sw s t/(h q 0 a b-h q 1 a b))*error q (1-b) (1-a) s t-
    (sw s t*(h q 0 a b+h q 1 a b)/(h q 0 a b-h q 1 a b))*error q a b s t

theorem shifted_curve_diff (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q] (hq:1<q)
    {U:Set ℂ} (hU:IsOpen U) {a b:ℂ→ℂ} (ha:DifferentiableOn ℂ a U) (hb:DifferentiableOn ℂ b U)
    (haR:∀z∈U,1/4<(a z).re ∧ (a z).re<3/4)
    (hbR:∀z∈U,1/4<(b z).re ∧ (b z).re<3/4)
    (hab:∀z∈U,1<(a z).re+(b z).re) (s t:ℂ) (hs:1/2<s.re) (ht:1/2<t.re) :
    DifferentiableOn ℂ (fun z=>shiftedError q (a z) (b z) s t) U := by
  have habn : ∀z∈U,a z+b z≠1 := by
    intro z hz he
    have hh:=congrArg Complex.re he
    simp only [Complex.add_re,Complex.one_re] at hh
    linarith [hab z hz]
  have he := error_curve_diff hGRH q hq hU ha hb haR hbR habn s t hs ht
  have her : DifferentiableOn ℂ (fun z=>error q (1-b z) (1-a z) s t) U := by
    apply error_curve_diff hGRH q hq hU ((differentiableOn_const 1).sub hb) ((differentiableOn_const 1).sub ha)
    · intro z hz; simp only [Pi.sub_apply,Complex.sub_re,Complex.one_re]; constructor <;> linarith [(hbR z hz).1,(hbR z hz).2]
    · intro z hz; simp only [Pi.sub_apply,Complex.sub_re,Complex.one_re]; constructor <;> linarith [(haR z hz).1,(haR z hz).2]
    · intro z hz hh
      simp only [Pi.sub_apply] at hh
      apply habn z hz
      linear_combination -hh
    · exact hs
    · exact ht
  have hcos : ∀z∈U,Complex.cos ((Real.pi:ℂ)*(a z+b z)/2)≠0 := by
    intro z hz he
    have hd := parity_denominator_ne (q:=q) (a:=a z) (b:=b z)
      (by linarith [(haR z hz).1]) (by linarith [(hbR z hz).1]) (hab z hz)
      (by linarith [(haR z hz).2,(hbR z hz).2])
    rw [parity_denominator _ _ (by linarith [(haR z hz).1]) (by linarith [(hbR z hz).1]),he,mul_zero] at hd
    exact hd rfl
  have hc : DifferentiableOn ℂ (fun z=>Complex.cos ((Real.pi:ℂ)*(a z+b z)/2)) U := by
    exact Complex.differentiable_cos.comp_differentiableOn (((ha.add hb).const_mul _).div_const 2)
  have hci := hc.inv hcos
  have hpow : DifferentiableOn ℂ (fun z=>(q:ℂ)^(-(a z+b z-1))) U :=
    (((ha.add hb).sub_const 1).neg).const_cpow (Or.inl (by exact_mod_cast NeZero.ne q))
  have hga := Complex.differentiable_Gammaℂ_inv.comp_differentiableOn ha
  have hgb := Complex.differentiable_Gammaℂ_inv.comp_differentiableOn hb
  have hInv : DifferentiableOn ℂ (fun z=>sw s t/(h q 0 (a z) (b z)-h q 1 (a z) (b z))) U := by
    have hh := (((hpow.mul hga).mul hgb).mul hci).const_mul (sw s t)
    apply hh.congr
    intro z hz
    dsimp only [Pi.mul_apply,Function.comp_apply,Pi.inv_apply]
    rw [parity_denominator _ _ (by linarith [(haR z hz).1]) (by linarith [(hbR z hz).1]),Complex.cpow_neg]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hSum : DifferentiableOn ℂ (fun z=>sw s t*(h q 0 (a z) (b z)+h q 1 (a z) (b z))/
      (h q 0 (a z) (b z)-h q 1 (a z) (b z))) U := by
    have hnum := Complex.differentiable_cos.comp_differentiableOn (((ha.sub hb).const_mul (Real.pi:ℂ)).div_const 2)
    have hh := (hnum.mul hci).const_mul (sw s t)
    apply hh.congr
    intro z hz
    rw [mul_div_assoc,parity_quotient (by linarith [(haR z hz).1]) (by linarith [(hbR z hz).1])]
    rfl
  exact ((hInv.const_mul 2).mul her).sub (hSum.mul he)


theorem shifted_error_eq (q:ℕ) [NeZero q] (hq:1<q) (a b s t:ℂ)
    (ha:0<a.re) (ha1:a.re<1) (hb:0<b.re) (hb1:b.re<1)
    (hlo:1<a.re+b.re) (hhi:a.re+b.re<2) :
    shiftedError q a b s t=
      sw s t*(parityRatio q a b s t-parityMain q a b s t) := by
  have hg : ∀ χ∈GouParityRecovery.prim q, χ.gammaFactor a≠0 ∧ χ.gammaFactor b≠0 := by
    intro χ hχ
    have hga (z:ℂ) (hz:0<z.re) : χ.gammaFactor z≠0 := by
      rw [gamma_parity χ z]
      unfold gamma
      apply Complex.Gammaℝ_ne_zero_of_re_pos
      rw [Complex.add_re,Complex.natCast_re]
      have he : (0:ℝ)≤(if χ.Even then (0:ℕ) else 1) := Nat.cast_nonneg _
      linarith
    exact ⟨hga a ha,hga b hb⟩
  rw [parity_recovery (by omega) a b s t hg (parity_denominator_ne ha hb hlo hhi),
    ← recovered_main q a b s t ha ha1 hb hb1 hlo hhi]
  unfold shiftedError GouParityError.error
  ring
def directWeighted (q:ℕ) [NeZero q] (a b s t:ℂ) : ℂ :=
  sw s t*((Me q 0:ℂ)-(Me q 1:ℂ))*directPiece q a b s t

def residual (q:ℕ) [NeZero q] (a b s t:ℂ) : ℂ :=
  shiftedError q a b s t+directWeighted q a b s t

theorem residual_eq (q:ℕ) [NeZero q] (hq:1<q) (a b s t:ℂ)
    (ha:0<a.re) (ha1:a.re<1) (hb:0<b.re) (hb1:b.re<1)
    (hlo:1<a.re+b.re) (hhi:a.re+b.re<2) :
    residual q a b s t=sw s t*(parityRatio q a b s t-
      signedH q a b*Z q (2-a-b)*B q (1-b) (1-a) s t) := by
  rw [residual,shifted_error_eq q hq a b s t ha ha1 hb hb1 hlo hhi]
  unfold directWeighted directPiece parityMain
  ring

theorem direct_curve_diff (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q]
    {U:Set ℂ} (hU:IsOpen U) {a b:ℂ→ℂ} (ha:DifferentiableOn ℂ a U) (hb:DifferentiableOn ℂ b U)
    (haR:∀z∈U,1/4<(a z).re ∧ (a z).re<3/4)
    (hbR:∀z∈U,1/4<(b z).re ∧ (b z).re<3/4)
    (hab:∀z∈U,1<(a z).re+(b z).re) (s t:ℂ) (hs:1/2<s.re) (ht:1/2<t.re) :
    DifferentiableOn ℂ (fun z=>directWeighted q (a z) (b z) s t) U := by
  have hZ : DifferentiableOn ℂ (fun z=>Z q (a z+b z)) U := by
    intro z hz
    have hn : a z+b z≠1 := by
      intro he; have hh:=congrArg Complex.re he
      simp only [Complex.add_re,Complex.one_re] at hh
      linarith [hab z hz]
    exact ((differentiableAt_riemannZeta hn).mul (GouReciprocalKernel.finiteEuler_diff q _)).comp_differentiableWithinAt z ((ha z hz).add (hb z hz))
  have hB := B_curve_diff hGRH q hU ha hb
    (c:=s) (d:=t) (by intro z hz; rw [Complex.add_re]; linarith [(haR z hz).1])
    (by intro z hz; rw [Complex.add_re]; linarith [(hbR z hz).1])
    (by rw [Complex.add_re]; linarith)
  exact (hZ.mul hB).const_mul _

theorem residual_curve_diff (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q] (hq:1<q)
    {U:Set ℂ} (hU:IsOpen U) {a b:ℂ→ℂ} (ha:DifferentiableOn ℂ a U) (hb:DifferentiableOn ℂ b U)
    (haR:∀z∈U,1/4<(a z).re ∧ (a z).re<3/4)
    (hbR:∀z∈U,1/4<(b z).re ∧ (b z).re<3/4)
    (hab:∀z∈U,1<(a z).re+(b z).re) (s t:ℂ) (hs:1/2<s.re) (ht:1/2<t.re) :
    DifferentiableOn ℂ (fun z=>residual q (a z) (b z) s t) U :=
  (shifted_curve_diff hGRH q hq hU ha hb haR hbR hab s t hs ht).add
    (direct_curve_diff hGRH q hU ha hb haR hbR hab s t hs ht)


def mixedResidual (q:ℕ) [NeZero q] (s t:ℂ) : ℂ :=
  deriv (fun v:ℂ=>deriv (fun u:ℂ=>residual q (s+u) (t+v) s t) 0) 0
end
end SqrtWideCore

theorem SqrtWideCore.sqrtW_sep_bound (s t : ℂ)
    (hs : 1/2 ≤ s.re) (hs' : s.re ≤ 3/2) (ht : 1/2 ≤ t.re) (ht' : t.re ≤ 3/2) :
    ‖SqrtWideCore.sw s t‖ ≤ 16*Real.exp 20*(1+|s.im|)^2*(1+|t.im|)^2*
      Real.exp (-(Real.pi/3)*(|s.im|+|t.im|)) := by
  have hw := Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEnvelope s t hs hs' ht ht'
  change ‖SqrtWideCore.sw s t‖ ≤ _ at hw
  have sh (x : ℝ) :
      Real.sqrt (1+|x|^2)*Real.sqrt (1+2*Real.pi*|x|) ≤ 4*(1+|x|)^2 := by
    have h₁ : Real.sqrt (1+|x|^2) ≤ 1+|x| := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [abs_nonneg x]
    have h₂ : Real.sqrt (1+2*Real.pi*|x|) ≤ 4*(1+|x|) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (abs_nonneg x)]
    calc
      _ ≤ (1+|x|)*(4*(1+|x|)) := mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have h20 : (20 : ℝ)^(-((s+t).re+1)) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    rw [Complex.add_re]
    linarith
  have hE : Real.exp (-(Real.pi/2)*(|s.im|+|t.im|)+Real.arctan (Real.pi/10)*|(s+t).im|) ≤
      Real.exp (-(Real.pi/3)*(|s.im|+|t.im|)) := by
    apply Real.exp_le_exp.mpr
    have hp : Real.arctan (Real.pi/10) ≤ Real.pi/10 :=
      Real.arctan_le_self (by positivity)
    have h := mul_le_mul hp (abs_add_le s.im t.im) (abs_nonneg _) (by positivity : 0 ≤ Real.pi/10)
    rw [Complex.add_im]
    nlinarith [mul_nonneg Real.pi_pos.le (add_nonneg (abs_nonneg s.im) (abs_nonneg t.im))]
  apply hw.trans
  calc
    _ ≤ Real.exp 20*1*(4*(1+|s.im|)^2)*(4*(1+|t.im|)^2)*
        Real.exp (-(Real.pi/3)*(|s.im|+|t.im|)) := by
      exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h20 (by positivity))
        (sh s.im) (by positivity) (by positivity)) (sh t.im) (by positivity) (by positivity))
        hE (by positivity) (by positivity)
    _ = _ := by ring

theorem SqrtWideCore.dampPowersFour (s t : ℂ) :
    ((1+|s.im|)^4*(1+|t.im|)^4)*Real.exp (-(Real.pi/3)*(|s.im|+|t.im|)) ≤
      (32:ℝ)^8*Real.exp (-(Real.pi/4)*|(s+t).im|) := by
  have h (x : ℝ) : (1+|x|)^4 ≤ (32:ℝ)^4*Real.exp (4*|x|/32) := by
    have hx : 1+|x|≤32*Real.exp (|x|/32) := by linarith [Real.add_one_le_exp (|x|/32)]
    have hh := pow_le_pow_left₀ (by positivity : 0≤1+|x|) hx 4
    rw [mul_pow,← Real.exp_nat_mul] at hh
    norm_num at hh
    convert hh using 2 <;> ring
  calc
    _ ≤ (((32:ℝ)^4*Real.exp (4*|s.im|/32))*(32^4*Real.exp (4*|t.im|/32)))*
        Real.exp (-(Real.pi/3)*(|s.im|+|t.im|)) := by gcongr <;> apply h
    _ = (32:ℝ)^8*Real.exp ((4/32-Real.pi/3)*(|s.im|+|t.im|)) := by
      rw [show (4/32-Real.pi/3)*(|s.im|+|t.im|) = 4*|s.im|/32+4*|t.im|/32+(-(Real.pi/3)*(|s.im|+|t.im|)) by ring,
        Real.exp_add,Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      rw [Complex.add_im]
      nlinarith only [mul_nonneg (show 0≤Real.pi/12-4/32 by linarith [Real.pi_gt_three])
        (add_nonneg (abs_nonneg s.im) (abs_nonneg t.im)),
        mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (abs_add_le s.im t.im))]


open scoped Classical Topology
open Complex Metric SqrtWideCore GouDoubleMellin GouParityRecovery GouMainParity GouMainAnalytic

-- 圆盘估计及核恒等式引用题库已核验的 GouRatiosPointwiseContinuation。
private theorem invZetaAt (q : ℕ) (s : ℂ) :
    GouReciprocalKernel.invZetaQ q s =
      if s = 1 then 0 else (GouMainAnalytic.Z q s)⁻¹ := by
  by_cases h : s = 1 <;>
    simp [GouReciprocalKernel.invZetaQ, GouReciprocalKernel.invZeta,
      GouMainAnalytic.Z, h, div_eq_mul_inv, mul_comm]

private theorem smallerDisk (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q] (hq:1<q)
    {η ρ C:ℝ} (hρ:0<ρ) (hρη:ρ≤η/4) (hη:0<η) (hη1:η≤1/16) (hC:0≤C) (s t:ℂ)
    (hs:s.re=1/2+η) (ht:t.re=1/2+η)
    (hb:∀ u v:ℂ, ‖u‖≤ρ → ‖v‖≤ρ → ‖residual q (s+u) (t+v) s t‖≤C) :
    ‖mixedResidual q s t‖≤4*C/ρ^2 := by
  apply GouMixedCauchy.mixed_bound hρ hC
  · intro v hv
    have hvn : ‖v‖≤η/4 := (by simpa only [mem_ball,dist_zero_right] using hv : ‖v‖<ρ).le.trans hρη
    apply residual_curve_diff hGRH q hq isOpen_ball
      ((differentiableOn_const s).add differentiableOn_id) (differentiableOn_const (t+v))
    · intro u hu
      exact (GouDiskBounds.shift_geometry hη hη1 hs ((by simpa only [mem_ball,dist_zero_right] using hu : ‖u‖<ρ).le.trans hρη)).1
    · intro u hu
      exact (GouDiskBounds.shift_geometry hη hη1 ht hvn).1
    · intro u hu
      have hun : ‖u‖≤η/4 := (by simpa only [mem_ball,dist_zero_right] using hu : ‖u‖<ρ).le.trans hρη
      have hsu:=GouDiskBounds.shift_geometry hη hη1 hs hun
      have htv:=GouDiskBounds.shift_geometry hη hη1 ht hvn
      change 1<(s+u).re+(t+v).re
      linarith [hsu.2.1.1,htv.2.1.1]
    · rw [hs]; linarith
    · rw [ht]; linarith
  · intro u hu
    have hun : ‖u‖≤η/4 := (by simpa only [mem_ball,dist_zero_right] using hu : ‖u‖<ρ).le.trans hρη
    apply residual_curve_diff hGRH q hq isOpen_ball
      (differentiableOn_const (s+u)) ((differentiableOn_const t).add differentiableOn_id)
    · intro v hv
      exact (GouDiskBounds.shift_geometry hη hη1 hs hun).1
    · intro v hv
      exact (GouDiskBounds.shift_geometry hη hη1 ht ((by simpa only [mem_ball,dist_zero_right] using hv : ‖v‖<ρ).le.trans hρη)).1
    · intro v hv
      have hvn : ‖v‖≤η/4 := (by simpa only [mem_ball,dist_zero_right] using hv : ‖v‖<ρ).le.trans hρη
      have hsu:=GouDiskBounds.shift_geometry hη hη1 hs hun
      have htv:=GouDiskBounds.shift_geometry hη hη1 ht hvn
      change 1<(s+u).re+(t+v).re
      linarith [hsu.2.1.1,htv.2.1.1]
    · rw [hs]; linarith
    · rw [ht]; linarith
  · intro u hu v hv
    exact hb u v (by simpa only [mem_ball,dist_zero_right] using hu : ‖u‖<ρ).le
      (by simpa only [mem_ball,dist_zero_right] using hv : ‖v‖<ρ).le


private noncomputable def writtenResidual (q : ℕ) [NeZero q] (s t u v : ℂ) :=
  sw s t * (parityRatio q (s+u) (t+v) s t -
    signedH q (s+u) (t+v) * Z q (2-(s+u)-(t+v)) * B q (1-(t+v)) (1-(s+u)) s t)

private theorem mixedWritten (q : ℕ) [NeZero q] (hq : 1<q) {η : ℝ} (hη : 0<η)
    (hη1 : η≤1/16) (s t : ℂ) (hs : s.re=1/2+η) (ht : t.re=1/2+η) :
    mixedResidual q s t = deriv (fun v : ℂ => deriv (fun u : ℂ => writtenResidual q s t u v) 0) 0 := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [ball_mem_nhds (0:ℂ) (show 0<η/4 by positivity)] with v hv
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [ball_mem_nhds (0:ℂ) (show 0<η/4 by positivity)] with u hu
  have hsu := GouDiskBounds.shift_geometry hη hη1 hs
    (by simpa only [mem_ball,dist_zero_right] using hu : ‖u‖<η/4).le
  have htv := GouDiskBounds.shift_geometry hη hη1 ht
    (by simpa only [mem_ball,dist_zero_right] using hv : ‖v‖<η/4).le
  exact residual_eq q hq (s+u) (t+v) s t
    (by linarith [hsu.1.1]) (by linarith [hsu.1.2]) (by linarith [htv.1.1]) (by linarith [htv.1.2])
    (by linarith [hsu.2.1.1,htv.2.1.1]) (by linarith [hsu.2.1.2,htv.2.1.2])

private theorem directDecay (hGRH:GouRatioBounds.GRH) {η:ℝ} (hη:0<η) (hη1:η≤1/16) :
    ∃ K:ℝ, 0<K ∧ ∀ (q:ℕ) [NeZero q], ∀ s t:ℂ, s.re=1/2+η → t.re=1/2+η →
      ∀ u v:ℂ, ‖u‖≤η/4 → ‖v‖≤η/4 →
      ‖directWeighted q (s+u) (t+v) s t‖≤K*Real.exp (-(Real.pi/4)*|(s+t).im|) := by
  obtain ⟨K,hK,hD⟩:=GouDirectKernelBound.direct_bound hGRH hη
  let M := 16 * Real.exp 20
  have hM : 0 < M := by positivity
  refine ⟨8*M*K*32^8,by positivity,?_⟩
  intro q _ s t hs ht u v hu hv
  have hsu:=GouDiskBounds.shift_geometry hη hη1 hs hu
  have htv:=GouDiskBounds.shift_geometry hη hη1 ht hv
  have hd:=hD q (s+u) (t+v) s t
    (by rw [Complex.add_re]; linarith [hsu.2.1.1,htv.2.1.1])
    (by rw [Complex.add_re,hs,ht]; linarith)
    (by rw [Complex.add_re,ht]; linarith [hsu.2.1.1])
    (by rw [Complex.add_re,hs]; linarith [htv.2.1.1])
  have h1 : 1+|((s+u)+t).im|≤2*(1+|s.im|)*(1+|t.im|) := by
    have hi:|u.im|≤1:=(Complex.abs_im_le_norm u).trans (by linarith)
    simp only [Complex.add_im]
    nlinarith [abs_add_le s.im u.im,abs_add_le (s.im+u.im) t.im,
      abs_nonneg s.im,abs_nonneg t.im,mul_nonneg (abs_nonneg s.im) (abs_nonneg t.im)]
  have h2 : 1+|((t+v)+s).im|≤2*(1+|s.im|)*(1+|t.im|) := by
    have hi:|v.im|≤1:=(Complex.abs_im_le_norm v).trans (by linarith)
    simp only [Complex.add_im]
    nlinarith [abs_add_le t.im v.im,abs_add_le (t.im+v.im) s.im,
      abs_nonneg s.im,abs_nonneg t.im,mul_nonneg (abs_nonneg s.im) (abs_nonneg t.im)]
  have hm := SqrtWideCore.sqrtW_sep_bound s t (by rw [hs]; linarith) (by rw [hs]; linarith)
    (by rw [ht]; linarith) (by rw [ht]; linarith)
  rw [directWeighted,norm_mul,norm_mul]
  calc
    _ ≤ (M*(1+|s.im|)^2*(1+|t.im|)^2*Real.exp (-(Real.pi/3)*(|s.im|+|t.im|)))*2*
        (K*(2*(1+|s.im|)*(1+|t.im|))*(2*(1+|s.im|)*(1+|t.im|))) := by
      apply mul_le_mul (mul_le_mul hm (GouDelta.parity_bound q) (norm_nonneg _) (by positivity))
        (hd.trans ?_) (norm_nonneg _) (by positivity)
      gcongr
    _ = (8*M*K)*(((1+|s.im|)^4*(1+|t.im|)^4)*Real.exp (-(Real.pi/3)*(|s.im|+|t.im|))) := by ring
    _ ≤ _ := by
      rw [mul_assoc (8*M*K)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply SqrtWideCore.dampPowersFour

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinWideBox : (by
  classical
  exact let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let Zq := fun (q : ℕ) (a b c d : ℂ) => ζq q (a + b) * ζq q (c + d) / (ζq q (a + d) * ζq q (b + c)) * Aq q a b c d
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let Hq := fun (q : ℕ) [NeZero q] (a b : ℂ) => (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b
    let raw := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * Zq q a b s t + Hq q a b * Zq q (1-b) (1-a) s t
    let box := fun (q : ℕ) (η : ℝ) (a b s t : ℂ) =>
      a.re = 1/2 ∧ b.re = 1/2 ∧ s.re = 1/2+η ∧ t.re = 1/2+η ∧
      max (max |a.im| |b.im|) (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q : ℝ))
    let M := fun (q : ℕ) [NeZero q] (a b s t V : ℂ) =>
      if a+b=1 then Filter.Tendsto (fun z : ℂ => raw q z b s t)
        (nhdsWithin a {a}ᶜ) (nhds V) else V = raw q a b s t
    let RC := fun (ω : ℝ) =>
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (q : ℕ) [NeZero q], 1 < q → ∀ a b s t : ℂ, box q η a b s t → ∃ V : ℂ,
          M q a b s t V ∧
          ‖(∑ χ ∈ prim q, DirichletCharacter.LFunction χ a * DirichletCharacter.LFunction (star χ) b /
              (DirichletCharacter.LFunction χ s * DirichletCharacter.LFunction (star χ) t)) - V‖ ≤
            C * (q : ℝ) ^ (1 - ω + ε) * (1 + max (max |a.im| |b.im|) (max |s.im| |t.im|)) ^ B
    let invq : ℕ → ℂ → ℂ := fun q z => if z=1 then 0 else (ζq q z)⁻¹
    let Bq := fun (q : ℕ) (a b s t : ℂ) =>
      ζq q (s+t) * invq q (a+t) * invq q (b+s) * Aq q a b s t
    let regularMain := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * ζq q (a+b) * Bq q a b s t +
        Hq q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
      Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let signedH := fun (q : ℕ) [NeZero q] (a b : ℂ) =>
      (Me q 0 : ℂ)*Xqe q 0 a*Xqe q 0 b-(Me q 1 : ℂ)*Xqe q 1 a*Xqe q 1 b
    let signedR := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ (-1 : ZMod q) *
        (χ.LFunction a * (star χ).LFunction b / (χ.LFunction s * (star χ).LFunction t))
    let F := fun (q : ℕ) [NeZero q] (s t u v : ℂ) =>
      W s t * (signedR q (s+u) (t+v) s t -
        signedH q (s+u) (t+v) * ζq q (2-(s+u)-(t+v)) * Bq q (1-t-v) (1-s-u) s t)
    ∀ ω : ℝ, 0 < ω → ω ≤ 1/2 → RC ω → GRH →
      ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1/16 ∧ ∀ η : ℝ, 0 < η → η < η₁ →
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
          ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ s t : ℂ,
            s.re = 1/2+η → t.re = 1/2+η →
            |s.im| ≤ 90*Real.log (2*(q : ℝ)) → |t.im| ≤ 90*Real.log (2*(q : ℝ)) →
            ‖deriv (fun v : ℂ => deriv (fun u : ℂ => F q s t u v) 0) 0‖ ≤
              C*Real.exp 2*(q : ℝ)^(1-ω+84*η+ε) *
                max ((4/η)^2) ((42*Real.log (q : ℝ))^2) *
                (1+|s.im|)^(1+η) * (1+|t.im|)^(1+η) * Real.exp (-(Real.pi/4)*|(s+t).im|)) := by
  classical
  dsimp only
  intro ω hω hω' hRC hGRH
  have hinput : GouRatiosInput.RC ω := by
    simpa only [GouRatiosInput.RC, GouRatiosInput.box, GouRatiosInput.mainValue,
      GouRatiosInput.raw, GouRatiosInput.Zratio, GouMainAnalytic.Z, GouMainAnalytic.H,
      GouMainAnalytic.Me, GouMainAnalytic.P, GouMainAnalytic.X, GouReciprocalKernel.finiteEuler,
      GouEulerStrip.A, GouEulerStrip.factor, GouParityRecovery.ratio, GouParityRecovery.prim,
      MulChar.star_eq_inv] using hRC
  obtain ⟨η₀,hη₀,B,hB,hin⟩ := hinput
  refine ⟨min η₀ (1/16), lt_min hη₀ (by norm_num), min_le_right _ _, ?_⟩
  intro η hη hsmall ε hε
  have hη1 := lt_of_lt_of_le hsmall (min_le_right _ _)
  let ρ := min (η/4) (ε/168)
  have hρ : 0<ρ := lt_min (by positivity) (by positivity)
  have hρη : ρ≤η/4 := min_le_left _ _
  have hρε : ρ≤ε/168 := min_le_right _ _
  obtain ⟨C,hC,bound⟩ := WideResidualBounds.continued_pair hGRH hω' hB hin hη
    (lt_of_lt_of_le hsmall (min_le_left _ _)) (by linarith) (show 0<ε/2 by positivity)
  obtain ⟨K,hK,coeff⟩ := AlpogeSqrtWideCoefficients.both_coefficients
  obtain ⟨D,hD,directBound⟩ := directDecay hGRH hη hη1.le
  refine ⟨4*(3*(K/η)*C+D)/ρ^2,by positivity,?_⟩
  intro q _ hq s t hs ht hS hT
  let P := (q:ℝ)^(1-ω+84*η+ε)
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1≤q by omega)
  have hP : 1≤P := Real.one_le_rpow hq' (by linarith)
  have hexp : (q:ℝ)^(1-ω+8*(η+ρ)*(10+ω)+ε/2) ≤ P := by
    apply Real.rpow_le_rpow_of_exponent_le hq'
    nlinarith [mul_nonneg (show 0≤η+ρ by positivity) (show 0≤1/2-ω by linarith)]
  let J := Real.exp (-(Real.pi/4)*|(s+t).im|)
  let H := (1+|s.im|)^(1+η)*(1+|t.im|)^(1+η)
  let W := H*J
  have hH : 1≤H := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by linarith)) (Real.one_le_rpow (by linarith [abs_nonneg t.im]) (by linarith))
  have hW : 0≤W := by exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have normBound (u v : ℂ) (hu : ‖u‖≤ρ) (hv : ‖v‖≤ρ) :
      ‖residual q (s+u) (t+v) s t‖ ≤ (3*(K/η)*C+D)*P*W := by
    have hδ : 0 < η+ρ := by positivity
    have hδ' : η+ρ ≤ 1/8 := by linarith
    have hlog : 1 ≤ Real.log (2*(q:ℝ)) := by
      have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
      have hh := Real.log_le_log (Real.exp_pos 1)
        (show Real.exp 1 ≤ 2*(q:ℝ) by linarith [Real.exp_one_lt_three])
      simpa only [Real.log_exp] using hh
    have shifted (x w : ℂ) (hx : x.re=1/2+η) (hw : ‖w‖≤ρ)
        (hh : |x.im|≤90*Real.log (2*(q:ℝ))) :
        |(x+w).re-1/2| ≤ η+ρ ∧ 1/2+η-ρ ≤ (x+w).re ∧
        |(x+w).im| ≤ 91*Real.log (2*(q:ℝ)) := by
      have hr := abs_le.mp ((Complex.abs_re_le_norm w).trans hw)
      have hi := (Complex.abs_im_le_norm w).trans hw
      simp only [Complex.add_re, Complex.add_im, hx]
      refine ⟨abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩,
        by linarith [hr.1], by linarith [abs_add_le x.im w.im]⟩
    obtain ⟨hA,hAl,hAi⟩ := shifted s u hs hu hS
    obtain ⟨hB',hBl,hBi⟩ := shifted t v ht hv hT
    have hz : η+ρ ≤ |(s+u).re+(t+v).re-1| := by
      apply le_trans _ (le_abs_self _)
      linarith
    have hS' : |s.im|≤91*Real.log (2*(q:ℝ)) := by linarith
    have hT' : |t.im|≤91*Real.log (2*(q:ℝ)) := by linarith
    have direct := bound q hq (η+ρ) hδ hδ' (s+u) (t+v) s t hA hB' hz hs ht hAi hBi hS' hT'
    have refl (x : ℂ) : |(1-x).re-1/2| = |x.re-1/2| := by
      rw [Complex.sub_re, Complex.one_re, show 1-x.re-1/2 = -(x.re-1/2) by ring, abs_neg]
    have reflIm (x : ℂ) : |(1-x).im| = |x.im| := by simp
    have hz' : η+ρ ≤ |(1-(t+v)).re+(1-(s+u)).re-1| := by
      simpa only [Complex.sub_re, Complex.one_re,
        show 1-(t+v).re+(1-(s+u).re)-1 = -((s+u).re+(t+v).re-1) by ring, abs_neg] using hz
    have reflected := bound q hq (η+ρ) hδ hδ' (1-(t+v)) (1-(s+u)) s t
      (by simpa only [refl] using hB') (by simpa only [refl] using hA) hz' hs ht
      (by simpa only [reflIm] using hBi) (by simpa only [reflIm] using hAi) hS' hT'
    have hc := coeff η ρ hη hη1.le hρ.le hρη q hq s t u v hs ht hu hv
    have hWdef : AlpogeSqrtWideCoefficients.mellinW s t = sw s t := rfl
    dsimp only at hc
    rw [hWdef] at hc
    have hJ : Real.exp (-(Real.pi/3)*|(s+t).im|) ≤ J := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg Real.pi_pos.le (abs_nonneg (s+t).im)]
    have hcoef := div_pos hK hη
    have hheight (x : ℂ) : (1+|x.im|)^(1+ρ) ≤ (1+|x.im|)^(1+η) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg x.im]) (by linarith)
    have hqpow : (q:ℝ)^(-(3/2)*η)≤1 := Real.rpow_le_one_of_one_le_of_nonpos hq' (by linarith)
    let d := GouParityRecovery.h q 0 (s+u) (t+v)-GouParityRecovery.h q 1 (s+u) (t+v)
    let e := GouParityRecovery.h q 0 (s+u) (t+v)+GouParityRecovery.h q 1 (s+u) (t+v)
    have h1 : ‖sw s t/d‖ ≤ (K/η)*W := by
      apply hc.2.1.trans
      dsimp only [W,H,ResidualFrequencyCoefficients.height]
      calc
        _ ≤ K/η*1*((1+|s.im|)^(1+η))*((1+|t.im|)^(1+η))*J := by gcongr <;> linarith [abs_nonneg s.im,abs_nonneg t.im]
        _ = _ := by ring
    have h2 : ‖sw s t*e/d‖ ≤ (K/η)*W := by
      apply hc.2.2.trans
      dsimp only [W,H,ResidualFrequencyCoefficients.height]
      calc
        _ ≤ K/η*((1+|s.im|)^(1+η))*((1+|t.im|)^(1+η))*J := by gcongr
        _ = _ := by ring
    have he1 : ‖GouParityError.error q (s+u) (t+v) s t‖ ≤ C*P :=
      direct.trans (mul_le_mul_of_nonneg_left hexp hC.le)
    have he2 : ‖GouParityError.error q (1-(t+v)) (1-(s+u)) s t‖ ≤ C*P :=
      reflected.trans (mul_le_mul_of_nonneg_left hexp hC.le)
    have hw' : ‖SqrtWideCore.shiftedError q (s+u) (t+v) s t‖ ≤ (3*(K/η)*(C*P))*W := by
      unfold SqrtWideCore.shiftedError
      apply (norm_sub_le _ _).trans
      simp only [norm_mul, show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
      change 2*‖sw s t/d‖* _ + ‖sw s t*e/d‖* _ ≤ _
      calc
        _ ≤ 2*((K/η)*W)*(C*P) + ((K/η)*W)*(C*P) := by gcongr
        _ = _ := by ring
    have hd' : ‖directWeighted q (s+u) (t+v) s t‖ ≤ (D*P)*W := by
      apply (directBound q s t hs ht u v (hu.trans hρη) (hv.trans hρη)).trans
      change D*J ≤ (D*P)*(H*J)
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      calc
        D ≤ D*P := le_mul_of_one_le_right hD.le hP
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hH
    unfold SqrtWideCore.residual
    calc
      _ ≤ ‖SqrtWideCore.shiftedError q (s+u) (t+v) s t‖ + ‖directWeighted q (s+u) (t+v) s t‖ := norm_add_le _ _
      _ ≤ (3*(K/η)*(C*P))*W+(D*P)*W := add_le_add hw' hd'
      _ = _ := by ring
  have hh := smallerDisk hGRH q (by omega) hρ hρη hη hη1.le (by positivity) s t hs ht normBound
  rw [mixedWritten q (by omega) hη hη1.le s t hs ht] at hh
  have hfactor : 1 ≤ max ((4/η)^2) ((42*Real.log (q:ℝ))^2) := by
    apply le_trans _ (le_max_left _ _)
    have hr : 1 ≤ 4/η := (le_div_iff₀ hη).mpr (by linarith)
    nlinarith [sq_nonneg (4/η-1)]
  have hcoef : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have htarg : ‖deriv (fun v : ℂ => deriv (fun u : ℂ => writtenResidual q s t u v) 0) 0‖ ≤
      (4*(3*(K/η)*C+D)/ρ^2)*Real.exp 2*(q:ℝ)^(1-ω+84*η+ε)*
        max ((4/η)^2) ((42*Real.log (q:ℝ))^2)*(1+|s.im|)^(1+η)*(1+|t.im|)^(1+η)*Real.exp (-(Real.pi/4)*|(s+t).im|) := by
    apply hh.trans
    calc
      _ = (4*(3*(K/η)*C+D)/ρ^2)*1*P*1*(1+|s.im|)^(1+η)*(1+|t.im|)^(1+η)*Real.exp (-(Real.pi/4)*|(s+t).im|) := by dsimp [W,H,J]; ring
      _ ≤ _ := by dsimp [P]; gcongr
  simpa only [writtenResidual,SqrtWideCore.sw,GouParityRecovery.parityRatio,
    GouParityRecovery.prim,GouMainParity.signedH,GouMainAnalytic.Me,GouMainAnalytic.P,GouMainAnalytic.X,
    GouMainAnalytic.Z,GouMainAnalytic.B,invZetaAt,GouReciprocalKernel.finiteEuler,GouEulerStrip.A,
    GouEulerStrip.factor,MulChar.star_eq_inv,← sub_sub] using htarg

import Conjectures.Goldbach.AlpogeRouteRatiosMellinFrequencyCoefficients.Estimates

open Complex MeasureTheory GouMellinSelector GouMellinUniform GouParityRecovery
open scoped Classical

namespace BFrequency
noncomputable section

def sinc (x : ℝ) : ℝ :=
  if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))

def damp (x : ℝ) : ℂ := ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)

def mellinW (s t : ℂ) : ℂ :=
  Complex.Gamma s * Complex.Gamma t / Complex.Gamma (s+t) * mellin damp (s+t)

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
    mellinW s t = Complex.Gamma s * Complex.Gamma t * mixing (s+t) := by
  have hst : 0 < (s+t).re := by rw [Complex.add_re]; linarith
  have hG := Complex.Gamma_ne_zero_of_re_pos hst
  rw [mellinW, ← exact_selector, mellin_selector hst, integral_mul_const, mixing]
  let J : ℂ := ∫ p, Complex.exp (-(freq p:ℂ)*Complex.I)*
    (GouLaplaceDecay.rate (freq p))^(-(s+t)) ∂box
  change Complex.Gamma s*Complex.Gamma t/Complex.Gamma (s+t) *
    (Complex.exp 20/4 * (J * Complex.Gamma (s+t))) =
      Complex.Gamma s*Complex.Gamma t*(Complex.exp 20/4*J)
  field_simp [hG]

private def arch (q : ℕ) (a b : ℂ) :=
  (2*Real.pi:ℂ)^(a+b)/(4*(q:ℂ)^(a+b-1))

private theorem inverse_eq {q : ℕ} [NeZero q] {a b s t : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hs : 0 < s.re) (ht : 0 < t.re) :
    mellinW s t / (h q 0 a b-h q 1 a b)=
      (Complex.Gamma s/Complex.Gamma a)*(Complex.Gamma t/Complex.Gamma b)*
      arch q a b*mixing (s+t)/cosAt (a+b) := by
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
    ‖mixing w‖ * ‖(cosAt z)⁻¹‖ ≤
      Lconst/η * Real.exp (-(Real.pi/3)*|w.im|) := by
  have hM := mixing_bound hw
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

private theorem both_coefficients :
    ∃ K : ℝ, 0 < K ∧ ∀ (η ρ : ℝ), 0 < η → η ≤ 1/16 → 0 ≤ ρ → ρ ≤ η/4 →
      ∀ (q : ℕ), 3 ≤ q → ∀ (s t u v : ℂ), s.re = 1/2+η → t.re = 1/2+η →
        ‖u‖ ≤ ρ → ‖v‖ ≤ ρ →
        let a := s+u
        let b := t+v
        let D := h q 0 a b-h q 1 a b
        let J := Real.exp (-(Real.pi/3)*|(s+t).im|)
        D ≠ 0 ∧
        ‖mellinW s t / D‖ ≤ (K/η) * (q : ℝ)^(-(3/2)*η) *
          (height s)^ρ * (height t)^ρ * J ∧
        ‖mellinW s t * (h q 0 a b+h q 1 a b) / D‖ ≤
          (K/η) * (height s)^η * (height t)^η * J := by
  obtain ⟨C,hC,hΓ⟩ := gamma_envelope
  let R := C^2 * (2 * Real.exp (Real.pi/2))
  let A := (2*Real.pi)^2
  let K₁ := R^2*A*Lconst
  let K₂ := C^2*Real.exp Real.pi*Lconst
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
  · change ‖mellinW s t / D‖ ≤ ((K₁+K₂)/η) * (q:ℝ)^(-(3/2)*η)*height s^ρ*height t^ρ*J
    have hRs : ‖Complex.Gamma s / Complex.Gamma a‖ ≤ R * height s^ρ :=
      gamma_near hC hΓ (by linarith) (by linarith) ha₀ ha₁ hρ₁ (by linarith [huR.1]) has
    have hRt : ‖Complex.Gamma t / Complex.Gamma b‖ ≤ R * height t^ρ :=
      gamma_near hC hΓ (by linarith) (by linarith) hb₀ hb₁ hρ₁ (by linarith [hvR.1]) hbt
    calc
      _ = ‖Complex.Gamma s/Complex.Gamma a‖ * ‖Complex.Gamma t/Complex.Gamma b‖ *
        ‖arch q a b‖ * (‖mixing (s+t)‖ * ‖(cosAt (a+b))⁻¹‖) := by
        dsimp only [D]
        rw [inverse_eq ha' hb' hs' ht', div_eq_mul_inv]
        simp only [norm_mul]
        ring
      _ ≤ (R*height s^ρ)*(R*height t^ρ)*(A*(q:ℝ)^(-(3/2)*η))*(Lconst/η*J) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul hRs hRt (norm_nonneg _) ?_)
            (arch_bound q hq a b η hlo hhi.le) (norm_nonneg _) ?_) hInv (by positivity) ?_
        · exact mul_nonneg hR.le (hpow s ρ)
        · exact mul_nonneg (mul_nonneg hR.le (hpow s ρ)) (mul_nonneg hR.le (hpow t ρ))
        · exact mul_nonneg (mul_nonneg (mul_nonneg hR.le (hpow s ρ)) (mul_nonneg hR.le (hpow t ρ)))
            (mul_nonneg hA.le (Real.rpow_nonneg hq'.le _))
      _ = K₁/η * (q:ℝ)^(-(3/2)*η)*height s^ρ*height t^ρ*J := by
        unfold K₁
        ring
      _ ≤ _ := by
        have h := div_le_div_of_nonneg_right (le_add_of_nonneg_right hK₂.le : K₁ ≤ K₁+K₂) hη.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hq'.le _)) (hpow s ρ)) (hpow t ρ)) hJ.le
  · change ‖mellinW s t * (h q 0 a b+h q 1 a b)/D‖ ≤ ((K₁+K₂)/η)*height s^η*height t^η*J
    have hΓcos := gamma_cos_bound hC hΓ hη hη₁ hs ht hg.2
    calc
      _ = ‖Complex.Gamma s‖*‖Complex.Gamma t‖*‖cosAt (a-b)‖*
          (‖mixing (s+t)‖ * ‖(cosAt (a+b))⁻¹‖) := by
        dsimp only [D]
        rw [mul_div_assoc,parity_quotient (q:=q) ha' hb',real_mellin hs' ht',div_eq_mul_inv]
        simp only [norm_mul,cosAt]
        ring
      _ ≤ ((C^2*Real.exp Real.pi)*height s^η*height t^η)*(Lconst/η*J) :=
        mul_le_mul hΓcos hInv (by positivity)
          (mul_nonneg (mul_nonneg (by positivity) (hpow s η)) (hpow t η))
      _ = K₂/η*height s^η*height t^η*J := by
        unfold K₂
        ring
      _ ≤ _ := by
        have h := div_le_div_of_nonneg_right (le_add_of_nonneg_left hK₁.le : K₂ ≤ K₁+K₂) hη.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h (hpow s η)) (hpow t η)) hJ.le

end
end BFrequency

theorem Conjectures.Goldbach.AlpogeRouteRatiosMellinFrequencyCoefficients : (by
  classical
  exact
    let h := fun (q e : ℕ) (a b : ℂ) =>
      (q : ℂ)^(a+b-1) * Complex.Gammaℝ (a+(e : ℂ)) * Complex.Gammaℝ (b+(e : ℂ)) /
        (Complex.Gammaℝ (1-a+(e : ℂ)) * Complex.Gammaℝ (1-b+(e : ℂ)))
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma s * Complex.Gamma t / Complex.Gamma (s+t) * mellin w (s+t)
    ∃ K : ℝ, 0 < K ∧ ∀ (η ρ : ℝ), 0 < η → η ≤ 1/16 → 0 ≤ ρ → ρ ≤ η/4 →
      ∀ (q : ℕ), 3 ≤ q → ∀ (s t u v : ℂ), s.re = 1/2+η → t.re = 1/2+η →
        ‖u‖ ≤ ρ → ‖v‖ ≤ ρ →
        let a := s+u
        let b := t+v
        let D := h q 0 a b-h q 1 a b
        let J := Real.exp (-(Real.pi/3)*|(s+t).im|)
        D ≠ 0 ∧
        ‖W s t / D‖ ≤ (K/η) * (q : ℝ)^(-(3/2)*η) *
          (1+|s.im|)^ρ * (1+|t.im|)^ρ * J ∧
        ‖W s t * (h q 0 a b+h q 1 a b) / D‖ ≤
          (K/η) * (1+|s.im|)^η * (1+|t.im|)^η * J) := by
  exact BFrequency.both_coefficients

import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.PCfun
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.Kernel

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

/-- Trivial bound for the power integral: if `-Re z ≤ s` with `s ≥ 0` then `|W| ≤ H₂ * H₂ ^ s`. -/
theorem Wfun_norm_le {H₁ H₂ : ℝ} (h8 : 8 ≤ H₁) (h12 : H₁ ≤ H₂) {z : ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hz : -z.re ≤ s) : ‖Wfun H₁ H₂ z‖ ≤ H₂ * H₂ ^ s := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi8 : 2 * Real.pi ≤ 8 := by linarith [Real.pi_le_four]
  have hpi1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hH2 : 0 ≤ H₂ := by linarith
  have key : ∀ x ∈ Set.uIoc H₁ H₂, ‖((x / (2 * Real.pi) : ℝ) : ℂ) ^ (-z)‖ ≤ H₂ ^ s := by
    intro x hx
    rw [Set.uIoc_of_le h12] at hx
    have hx8 : 8 < x := lt_of_le_of_lt h8 hx.1
    have hpos : 0 < x / (2 * Real.pi) := by positivity
    have h1 : 1 ≤ x / (2 * Real.pi) := by
      rw [le_div_iff₀ hpi]; linarith
    have h2 : x / (2 * Real.pi) ≤ H₂ := by
      rw [div_le_iff₀ hpi]
      nlinarith [hx.2, mul_nonneg hH2 (sub_nonneg.2 hpi1)]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
    calc (x / (2 * Real.pi)) ^ (-z.re) ≤ (x / (2 * Real.pi)) ^ s :=
          Real.rpow_le_rpow_of_exponent_le h1 hz
      _ ≤ H₂ ^ s := Real.rpow_le_rpow hpos.le h2 hs
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const key
  rw [abs_of_nonneg (by linarith)] at hint
  have hpow : 0 ≤ H₂ ^ s := Real.rpow_nonneg hH2 s
  calc ‖Wfun H₁ H₂ z‖ ≤ H₂ ^ s * (H₂ - H₁) := hint
    _ ≤ H₂ ^ s * H₂ := by gcongr; linarith
    _ = H₂ * H₂ ^ s := mul_comm _ _

/-- Closed form of the power integral away from `z = 1`. -/
theorem Wfun_eq {H₁ H₂ : ℝ} (h1 : 0 < H₁) (h12 : H₁ ≤ H₂) {z : ℂ} (hz : z ≠ 1) :
    Wfun H₁ H₂ z = ((2 * Real.pi : ℝ) : ℂ) *
      ((((H₂ / (2 * Real.pi) : ℝ) : ℂ) ^ (1 - z) - ((H₁ / (2 * Real.pi) : ℝ) : ℂ) ^ (1 - z)) /
        (1 - z)) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2 : 0 < H₂ := lt_of_lt_of_le h1 h12
  have ha : 0 < H₁ / (2 * Real.pi) := div_pos h1 hpi
  have hb : 0 < H₂ / (2 * Real.pi) := div_pos h2 hpi
  have hab : H₁ / (2 * Real.pi) ≤ H₂ / (2 * Real.pi) := by gcongr
  have e1 := intervalIntegral.integral_comp_div (a := H₁) (b := H₂)
    (f := fun u : ℝ => (u : ℂ) ^ (-z)) hpi.ne'
  have e2 : (∫ x : ℝ in H₁ / (2 * Real.pi)..H₂ / (2 * Real.pi), (x : ℂ) ^ (-z)) =
      (((H₂ / (2 * Real.pi) : ℝ) : ℂ) ^ (-z + 1) - ((H₁ / (2 * Real.pi) : ℝ) : ℂ) ^ (-z + 1)) /
        (-z + 1) := by
    refine integral_cpow (Or.inr ⟨?_, ?_⟩)
    · intro h
      exact hz (by rw [← neg_neg z, h, neg_neg])
    · rw [Set.uIcc_of_le hab]
      intro h
      linarith [h.1]
  unfold Wfun
  rw [e1, e2, Complex.real_smul, neg_add_eq_sub]

/-- The power integral is holomorphic away from `z = 1`. -/
theorem Wfun_differentiableAt {H₁ H₂ : ℝ} (h1 : 0 < H₁) (h12 : H₁ ≤ H₂) {z : ℂ} (hz : z ≠ 1) :
    DifferentiableAt ℂ (Wfun H₁ H₂) z := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2 : 0 < H₂ := lt_of_lt_of_le h1 h12
  have hsub : DifferentiableAt ℂ (fun z : ℂ => 1 - z) z :=
    (differentiableAt_const _).sub differentiableAt_id
  have hne : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  have hA : DifferentiableAt ℂ (fun z : ℂ => ((H₂ / (2 * Real.pi) : ℝ) : ℂ) ^ (1 - z)) z :=
    hsub.const_cpow (Or.inl (Complex.ofReal_ne_zero.2 (div_pos h2 hpi).ne'))
  have hB : DifferentiableAt ℂ (fun z : ℂ => ((H₁ / (2 * Real.pi) : ℝ) : ℂ) ^ (1 - z)) z :=
    hsub.const_cpow (Or.inl (Complex.ofReal_ne_zero.2 (div_pos h1 hpi).ne'))
  have hD : DifferentiableAt ℂ (fun z : ℂ =>
      (((H₂ / (2 * Real.pi) : ℝ) : ℂ) ^ (1 - z) - ((H₁ / (2 * Real.pi) : ℝ) : ℂ) ^ (1 - z)) /
        (1 - z)) z := (hA.sub hB).div hsub hne
  have hg : DifferentiableAt ℂ (fun z : ℂ => ((2 * Real.pi : ℝ) : ℂ) *
      ((((H₂ / (2 * Real.pi) : ℝ) : ℂ) ^ (1 - z) - ((H₁ / (2 * Real.pi) : ℝ) : ℂ) ^ (1 - z)) /
        (1 - z))) z := hD.const_mul _
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  exact Wfun_eq h1 h12 hw

/-- Bound for the power integral on a line to the left: decay in the imaginary direction. -/
theorem Wfun_norm_le_far {H₁ H₂ : ℝ} (h8 : 8 ≤ H₁) (h12 : H₁ ≤ H₂) {z : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hz : z.re = -c) : ‖Wfun H₁ H₂ z‖ ≤ 4 * H₂ ^ (1 + c) / (1 + |z.im|) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h1 : 0 < H₁ := by linarith
  have h2 : 0 < H₂ := by linarith
  have hz1 : z ≠ 1 := by
    intro h
    rw [h] at hz
    simp at hz
    linarith
  rw [Wfun_eq h1 h12 hz1]
  have hre : (1 - z).re = 1 + c := by simp [hz]
  have hn1 : 1 + |z.im| ≤ 2 * ‖1 - z‖ := by
    have ha : |(1 - z).re| ≤ ‖1 - z‖ := Complex.abs_re_le_norm _
    have hb : |(1 - z).im| ≤ ‖1 - z‖ := Complex.abs_im_le_norm _
    rw [hre, abs_of_nonneg (by linarith)] at ha
    have him : (1 - z).im = -z.im := by simp
    rw [him, abs_neg] at hb
    linarith
  have hnpos : 0 < ‖1 - z‖ := by linarith [abs_nonneg z.im]
  have hpow : ∀ H : ℝ, 0 < H → H ≤ H₂ →
      2 * Real.pi * (H / (2 * Real.pi)) ^ (1 + c) ≤ H₂ ^ (1 + c) := by
    intro H hH hHH
    have hq : 0 < H / (2 * Real.pi) := div_pos hH hpi
    rw [Real.rpow_add hq, Real.rpow_one, Real.rpow_add h2, Real.rpow_one]
    have e : 2 * Real.pi * (H / (2 * Real.pi) * (H / (2 * Real.pi)) ^ c) =
        H * (H / (2 * Real.pi)) ^ c := by
      field_simp
    rw [e]
    have hle : (H / (2 * Real.pi)) ^ c ≤ H₂ ^ c := by
      apply Real.rpow_le_rpow hq.le _ hc
      rw [div_le_iff₀ hpi]
      nlinarith [mul_nonneg h2.le (sub_nonneg.2 hpi1)]
    exact mul_le_mul hHH hle (Real.rpow_nonneg hq.le c) h2.le
  have hX : 0 ≤ H₂ ^ (1 + c) := Real.rpow_nonneg h2.le _
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hpi.le]
  calc 2 * Real.pi * (‖((H₂ / (2 * Real.pi) : ℝ) : ℂ) ^ (1 - z) -
          ((H₁ / (2 * Real.pi) : ℝ) : ℂ) ^ (1 - z)‖ / ‖1 - z‖)
      ≤ 2 * Real.pi * (((H₂ / (2 * Real.pi)) ^ (1 + c) + (H₁ / (2 * Real.pi)) ^ (1 + c)) /
          ‖1 - z‖) := by
        gcongr
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (div_pos h2 hpi),
          Complex.norm_cpow_eq_rpow_re_of_pos (div_pos h1 hpi), hre]
    _ = (2 * Real.pi * (H₂ / (2 * Real.pi)) ^ (1 + c) +
          2 * Real.pi * (H₁ / (2 * Real.pi)) ^ (1 + c)) / ‖1 - z‖ := by ring
    _ ≤ (H₂ ^ (1 + c) + H₂ ^ (1 + c)) / ‖1 - z‖ := by
        gcongr
        · exact hpow H₂ h2 le_rfl
        · exact hpow H₁ h1 h12
    _ ≤ 4 * H₂ ^ (1 + c) / (1 + |z.im|) := by
        rw [div_le_div_iff₀ hnpos (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hn1 hX]

/-- Norm bound for the combined main term from bounds of its three ingredients. -/
theorem Kmain_norm_le {H₁ H₂ : ℝ} (h1 : 0 ≤ H₁) (h12 : H₁ ≤ H₂) {z : ℂ} {B W : ℝ}
    (hP : ‖Pfun z‖ ≤ B) (hC : ‖Cfun z‖ ≤ B) (hW : ‖Wfun H₁ H₂ z‖ ≤ W) :
    ‖Kmain H₁ H₂ z‖ ≤ B * (H₂ + W) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hP
  unfold Kmain
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_add]
  have e1 : (H₂ - H₁) * ‖Pfun z‖ ≤ H₂ * B :=
    mul_le_mul (by linarith) hP (norm_nonneg _) (by linarith)
  have e2 : ‖Cfun z‖ * ‖Wfun H₁ H₂ z‖ ≤ B * W := mul_le_mul hC hW (norm_nonneg _) hB
  linarith [mul_comm H₂ B]

/-- The combined main term is holomorphic on the strip away from `0` and `1`. -/
theorem Kmain_differentiableAt (hRH : RiemannHypothesis) {H₁ H₂ : ℝ} (h1 : 0 < H₁)
    (h12 : H₁ ≤ H₂) {z : ℂ} (hz : -1 / 2 < z.re) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    DifferentiableAt ℂ (Kmain H₁ H₂) z := by
  have hU : IsOpen {z : ℂ | -1 / 2 < z.re ∧ z ≠ 0} := by
    have h1 : IsOpen {z : ℂ | (-1 / 2 : ℝ) < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
    exact h1.inter h2
  have hmem : {z : ℂ | -1 / 2 < z.re ∧ z ≠ 0} ∈ nhds z := hU.mem_nhds ⟨hz, hz0⟩
  have hP := (Pfun_differentiableOn hRH).differentiableAt hmem
  have hC := (Cfun_differentiableOn hRH).differentiableAt hmem
  have hW := Wfun_differentiableAt h1 h12 hz1
  show DifferentiableAt ℂ
    (fun z : ℂ => ((H₂ - H₁ : ℝ) : ℂ) * Pfun z + Cfun z * Wfun H₁ H₂ z) z
  exact ((differentiableAt_const _).mul hP).add (hC.mul hW)

/-- The integrand of the tested main term, as a function of a complex variable. -/
def csF (η M H₁ H₂ τ₀ : ℝ) (w : ℂ) : ℂ :=
  phiM M w * Complex.exp (I * w * (τ₀ : ℂ)) * Kmain H₁ H₂ (((2 * η : ℝ) : ℂ) + w * I)

theorem csF_differentiableAt (hRH : RiemannHypothesis) {η M H₁ H₂ τ₀ : ℝ} (hM : 0 < M)
    (h1 : 0 < H₁) (h12 : H₁ ≤ H₂) {w : ℂ} (hw : w.im < 2 * η + 1 / 2)
    (hw' : w.re ≠ 0 ∨ (w.im ≠ 2 * η ∧ w.im ≠ 2 * η - 1)) :
    DifferentiableAt ℂ (csF η M H₁ H₂ τ₀) w := by
  have hz : DifferentiableAt ℂ (fun w : ℂ => ((2 * η : ℝ) : ℂ) + w * I) w :=
    (differentiableAt_const _).add (differentiableAt_id.mul_const _)
  have hre : (((2 * η : ℝ) : ℂ) + w * I).re = 2 * η - w.im := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.I_im]
    ring
  have him : (((2 * η : ℝ) : ℂ) + w * I).im = w.re := by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hK : DifferentiableAt ℂ (Kmain H₁ H₂) (((2 * η : ℝ) : ℂ) + w * I) := by
    apply Kmain_differentiableAt hRH h1 h12
    · rw [hre]; linarith
    · intro h0
      have a := congrArg Complex.re h0
      have b := congrArg Complex.im h0
      rw [hre] at a
      rw [him] at b
      simp only [Complex.zero_re, Complex.zero_im] at a b
      rcases hw' with h | h
      · exact h b
      · exact h.1 (by linarith)
    · intro h0
      have a := congrArg Complex.re h0
      have b := congrArg Complex.im h0
      rw [hre] at a
      rw [him] at b
      simp only [Complex.one_re, Complex.one_im] at a b
      rcases hw' with h | h
      · exact h b
      · exact h.2 (by linarith)
  have hE : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (I * w * (τ₀ : ℂ))) w :=
    (((differentiableAt_const _).mul differentiableAt_id).mul_const _).cexp
  have hKc : DifferentiableAt ℂ (fun w : ℂ => Kmain H₁ H₂ (((2 * η : ℝ) : ℂ) + w * I)) w :=
    DifferentiableAt.fun_comp' (f := fun w : ℂ => ((2 * η : ℝ) : ℂ) + w * I) w hK hz
  show DifferentiableAt ℂ (fun w : ℂ => phiM M w * Complex.exp (I * w * (τ₀ : ℂ)) *
    Kmain H₁ H₂ (((2 * η : ℝ) : ℂ) + w * I)) w
  exact (((phiM_differentiable hM).differentiableAt).mul hE).mul hKc

/-- Cauchy's theorem on a rectangle `[a, b] × [0, σ]` avoiding the imaginary axis. -/
theorem csF_rect (hRH : RiemannHypothesis) {η M H₁ H₂ τ₀ : ℝ} (hM : 0 < M) (h1 : 0 < H₁)
    (h12 : H₁ ≤ H₂) {a b σ : ℝ} (hab : a ≤ b) (h0 : 0 < a ∨ b < 0) (hσ : 0 ≤ σ)
    (hσ' : σ < 2 * η + 1 / 2) :
    (∫ x in a..b, csF η M H₁ H₂ τ₀ (x : ℂ)) =
      (∫ x in a..b, csF η M H₁ H₂ τ₀ ((x : ℂ) + (σ : ℂ) * I)) -
        I • (∫ y in (0 : ℝ)..σ, csF η M H₁ H₂ τ₀ ((b : ℂ) + (y : ℂ) * I)) +
        I • (∫ y in (0 : ℝ)..σ, csF η M H₁ H₂ τ₀ ((a : ℂ) + (y : ℂ) * I)) := by
  have hdiff : DifferentiableOn ℂ (csF η M H₁ H₂ τ₀) (Set.uIcc a b ×ℂ Set.uIcc 0 σ) := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    rw [Complex.mem_reProdIm, Set.uIcc_of_le hab, Set.uIcc_of_le hσ] at hw
    apply csF_differentiableAt hRH hM h1 h12
    · linarith [hw.2.2]
    · left
      rcases h0 with h | h
      · exact ne_of_gt (lt_of_lt_of_le h hw.1.1)
      · exact ne_of_lt (lt_of_le_of_lt hw.1.2 h)
  have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (csF η M H₁ H₂ τ₀)
    ⟨a, 0⟩ ⟨b, σ⟩ hdiff
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at H
  linear_combination H

/-- General norm bound for the integrand in terms of the main term. -/
theorem csF_norm_le {η M H₁ H₂ τ₀ : ℝ} (hM : 0 < M) (x y : ℝ) :
    ‖csF η M H₁ H₂ τ₀ ((x : ℂ) + (y : ℂ) * I)‖ ≤
      Real.exp (y ^ 2) * phiR M x * Real.exp (-y * τ₀) *
        ‖Kmain H₁ H₂ (((2 * η : ℝ) : ℂ) + ((x : ℂ) + (y : ℂ) * I) * I)‖ := by
  unfold csF
  rw [norm_mul, norm_mul, Complex.norm_exp]
  have hre : (I * ((x : ℂ) + (y : ℂ) * I) * (τ₀ : ℂ)).re = -y * τ₀ := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.mul_im, Complex.ofReal_im]
    ring
  rw [hre]
  have hphi := phiM_norm_le hM x y
  gcongr

theorem csz_re (η x y : ℝ) :
    (((2 * η : ℝ) : ℂ) + ((x : ℂ) + (y : ℂ) * I) * I).re = 2 * η - y := by
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.mul_im, Complex.ofReal_im]
  ring

theorem csz_im (η x y : ℝ) :
    (((2 * η : ℝ) : ℂ) + ((x : ℂ) + (y : ℂ) * I) * I).im = x := by
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.mul_im, Complex.ofReal_im]
  ring

/-- Bound of the integrand on the vertical segments (detours and far sides). -/
theorem csF_side_bound {c ε Cs η M H₁ H₂ τ₀ : ℝ} (hCs0 : 0 < Cs)
    (hCs : ∀ z : ℂ, -c ≤ z.re → z.re ≤ 1 / 8 → 1 ≤ |z.im| →
      ‖Pfun z‖ ≤ Cs * (1 + |z.im|) ^ ε ∧ ‖Cfun z‖ ≤ Cs * (1 + |z.im|) ^ ε)
    (hη : 0 < η) (hη' : η ≤ 1 / 50) (hc' : c < 1 / 2) (hM : 0 < M) (h8 : 8 ≤ H₁)
    (h12 : H₁ ≤ H₂) (hτ : H₂ ≤ Real.exp τ₀) {x y : ℝ} (hx : 1 ≤ |x|) (hy : 0 ≤ y)
    (hy' : y ≤ 2 * η + c) :
    ‖csF η M H₁ H₂ τ₀ ((x : ℂ) + (y : ℂ) * I)‖ ≤
      Real.exp 1 * phiR M x * (Cs * (1 + |x|) ^ ε * (2 * H₂)) := by
  have hH2 : 0 < H₂ := by linarith
  have hF := csF_norm_le (η := η) (H₁ := H₁) (H₂ := H₂) (τ₀ := τ₀) hM x y
  have hre := csz_re η x y
  have him := csz_im η x y
  generalize ((2 * η : ℝ) : ℂ) + ((x : ℂ) + (y : ℂ) * I) * I = z at hF hre him
  obtain ⟨hP, hC⟩ := hCs z (by rw [hre]; linarith) (by rw [hre]; linarith) (by rw [him]; exact hx)
  rw [him] at hP hC
  have hW := Wfun_norm_le h8 h12 (z := z) hy (by rw [hre]; linarith)
  have hK := Kmain_norm_le (by linarith) h12 hP hC hW
  have hτ0 : 0 ≤ τ₀ := by
    by_contra h
    have := Real.exp_le_one_iff.2 (not_le.1 h).le
    linarith
  have hexp1 : Real.exp (-y * τ₀) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hexp2 : Real.exp (-y * τ₀) * H₂ ^ y ≤ 1 := by
    have h1 : H₂ ^ y ≤ Real.exp τ₀ ^ y := Real.rpow_le_rpow hH2.le hτ hy
    rw [← Real.exp_mul] at h1
    calc Real.exp (-y * τ₀) * H₂ ^ y ≤ Real.exp (-y * τ₀) * Real.exp (τ₀ * y) := by gcongr
      _ = 1 := by
          rw [← Real.exp_add]
          have : -y * τ₀ + τ₀ * y = 0 := by ring
          rw [this, Real.exp_zero]
  have hy1 : y ≤ 1 := by linarith
  have hysq : y ^ 2 ≤ 1 := pow_le_one₀ hy hy1
  have hy2 : Real.exp (y ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.2 hysq
  have hphi := phiR_nonneg hM x
  calc ‖csF η M H₁ H₂ τ₀ ((x : ℂ) + (y : ℂ) * I)‖
      ≤ Real.exp (y ^ 2) * phiR M x * Real.exp (-y * τ₀) * ‖Kmain H₁ H₂ z‖ := hF
    _ ≤ Real.exp 1 * phiR M x * Real.exp (-y * τ₀) *
          (Cs * (1 + |x|) ^ ε * (H₂ + H₂ * H₂ ^ y)) := by gcongr
    _ = Real.exp 1 * phiR M x * (Cs * (1 + |x|) ^ ε *
          (Real.exp (-y * τ₀) * H₂ + H₂ * (Real.exp (-y * τ₀) * H₂ ^ y))) := by ring
    _ ≤ Real.exp 1 * phiR M x * (Cs * (1 + |x|) ^ ε * (1 * H₂ + H₂ * 1)) := by gcongr
    _ = Real.exp 1 * phiR M x * (Cs * (1 + |x|) ^ ε * (2 * H₂)) := by ring

/-- Bound of the integrand on the shifted horizontal line. -/
theorem csF_far_bound {c ε Cs η M H₁ H₂ τ₀ : ℝ} (hCs0 : 0 < Cs)
    (hCs : ∀ z : ℂ, -c ≤ z.re → z.re ≤ 1 / 8 → 1 ≤ |z.im| →
      ‖Pfun z‖ ≤ Cs * (1 + |z.im|) ^ ε ∧ ‖Cfun z‖ ≤ Cs * (1 + |z.im|) ^ ε)
    (hη : 0 < η) (hη' : η ≤ 1 / 50) (hc : 0 < c) (hc' : c < 1 / 2) (hM : 0 < M) (h8 : 8 ≤ H₁)
    (h12 : H₁ ≤ H₂) {x : ℝ} (hx : 1 ≤ |x|) :
    ‖csF η M H₁ H₂ τ₀ ((x : ℂ) + ((2 * η + c : ℝ) : ℂ) * I)‖ ≤
      Real.exp 1 * Real.exp (-(2 * η + c) * τ₀) * Cs *
        (H₂ * (phiR M x * (1 + |x|) ^ ε) +
          4 * H₂ ^ (1 + c) * (phiR M x * (1 + |x|) ^ (ε - 1))) := by
  have hH2 : 0 < H₂ := by linarith
  have hF := csF_norm_le (η := η) (H₁ := H₁) (H₂ := H₂) (τ₀ := τ₀) hM x (2 * η + c)
  have hre := csz_re η x (2 * η + c)
  have him := csz_im η x (2 * η + c)
  generalize ((2 * η : ℝ) : ℂ) + ((x : ℂ) + ((2 * η + c : ℝ) : ℂ) * I) * I = z at hF hre him
  have hre' : z.re = -c := by rw [hre]; ring
  obtain ⟨hP, hC⟩ := hCs z (by rw [hre']) (by rw [hre']; linarith) (by rw [him]; exact hx)
  rw [him] at hP hC
  have hW := Wfun_norm_le_far h8 h12 (z := z) hc.le hre'
  rw [him] at hW
  have hK := Kmain_norm_le (by linarith) h12 hP hC hW
  have hσ0 : 0 ≤ 2 * η + c := by linarith
  have hσ1 : 2 * η + c ≤ 1 := by linarith
  have hysq : (2 * η + c) ^ 2 ≤ 1 := pow_le_one₀ hσ0 hσ1
  have hy2 : Real.exp ((2 * η + c) ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.2 hysq
  have hphi := phiR_nonneg hM x
  have hpos : 0 < 1 + |x| := by positivity
  have hpw : (1 + |x|) ^ (ε - 1) = (1 + |x|) ^ ε / (1 + |x|) := Real.rpow_sub_one hpos.ne' ε
  calc ‖csF η M H₁ H₂ τ₀ ((x : ℂ) + ((2 * η + c : ℝ) : ℂ) * I)‖
      ≤ Real.exp ((2 * η + c) ^ 2) * phiR M x * Real.exp (-(2 * η + c) * τ₀) *
          ‖Kmain H₁ H₂ z‖ := hF
    _ ≤ Real.exp 1 * phiR M x * Real.exp (-(2 * η + c) * τ₀) *
          (Cs * (1 + |x|) ^ ε * (H₂ + 4 * H₂ ^ (1 + c) / (1 + |x|))) := by gcongr
    _ = Real.exp 1 * Real.exp (-(2 * η + c) * τ₀) * Cs *
        (H₂ * (phiR M x * (1 + |x|) ^ ε) +
          4 * H₂ ^ (1 + c) * (phiR M x * (1 + |x|) ^ (ε - 1))) := by
        rw [hpw]
        field_simp

/-- Bound of the integrand on the real line. -/
theorem csF_real_bound {ε Cl η M H₁ H₂ τ₀ : ℝ}
    (hCl : ∀ r : ℝ, ‖Pfun (((2 * η : ℝ) : ℂ) + (r : ℂ) * I)‖ ≤ Cl * (1 + |r|) ^ ε ∧
      ‖Cfun (((2 * η : ℝ) : ℂ) + (r : ℂ) * I)‖ ≤ Cl * (1 + |r|) ^ ε)
    (hη : 0 < η) (hM : 0 < M) (h8 : 8 ≤ H₁) (h12 : H₁ ≤ H₂) (x : ℝ) :
    ‖csF η M H₁ H₂ τ₀ (x : ℂ)‖ ≤ phiR M x * (Cl * (1 + |x|) ^ ε * (2 * H₂)) := by
  obtain ⟨hP, hC⟩ := hCl x
  have hre : (((2 * η : ℝ) : ℂ) + (x : ℂ) * I).re = 2 * η := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    ring
  have hW := Wfun_norm_le h8 h12 (z := ((2 * η : ℝ) : ℂ) + (x : ℂ) * I) (s := 0) le_rfl
    (by rw [hre]; linarith)
  rw [Real.rpow_zero, mul_one] at hW
  have hK := Kmain_norm_le (by linarith) h12 hP hC hW
  have hphi := phiR_nonneg hM x
  have him : (I * (x : ℂ) * (τ₀ : ℂ)).re = 0 := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.I_im,
      Complex.mul_im, Complex.ofReal_im]
    ring
  unfold csF
  rw [norm_mul, norm_mul, phiM_ofReal hM, Complex.norm_real, Real.norm_of_nonneg hphi,
    Complex.norm_exp, him, Real.exp_zero, mul_one]
  calc phiR M x * ‖Kmain H₁ H₂ (((2 * η : ℝ) : ℂ) + (x : ℂ) * I)‖
      ≤ phiR M x * (Cl * (1 + |x|) ^ ε * (H₂ + H₂)) := by gcongr
    _ = phiR M x * (Cl * (1 + |x|) ^ ε * (2 * H₂)) := by ring

/-- The integrand is integrable on the real line. -/
theorem csF_integrable (hRH : RiemannHypothesis) {ε Cl η M H₁ H₂ τ₀ : ℝ}
    (hCl : ∀ r : ℝ, ‖Pfun (((2 * η : ℝ) : ℂ) + (r : ℂ) * I)‖ ≤ Cl * (1 + |r|) ^ ε ∧
      ‖Cfun (((2 * η : ℝ) : ℂ) + (r : ℂ) * I)‖ ≤ Cl * (1 + |r|) ^ ε)
    (hε : -1 ≤ ε) (hε' : ε ≤ 2) (hη : 0 < η) (hη' : η ≤ 1 / 50) (hM : 0 < M) (h8 : 8 ≤ H₁)
    (h12 : H₁ ≤ H₂) :
    Integrable (fun r : ℝ => csF η M H₁ H₂ τ₀ (r : ℂ)) := by
  have hcont : Continuous (fun r : ℝ => csF η M H₁ H₂ τ₀ (r : ℂ)) := by
    refine continuous_iff_continuousAt.2 fun r => ?_
    have hd : DifferentiableAt ℂ (csF η M H₁ H₂ τ₀) (r : ℂ) := by
      apply csF_differentiableAt hRH hM (by linarith) h12
      · simp only [Complex.ofReal_im]; linarith
      · right
        simp only [Complex.ofReal_im]
        constructor <;> intro h <;> linarith
    exact ContinuousAt.comp (f := fun r : ℝ => (r : ℂ)) hd.continuousAt
      Complex.continuous_ofReal.continuousAt
  have hg : Integrable (fun x : ℝ => Cl * (2 * H₂) * (phiR M x * (1 + |x|) ^ ε)) :=
    (phiR_moment_integrable hM hε hε').const_mul _
  refine hg.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  refine (csF_real_bound hCl hη hM h8 h12 x).trans (le_of_eq ?_)
  ring

/-- The integrand of the tested main term is integrable. -/
theorem main_integrand_integrable (hRH : RiemannHypothesis) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 50) {M H₁ H₂ : ℝ} (hM : 1 ≤ M) (hH₁ : 8 ≤ H₁) (h12 : H₁ ≤ H₂) (τ₀ : ℝ) :
    Integrable fun r : ℝ => phiM M (r : ℂ) * Complex.exp (I * (r : ℂ) * (τ₀ : ℂ)) *
      Kmain H₁ H₂ (((2 * η : ℝ) : ℂ) + (r : ℂ) * I) := by
  obtain ⟨Cl, _, hCl⟩ := PC_line_bound hRH (x₀ := 2 * η) (ε := 1 / 2) (by linarith)
    (by linarith) (by norm_num)
  exact csF_integrable hRH hCl (by norm_num) (by norm_num) hη hη' (by linarith) hH₁ h12

/-- The contour shift estimate with all constants named. -/
theorem csF_integral_bound (hRH : RiemannHypothesis) {η c ε Cs Cl Cm Cn : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 50) (hc : 0 < c) (hc' : c < 1 / 2) (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hCs0 : 0 < Cs) (hCl0 : 0 < Cl)
    (hCs : ∀ z : ℂ, -c ≤ z.re → z.re ≤ 1 / 8 → 1 ≤ |z.im| →
      ‖Pfun z‖ ≤ Cs * (1 + |z.im|) ^ ε ∧ ‖Cfun z‖ ≤ Cs * (1 + |z.im|) ^ ε)
    (hCl : ∀ r : ℝ, ‖Pfun (((2 * η : ℝ) : ℂ) + (r : ℂ) * I)‖ ≤ Cl * (1 + |r|) ^ ε ∧
      ‖Cfun (((2 * η : ℝ) : ℂ) + (r : ℂ) * I)‖ ≤ Cl * (1 + |r|) ^ ε)
    {M H₁ H₂ τ₀ : ℝ} (hM : 1 ≤ M) (h8 : 8 ≤ H₁) (h12 : H₁ ≤ H₂) (hτ : H₂ ≤ Real.exp τ₀)
    (hCm : ∫ s : ℝ, phiR M s * (1 + |s|) ^ ε ≤ Cm * M ^ (1 + ε))
    (hCn : ∫ s : ℝ, phiR M s * (1 + |s|) ^ (ε - 1) ≤ Cn / ε * M ^ ε) :
    ‖∫ r : ℝ, csF η M H₁ H₂ τ₀ (r : ℂ)‖ ≤
      8 * Cl * H₂ + 8 * Real.exp 1 * Cs * H₂ +
        Real.exp 1 * Real.exp (-(2 * η + c) * τ₀) * Cs *
          (H₂ * (Cm * M ^ (1 + ε)) + 4 * H₂ ^ (1 + c) * (Cn / ε * M ^ ε)) := by
  have hM0 : 0 < M := by linarith
  have hH1 : 0 < H₁ := by linarith
  have hH2 : 0 < H₂ := by linarith
  have hσ0 : 0 ≤ 2 * η + c := by linarith
  have hσ1 : 2 * η + c ≤ 1 := by linarith
  have hσ2 : 2 * η + c < 2 * η + 1 / 2 := by linarith
  have hA0 : 0 ≤ Real.exp 1 * Real.exp (-(2 * η + c) * τ₀) * Cs := by positivity
  have hX : 0 ≤ H₂ ^ (1 + c) := Real.rpow_nonneg hH2.le _
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, ∀ x, G x = Real.exp 1 * Real.exp (-(2 * η + c) * τ₀) * Cs *
      (H₂ * (phiR M x * (1 + |x|) ^ ε) +
        4 * H₂ ^ (1 + c) * (phiR M x * (1 + |x|) ^ (ε - 1))) := ⟨_, fun _ => rfl⟩
  have hGfun : G = fun x => Real.exp 1 * Real.exp (-(2 * η + c) * τ₀) * Cs *
      (H₂ * (phiR M x * (1 + |x|) ^ ε) +
        4 * H₂ ^ (1 + c) * (phiR M x * (1 + |x|) ^ (ε - 1))) := funext hG
  have hI1 : Integrable (fun x : ℝ => phiR M x * (1 + |x|) ^ ε) :=
    phiR_moment_integrable hM0 (by linarith) (by linarith)
  have hI2 : Integrable (fun x : ℝ => phiR M x * (1 + |x|) ^ (ε - 1)) :=
    phiR_moment_integrable hM0 (by linarith) (by linarith)
  have hGint : Integrable G := by
    rw [hGfun]
    exact ((hI1.const_mul H₂).add (hI2.const_mul (4 * H₂ ^ (1 + c)))).const_mul _
  have hGnn : ∀ x, 0 ≤ G x := by
    intro x
    have hphi := phiR_nonneg hM0 x
    rw [hG x]
    positivity
  have hGI : ∫ x, G x ≤ Real.exp 1 * Real.exp (-(2 * η + c) * τ₀) * Cs *
      (H₂ * (Cm * M ^ (1 + ε)) + 4 * H₂ ^ (1 + c) * (Cn / ε * M ^ ε)) := by
    have e : ∫ x, G x = Real.exp 1 * Real.exp (-(2 * η + c) * τ₀) * Cs *
        (H₂ * (∫ x, phiR M x * (1 + |x|) ^ ε) +
          4 * H₂ ^ (1 + c) * ∫ x, phiR M x * (1 + |x|) ^ (ε - 1)) := by
      rw [hGfun, integral_const_mul, integral_add (hI1.const_mul _) (hI2.const_mul _),
        integral_const_mul, integral_const_mul]
    rw [e]
    gcongr
  have hf : Integrable (fun r : ℝ => csF η M H₁ H₂ τ₀ (r : ℂ)) :=
    csF_integrable hRH hCl (by linarith) (by linarith) hη hη' hM0 h8 h12
  -- estimate on vertical segments
  have hside : ∀ x p q : ℝ, 1 ≤ |x| → phiR M x ≤ p → 1 + |x| ≤ q →
      ‖∫ y in (0 : ℝ)..(2 * η + c), csF η M H₁ H₂ τ₀ ((x : ℂ) + (y : ℂ) * I)‖ ≤
        Real.exp 1 * p * (Cs * q * (2 * H₂)) := by
    intro x p q hx hp hq
    have hphi := phiR_nonneg hM0 x
    have hp0 : 0 ≤ p := hphi.trans hp
    have hq0 : 0 ≤ q := by linarith [abs_nonneg x]
    have hpw : (1 + |x|) ^ ε ≤ q := by
      calc (1 + |x|) ^ ε ≤ (1 + |x|) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg x]) (by linarith)
        _ = 1 + |x| := Real.rpow_one _
        _ ≤ q := hq
    have hb : ∀ y ∈ Set.uIoc 0 (2 * η + c),
        ‖csF η M H₁ H₂ τ₀ ((x : ℂ) + (y : ℂ) * I)‖ ≤ Real.exp 1 * p * (Cs * q * (2 * H₂)) := by
      intro y hy
      rw [Set.uIoc_of_le hσ0] at hy
      refine (csF_side_bound hCs0 hCs hη hη' hc' hM0 h8 h12 hτ hx hy.1.le hy.2).trans ?_
      gcongr
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [sub_zero, abs_of_nonneg hσ0] at h
    refine h.trans ?_
    have hK : 0 ≤ Real.exp 1 * p * (Cs * q * (2 * H₂)) := by positivity
    nlinarith
  have hstep : ∀ T : ℝ, max 4 (2 * M) ≤ T →
      ‖∫ x in (-T)..T, csF η M H₁ H₂ τ₀ (x : ℂ)‖ ≤
        (8 * Cl * H₂ + 8 * Real.exp 1 * Cs * H₂ + ∫ x, G x) +
          (8 * Real.exp 1 * M * Cs * H₂) * (T ^ 1 * Real.exp (-T)) := by
    intro T hT
    have hT4 : 4 ≤ T := (le_max_left _ _).trans hT
    have hTM : 2 * M ≤ T := (le_max_right _ _).trans hT
    have hfi : ∀ a b : ℝ,
        IntervalIntegrable (fun r : ℝ => csF η M H₁ H₂ τ₀ (r : ℂ)) volume a b :=
      fun a b => hf.intervalIntegrable
    have hGi : ∀ a b : ℝ, IntervalIntegrable G volume a b :=
      fun a b => hGint.intervalIntegrable
    have hsplit : ∫ x in (-T)..T, csF η M H₁ H₂ τ₀ (x : ℂ) =
        (∫ x in (-T)..(-1), csF η M H₁ H₂ τ₀ (x : ℂ)) +
          (∫ x in (-1 : ℝ)..1, csF η M H₁ H₂ τ₀ (x : ℂ)) +
          ∫ x in (1 : ℝ)..T, csF η M H₁ H₂ τ₀ (x : ℂ) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hfi _ _) (hfi _ _),
        intervalIntegral.integral_add_adjacent_intervals (hfi _ _) (hfi _ _)]
    have rR := csF_rect hRH (η := η) (τ₀ := τ₀) hM0 hH1 h12 (a := 1) (b := T) (by linarith)
      (Or.inl one_pos) hσ0 hσ2
    have rL := csF_rect hRH (η := η) (τ₀ := τ₀) hM0 hH1 h12 (a := -T) (b := -1) (by linarith)
      (Or.inr (by norm_num)) hσ0 hσ2
    have bmid : ‖∫ x in (-1 : ℝ)..1, csF η M H₁ H₂ τ₀ (x : ℂ)‖ ≤ 8 * Cl * H₂ := by
      have hb : ∀ x ∈ Set.uIoc (-1 : ℝ) 1, ‖csF η M H₁ H₂ τ₀ (x : ℂ)‖ ≤ 4 * Cl * H₂ := by
        intro x hx
        rw [Set.uIoc_of_le (by norm_num)] at hx
        have hx1 : |x| ≤ 1 := abs_le.2 ⟨hx.1.le, hx.2⟩
        have hpw : (1 + |x|) ^ ε ≤ 2 := by
          calc (1 + |x|) ^ ε ≤ (1 + |x|) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg x]) (by linarith)
            _ = 1 + |x| := Real.rpow_one _
            _ ≤ 2 := by linarith
        refine (csF_real_bound hCl hη hM0 h8 h12 x).trans ?_
        have h1 := phiR_nonneg hM0 x
        have h2 := phiR_le_one hM0 x
        calc phiR M x * (Cl * (1 + |x|) ^ ε * (2 * H₂)) ≤ 1 * (Cl * 2 * (2 * H₂)) := by gcongr
          _ = 4 * Cl * H₂ := by ring
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
      have e : |(1 : ℝ) - (-1)| = 2 := by norm_num
      rw [e] at h
      linarith
    have bdet : ∀ x : ℝ, |x| = 1 →
        ‖∫ y in (0 : ℝ)..(2 * η + c), csF η M H₁ H₂ τ₀ ((x : ℂ) + (y : ℂ) * I)‖ ≤
          4 * Real.exp 1 * Cs * H₂ := by
      intro x hx
      refine (hside x 1 2 hx.ge (phiR_le_one hM0 x) (by linarith)).trans (le_of_eq ?_)
      ring
    have bT : ∀ x : ℝ, |x| = T →
        ‖∫ y in (0 : ℝ)..(2 * η + c), csF η M H₁ H₂ τ₀ ((x : ℂ) + (y : ℂ) * I)‖ ≤
          4 * Real.exp 1 * M * Cs * H₂ * (T ^ 1 * Real.exp (-T)) := by
      intro x hx
      have hx2 : x ^ 2 = T ^ 2 := by rw [← sq_abs, hx]
      have hp : phiR M x ≤ M * Real.exp (-T) := by
        refine (phiR_tail hM0 (by rw [hx]; exact hTM)).trans ?_
        have hexp : Real.exp (-x ^ 2 / 4) ≤ Real.exp (-T) := by
          apply Real.exp_le_exp.2
          rw [hx2]
          nlinarith
        gcongr
      refine (hside x (M * Real.exp (-T)) (2 * T) (by rw [hx]; linarith) hp
        (by rw [hx]; linarith)).trans (le_of_eq ?_)
      ring
    have bfar : ∀ a b : ℝ, a ≤ b → (1 ≤ a ∨ b ≤ -1) →
        ‖∫ x in a..b, csF η M H₁ H₂ τ₀ ((x : ℂ) + ((2 * η + c : ℝ) : ℂ) * I)‖ ≤
          ∫ x in a..b, G x := by
      intro a b hab h
      refine intervalIntegral.norm_integral_le_of_norm_le hab
        (Filter.Eventually.of_forall fun t ht => ?_) (hGi a b)
      have ht1 : 1 ≤ |t| := by
        rcases h with h | h
        · exact le_abs.2 (Or.inl (by linarith [ht.1]))
        · exact le_abs.2 (Or.inr (by linarith [ht.2]))
      rw [hG t]
      exact csF_far_bound hCs0 hCs hη hη' hc hc' hM0 h8 h12 ht1
    have bG : (∫ x in (-T)..(-1), G x) + ∫ x in (1 : ℝ)..T, G x ≤ ∫ x, G x := by
      have e1 := intervalIntegral.integral_add_adjacent_intervals (hGi (-T) (-1)) (hGi (-1) 1)
      have e2 := intervalIntegral.integral_add_adjacent_intervals (hGi (-T) 1) (hGi 1 T)
      have e3 : 0 ≤ ∫ x in (-1 : ℝ)..1, G x :=
        intervalIntegral.integral_nonneg (by norm_num) (fun x _ => hGnn x)
      have e4 : ∫ x in (-T)..T, G x ≤ ∫ x, G x := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        exact setIntegral_le_integral hGint (Filter.Eventually.of_forall hGnn)
      linarith
    have tri : ∀ a b d : ℂ, ‖a - I • b + I • d‖ ≤ ‖a‖ + ‖b‖ + ‖d‖ := by
      intro a b d
      calc ‖a - I • b + I • d‖ ≤ ‖a - I • b‖ + ‖I • d‖ := norm_add_le _ _
        _ ≤ ‖a‖ + ‖I • b‖ + ‖I • d‖ := by gcongr; exact norm_sub_le _ _
        _ = ‖a‖ + ‖b‖ + ‖d‖ := by simp
    have b1 := bfar (-T) (-1) (by linarith) (Or.inr le_rfl)
    have b2 := bdet (-1) (by norm_num)
    have b3 := bT (-T) (by rw [abs_neg, abs_of_nonneg (by linarith)])
    have b4 := bfar 1 T (by linarith) (Or.inl le_rfl)
    have b5 := bT T (abs_of_nonneg (by linarith))
    have b6 := bdet 1 (by norm_num)
    rw [hsplit, rR, rL]
    refine (norm_add₃_le.trans (add_le_add (add_le_add (tri _ _ _) le_rfl) (tri _ _ _))).trans ?_
    linarith
  have htend : Filter.Tendsto (fun T : ℝ => ∫ x in (-T)..T, csF η M H₁ H₂ τ₀ (x : ℂ))
      Filter.atTop (nhds (∫ x : ℝ, csF η M H₁ H₂ τ₀ (x : ℂ))) :=
    intervalIntegral_tendsto_integral hf Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  have hE : Filter.Tendsto (fun T : ℝ => (8 * Cl * H₂ + 8 * Real.exp 1 * Cs * H₂ + ∫ x, G x) +
      (8 * Real.exp 1 * M * Cs * H₂) * (T ^ 1 * Real.exp (-T))) Filter.atTop
      (nhds ((8 * Cl * H₂ + 8 * Real.exp 1 * Cs * H₂ + ∫ x, G x) +
        (8 * Real.exp 1 * M * Cs * H₂) * 0)) :=
    tendsto_const_nhds.add ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul _)
  have hle := le_of_tendsto_of_tendsto htend.norm hE
    (Filter.eventually_atTop.2 ⟨max 4 (2 * M), hstep⟩)
  rw [mul_zero, add_zero] at hle
  linarith

/-- Contour shift for the explicit main terms: the tested main term is small. -/
theorem main_term_bound (hRH : RiemannHypothesis) {η c ε : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 50)
    (hc : 0 < c) (hc' : c < 1 / 2) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ M H₁ H₂ τ₀ : ℝ, 1 ≤ M → 8 ≤ H₁ → H₁ ≤ H₂ → H₂ ≤ 2 * H₁ →
      H₂ ≤ Real.exp τ₀ →
      ‖∫ r : ℝ, phiM M (r : ℂ) * Complex.exp (I * (r : ℂ) * (τ₀ : ℂ)) *
          Kmain H₁ H₂ (((2 * η : ℝ) : ℂ) + (r : ℂ) * I)‖ ≤
        C * (H₂ + Real.exp (-(2 * η + c) * τ₀) *
          (H₂ * M ^ (1 + ε) + H₂ ^ (1 + c) * M ^ ε)) := by
  obtain ⟨Cs, hCs0, hCs⟩ := PC_strip_bound hRH hc hc' hε
  obtain ⟨Cl, hCl0, hCl⟩ := PC_line_bound hRH (x₀ := 2 * η) (ε := ε) (by linarith)
    (by linarith) hε
  obtain ⟨Cm, hCm0, hCm⟩ := phiR_moments
  obtain ⟨Cn, hCn0, hCn⟩ := phiR_moment_neg
  refine ⟨8 * Cl + 8 * Real.exp 1 * Cs + Real.exp 1 * Cs * Cm +
    4 * Real.exp 1 * Cs * (Cn / ε), by positivity, ?_⟩
  intro M H₁ H₂ τ₀ hM h8 h12 _ hτ
  have hb := csF_integral_bound hRH hη hη' hc hc' hε hε' hCs0 hCl0 hCs hCl hM h8 h12 hτ
    (hCm M ε hM hε.le (by linarith)).1 (hCn M ε hM hε (by linarith))
  have hH2 : 0 < H₂ := by linarith
  have hM0 : 0 < M := by linarith
  have hE0 : 0 < Real.exp (-(2 * η + c) * τ₀) := Real.exp_pos _
  have hX : 0 ≤ Real.exp (-(2 * η + c) * τ₀) * (H₂ * M ^ (1 + ε)) := by positivity
  have hY : 0 ≤ Real.exp (-(2 * η + c) * τ₀) * (H₂ ^ (1 + c) * M ^ ε) := by positivity
  have he : 0 < Real.exp 1 := Real.exp_pos _
  have hk1 : 0 ≤ 8 * Cl := by positivity
  have hk2 : 0 ≤ 8 * Real.exp 1 * Cs := by positivity
  have hk3 : 0 ≤ Real.exp 1 * Cs * Cm := by positivity
  have hk4 : 0 ≤ 4 * Real.exp 1 * Cs * (Cn / ε) := by positivity
  have p1 := mul_nonneg (add_nonneg hk3 hk4) hH2.le
  have p2 := mul_nonneg (add_nonneg (add_nonneg hk1 hk2) hk4) hX
  have p3 := mul_nonneg (add_nonneg (add_nonneg hk1 hk2) hk3) hY
  refine hb.trans (le_of_sub_nonneg ?_)
  have key : (8 * Cl + 8 * Real.exp 1 * Cs + Real.exp 1 * Cs * Cm +
        4 * Real.exp 1 * Cs * (Cn / ε)) * (H₂ + Real.exp (-(2 * η + c) * τ₀) *
          (H₂ * M ^ (1 + ε) + H₂ ^ (1 + c) * M ^ ε)) -
      (8 * Cl * H₂ + 8 * Real.exp 1 * Cs * H₂ +
        Real.exp 1 * Real.exp (-(2 * η + c) * τ₀) * Cs *
          (H₂ * (Cm * M ^ (1 + ε)) + 4 * H₂ ^ (1 + c) * (Cn / ε * M ^ ε))) =
      (Real.exp 1 * Cs * Cm + 4 * Real.exp 1 * Cs * (Cn / ε)) * H₂ +
      (8 * Cl + 8 * Real.exp 1 * Cs + 4 * Real.exp 1 * Cs * (Cn / ε)) *
        (Real.exp (-(2 * η + c) * τ₀) * (H₂ * M ^ (1 + ε))) +
      (8 * Cl + 8 * Real.exp 1 * Cs + Real.exp 1 * Cs * Cm) *
        (Real.exp (-(2 * η + c) * τ₀) * (H₂ ^ (1 + c) * M ^ ε)) := by ring
  rw [key]
  positivity

end

end GouLegendre

import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.Conrey1989TwoFifthsZetaZerosCriticalLine.SmoothRamp

/-!
# Fourier transforms, Plancherel bounds, and cubic Laplace decay for Conrey (1989)

Establishes `hatG`, Plancherel lower bound on `[-1, 1]`, three-step IBP for
`GoldbachR581.HasLaplaceCubicDecay`, the local bump `chi0`, the decomposition
`kernG = G0 + Gp + Gp(-·)`, and pole bounds.
-/

noncomputable section

open Complex MeasureTheory Set Filter
open scoped BigOperators FourierTransform Topology

namespace Conrey1989

/-! ## Fourier transform `hatG`, nonnegativity, tail bound, and Plancherel lower bound -/

def hatPlat (L₀ v : ℝ) : ℂ :=
  ∫ y in (0 : ℝ)..L₀, (plat L₀ y : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ))

def hatG (L₀ v : ℝ) : ℝ :=
  (1 / L₀) * ‖hatPlat L₀ v‖ ^ 2

lemma hatG_nonneg {L₀ : ℝ} (hL : 0 < L₀) (v : ℝ) : 0 ≤ hatG L₀ v := by
  unfold hatG; positivity

lemma hatPlat_eq_integral_univ {L₀ : ℝ} (hL : 0 ≤ L₀) (v : ℝ) :
    hatPlat L₀ v = ∫ y : ℝ, (plat L₀ y : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) := by
  unfold hatPlat
  rw [intervalIntegral.integral_of_le hL, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  have h0 : plat L₀ y = 0 := by
    by_cases h1 : y ≤ 0
    · exact plat_eq_zero_of_le L₀ y h1
    · exact plat_eq_zero_of_ge L₀ y (le_of_not_ge fun h2 => hy ⟨le_of_not_ge h1, h2⟩)
  simp [h0]

lemma fourier_kernG_eq_hatG {L₀ : ℝ} (hL : 0 < L₀) (v : ℝ) :
    (∫ u : ℝ, (kernG L₀ u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) = (hatG L₀ v : ℂ) := by
  have hnorm_sq : (‖hatPlat L₀ v‖ ^ 2 : ℂ) = starRingEnd ℂ (hatPlat L₀ v) * hatPlat L₀ v := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hconj : starRingEnd ℂ (hatPlat L₀ v) =
      ∫ y : ℝ, (plat L₀ y : ℂ) * Complex.exp (-(Complex.I * (v : ℂ) * (y : ℂ))) := by
    rw [hatPlat_eq_integral_univ hL.le v]
    rw [← integral_conj]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [Complex.conj_I]
  have hint_prod : Integrable (fun p : ℝ × ℝ =>
      ((plat L₀ p.2 : ℂ) * Complex.exp (-(Complex.I * (v : ℂ) * (p.2 : ℂ)))) *
      ((plat L₀ (p.2 + p.1) : ℂ) * Complex.exp (Complex.I * (v : ℂ) * ((p.2 + p.1 : ℝ) : ℂ)))) := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        ((plat L₀ p.2 : ℂ) * Complex.exp (-(Complex.I * (v : ℂ) * (p.2 : ℂ)))) *
        ((plat L₀ (p.2 + p.1) : ℂ) * Complex.exp (Complex.I * (v : ℂ) * ((p.2 + p.1 : ℝ) : ℂ)))) := by
      have h1 : Continuous (fun p : ℝ × ℝ => (plat L₀ p.2 : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_plat L₀).comp continuous_snd)
      have h2 : Continuous (fun p : ℝ × ℝ => (plat L₀ (p.2 + p.1) : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_plat L₀).comp (continuous_snd.add continuous_fst))
      fun_prop
    have hcs : HasCompactSupport (fun p : ℝ × ℝ =>
        ((plat L₀ p.2 : ℂ) * Complex.exp (-(Complex.I * (v : ℂ) * (p.2 : ℂ)))) *
        ((plat L₀ (p.2 + p.1) : ℂ) * Complex.exp (Complex.I * (v : ℂ) * ((p.2 + p.1 : ℝ) : ℂ)))) := by
      refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := -L₀) (b := L₀)).prod (isCompact_Icc (a := (0 : ℝ)) (b := L₀))) fun p hp => ?_
      simp only [Function.mem_support, ne_eq] at hp
      have hy0 : 0 ≤ p.2 ∧ p.2 ≤ L₀ := by
        by_contra hnot
        have h0 : plat L₀ p.2 = 0 := by
          by_cases h1 : p.2 ≤ 0
          · exact plat_eq_zero_of_le L₀ p.2 h1
          · exact plat_eq_zero_of_ge L₀ p.2 (le_of_not_ge fun h2 => hnot ⟨le_of_not_ge h1, h2⟩)
        exact hp (by simp [h0])
      have hyu : 0 ≤ p.2 + p.1 ∧ p.2 + p.1 ≤ L₀ := by
        by_contra hnot
        have h0 : plat L₀ (p.2 + p.1) = 0 := by
          by_cases h1 : p.2 + p.1 ≤ 0
          · exact plat_eq_zero_of_le L₀ (p.2 + p.1) h1
          · exact plat_eq_zero_of_ge L₀ (p.2 + p.1) (le_of_not_ge fun h2 => hnot ⟨le_of_not_ge h1, h2⟩)
        exact hp (by simp [h0])
      exact ⟨⟨by linarith, by linarith⟩, hy0⟩
    exact hcont.integrable_of_hasCompactSupport hcs
  have hstep1 : ∫ u : ℝ, (kernG L₀ u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) =
      (1 / (L₀ : ℂ)) * ∫ u : ℝ, ∫ y : ℝ,
        ((plat L₀ y : ℂ) * Complex.exp (-(Complex.I * (v : ℂ) * (y : ℂ)))) *
        ((plat L₀ (y + u) : ℂ) * Complex.exp (Complex.I * (v : ℂ) * ((y + u : ℝ) : ℂ))) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [kernG_eq_integral_univ hL.le u, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      mul_assoc]
    have hof : ((∫ y : ℝ, plat L₀ y * plat L₀ (y + u) : ℝ) : ℂ) =
        ∫ y : ℝ, ((plat L₀ y * plat L₀ (y + u) : ℝ) : ℂ) := (integral_ofReal (𝕜 := ℂ)).symm
    rw [hof, ← MeasureTheory.integral_mul_const]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    push_cast
    have hexp : Complex.exp (-(Complex.I * (v : ℂ) * (y : ℂ))) *
        Complex.exp (Complex.I * (v : ℂ) * ((y : ℂ) + (u : ℂ))) =
        Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc ((plat L₀ y : ℂ) * (plat L₀ (y + u) : ℂ)) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))
        = ((plat L₀ y : ℂ) * (plat L₀ (y + u) : ℂ)) *
          (Complex.exp (-(Complex.I * (v : ℂ) * (y : ℂ))) *
            Complex.exp (Complex.I * (v : ℂ) * ((y : ℂ) + (u : ℂ)))) := by rw [hexp]
      _ = ((plat L₀ y : ℂ) * Complex.exp (-(Complex.I * (v : ℂ) * (y : ℂ)))) *
          ((plat L₀ (y + u) : ℂ) * Complex.exp (Complex.I * (v : ℂ) * ((y : ℂ) + (u : ℂ)))) := by ring
  rw [hstep1, MeasureTheory.integral_integral_swap hint_prod]
  have hstep2 : (∫ y : ℝ, ∫ u : ℝ,
      ((plat L₀ y : ℂ) * Complex.exp (-(Complex.I * (v : ℂ) * (y : ℂ)))) *
      ((plat L₀ (y + u) : ℂ) * Complex.exp (Complex.I * (v : ℂ) * ((y + u : ℝ) : ℂ)))) =
      starRingEnd ℂ (hatPlat L₀ v) * hatPlat L₀ v := by
    have hinner : ∀ y : ℝ, (∫ u : ℝ,
        ((plat L₀ y : ℂ) * Complex.exp (-(Complex.I * (v : ℂ) * (y : ℂ)))) *
        ((plat L₀ (y + u) : ℂ) * Complex.exp (Complex.I * (v : ℂ) * ((y + u : ℝ) : ℂ)))) =
        ((plat L₀ y : ℂ) * Complex.exp (-(Complex.I * (v : ℂ) * (y : ℂ)))) * hatPlat L₀ v := fun y => by
      rw [MeasureTheory.integral_const_mul, hatPlat_eq_integral_univ hL.le v,
        MeasureTheory.integral_add_left_eq_self (μ := volume)
          (fun t : ℝ => (plat L₀ t : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (t : ℂ))) y]
    simp_rw [hinner]
    rw [MeasureTheory.integral_mul_const, ← hconj]
  rw [hstep2, ← hnorm_sq]
  unfold hatG
  push_cast
  rfl

lemma norm_hatPlat_le {L₀ : ℝ} (hL : 4 ≤ L₀) {v : ℝ} (hv : v ≠ 0) :
    ‖hatPlat L₀ v‖ ≤ 2 / |v| := by
  have hLpos : 0 < L₀ := by linarith
  have hderiv_p : ∀ y ∈ uIcc (0 : ℝ) L₀,
      HasDerivAt (fun t : ℝ => (plat L₀ t : ℂ)) (plat₁ L₀ y : ℂ) y := fun y _ =>
    (hasDerivAt_plat L₀ y).ofReal_comp
  have hderiv_e : ∀ y ∈ uIcc (0 : ℝ) L₀,
      HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (v : ℂ) * (t : ℂ)) / (Complex.I * (v : ℂ)))
        (Complex.exp (Complex.I * (v : ℂ) * (y : ℂ))) y := fun y _ => by
    have hvC : Complex.I * (v : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hv)
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (v : ℂ) * (t : ℂ)) (Complex.I * (v : ℂ)) y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (Complex.I * (v : ℂ))
    have h2 := h1.cexp
    have h3 := h2.div_const (Complex.I * (v : ℂ))
    have hval : Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) * (Complex.I * (v : ℂ)) / (Complex.I * (v : ℂ)) =
        Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) :=
      mul_div_cancel_right₀ _ hvC
    rwa [hval] at h3
  have hcont_p1 : Continuous (fun t : ℝ => (plat₁ L₀ t : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_plat₁ L₀)
  have hcont_e : Continuous (fun t : ℝ => Complex.exp (Complex.I * (v : ℂ) * (t : ℂ))) := by fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv_p hderiv_e
    (hcont_p1.intervalIntegrable 0 L₀) (hcont_e.intervalIntegrable 0 L₀)
  have hbd0 : plat L₀ 0 = 0 := plat_eq_zero_of_le L₀ 0 le_rfl
  have hbdL : plat L₀ L₀ = 0 := plat_eq_zero_of_ge L₀ L₀ le_rfl
  rw [hbd0, hbdL] at hibp
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, zero_sub] at hibp
  have heq : hatPlat L₀ v = -(1 / (Complex.I * (v : ℂ))) *
      ∫ y in (0 : ℝ)..L₀, (plat₁ L₀ y : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) := by
    unfold hatPlat
    rw [hibp, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ => ?_
    ring
  rw [heq, norm_mul, norm_neg, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have hint_bd : ‖∫ y in (0 : ℝ)..L₀, (plat₁ L₀ y : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ))‖ ≤ 2 := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hLpos.le
      (f := fun y : ℝ => (plat₁ L₀ y : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)))
    have h2 : (∫ y in (0 : ℝ)..L₀, ‖(plat₁ L₀ y : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ))‖) =
        ∫ y in (0 : ℝ)..L₀, |plat₁ L₀ y| := by
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hunit : ‖Complex.exp (Complex.I * (v : ℂ) * (y : ℂ))‖ = 1 := by
        rw [show Complex.I * (v : ℂ) * (y : ℂ) = ((v * y : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I (v * y)
      rw [hunit, mul_one]
    rw [h2, integral_abs_plat₁_eq_two hL] at h1
    exact h1
  calc (1 / |v|) * ‖∫ y in (0 : ℝ)..L₀, (plat₁ L₀ y : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ))‖
      ≤ (1 / |v|) * 2 := mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = 2 / |v| := by ring

lemma hatG_tail_bound {L₀ : ℝ} (hL : 4 ≤ L₀) {v : ℝ} (hv : v ≠ 0) :
    hatG L₀ v ≤ 4 / (L₀ * v ^ 2) := by
  have hLpos : 0 < L₀ := by linarith
  unfold hatG
  have h1 := norm_hatPlat_le hL hv
  have h2 : ‖hatPlat L₀ v‖ ^ 2 ≤ (2 / |v|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (2 / |v|) ^ 2 = 4 / v ^ 2 := by rw [div_pow, sq_abs]; norm_num
  rw [h3] at h2
  calc (1 / L₀) * ‖hatPlat L₀ v‖ ^ 2 ≤ (1 / L₀) * (4 / v ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 4 / (L₀ * v ^ 2) := by ring

lemma continuous_hatG {L₀ : ℝ} (_hL : 0 ≤ L₀) : Continuous (hatG L₀) := by
  have hc : Continuous (fun p : ℝ × ℝ =>
      (plat L₀ p.2 : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ) * (p.2 : ℂ))) := by
    have h1 : Continuous (fun p : ℝ × ℝ => (plat L₀ p.2 : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_plat L₀).comp continuous_snd)
    fun_prop
  have hp : Continuous (fun v : ℝ => hatPlat L₀ v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 L₀
  have hsq : Continuous (fun v : ℝ => ‖hatPlat L₀ v‖ ^ 2) := hp.norm.pow 2
  exact continuous_const.mul hsq

lemma hatG_le_L0 {L₀ : ℝ} (hL : 0 < L₀) (v : ℝ) : hatG L₀ v ≤ L₀ := by
  unfold hatG
  have h1 : ‖hatPlat L₀ v‖ ≤ L₀ := by
    unfold hatPlat
    have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hL.le
      (f := fun y : ℝ => (plat L₀ y : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)))
    refine hn.trans ?_
    calc ∫ y in (0 : ℝ)..L₀, ‖(plat L₀ y : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ))‖
        ≤ ∫ _ in (0 : ℝ)..L₀, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on hL.le ?_ intervalIntegrable_const fun y _ => ?_
          · have h1c : Continuous (fun y : ℝ => (plat L₀ y : ℂ)) :=
              Complex.continuous_ofReal.comp (continuous_plat L₀)
            exact (h1c.mul (by fun_prop)).norm.intervalIntegrable 0 L₀
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (plat_nonneg L₀ y)]
            have hunit : ‖Complex.exp (Complex.I * (v : ℂ) * (y : ℂ))‖ = 1 := by
              rw [show Complex.I * (v : ℂ) * (y : ℂ) = ((v * y : ℝ) : ℂ) * Complex.I by push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I (v * y)
            rw [hunit, mul_one]
            exact plat_le_one L₀ y
      _ = L₀ := by simp
  have hsq : ‖hatPlat L₀ v‖ ^ 2 ≤ L₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  calc (1 / L₀) * ‖hatPlat L₀ v‖ ^ 2 ≤ (1 / L₀) * L₀ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = L₀ := by field_simp [hL.ne']

lemma integrable_hatG {L₀ : ℝ} (hL : 4 ≤ L₀) : Integrable (hatG L₀) := by
  have hLpos : 0 < L₀ := by linarith
  have hbd : ∀ v : ℝ, ‖hatG L₀ v‖ ≤ (2 * L₀) * (1 + v ^ 2)⁻¹ := fun v => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hatG_nonneg hLpos v)]
    by_cases hv : |v| ≤ 1
    · have hv2 : 1 + v ^ 2 ≤ 2 := by
        have : v ^ 2 ≤ 1 := by nlinarith [abs_le.mp hv]
        linarith
      calc hatG L₀ v ≤ L₀ := hatG_le_L0 hLpos v
        _ = (2 * L₀) * (2 : ℝ)⁻¹ := by ring
        _ ≤ (2 * L₀) * (1 + v ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hv2) (by positivity)
    · push_neg at hv
      have hv0 : v ≠ 0 := fun h0 => by rw [h0, abs_zero] at hv; linarith
      have hv2 : 1 + v ^ 2 ≤ 2 * v ^ 2 := by
        have : 1 ≤ v ^ 2 := by rw [← sq_abs v]; nlinarith
        linarith
      calc hatG L₀ v ≤ 4 / (L₀ * v ^ 2) := hatG_tail_bound hL hv0
        _ = (4 / L₀) / v ^ 2 := by rw [div_div]
        _ ≤ L₀ / v ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg v)
            rw [div_le_iff₀ hLpos]
            nlinarith
        _ = (2 * L₀) * (2 * v ^ 2)⁻¹ := by field_simp [hv0]
        _ ≤ (2 * L₀) * (1 + v ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hv2) (by positivity)
  exact (integrable_inv_one_add_sq.const_mul (2 * L₀)).mono'
    (continuous_hatG hLpos.le).aestronglyMeasurable (Filter.Eventually.of_forall hbd)

lemma fourier_kernG_complex {L₀ : ℝ} (hL : 0 < L₀) (ξ : ℝ) :
    𝓕 (fun u : ℝ => (kernG L₀ u : ℂ)) ξ = (hatG L₀ (2 * Real.pi * ξ) : ℂ) := by
  rw [Real.fourier_eq']
  have hev : (∫ u : ℝ, Complex.exp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * Complex.I) • (kernG L₀ u : ℂ)) =
      ∫ u : ℝ, (kernG L₀ u : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * (u : ℂ)) := by
    rw [← MeasureTheory.integral_neg_eq_self
      (fun u : ℝ => (kernG L₀ u : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * (u : ℂ))) volume]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [kernG_even hL.le u, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring
  rw [hev, fourier_kernG_eq_hatG hL (2 * Real.pi * ξ)]

lemma hatG_sq_integral_eq {L₀ : ℝ} (hL : 4 ≤ L₀) :
    (∫ v : ℝ, (hatG L₀ v) ^ 2) = 2 * Real.pi * ∫ u in (-L₀)..L₀, (kernG L₀ u) ^ 2 := by
  have hLpos : 0 < L₀ := by linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  let f : ℝ → ℂ := fun u => (kernG L₀ u : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp (continuous_kernG hLpos.le)
  have hf_cs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -L₀) (b := L₀)) fun u hu => ?_
    by_contra hnot
    have hge : L₀ ≤ |u| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · exact le_abs.mpr (Or.inr (by linarith))
      · exact le_abs.mpr (Or.inl (by linarith))
    have h0 : f u = 0 := by simp [f, kernG_eq_zero_of_abs_ge hLpos.le hge]
    exact hu h0
  have hf_int : Integrable f := hf_cont.integrable_of_hasCompactSupport hf_cs
  have hFf_eq : 𝓕 f = fun ξ => (hatG L₀ (2 * Real.pi * ξ) : ℂ) := funext (fourier_kernG_complex hLpos)
  have hFf_int : Integrable (𝓕 f) := by
    rw [hFf_eq]
    have hcomp : Integrable (fun ξ : ℝ => hatG L₀ (2 * Real.pi * ξ)) :=
      (integrable_hatG hL).comp_mul_left' hpi.ne'
    exact hcomp.ofReal
  have hinv := hf_cont.fourierInv_fourier_eq hf_int hFf_int
  have hswap_int : Integrable (fun p : ℝ × ℝ =>
      f p.1 * (Complex.exp (2 * ↑Real.pi * Complex.I * ↑p.1 * ↑p.2) * 𝓕 f p.2)) := by
    have h1 : Integrable (fun p : ℝ × ℝ => ‖f p.1‖ * ‖𝓕 f p.2‖) :=
      hf_int.norm.mul_prod hFf_int.norm
    refine h1.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact (hf_cont.comp continuous_fst).aestronglyMeasurable.mul
        ((by fun_prop : Continuous (fun p : ℝ × ℝ =>
          Complex.exp (2 * ↑Real.pi * Complex.I * ↑p.1 * ↑p.2))).aestronglyMeasurable.mul
          (hFf_int.aestronglyMeasurable.comp_snd))
    · rw [norm_mul, norm_mul]
      have hunit : ‖Complex.exp (2 * ↑Real.pi * Complex.I * ↑p.1 * ↑p.2)‖ = 1 := by
        rw [show (2 * ↑Real.pi * Complex.I * ↑p.1 * ↑p.2 : ℂ) =
          ((2 * Real.pi * p.1 * p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hunit, one_mul]
  have hplanchC : (∫ u : ℝ, f u * f u) = ∫ ξ : ℝ, (𝓕 f ξ) ^ 2 := by
    calc (∫ u : ℝ, f u * f u)
        = ∫ u : ℝ, f u * 𝓕⁻ (𝓕 f) u := by simp_rw [hinv]
      _ = ∫ u : ℝ, ∫ ξ : ℝ, f u * (Complex.exp (2 * ↑Real.pi * Complex.I * ↑u * ↑ξ) * 𝓕 f ξ) := by
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
            dsimp only
            rw [Real.fourierInv_eq', ← MeasureTheory.integral_const_mul]
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
            dsimp only
            rw [RCLike.inner_apply, conj_trivial, smul_eq_mul]
            congr 2; push_cast; ring
      _ = ∫ ξ : ℝ, ∫ u : ℝ, f u * (Complex.exp (2 * ↑Real.pi * Complex.I * ↑u * ↑ξ) * 𝓕 f ξ) :=
            MeasureTheory.integral_integral_swap hswap_int
      _ = ∫ ξ : ℝ, (𝓕 f ξ) ^ 2 := by
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
            dsimp only
            have hpull : (∫ u : ℝ, f u * (Complex.exp (2 * ↑Real.pi * Complex.I * ↑u * ↑ξ) * 𝓕 f ξ)) =
                (∫ u : ℝ, f u * Complex.exp (2 * ↑Real.pi * Complex.I * ↑u * ↑ξ)) * 𝓕 f ξ := by
              rw [← MeasureTheory.integral_mul_const]
              refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => by dsimp only; ring)
            rw [hpull, sq]
            congr 1
            rw [hFf_eq]; dsimp only
            rw [← fourier_kernG_eq_hatG hLpos (2 * Real.pi * ξ)]
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
            dsimp only
            push_cast
            congr 2; ring
  have hplanchR : (∫ u : ℝ, (kernG L₀ u) ^ 2) = ∫ ξ : ℝ, (hatG L₀ (2 * Real.pi * ξ)) ^ 2 := by
    have hLhs : (∫ u : ℝ, f u * f u) = ((∫ u : ℝ, (kernG L₀ u) ^ 2 : ℝ) : ℂ) := by
      have hof : ((∫ u : ℝ, (kernG L₀ u) ^ 2 : ℝ) : ℂ) =
          ∫ u : ℝ, (((kernG L₀ u) ^ 2 : ℝ) : ℂ) := (integral_ofReal (𝕜 := ℂ)).symm
      rw [hof]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only [f]; push_cast; ring
    have hRhs : (∫ ξ : ℝ, (𝓕 f ξ) ^ 2) = ((∫ ξ : ℝ, (hatG L₀ (2 * Real.pi * ξ)) ^ 2 : ℝ) : ℂ) := by
      have hof : ((∫ ξ : ℝ, (hatG L₀ (2 * Real.pi * ξ)) ^ 2 : ℝ) : ℂ) =
          ∫ ξ : ℝ, (((hatG L₀ (2 * Real.pi * ξ)) ^ 2 : ℝ) : ℂ) := (integral_ofReal (𝕜 := ℂ)).symm
      rw [hof]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [hFf_eq]; dsimp only; norm_cast
    rw [hLhs, hRhs] at hplanchC
    exact Complex.ofReal_injective hplanchC
  have hchg : (∫ ξ : ℝ, (hatG L₀ (2 * Real.pi * ξ)) ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ v : ℝ, (hatG L₀ v) ^ 2 := by
    have h1 := Measure.integral_comp_mul_left (fun v : ℝ => (hatG L₀ v) ^ 2) (2 * Real.pi)
    rw [abs_of_pos (inv_pos.mpr hpi), smul_eq_mul] at h1
    exact h1
  have hIcc : (∫ u : ℝ, (kernG L₀ u) ^ 2) = ∫ u in (-L₀)..L₀, (kernG L₀ u) ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith : -L₀ ≤ L₀), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
    have hge : L₀ ≤ |u| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with h1 | h2
      · exact le_abs.mpr (Or.inr (by linarith))
      · exact le_abs.mpr (Or.inl (by linarith))
    rw [kernG_eq_zero_of_abs_ge hLpos.le hge, zero_pow (by norm_num)]
  rw [← hIcc, hplanchR, hchg]
  field_simp [hpi.ne']

lemma hatG_sq_integral_Icc_ge {L₀ : ℝ} (hL : 4 ≤ L₀) :
    (4 * Real.pi / 3) * L₀ - 8 * Real.pi - 32 / (3 * L₀ ^ 2) ≤
      ∫ v in (-1 : ℝ)..1, (hatG L₀ v) ^ 2 := by
  have hLpos : 0 < L₀ := by linarith
  have hint_sq : Integrable (fun v : ℝ => (hatG L₀ v) ^ 2) := by
    refine ((integrable_hatG hL).const_mul L₀).mono'
      ((continuous_hatG hLpos.le).pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hatG_le_L0 hLpos v) (hatG_nonneg hLpos v)
  have htail_pos : ∫ v in Ioi (1 : ℝ), (hatG L₀ v) ^ 2 ≤ 16 / (3 * L₀ ^ 2) := by
    have hdom : IntegrableOn (fun v : ℝ => (16 / L₀ ^ 2) * v ^ (-4 : ℝ)) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) zero_lt_one).const_mul _
    calc ∫ v in Ioi (1 : ℝ), (hatG L₀ v) ^ 2
        ≤ ∫ v in Ioi (1 : ℝ), (16 / L₀ ^ 2) * v ^ (-4 : ℝ) := by
          refine MeasureTheory.setIntegral_mono_on hint_sq.integrableOn hdom measurableSet_Ioi fun v hv => ?_
          have hvpos : 0 < v := lt_trans zero_lt_one hv
          have h1 := hatG_tail_bound hL hvpos.ne'
          have h2 : (hatG L₀ v) ^ 2 ≤ (4 / (L₀ * v ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (hatG_nonneg hLpos v) h1 2
          refine h2.trans_eq ?_
          rw [Real.rpow_neg hvpos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [hLpos.ne', hvpos.ne']
          ring
      _ = (16 / L₀ ^ 2) * ∫ v in Ioi (1 : ℝ), v ^ (-4 : ℝ) := MeasureTheory.integral_const_mul _ _
      _ = (16 / L₀ ^ 2) * (1 / 3) := by
          rw [integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) zero_lt_one]
          norm_num
      _ = 16 / (3 * L₀ ^ 2) := by ring
  have hhatG_even : ∀ v : ℝ, hatG L₀ (-v) = hatG L₀ v := fun v => by
    have h1 : (hatG L₀ (-v) : ℂ) = (hatG L₀ v : ℂ) := by
      rw [← fourier_kernG_eq_hatG hLpos (-v), ← fourier_kernG_eq_hatG hLpos v]
      rw [← MeasureTheory.integral_neg_eq_self
        (fun u : ℝ => (kernG L₀ u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) volume]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [kernG_even hLpos.le u]; push_cast; congr 2; ring
    exact Complex.ofReal_injective h1
  have htail_neg : ∫ v in Iio (-1 : ℝ), (hatG L₀ v) ^ 2 ≤ 16 / (3 * L₀ ^ 2) := by
    have hsym : ∫ v in Iio (-1 : ℝ), (hatG L₀ v) ^ 2 = ∫ v in Ioi (1 : ℝ), (hatG L₀ v) ^ 2 := by
      rw [← MeasureTheory.integral_indicator measurableSet_Iio,
        ← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_neg_eq_self (Set.indicator (Ioi (1 : ℝ)) fun v : ℝ => (hatG L₀ v) ^ 2) volume]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      dsimp only [Set.indicator]
      by_cases hv : v ∈ Iio (-1 : ℝ)
      · have hneg : -v ∈ Ioi (1 : ℝ) := by simp only [mem_Iio, mem_Ioi] at hv ⊢; linarith
        rw [if_pos hv, if_pos hneg, hhatG_even]
      · have hneg : -v ∉ Ioi (1 : ℝ) := by simp only [mem_Iio, mem_Ioi] at hv ⊢; linarith
        rw [if_neg hv, if_neg hneg]
    rw [hsym]; exact htail_pos
  have hsplit : (∫ v : ℝ, (hatG L₀ v) ^ 2) =
      (∫ v in Iio (-1 : ℝ), (hatG L₀ v) ^ 2) + (∫ v in (-1 : ℝ)..1, (hatG L₀ v) ^ 2) +
        (∫ v in Ioi (1 : ℝ), (hatG L₀ v) ^ 2) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hdisj1 : Disjoint (Iio (-1 : ℝ)) (Icc (-1 : ℝ) 1) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [mem_Iio, mem_Icc] at hx1 hx2; linarith
    have hunion1 : Iio (-1 : ℝ) ∪ Icc (-1 : ℝ) 1 = Iic (1 : ℝ) := by
      ext x; simp only [mem_union, mem_Iio, mem_Icc, mem_Iic]
      constructor
      · rintro (h | h)
        · linarith
        · exact h.2
      · intro h
        by_cases h1 : x < -1
        · exact Or.inl h1
        · exact Or.inr ⟨le_of_not_gt h1, h⟩
    have h1 : (∫ v in Iio (-1 : ℝ), (hatG L₀ v) ^ 2) + (∫ v in Icc (-1 : ℝ) 1, (hatG L₀ v) ^ 2) =
        ∫ v in Iic (1 : ℝ), (hatG L₀ v) ^ 2 := by
      rw [← MeasureTheory.setIntegral_union hdisj1 measurableSet_Icc hint_sq.integrableOn hint_sq.integrableOn,
        hunion1]
    have hdisj2 : Disjoint (Iic (1 : ℝ)) (Ioi (1 : ℝ)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [mem_Iic, mem_Ioi] at hx1 hx2; linarith
    rw [h1, ← MeasureTheory.setIntegral_union hdisj2 measurableSet_Ioi hint_sq.integrableOn hint_sq.integrableOn,
      Iic_union_Ioi, Measure.restrict_univ]
  have hmain := hatG_sq_integral_eq hL
  have hlow := kernG_sq_integral_ge hL
  have hpi_low : (4 * Real.pi / 3) * L₀ - 8 * Real.pi ≤ ∫ v : ℝ, (hatG L₀ v) ^ 2 := by
    rw [hmain]
    have h2pi : 0 < 2 * Real.pi := by positivity
    calc (4 * Real.pi / 3) * L₀ - 8 * Real.pi = 2 * Real.pi * ((2 / 3 : ℝ) * L₀ - 4) := by ring
      _ ≤ 2 * Real.pi * ∫ u in (-L₀)..L₀, (kernG L₀ u) ^ 2 := mul_le_mul_of_nonneg_left hlow h2pi.le
  have hsum16 : (16 : ℝ) / (3 * L₀ ^ 2) + 16 / (3 * L₀ ^ 2) = 32 / (3 * L₀ ^ 2) := by ring
  linarith

/-! ## Three-step integration by parts for `GoldbachR581.HasLaplaceCubicDecay` -/

lemma laplace_ibp_step {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ u ∈ uIcc a b, HasDerivAt f (f' u) u) (hf'c : Continuous f')
    (ha : f a = 0) (hb : f b = 0) {z : ℂ} (hz : z ≠ 0) :
    (∫ u in a..b, (f u : ℂ) * Complex.exp (z * (u : ℂ))) =
      -(1 / z) * ∫ u in a..b, (f' u : ℂ) * Complex.exp (z * (u : ℂ)) := by
  have h1 : ∀ u ∈ uIcc a b, HasDerivAt (fun t : ℝ => (f t : ℂ)) (f' u : ℂ) u := fun u hu =>
    (hf u hu).ofReal_comp
  have h2 : ∀ u ∈ uIcc a b,
      HasDerivAt (fun t : ℝ => Complex.exp (z * (t : ℂ)) / z) (Complex.exp (z * (u : ℂ))) u := fun u _ => by
    have hd : HasDerivAt (fun t : ℝ => z * (t : ℂ)) z u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul z
    have h2 := hd.cexp
    have h3 := h2.div_const z
    have hval : Complex.exp (z * (u : ℂ)) * z / z = Complex.exp (z * (u : ℂ)) := by field_simp [hz]
    rwa [hval] at h3
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul h1 h2
    ((Complex.continuous_ofReal.comp hf'c).intervalIntegrable a b)
    ((by fun_prop : Continuous (fun t : ℝ => Complex.exp (z * (t : ℂ)))).intervalIntegrable a b)
  rw [ha, hb] at hibp
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, zero_sub] at hibp
  rw [hibp, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun u _ => by ring

lemma hasLaplaceCubicDecay_of_deriv3 {h h₁ h₂ h₃ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsupp : ∀ u, u ∉ Icc a b → h u = 0)
    (hd1 : ∀ u, HasDerivAt h (h₁ u) u) (hd2 : ∀ u, HasDerivAt h₁ (h₂ u) u)
    (hd3 : ∀ u, HasDerivAt h₂ (h₃ u) u) (hc3 : Continuous h₃)
    (ha0 : h a = 0) (hb0 : h b = 0) (ha1 : h₁ a = 0) (hb1 : h₁ b = 0)
    (ha2 : h₂ a = 0) (hb2 : h₂ b = 0) :
    GoldbachR581.HasLaplaceCubicDecay h a b := by
  have hc0 : Continuous h := continuous_iff_continuousAt.mpr fun u => (hd1 u).continuousAt
  have hc1 : Continuous h₁ := continuous_iff_continuousAt.mpr fun u => (hd2 u).continuousAt
  have hc2 : Continuous h₂ := continuous_iff_continuousAt.mpr fun u => (hd3 u).continuousAt
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc0.continuousOn
  obtain ⟨M₃, hM₃⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc3.continuousOn
  set M := max (max M₀ M₃) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  refine ⟨2 * (b - a) * M, by have : 0 ≤ b - a := sub_nonneg.mpr hab; positivity, fun z => ?_⟩
  have hlap_eq : GoldbachR581.laplaceTransform h z =
      ∫ u in a..b, (h u : ℂ) * Complex.exp (z * (u : ℂ)) := by
    unfold GoldbachR581.laplaceTransform
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      simp [hsupp u hu]
  have hexp_le : ∀ u ∈ Icc a b, ‖Complex.exp (z * (u : ℂ))‖ ≤ Real.exp (max (z.re * a) (z.re * b)) := fun u hu => by
    rw [Complex.norm_exp, show (z * (u : ℂ)).re = z.re * u by simp]
    refine Real.exp_le_exp.mpr ?_
    rcases le_total 0 z.re with hzr | hzr
    · exact (mul_le_mul_of_nonneg_left hu.2 hzr).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hu.1 hzr).trans (le_max_left _ _)
  have hint_bd : ∀ {f : ℝ → ℝ} (hf : Continuous f) (hfb : ∀ u ∈ Icc a b, ‖f u‖ ≤ M),
      ‖∫ u in a..b, (f u : ℂ) * Complex.exp (z * (u : ℂ))‖ ≤
        (b - a) * M * Real.exp (max (z.re * a) (z.re * b)) := fun {f} hf hfb => by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab
      (f := fun u : ℝ => (f u : ℂ) * Complex.exp (z * (u : ℂ)))
    refine h1.trans ?_
    calc ∫ u in a..b, ‖(f u : ℂ) * Complex.exp (z * (u : ℂ))‖
        ≤ ∫ _ in a..b, M * Real.exp (max (z.re * a) (z.re * b)) := by
          refine intervalIntegral.integral_mono_on hab ?_ intervalIntegrable_const fun u hu => ?_
          · exact ((Complex.continuous_ofReal.comp hf).mul
              (by fun_prop : Continuous (fun u : ℝ => Complex.exp (z * (u : ℂ))))).norm.intervalIntegrable a b
          · rw [norm_mul, Complex.norm_real]
            exact mul_le_mul (hfb u hu) (hexp_le u hu) (norm_nonneg _) hM0
      _ = (b - a) * M * Real.exp (max (z.re * a) (z.re * b)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hlap_eq]
  by_cases him : |z.im| ≤ 1
  · have hden : 1 + |z.im| ^ 3 ≤ 2 := by
      have hpow : |z.im| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) him
      linarith
    have hb0' := hint_bd hc0 fun u hu => (hM₀ u hu).trans ((le_max_left M₀ M₃).trans (le_max_left _ _))
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + |z.im| ^ 3)]
    calc ‖∫ u in a..b, (h u : ℂ) * Complex.exp (z * (u : ℂ))‖ * (1 + |z.im| ^ 3)
        ≤ ((b - a) * M * Real.exp (max (z.re * a) (z.re * b))) * 2 :=
          mul_le_mul hb0' hden (by positivity) (by have : 0 ≤ b - a := sub_nonneg.mpr hab; positivity)
      _ = 2 * (b - a) * M * Real.exp (max (z.re * a) (z.re * b)) := by ring
  · push_neg at him
    have hz : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_im, abs_zero] at him; linarith
    have hs1 := laplace_ibp_step hab (fun u _ => hd1 u) hc1 ha0 hb0 hz
    have hs2 := laplace_ibp_step hab (fun u _ => hd2 u) hc2 ha1 hb1 hz
    have hs3 := laplace_ibp_step hab (fun u _ => hd3 u) hc3 ha2 hb2 hz
    rw [hs1, hs2, hs3]
    have hnorm_z : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hinv_z : 1 / ‖z‖ ≤ 1 / |z.im| :=
      one_div_le_one_div_of_le (by linarith) hnorm_z
    have hnorm3 : ‖-(1 / z) * (-(1 / z) * (-(1 / z) *
        ∫ u in a..b, (h₃ u : ℂ) * Complex.exp (z * (u : ℂ))))‖ ≤
        (1 / |z.im| ^ 3) * ((b - a) * M * Real.exp (max (z.re * a) (z.re * b))) := by
      simp only [norm_mul, norm_neg, norm_div, norm_one]
      have hpow : (1 / ‖z‖) * ((1 / ‖z‖) * (1 / ‖z‖)) ≤ 1 / |z.im| ^ 3 := by
        calc (1 / ‖z‖) * ((1 / ‖z‖) * (1 / ‖z‖)) = (1 / ‖z‖) ^ 3 := by ring
          _ ≤ (1 / |z.im|) ^ 3 := pow_le_pow_left₀ (by positivity) hinv_z 3
          _ = 1 / |z.im| ^ 3 := by rw [div_pow, one_pow]
      have hb3 := hint_bd hc3 fun u hu => (hM₃ u hu).trans ((le_max_right M₀ M₃).trans (le_max_left _ _))
      calc (1 / ‖z‖) * ((1 / ‖z‖) * ((1 / ‖z‖) * ‖∫ u in a..b, (h₃ u : ℂ) * Complex.exp (z * (u : ℂ))‖))
          = ((1 / ‖z‖) * ((1 / ‖z‖) * (1 / ‖z‖))) * ‖∫ u in a..b, (h₃ u : ℂ) * Complex.exp (z * (u : ℂ))‖ := by ring
        _ ≤ (1 / |z.im| ^ 3) * ((b - a) * M * Real.exp (max (z.re * a) (z.re * b))) :=
            mul_le_mul hpow hb3 (norm_nonneg _) (by positivity)
    refine hnorm3.trans ?_
    have hden : 1 + |z.im| ^ 3 ≤ 2 * |z.im| ^ 3 := by
      have : 1 ≤ |z.im| ^ 3 := one_le_pow₀ him.le
      linarith
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + |z.im| ^ 3)]
    have hpos_im3 : 0 < |z.im| ^ 3 := by positivity
    calc (1 / |z.im| ^ 3) * ((b - a) * M * Real.exp (max (z.re * a) (z.re * b))) * (1 + |z.im| ^ 3)
        ≤ (1 / |z.im| ^ 3) * ((b - a) * M * Real.exp (max (z.re * a) (z.re * b))) * (2 * |z.im| ^ 3) :=
          mul_le_mul_of_nonneg_left hden (by have : 0 ≤ b - a := sub_nonneg.mpr hab; positivity)
      _ = 2 * (b - a) * M * Real.exp (max (z.re * a) (z.re * b)) := by
          field_simp [hpos_im3.ne']

/-! ## Local bump `chi0` on `[-1/2, 1/2]` and decomposition `kernG = G0 + Gp + Gp(-·)` -/

def chi0 (u : ℝ) : ℝ := ramp (4 * u + 2) * ramp (2 - 4 * u)

def chi0₁ (u : ℝ) : ℝ := 4 * ramp₁ (4 * u + 2) * ramp (2 - 4 * u) - 4 * ramp (4 * u + 2) * ramp₁ (2 - 4 * u)

def chi0₂ (u : ℝ) : ℝ :=
  16 * ramp₂ (4 * u + 2) * ramp (2 - 4 * u) - 32 * ramp₁ (4 * u + 2) * ramp₁ (2 - 4 * u) +
    16 * ramp (4 * u + 2) * ramp₂ (2 - 4 * u)

def chi0₃ (u : ℝ) : ℝ :=
  64 * ramp₃ (4 * u + 2) * ramp (2 - 4 * u) - 192 * ramp₂ (4 * u + 2) * ramp₁ (2 - 4 * u) +
    192 * ramp₁ (4 * u + 2) * ramp₂ (2 - 4 * u) - 64 * ramp (4 * u + 2) * ramp₃ (2 - 4 * u)

lemma hasDerivAt_aff_pos (u : ℝ) : HasDerivAt (fun t : ℝ => 4 * t + 2) 4 u := by
  have h := ((hasDerivAt_id' u).const_mul (4 : ℝ)).add_const (2 : ℝ)
  have hv : (4 : ℝ) * 1 = 4 := by ring
  rwa [hv] at h

lemma hasDerivAt_aff_neg (u : ℝ) : HasDerivAt (fun t : ℝ => 2 - 4 * t) (-4) u := by
  have h := ((hasDerivAt_id' u).const_mul (4 : ℝ)).const_sub (2 : ℝ)
  have hv : -((4 : ℝ) * 1) = -4 := by ring
  rwa [hv] at h

lemma hasDerivAt_comp_aff_pos {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (u : ℝ) :
    HasDerivAt (fun t : ℝ => f (4 * t + 2)) (f' (4 * u + 2) * 4) u :=
  HasDerivAt.comp (h₂ := f) (h := fun t : ℝ => 4 * t + 2) u (hf (4 * u + 2)) (hasDerivAt_aff_pos u)

lemma hasDerivAt_comp_aff_neg {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (u : ℝ) :
    HasDerivAt (fun t : ℝ => f (2 - 4 * t)) (f' (2 - 4 * u) * (-4)) u :=
  HasDerivAt.comp (h₂ := f) (h := fun t : ℝ => 2 - 4 * t) u (hf (2 - 4 * u)) (hasDerivAt_aff_neg u)

lemma hasDerivAt_chi0 (u : ℝ) : HasDerivAt chi0 (chi0₁ u) u := by
  unfold chi0 chi0₁
  have hL := hasDerivAt_comp_aff_pos hasDerivAt_ramp u
  have hR := hasDerivAt_comp_aff_neg hasDerivAt_ramp u
  have hm := hL.mul hR
  have hv : ramp₁ (4 * u + 2) * 4 * ramp (2 - 4 * u) + ramp (4 * u + 2) * (ramp₁ (2 - 4 * u) * -4) =
      4 * ramp₁ (4 * u + 2) * ramp (2 - 4 * u) - 4 * ramp (4 * u + 2) * ramp₁ (2 - 4 * u) := by ring
  rwa [hv] at hm

lemma hasDerivAt_chi0₁ (u : ℝ) : HasDerivAt chi0₁ (chi0₂ u) u := by
  unfold chi0₁ chi0₂
  have hL0 := hasDerivAt_comp_aff_pos hasDerivAt_ramp u
  have hL1 := hasDerivAt_comp_aff_pos hasDerivAt_ramp₁ u
  have hR0 := hasDerivAt_comp_aff_neg hasDerivAt_ramp u
  have hR1 := hasDerivAt_comp_aff_neg hasDerivAt_ramp₁ u
  have hm := ((hL1.const_mul 4).mul hR0).sub ((hL0.const_mul 4).mul hR1)
  have hv : 4 * (ramp₂ (4 * u + 2) * 4) * ramp (2 - 4 * u) + 4 * ramp₁ (4 * u + 2) * (ramp₁ (2 - 4 * u) * -4) -
      (4 * (ramp₁ (4 * u + 2) * 4) * ramp₁ (2 - 4 * u) + 4 * ramp (4 * u + 2) * (ramp₂ (2 - 4 * u) * -4)) =
      16 * ramp₂ (4 * u + 2) * ramp (2 - 4 * u) - 32 * ramp₁ (4 * u + 2) * ramp₁ (2 - 4 * u) +
        16 * ramp (4 * u + 2) * ramp₂ (2 - 4 * u) := by ring
  rwa [hv] at hm

lemma hasDerivAt_chi0₂ (u : ℝ) : HasDerivAt chi0₂ (chi0₃ u) u := by
  unfold chi0₂ chi0₃
  have hL0 := hasDerivAt_comp_aff_pos hasDerivAt_ramp u
  have hL1 := hasDerivAt_comp_aff_pos hasDerivAt_ramp₁ u
  have hL2 := hasDerivAt_comp_aff_pos hasDerivAt_ramp₂ u
  have hR0 := hasDerivAt_comp_aff_neg hasDerivAt_ramp u
  have hR1 := hasDerivAt_comp_aff_neg hasDerivAt_ramp₁ u
  have hR2 := hasDerivAt_comp_aff_neg hasDerivAt_ramp₂ u
  have hm := (((hL2.const_mul 16).mul hR0).sub ((hL1.const_mul 32).mul hR1)).add ((hL0.const_mul 16).mul hR2)
  have hv : 16 * (ramp₃ (4 * u + 2) * 4) * ramp (2 - 4 * u) + 16 * ramp₂ (4 * u + 2) * (ramp₁ (2 - 4 * u) * -4) -
      (32 * (ramp₂ (4 * u + 2) * 4) * ramp₁ (2 - 4 * u) + 32 * ramp₁ (4 * u + 2) * (ramp₂ (2 - 4 * u) * -4)) +
      (16 * (ramp₁ (4 * u + 2) * 4) * ramp₂ (2 - 4 * u) + 16 * ramp (4 * u + 2) * (ramp₃ (2 - 4 * u) * -4)) =
      64 * ramp₃ (4 * u + 2) * ramp (2 - 4 * u) - 192 * ramp₂ (4 * u + 2) * ramp₁ (2 - 4 * u) +
        192 * ramp₁ (4 * u + 2) * ramp₂ (2 - 4 * u) - 64 * ramp (4 * u + 2) * ramp₃ (2 - 4 * u) := by ring
  rwa [hv] at hm

lemma continuous_chi0 : Continuous chi0 :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_chi0 u).continuousAt

lemma continuous_chi0₁ : Continuous chi0₁ :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_chi0₁ u).continuousAt

lemma continuous_chi0₂ : Continuous chi0₂ :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_chi0₂ u).continuousAt

lemma continuous_chi0₃ : Continuous chi0₃ := by
  unfold chi0₃
  have h1 : Continuous (fun u : ℝ => 4 * u + 2) := (continuous_const.mul continuous_id).add continuous_const
  have h2 : Continuous (fun u : ℝ => 2 - 4 * u) := continuous_const.sub (continuous_const.mul continuous_id)
  exact ((((continuous_const.mul (continuous_ramp₃.comp h1)).mul (continuous_ramp.comp h2)).sub
    ((continuous_const.mul (continuous_ramp₂.comp h1)).mul (continuous_ramp₁.comp h2))).add
    ((continuous_const.mul (continuous_ramp₁.comp h1)).mul (continuous_ramp₂.comp h2))).sub
    ((continuous_const.mul (continuous_ramp.comp h1)).mul (continuous_ramp₃.comp h2))

lemma chi0_even (u : ℝ) : chi0 (-u) = chi0 u := by
  unfold chi0
  rw [mul_comm]
  congr 2 <;> ring

lemma chi0_eq_one_of_abs_le {u : ℝ} (hu : |u| ≤ 1 / 4) : chi0 u = 1 := by
  have h := abs_le.mp hu
  unfold chi0
  rw [ramp_eq_one_of_ge (by linarith), ramp_eq_one_of_ge (by linarith), mul_one]

lemma chi0_eq_zero_of_abs_ge {u : ℝ} (hu : 1 / 2 ≤ |u|) : chi0 u = 0 := by
  unfold chi0
  rcases le_abs.mp hu with h1 | h2
  · rw [ramp_eq_zero_of_le (by linarith : 2 - 4 * u ≤ 0), mul_zero]
  · rw [ramp_eq_zero_of_le (by linarith : 4 * u + 2 ≤ 0), zero_mul]

lemma chi0_nonneg (u : ℝ) : 0 ≤ chi0 u :=
  mul_nonneg (ramp_nonneg _) (ramp_nonneg _)

lemma chi0_le_one (u : ℝ) : chi0 u ≤ 1 :=
  mul_le_one₀ (ramp_le_one _) (ramp_nonneg _) (ramp_le_one _)

def G0 (L₀ u : ℝ) : ℝ := kernG L₀ u * chi0 u

def Gp (L₀ u : ℝ) : ℝ := if 0 < u then kernG L₀ u * (1 - chi0 u) else 0

lemma kernG_split {L₀ : ℝ} (hL : 0 ≤ L₀) (u : ℝ) :
    kernG L₀ u = G0 L₀ u + Gp L₀ u + Gp L₀ (-u) := by
  unfold G0 Gp
  by_cases hu : 0 < u
  · rw [if_pos hu, if_neg (by linarith)]; ring
  · by_cases hu0 : u = 0
    · subst hu0
      rw [if_neg (by linarith), if_neg (by linarith), chi0_eq_one_of_abs_le (by norm_num)]
      ring
    · have hneg : 0 < -u := by
        have : u ≤ 0 := le_of_not_gt hu
        have : u < 0 := lt_of_le_of_ne this hu0
        linarith
      rw [if_neg hu, if_pos hneg, kernG_even hL u, chi0_even u]
      ring

lemma Gp_eq_zero_of_le {L₀ u : ℝ} (hu : u ≤ 1 / 4) : Gp L₀ u = 0 := by
  unfold Gp
  split_ifs with h
  · rw [chi0_eq_one_of_abs_le (by rw [abs_of_pos h]; exact hu), sub_self, mul_zero]
  · rfl

lemma Gp_eq_zero_of_ge {L₀ : ℝ} (hL : 0 ≤ L₀) {u : ℝ} (hu : L₀ ≤ u) : Gp L₀ u = 0 := by
  unfold Gp
  split_ifs with h
  · rw [kernG_eq_zero_of_abs_ge hL (by rw [abs_of_pos h]; exact hu), zero_mul]
  · rfl

lemma Gp_eq_kernG_of_ge {L₀ u : ℝ} (hu : 1 / 2 ≤ u) : Gp L₀ u = kernG L₀ u := by
  unfold Gp
  rw [if_pos (by linarith), chi0_eq_zero_of_abs_ge (by rw [abs_of_pos (by linarith)]; exact hu)]
  ring

/-! ## Fourier transform of `chi0` and of `(G(u) - G(0)) chi0(u)` -/

def hatReal (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  (∫ u : ℝ, (f u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))).re

lemma hatReal_even_eq_complex {f : ℝ → ℝ} (heven : ∀ u, f (-u) = f u)
    (hint : Integrable f) (v : ℝ) :
    (∫ u : ℝ, (f u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) = (hatReal f v : ℂ) := by
  unfold hatReal
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    have hconj : starRingEnd ℂ (∫ u : ℝ, (f u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) =
        ∫ u : ℝ, (f u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) := by
      rw [← integral_conj]
      rw [← MeasureTheory.integral_neg_eq_self
        (fun u : ℝ => (f u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) volume]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, heven u]
      simp [Complex.conj_I]
    have him := congr_arg Complex.im hconj
    simp only [Complex.conj_im] at him
    linarith

lemma fourier_decay_of_deriv3 {f f₁ f₂ f₃ : ℝ → ℝ} {a b M₀ M₃ : ℝ} (hab : a ≤ b)
    (hM₀ : 0 ≤ M₀) (hM₃ : 0 ≤ M₃)
    (hsupp : ∀ u, u ∉ Icc a b → f u = 0)
    (hd1 : ∀ u, HasDerivAt f (f₁ u) u) (hd2 : ∀ u, HasDerivAt f₁ (f₂ u) u)
    (hd3 : ∀ u, HasDerivAt f₂ (f₃ u) u) (hc3 : Continuous f₃)
    (ha0 : f a = 0) (hb0 : f b = 0) (ha1 : f₁ a = 0) (hb1 : f₁ b = 0)
    (ha2 : f₂ a = 0) (hb2 : f₂ b = 0)
    (hbd0 : ∀ u ∈ Icc a b, |f u| ≤ M₀) (hbd3 : ∀ u ∈ Icc a b, |f₃ u| ≤ M₃) (v : ℝ) :
    ‖∫ u : ℝ, (f u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))‖ ≤
      2 * (b - a) * max M₀ M₃ / (1 + |v| ^ 3) := by
  have hc0 : Continuous f := continuous_iff_continuousAt.mpr fun u => (hd1 u).continuousAt
  have hc1 : Continuous f₁ := continuous_iff_continuousAt.mpr fun u => (hd2 u).continuousAt
  have hc2 : Continuous f₂ := continuous_iff_continuousAt.mpr fun u => (hd3 u).continuousAt
  set M := max M₀ M₃
  have hM : 0 ≤ M := le_trans hM₀ (le_max_left _ _)
  have heq : (∫ u : ℝ, (f u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) =
      ∫ u in a..b, (f u : ℂ) * Complex.exp ((Complex.I * (v : ℂ)) * (u : ℂ)) := by
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      simp [hsupp u hu]
  have hint_bd : ∀ {g : ℝ → ℝ} (hg : Continuous g) (hgb : ∀ u ∈ Icc a b, |g u| ≤ M),
      ‖∫ u in a..b, (g u : ℂ) * Complex.exp ((Complex.I * (v : ℂ)) * (u : ℂ))‖ ≤ (b - a) * M := fun {g} hg hgb => by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab
      (f := fun u : ℝ => (g u : ℂ) * Complex.exp ((Complex.I * (v : ℂ)) * (u : ℂ)))
    refine h1.trans ?_
    calc ∫ u in a..b, ‖(g u : ℂ) * Complex.exp ((Complex.I * (v : ℂ)) * (u : ℂ))‖
        ≤ ∫ _ in a..b, M := by
          refine intervalIntegral.integral_mono_on hab ?_ intervalIntegrable_const fun u hu => ?_
          · exact ((Complex.continuous_ofReal.comp hg).mul
              (by fun_prop : Continuous (fun u : ℝ => Complex.exp ((Complex.I * (v : ℂ)) * (u : ℂ))))).norm.intervalIntegrable a b
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hunit : ‖Complex.exp ((Complex.I * (v : ℂ)) * (u : ℂ))‖ = 1 := by
              rw [show (Complex.I * (v : ℂ)) * (u : ℂ) = ((v * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I (v * u)
            rw [hunit, mul_one]; exact hgb u hu
      _ = (b - a) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [heq]
  by_cases hv : |v| ≤ 1
  · have hden : 1 + |v| ^ 3 ≤ 2 := by have : |v| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hv; linarith
    have hb0' := hint_bd hc0 fun u hu => (hbd0 u hu).trans (le_max_left _ _)
    rw [le_div_iff₀ (by positivity)]
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    calc ‖∫ u in a..b, (f u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))‖ * (1 + |v| ^ 3)
        ≤ ((b - a) * M) * 2 := mul_le_mul hb0' hden (by positivity) (by positivity)
      _ = 2 * (b - a) * M := by ring
  · push_neg at hv
    have hv0 : v ≠ 0 := fun h0 => by rw [h0, abs_zero] at hv; linarith
    have hz : Complex.I * (v : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hv0)
    have hs1 := laplace_ibp_step hab (fun u _ => hd1 u) hc1 ha0 hb0 hz
    have hs2 := laplace_ibp_step hab (fun u _ => hd2 u) hc2 ha1 hb1 hz
    have hs3 := laplace_ibp_step hab (fun u _ => hd3 u) hc3 ha2 hb2 hz
    rw [hs1, hs2, hs3]
    have hnorm_z : ‖Complex.I * (v : ℂ)‖ = |v| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    simp only [norm_mul, norm_neg, norm_div, norm_one, hnorm_z]
    have hb3 := hint_bd hc3 fun u hu => (hbd3 u hu).trans (le_max_right _ _)
    have hden : 1 + |v| ^ 3 ≤ 2 * |v| ^ 3 := by have : 1 ≤ |v| ^ 3 := one_le_pow₀ hv.le; linarith
    have hv3 : 0 < |v| ^ 3 := by positivity
    rw [le_div_iff₀ (by positivity)]
    calc (1 / |v|) * ((1 / |v|) * ((1 / |v|) *
            ‖∫ u in a..b, (f₃ u : ℂ) * Complex.exp ((Complex.I * (v : ℂ)) * (u : ℂ))‖)) * (1 + |v| ^ 3)
        ≤ (1 / |v| ^ 3) * ((b - a) * M) * (2 * |v| ^ 3) := by
          have hpow : (1 / |v|) * (1 / |v|) * (1 / |v|) = 1 / |v| ^ 3 := by ring
          have h1 : (1 / |v|) * ((1 / |v|) * ((1 / |v|) *
              ‖∫ u in a..b, (f₃ u : ℂ) * Complex.exp ((Complex.I * (v : ℂ)) * (u : ℂ))‖)) ≤
              (1 / |v| ^ 3) * ((b - a) * M) := by
            rw [← mul_assoc, ← mul_assoc, hpow]
            exact mul_le_mul_of_nonneg_left hb3 (by positivity)
          exact mul_le_mul h1 hden (by positivity) (by have : 0 ≤ b - a := sub_nonneg.mpr hab; positivity)
      _ = 2 * (b - a) * M := by field_simp [hv3.ne']

def hatChi0 (v : ℝ) : ℝ := hatReal chi0 v

def hatChi0' (v : ℝ) : ℝ :=
  (∫ u : ℝ, ((u * chi0 u : ℝ) : ℂ) * Complex.I * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))).re

lemma hasDerivAt_hatChi0 (v : ℝ) : HasDerivAt hatChi0 (hatChi0' v) v := by
  have hint_eq : ∀ w : ℝ, hatChi0 w =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), chi0 u * Real.cos (w * u) := fun w => by
    unfold hatChi0 hatReal
    have hre : (∫ u : ℝ, (chi0 u : ℂ) * Complex.exp (Complex.I * (w : ℂ) * (u : ℂ))).re =
        ∫ u : ℝ, ((chi0 u : ℂ) * Complex.exp (Complex.I * (w : ℂ) * (u : ℂ))).re := by
      have hint : Integrable (fun u : ℝ => (chi0 u : ℂ) * Complex.exp (Complex.I * (w : ℂ) * (u : ℂ))) := by
        refine ((Complex.continuous_ofReal.comp continuous_chi0).mul (by fun_prop)).integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1 / 2) (b := 1 / 2)) fun u hu => ?_
        by_contra hnot
        have hge : 1 / 2 ≤ |u| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h1 | h2
          · exact le_abs.mpr (Or.inr (by linarith))
          · exact le_abs.mpr (Or.inl (by linarith))
        exact hu (by simp [chi0_eq_zero_of_abs_ge hge])
      exact (Complex.reCLM.integral_comp_comm hint).symm
    rw [hre, intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hval : ∀ u : ℝ, ((chi0 u : ℂ) * Complex.exp (Complex.I * (w : ℂ) * (u : ℂ))).re =
        chi0 u * Real.cos (w * u) := fun u => by
      rw [show Complex.I * (w : ℂ) * (u : ℂ) = ((w * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    simp_rw [hval]
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
    have hge : 1 / 2 ≤ |u| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with h1 | h2
      · exact le_abs.mpr (Or.inr (by linarith))
      · exact le_abs.mpr (Or.inl (by linarith))
    rw [chi0_eq_zero_of_abs_ge hge, zero_mul]
  have hint_eq' : hatChi0' v = ∫ u in (-1 / 2 : ℝ)..(1 / 2), -(u * chi0 u * Real.sin (v * u)) := by
    unfold hatChi0'
    have hint : Integrable (fun u : ℝ =>
        ((u * chi0 u : ℝ) : ℂ) * Complex.I * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) := by
      refine (((Complex.continuous_ofReal.comp (continuous_id.mul continuous_chi0)).mul continuous_const).mul
        (by fun_prop)).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1 / 2) (b := 1 / 2)) fun u hu => ?_
      by_contra hnot
      have hge : 1 / 2 ≤ |u| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl (by linarith))
      exact hu (by simp [chi0_eq_zero_of_abs_ge hge])
    have hre' : (∫ u : ℝ, ((u * chi0 u : ℝ) : ℂ) * Complex.I * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))).re = ∫ u : ℝ, (((u * chi0 u : ℝ) : ℂ) * Complex.I * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))).re := (Complex.reCLM.integral_comp_comm hint).symm
    rw [hre',
      intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hval : ∀ u : ℝ, (((u * chi0 u : ℝ) : ℂ) * Complex.I *
        Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))).re = -(u * chi0 u * Real.sin (v * u)) := fun u => by
      rw [show Complex.I * (v : ℂ) * (u : ℂ) = ((v * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
      rw [Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ring
    simp_rw [hval]
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
    have hge : 1 / 2 ≤ |u| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with h1 | h2
      · exact le_abs.mpr (Or.inr (by linarith))
      · exact le_abs.mpr (Or.inl (by linarith))
    simp [chi0_eq_zero_of_abs_ge hge]
  simp_rw [funext hint_eq, hint_eq']
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w u => chi0 u * Real.cos (w * u))
    (F' := fun w u => -(u * chi0 u * Real.sin (w * u)))
    (μ := volume) (x₀ := v) (a := -1 / 2) (b := 1 / 2) (s := Metric.ball v 1) (bound := fun _ => (1 : ℝ))
    (Metric.ball_mem_nhds v zero_lt_one)
    (Filter.Eventually.of_forall fun w => (continuous_chi0.mul (by fun_prop)).aestronglyMeasurable)
    ((continuous_chi0.mul (by fun_prop)).intervalIntegrable _ _)
    (((continuous_id.mul continuous_chi0).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u hu w _ => by
      rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hu
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_nonneg (chi0_nonneg u)]
      have hu1 : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h1 : |u| * chi0 u ≤ 1 := mul_le_one₀ hu1 (chi0_nonneg u) (chi0_le_one u)
      exact mul_le_one₀ h1 (abs_nonneg _) (Real.abs_sin_le_one _))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun u _ w _ => by
      have hd1 : HasDerivAt (fun t : ℝ => t * u) u w := by
        have h := (hasDerivAt_id' w).mul_const u; rwa [one_mul] at h
      have hd2 := hd1.cos
      have hd3 := hd2.const_mul (chi0 u)
      have hv : chi0 u * (-Real.sin (w * u) * u) = -(u * chi0 u * Real.sin (w * u)) := by ring
      rwa [hv] at hd3)
  exact h.2

lemma chi0_derivs_at_endpoints :
    chi0 (-1 / 2) = 0 ∧ chi0 (1 / 2) = 0 ∧
    chi0₁ (-1 / 2) = 0 ∧ chi0₁ (1 / 2) = 0 ∧
    chi0₂ (-1 / 2) = 0 ∧ chi0₂ (1 / 2) = 0 := by
  have hr0 : ramp 0 = 0 := ramp_eq_zero_of_le le_rfl
  have hr10 : ramp₁ 0 = 0 := by simp [ramp₁]
  have hr14 : ramp₁ 4 = 0 := by simp [ramp₁]
  have hr20 : ramp₂ 0 = 0 := by simp [ramp₂]
  have hr24 : ramp₂ 4 = 0 := by simp [ramp₂]
  unfold chi0 chi0₁ chi0₂
  norm_num [hr0, hr10, hr14, hr20, hr24]

lemma abs_chi0_derivs_le (u : ℝ) :
    |chi0 u| ≤ 1 ∧ |chi0₁ u| ≤ 24 ∧ |chi0₂ u| ≤ 200000 ∧ |chi0₃ u| ≤ 10000000 := by
  have h0 : |chi0 u| ≤ 1 := by rw [abs_of_nonneg (chi0_nonneg u)]; exact chi0_le_one u
  have h1 : |chi0₁ u| ≤ 24 := by
    unfold chi0₁
    have e1 := abs_sub (4 * ramp₁ (4 * u + 2) * ramp (2 - 4 * u)) (4 * ramp (4 * u + 2) * ramp₁ (2 - 4 * u))
    have ha : |4 * ramp₁ (4 * u + 2) * ramp (2 - 4 * u)| ≤ 12 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (ramp_nonneg _)]
      have r1 := abs_ramp₁_le (4 * u + 2); have r0 := ramp_le_one (2 - 4 * u)
      nlinarith [abs_nonneg (ramp₁ (4 * u + 2)), ramp_nonneg (2 - 4 * u)]
    have hb : |4 * ramp (4 * u + 2) * ramp₁ (2 - 4 * u)| ≤ 12 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (ramp_nonneg _)]
      have r1 := abs_ramp₁_le (2 - 4 * u); have r0 := ramp_le_one (4 * u + 2)
      nlinarith [abs_nonneg (ramp₁ (2 - 4 * u)), ramp_nonneg (4 * u + 2)]
    linarith
  have h2 : |chi0₂ u| ≤ 200000 := by
    unfold chi0₂
    have e1 := abs_add_le (16 * ramp₂ (4 * u + 2) * ramp (2 - 4 * u) - 32 * ramp₁ (4 * u + 2) * ramp₁ (2 - 4 * u))
      (16 * ramp (4 * u + 2) * ramp₂ (2 - 4 * u))
    have e2 := abs_sub (16 * ramp₂ (4 * u + 2) * ramp (2 - 4 * u)) (32 * ramp₁ (4 * u + 2) * ramp₁ (2 - 4 * u))
    have ha : |16 * ramp₂ (4 * u + 2) * ramp (2 - 4 * u)| ≤ 96000 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_of_nonneg (ramp_nonneg _)]
      have r2 := abs_ramp₂_le (4 * u + 2); have r0 := ramp_le_one (2 - 4 * u)
      nlinarith [abs_nonneg (ramp₂ (4 * u + 2)), ramp_nonneg (2 - 4 * u)]
    have hb : |32 * ramp₁ (4 * u + 2) * ramp₁ (2 - 4 * u)| ≤ 288 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
      have r1 := abs_ramp₁_le (4 * u + 2); have r1' := abs_ramp₁_le (2 - 4 * u)
      nlinarith [abs_nonneg (ramp₁ (4 * u + 2)), abs_nonneg (ramp₁ (2 - 4 * u))]
    have hc : |16 * ramp (4 * u + 2) * ramp₂ (2 - 4 * u)| ≤ 96000 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_of_nonneg (ramp_nonneg _)]
      have r2 := abs_ramp₂_le (2 - 4 * u); have r0 := ramp_le_one (4 * u + 2)
      nlinarith [abs_nonneg (ramp₂ (2 - 4 * u)), ramp_nonneg (4 * u + 2)]
    linarith
  have h3 : |chi0₃ u| ≤ 10000000 := by
    unfold chi0₃
    have e1 := abs_sub (64 * ramp₃ (4 * u + 2) * ramp (2 - 4 * u) - 192 * ramp₂ (4 * u + 2) * ramp₁ (2 - 4 * u) +
      192 * ramp₁ (4 * u + 2) * ramp₂ (2 - 4 * u)) (64 * ramp (4 * u + 2) * ramp₃ (2 - 4 * u))
    have e2 := abs_add_le (64 * ramp₃ (4 * u + 2) * ramp (2 - 4 * u) - 192 * ramp₂ (4 * u + 2) * ramp₁ (2 - 4 * u))
      (192 * ramp₁ (4 * u + 2) * ramp₂ (2 - 4 * u))
    have e3 := abs_sub (64 * ramp₃ (4 * u + 2) * ramp (2 - 4 * u)) (192 * ramp₂ (4 * u + 2) * ramp₁ (2 - 4 * u))
    have ha : |64 * ramp₃ (4 * u + 2) * ramp (2 - 4 * u)| ≤ 1280000 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64), abs_of_nonneg (ramp_nonneg _)]
      have r3 := abs_ramp₃_le (4 * u + 2); have r0 := ramp_le_one (2 - 4 * u)
      nlinarith [abs_nonneg (ramp₃ (4 * u + 2)), ramp_nonneg (2 - 4 * u)]
    have hb : |192 * ramp₂ (4 * u + 2) * ramp₁ (2 - 4 * u)| ≤ 3456000 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 192)]
      have r2 := abs_ramp₂_le (4 * u + 2); have r1 := abs_ramp₁_le (2 - 4 * u)
      nlinarith [abs_nonneg (ramp₂ (4 * u + 2)), abs_nonneg (ramp₁ (2 - 4 * u))]
    have hc : |192 * ramp₁ (4 * u + 2) * ramp₂ (2 - 4 * u)| ≤ 3456000 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 192)]
      have r1 := abs_ramp₁_le (4 * u + 2); have r2 := abs_ramp₂_le (2 - 4 * u)
      nlinarith [abs_nonneg (ramp₁ (4 * u + 2)), abs_nonneg (ramp₂ (2 - 4 * u))]
    have hd : |64 * ramp (4 * u + 2) * ramp₃ (2 - 4 * u)| ≤ 1280000 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64), abs_of_nonneg (ramp_nonneg _)]
      have r3 := abs_ramp₃_le (2 - 4 * u); have r0 := ramp_le_one (4 * u + 2)
      nlinarith [abs_nonneg (ramp₃ (2 - 4 * u)), ramp_nonneg (4 * u + 2)]
    linarith
  exact ⟨h0, h1, h2, h3⟩

lemma abs_hatChi0_le (v : ℝ) : |hatChi0 v| ≤ 20000000 / (1 + |v| ^ 3) := by
  have he := chi0_derivs_at_endpoints
  have hbd := fourier_decay_of_deriv3 (a := -1 / 2) (b := 1 / 2) (M₀ := 1) (M₃ := 10000000)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u hu => by
      have hge : 1 / 2 ≤ |u| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hu
        rcases hu with h1 | h2
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl (by linarith))
      exact chi0_eq_zero_of_abs_ge hge)
    hasDerivAt_chi0 hasDerivAt_chi0₁ hasDerivAt_chi0₂ continuous_chi0₃
    he.1 he.2.1 he.2.2.1 he.2.2.2.1 he.2.2.2.2.1 he.2.2.2.2.2
    (fun u _ => (abs_chi0_derivs_le u).1) (fun u _ => (abs_chi0_derivs_le u).2.2.2) v
  refine (Complex.abs_re_le_norm _).trans (hbd.trans_eq ?_)
  norm_num

lemma abs_hatChi0'_le (v : ℝ) : |hatChi0' v| ≤ 30000000 / (1 + |v| ^ 3) := by
  have he := chi0_derivs_at_endpoints
  let f : ℝ → ℝ := fun u => u * chi0 u
  let f₁ : ℝ → ℝ := fun u => chi0 u + u * chi0₁ u
  let f₂ : ℝ → ℝ := fun u => 2 * chi0₁ u + u * chi0₂ u
  let f₃ : ℝ → ℝ := fun u => 3 * chi0₂ u + u * chi0₃ u
  have hd1 : ∀ u, HasDerivAt f (f₁ u) u := fun u => by
    have h := (hasDerivAt_id' u).mul (hasDerivAt_chi0 u)
    have hv : 1 * chi0 u + u * chi0₁ u = f₁ u := by dsimp [f₁]; ring
    rwa [hv] at h
  have hd2 : ∀ u, HasDerivAt f₁ (f₂ u) u := fun u => by
    have h := (hasDerivAt_chi0 u).add ((hasDerivAt_id' u).mul (hasDerivAt_chi0₁ u))
    have hv : chi0₁ u + (1 * chi0₁ u + u * chi0₂ u) = f₂ u := by dsimp [f₂]; ring
    rwa [hv] at h
  have hd3 : ∀ u, HasDerivAt f₂ (f₃ u) u := fun u => by
    have h := ((hasDerivAt_chi0₁ u).const_mul 2).add ((hasDerivAt_id' u).mul (hasDerivAt_chi0₂ u))
    have hv : 2 * chi0₂ u + (1 * chi0₂ u + u * chi0₃ u) = f₃ u := by dsimp [f₃]; ring
    rwa [hv] at h
  have hc3 : Continuous f₃ := (continuous_const.mul continuous_chi0₂).add (continuous_id.mul continuous_chi0₃)
  have hbd := fourier_decay_of_deriv3 (a := -1 / 2) (b := 1 / 2) (M₀ := 1) (M₃ := 15000000)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u hu => by
      have hge : 1 / 2 ≤ |u| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hu
        rcases hu with h1 | h2
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl (by linarith))
      simp [f, chi0_eq_zero_of_abs_ge hge])
    hd1 hd2 hd3 hc3
    (by dsimp [f]; rw [he.1, mul_zero]) (by dsimp [f]; rw [he.2.1, mul_zero])
    (by dsimp [f₁]; rw [he.1, he.2.2.1]; ring) (by dsimp [f₁]; rw [he.2.1, he.2.2.2.1]; ring)
    (by dsimp [f₂]; rw [he.2.2.1, he.2.2.2.2.1]; ring) (by dsimp [f₂]; rw [he.2.2.2.1, he.2.2.2.2.2]; ring)
    (fun u hu => by
      have hu1 : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      dsimp [f]; rw [abs_mul]
      exact mul_le_one₀ hu1 (abs_nonneg _) (abs_chi0_derivs_le u).1)
    (fun u hu => by
      have hu1 : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hd := abs_chi0_derivs_le u
      dsimp [f₃]
      have e1 := abs_add_le (3 * chi0₂ u) (u * chi0₃ u)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at e1
      nlinarith [abs_nonneg u, abs_nonneg (chi0₃ u)]) v
  have hre : |hatChi0' v| ≤ ‖∫ u : ℝ, (f u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))‖ := by
    unfold hatChi0'
    have hmul : (∫ u : ℝ, ((f u : ℝ) : ℂ) * Complex.I * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) =
        Complex.I * ∫ u : ℝ, (f u : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [show (fun u : ℝ => ((u * chi0 u : ℝ) : ℂ) * Complex.I * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) =
      (fun u : ℝ => ((f u : ℝ) : ℂ) * Complex.I * Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))) from rfl,
      hmul, norm_mul, Complex.norm_I, one_mul]
  exact hre.trans (hbd.trans_eq (by norm_num))

lemma hatChi0_integral_eq_two_pi : (∫ v : ℝ, hatChi0 v) = 2 * Real.pi := by
  let f : ℝ → ℂ := fun u => (chi0 u : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp continuous_chi0
  have hf_int : Integrable f := by
    refine hf_cont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1 / 2) (b := 1 / 2)) fun u hu => ?_
    by_contra hnot
    have hge : 1 / 2 ≤ |u| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · exact le_abs.mpr (Or.inr (by linarith))
      · exact le_abs.mpr (Or.inl (by linarith))
    exact hu (by simp [f, chi0_eq_zero_of_abs_ge hge])
  have hFf_eq : ∀ ξ : ℝ, 𝓕 f ξ = (hatChi0 (2 * Real.pi * ξ) : ℂ) := fun ξ => by
    rw [Real.fourier_eq']
    have heq : (∫ u : ℝ, Complex.exp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * Complex.I) • (chi0 u : ℂ)) =
        ∫ u : ℝ, (chi0 u : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * (u : ℂ)) := by
      rw [← MeasureTheory.integral_neg_eq_self
        (fun u : ℝ => (chi0 u : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * (u : ℂ))) volume]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [chi0_even u, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
      congr 2; push_cast; ring
    change (∫ u : ℝ, Complex.exp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * Complex.I) • (chi0 u : ℂ)) = _
    rw [heq]
    exact hatReal_even_eq_complex chi0_even (by
      refine continuous_chi0.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1 / 2) (b := 1 / 2)) fun u hu => ?_
      by_contra hnot
      have hge : 1 / 2 ≤ |u| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl (by linarith))
      exact hu (chi0_eq_zero_of_abs_ge hge)) (2 * Real.pi * ξ)
  have hint_hatChi0 : Integrable hatChi0 := by
    have hcont : Continuous hatChi0 := continuous_iff_continuousAt.mpr fun v => (hasDerivAt_hatChi0 v).continuousAt
    refine (integrable_inv_one_add_sq.const_mul (40000000 : ℝ)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_hatChi0_le v).trans ?_
    have hdom : (1 + v ^ 2) ≤ 2 * (1 + |v| ^ 3) := by
      by_cases hv : |v| ≤ 1
      · have : v ^ 2 ≤ 1 := by nlinarith [abs_le.mp hv]
        nlinarith [pow_nonneg (abs_nonneg v) 3]
      · push_neg at hv
        have hsq : v ^ 2 ≤ |v| ^ 3 := by
          rw [← sq_abs v, pow_succ]
          exact le_mul_of_one_le_right (sq_nonneg _) hv.le
        have h1 : 1 ≤ |v| ^ 3 := one_le_pow₀ hv.le
        linarith
    rw [div_le_iff₀ (by positivity)]
    have h1 := inv_anti₀ (by positivity : (0 : ℝ) < 1 + v ^ 2) hdom
    have hpos : (0 : ℝ) < 1 + |v| ^ 3 := by positivity
    calc (20000000 : ℝ) = 40000000 * (2 * (1 + |v| ^ 3))⁻¹ * (1 + |v| ^ 3) := by field_simp [hpos.ne']; ring
      _ ≤ 40000000 * (1 + v ^ 2)⁻¹ * (1 + |v| ^ 3) := by
          gcongr
  have hFf_int : Integrable (𝓕 f) := by
    rw [show 𝓕 f = fun ξ => (hatChi0 (2 * Real.pi * ξ) : ℂ) from funext hFf_eq]
    exact (hint_hatChi0.comp_mul_left' (by positivity : (2 * Real.pi : ℝ) ≠ 0)).ofReal
  have hinv := congr_fun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) 0
  rw [Real.fourierInv_eq'] at hinv
  simp only [RCLike.inner_apply, conj_trivial, mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_smul, f,
    chi0_eq_one_of_abs_le (by norm_num : |(0 : ℝ)| ≤ 1 / 4), Complex.ofReal_one] at hinv
  have hFf_int_eq : (∫ ξ : ℝ, 𝓕 f ξ) = ((∫ ξ : ℝ, hatChi0 (2 * Real.pi * ξ) : ℝ) : ℂ) := by
    have hof : ((∫ ξ : ℝ, hatChi0 (2 * Real.pi * ξ) : ℝ) : ℂ) =
        ∫ ξ : ℝ, (hatChi0 (2 * Real.pi * ξ) : ℂ) := (integral_ofReal (𝕜 := ℂ)).symm
    rw [hof]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => hFf_eq ξ)
  rw [hFf_int_eq] at hinv
  have hreal : (∫ ξ : ℝ, hatChi0 (2 * Real.pi * ξ)) = 1 := Complex.ofReal_injective hinv
  have hchg := Measure.integral_comp_mul_left hatChi0 (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)), smul_eq_mul, hreal] at hchg
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [h2pi] at hchg ⊢
  linarith

/-! ## Bounds for `(kernG L₀ u - kernG L₀ 0) * chi0 u` and `Gp` Laplace decay -/

def G0Diff (L₀ u : ℝ) : ℝ := (kernG L₀ u - kernG L₀ 0) * chi0 u

lemma abs_hatReal_G0Diff_le {L₀ : ℝ} (hL : 4 ≤ L₀) (v : ℝ) :
    |hatReal (G0Diff L₀) v| ≤ 100000000 / (L₀ * (1 + |v| ^ 3)) := by
  have hLpos : 0 < L₀ := by linarith
  have he := chi0_derivs_at_endpoints
  let g : ℝ → ℝ := fun u => kernG L₀ u - kernG L₀ 0
  let f : ℝ → ℝ := fun u => g u * chi0 u
  let f₁ : ℝ → ℝ := fun u => kernG₁ L₀ u * chi0 u + g u * chi0₁ u
  let f₂ : ℝ → ℝ := fun u => kernG₂ L₀ u * chi0 u + 2 * kernG₁ L₀ u * chi0₁ u + g u * chi0₂ u
  let f₃ : ℝ → ℝ := fun u => kernG₃ L₀ u * chi0 u + 3 * kernG₂ L₀ u * chi0₁ u +
    3 * kernG₁ L₀ u * chi0₂ u + g u * chi0₃ u
  have hdg : ∀ u, HasDerivAt g (kernG₁ L₀ u) u := fun u => (hasDerivAt_kernG hLpos.le u).sub_const _
  have hd1 : ∀ u, HasDerivAt f (f₁ u) u := fun u => (hdg u).mul (hasDerivAt_chi0 u)
  have hd2 : ∀ u, HasDerivAt f₁ (f₂ u) u := fun u => by
    convert ((hasDerivAt_kernG₁ hLpos.le u).mul (hasDerivAt_chi0 u)).add
      ((hdg u).mul (hasDerivAt_chi0₁ u)) using 1
    dsimp [f₂]; ring
  have hd3 : ∀ u, HasDerivAt f₂ (f₃ u) u := fun u => by
    convert (((hasDerivAt_kernG₂ hLpos.le u).mul (hasDerivAt_chi0 u)).add
      (((hasDerivAt_kernG₁ hLpos.le u).const_mul 2).mul (hasDerivAt_chi0₁ u))).add
      ((hdg u).mul (hasDerivAt_chi0₂ u)) using 1
    dsimp [f₃]; ring
  have hc3 : Continuous f₃ := by
    dsimp [f₃, g]
    exact ((((continuous_kernG₃ L₀).mul continuous_chi0).add
      ((continuous_const.mul (continuous_kernG₂ hLpos.le)).mul continuous_chi0₁)).add
      ((continuous_const.mul (continuous_kernG₁ hLpos.le)).mul continuous_chi0₂)).add
      (((continuous_kernG hLpos.le).sub continuous_const).mul continuous_chi0₃)
  have hg_bd : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2), |g u| ≤ 3 / L₀ := fun u hu => by
    have hu1 : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
    have h0 := kernG_zero_bounds hL
    have hlo := kernG_ge_linear hL (u := u) (by linarith)
    have hhi := kernG_le_triangle hLpos u
    have hhi1 : kernG L₀ u ≤ 1 := hhi.trans (max_le zero_le_one (by have hdiv : 0 ≤ |u| / L₀ := div_nonneg (abs_nonneg u) hLpos.le; linarith))
    dsimp [g]
    rw [abs_le]
    have hdiv : (2 + |u|) / L₀ ≤ 3 / L₀ := div_le_div_of_nonneg_right (by linarith) hLpos.le
    have h23 : 2 / L₀ ≤ 3 / L₀ := div_le_div_of_nonneg_right (by norm_num) hLpos.le
    constructor <;> linarith
  have hbd := fourier_decay_of_deriv3 (a := -1 / 2) (b := 1 / 2)
    (M₀ := 3 / L₀) (M₃ := 50000000 / L₀)
    (by norm_num) (by positivity) (by positivity)
    (fun u hu => by
      have hge : 1 / 2 ≤ |u| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hu
        rcases hu with h1 | h2
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl (by linarith))
      simp [f, chi0_eq_zero_of_abs_ge hge])
    hd1 hd2 hd3 hc3
    (by dsimp [f]; rw [he.1, mul_zero]) (by dsimp [f]; rw [he.2.1, mul_zero])
    (by dsimp [f₁]; rw [he.1, he.2.2.1]; ring) (by dsimp [f₁]; rw [he.2.1, he.2.2.2.1]; ring)
    (by dsimp [f₂]; rw [he.1, he.2.2.1, he.2.2.2.2.1]; ring) (by dsimp [f₂]; rw [he.2.1, he.2.2.2.1, he.2.2.2.2.2]; ring)
    (fun u hu => by
      dsimp [f]; rw [abs_mul]
      exact (mul_le_mul (hg_bd u hu) (abs_chi0_derivs_le u).1 (abs_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl))
    (fun u hu => by
      have h0 := abs_chi0_derivs_le u
      have hk1 := abs_kernG₁_le hL u
      have hk2 := abs_kernG₂_le hL u
      have hk3 := abs_kernG₃_le hL u
      have hgu := hg_bd u hu
      dsimp [f₃]
      have e1 := abs_add_le (kernG₃ L₀ u * chi0 u + 3 * kernG₂ L₀ u * chi0₁ u + 3 * kernG₁ L₀ u * chi0₂ u) (g u * chi0₃ u)
      have e2 := abs_add_le (kernG₃ L₀ u * chi0 u + 3 * kernG₂ L₀ u * chi0₁ u) (3 * kernG₁ L₀ u * chi0₂ u)
      have e3 := abs_add_le (kernG₃ L₀ u * chi0 u) (3 * kernG₂ L₀ u * chi0₁ u)
      have ha : |kernG₃ L₀ u * chi0 u| ≤ 300000 / L₀ := by
        rw [abs_mul]; exact (mul_le_mul hk3 h0.1 (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
      have hb : |3 * kernG₂ L₀ u * chi0₁ u| ≤ 1800000 / L₀ := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have h1 : 3 * |kernG₂ L₀ u| ≤ 75000 / L₀ := by calc 3 * |kernG₂ L₀ u| ≤ 3 * (25000 / L₀) := by linarith
          _ = 75000 / L₀ := by ring
        exact (mul_le_mul h1 h0.2.1 (abs_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl)
      have hc : |3 * kernG₁ L₀ u * chi0₂ u| ≤ 7200000 / L₀ := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have h1 : 3 * |kernG₁ L₀ u| ≤ 36 / L₀ := by calc 3 * |kernG₁ L₀ u| ≤ 3 * (12 / L₀) := by linarith
          _ = 36 / L₀ := by ring
        exact (mul_le_mul h1 h0.2.2.1 (abs_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl)
      have hd' : |g u * chi0₃ u| ≤ 30000000 / L₀ := by
        rw [abs_mul]
        exact (mul_le_mul hgu h0.2.2.2 (abs_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl)
      have htot : (300000 : ℝ) / L₀ + 1800000 / L₀ + 7200000 / L₀ + 30000000 / L₀ ≤ 50000000 / L₀ := by
        rw [← add_div, ← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) hLpos.le
      linarith) v
  have hmax : max (3 / L₀) (50000000 / L₀) = 50000000 / L₀ :=
    max_eq_right (div_le_div_of_nonneg_right (by norm_num) hLpos.le)
  rw [hmax] at hbd
  refine (Complex.abs_re_le_norm _).trans (hbd.trans_eq ?_)
  field_simp [hLpos.ne']
  ring

/-! ## Derivatives and cubic Laplace decay for `Gp` twists -/

def Gp₁ (L₀ u : ℝ) : ℝ := if 0 < u then kernG₁ L₀ u * (1 - chi0 u) - kernG L₀ u * chi0₁ u else 0

def Gp₂ (L₀ u : ℝ) : ℝ :=
  if 0 < u then kernG₂ L₀ u * (1 - chi0 u) - 2 * kernG₁ L₀ u * chi0₁ u - kernG L₀ u * chi0₂ u else 0

def Gp₃ (L₀ u : ℝ) : ℝ :=
  if 0 < u then kernG₃ L₀ u * (1 - chi0 u) - 3 * kernG₂ L₀ u * chi0₁ u -
    3 * kernG₁ L₀ u * chi0₂ u - kernG L₀ u * chi0₃ u else 0

lemma chi0_derivs_zero_on_Ioo {u : ℝ} (hu : |u| < 1 / 4) :
    chi0 u = 1 ∧ chi0₁ u = 0 ∧ chi0₂ u = 0 ∧ chi0₃ u = 0 := by
  have h := abs_lt.mp hu
  have h1 : 1 < 4 * u + 2 := by linarith
  have h2 : 1 < 2 - 4 * u := by linarith
  have hr1a : ramp₁ (4 * u + 2) = 0 := by simp [ramp₁, not_lt.mpr h1.le]
  have hr1b : ramp₁ (2 - 4 * u) = 0 := by simp [ramp₁, not_lt.mpr h2.le]
  have hr2a : ramp₂ (4 * u + 2) = 0 := by simp [ramp₂, not_lt.mpr h1.le]
  have hr2b : ramp₂ (2 - 4 * u) = 0 := by simp [ramp₂, not_lt.mpr h2.le]
  have hr3a : ramp₃ (4 * u + 2) = 0 := by simp [ramp₃, not_lt.mpr h1.le]
  have hr3b : ramp₃ (2 - 4 * u) = 0 := by simp [ramp₃, not_lt.mpr h2.le]
  refine ⟨chi0_eq_one_of_abs_le hu.le, ?_, ?_, ?_⟩
  · simp [chi0₁, hr1a, hr1b]
  · simp [chi0₂, hr1a, hr1b, hr2a, hr2b]
  · simp [chi0₃, hr1a, hr1b, hr2a, hr2b, hr3a, hr3b]

lemma hasDerivAt_Gp_piecewise {L₀ : ℝ} (hL : 4 ≤ L₀) (u : ℝ) :
    HasDerivAt (Gp L₀) (Gp₁ L₀ u) u ∧
    HasDerivAt (Gp₁ L₀) (Gp₂ L₀ u) u ∧
    HasDerivAt (Gp₂ L₀) (Gp₃ L₀ u) u ∧
    Continuous (Gp₃ L₀) := by
  have hLpos : 0 < L₀ := by linarith
  have hGp_zero : ∀ x < 1 / 4, Gp L₀ x = 0 := fun x hx => Gp_eq_zero_of_le hx.le
  have hGp1_zero : ∀ x < 1 / 4, Gp₁ L₀ x = 0 := fun x hx => by
    unfold Gp₁; split_ifs with h
    · have hc := chi0_derivs_zero_on_Ioo (by rw [abs_of_pos h]; exact hx)
      simp [hc.1, hc.2.1]
    · rfl
  have hGp2_zero : ∀ x < 1 / 4, Gp₂ L₀ x = 0 := fun x hx => by
    unfold Gp₂; split_ifs with h
    · have hc := chi0_derivs_zero_on_Ioo (by rw [abs_of_pos h]; exact hx)
      simp [hc.1, hc.2.1, hc.2.2.1]
    · rfl
  have hGp3_zero : ∀ x < 1 / 4, Gp₃ L₀ x = 0 := fun x hx => by
    unfold Gp₃; split_ifs with h
    · have hc := chi0_derivs_zero_on_Ioo (by rw [abs_of_pos h]; exact hx)
      simp [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
    · rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hu : u < 1 / 4
    · rw [hGp1_zero u hu]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hu) fun x hx => hGp_zero x hx)
    · have hupos : 0 < u := by linarith
      have hd : HasDerivAt (fun x => kernG L₀ x * (1 - chi0 x))
          (kernG₁ L₀ u * (1 - chi0 u) - kernG L₀ u * chi0₁ u) u := by
        convert (hasDerivAt_kernG hLpos.le u).mul ((hasDerivAt_chi0 u).const_sub 1) using 1; ring
      rw [Gp₁, if_pos hupos]
      exact hd.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hupos) fun x hx => by simp [Gp, mem_Ioi.mp hx])
  · by_cases hu : u < 1 / 4
    · rw [hGp2_zero u hu]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hu) fun x hx => hGp1_zero x hx)
    · have hupos : 0 < u := by linarith
      have hd : HasDerivAt (fun x => kernG₁ L₀ x * (1 - chi0 x) - kernG L₀ x * chi0₁ x)
          (kernG₂ L₀ u * (1 - chi0 u) - 2 * kernG₁ L₀ u * chi0₁ u - kernG L₀ u * chi0₂ u) u := by
        convert ((hasDerivAt_kernG₁ hLpos.le u).mul ((hasDerivAt_chi0 u).const_sub 1)).sub
          ((hasDerivAt_kernG hLpos.le u).mul (hasDerivAt_chi0₁ u)) using 1; ring
      rw [Gp₂, if_pos hupos]
      exact hd.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hupos) fun x hx => by simp [Gp₁, mem_Ioi.mp hx])
  · by_cases hu : u < 1 / 4
    · rw [hGp3_zero u hu]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hu) fun x hx => hGp2_zero x hx)
    · have hupos : 0 < u := by linarith
      have hd : HasDerivAt (fun x => kernG₂ L₀ x * (1 - chi0 x) - 2 * kernG₁ L₀ x * chi0₁ x - kernG L₀ x * chi0₂ x)
          (kernG₃ L₀ u * (1 - chi0 u) - 3 * kernG₂ L₀ u * chi0₁ u - 3 * kernG₁ L₀ u * chi0₂ u - kernG L₀ u * chi0₃ u) u := by
        convert (((hasDerivAt_kernG₂ hLpos.le u).mul ((hasDerivAt_chi0 u).const_sub 1)).sub
          (((hasDerivAt_kernG₁ hLpos.le u).const_mul 2).mul (hasDerivAt_chi0₁ u))).sub
          ((hasDerivAt_kernG hLpos.le u).mul (hasDerivAt_chi0₂ u)) using 1; ring
      rw [Gp₃, if_pos hupos]
      exact hd.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hupos) fun x hx => by simp [Gp₂, mem_Ioi.mp hx])
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x < 1 / 4
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy => (hGp3_zero y hy).symm)
    · have hxpos : 0 < x := by linarith
      have hc : Continuous (fun y => kernG₃ L₀ y * (1 - chi0 y) - 3 * kernG₂ L₀ y * chi0₁ y -
          3 * kernG₁ L₀ y * chi0₂ y - kernG L₀ y * chi0₃ y) :=
        ((((continuous_kernG₃ L₀).mul (continuous_const.sub continuous_chi0)).sub
          ((continuous_const.mul (continuous_kernG₂ hLpos.le)).mul continuous_chi0₁)).sub
          ((continuous_const.mul (continuous_kernG₁ hLpos.le)).mul continuous_chi0₂)).sub
          ((continuous_kernG hLpos.le).mul continuous_chi0₃)
      exact hc.continuousAt.congr
        (Filter.eventually_of_mem (Ioi_mem_nhds hxpos) fun y hy => by simp [Gp₃, mem_Ioi.mp hy])

lemma Gp_endpoints_zero {L₀ : ℝ} (hL : 4 ≤ L₀) :
    Gp L₀ (1 / 4) = 0 ∧ Gp L₀ L₀ = 0 ∧
    Gp₁ L₀ (1 / 4) = 0 ∧ Gp₁ L₀ L₀ = 0 ∧
    Gp₂ L₀ (1 / 4) = 0 ∧ Gp₂ L₀ L₀ = 0 := by
  have hLpos : 0 < L₀ := by linarith
  have h01 : Gp L₀ (1 / 4) = 0 := Gp_eq_zero_of_le le_rfl
  have h02 : Gp L₀ L₀ = 0 := Gp_eq_zero_of_ge hLpos.le le_rfl
  have h1a : Gp₁ L₀ (1 / 4) = 0 := by
    have hL0 : HasDerivWithinAt (Gp L₀) 0 (Iic (1 / 4)) (1 / 4) :=
      (hasDerivWithinAt_const (1 / 4) (Iic (1 / 4)) (0 : ℝ)).congr
        (fun y hy => Gp_eq_zero_of_le hy) h01
    have h1 := ((hasDerivAt_Gp_piecewise hL (1 / 4)).1.hasDerivWithinAt (s := Iic (1 / 4))).derivWithin
      (uniqueDiffWithinAt_Iic (1 / 4))
    have h2 := hL0.derivWithin (uniqueDiffWithinAt_Iic (1 / 4))
    linarith
  have h1b : Gp₁ L₀ L₀ = 0 := by
    have hR0 : HasDerivWithinAt (Gp L₀) 0 (Ici L₀) L₀ :=
      (hasDerivWithinAt_const L₀ (Ici L₀) (0 : ℝ)).congr
        (fun y hy => Gp_eq_zero_of_ge hLpos.le hy) h02
    have h1 := ((hasDerivAt_Gp_piecewise hL L₀).1.hasDerivWithinAt (s := Ici L₀)).derivWithin
      (uniqueDiffWithinAt_Ici L₀)
    have h2 := hR0.derivWithin (uniqueDiffWithinAt_Ici L₀)
    linarith
  have h1_le : ∀ x ≤ 1 / 4, Gp₁ L₀ x = 0 := fun x hx => by
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact h1a
    · unfold Gp₁; split_ifs with h
      · have hc := chi0_derivs_zero_on_Ioo (by rw [abs_of_pos h]; exact hlt)
        simp [hc.1, hc.2.1]
      · rfl
  have h1_ge : ∀ x ≥ L₀, Gp₁ L₀ x = 0 := fun x hx => by
    rcases eq_or_lt_of_le hx with rfl | hgt
    · exact h1b
    · exact ((hasDerivAt_Gp_piecewise hL x).1).unique
        ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy => Gp_eq_zero_of_ge hLpos.le hy.le))
  have h2a : Gp₂ L₀ (1 / 4) = 0 := by
    have hL0 : HasDerivWithinAt (Gp₁ L₀) 0 (Iic (1 / 4)) (1 / 4) :=
      (hasDerivWithinAt_const (1 / 4) (Iic (1 / 4)) (0 : ℝ)).congr h1_le h1a
    have h1 := ((hasDerivAt_Gp_piecewise hL (1 / 4)).2.1.hasDerivWithinAt (s := Iic (1 / 4))).derivWithin
      (uniqueDiffWithinAt_Iic (1 / 4))
    have h2 := hL0.derivWithin (uniqueDiffWithinAt_Iic (1 / 4))
    linarith
  have h2b : Gp₂ L₀ L₀ = 0 := by
    have hR0 : HasDerivWithinAt (Gp₁ L₀) 0 (Ici L₀) L₀ :=
      (hasDerivWithinAt_const L₀ (Ici L₀) (0 : ℝ)).congr h1_ge h1b
    have h1 := ((hasDerivAt_Gp_piecewise hL L₀).2.1.hasDerivWithinAt (s := Ici L₀)).derivWithin
      (uniqueDiffWithinAt_Ici L₀)
    have h2 := hR0.derivWithin (uniqueDiffWithinAt_Ici L₀)
    linarith
  exact ⟨h01, h02, h1a, h1b, h2a, h2b⟩

lemma hasLaplaceCubicDecay_mul_Gp {L₀ : ℝ} (hL : 4 ≤ L₀)
    {φ φ₁ φ₂ φ₃ : ℝ → ℝ}
    (hd1 : ∀ u, HasDerivAt φ (φ₁ u) u) (hd2 : ∀ u, HasDerivAt φ₁ (φ₂ u) u)
    (hd3 : ∀ u, HasDerivAt φ₂ (φ₃ u) u) (hc3 : Continuous φ₃) :
    GoldbachR581.HasLaplaceCubicDecay (fun u => Gp L₀ u * φ u) (1 / 4) L₀ := by
  have hLpos : 0 < L₀ := by linarith
  have he := Gp_endpoints_zero hL
  let h : ℝ → ℝ := fun u => Gp L₀ u * φ u
  let h₁ : ℝ → ℝ := fun u => Gp₁ L₀ u * φ u + Gp L₀ u * φ₁ u
  let h₂ : ℝ → ℝ := fun u => Gp₂ L₀ u * φ u + 2 * Gp₁ L₀ u * φ₁ u + Gp L₀ u * φ₂ u
  let h₃ : ℝ → ℝ := fun u => Gp₃ L₀ u * φ u + 3 * Gp₂ L₀ u * φ₁ u +
    3 * Gp₁ L₀ u * φ₂ u + Gp L₀ u * φ₃ u
  have hgp := hasDerivAt_Gp_piecewise hL
  have hcφ0 : Continuous φ := continuous_iff_continuousAt.mpr fun u => (hd1 u).continuousAt
  have hcφ1 : Continuous φ₁ := continuous_iff_continuousAt.mpr fun u => (hd2 u).continuousAt
  have hcφ2 : Continuous φ₂ := continuous_iff_continuousAt.mpr fun u => (hd3 u).continuousAt
  have hcG0 : Continuous (Gp L₀) := continuous_iff_continuousAt.mpr fun u => (hgp u).1.continuousAt
  have hcG1 : Continuous (Gp₁ L₀) := continuous_iff_continuousAt.mpr fun u => (hgp u).2.1.continuousAt
  have hcG2 : Continuous (Gp₂ L₀) := continuous_iff_continuousAt.mpr fun u => (hgp u).2.2.1.continuousAt
  have hcG3 : Continuous (Gp₃ L₀) := (hgp 0).2.2.2
  refine hasLaplaceCubicDecay_of_deriv3 (h := h) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
    (by linarith : (1 / 4 : ℝ) ≤ L₀)
    (fun u hu => by
      rw [mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with h1 | h2
      · simp [h, Gp_eq_zero_of_le h1.le]
      · simp [h, Gp_eq_zero_of_ge hLpos.le h2.le])
    (fun u => (hgp u).1.mul (hd1 u))
    (fun u => by
      convert ((hgp u).2.1.mul (hd1 u)).add ((hgp u).1.mul (hd2 u)) using 1; dsimp [h₂]; ring)
    (fun u => by
      convert (((hgp u).2.2.1.mul (hd1 u)).add (((hgp u).2.1.const_mul 2).mul (hd2 u))).add
        ((hgp u).1.mul (hd3 u)) using 1; dsimp [h₃]; ring)
    ((((hcG3.mul hcφ0).add ((continuous_const.mul hcG2).mul hcφ1)).add
      ((continuous_const.mul hcG1).mul hcφ2)).add (hcG0.mul hc3))
    (by dsimp [h]; rw [he.1, zero_mul]) (by dsimp [h]; rw [he.2.1, zero_mul])
    (by dsimp [h₁]; rw [he.1, he.2.2.1]; ring) (by dsimp [h₁]; rw [he.2.1, he.2.2.2.1]; ring)
    (by dsimp [h₂]; rw [he.1, he.2.2.1, he.2.2.2.2.1]; ring) (by dsimp [h₂]; rw [he.2.1, he.2.2.2.1, he.2.2.2.2.2]; ring)

lemma norm_pole_Gp_le {L₀ t : ℝ} (hL : 4 ≤ L₀) (ht : 0 < t) :
    ‖∫ u in (1 / 4 : ℝ)..L₀, (Real.exp (u / 2) * Gp L₀ u : ℂ) *
        Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ)))‖ ≤
      60 * Real.exp (L₀ / 2) / t := by
  have hLpos : 0 < L₀ := by linarith
  have he := Gp_endpoints_zero hL
  let f : ℝ → ℝ := fun u => Real.exp (u / 2) * Gp L₀ u
  let f' : ℝ → ℝ := fun u => (1 / 2) * Real.exp (u / 2) * Gp L₀ u + Real.exp (u / 2) * Gp₁ L₀ u
  have hdf : ∀ u, HasDerivAt f (f' u) u := fun u => by
    have he1 : HasDerivAt (fun x : ℝ => Real.exp (x / 2)) (Real.exp (u / 2) * (1 / 2)) u :=
      ((hasDerivAt_id' u).div_const (2 : ℝ)).exp
    convert he1.mul (hasDerivAt_Gp_piecewise hL u).1 using 1
    dsimp [f']; ring
  have hcf' : Continuous f' := by
    have hcG0 : Continuous (Gp L₀) := continuous_iff_continuousAt.mpr fun u => (hasDerivAt_Gp_piecewise hL u).1.continuousAt
    have hcG1 : Continuous (Gp₁ L₀) := continuous_iff_continuousAt.mpr fun u => (hasDerivAt_Gp_piecewise hL u).2.1.continuousAt
    have hce : Continuous (fun u : ℝ => Real.exp (u / 2)) := by fun_prop
    exact ((continuous_const.mul hce).mul hcG0).add (hce.mul hcG1)
  have hz : -(Complex.I * (t : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'))
  have hibp := laplace_ibp_step (f := f) (f' := f') (a := 1 / 4) (b := L₀) (by linarith)
    (fun u _ => hdf u) hcf' (by dsimp [f]; rw [he.1, mul_zero]) (by dsimp [f]; rw [he.2.1, mul_zero]) hz
  have hrew : (∫ u in (1 / 4 : ℝ)..L₀, (Real.exp (u / 2) * Gp L₀ u : ℂ) *
      Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ)))) =
      ∫ u in (1 / 4 : ℝ)..L₀, (f u : ℂ) * Complex.exp ((-(Complex.I * (t : ℂ))) * (u : ℂ)) := by
    refine intervalIntegral.integral_congr fun u _ => by dsimp [f]; push_cast; congr 2; ring
  rw [hrew, hibp, norm_mul, norm_neg, norm_div, norm_one, norm_neg, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hint_bd : ‖∫ u in (1 / 4 : ℝ)..L₀, (f' u : ℂ) * Complex.exp ((-(Complex.I * (t : ℂ))) * (u : ℂ))‖ ≤
      60 * Real.exp (L₀ / 2) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (by linarith : (1 / 4 : ℝ) ≤ L₀)
      (f := fun u : ℝ => (f' u : ℂ) * Complex.exp ((-(Complex.I * (t : ℂ))) * (u : ℂ)))
    refine h1.trans ?_
    have hle : ∀ u ∈ Icc (1 / 4 : ℝ) L₀, ‖(f' u : ℂ) * Complex.exp ((-(Complex.I * (t : ℂ))) * (u : ℂ))‖ ≤
        Real.exp (u / 2) * (1 / 2 + 12 / L₀) + (if u ≤ 1 / 2 then 24 * Real.exp (1 / 4) else 0) := fun u hu => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hunit : ‖Complex.exp ((-(Complex.I * (t : ℂ))) * (u : ℂ))‖ = 1 := by
        rw [show (-(Complex.I * (t : ℂ))) * (u : ℂ) = ((-(t * u) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hunit, mul_one]
      have hupos : 0 < u := by linarith [hu.1]
      have hGp_le : |Gp L₀ u| ≤ 1 := by
        unfold Gp; rw [if_pos hupos, abs_mul]
        have hk0 := kernG_nonneg hLpos u
        have hk1 : kernG L₀ u ≤ 1 := (kernG_le_triangle hLpos u).trans
          (max_le zero_le_one (by have hdiv : 0 ≤ |u| / L₀ := div_nonneg (abs_nonneg u) hLpos.le; linarith))
        have hc0 : 0 ≤ 1 - chi0 u := by linarith [chi0_le_one u]
        have hc1 : 1 - chi0 u ≤ 1 := by linarith [chi0_nonneg u]
        rw [abs_of_nonneg hk0, abs_of_nonneg hc0]
        exact mul_le_one₀ hk1 hc0 hc1
      have hGp1_le : |Gp₁ L₀ u| ≤ 12 / L₀ + (if u ≤ 1 / 2 then 24 else 0) := by
        unfold Gp₁; rw [if_pos hupos]
        have e1 := abs_sub (kernG₁ L₀ u * (1 - chi0 u)) (kernG L₀ u * chi0₁ u)
        have ha : |kernG₁ L₀ u * (1 - chi0 u)| ≤ 12 / L₀ := by
          have hc0 : 0 ≤ 1 - chi0 u := sub_nonneg.mpr (chi0_le_one u)
          have hc1 : 1 - chi0 u ≤ 1 := by linarith [chi0_nonneg u]
          rw [abs_mul, abs_of_nonneg hc0]
          exact (mul_le_mul (abs_kernG₁_le hL u) hc1 hc0 (by positivity)).trans (by rw [mul_one])
        have hb : |kernG L₀ u * chi0₁ u| ≤ if u ≤ 1 / 2 then 24 else 0 := by
          split_ifs with hhalf
          · rw [abs_mul, abs_of_nonneg (kernG_nonneg hLpos u)]
            have hk1 : kernG L₀ u ≤ 1 := (kernG_le_triangle hLpos u).trans
              (max_le zero_le_one (by have hdiv : 0 ≤ |u| / L₀ := div_nonneg (abs_nonneg u) hLpos.le; linarith))
            exact (mul_le_mul hk1 (abs_chi0_derivs_le u).2.1 (abs_nonneg _) zero_le_one).trans (by norm_num)
          · push_neg at hhalf
            have hchi1 : chi0₁ u = 0 := by
              have ha1 : ramp₁ (4 * u + 2) = 0 := by simp [ramp₁, not_lt.mpr (by linarith : 1 ≤ 4 * u + 2)]
              have hb1 : ramp₁ (2 - 4 * u) = 0 := by simp [ramp₁, not_lt.mpr (by linarith : 2 - 4 * u ≤ 0)]
              simp [chi0₁, ha1, hb1]
            simp [hchi1]
        linarith
      dsimp [f']
      have ef := abs_add_le ((1 / 2) * Real.exp (u / 2) * Gp L₀ u) (Real.exp (u / 2) * Gp₁ L₀ u)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (Real.exp_pos (u / 2))] at ef
      have hterm1 : (1 / 2) * Real.exp (u / 2) * |Gp L₀ u| ≤ Real.exp (u / 2) * (1 / 2) := by
        nlinarith [Real.exp_pos (u / 2)]
      have hterm2 : Real.exp (u / 2) * |Gp₁ L₀ u| ≤
          Real.exp (u / 2) * (12 / L₀) + (if u ≤ 1 / 2 then 24 * Real.exp (1 / 4) else 0) := by
        have h1 := mul_le_mul_of_nonneg_left hGp1_le (Real.exp_pos (u / 2)).le
        refine h1.trans ?_
        split_ifs with hhalf
        · have hex : Real.exp (u / 2) ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr (by linarith)
          nlinarith [Real.exp_pos (u / 2)]
        · linarith
      linarith
    have hint_rhs : (∫ u in (1 / 4 : ℝ)..L₀,
        (Real.exp (u / 2) * (1 / 2 + 12 / L₀) + (if u ≤ 1 / 2 then 24 * Real.exp (1 / 4) else 0))) ≤
        60 * Real.exp (L₀ / 2) := by
      have hi1 : IntervalIntegrable (fun u : ℝ => Real.exp (u / 2) * (1 / 2 + 12 / L₀)) volume (1 / 4) L₀ :=
        ((by fun_prop : Continuous (fun u : ℝ => Real.exp (u / 2))).mul continuous_const).intervalIntegrable _ _
      have h2a_int : IntervalIntegrable (fun u : ℝ => if u ≤ 1 / 2 then (24 * Real.exp (1 / 4) : ℝ) else 0) volume (1 / 4) (1 / 2) := by
        refine (intervalIntegrable_const (c := (24 * Real.exp (1 / 4) : ℝ))).congr fun u hu => ?_
        rw [Set.uIoc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)] at hu
        exact (if_pos hu.2).symm
      have h2b_int : IntervalIntegrable (fun u : ℝ => if u ≤ 1 / 2 then (24 * Real.exp (1 / 4) : ℝ) else 0) volume (1 / 2) L₀ := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun u hu => ?_
        rw [Set.uIoc_of_le (by linarith : (1 / 2 : ℝ) ≤ L₀)] at hu
        exact (if_neg (not_le.mpr hu.1)).symm
      have hi2 : IntervalIntegrable (fun u : ℝ => if u ≤ 1 / 2 then (24 * Real.exp (1 / 4) : ℝ) else 0) volume (1 / 4) L₀ :=
        h2a_int.trans h2b_int
      rw [intervalIntegral.integral_add hi1 hi2]
      have hpart1 : (∫ u in (1 / 4 : ℝ)..L₀, Real.exp (u / 2) * (1 / 2 + 12 / L₀)) ≤
          7 * Real.exp (L₀ / 2) := by
        rw [intervalIntegral.integral_mul_const]
        have heval : ∫ u in (1 / 4 : ℝ)..L₀, Real.exp (u / 2) = 2 * Real.exp (L₀ / 2) - 2 * Real.exp (1 / 8) := by
          have hd : ∀ u ∈ uIcc (1 / 4 : ℝ) L₀, HasDerivAt (fun x : ℝ => 2 * Real.exp (x / 2)) (Real.exp (u / 2)) u := fun u _ => by
            have h1 := (((hasDerivAt_id' u).div_const (2 : ℝ)).exp).const_mul (2 : ℝ)
            have hv : (2 : ℝ) * (Real.exp (u / 2) * (1 / 2)) = Real.exp (u / 2) := by ring
            rwa [hv] at h1
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((by fun_prop : Continuous (fun u : ℝ => Real.exp (u / 2))).intervalIntegrable _ _)]
          norm_num
        rw [heval]
        have hcoef : 1 / 2 + 12 / L₀ ≤ 7 / 2 := by
          have : 12 / L₀ ≤ 3 := by rw [div_le_iff₀ hLpos]; linarith
          linarith
        have hle2 : 2 * Real.exp (L₀ / 2) - 2 * Real.exp (1 / 8) ≤ 2 * Real.exp (L₀ / 2) := by
          linarith [Real.exp_pos (1 / 8)]
        have hnn : 0 ≤ 2 * Real.exp (L₀ / 2) - 2 * Real.exp (1 / 8) := by
          have : Real.exp (1 / 8) ≤ Real.exp (L₀ / 2) := Real.exp_le_exp.mpr (by linarith)
          linarith
        nlinarith [Real.exp_pos (L₀ / 2)]
      have hpart2 : (∫ u in (1 / 4 : ℝ)..L₀, if u ≤ 1 / 2 then (24 * Real.exp (1 / 4) : ℝ) else 0) ≤
          6 * Real.exp (L₀ / 2) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals h2a_int h2b_int]
        have h2a : ∫ u in (1 / 4 : ℝ)..(1 / 2), (if u ≤ 1 / 2 then (24 * Real.exp (1 / 4) : ℝ) else 0) =
            6 * Real.exp (1 / 4) := by
          have hc : ∀ u ∈ uIcc (1 / 4 : ℝ) (1 / 2),
              (if u ≤ 1 / 2 then (24 * Real.exp (1 / 4) : ℝ) else 0) = 24 * Real.exp (1 / 4) := fun u hu => by
            rw [Set.uIcc_of_le (by norm_num)] at hu
            exact if_pos hu.2
          rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const, smul_eq_mul]
          ring
        have h2b : ∫ u in (1 / 2 : ℝ)..L₀, (if u ≤ 1 / 2 then (24 * Real.exp (1 / 4) : ℝ) else 0) = 0 := by
          rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
          refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu => if_neg (not_le.mpr hu.1)
        rw [h2a, h2b, add_zero]
        have hex : Real.exp (1 / 4) ≤ Real.exp (L₀ / 2) := Real.exp_le_exp.mpr (by linarith)
        linarith
      linarith [Real.exp_pos (L₀ / 2)]
    have hi_lhs : IntervalIntegrable (fun u : ℝ =>
        ‖(f' u : ℂ) * Complex.exp ((-(Complex.I * (t : ℂ))) * (u : ℂ))‖) volume (1 / 4) L₀ :=
      ((Complex.continuous_ofReal.comp hcf').mul (by fun_prop)).norm.intervalIntegrable _ _
    have hi_rhs1 : IntervalIntegrable (fun u : ℝ =>
        Real.exp (u / 2) * (1 / 2 + 12 / L₀) + (if u ≤ 1 / 2 then (24 * Real.exp (1 / 4) : ℝ) else 0)) volume (1 / 4) L₀ := by
      have hi1 : IntervalIntegrable (fun u : ℝ => Real.exp (u / 2) * (1 / 2 + 12 / L₀)) volume (1 / 4) L₀ :=
        ((by fun_prop : Continuous (fun u : ℝ => Real.exp (u / 2))).mul continuous_const).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun u : ℝ => if u ≤ 1 / 2 then (24 * Real.exp (1 / 4) : ℝ) else 0) volume (1 / 4) L₀ := by
        have h2a : IntervalIntegrable (fun u : ℝ => if u ≤ 1 / 2 then (24 * Real.exp (1 / 4) : ℝ) else 0) volume (1 / 4) (1 / 2) := by
          refine (intervalIntegrable_const (c := (24 * Real.exp (1 / 4) : ℝ))).congr fun u hu => ?_
          rw [Set.uIoc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)] at hu
          exact (if_pos hu.2).symm
        have h2b : IntervalIntegrable (fun u : ℝ => if u ≤ 1 / 2 then (24 * Real.exp (1 / 4) : ℝ) else 0) volume (1 / 2) L₀ := by
          refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun u hu => ?_
          rw [Set.uIoc_of_le (by linarith : (1 / 2 : ℝ) ≤ L₀)] at hu
          exact (if_neg (not_le.mpr hu.1)).symm
        exact h2a.trans h2b
      exact hi1.add hi2
    exact (intervalIntegral.integral_mono_on (by linarith) hi_lhs hi_rhs1 hle).trans hint_rhs
  calc (1 / t) * ‖∫ u in (1 / 4 : ℝ)..L₀, (f' u : ℂ) * Complex.exp ((-(Complex.I * (t : ℂ))) * (u : ℂ))‖
      ≤ (1 / t) * (60 * Real.exp (L₀ / 2)) := mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = 60 * Real.exp (L₀ / 2) / t := by ring

end Conrey1989

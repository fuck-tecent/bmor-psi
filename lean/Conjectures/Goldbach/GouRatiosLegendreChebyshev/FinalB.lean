import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.FinalDefs
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.Explicit
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.FinalBAux1

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

theorem d2E_integrable (hRH : RiemannHypothesis) {d a₁ b₁ Θ : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁) (hΘ : 0 < Θ) : Integrable (d2E d a₁ b₁ Θ) := by
  have h1 := explicitIntegrand_integrable hRH hd hd1 (x := b₁ + Θ) (by linarith)
  have h2 := explicitIntegrand_integrable hRH hd hd1 (x := b₁) (by linarith)
  have h3 := explicitIntegrand_integrable hRH hd hd1 (x := a₁ + Θ) (by linarith)
  have h4 := explicitIntegrand_integrable hRH hd hd1 ha₁
  have e : d2E d a₁ b₁ Θ = fun t : ℝ => explicitIntegrand d (b₁ + Θ) t -
      explicitIntegrand d b₁ t - explicitIntegrand d (a₁ + Θ) t + explicitIntegrand d a₁ t := rfl
  rw [e]
  exact ((h1.sub h2).sub h3).add h4

theorem d2E_continuous (hRH : RiemannHypothesis) {d a₁ b₁ Θ : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁) (hΘ : 0 < Θ) : Continuous (d2E d a₁ b₁ Θ) := by
  have h1 := FB.explicitIntegrand_continuous hRH hd hd1 (x := b₁ + Θ) (by linarith)
  have h2 := FB.explicitIntegrand_continuous hRH hd hd1 (x := b₁) (by linarith)
  have h3 := FB.explicitIntegrand_continuous hRH hd hd1 (x := a₁ + Θ) (by linarith)
  have h4 := FB.explicitIntegrand_continuous hRH hd hd1 ha₁
  have e : d2E d a₁ b₁ Θ = fun t : ℝ => explicitIntegrand d (b₁ + Θ) t -
      explicitIntegrand d b₁ t - explicitIntegrand d (a₁ + Θ) t + explicitIntegrand d a₁ t := rfl
  rw [e]
  exact ((h1.sub h2).sub h3).add h4

/-- Second-difference bound (mean value theorem twice). -/
theorem d2E_norm_le_small {d a₁ b₁ Θ : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1) (ha₁ : 0 < a₁)
    (hab : a₁ ≤ b₁) (hΘ : 0 < Θ) (t : ℝ) :
    ‖d2E d a₁ b₁ Θ t‖ ≤ ‖Zl ((d : ℂ) + (t : ℂ) * I)‖ * (Θ * (b₁ - a₁) * a₁ ^ (d - 1)) := by
  have hd0 : 0 < d := by linarith
  have hN := FB.Nfun_norm_le_small hd0 hd1.le ha₁ hab hΘ.le t
  have hs : 0 < ‖(d : ℂ) + (t : ℂ) * I‖ := norm_pos_iff.mpr (expl_line_ne_zero hd0 t)
  have hs1 : 0 < ‖(d : ℂ) + (t : ℂ) * I + 1‖ :=
    norm_pos_iff.mpr (expl_line_add_one_ne_zero hd0 t)
  rw [FB.d2E_eq, norm_div, norm_mul, norm_mul, div_le_iff₀ (mul_pos hs hs1)]
  calc ‖Zl ((d : ℂ) + (t : ℂ) * I)‖ * ‖FB.Nfun d a₁ b₁ Θ t‖
      ≤ ‖Zl ((d : ℂ) + (t : ℂ) * I)‖ * (‖(d : ℂ) + (t : ℂ) * I‖ *
          ‖(d : ℂ) + (t : ℂ) * I + 1‖ * (Θ * (b₁ - a₁) * a₁ ^ (d - 1))) :=
        mul_le_mul_of_nonneg_left hN (norm_nonneg _)
    _ = ‖Zl ((d : ℂ) + (t : ℂ) * I)‖ * (Θ * (b₁ - a₁) * a₁ ^ (d - 1)) *
          (‖(d : ℂ) + (t : ℂ) * I‖ * ‖(d : ℂ) + (t : ℂ) * I + 1‖) := by ring

/-- Trivial bound for large `t`. -/
theorem d2E_norm_le_large {d a₁ b₁ Θ : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1) (ha₁ : 0 < a₁)
    (hab : a₁ ≤ b₁) (hΘ : 0 < Θ) {t : ℝ} (ht : t ≠ 0) :
    ‖d2E d a₁ b₁ Θ t‖ ≤ ‖Zl ((d : ℂ) + (t : ℂ) * I)‖ * (4 * (b₁ + Θ) ^ (d + 1) / t ^ 2) := by
  have hd0 : 0 < d := by linarith
  have hN := FB.Nfun_norm_le_large hd0 ha₁ hab hΘ.le t
  have ht' : 0 < |t| := abs_pos.mpr ht
  have h1 := FB.abs_le_norm_line d t
  have h2 := FB.abs_le_norm_line_add_one d t
  have hB : 0 ≤ (b₁ + Θ) ^ (d + 1) := Real.rpow_nonneg (by linarith) _
  have hden : t ^ 2 ≤ ‖(d : ℂ) + (t : ℂ) * I‖ * ‖(d : ℂ) + (t : ℂ) * I + 1‖ := by
    calc t ^ 2 = |t| * |t| := by rw [← sq_abs, sq]
      _ ≤ ‖(d : ℂ) + (t : ℂ) * I‖ * ‖(d : ℂ) + (t : ℂ) * I + 1‖ :=
        mul_le_mul h1 h2 ht'.le (norm_nonneg _)
  have ht2 : 0 < t ^ 2 := by
    rw [← sq_abs]
    exact pow_pos ht' 2
  rw [FB.d2E_eq, norm_div, norm_mul, norm_mul, ← mul_div_assoc]
  exact div_le_div₀ (mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) hB))
    (mul_le_mul_of_nonneg_left hN (norm_nonneg _)) ht2 hden

theorem d2E_small_range (hRH : RiemannHypothesis) {d a₁ b₁ Θ CF ε' T₀ : ℝ} (hd : 1 / 2 < d)
    (hd1 : d < 1) (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁) (hΘ : 0 < Θ) (hε' : 0 ≤ ε')
    (hF : ∀ t : ℝ, ‖Zl ((d : ℂ) + (t : ℂ) * I)‖ ≤ CF * (1 + |t|) ^ ε') (hT₀ : 0 ≤ T₀) :
    ‖∫ t in (0 : ℝ)..T₀, d2E d a₁ b₁ Θ t‖ ≤
      T₀ * (CF * (1 + T₀) ^ ε' * (Θ * (b₁ - a₁) * a₁ ^ (d - 1))) := by
  have hCF : 0 ≤ CF := by
    have h := hF 0
    rw [abs_zero, add_zero, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  have hX : 0 ≤ Θ * (b₁ - a₁) * a₁ ^ (d - 1) :=
    mul_nonneg (mul_nonneg hΘ.le (sub_nonneg.mpr hab)) (Real.rpow_nonneg ha₁.le _)
  have hb : ∀ t ∈ Set.uIoc (0 : ℝ) T₀, ‖d2E d a₁ b₁ Θ t‖ ≤
      CF * (1 + T₀) ^ ε' * (Θ * (b₁ - a₁) * a₁ ^ (d - 1)) := by
    intro t ht
    rw [Set.uIoc_of_le hT₀] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have h1 := d2E_norm_le_small hd hd1 ha₁ hab hΘ t
    have h2 := hF t
    rw [abs_of_nonneg ht0] at h2
    have h3 : (1 + t) ^ ε' ≤ (1 + T₀) ^ ε' :=
      Real.rpow_le_rpow (by linarith) (by linarith [ht.2]) hε'
    calc ‖d2E d a₁ b₁ Θ t‖
        ≤ ‖Zl ((d : ℂ) + (t : ℂ) * I)‖ * (Θ * (b₁ - a₁) * a₁ ^ (d - 1)) := h1
      _ ≤ CF * (1 + T₀) ^ ε' * (Θ * (b₁ - a₁) * a₁ ^ (d - 1)) :=
        mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h3 hCF)) hX
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_nonneg hT₀] at h
  rw [mul_comm]
  exact h

theorem d2E_tail (hRH : RiemannHypothesis) {d a₁ b₁ Θ CF ε' T : ℝ} (hd : 1 / 2 < d)
    (hd1 : d < 1) (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁) (hΘ : 0 < Θ) (hε' : 0 ≤ ε') (hε'2 : ε' ≤ 1 / 2)
    (hF : ∀ t : ℝ, ‖Zl ((d : ℂ) + (t : ℂ) * I)‖ ≤ CF * (1 + |t|) ^ ε') (hT : 1 ≤ T) :
    ‖∫ t in Set.Ioi T, d2E d a₁ b₁ Θ t‖ ≤ 16 * CF * (b₁ + Θ) ^ (d + 1) * T ^ (ε' - 1) := by
  have hT0 : 0 < T := by linarith
  have hCF : 0 ≤ CF := by
    have h := hF 0
    rw [abs_zero, add_zero, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  have hB : 0 ≤ (b₁ + Θ) ^ (d + 1) := Real.rpow_nonneg (by linarith) _
  have hexp : ε' - 2 < -1 := by linarith
  have hgint : IntegrableOn
      (fun t : ℝ => 8 * CF * (b₁ + Θ) ^ (d + 1) * t ^ (ε' - 2)) (Set.Ioi T) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt hexp hT0) (8 * CF * (b₁ + Θ) ^ (d + 1))
  have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioi T)), ‖d2E d a₁ b₁ Θ t‖ ≤
      8 * CF * (b₁ + Θ) ^ (d + 1) * t ^ (ε' - 2) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
    have ht' : T < t := ht
    have ht1 : 1 ≤ t := by linarith
    have ht0 : t ≠ 0 := by
      intro h0
      rw [h0] at ht1
      norm_num at ht1
    exact FB.tail_pointwise hd hd1 ha₁ hab hΘ hε' hε'2 (hF t) hCF ht1
      (d2E_norm_le_large hd hd1 ha₁ hab hΘ ht0)
  have h := norm_integral_le_of_norm_le hgint hbound
  rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp hT0] at h
  refine h.trans ?_
  have he : ε' - 2 + 1 = ε' - 1 := by ring
  rw [he]
  have hTp : 0 ≤ T ^ (ε' - 1) := Real.rpow_nonneg hT0.le _
  have h1 : -T ^ (ε' - 1) / (ε' - 1) = T ^ (ε' - 1) / (1 - ε') := by
    rw [neg_div, ← div_neg, neg_sub]
  have h2 : T ^ (ε' - 1) / (1 - ε') ≤ 2 * T ^ (ε' - 1) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  rw [h1]
  calc 8 * CF * (b₁ + Θ) ^ (d + 1) * (T ^ (ε' - 1) / (1 - ε'))
      ≤ 8 * CF * (b₁ + Θ) ^ (d + 1) * (2 * T ^ (ε' - 1)) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (by norm_num) hCF) hB)
    _ = 16 * CF * (b₁ + Θ) ^ (d + 1) * T ^ (ε' - 1) := by ring

/-- Conjugation symmetry reduces the full-line integral to the half-line. -/
theorem d2E_symm (hRH : RiemannHypothesis) {d a₁ b₁ Θ : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁) (hΘ : 0 < Θ) :
    ‖∫ t : ℝ, d2E d a₁ b₁ Θ t‖ ≤ 2 * ‖∫ t in Set.Ioi (0 : ℝ), d2E d a₁ b₁ Θ t‖ := by
  have hint := d2E_integrable hRH hd hd1 ha₁ hab hΘ
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
    (hint.integrableOn (s := Set.Iic (0 : ℝ))) (hint.integrableOn (s := Set.Ioi (0 : ℝ)))
  have hneg : ∫ t in Set.Iic (0 : ℝ), d2E d a₁ b₁ Θ t =
      (starRingEnd ℂ) (∫ t in Set.Ioi (0 : ℝ), d2E d a₁ b₁ Θ t) := by
    have h := integral_comp_neg_Ioi (0 : ℝ) (d2E d a₁ b₁ Θ)
    rw [neg_zero] at h
    rw [← h, ← integral_conj]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t _ => FB.d2E_neg ha₁ hab hΘ t)
  rw [← hsplit, hneg]
  calc ‖(starRingEnd ℂ) (∫ t in Set.Ioi (0 : ℝ), d2E d a₁ b₁ Θ t) +
        ∫ t in Set.Ioi (0 : ℝ), d2E d a₁ b₁ Θ t‖
      ≤ ‖(starRingEnd ℂ) (∫ t in Set.Ioi (0 : ℝ), d2E d a₁ b₁ Θ t)‖ +
        ‖∫ t in Set.Ioi (0 : ℝ), d2E d a₁ b₁ Θ t‖ := norm_add_le _ _
    _ = 2 * ‖∫ t in Set.Ioi (0 : ℝ), d2E d a₁ b₁ Θ t‖ := by
        rw [Complex.norm_conj]
        ring

/-- The pole correction is small after the second difference. -/
theorem D2J_bound {d a₁ b₁ Θ T₁ : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1) (ha₁ : 0 < a₁)
    (hab : a₁ ≤ b₁) (hΘ : 0 < Θ) (hT₁ : 1 ≤ T₁) :
    ‖D2J d a₁ b₁ Θ‖ ≤ 1 / (2 * Real.pi) *
      (2 * T₁ * (Θ * (b₁ - a₁) * a₁ ^ (d - 1)) / (1 - d) + 4 * (b₁ + Θ) ^ (d + 1) / T₁ ^ 2) := by
  have hd0 : 0 < d := by linarith
  have hT0 : 0 < T₁ := by linarith
  have hint : Integrable (FB.d2P d a₁ b₁ Θ) := FB.d2P_integrable hd hd1 ha₁ hab hΘ
  have h := FB.norm_integral_le_three (K := Θ * (b₁ - a₁) * a₁ ^ (d - 1) / (1 - d))
    (L := 4 * (b₁ + Θ) ^ (d + 1)) hint hT0
    (fun t => FB.d2P_norm_le_small hd0 hd1 ha₁ hab hΘ.le t)
    (fun t ht => FB.d2P_norm_le_large hd0 ha₁ hab hΘ.le ht)
  have hnorm : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    have h2 : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [h2, norm_div, norm_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)]
  rw [FB.D2J_eq hd hd1 ha₁ hab hΘ, norm_mul, hnorm]
  refine mul_le_mul_of_nonneg_left (h.trans (le_of_eq ?_))
    (div_nonneg zero_le_one (mul_nonneg (by norm_num) Real.pi_pos.le))
  ring

/-- The explicit formula for the second difference. -/
theorem D2psi_formula (hRH : RiemannHypothesis) {d a₁ b₁ Θ : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha₁ : 1 ≤ a₁) (hab : a₁ ≤ b₁) (hΘ : 0 < Θ) :
    ((D2psi a₁ b₁ Θ : ℝ) : ℂ) = ((Θ * (b₁ - a₁) : ℝ) : ℂ) - D2J d a₁ b₁ Θ -
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, d2E d a₁ b₁ Θ t := by
  have ha0 : 0 < a₁ := by linarith
  have f1 := psi1_formula hRH hd hd1 (x := b₁ + Θ) (by linarith)
  have f2 := psi1_formula hRH hd hd1 (x := b₁) (by linarith)
  have f3 := psi1_formula hRH hd hd1 (x := a₁ + Θ) (by linarith)
  have f4 := psi1_formula hRH hd hd1 ha₁
  rw [FB.d2E_integral hRH hd hd1 ha0 hab hΘ]
  unfold D2psi D2J
  push_cast
  push_cast at f1 f2 f3 f4
  linear_combination f1 - f2 - f3 + f4

end

end GouLegendre

import Mathlib
import Conjectures.Goldbach.KcOmegaSelbergDelange
import Conjectures.Goldbach.KcOmegaWindowPoisson.Common
import Conjectures.Goldbach.KcOmegaWindowPoisson.TypeIAndSelbergSDEuler

/-!
# Unit-Circle Selberg-Delange Central-Window Coefficient Asymptotics

Combines `KcOmegaSelbergDelange` (at radius `R = 1`) with the Euler-product, Stirling,
and discrete Fourier infrastructure from `TypeIAndSelbergSDEuler` to prove
`selberg_delange_unit_circle_coeff_asymp`.
-/

namespace KcOmegaWindowPoisson

open Real Filter Finset Topology ArithmeticFunction
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Threshold Lemmas and Elementary Unit-Circle Chord Bound -/

private lemma norm_exp_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    have hre : (Complex.exp ((θ : ℂ) * Complex.I) - 1).re = Real.cos θ - 1 := by
      simp [Complex.exp_ofReal_mul_I_re]
    have him : (Complex.exp ((θ : ℂ) * Complex.I) - 1).im = Real.sin θ := by
      simp [Complex.exp_ofReal_mul_I_im]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ = 4 * Real.sin (θ / 2) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h := Real.cos_two_mul' (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at h
        have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
        linarith
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hsin 2
      rw [sq_abs, sq_abs] at h1
      exact h1
    rw [sq_abs]
    nlinarith
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

private lemma sd_exp_kappa_threshold {M_F κ ε c_win : ℝ}
    (hMF : 0 < M_F) (hκ : 0 < κ) (hε : 0 < ε) (hcwin : 0 < c_win) :
    ∃ L_a : ℝ, 1 ≤ L_a ∧ ∀ L2 : ℝ, L_a ≤ L2 →
      2 * M_F * Real.exp (-κ * L2) ≤ (ε / 4) * c_win / Real.sqrt L2 := by
  set C1 : ℝ := 2 * M_F / ((ε / 4) * c_win)
  have hC1_pos : 0 < C1 := by dsimp only [C1]; positivity
  refine ⟨max 1 ((2 * (C1 + 1) / κ) ^ 2), le_max_left _ _, fun L2 hL2 => ?_⟩
  have hL1 : 1 ≤ L2 := (le_max_left _ _).trans hL2
  have hLpos : 0 < L2 := by linarith
  have hsq_ge : 2 * (C1 + 1) / κ ≤ Real.sqrt L2 := by
    rw [Real.le_sqrt (by positivity) hLpos.le]
    exact (le_max_right _ _).trans hL2
  have hκL : C1 * Real.sqrt L2 ≤ κ * L2 := by
    have hsq : Real.sqrt L2 * Real.sqrt L2 = L2 := Real.mul_self_sqrt hLpos.le
    have h1 : 2 * (C1 + 1) ≤ Real.sqrt L2 * κ := (div_le_iff₀ hκ).mp hsq_ge
    nlinarith [Real.sqrt_pos.mpr hLpos]
  have hexp_ge : C1 * Real.sqrt L2 ≤ Real.exp (κ * L2) :=
    hκL.trans (by linarith [Real.add_one_le_exp (κ * L2)])
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hLpos), show -κ * L2 = -(κ * L2) by ring, Real.exp_neg]
  have h1 : 2 * M_F * (Real.exp (κ * L2))⁻¹ * Real.sqrt L2 ≤ 2 * M_F * (C1 * Real.sqrt L2)⁻¹ * Real.sqrt L2 := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (Real.sqrt_nonneg _)
    exact inv_anti₀ (by positivity) hexp_ge
  have h2 : 2 * M_F * (C1 * Real.sqrt L2)⁻¹ * Real.sqrt L2 = (ε / 4) * c_win := by
    dsimp only [C1]
    field_simp [hMF.ne', hε.ne', hcwin.ne', (Real.sqrt_pos.mpr hLpos).ne']
  linarith

private lemma sd_exp_rem_threshold {b : ℤ} {C_sd K2 ε c_win : ℝ}
    (hCsd : 0 < C_sd) (hε : 0 < ε) (hcwin : 0 < c_win) :
    ∃ L_b : ℝ, 1 ≤ L_b ∧ ∀ L2 : ℝ, L_b ≤ L2 →
      Sb b * C_sd * Real.exp (-L2) * L2 ^ K2 ≤ (ε / 4) * c_win / Real.sqrt L2 := by
  set m : ℕ := Nat.ceil (K2 + 1) + 1
  set C2 : ℝ := Sb b * C_sd / ((ε / 4) * c_win)
  have hC2_pos : 0 < C2 := by have := Sb_pos b; dsimp only [C2]; positivity
  refine ⟨max 1 (C2 * (Nat.factorial m : ℝ) + 1), le_max_left _ _, fun L2 hL2 => ?_⟩
  have hL1 : 1 ≤ L2 := (le_max_left _ _).trans hL2
  have hLpos : 0 < L2 := by linarith
  have hL_ge : C2 * (Nat.factorial m : ℝ) ≤ L2 := by linarith [(le_max_right _ _).trans hL2]
  have hm_ge : K2 + 1 / 2 + 1 ≤ (m : ℝ) := by
    dsimp only [m]; push_cast; linarith [Nat.le_ceil (K2 + 1)]
  have hpow_le : C2 * L2 ^ K2 * Real.sqrt L2 ≤ Real.exp L2 := by
    have h1 : L2 ^ K2 * Real.sqrt L2 = L2 ^ (K2 + 1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hLpos]
    have h2 : L2 * L2 ^ (K2 + 1 / 2) ≤ L2 ^ m := by
      conv_lhs => arg 1; rw [← Real.rpow_one L2]
      rw [← Real.rpow_add hLpos, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h3 : L2 ^ m / (Nat.factorial m : ℝ) ≤ Real.exp L2 :=
      Real.pow_div_factorial_le_exp L2 hLpos.le m
    rw [mul_assoc, h1]
    calc C2 * L2 ^ (K2 + 1 / 2)
        = (C2 * (Nat.factorial m : ℝ)) * L2 ^ (K2 + 1 / 2) / (Nat.factorial m : ℝ) := by
          field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos m)).ne']
      _ ≤ L2 * L2 ^ (K2 + 1 / 2) / (Nat.factorial m : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL_ge (by positivity)) (Nat.cast_nonneg _)
      _ ≤ L2 ^ m / (Nat.factorial m : ℝ) := div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ ≤ Real.exp L2 := h3
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hLpos), Real.exp_neg]
  have h1 : Sb b * C_sd * (Real.exp L2)⁻¹ * L2 ^ K2 * Real.sqrt L2 ≤
      Sb b * C_sd * (C2 * L2 ^ K2 * Real.sqrt L2)⁻¹ * L2 ^ K2 * Real.sqrt L2 := by
    have hinv := inv_anti₀ (by positivity : 0 < C2 * L2 ^ K2 * Real.sqrt L2) hpow_le
    have hfac := mul_le_mul_of_nonneg_left hinv (by have := Sb_pos b; positivity : 0 ≤ Sb b * C_sd)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (by positivity)) (Real.sqrt_nonneg _)
  have h2 : Sb b * C_sd * (C2 * L2 ^ K2 * Real.sqrt L2)⁻¹ * L2 ^ K2 * Real.sqrt L2 = (ε / 4) * c_win := by
    dsimp only [C2]
    field_simp [(Sb_pos b).ne', hCsd.ne', hε.ne', hcwin.ne', (Real.rpow_pos_of_pos hLpos K2).ne', (Real.sqrt_pos.mpr hLpos).ne']
  linarith

/-! ### 2. Discrete Fourier Identity and Isolated Selberg-Delange Wrapper -/

private lemma cardFactors_lt_fourier_order {x j N n : ℕ} (hx : 16 ≤ x)
    (hN_def : N = Nat.ceil (2 * Real.log (x : ℝ) / Real.log 2) + j + 20)
    (hn : n ∈ Finset.Icc 1 x) :
    ArithmeticFunction.cardFactors n < N := by
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnx : n ≤ x := (Finset.mem_Icc.mp hn).2
  have h2pow : 2 ^ ArithmeticFunction.cardFactors n ≤ x :=
    (two_pow_cardFactors_le hn1).trans hnx
  have h2R : (2 : ℝ) ^ ArithmeticFunction.cardFactors n ≤ (x : ℝ) := by exact_mod_cast h2pow
  have hlog := Real.log_le_log (by positivity) h2R
  rw [Real.log_pow] at hlog
  have hcfR : (ArithmeticFunction.cardFactors n : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 :=
    (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog
  have hlogx_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  have h1 : Real.log (x : ℝ) / Real.log 2 ≤ 2 * Real.log (x : ℝ) / Real.log 2 := by
    rw [mul_div_assoc]
    have hnn : 0 ≤ Real.log (x : ℝ) / Real.log 2 := div_nonneg hlogx_nn (Real.log_pos (by norm_num)).le
    linarith
  have hceil := Nat.le_ceil (2 * Real.log (x : ℝ) / Real.log 2)
  have hltR : (ArithmeticFunction.cardFactors n : ℝ) < (N : ℝ) := by
    rw [hN_def]; push_cast; linarith
  exact_mod_cast hltR

private lemma sd_fourier_lhs_eq (b : ℤ) (flat : Bool) {x j N : ℕ}
    (hN : 1 ≤ N) (hjN : j < N)
    (hcf_lt : ∀ n ∈ Finset.Icc 1 x, ArithmeticFunction.cardFactors n < N) :
    ((Sb b * (∑ m ∈ Finset.Icc 1 x,
        if ArithmeticFunction.cardFactors m = j then rWeight flat b m else 0) : ℝ) : ℂ) =
      (1 / (N : ℂ)) * ∑ m ∈ Finset.range N,
        zetaN N (-(j : ℤ) * (m : ℤ)) *
          ((Sb b : ℂ) * ∑ n ∈ Finset.Icc 1 x,
            (rWeight flat b n : ℂ) * (zetaN N (m : ℤ)) ^ ArithmeticFunction.cardFactors n) := by
  have hswap : (1 / (N : ℂ)) * ∑ m ∈ Finset.range N,
        zetaN N (-(j : ℤ) * (m : ℤ)) *
          ((Sb b : ℂ) * ∑ n ∈ Finset.Icc 1 x,
            (rWeight flat b n : ℂ) * (zetaN N (m : ℤ)) ^ ArithmeticFunction.cardFactors n) =
      (Sb b : ℂ) * ∑ n ∈ Finset.Icc 1 x, (rWeight flat b n : ℂ) *
        ((1 / (N : ℂ)) * ∑ m ∈ Finset.range N, zetaN N (((ArithmeticFunction.cardFactors n : ℤ) - (j : ℤ)) * (m : ℤ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    have h1 : ∀ m ∈ Finset.range N,
        (1 / (N : ℂ)) * (zetaN N (-(j : ℤ) * (m : ℤ)) *
          ((Sb b : ℂ) * ∑ n ∈ Finset.Icc 1 x, (rWeight flat b n : ℂ) * (zetaN N (m : ℤ)) ^ ArithmeticFunction.cardFactors n)) =
        ∑ n ∈ Finset.Icc 1 x, (Sb b : ℂ) * (rWeight flat b n : ℂ) *
          ((1 / (N : ℂ)) * zetaN N (((ArithmeticFunction.cardFactors n : ℤ) - (j : ℤ)) * (m : ℤ))) := fun m _ => by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [zetaN_pow]
      have hz : zetaN N (-(j : ℤ) * (m : ℤ)) * zetaN N ((m : ℤ) * (ArithmeticFunction.cardFactors n : ℤ)) =
          zetaN N (((ArithmeticFunction.cardFactors n : ℤ) - (j : ℤ)) * (m : ℤ)) := by
        rw [zetaN_mul]; congr 1; ring
      calc (1 / (N : ℂ)) * (zetaN N (-(j : ℤ) * (m : ℤ)) *
              ((Sb b : ℂ) * ((rWeight flat b n : ℂ) * zetaN N ((m : ℤ) * (ArithmeticFunction.cardFactors n : ℤ)))))
          = (Sb b : ℂ) * (rWeight flat b n : ℂ) *
              ((1 / (N : ℂ)) * (zetaN N (-(j : ℤ) * (m : ℤ)) * zetaN N ((m : ℤ) * (ArithmeticFunction.cardFactors n : ℤ)))) := by ring
        _ = _ := by rw [hz]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
  rw [hswap, Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [zetaN_orthog hN]
  have hcfN : ArithmeticFunction.cardFactors n < N := hcf_lt n hn
  have hiff : (N : ℤ) ∣ ((ArithmeticFunction.cardFactors n : ℤ) - (j : ℤ)) ↔ ArithmeticFunction.cardFactors n = j := by
    constructor
    · rintro ⟨t, ht⟩
      have h0 : t = 0 := by
        by_contra hnt
        rcases lt_or_gt_of_ne hnt with hlt | hgt <;> nlinarith
      rw [h0, mul_zero] at ht
      omega
    · intro heq; rw [heq, sub_self]; exact dvd_zero _
  by_cases hcf : ArithmeticFunction.cardFactors n = j
  · rw [ite_eq_left hcf, ite_eq_left (hiff.mpr hcf), mul_one]
  · rw [ite_eq_right hcf, ite_eq_right (mt hiff.mp hcf), mul_zero, Complex.ofReal_zero]

private lemma sd_pointwise_unit_circle {b : ℤ} (flat : Bool)
    {C_sd K2 : ℝ} (hCsd : 0 < C_sd) {x : ℕ} (hx_pos : (0 : ℝ) < (x : ℝ))
    (hL2_pos : 0 < Real.log (Real.log (x : ℝ)))
    {ξ : ℂ} (hξ1 : ‖ξ‖ = 1)
    (hGlim_sd : Filter.Tendsto (sdGpart flat b ξ) Filter.atTop (nhds (sdG flat b ξ)))
    (hSD_bound : ∃ G : ℂ, Filter.Tendsto (sdGpart flat b ξ) Filter.atTop (nhds G) ∧
      ‖(∑ n ∈ Finset.Icc 1 x, (rWeight flat b n : ℂ) * ξ ^ ArithmeticFunction.cardFactors n) -
        ((x : ℂ) * Complex.exp ((ξ - 1) * (Real.log (Real.log (x : ℝ)) : ℂ)) * ξ ^ varpi b / Complex.Gamma ξ) * G‖ ≤
      C_sd * (x : ℝ) * Real.exp ((ξ.re - 2) * Real.log (Real.log (x : ℝ))) * Real.log (Real.log (x : ℝ)) ^ K2) :
    let L2 : ℝ := Real.log (Real.log (x : ℝ))
    ‖((Sb b : ℂ) * ∑ n ∈ Finset.Icc 1 x, (rWeight flat b n : ℂ) * ξ ^ ArithmeticFunction.cardFactors n) -
      (x : ℂ) * Complex.exp ((ξ - 1) * (L2 : ℂ)) * ξ ^ (varpi b + 1) * sdF flat b ξ‖ ≤
      Sb b * C_sd * (x : ℝ) * Real.exp (-L2) * L2 ^ K2 := by
  intro L2
  obtain ⟨G, hGlim, hGbd⟩ := hSD_bound
  have hGeq : sdG flat b ξ = G := tendsto_nhds_unique hGlim_sd hGlim
  have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hGamma_rel : (1 : ℂ) / Complex.Gamma ξ = ξ / Complex.Gamma (1 + ξ) := by
    rw [add_comm (1 : ℂ) ξ, Complex.Gamma_add_one ξ hξ_ne]
    by_cases hG0 : Complex.Gamma ξ = 0
    · rw [hG0, mul_zero, div_zero, div_zero]
    · field_simp [hξ_ne, hG0]
  have hξre : ξ.re - 2 ≤ -1 := by
    have h := (abs_le.mp (Complex.abs_re_le_norm ξ)).2; linarith
  have hexp_re : Real.exp ((ξ.re - 2) * L2) ≤ Real.exp (-L2) :=
    Real.exp_le_exp.mpr (by nlinarith [hL2_pos])
  have hmain_eq : (x : ℂ) * Complex.exp ((ξ - 1) * (L2 : ℂ)) * ξ ^ (varpi b + 1) * sdF flat b ξ =
      (Sb b : ℂ) * (((x : ℂ) * Complex.exp ((ξ - 1) * (L2 : ℂ)) * ξ ^ varpi b / Complex.Gamma ξ) * G) := by
    unfold sdF
    rw [hGeq]
    have h1 : ξ ^ (varpi b + 1) / Complex.Gamma (1 + ξ) = ξ ^ varpi b / Complex.Gamma ξ := by
      rw [pow_succ, mul_div_assoc, ← hGamma_rel]; ring
    calc (x : ℂ) * Complex.exp ((ξ - 1) * (L2 : ℂ)) * ξ ^ (varpi b + 1) * ((Sb b : ℂ) * G / Complex.Gamma (1 + ξ))
        = (Sb b : ℂ) * ((x : ℂ) * Complex.exp ((ξ - 1) * (L2 : ℂ)) * (ξ ^ (varpi b + 1) / Complex.Gamma (1 + ξ)) * G) := by ring
      _ = (Sb b : ℂ) * ((x : ℂ) * Complex.exp ((ξ - 1) * (L2 : ℂ)) * (ξ ^ varpi b / Complex.Gamma ξ) * G) := by rw [h1]
      _ = _ := by ring
  rw [hmain_eq, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Sb_pos b).le]
  have hSD_le : ‖(∑ n ∈ Finset.Icc 1 x, (rWeight flat b n : ℂ) * ξ ^ ArithmeticFunction.cardFactors n) -
      ((x : ℂ) * Complex.exp ((ξ - 1) * (L2 : ℂ)) * ξ ^ varpi b / Complex.Gamma ξ) * G‖ ≤
      C_sd * (x : ℝ) * Real.exp (-L2) * L2 ^ K2 :=
    hGbd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_re (by positivity)) (by positivity))
  calc Sb b * ‖_‖ ≤ Sb b * (C_sd * (x : ℝ) * Real.exp (-L2) * L2 ^ K2) :=
        mul_le_mul_of_nonneg_left hSD_le (Sb_pos b).le
    _ = _ := by ring

private lemma sd_unit_circle_approx_exists (b : ℤ) (hb : b ≠ 0) (flat : Bool) :
    ∃ K2 C_sd X0_sd : ℝ, 0 < K2 ∧ 0 < C_sd ∧
      ∀ x : ℕ, 16 ≤ x → X0_sd ≤ (x : ℝ) → (Int.natAbs b : ℝ) ≤ (x : ℝ) ^ 2 →
        0 < Real.log (Real.log (x : ℝ)) →
        ∀ ξ : ℂ, ‖ξ‖ = 1 →
          let L2 : ℝ := Real.log (Real.log (x : ℝ))
          ‖((Sb b : ℂ) * ∑ n ∈ Finset.Icc 1 x, (rWeight flat b n : ℂ) * ξ ^ ArithmeticFunction.cardFactors n) -
            (x : ℂ) * Complex.exp ((ξ - 1) * (L2 : ℂ)) * ξ ^ (varpi b + 1) * sdF flat b ξ‖ ≤
            Sb b * C_sd * (x : ℝ) * Real.exp (-L2) * L2 ^ K2 := by
  obtain ⟨K2, C_sd, hK2_pos, hCsd_pos, X0_sd, hSD_all⟩ :=
    Conjectures.Goldbach.KcOmegaSelbergDelange 1 (by norm_num)
  obtain ⟨_, _, hF_unif⟩ := sdG_tendsto_and_bound b hb flat
  refine ⟨K2, C_sd, X0_sd, hK2_pos, hCsd_pos, fun x hx16 hx_ge hb_le hL2_pos ξ hξ1 => ?_⟩
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSD_x := hSD_all (x : ℝ) hx_ge b hb hb_le
  refine sd_pointwise_unit_circle flat hCsd_pos hx_pos hL2_pos hξ1 (hF_unif ξ (by linarith)).1 ?_
  cases flat
  · have hrad : (1 + ((sInf {p : ℕ | Nat.Prime p ∧ (1 : ℝ) < (p : ℝ)} : ℕ) : ℝ)) / 2 = 3 / 2 := by
      rw [pR_one_eq_two]; norm_num
    have hall : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ 1 → (p : ℤ) ∣ b := fun p hp hle => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      linarith
    obtain ⟨G, hGlim, hGbd⟩ := hSD_x.1 ξ (by rw [hrad]; linarith) hall
    refine ⟨G, hGlim, ?_⟩
    have hfl : Nat.floor (x : ℝ) = x := Nat.floor_natCast x
    simpa only [hfl, Complex.ofReal_natCast, rWeight, rfun, rho, varpi, Bool.false_eq_true, ↓reduceIte] using hGbd
  · obtain ⟨G, hGlim, hGbd⟩ := hSD_x.2 ξ (by linarith)
    refine ⟨G, hGlim, ?_⟩
    have hfl : Nat.floor (x : ℝ) = x := Nat.floor_natCast x
    simpa only [hfl, Complex.ofReal_natCast, rWeight, rflat, rfun, rho, varpi, ↓reduceIte] using hGbd

/-! ### 3. Aliasing and Variation Error Bounds -/

private lemma sd_aliasing_err_bound {b : ℤ} (hb : b ≠ 0) (flat : Bool)
    {x N r' : ℕ} {L2 ε c_win M_int : ℝ}
    (hx_pos : (0 : ℝ) < (x : ℝ)) (hN : 1 ≤ N) (hr'N : r' < N)
    (hL2_16 : 16 ≤ L2) (hε : 0 < ε) (hcwin : 0 < c_win)
    (hN_ge_8L2 : 8 * L2 + 20 ≤ (N : ℝ))
    (hL2_log : 16 * Real.log (1 / (c_win * ε / 4) + 2) ≤ L2)
    (hM_lo : (x : ℝ) * c_win / Real.sqrt L2 ≤ M_int)
    (hMint_def : M_int = (if flat then flatConst b else 1) * (x : ℝ) * Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ)) :
    ‖(x : ℂ) * sdF flat b 1 *
        ((1 / (N : ℂ)) * ∑ m ∈ Finset.range N,
          zetaN N (-(r' : ℤ) * (m : ℤ)) * Complex.exp ((zetaN N (m : ℤ) - 1) * (L2 : ℂ))) -
      (M_int : ℂ)‖ ≤ (ε / 4) * M_int := by
  have hL2_pos : 0 < L2 := by linarith
  set c_val : ℝ := if flat then flatConst b else 1
  have hc_pos : 0 < c_val := by
    dsimp only [c_val]; cases flat
    · simp only [Bool.false_eq_true, ↓reduceIte]; norm_num
    · simp only [↓reduceIte]; exact flatConst_pos b
  have hc_le1 : c_val ≤ 1 := by
    dsimp only [c_val]; cases flat
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact le_rfl
    · simp only [↓reduceIte]; exact flatConst_le_one b
  have hMint_eq : (M_int : ℂ) = (x : ℂ) * sdF flat b 1 *
      ((Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ) : ℝ) : ℂ) := by
    rw [sdF_at_one b hb flat, hMint_def]
    push_cast; ring
  rw [hMint_eq, ← mul_sub, norm_mul, norm_mul, Complex.norm_natCast, sdF_at_one b hb flat,
    Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
  have hfour := discrete_fourier_exp_poisson_coeff hN hr'N hL2_pos.le
  have htail_small : L2 ^ N / (Nat.factorial N : ℝ) ≤ (ε / 4) * c_win / Real.sqrt L2 := by
    have h1 : (4 * L2) ^ N / (Nat.factorial N : ℝ) ≤ Real.exp (4 * L2) :=
      Real.pow_div_factorial_le_exp (4 * L2) (by positivity) N
    have h2 : L2 ^ N / (Nat.factorial N : ℝ) ≤ (1 / 4 : ℝ) ^ N * Real.exp (4 * L2) := by
      have hrew : L2 ^ N / (Nat.factorial N : ℝ) = (1 / 4 : ℝ) ^ N * ((4 * L2) ^ N / (Nat.factorial N : ℝ)) := by
        rw [mul_pow, ← mul_div_assoc, ← mul_assoc, ← mul_pow]; norm_num
      rw [hrew]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (1 / 4 : ℝ) ^ N * Real.exp (4 * L2) ≤ Real.exp (-(N : ℝ) / 4) := by
      have hlog4 : (5 / 4 : ℝ) ≤ Real.log 4 := by
        have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [h4, Real.log_pow]; linarith [Real.log_two_gt_d9]
      have hpow_exp : (1 / 4 : ℝ) ^ N = Real.exp (-(N : ℝ) * Real.log 4) := by
        rw [one_div, inv_pow, ← Real.exp_log (show (0 : ℝ) < (4 : ℝ) ^ N by positivity),
          ← Real.exp_neg, Real.log_pow]; congr 1; ring
      rw [hpow_exp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hN_ge_8L2])
    have hN_ge_log : 4 * (Real.log (1 / (c_win * ε / 4) + 2) + L2) ≤ (N : ℝ) := by
      linarith [hN_ge_8L2, hL2_16, hL2_log]
    have h4 : Real.exp (-(N : ℝ) / 4) ≤ (ε / 4) * c_win / Real.sqrt L2 := by
      have hexp_ge : (1 / (c_win * ε / 4) + 2) * Real.sqrt L2 ≤ Real.exp ((N : ℝ) / 4) := by
        have hsqrt_le : Real.sqrt L2 ≤ Real.exp L2 := by
          have h1 : Real.sqrt L2 ≤ L2 := by
            rw [Real.sqrt_le_iff]; exact ⟨hL2_pos.le, by nlinarith⟩
          linarith [Real.add_one_le_exp L2]
        have hlog_pos : 0 < 1 / (c_win * ε / 4) + 2 := by positivity
        calc (1 / (c_win * ε / 4) + 2) * Real.sqrt L2
            ≤ Real.exp (Real.log (1 / (c_win * ε / 4) + 2)) * Real.exp L2 :=
              mul_le_mul (Real.exp_log hlog_pos).symm.le hsqrt_le (Real.sqrt_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (Real.log (1 / (c_win * ε / 4) + 2) + L2) := (Real.exp_add _ _).symm
          _ ≤ Real.exp ((N : ℝ) / 4) := Real.exp_le_exp.mpr (by linarith)
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hL2_pos)]
      have h5 : Real.exp (-(N : ℝ) / 4) = (Real.exp ((N : ℝ) / 4))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [h5]
      have h6 : (Real.exp ((N : ℝ) / 4))⁻¹ * Real.sqrt L2 ≤
          ((1 / (c_win * ε / 4) + 2) * Real.sqrt L2)⁻¹ * Real.sqrt L2 :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hexp_ge) (Real.sqrt_nonneg _)
      have h7 : ((1 / (c_win * ε / 4) + 2) * Real.sqrt L2)⁻¹ * Real.sqrt L2 ≤ (ε / 4) * c_win := by
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hL2_pos).ne', mul_one,
          inv_le_iff_one_le_mul₀ (by positivity)]
        have h8 : 1 / (c_win * ε / 4) * ((ε / 4) * c_win) = 1 := by
          field_simp [hcwin.ne', hε.ne']
        have h9 : 0 ≤ 2 * ((ε / 4) * c_win) := by positivity
        nlinarith
      exact h6.trans h7
    exact h2.trans (h3.trans h4)
  calc (x : ℝ) * c_val * ‖_‖
      ≤ (x : ℝ) * 1 * ((ε / 4) * c_win / Real.sqrt L2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hc_le1 hx_pos.le) (hfour.trans htail_small) (norm_nonneg _) (by positivity)
    _ = (ε / 4) * ((x : ℝ) * c_win / Real.sqrt L2) := by ring
    _ ≤ (ε / 4) * M_int := mul_le_mul_of_nonneg_left hM_lo (by positivity)

private lemma sd_variation_err_bound {b : ℤ} (flat : Bool)
    {x N r' : ℕ} {L2 ε c_win M_int M_F δ η : ℝ}
    (hx_pos : (0 : ℝ) < (x : ℝ)) (hN16 : 16 ≤ N) (hL2_16 : 16 ≤ L2)
    (hε : 0 < ε) (hcwin : 0 < c_win) (hMF : 0 < M_F)
    (hδ_pos : 0 < δ) (hδ_lt_pi2 : δ < Real.pi / 2)
    (hη_eq : η = ε * c_win / 32)
    (hN_ge_8L2 : 8 * L2 + 20 ≤ (N : ℝ))
    (hF_unif : ∀ ξ : ℂ, ‖ξ‖ ≤ 3 / 2 → ‖sdF flat b ξ‖ ≤ M_F)
    (hF_near : ∀ ξ : ℂ, ‖ξ - 1‖ ≤ δ → ‖sdF flat b ξ - sdF flat b 1‖ ≤ η)
    (hfar_exp : 2 * M_F * Real.exp (-(1 - Real.cos δ) * L2) ≤ (ε / 4) * c_win / Real.sqrt L2)
    (hM_lo : (x : ℝ) * c_win / Real.sqrt L2 ≤ M_int) :
    ‖((1 / (N : ℂ)) * ∑ m ∈ Finset.range N,
        zetaN N (-(r' : ℤ) * (m : ℤ)) *
          ((x : ℂ) * Complex.exp ((zetaN N (m : ℤ) - 1) * (L2 : ℂ)) * sdF flat b (zetaN N (m : ℤ)))) -
      ((x : ℂ) * sdF flat b 1 *
        ((1 / (N : ℂ)) * ∑ m ∈ Finset.range N,
          zetaN N (-(r' : ℤ) * (m : ℤ)) * Complex.exp ((zetaN N (m : ℤ) - 1) * (L2 : ℂ))))‖ ≤
      (ε / 2) * M_int := by
  have hL2_pos : 0 < L2 := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  set κ : ℝ := 1 - Real.cos δ
  have hdiff_eq : ((1 / (N : ℂ)) * ∑ m ∈ Finset.range N,
        zetaN N (-(r' : ℤ) * (m : ℤ)) *
          ((x : ℂ) * Complex.exp ((zetaN N (m : ℤ) - 1) * (L2 : ℂ)) * sdF flat b (zetaN N (m : ℤ)))) -
      ((x : ℂ) * sdF flat b 1 *
        ((1 / (N : ℂ)) * ∑ m ∈ Finset.range N,
          zetaN N (-(r' : ℤ) * (m : ℤ)) * Complex.exp ((zetaN N (m : ℤ) - 1) * (L2 : ℂ)))) =
      (x : ℂ) * ((1 / (N : ℂ)) * ∑ m ∈ Finset.range N,
        zetaN N (-(r' : ℤ) * (m : ℤ)) * Complex.exp ((zetaN N (m : ℤ) - 1) * (L2 : ℂ)) *
          (sdF flat b (zetaN N (m : ℤ)) - sdF flat b 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hdiff_eq, norm_mul, Complex.norm_natCast, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hexp_norm : ∀ m : ℕ, ‖Complex.exp ((zetaN N (m : ℤ) - 1) * (L2 : ℂ))‖ =
      Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2) := fun m => by
    rw [Complex.norm_exp]
    congr 1
    have hre : (zetaN N (m : ℤ)).re = Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) := by
      unfold zetaN
      have heq : 2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) / (N : ℂ) =
          (((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [heq, Complex.exp_ofReal_mul_I_re]
    simp [hre]
  set Pnear : ℕ → Prop := fun m => 2 * Real.pi * (m : ℝ) / (N : ℝ) ≤ δ ∨ 2 * Real.pi - 2 * Real.pi * (m : ℝ) / (N : ℝ) ≤ δ
  have hsplit : (1 / (N : ℝ)) * ‖∑ m ∈ Finset.range N,
        zetaN N (-(r' : ℤ) * (m : ℤ)) * Complex.exp ((zetaN N (m : ℤ) - 1) * (L2 : ℂ)) *
          (sdF flat b (zetaN N (m : ℤ)) - sdF flat b 1)‖ ≤
      (1 / (N : ℝ)) * (∑ m ∈ Finset.range N,
        if Pnear m then η * Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2) else 0) +
      (1 / (N : ℝ)) * (∑ m ∈ Finset.range N,
        if ¬ Pnear m then (2 * M_F) * Real.exp (-κ * L2) else 0) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)) (by positivity)
    rw [norm_mul, norm_mul, norm_zetaN, one_mul, hexp_norm m]
    have hmN : m < N := Finset.mem_range.mp hm
    by_cases hpn : Pnear m
    · rw [ite_eq_left hpn, ite_eq_right (not_not.mpr hpn), add_zero]
      have hdist : ‖zetaN N (m : ℤ) - 1‖ ≤ δ := by
        set θ := 2 * Real.pi * (m : ℝ) / (N : ℝ)
        have h1 : zetaN N (m : ℤ) = Complex.exp ((θ : ℂ) * Complex.I) := by
          unfold zetaN; congr 1; dsimp only [θ]; push_cast; ring
        rw [h1]
        rcases hpn with hle | hge
        · have hnorm_le : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ θ := by
            have h2 := norm_exp_I_sub_one_le θ
            simpa only [abs_of_nonneg (show 0 ≤ θ by dsimp only [θ]; positivity)] using h2
          exact hnorm_le.trans hle
        · have hper : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((((θ - 2 * Real.pi : ℝ) : ℂ)) * Complex.I) := by
            have heq : (((θ - 2 * Real.pi : ℝ) : ℂ)) * Complex.I = (θ : ℂ) * Complex.I - 2 * Real.pi * Complex.I := by
              push_cast; ring
            rw [heq, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
          rw [hper]
          have hnorm_le : ‖Complex.exp ((((θ - 2 * Real.pi : ℝ) : ℂ)) * Complex.I) - 1‖ ≤ |θ - 2 * Real.pi| :=
            norm_exp_I_sub_one_le (θ - 2 * Real.pi)
          have hθ_lt : θ ≤ 2 * Real.pi := by
            dsimp only [θ]
            rw [div_le_iff₀ hN_pos]
            have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN.le
            nlinarith [Real.pi_pos]
          rw [abs_of_nonpos (by linarith)] at hnorm_le
          linarith
      have hF_diff := hF_near (zetaN N (m : ℤ)) hdist
      exact (mul_le_mul_of_nonneg_left hF_diff (Real.exp_pos _).le).trans_eq (mul_comm _ _)
    · rw [ite_eq_right hpn, ite_eq_left hpn, zero_add]
      have hF_bd : ‖sdF flat b (zetaN N (m : ℤ)) - sdF flat b 1‖ ≤ 2 * M_F := by
        have h1 := hF_unif (zetaN N (m : ℤ)) (by rw [norm_zetaN]; norm_num)
        have h2 := hF_unif 1 (by norm_num)
        exact (norm_sub_le _ _).trans (by linarith)
      have hcos_le : Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1 ≤ -κ := by
        dsimp only [Pnear] at hpn; push Not at hpn
        set θ := 2 * Real.pi * (m : ℝ) / (N : ℝ)
        have hθ_le : θ ≤ 2 * Real.pi := by
          dsimp only [θ]; rw [div_le_iff₀ hN_pos]
          have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN.le
          nlinarith [Real.pi_pos]
        have hcos : Real.cos θ ≤ Real.cos δ := by
          by_cases hθpi : θ ≤ Real.pi
          · exact Real.strictAntiOn_cos.antitoneOn ⟨hδ_pos.le, by linarith⟩ ⟨by linarith, hθpi⟩ hpn.1.le
          · rw [← Real.cos_two_pi_sub θ]
            exact Real.strictAntiOn_cos.antitoneOn ⟨hδ_pos.le, by linarith⟩ ⟨by linarith, by linarith⟩ hpn.2.le
        dsimp only [κ]; linarith
      have hexp_le : Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2) ≤ Real.exp (-κ * L2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcos_le hL2_pos.le)
      exact (mul_le_mul hexp_le hF_bd (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have hnear_bd : (1 / (N : ℝ)) * (∑ m ∈ Finset.range N,
        if Pnear m then η * Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2) else 0) ≤
      (ε / 4) * c_win / Real.sqrt L2 := by
    have hle_ind : ∀ m ∈ Finset.range N,
        (if Pnear m then η * Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2) else 0) ≤
        η * (if m ≤ N / 4 ∨ N - m ≤ N / 4 then
          Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2) else 0) := fun m hm => by
      by_cases hpn : Pnear m
      · have hsub : m ≤ N / 4 ∨ N - m ≤ N / 4 := by
          have hmN := Finset.mem_range.mp hm
          rcases hpn with hle | hge
          · left
            have h1 : 2 * Real.pi * (m : ℝ) ≤ (Real.pi / 2) * (N : ℝ) :=
              (div_le_iff₀ hN_pos).mp (hle.trans hδ_lt_pi2.le)
            have h2 : 4 * (m : ℝ) ≤ (N : ℝ) := by nlinarith [Real.pi_pos]
            have h3 : 4 * m ≤ N := by exact_mod_cast h2
            omega
          · right
            have h1 : 2 * Real.pi * ((N - m : ℕ) : ℝ) / (N : ℝ) ≤ Real.pi / 2 := by
              have heq : 2 * Real.pi * ((N - m : ℕ) : ℝ) / (N : ℝ) =
                  2 * Real.pi - 2 * Real.pi * (m : ℝ) / (N : ℝ) := by
                rw [Nat.cast_sub hmN.le]; field_simp [hN_pos.ne']
              rw [heq]; exact hge.trans hδ_lt_pi2.le
            have h2 : 2 * Real.pi * ((N - m : ℕ) : ℝ) ≤ (Real.pi / 2) * (N : ℝ) :=
              (div_le_iff₀ hN_pos).mp h1
            have h3 : 4 * ((N - m : ℕ) : ℝ) ≤ (N : ℝ) := by nlinarith [Real.pi_pos]
            have h4 : 4 * (N - m) ≤ N := by exact_mod_cast h3
            omega
        rw [ite_eq_left hpn, ite_eq_left hsub]
      · rw [ite_eq_right hpn]
        split_ifs
        · exact mul_nonneg hη_pos.le (Real.exp_pos _).le
        · simp
    have hg := discrete_gaussian_sum_le (L2 := L2) hN16 (by linarith)
    have hN_gt_sqrt : 2 * Real.sqrt L2 ≤ (N : ℝ) := by
      have h1 : Real.sqrt L2 ≤ L2 := by rw [Real.sqrt_le_iff]; exact ⟨hL2_pos.le, by nlinarith⟩
      linarith [hN_ge_8L2]
    have h4N : 4 / (N : ℝ) ≤ 2 / Real.sqrt L2 := by
      rw [div_le_div_iff₀ hN_pos (Real.sqrt_pos.mpr hL2_pos)]; linarith
    have h62 : 6 / Real.sqrt L2 + 2 / Real.sqrt L2 = 8 / Real.sqrt L2 := by ring
    calc (1 / (N : ℝ)) * ∑ m ∈ Finset.range N, _
        ≤ (1 / (N : ℝ)) * (η * ∑ m ∈ Finset.range N,
            if m ≤ N / 4 ∨ N - m ≤ N / 4 then
              Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2) else 0) :=
          mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hle_ind).trans_eq (Finset.mul_sum _ _ _).symm) (by positivity)
      _ = η * ((1 / (N : ℝ)) * ∑ m ∈ Finset.range N, _) := by ring
      _ ≤ η * (6 / Real.sqrt L2 + 4 / (N : ℝ)) := mul_le_mul_of_nonneg_left hg hη_pos.le
      _ ≤ η * (8 / Real.sqrt L2) := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
      _ = (ε / 4) * c_win / Real.sqrt L2 := by rw [hη_eq]; ring
  have hfar_bd : (1 / (N : ℝ)) * (∑ m ∈ Finset.range N,
        if ¬ Pnear m then (2 * M_F) * Real.exp (-κ * L2) else 0) ≤
      (ε / 4) * c_win / Real.sqrt L2 := by
    have hsum : (∑ m ∈ Finset.range N, if ¬ Pnear m then (2 * M_F) * Real.exp (-κ * L2) else 0) ≤
        (N : ℝ) * (2 * M_F * Real.exp (-κ * L2)) := by
      calc _ ≤ ∑ _m ∈ Finset.range N, (2 * M_F * Real.exp (-κ * L2)) :=
            Finset.sum_le_sum fun m _ => by split_ifs <;> first | exact le_rfl | positivity
        _ = _ := by simp
    calc _ ≤ (1 / (N : ℝ)) * ((N : ℝ) * (2 * M_F * Real.exp (-κ * L2))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * M_F * Real.exp (-κ * L2) := by field_simp [hN_pos.ne']
      _ ≤ (ε / 4) * c_win / Real.sqrt L2 := hfar_exp
  calc (x : ℝ) * ((1 / (N : ℝ)) * ‖∑ m ∈ Finset.range N, _‖)
      ≤ (x : ℝ) * ((ε / 4) * c_win / Real.sqrt L2 + (ε / 4) * c_win / Real.sqrt L2) :=
        mul_le_mul_of_nonneg_left (hsplit.trans (add_le_add hnear_bd hfar_bd)) hx_pos.le
    _ = (ε / 2) * ((x : ℝ) * c_win / Real.sqrt L2) := by ring
    _ ≤ (ε / 2) * M_int := mul_le_mul_of_nonneg_left hM_lo (by positivity)

/-! ### 4. Main Unit-Circle Selberg-Delange Coefficient Asymptotic Theorem -/

/-- Uniform central-window coefficient asymptotic for `rWeight flat b` via `KcOmegaSelbergDelange`. -/
theorem selberg_delange_unit_circle_coeff_asymp
    (b : ℤ) (hb : b ≠ 0) (flat : Bool) (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℕ, 16 ≤ x₀ ∧ ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 1 + varpi b ≤ j →
      |((j : ℝ) - 1 - (varpi b : ℝ)) - Real.log (Real.log (x : ℝ))| ≤
        K * Real.sqrt (Real.log (Real.log (x : ℝ))) →
      let L2 : ℝ := Real.log (Real.log (x : ℝ))
      let r' : ℕ := j - 1 - varpi b
      let c_val : ℝ := if flat then flatConst b else 1
      let M_int : ℝ := c_val * (x : ℝ) * Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ)
      |Sb b * (∑ m ∈ Finset.Icc 1 x, if ArithmeticFunction.cardFactors m = j then rWeight flat b m else 0) -
          M_int| ≤ ε * M_int := by
  obtain ⟨K2, C_sd, X0_sd, _, hCsd_pos, hSD_pt⟩ := sd_unit_circle_approx_exists b hb flat
  obtain ⟨M_F, hMF_pos, hF_unif⟩ := sdG_tendsto_and_bound b hb flat
  set c_val : ℝ := if flat then flatConst b else 1
  have hc_pos : 0 < c_val := by
    dsimp only [c_val]; cases flat
    · simp only [Bool.false_eq_true, ↓reduceIte]; norm_num
    · simp only [↓reduceIte]; exact flatConst_pos b
  set c_win : ℝ := c_val * Real.exp (-K ^ 2 - 1) / 2
  have hcwin_pos : 0 < c_win := by dsimp only [c_win]; positivity
  set η : ℝ := ε * c_win / 32
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  obtain ⟨δ, hδ_pos, hδ_le, hF_near⟩ := sdF_continuous_at_one b hb flat η hη_pos
  have hδ_lt_pi2 : δ < Real.pi / 2 := by linarith [Real.pi_gt_three]
  set κ : ℝ := 1 - Real.cos δ
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have h1 := one_sub_cos_ge_sq_div_four hδ_pos.le hδ_lt_pi2.le
    nlinarith
  obtain ⟨L_a, _, hLa⟩ := sd_exp_kappa_threshold hMF_pos hκ_pos hε hcwin_pos
  obtain ⟨L_b, _, hLb⟩ := sd_exp_rem_threshold (b := b) (K2 := K2) hCsd_pos hε hcwin_pos
  set L2_0 : ℝ := max (max (max 16 (4 * K ^ 2)) (max L_a L_b)) (max (16 * Real.log (1 / (c_win * ε / 4) + 2)) 32)
  set x_min : ℕ := max (max 16 (Int.natAbs b + 1)) (max (Nat.ceil (max X0_sd (Real.exp (Real.exp L2_0))) + 2) (Nat.ceil (1 / (ε * c_win) + 100)))
  refine ⟨x_min, (le_max_left 16 _).trans (le_max_left _ _), fun x hx j hj hwin => ?_⟩
  intro L2 r' c_val_s M_int
  have hx16 : 16 ≤ x := ((le_max_left 16 _).trans (le_max_left _ _)).trans hx
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_ge_X0 : X0_sd ≤ (x : ℝ) := by
    have h1 : Nat.ceil (max X0_sd (Real.exp (Real.exp L2_0))) ≤ x := by
      have := ((le_max_left _ _).trans (le_max_right _ _)).trans hx; omega
    exact (le_max_left _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast h1))
  have hx_ge_ee : Real.exp (Real.exp L2_0) ≤ (x : ℝ) := by
    have h1 : Nat.ceil (max X0_sd (Real.exp (Real.exp L2_0))) ≤ x := by
      have := ((le_max_left _ _).trans (le_max_right _ _)).trans hx; omega
    exact (le_max_right _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast h1))
  have hL2_ge : L2_0 ≤ L2 := by
    have h1 : Real.exp L2_0 ≤ Real.log (x : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hx_ge_ee
      rwa [Real.log_exp] at this
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have hL2_16 : 16 ≤ L2 := ((le_max_left 16 _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL2_ge
  have hL2_4K : 4 * K ^ 2 ≤ L2 := ((le_max_right 16 _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL2_ge
  have hL2_La : L_a ≤ L2 := ((le_max_left L_a L_b).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL2_ge
  have hL2_Lb : L_b ≤ L2 := ((le_max_right L_a L_b).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL2_ge
  have hL2_log : 16 * Real.log (1 / (c_win * ε / 4) + 2) ≤ L2 :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL2_ge
  have hL2_pos : 0 < L2 := by linarith
  have hL_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hL_ge_8L2 : 8 * L2 ≤ Real.log (x : ℝ) := by
    have h1 : Real.exp L2 = Real.log (x : ℝ) := Real.exp_log hL_pos
    have h2 : L2 ^ 2 / 2 ≤ Real.exp L2 := by
      have := Real.pow_div_factorial_le_exp L2 hL2_pos.le 2
      simpa [Nat.factorial] using this
    nlinarith [hL2_16]
  have hb_le_x2 : (Int.natAbs b : ℝ) ≤ (x : ℝ) ^ 2 := by
    have h1 : Int.natAbs b ≤ x := by
      have := ((le_max_right 16 _).trans (le_max_left _ _)).trans hx; omega
    have h1R : (Int.natAbs b : ℝ) ≤ (x : ℝ) := by exact_mod_cast h1
    nlinarith [show (1 : ℝ) ≤ (x : ℝ) by exact_mod_cast (by omega : 1 ≤ x)]
  have hr'_cast : (r' : ℝ) = (j : ℝ) - 1 - (varpi b : ℝ) := by
    dsimp only [r']
    have h1 : 1 + varpi b ≤ j := hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hwin_r' : |(r' : ℝ) - L2| ≤ K * Real.sqrt L2 := by rwa [hr'_cast]
  have hM_lo : (x : ℝ) * c_win / Real.sqrt L2 ≤ M_int := by
    have hpoiss := poisson_window_lower_bound hK (max_le hL2_16 hL2_4K) hwin_r'
    dsimp only [M_int, c_val_s, c_win]
    have h1 := mul_le_mul_of_nonneg_left hpoiss (mul_nonneg hc_pos.le hx_pos.le)
    calc (x : ℝ) * (c_val * Real.exp (-K ^ 2 - 1) / 2) / Real.sqrt L2
        = c_val * (x : ℝ) * (Real.exp (-K ^ 2 - 1) / (2 * Real.sqrt L2)) := by ring
      _ ≤ c_val * (x : ℝ) * (Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ)) := h1
      _ = _ := by ring
  set N : ℕ := Nat.ceil (2 * Real.log (x : ℝ) / Real.log 2) + j + 20
  have hN16 : 16 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hjN : j < N := by omega
  have hr'N : r' < N := by dsimp only [r']; omega
  have hN_ge_8L2 : 8 * L2 + 20 ≤ (N : ℝ) := by
    have hlog2_lt1 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
    have h1 : 2 * Real.log (x : ℝ) ≤ 2 * Real.log (x : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ (Real.log_pos (by norm_num))]; nlinarith
    have h2 : (2 * Real.log (x : ℝ) / Real.log 2) ≤ (Nat.ceil (2 * Real.log (x : ℝ) / Real.log 2) : ℝ) :=
      Nat.le_ceil _
    have h3 : (Nat.ceil (2 * Real.log (x : ℝ) / Real.log 2) : ℝ) + 20 ≤ (N : ℝ) := by
      dsimp only [N]; push_cast; linarith
    linarith
  have hLHS_fourier := sd_fourier_lhs_eq b flat (by omega : 1 ≤ N) hjN
    (fun n hn => cardFactors_lt_fourier_order hx16 rfl hn)
  set MainSum : ℂ := (1 / (N : ℂ)) * ∑ m ∈ Finset.range N,
    zetaN N (-(r' : ℤ) * (m : ℤ)) * ((x : ℂ) * Complex.exp ((zetaN N (m : ℤ) - 1) * (L2 : ℂ)) * sdF flat b (zetaN N (m : ℤ)))
  set ConstSum : ℂ := (x : ℂ) * sdF flat b 1 *
    ((1 / (N : ℂ)) * ∑ m ∈ Finset.range N,
      zetaN N (-(r' : ℤ) * (m : ℤ)) * Complex.exp ((zetaN N (m : ℤ) - 1) * (L2 : ℂ)))
  have hMain_rew : MainSum = (1 / (N : ℂ)) * ∑ m ∈ Finset.range N,
      zetaN N (-(j : ℤ) * (m : ℤ)) *
        ((x : ℂ) * Complex.exp ((zetaN N (m : ℤ) - 1) * (L2 : ℂ)) * (zetaN N (m : ℤ)) ^ (varpi b + 1) *
          sdF flat b (zetaN N (m : ℤ))) := by
    dsimp only [MainSum]
    refine congrArg ((1 / (N : ℂ)) * ·) (Finset.sum_congr rfl fun m _ => ?_)
    rw [zetaN_pow]
    have hz : zetaN N (-(j : ℤ) * (m : ℤ)) * zetaN N ((m : ℤ) * ((varpi b + 1 : ℕ) : ℤ)) =
        zetaN N (-(r' : ℤ) * (m : ℤ)) := by
      have hj_eq : (r' : ℤ) = (j : ℤ) - ((varpi b + 1 : ℕ) : ℤ) := by dsimp only [r']; omega
      rw [zetaN_mul]; congr 1; rw [hj_eq]; ring
    calc zetaN N (-(r' : ℤ) * (m : ℤ)) * ((x : ℂ) * Complex.exp ((zetaN N (m : ℤ) - 1) * (L2 : ℂ)) * sdF flat b (zetaN N (m : ℤ)))
        = (zetaN N (-(j : ℤ) * (m : ℤ)) * zetaN N ((m : ℤ) * ((varpi b + 1 : ℕ) : ℤ))) *
            ((x : ℂ) * Complex.exp ((zetaN N (m : ℤ) - 1) * (L2 : ℂ)) * sdF flat b (zetaN N (m : ℤ))) := by rw [hz]
      _ = _ := by ring
  have hE1 : ‖((Sb b * (∑ m ∈ Finset.Icc 1 x,
        if ArithmeticFunction.cardFactors m = j then rWeight flat b m else 0) : ℝ) : ℂ) - MainSum‖ ≤
      (ε / 4) * M_int := by
    rw [hLHS_fourier, hMain_rew, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hsum : ‖∑ m ∈ Finset.range N,
        (zetaN N (-(j : ℤ) * (m : ℤ)) *
            ((Sb b : ℂ) * ∑ n ∈ Finset.Icc 1 x, (rWeight flat b n : ℂ) * (zetaN N (m : ℤ)) ^ ArithmeticFunction.cardFactors n) -
          zetaN N (-(j : ℤ) * (m : ℤ)) *
            ((x : ℂ) * Complex.exp ((zetaN N (m : ℤ) - 1) * (L2 : ℂ)) * (zetaN N (m : ℤ)) ^ (varpi b + 1) *
              sdF flat b (zetaN N (m : ℤ))))‖ ≤
        (N : ℝ) * (Sb b * C_sd * (x : ℝ) * Real.exp (-L2) * L2 ^ K2) := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _m ∈ Finset.range N, (Sb b * C_sd * (x : ℝ) * Real.exp (-L2) * L2 ^ K2) := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [← mul_sub, norm_mul, norm_zetaN, one_mul]
            exact hSD_pt x hx16 hx_ge_X0 hb_le_x2 hL2_pos (zetaN N (m : ℤ)) (norm_zetaN N (m : ℤ))
        _ = _ := by simp
    have hstep := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
    have hcancel : (1 / (N : ℝ)) * ((N : ℝ) * (Sb b * C_sd * (x : ℝ) * Real.exp (-L2) * L2 ^ K2)) =
        (x : ℝ) * (Sb b * C_sd * Real.exp (-L2) * L2 ^ K2) := by field_simp [hN_pos.ne']
    have hbd := mul_le_mul_of_nonneg_left (hLb L2 hL2_Lb) hx_pos.le
    calc _ ≤ (x : ℝ) * (Sb b * C_sd * Real.exp (-L2) * L2 ^ K2) := by linarith
      _ ≤ (x : ℝ) * ((ε / 4) * c_win / Real.sqrt L2) := hbd
      _ = (ε / 4) * ((x : ℝ) * c_win / Real.sqrt L2) := by ring
      _ ≤ (ε / 4) * M_int := mul_le_mul_of_nonneg_left hM_lo (by positivity)
  have hE2 : ‖ConstSum - (M_int : ℂ)‖ ≤ (ε / 4) * M_int :=
    sd_aliasing_err_bound hb flat hx_pos (by omega) hr'N hL2_16 hε hcwin_pos hN_ge_8L2 hL2_log hM_lo rfl
  have hE3 : ‖MainSum - ConstSum‖ ≤ (ε / 2) * M_int :=
    sd_variation_err_bound flat hx_pos hN16 hL2_16 hε hcwin_pos hMF_pos hδ_pos hδ_lt_pi2 rfl hN_ge_8L2
      (fun ξ hξ => (hF_unif ξ hξ).2) hF_near (hLa L2 hL2_La) hM_lo
  have hC_tot : ‖((Sb b * (∑ m ∈ Finset.Icc 1 x,
        if ArithmeticFunction.cardFactors m = j then rWeight flat b m else 0) : ℝ) : ℂ) - (M_int : ℂ)‖ ≤
      ε * M_int := by
    have hdecomp : ((Sb b * (∑ m ∈ Finset.Icc 1 x,
          if ArithmeticFunction.cardFactors m = j then rWeight flat b m else 0) : ℝ) : ℂ) - (M_int : ℂ) =
        (((Sb b * (∑ m ∈ Finset.Icc 1 x,
          if ArithmeticFunction.cardFactors m = j then rWeight flat b m else 0) : ℝ) : ℂ) - MainSum) +
        (MainSum - ConstSum) + (ConstSum - (M_int : ℂ)) := by ring
    rw [hdecomp]
    calc _ ≤ ‖(((Sb b * (∑ m ∈ Finset.Icc 1 x,
            if ArithmeticFunction.cardFactors m = j then rWeight flat b m else 0) : ℝ) : ℂ) - MainSum) +
            (MainSum - ConstSum)‖ + ‖ConstSum - (M_int : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖((Sb b * (∑ m ∈ Finset.Icc 1 x,
            if ArithmeticFunction.cardFactors m = j then rWeight flat b m else 0) : ℝ) : ℂ) - MainSum‖ +
          ‖MainSum - ConstSum‖ + ‖ConstSum - (M_int : ℂ)‖ := by
            linarith [norm_add_le
              (((Sb b * (∑ m ∈ Finset.Icc 1 x,
                if ArithmeticFunction.cardFactors m = j then rWeight flat b m else 0) : ℝ) : ℂ) - MainSum)
              (MainSum - ConstSum)]
      _ ≤ ε * M_int := by linarith [hE1, hE2, hE3]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hC_tot
  exact hC_tot

end

end KcOmegaWindowPoisson

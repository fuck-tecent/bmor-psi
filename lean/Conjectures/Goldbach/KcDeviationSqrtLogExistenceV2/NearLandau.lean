import Mathlib

-- Discrete first derivative estimate from RichertNearDiagonalPrimePairs by haor.

open Finset
namespace KcCriticalNearLandau

noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

lemma e_zero : e 0 = 1 := by
  simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma e_sub (x y : ℝ) : e (x - y) = e x * (e y)⁻¹ := by
  simp only [e, Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv]

lemma e_neg (x : ℝ) : e (-x) = (e x)⁻¹ := by
  simp only [e, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, h, Complex.norm_exp_ofReal_mul_I]

lemma star_e (x : ℝ) : star (e x) = e (-x) := by
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (2 * Real.pi * Complex.I * (-x : ℝ)) = -(((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [e, e, h, h2, Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) :=
  star_e x

lemma e_eq_cos_add_sin_mul_I (x : ℝ) :
    e x = (Real.cos (2 * Real.pi * x) : ℂ) + (Real.sin (2 * Real.pi * x) : ℂ) * Complex.I := by
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

noncomputable def cotCoeff (θ : ℝ) : ℂ :=
  (-1 / 2 : ℂ) - (Complex.I / 2) * ((Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) : ℝ) : ℂ)

lemma sin_pi_pos_and_ge {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) :
    2 * θ ≤ Real.sin (Real.pi * θ) ∧ 0 < Real.sin (Real.pi * θ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hbound : 0 ≤ Real.pi * θ ∧ Real.pi * θ ≤ Real.pi / 2 := ⟨by positivity, by nlinarith⟩
  have hge := Real.mul_le_sin hbound.1 hbound.2
  have h2 : 2 / Real.pi * (Real.pi * θ) = 2 * θ := by field_simp [hpi.ne']
  rw [h2] at hge
  exact ⟨hge, by linarith⟩

lemma cotCoeff_mul_e_sub_one {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) :
    cotCoeff θ * (e θ - 1) = 1 := by
  have hsin : Real.sin (Real.pi * θ) ≠ 0 := (sin_pi_pos_and_ge h0 h1).2.ne'
  have hcos2 : Real.cos (2 * Real.pi * θ) = 1 - 2 * Real.sin (Real.pi * θ) ^ 2 := by
    have : 2 * Real.pi * θ = 2 * (Real.pi * θ) := by ring
    rw [this, Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * θ)]
  have hsin2 : Real.sin (2 * Real.pi * θ) = 2 * Real.sin (Real.pi * θ) * Real.cos (Real.pi * θ) := by
    have : 2 * Real.pi * θ = 2 * (Real.pi * θ) := by ring
    rw [this, Real.sin_two_mul]
  rw [cotCoeff, e_eq_cos_add_sin_mul_I, hcos2, hsin2]
  have hcs : (Real.sin (Real.pi * θ) : ℂ) ^ 2 + (Real.cos (Real.pi * θ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (Real.pi * θ)
  have hsinC : (Real.sin (Real.pi * θ) : ℂ) ≠ 0 := by exact_mod_cast hsin
  set s : ℂ := (Real.sin (Real.pi * θ) : ℂ)
  set c : ℂ := (Real.cos (Real.pi * θ) : ℂ)
  have hdiv : ((Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) : ℝ) : ℂ) = c / s := by
    simp only [Complex.ofReal_div, s, c]
  have h1c : ((1 - 2 * Real.sin (Real.pi * θ) ^ 2 : ℝ) : ℂ) = 1 - 2 * s ^ 2 := by
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_pow, s]
  have h2c : ((2 * Real.sin (Real.pi * θ) * Real.cos (Real.pi * θ) : ℝ) : ℂ) = 2 * s * c := by
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, s, c]
  rw [hdiv, h1c, h2c]
  field_simp [hsinC]
  linear_combination 2 * s * hcs - 2 * s * c ^ 2 * Complex.I_sq

lemma norm_cotCoeff_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) :
    ‖cotCoeff θ‖ ≤ 1 / (4 * θ) := by
  have ⟨hge, hsinpos⟩ := sin_pi_pos_and_ge h0 h1
  set t : ℝ := Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ)
  have hsq : ‖cotCoeff θ‖ ^ 2 = 1 / (4 * Real.sin (Real.pi * θ) ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (cotCoeff θ).re = -1 / 2 := by
      change ((-1 / 2 : ℂ) - (Complex.I / 2) * (t : ℂ)).re = -1 / 2
      simp [Complex.sub_re, Complex.mul_re]
    have him : (cotCoeff θ).im = -t / 2 := by
      change ((-1 / 2 : ℂ) - (Complex.I / 2) * (t : ℂ)).im = -t / 2
      simp [Complex.sub_im, Complex.mul_im]
      ring
    rw [hre, him]
    dsimp [t]
    have hcs := Real.sin_sq_add_cos_sq (Real.pi * θ)
    field_simp [hsinpos.ne']
    nlinarith
  have hnorm : ‖cotCoeff θ‖ = 1 / (2 * Real.sin (Real.pi * θ)) := by
    have hnonneg : (0 : ℝ) ≤ 1 / (2 * Real.sin (Real.pi * θ)) := by positivity
    have hsq2 : (1 / (2 * Real.sin (Real.pi * θ))) ^ 2 = 1 / (4 * Real.sin (Real.pi * θ) ^ 2) := by
      ring
    nlinarith [norm_nonneg (cotCoeff θ)]
  rw [hnorm]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma cot_anti {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁) (hle : θ₁ ≤ θ₂) (h1 : θ₂ ≤ 1 / 2) :
    Real.cos (Real.pi * θ₂) / Real.sin (Real.pi * θ₂) ≤
      Real.cos (Real.pi * θ₁) / Real.sin (Real.pi * θ₁) := by
  have hs1 := (sin_pi_pos_and_ge h0 (hle.trans h1)).2
  have hs2 := (sin_pi_pos_and_ge (h0.trans_le hle) h1).2
  have hc1 : 0 ≤ Real.cos (Real.pi * θ₁) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hc2 : 0 ≤ Real.cos (Real.pi * θ₂) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hsin_le : Real.sin (Real.pi * θ₁) ≤ Real.sin (Real.pi * θ₂) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hcos_le : Real.cos (Real.pi * θ₂) ≤ Real.cos (Real.pi * θ₁) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [div_le_div_iff₀ hs2 hs1]
  nlinarith

lemma norm_cotCoeff_sub {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁) (hle : θ₁ ≤ θ₂) (h1 : θ₂ ≤ 1 / 2) :
    ‖cotCoeff θ₁ - cotCoeff θ₂‖ =
      (1 / 2) * (Real.cos (Real.pi * θ₁) / Real.sin (Real.pi * θ₁) -
        Real.cos (Real.pi * θ₂) / Real.sin (Real.pi * θ₂)) := by
  have hdiff : cotCoeff θ₁ - cotCoeff θ₂ =
      (-Complex.I / 2) * (((Real.cos (Real.pi * θ₁) / Real.sin (Real.pi * θ₁) -
        Real.cos (Real.pi * θ₂) / Real.sin (Real.pi * θ₂) : ℝ)) : ℂ) := by
    simp only [cotCoeff]; push_cast; ring
  rw [hdiff, norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (cot_anti h0 hle h1))]

lemma sum_by_parts_range (c a : ℕ → ℂ) (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ range m, c k * (a (k + 1) - a k) =
      c (m - 1) * a m - c 0 * a 0 - ∑ k ∈ range (m - 1), (c (k + 1) - c k) * a (k + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp; ring
    · have hm1 : 1 ≤ m := by omega
      rw [sum_range_succ, ih hm1]
      have hsub : m + 1 - 1 = m := by omega
      have hrange : range m = insert (m - 1) (range (m - 1)) := by
        ext x; simp only [mem_range, mem_insert]; omega
      rw [hsub, hrange, sum_insert (by simp)]
      have hm_eq : m - 1 + 1 = m := by omega
      rw [hm_eq]
      ring

lemma kusmin_landau (φ : ℕ → ℝ) (M : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hlo : ∀ k, k + 1 < M → δ ≤ φ (k + 1) - φ k)
    (hhi : ∀ k, k + 1 < M → φ (k + 1) - φ k ≤ 1 / 2)
    (hanti : ∀ k, k + 2 < M → φ (k + 2) - φ (k + 1) ≤ φ (k + 1) - φ k) :
    ‖∑ k ∈ range M, e (φ k)‖ ≤ 2 / δ := by
  by_cases hM : M ≤ 1
  · interval_cases M
    · simp; positivity
    · simp only [range_one, sum_singleton, norm_e]
      rw [le_div_iff₀ hδ0]; linarith
  · have hM2 : 2 ≤ M := by omega
    have hsplit : ∑ k ∈ range M, e (φ k) =
        (∑ k ∈ range (M - 1), e (φ k)) + e (φ (M - 1)) := by
      have : M = (M - 1) + 1 := by omega
      conv_lhs => rw [this, sum_range_succ]
    rw [hsplit]
    let Δ : ℕ → ℝ := fun k => φ (k + 1) - φ k
    let c : ℕ → ℂ := fun k => cotCoeff (Δ k)
    have hrewrite : ∑ k ∈ range (M - 1), e (φ k) =
        ∑ k ∈ range (M - 1), c k * (e (φ (k + 1)) - e (φ k)) := by
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      have hk1 : k + 1 < M := by omega
      have hfac : e (φ (k + 1)) - e (φ k) = e (φ k) * (e (Δ k) - 1) := by
        rw [mul_sub, mul_one, ← e_add]; congr 2; dsimp [Δ]; ring
      rw [hfac, ← mul_assoc, mul_comm (c k), mul_assoc,
        cotCoeff_mul_e_sub_one (lt_of_lt_of_le hδ0 (hlo k hk1)) (hhi k hk1), mul_one]
    have hsbp := sum_by_parts_range c (fun k => e (φ k)) (M - 1) (by omega)
    have hmain : ‖∑ k ∈ range (M - 1), e (φ k)‖ ≤ 3 / (4 * δ) := by
      rw [hrewrite, hsbp]
      have h1 : ‖c (M - 1 - 1) * e (φ (M - 1))‖ ≤ 1 / (4 * δ) := by
        rw [norm_mul, norm_e, mul_one]
        have hk1 : M - 1 - 1 + 1 < M := by omega
        calc ‖c (M - 1 - 1)‖
            ≤ 1 / (4 * Δ (M - 1 - 1)) :=
              norm_cotCoeff_le (lt_of_lt_of_le hδ0 (hlo _ hk1)) (hhi _ hk1)
          _ ≤ 1 / (4 * δ) := one_div_le_one_div_of_le (by positivity) (by linarith [hlo _ hk1])
      have h2 : ‖c 0 * e (φ 0)‖ ≤ 1 / (4 * δ) := by
        rw [norm_mul, norm_e, mul_one]
        have hk1 : 0 + 1 < M := by omega
        calc ‖c 0‖
            ≤ 1 / (4 * Δ 0) :=
              norm_cotCoeff_le (lt_of_lt_of_le hδ0 (hlo 0 hk1)) (hhi 0 hk1)
          _ ≤ 1 / (4 * δ) := one_div_le_one_div_of_le (by positivity) (by linarith [hlo 0 hk1])
      have h3 : ‖∑ k ∈ range (M - 1 - 1), (c (k + 1) - c k) * e (φ (k + 1))‖ ≤ 1 / (4 * δ) := by
        let cotv : ℕ → ℝ := fun k => Real.cos (Real.pi * Δ k) / Real.sin (Real.pi * Δ k)
        calc ‖∑ k ∈ range (M - 1 - 1), (c (k + 1) - c k) * e (φ (k + 1))‖
            ≤ ∑ k ∈ range (M - 1 - 1), ‖(c (k + 1) - c k) * e (φ (k + 1))‖ := norm_sum_le _ _
          _ = ∑ k ∈ range (M - 1 - 1), (1 / 2) * (cotv (k + 1) - cotv k) := by
              refine sum_congr rfl fun k hk => ?_
              rw [mem_range] at hk
              rw [norm_mul, norm_e, mul_one]
              exact norm_cotCoeff_sub (lt_of_lt_of_le hδ0 (hlo (k + 1) (by omega)))
                (hanti k (by omega)) (hhi k (by omega))
          _ = (1 / 2) * ∑ k ∈ range (M - 1 - 1), (cotv (k + 1) - cotv k) := by rw [← mul_sum]
          _ = (1 / 2) * (cotv (M - 1 - 1) - cotv 0) := by rw [sum_range_sub]
          _ ≤ (1 / 2) * cotv (M - 1 - 1) := by
              have h0_nn : 0 ≤ cotv 0 := by
                have hk1 : 0 + 1 < M := by omega
                have hs := (sin_pi_pos_and_ge (lt_of_lt_of_le hδ0 (hlo 0 hk1)) (hhi 0 hk1)).2
                have hc : 0 ≤ Real.cos (Real.pi * Δ 0) :=
                  Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hlo 0 hk1],
                    by nlinarith [Real.pi_pos, hhi 0 hk1]⟩
                exact div_nonneg hc hs.le
              linarith
          _ ≤ 1 / (4 * δ) := by
              have hk1 : M - 1 - 1 + 1 < M := by omega
              have hge := (sin_pi_pos_and_ge (lt_of_lt_of_le hδ0 (hlo _ hk1)) (hhi _ hk1)).1
              have hspos := (sin_pi_pos_and_ge (lt_of_lt_of_le hδ0 (hlo _ hk1)) (hhi _ hk1)).2
              have hcos_le : Real.cos (Real.pi * Δ (M - 1 - 1)) ≤ 1 := Real.cos_le_one _
              have hcot : cotv (M - 1 - 1) ≤ 1 / (2 * δ) := by
                dsimp [cotv]
                rw [div_le_div_iff₀ hspos (by positivity)]
                nlinarith [hlo (M - 1 - 1) hk1]
              have hhalf : (1 / 2 : ℝ) * (1 / (2 * δ)) = 1 / (4 * δ) := by ring
              linarith
      calc ‖c (M - 1 - 1) * e (φ (M - 1)) - c 0 * e (φ 0) -
              ∑ k ∈ range (M - 1 - 1), (c (k + 1) - c k) * e (φ (k + 1))‖
          ≤ ‖c (M - 1 - 1) * e (φ (M - 1)) - c 0 * e (φ 0)‖ +
              ‖∑ k ∈ range (M - 1 - 1), (c (k + 1) - c k) * e (φ (k + 1))‖ := norm_sub_le _ _
        _ ≤ ‖c (M - 1 - 1) * e (φ (M - 1))‖ + ‖c 0 * e (φ 0)‖ +
              ‖∑ k ∈ range (M - 1 - 1), (c (k + 1) - c k) * e (φ (k + 1))‖ := by
              linarith [norm_sub_le (c (M - 1 - 1) * e (φ (M - 1))) (c 0 * e (φ 0))]
        _ ≤ 1 / (4 * δ) + 1 / (4 * δ) + 1 / (4 * δ) := by linarith
        _ = 3 / (4 * δ) := by ring
    have hlast : ‖e (φ (M - 1))‖ = 1 := norm_e _
    have h1le : (1 : ℝ) ≤ 1 / (2 * δ) := by rw [le_div_iff₀ (by positivity)]; linarith
    have htri := norm_add_le (∑ k ∈ range (M - 1), e (φ k)) (e (φ (M - 1)))
    have hcomb : 3 / (4 * δ) + 1 / (2 * δ) ≤ 2 / δ := by
      have : 3 / (4 * δ) + 1 / (2 * δ) = 5 / (4 * δ) := by ring
      rw [this, div_le_div_iff₀ (by positivity) hδ0]
      linarith

    linarith

end KcCriticalNearLandau

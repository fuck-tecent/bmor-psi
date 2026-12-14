import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRayClassRieszError

/-!
# Module 66c: Uniform Quantitative Prime Ideal Theorem for Ray-Class Grossencharacters

Applies twice finite-differencing to the uniform Riesz-2 error bound from
`CubicRayClassRieszError` and Abel summation to prove:
- `cubicTheta_quant_asymptotic`
- `rayTheta_quant_uniform`
- `rayPi_quant_nontrivial`
- `rayPi_short_interval_trivial`
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators MeasureTheory
open scoped Classical Real FourierTransform

noncomputable section

/-! ### 4. Twice Finite-Differencing → Uniform Quantitative PIT for `rayTheta` and `rayPi` -/

/-- Elementary 4-case second finite-difference inequality for `phi(u) = (1/2) * max(u, 0)^2`:
    for any `t : ℝ` and `Δ > 0`, `Δ^2 * 1_{0 ≤ t} ≤ phi(t + 2Δ) - 2*phi(t + Δ) + phi(t)`. -/
private lemma riesz2_kernel_fwd_diff_ge (t : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    (if 0 ≤ t then Δ ^ 2 else 0) ≤
      (1 / 2) * (max (t + 2 * Δ) 0) ^ 2 - 2 * ((1 / 2) * (max (t + Δ) 0) ^ 2) +
        (1 / 2) * (max t 0) ^ 2 := by
  by_cases h0 : 0 ≤ t
  · simp only [h0, ↓reduceIte, max_eq_left h0, max_eq_left (by linarith : 0 ≤ t + Δ),
      max_eq_left (by linarith : 0 ≤ t + 2 * Δ)]
    linarith
  · simp only [h0, ↓reduceIte, max_eq_right (le_of_not_ge h0)]
    by_cases h1 : 0 ≤ t + Δ
    · rw [max_eq_left h1, max_eq_left (by linarith : 0 ≤ t + 2 * Δ)]
      nlinarith
    · rw [max_eq_right (le_of_not_ge h1)]
      by_cases h2 : 0 ≤ t + 2 * Δ
      · rw [max_eq_left h2]; nlinarith
      · rw [max_eq_right (le_of_not_ge h2)]; norm_num

/-- Elementary 4-case backward second finite-difference inequality for `phi(u) = (1/2) * max(u, 0)^2`:
    for any `t : ℝ` and `Δ > 0`, `phi(t) - 2*phi(t - Δ) + phi(t - 2Δ) ≤ Δ^2 * 1_{0 ≤ t}`. -/
private lemma riesz2_kernel_bwd_diff_le (t : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    (1 / 2) * (max t 0) ^ 2 - 2 * ((1 / 2) * (max (t - Δ) 0) ^ 2) +
      (1 / 2) * (max (t - 2 * Δ) 0) ^ 2 ≤
      if 0 ≤ t then Δ ^ 2 else 0 := by
  by_cases h0 : 0 ≤ t
  · simp only [h0, ↓reduceIte, max_eq_left h0]
    by_cases h1 : 0 ≤ t - Δ
    · rw [max_eq_left h1]
      by_cases h2 : 0 ≤ t - 2 * Δ
      · rw [max_eq_left h2]; linarith
      · rw [max_eq_right (le_of_not_ge h2)]; nlinarith
    · rw [max_eq_right (le_of_not_ge h1), max_eq_right (by linarith : t - 2 * Δ ≤ 0)]
      nlinarith
  · simp only [h0, ↓reduceIte, max_eq_right (le_of_not_ge h0),
      max_eq_right (by linarith : t - Δ ≤ 0), max_eq_right (by linarith : t - 2 * Δ ≤ 0)]
    norm_num

/-- Second finite-difference sandwich for any nonnegative real step sum `S(X) = ∑_{1 ≤ n ≤ X} a(n)`
    and its 2nd Riesz mean `R₂(X) = (1/2) * ∑_{1 ≤ n ≤ X} a(n) * (X - n)^2`. -/
private lemma riesz2_second_diff_sandwich (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    {X Δ : ℝ} (hΔ : 0 < Δ) (hX : 2 * Δ ≤ X) :
    ((1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n * (X - (n : ℝ)) ^ 2) -
      2 * ((1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊X - Δ⌋₊, a n * (X - Δ - (n : ℝ)) ^ 2) +
      ((1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊X - 2 * Δ⌋₊, a n * (X - 2 * Δ - (n : ℝ)) ^ 2) ≤
      Δ ^ 2 * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n) ∧
    Δ ^ 2 * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n) ≤
      ((1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊X + 2 * Δ⌋₊, a n * (X + 2 * Δ - (n : ℝ)) ^ 2) -
      2 * ((1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊X + Δ⌋₊, a n * (X + Δ - (n : ℝ)) ^ 2) +
      ((1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n * (X - (n : ℝ)) ^ 2) := by
  have hrewrite : ∀ (Y : ℝ) (N : ℕ), 0 ≤ Y → ⌊Y⌋₊ ≤ N →
      (1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n * (Y - (n : ℝ)) ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, a n * ((1 / 2) * (max (Y - (n : ℝ)) 0) ^ 2) := by
    intro Y N hY hYN
    rw [Finset.mul_sum]
    have hsub : Finset.Icc 1 ⌊Y⌋₊ ⊆ Finset.Icc 1 N := fun n hn => by
      simp only [Finset.mem_Icc] at hn ⊢; exact ⟨hn.1, le_trans hn.2 hYN⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hle : (n : ℝ) ≤ Y := (Nat.le_floor_iff hY).mp (Finset.mem_Icc.mp hn).2
      rw [max_eq_left (by linarith)]; ring
    · intro n hn hnot
      have hgt : Y < (n : ℝ) := by
        by_contra hle; push_neg at hle
        exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Nat.le_floor_iff hY).mpr hle⟩)
      rw [max_eq_right (by linarith)]; ring
  constructor
  · set N : ℕ := ⌊X⌋₊
    rw [hrewrite X N (by linarith) le_rfl,
      hrewrite (X - Δ) N (by linarith) (Nat.floor_mono (by linarith)),
      hrewrite (X - 2 * Δ) N (by linarith) (Nat.floor_mono (by linarith)),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    have hle : (n : ℝ) ≤ X := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hn).2
    have hkern := riesz2_kernel_bwd_diff_le (X - (n : ℝ)) hΔ
    simp only [show 0 ≤ X - (n : ℝ) by linarith, ↓reduceIte] at hkern
    have hmul := mul_le_mul_of_nonneg_left hkern (ha n)
    have h1 : X - (n : ℝ) - Δ = X - Δ - (n : ℝ) := by ring
    have h2 : X - (n : ℝ) - 2 * Δ = X - 2 * Δ - (n : ℝ) := by ring
    rw [h1, h2] at hmul
    linarith
  · set N : ℕ := ⌊X + 2 * Δ⌋₊
    rw [hrewrite (X + 2 * Δ) N (by linarith) le_rfl,
      hrewrite (X + Δ) N (by linarith) (Nat.floor_mono (by linarith)),
      hrewrite X N (by linarith) (Nat.floor_mono (by linarith)),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hS_rew : ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, Δ ^ 2 * a n =
        ∑ n ∈ Finset.Icc 1 N, a n * (if 0 ≤ X - (n : ℝ) then Δ ^ 2 else 0) := by
      have hsub : Finset.Icc 1 ⌊X⌋₊ ⊆ Finset.Icc 1 N := fun n hn => by
        simp only [Finset.mem_Icc] at hn ⊢
        exact ⟨hn.1, le_trans hn.2 (Nat.floor_mono (by linarith))⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hle : (n : ℝ) ≤ X := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hn).2
        simp [show 0 ≤ X - (n : ℝ) by linarith, mul_comm]
      · intro n hn hnot
        have hgt : X < (n : ℝ) := by
          by_contra hle; push_neg at hle
          exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Nat.le_floor_iff (by linarith)).mpr hle⟩)
        simp [show ¬ (0 ≤ X - (n : ℝ)) by linarith]
    rw [hS_rew]
    refine Finset.sum_le_sum fun n _ => ?_
    have hkern := riesz2_kernel_fwd_diff_ge (X - (n : ℝ)) hΔ
    have hmul := mul_le_mul_of_nonneg_left hkern (ha n)
    have h1 : X - (n : ℝ) + Δ = X + Δ - (n : ℝ) := by ring
    have h2 : X - (n : ℝ) + 2 * Δ = X + 2 * Δ - (n : ℝ) := by ring
    rw [h1, h2] at hmul
    linarith

/-- Quantitative Prime Ideal Theorem for `cubicTheta X = rayTheta (RayChar.trivial 1) 0 0 X`:
    `|cubicTheta X - X| <= C * X / (log X)^10`. -/
theorem cubicTheta_quant_asymptotic :
    ∃ (C_th X₁ : ℝ), 0 < C_th ∧ 16 ≤ X₁ ∧
      ∀ X : ℝ, X₁ ≤ X → |cubicTheta X - X| ≤ C_th * X / (Real.log X) ^ 10 := by
  obtain ⟨C_R, X₀, hCR_pos, hX0_ge16, hR⟩ := rayRiesz2_uniform_error (M := 1) le_rfl
  set X₁ : ℝ := max (2 * X₀) (Real.exp 4)
  refine ⟨(10 : ℝ) ^ 10 + 16 * C_R + 2, X₁, by positivity,
    by linarith [le_max_left (2 * X₀) (Real.exp 4)], fun X hX => ?_⟩
  have hX_ge2X0 : 2 * X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hL_ge4 : 4 ≤ Real.log X := by
    rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) (le_trans (le_max_right _ _) hX)
  set L : ℝ := Real.log X
  have hL_pos : 0 < L := by linarith
  have hX_pos : 0 < X := by linarith
  set Δ : ℝ := X / L ^ 12
  have hΔ_pos : 0 < Δ := by positivity
  have hL12_ge4 : (4 : ℝ) ≤ L ^ 12 := by
    calc (4 : ℝ) ≤ L := hL_ge4
      _ = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2Δ_le : 2 * Δ ≤ X / 2 := by
    dsimp only [Δ]; rw [show 2 * (X / L ^ 12) = X * (2 / L ^ 12) by ring]
    have : 2 / L ^ 12 ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have hR_real : ∀ Y : ℝ,
      (1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ)) * (Y - (n : ℝ)) ^ 2 =
      (rayRiesz2 (RayChar.trivial 1) 0 0 Y).re := by
    intro Y
    unfold rayRiesz2
    have hrc : ∀ n : ℕ, rayPrimeCoeff (RayChar.trivial 1) 0 0 n = (primeIdealNormCount n : ℂ) := by
      intro n; unfold rayPrimeCoeff primeIdealNormCount
      have h1 : ∀ p ∈ primeIdealNormFinset n, rayGrossenchar (RayChar.trivial 1) 0 0 p = 1 := by
        intro p hp
        simp only [primeIdealNormFinset, Finset.mem_filter] at hp
        have hp0 : p ≠ 0 := hp.2.ne_zero
        simp [rayGrossenchar, RayChar.trivial, thetaOf, deltaOf, grossencharReal, hp0]
        intro h; norm_num at h
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hrc]
    have hcast : (1 / 2 : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        (primeIdealNormCount n : ℂ) * (Real.log (n : ℝ) : ℂ) * (((Y - (n : ℝ)) : ℝ) : ℂ) ^ 2 =
        (((1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
          ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ)) * (Y - (n : ℝ)) ^ 2 : ℝ) : ℂ) := by
      push_cast; simp [mul_assoc]
    rw [hcast, Complex.ofReal_re]
  have ha_nn : ∀ n : ℕ, 0 ≤ (primeIdealNormCount n : ℝ) * Real.log (n : ℝ) := fun n => by
    by_cases hn0 : n = 0
    · subst hn0; simp [primeIdealNormCount_zero]
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
  have hsand := riesz2_second_diff_sandwich (X := X) (fun n => (primeIdealNormCount n : ℝ) * Real.log (n : ℝ))
    ha_nn hΔ_pos (by linarith)
  simp_rw [hR_real] at hsand
  have hS_eq : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (primeIdealNormCount n : ℝ) * Real.log (n : ℝ)) = cubicTheta X := rfl
  rw [hS_eq] at hsand
  have hf_err : ∀ Y : ℝ, X - 2 * Δ ≤ Y → Y ≤ X + 2 * Δ →
      |(rayRiesz2 (RayChar.trivial 1) 0 0 Y).re - (Y - 1) ^ 3 / 6| ≤
        4 * C_R * X ^ 3 / L ^ 38 := by
    intro Y hY_lo hY_hi
    have hY_geX0 : X₀ ≤ Y := by linarith
    have hnot : ¬ ((RayChar.trivial 1).isNontrivial ∨ ((0 : ℤ), (0 : ℤ)) ≠ (0, 0)) := by
      simp [RayChar.isNontrivial, RayChar.trivial]
    have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
    have h1 := hR (RayChar.trivial 1) 0 0 Y hY_geX0
      (by simp; exact pow_nonneg hlogY_nn 5) (by simp; exact pow_nonneg hlogY_nn 5)
    simp only [hnot, ↓reduceIte] at h1
    have hre : |(rayRiesz2 (RayChar.trivial 1) 0 0 Y).re - (Y - 1) ^ 3 / 6| ≤
        ‖rayRiesz2 (RayChar.trivial 1) 0 0 Y - (((Y - 1) ^ 3 / 6 : ℝ) : ℂ)‖ := by
      have h := Complex.abs_re_le_norm (rayRiesz2 (RayChar.trivial 1) 0 0 Y - (((Y - 1) ^ 3 / 6 : ℝ) : ℂ))
      rwa [Complex.sub_re, Complex.ofReal_re] at h
    have hY_le2 : Y ≤ (5 / 4) * X := by
      have h1' : 2 * Δ ≤ X / 4 := by
        dsimp only [Δ]; rw [show 2 * (X / L ^ 12) = X * (2 / L ^ 12) by ring]
        have hL12_8 : (8 : ℝ) ≤ L ^ 12 := by
          calc (8 : ℝ) ≤ 4 ^ 2 := by norm_num
            _ ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL_ge4 2
            _ ≤ L ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have : 2 / L ^ 12 ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        nlinarith
      linarith
    have hY3 : Y ^ 3 ≤ 2 * X ^ 3 := by
      calc Y ^ 3 ≤ ((5 / 4) * X) ^ 3 := pow_le_pow_left₀ (by linarith) hY_le2 3
        _ = (125 / 64) * X ^ 3 := by ring
        _ ≤ 2 * X ^ 3 := by nlinarith [pow_pos hX_pos 3]
    have hlogY_ge : (99 / 100) * L ≤ Real.log Y := by
      have hL12_big : (400 : ℝ) ≤ L ^ 12 := by
        calc (400 : ℝ) ≤ 4 ^ 5 := by norm_num
          _ ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) hL_ge4 5
          _ ≤ L ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hrat : (99 / 100 : ℝ) ≤ Y / X := by
        rw [le_div_iff₀ hX_pos]
        have : 2 * Δ ≤ X / 100 := by
          dsimp only [Δ]; rw [show 2 * (X / L ^ 12) = X * (2 / L ^ 12) by ring]
          have : 2 / L ^ 12 ≤ 1 / 100 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          nlinarith
        linarith
      have hlog_rat : -(1 / 50 : ℝ) ≤ Real.log (Y / X) := by
        have hinv : Real.log (X / Y) ≤ X / Y - 1 := Real.log_le_sub_one_of_pos (div_pos hX_pos (by linarith))
        have hXY : X / Y ≤ 100 / 99 := by
          rw [div_le_iff₀ (by linarith)]; linarith [(le_div_iff₀ hX_pos).mp hrat]
        have hneg : Real.log (Y / X) = -Real.log (X / Y) := by
          rw [← Real.log_inv, inv_div]
        linarith
      rw [Real.log_div (by linarith) hX_pos.ne'] at hlog_rat
      linarith
    have hpow99 : (1 / 2 : ℝ) * L ^ 38 ≤ (Real.log Y) ^ 38 := by
      have h99 : (1 / 2 : ℝ) ≤ (99 / 100 : ℝ) ^ 38 := by
        have hb := one_add_mul_le_pow (a := (-1 / 100 : ℝ)) (by norm_num) 38
        have h1 : (1 : ℝ) + (-1 / 100) = 99 / 100 := by norm_num
        rw [h1] at hb; linarith
      calc (1 / 2 : ℝ) * L ^ 38 ≤ (99 / 100 : ℝ) ^ 38 * L ^ 38 :=
            mul_le_mul_of_nonneg_right h99 (by positivity)
        _ = ((99 / 100) * L) ^ 38 := (mul_pow (99 / 100 : ℝ) L 38).symm
        _ ≤ (Real.log Y) ^ 38 := pow_le_pow_left₀ (by positivity) hlogY_ge 38
    calc |(rayRiesz2 (RayChar.trivial 1) 0 0 Y).re - (Y - 1) ^ 3 / 6|
        ≤ C_R * Y ^ 3 / (Real.log Y) ^ 38 := hre.trans h1
      _ ≤ C_R * (2 * X ^ 3) / ((1 / 2) * L ^ 38) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hY3 hCR_pos.le) (by positivity) hpow99
      _ = 4 * C_R * X ^ 3 / L ^ 38 := by ring
  have he0 := hf_err X (by linarith) (by linarith)
  have he1 := hf_err (X + Δ) (by linarith) (by linarith)
  have he2 := hf_err (X + 2 * Δ) (by linarith) le_rfl
  have hem1 := hf_err (X - Δ) (by linarith) (by linarith)
  have hem2 := hf_err (X - 2 * Δ) le_rfl (by linarith)
  have hpoly_fwd : ((X + 2 * Δ - 1) ^ 3 / 6) - 2 * ((X + Δ - 1) ^ 3 / 6) + ((X - 1) ^ 3 / 6) =
      Δ ^ 2 * (X - 1 + Δ) := by ring
  have hpoly_bwd : ((X - 1) ^ 3 / 6) - 2 * ((X - Δ - 1) ^ 3 / 6) + ((X - 2 * Δ - 1) ^ 3 / 6) =
      Δ ^ 2 * (X - 1 - Δ) := by ring
  have h4err : 4 * (4 * C_R * X ^ 3 / L ^ 38) = 16 * C_R * X ^ 3 / L ^ 38 := by ring
  have hupper : Δ ^ 2 * cubicTheta X ≤ Δ ^ 2 * (X - 1 + Δ) + 16 * C_R * X ^ 3 / L ^ 38 := by
    linarith [hsand.2, (abs_le.mp he2).2, (abs_le.mp he1).1, (abs_le.mp he0).2, hpoly_fwd, h4err]
  have hlower : Δ ^ 2 * (X - 1 - Δ) - 16 * C_R * X ^ 3 / L ^ 38 ≤ Δ ^ 2 * cubicTheta X := by
    linarith [hsand.1, (abs_le.mp he0).1, (abs_le.mp hem1).2, (abs_le.mp hem2).1, hpoly_bwd, h4err]
  have hdiv_err : (16 * C_R * X ^ 3 / L ^ 38) / Δ ^ 2 = 16 * C_R * X / L ^ 14 := by
    dsimp only [Δ]; field_simp [hX_pos.ne', hL_pos.ne']
  have hΔ2_pos : 0 < Δ ^ 2 := sq_pos_of_pos hΔ_pos
  have hup2 : cubicTheta X - X ≤ Δ + 16 * C_R * X / L ^ 14 := by
    have hmul_sub : Δ ^ 2 * (cubicTheta X - X) = Δ ^ 2 * cubicTheta X - Δ ^ 2 * X := by ring
    have hexp : Δ ^ 2 * (X - 1 + Δ) - Δ ^ 2 * X = Δ ^ 2 * (Δ - 1) := by ring
    have h1 := (le_div_iff₀' hΔ2_pos).mpr (by linarith : Δ ^ 2 * (cubicTheta X - X) ≤ Δ ^ 2 * (Δ - 1) + 16 * C_R * X ^ 3 / L ^ 38)
    have h2 : (Δ ^ 2 * (Δ - 1) + 16 * C_R * X ^ 3 / L ^ 38) / Δ ^ 2 = Δ - 1 + 16 * C_R * X / L ^ 14 := by
      rw [add_div, mul_div_cancel_left₀ _ hΔ2_pos.ne', hdiv_err]
    linarith
  have hlo2 : -(1 + Δ + 16 * C_R * X / L ^ 14) ≤ cubicTheta X - X := by
    have hmul_sub : Δ ^ 2 * (cubicTheta X - X) = Δ ^ 2 * cubicTheta X - Δ ^ 2 * X := by ring
    have hexp : Δ ^ 2 * (X - 1 - Δ) - Δ ^ 2 * X = Δ ^ 2 * (-1 - Δ) := by ring
    have h1 := (div_le_iff₀' hΔ2_pos).mpr (by linarith : Δ ^ 2 * (-1 - Δ) - 16 * C_R * X ^ 3 / L ^ 38 ≤ Δ ^ 2 * (cubicTheta X - X))
    have h2 : (Δ ^ 2 * (-1 - Δ) - 16 * C_R * X ^ 3 / L ^ 38) / Δ ^ 2 = -1 - Δ - 16 * C_R * X / L ^ 14 := by
      rw [sub_div, mul_div_cancel_left₀ _ hΔ2_pos.ne', hdiv_err]
    linarith
  have h1_le : (1 : ℝ) ≤ (10 : ℝ) ^ 10 * X / L ^ 10 := by
    have h10 : L / 10 ≤ X ^ ((1 : ℝ) / 10) := by
      have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos ((1 : ℝ) / 10))
      rw [Real.log_rpow hX_pos] at hlog; linarith
    have hpow : L ^ 10 ≤ (10 : ℝ) ^ 10 * X := by
      have h1 : L ≤ 10 * X ^ ((1 : ℝ) / 10) := by linarith
      calc L ^ 10 ≤ (10 * X ^ ((1 : ℝ) / 10)) ^ 10 := pow_le_pow_left₀ hL_pos.le h1 10
        _ = (10 : ℝ) ^ 10 * (X ^ ((1 : ℝ) / 10)) ^ 10 := by ring
        _ = (10 : ℝ) ^ 10 * X := by
            rw [← Real.rpow_natCast (X ^ ((1 : ℝ) / 10)) 10, ← Real.rpow_mul hX_pos.le]
            norm_num
    exact (one_le_div (by positivity)).mpr hpow
  have hL10_12 : L ^ 10 ≤ L ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL10_14 : L ^ 10 ≤ L ^ 14 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hΔ_le : Δ ≤ X / L ^ 10 := div_le_div_of_nonneg_left hX_pos.le (by positivity) hL10_12
  have h16_le : 16 * C_R * X / L ^ 14 ≤ 16 * C_R * X / L ^ 10 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hL10_14
  have hcomb : (10 : ℝ) ^ 10 * X / L ^ 10 + X / L ^ 10 + 16 * C_R * X / L ^ 10 ≤
      ((10 : ℝ) ^ 10 + 16 * C_R + 2) * X / L ^ 10 := by
    have hpos : 0 ≤ X / L ^ 10 := by positivity
    have heq : ((10 : ℝ) ^ 10 + 16 * C_R + 2) * X / L ^ 10 =
        (10 : ℝ) ^ 10 * X / L ^ 10 + 16 * C_R * X / L ^ 10 + 2 * (X / L ^ 10) := by ring
    linarith
  rw [abs_le]
  constructor <;> linarith

set_option maxHeartbeats 600000 in
/-- **Uniform Quantitative Prime Ideal Theorem for `rayTheta` (All Characters & Frequencies)**:
    For fixed `M >= 1`, uniformly over all `chi : RayChar M` and `|j|, |k| <= (log X)^4`,
    `||rayTheta chi j k X - delta_triv * X|| <= C_M * X / (log X)^10`. -/
theorem rayTheta_quant_uniform {M : ℕ} (hM : 1 ≤ M) :
    ∃ (C_M X₁ : ℝ), 0 < C_M ∧ 16 ≤ X₁ ∧
      ∀ (χ : RayChar M) (j k : ℤ) (X : ℝ),
        X₁ ≤ X → (|j| : ℝ) ≤ (Real.log X) ^ 4 → (|k| : ℝ) ≤ (Real.log X) ^ 4 →
        ‖rayTheta χ j k X -
          (if χ.isNontrivial ∨ (j, k) ≠ (0, 0) then 0 else (X : ℂ))‖ ≤
          C_M * X / (Real.log X) ^ 10 := by
  obtain ⟨C_R, X₀, hCR_pos, hX0_ge16, hR⟩ := rayRiesz2_uniform_error hM
  obtain ⟨C_R1, X₀1, hCR1_pos, hX01_ge16, hR1⟩ := rayRiesz2_uniform_error (M := 1) le_rfl
  obtain ⟨C_th, X_th, hCth_pos, hXth_ge16, hth⟩ := cubicTheta_quant_asymptotic
  set X₁ : ℝ := max (max (2 * X₀) (2 * X₀1)) (max X_th (Real.exp 4))
  set C_big : ℝ := 2 * (C_th + 2 * (10 : ℝ) ^ 10 + 32 * (C_R + C_R1) + 4)
  refine ⟨C_big, X₁, by positivity, le_trans hXth_ge16 (le_trans (le_max_left _ _) (le_max_right _ _)),
    fun χ j k X hX hj hk => ?_⟩
  have hX_ge2X0 : 2 * X₀ ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)
  have hX_ge2X01 : 2 * X₀1 ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
  have hX_ge_th : X_th ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
  have hL_ge4 : 4 ≤ Real.log X := by
    rw [← Real.log_exp 4]
    exact Real.log_le_log (Real.exp_pos 4) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX))
  set L : ℝ := Real.log X
  have hL_pos : 0 < L := by linarith
  have hX_pos : 0 < X := by linarith
  set Δ : ℝ := X / L ^ 12
  have hΔ_pos : 0 < Δ := by positivity
  have h2Δ_le : 2 * Δ ≤ X / 100 := by
    dsimp only [Δ]; rw [show 2 * (X / L ^ 12) = X * (2 / L ^ 12) by ring]
    have hL12_big : (400 : ℝ) ≤ L ^ 12 := by
      calc (400 : ℝ) ≤ 4 ^ 5 := by norm_num
        _ ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) hL_ge4 5
        _ ≤ L ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have : 2 / L ^ 12 ≤ 1 / 100 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have hlogY_ge : ∀ Y : ℝ, X - 2 * Δ ≤ Y → (99 / 100) * L ≤ Real.log Y := by
    intro Y hY_lo
    have hrat : (99 / 100 : ℝ) ≤ Y / X := by rw [le_div_iff₀ hX_pos]; linarith
    have hlog_rat : -(1 / 50 : ℝ) ≤ Real.log (Y / X) := by
      have hinv : Real.log (X / Y) ≤ X / Y - 1 := Real.log_le_sub_one_of_pos (div_pos hX_pos (by linarith))
      have hXY : X / Y ≤ 100 / 99 := by
        rw [div_le_iff₀ (by linarith)]; linarith [(le_div_iff₀ hX_pos).mp hrat]
      have hneg : Real.log (Y / X) = -Real.log (X / Y) := by rw [← Real.log_inv, inv_div]
      linarith
    rw [Real.log_div (by linarith) hX_pos.ne'] at hlog_rat; linarith
  -- Notice `|j|, |k| ≤ L^4 ≤ ((99/100)*L)^5 ≤ (log Y)^5` for `Y ≥ X - 2Δ`!
  have hjk_Y : ∀ Y : ℝ, X - 2 * Δ ≤ Y →
      (|j| : ℝ) ≤ (Real.log Y) ^ 5 ∧ (|k| : ℝ) ≤ (Real.log Y) ^ 5 := by
    intro Y hY_lo
    have hL4_5 : L ^ 4 ≤ (Real.log Y) ^ 5 := by
      have h1 : (99 / 100 : ℝ) ^ 5 * L ≥ 1 := by
        have h99 : (1 / 2 : ℝ) ≤ (99 / 100 : ℝ) ^ 5 := by norm_num
        nlinarith
      calc L ^ 4 = 1 * L ^ 4 := (one_mul _).symm
        _ ≤ ((99 / 100 : ℝ) ^ 5 * L) * L ^ 4 := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((99 / 100) * L) ^ 5 := by ring
        _ ≤ (Real.log Y) ^ 5 := pow_le_pow_left₀ (by positivity) (hlogY_ge Y hY_lo) 5
    exact ⟨hj.trans hL4_5, hk.trans hL4_5⟩
  -- Unified Riesz-2 bound for `(χ, j, k)` and `(trivial 1, 0, 0)` on `[X - 2Δ, X + 2Δ]`
  have hR_chi_bnd : ∀ Y : ℝ, X - 2 * Δ ≤ Y → Y ≤ X + 2 * Δ →
      ‖rayRiesz2 χ j k Y -
        (if χ.isNontrivial ∨ (j, k) ≠ (0, 0) then 0 else (((Y - 1) ^ 3 / 6 : ℝ) : ℂ))‖ ≤
        4 * C_R * X ^ 3 / L ^ 38 := by
    intro Y hY_lo hY_hi
    have ⟨hjY, hkY⟩ := hjk_Y Y hY_lo
    have h1 := hR χ j k Y (by linarith) hjY hkY
    have hY3 : Y ^ 3 ≤ 2 * X ^ 3 := by
      have hle : Y ≤ (5 / 4) * X := by linarith
      calc Y ^ 3 ≤ ((5 / 4) * X) ^ 3 := pow_le_pow_left₀ (by linarith) hle 3
        _ = (125 / 64) * X ^ 3 := by ring
        _ ≤ 2 * X ^ 3 := by nlinarith [pow_pos hX_pos 3]
    have hpow99 : (1 / 2 : ℝ) * L ^ 38 ≤ (Real.log Y) ^ 38 := by
      calc (1 / 2 : ℝ) * L ^ 38 ≤ (99 / 100 : ℝ) ^ 38 * L ^ 38 := by gcongr; norm_num
        _ = ((99 / 100) * L) ^ 38 := by ring
        _ ≤ (Real.log Y) ^ 38 := pow_le_pow_left₀ (by positivity) (hlogY_ge Y hY_lo) 38
    calc _ ≤ C_R * Y ^ 3 / (Real.log Y) ^ 38 := h1
      _ ≤ C_R * (2 * X ^ 3) / ((1 / 2) * L ^ 38) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hpow99
      _ = 4 * C_R * X ^ 3 / L ^ 38 := by ring
  have hR1_bnd : ∀ Y : ℝ, X - 2 * Δ ≤ Y → Y ≤ X + 2 * Δ →
      |(rayRiesz2 (RayChar.trivial 1) 0 0 Y).re - (Y - 1) ^ 3 / 6| ≤
        4 * C_R1 * X ^ 3 / L ^ 38 := by
    intro Y hY_lo hY_hi
    have hnot : ¬ ((RayChar.trivial 1).isNontrivial ∨ ((0 : ℤ), (0 : ℤ)) ≠ (0, 0)) := by
      simp [RayChar.isNontrivial, RayChar.trivial]
    have hlogY_nn : 0 ≤ Real.log Y := by linarith [hlogY_ge Y hY_lo]
    have h1 := hR1 (RayChar.trivial 1) 0 0 Y (by linarith)
      (by simp; exact pow_nonneg hlogY_nn 5) (by simp; exact pow_nonneg hlogY_nn 5)
    simp only [hnot, ↓reduceIte] at h1
    have hre : |(rayRiesz2 (RayChar.trivial 1) 0 0 Y).re - (Y - 1) ^ 3 / 6| ≤
        ‖rayRiesz2 (RayChar.trivial 1) 0 0 Y - (((Y - 1) ^ 3 / 6 : ℝ) : ℂ)‖ := by
      have h := Complex.abs_re_le_norm (rayRiesz2 (RayChar.trivial 1) 0 0 Y - (((Y - 1) ^ 3 / 6 : ℝ) : ℂ))
      rwa [Complex.sub_re, Complex.ofReal_re] at h
    have hY3 : Y ^ 3 ≤ 2 * X ^ 3 := by
      have hle : Y ≤ (5 / 4) * X := by linarith
      calc Y ^ 3 ≤ ((5 / 4) * X) ^ 3 := pow_le_pow_left₀ (by linarith) hle 3
        _ = (125 / 64) * X ^ 3 := by ring
        _ ≤ 2 * X ^ 3 := by nlinarith [pow_pos hX_pos 3]
    have hpow99 : (1 / 2 : ℝ) * L ^ 38 ≤ (Real.log Y) ^ 38 := by
      calc (1 / 2 : ℝ) * L ^ 38 ≤ (99 / 100 : ℝ) ^ 38 * L ^ 38 := by gcongr; norm_num
        _ = ((99 / 100) * L) ^ 38 := by ring
        _ ≤ (Real.log Y) ^ 38 := pow_le_pow_left₀ (by positivity) (hlogY_ge Y hY_lo) 38
    calc _ ≤ C_R1 * Y ^ 3 / (Real.log Y) ^ 38 := hre.trans h1
      _ ≤ C_R1 * (2 * X ^ 3) / ((1 / 2) * L ^ 38) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hpow99
      _ = 4 * C_R1 * X ^ 3 / L ^ 38 := by ring
  -- Helper: bound `|f(X) - m_f * X|` for `f = (rayTheta χ j k).re` or `.im` via `cubicTheta + f`
  have hcomp_bnd : ∀ (proj : ℂ → ℝ) (hproj_add : ∀ z w, proj (z + w) = proj z + proj w)
      (hproj_mul : ∀ (z : ℂ) (r : ℝ), proj (z * (r : ℂ)) = proj z * r)
      (hproj_le : ∀ z, |proj z| ≤ ‖z‖)
      (m_f : ℝ)
      (hm_eq : ∀ Y : ℝ, X - 2 * Δ ≤ Y → Y ≤ X + 2 * Δ →
        |proj (rayRiesz2 χ j k Y) - m_f * ((Y - 1) ^ 3 / 6)| ≤ 4 * C_R * X ^ 3 / L ^ 38),
      |proj (rayTheta χ j k X) - m_f * X| ≤
        (C_th + (1 + |m_f|) * (10 : ℝ) ^ 10 + 16 * (C_R + C_R1) + 2 + |m_f|) * X / L ^ 10 := by
    intro proj hproj_add hproj_mul hproj_le m_f hm_eq
    have hproj_sum : ∀ (s : Finset ℕ) (g : ℕ → ℂ), proj (∑ n ∈ s, g n) = ∑ n ∈ s, proj (g n) := by
      intro s g
      refine Finset.induction_on s ?_ ?_
      · have h0 : proj (0 + 0) = proj 0 + proj 0 := hproj_add 0 0
        simp at h0 ⊢; linarith
      · intro a s ha ih; rw [Finset.sum_insert ha, Finset.sum_insert ha, hproj_add, ih]
    let a : ℕ → ℝ := fun n => ((primeIdealNormCount n : ℝ) + proj (rayPrimeCoeff χ j k n)) * Real.log (n : ℝ)
    have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n => by
      by_cases hn0 : n = 0
      · subst hn0; dsimp only [a]; simp [primeIdealNormCount_zero, rayPrimeCoeff_zero]
      · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        have hge : -(primeIdealNormCount n : ℝ) ≤ proj (rayPrimeCoeff χ j k n) := by
          have := (abs_le.mp (hproj_le (rayPrimeCoeff χ j k n))).1
          linarith [norm_rayPrimeCoeff_le χ j k n]
        exact mul_nonneg (by linarith) (Real.log_nonneg h1)
    have hS_a : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n) = cubicTheta X + proj (rayTheta χ j k X) := by
      unfold cubicTheta rayTheta
      rw [hproj_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [a]; rw [hproj_mul]; ring
    have hR_a : ∀ Y : ℝ,
        (1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n * (Y - (n : ℝ)) ^ 2 =
        (rayRiesz2 (RayChar.trivial 1) 0 0 Y).re + proj (rayRiesz2 χ j k Y) := by
      intro Y
      have hR1_eq : (1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
          ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ)) * (Y - (n : ℝ)) ^ 2 =
          (rayRiesz2 (RayChar.trivial 1) 0 0 Y).re := by
        unfold rayRiesz2
        have hrc : ∀ n : ℕ, rayPrimeCoeff (RayChar.trivial 1) 0 0 n = (primeIdealNormCount n : ℂ) := by
          intro n; unfold rayPrimeCoeff primeIdealNormCount
          have h1 : ∀ p ∈ primeIdealNormFinset n, rayGrossenchar (RayChar.trivial 1) 0 0 p = 1 := by
            intro p hp
            simp only [primeIdealNormFinset, Finset.mem_filter] at hp
            have hp0 : p ≠ 0 := hp.2.ne_zero
            simp [rayGrossenchar, RayChar.trivial, thetaOf, deltaOf, grossencharReal, hp0]
            intro h; norm_num at h
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        simp_rw [hrc]
        have hcast : (1 / 2 : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
            (primeIdealNormCount n : ℂ) * (Real.log (n : ℝ) : ℂ) * (((Y - (n : ℝ)) : ℝ) : ℂ) ^ 2 =
            (((1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
              ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ)) * (Y - (n : ℝ)) ^ 2 : ℝ) : ℂ) := by
          push_cast; simp [mul_assoc]
        rw [hcast, Complex.ofReal_re]
      have hRchi_eq : (1 / 2) * ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
          (proj (rayPrimeCoeff χ j k n) * Real.log (n : ℝ)) * (Y - (n : ℝ)) ^ 2 =
          proj (rayRiesz2 χ j k Y) := by
        unfold rayRiesz2
        have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
        rw [hhalf, mul_comm ((1 / 2 : ℝ) : ℂ), hproj_mul, hproj_sum, mul_comm]
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        have hpow : (((Y - (n : ℝ)) : ℝ) : ℂ) ^ 2 = (((Y - (n : ℝ)) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hpow, hproj_mul, hproj_mul]
      rw [← hR1_eq, ← hRchi_eq, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun n _ => ?_; dsimp only [a]; ring
    have hsand := riesz2_second_diff_sandwich (X := X) a ha_nn hΔ_pos (by linarith)
    simp_rw [hR_a, hS_a] at hsand
    have herr : ∀ Y : ℝ, X - 2 * Δ ≤ Y → Y ≤ X + 2 * Δ →
        |((rayRiesz2 (RayChar.trivial 1) 0 0 Y).re + proj (rayRiesz2 χ j k Y)) -
          (1 + m_f) * ((Y - 1) ^ 3 / 6)| ≤ 4 * (C_R + C_R1) * X ^ 3 / L ^ 38 := by
      intro Y hlo hhi
      have h1 := hR1_bnd Y hlo hhi
      have h2 := hm_eq Y hlo hhi
      have hsp : ((rayRiesz2 (RayChar.trivial 1) 0 0 Y).re + proj (rayRiesz2 χ j k Y)) -
          (1 + m_f) * ((Y - 1) ^ 3 / 6) =
          ((rayRiesz2 (RayChar.trivial 1) 0 0 Y).re - (Y - 1) ^ 3 / 6) +
          (proj (rayRiesz2 χ j k Y) - m_f * ((Y - 1) ^ 3 / 6)) := by ring
      rw [hsp]
      have ht := abs_add_le ((rayRiesz2 (RayChar.trivial 1) 0 0 Y).re - (Y - 1) ^ 3 / 6)
        (proj (rayRiesz2 χ j k Y) - m_f * ((Y - 1) ^ 3 / 6))
      have hsum : 4 * C_R1 * X ^ 3 / L ^ 38 + 4 * C_R * X ^ 3 / L ^ 38 = 4 * (C_R + C_R1) * X ^ 3 / L ^ 38 := by ring
      linarith
    have he0 := herr X (by linarith) (by linarith)
    have he1 := herr (X + Δ) (by linarith) (by linarith)
    have he2 := herr (X + 2 * Δ) (by linarith) le_rfl
    have hem1 := herr (X - Δ) (by linarith) (by linarith)
    have hem2 := herr (X - 2 * Δ) le_rfl (by linarith)
    have hpoly_fwd : (1 + m_f) * ((X + 2 * Δ - 1) ^ 3 / 6) - 2 * ((1 + m_f) * ((X + Δ - 1) ^ 3 / 6)) +
        (1 + m_f) * ((X - 1) ^ 3 / 6) = Δ ^ 2 * ((1 + m_f) * (X - 1 + Δ)) := by ring
    have hpoly_bwd : (1 + m_f) * ((X - 1) ^ 3 / 6) - 2 * ((1 + m_f) * ((X - Δ - 1) ^ 3 / 6)) +
        (1 + m_f) * ((X - 2 * Δ - 1) ^ 3 / 6) = Δ ^ 2 * ((1 + m_f) * (X - 1 - Δ)) := by ring
    have hΔ2_pos : 0 < Δ ^ 2 := sq_pos_of_pos hΔ_pos
    have hdiv_err : (16 * (C_R + C_R1) * X ^ 3 / L ^ 38) / Δ ^ 2 = 16 * (C_R + C_R1) * X / L ^ 14 := by
      dsimp only [Δ]; field_simp [hX_pos.ne', hL_pos.ne']
    have h4err : 4 * (4 * (C_R + C_R1) * X ^ 3 / L ^ 38) = 16 * (C_R + C_R1) * X ^ 3 / L ^ 38 := by ring
    have hup : cubicTheta X + proj (rayTheta χ j k X) ≤
        (1 + m_f) * (X - 1 + Δ) + 16 * (C_R + C_R1) * X / L ^ 14 := by
      have h1 := (le_div_iff₀' hΔ2_pos).mpr (by
        linarith [hsand.2, (abs_le.mp he2).2, (abs_le.mp he1).1, (abs_le.mp he0).2, hpoly_fwd, h4err] :
        Δ ^ 2 * (cubicTheta X + proj (rayTheta χ j k X)) ≤
        Δ ^ 2 * ((1 + m_f) * (X - 1 + Δ)) + 16 * (C_R + C_R1) * X ^ 3 / L ^ 38)
      rwa [add_div, mul_div_cancel_left₀ _ hΔ2_pos.ne', hdiv_err] at h1
    have hlo : (1 + m_f) * (X - 1 - Δ) - 16 * (C_R + C_R1) * X / L ^ 14 ≤
        cubicTheta X + proj (rayTheta χ j k X) := by
      have h1 := (div_le_iff₀' hΔ2_pos).mpr (by
        linarith [hsand.1, (abs_le.mp he0).1, (abs_le.mp hem1).2, (abs_le.mp hem2).1, hpoly_bwd, h4err] :
        Δ ^ 2 * ((1 + m_f) * (X - 1 - Δ)) - 16 * (C_R + C_R1) * X ^ 3 / L ^ 38 ≤
        Δ ^ 2 * (cubicTheta X + proj (rayTheta χ j k X)))
      rwa [sub_div, mul_div_cancel_left₀ _ hΔ2_pos.ne', hdiv_err] at h1
    have hcth := hth X hX_ge_th
    have h1_le : (1 : ℝ) ≤ (10 : ℝ) ^ 10 * X / L ^ 10 := by
      have h10 : L / 10 ≤ X ^ ((1 : ℝ) / 10) := by
        have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos ((1 : ℝ) / 10))
        rw [Real.log_rpow hX_pos] at hlog; linarith
      have hpow : L ^ 10 ≤ (10 : ℝ) ^ 10 * X := by
        have h1 : L ≤ 10 * X ^ ((1 : ℝ) / 10) := by linarith
        calc L ^ 10 ≤ (10 * X ^ ((1 : ℝ) / 10)) ^ 10 := pow_le_pow_left₀ hL_pos.le h1 10
          _ = (10 : ℝ) ^ 10 * (X ^ ((1 : ℝ) / 10)) ^ 10 := by ring
          _ = (10 : ℝ) ^ 10 * X := by
              rw [← Real.rpow_natCast (X ^ ((1 : ℝ) / 10)) 10, ← Real.rpow_mul hX_pos.le]; norm_num
      exact (one_le_div (by positivity)).mpr hpow
    have hΔ_le : Δ ≤ X / L ^ 10 :=
      div_le_div_of_nonneg_left hX_pos.le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
    have h16_le : 16 * (C_R + C_R1) * X / L ^ 14 ≤ 16 * (C_R + C_R1) * X / L ^ 10 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
    have habs_1mf : |1 + m_f| ≤ 1 + |m_f| := by linarith [abs_add_le (1 : ℝ) m_f, (abs_one : |(1 : ℝ)| = 1)]
    have hterm_1mf : |1 + m_f| * (1 + Δ) ≤ ((1 + |m_f|) * (10 : ℝ) ^ 10 + 1 + |m_f|) * X / L ^ 10 := by
      have h1 : 1 + Δ ≤ ((10 : ℝ) ^ 10 + 1) * X / L ^ 10 := by
        have : ((10 : ℝ) ^ 10 + 1) * X / L ^ 10 = (10 : ℝ) ^ 10 * X / L ^ 10 + X / L ^ 10 := by ring
        linarith
      calc |1 + m_f| * (1 + Δ) ≤ (1 + |m_f|) * (((10 : ℝ) ^ 10 + 1) * X / L ^ 10) :=
            mul_le_mul habs_1mf h1 (by positivity) (by positivity)
        _ = ((1 + |m_f|) * (10 : ℝ) ^ 10 + 1 + |m_f|) * X / L ^ 10 := by ring
    have hup_diff : (1 + m_f) * (Δ - 1) ≤ |1 + m_f| * (1 + Δ) := by
      calc (1 + m_f) * (Δ - 1) ≤ |(1 + m_f) * (Δ - 1)| := le_abs_self _
        _ = |1 + m_f| * |Δ - 1| := abs_mul _ _
        _ ≤ |1 + m_f| * (1 + Δ) := mul_le_mul_of_nonneg_left (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _)
    have hlo_diff : -(|1 + m_f| * (1 + Δ)) ≤ (1 + m_f) * (-1 - Δ) := by
      have h1 : |(1 + m_f) * (-1 - Δ)| = |1 + m_f| * (1 + Δ) := by
        rw [abs_mul, show |-1 - Δ| = 1 + Δ by rw [show -1 - Δ = -(1 + Δ) by ring, abs_neg, abs_of_pos (by linarith)]]
      linarith [(abs_le.mp h1.le).1]
    have hsub_up : proj (rayTheta χ j k X) - m_f * X ≤
        |cubicTheta X - X| + |1 + m_f| * (1 + Δ) + 16 * (C_R + C_R1) * X / L ^ 14 := by
      have hexp : (1 + m_f) * (X - 1 + Δ) = X + m_f * X + (1 + m_f) * (Δ - 1) := by ring
      have hcth_lo : -(cubicTheta X - X) ≤ |cubicTheta X - X| := neg_le_abs _
      linarith
    have hsub_lo : -(|cubicTheta X - X| + |1 + m_f| * (1 + Δ) + 16 * (C_R + C_R1) * X / L ^ 14) ≤
        proj (rayTheta χ j k X) - m_f * X := by
      have hexp : (1 + m_f) * (X - 1 - Δ) = X + m_f * X + (1 + m_f) * (-1 - Δ) := by ring
      have hcth_hi : cubicTheta X - X ≤ |cubicTheta X - X| := le_abs_self _
      linarith
    have hsum_le : C_th * X / L ^ 10 + ((1 + |m_f|) * (10 : ℝ) ^ 10 + 1 + |m_f|) * X / L ^ 10 +
        16 * (C_R + C_R1) * X / L ^ 10 ≤
        (C_th + (1 + |m_f|) * (10 : ℝ) ^ 10 + 16 * (C_R + C_R1) + 2 + |m_f|) * X / L ^ 10 := by
      have hpos : 0 ≤ X / L ^ 10 := by positivity
      have heq : (C_th + (1 + |m_f|) * (10 : ℝ) ^ 10 + 16 * (C_R + C_R1) + 2 + |m_f|) * X / L ^ 10 =
          C_th * X / L ^ 10 + ((1 + |m_f|) * (10 : ℝ) ^ 10 + 1 + |m_f|) * X / L ^ 10 +
          16 * (C_R + C_R1) * X / L ^ 10 + X / L ^ 10 := by ring
      linarith
    rw [abs_le]
    constructor <;> linarith
  -- Apply `hcomp_bnd` to `.re` and `.im`
  by_cases hnt : χ.isNontrivial ∨ (j, k) ≠ (0, 0)
  · simp only [hnt, ↓reduceIte, sub_zero]
    have hre := hcomp_bnd Complex.re Complex.add_re
      (fun z r => by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero])
      Complex.abs_re_le_norm 0 (fun Y hlo hhi => by
        have h1 := hR_chi_bnd Y hlo hhi; simp only [hnt, ↓reduceIte, sub_zero] at h1
        simpa using (Complex.abs_re_le_norm _).trans h1)
    have him := hcomp_bnd Complex.im Complex.add_im
      (fun z r => by rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add])
      Complex.abs_im_le_norm 0 (fun Y hlo hhi => by
        have h1 := hR_chi_bnd Y hlo hhi; simp only [hnt, ↓reduceIte, sub_zero] at h1
        simpa using (Complex.abs_im_le_norm _).trans h1)
    simp only [zero_mul, sub_zero, abs_zero, add_zero, one_mul] at hre him
    have hnorm_le : ‖rayTheta χ j k X‖ ≤ |(rayTheta χ j k X).re| + |(rayTheta χ j k X).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    have hC_le : 2 * (C_th + (10 : ℝ) ^ 10 + 16 * (C_R + C_R1) + 2) * X / L ^ 10 ≤ C_big * X / L ^ 10 := by
      have hle : 2 * (C_th + (10 : ℝ) ^ 10 + 16 * (C_R + C_R1) + 2) ≤ C_big := by dsimp only [C_big]; linarith
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity)
    have hsum2 : (C_th + (10 : ℝ) ^ 10 + 16 * (C_R + C_R1) + 2) * X / L ^ 10 +
        (C_th + (10 : ℝ) ^ 10 + 16 * (C_R + C_R1) + 2) * X / L ^ 10 =
        2 * (C_th + (10 : ℝ) ^ 10 + 16 * (C_R + C_R1) + 2) * X / L ^ 10 := by ring
    linarith
  · simp only [hnt, ↓reduceIte]
    have hre := hcomp_bnd Complex.re Complex.add_re
      (fun z r => by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero])
      Complex.abs_re_le_norm 1 (fun Y hlo hhi => by
        have h1 := hR_chi_bnd Y hlo hhi; simp only [hnt, ↓reduceIte] at h1
        have h2 := Complex.abs_re_le_norm (rayRiesz2 χ j k Y - (((Y - 1) ^ 3 / 6 : ℝ) : ℂ))
        rw [Complex.sub_re, Complex.ofReal_re] at h2
        rw [one_mul]; exact h2.trans h1)
    have him := hcomp_bnd Complex.im Complex.add_im
      (fun z r => by rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add])
      Complex.abs_im_le_norm 0 (fun Y hlo hhi => by
        have h1 := hR_chi_bnd Y hlo hhi; simp only [hnt, ↓reduceIte] at h1
        have h2 := Complex.abs_im_le_norm (rayRiesz2 χ j k Y - (((Y - 1) ^ 3 / 6 : ℝ) : ℂ))
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
        rw [zero_mul, sub_zero]; exact h2.trans h1)
    simp only [one_mul, zero_mul, sub_zero, abs_one, abs_zero, add_zero] at hre him
    have hnorm_le : ‖rayTheta χ j k X - (X : ℂ)‖ ≤
        |(rayTheta χ j k X - (X : ℂ)).re| + |(rayTheta χ j k X - (X : ℂ)).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at hnorm_le
    have hC_le : ((C_th + (1 + 1) * (10 : ℝ) ^ 10 + 16 * (C_R + C_R1) + 2 + 1) +
        (C_th + (10 : ℝ) ^ 10 + 16 * (C_R + C_R1) + 2)) * X / L ^ 10 ≤ C_big * X / L ^ 10 := by
      have hle : ((C_th + (1 + 1) * (10 : ℝ) ^ 10 + 16 * (C_R + C_R1) + 2 + 1) +
          (C_th + (10 : ℝ) ^ 10 + 16 * (C_R + C_R1) + 2)) ≤ C_big := by dsimp only [C_big]; linarith
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity)
    have hsum_eq : (C_th + (1 + 1) * (10 : ℝ) ^ 10 + 16 * (C_R + C_R1) + 2 + 1) * X / L ^ 10 +
        (C_th + (10 : ℝ) ^ 10 + 16 * (C_R + C_R1) + 2) * X / L ^ 10 =
        ((C_th + (1 + 1) * (10 : ℝ) ^ 10 + 16 * (C_R + C_R1) + 2 + 1) +
        (C_th + (10 : ℝ) ^ 10 + 16 * (C_R + C_R1) + 2)) * X / L ^ 10 := by ring
    linarith

/-- Discrete Abel summation identity on `Finset.Icc (K + 1) N`:
    `∑_{n=K+1}^N (S n - S (n-1)) * w n = S N * w N - S K * w (K+1) + ∑_{n=K+1}^{N-1} S n * (w n - w (n+1))`. -/
private lemma abel_summation_Icc (S w : ℕ → ℂ) {K N : ℕ} (hKN : K < N) :
    (∑ n ∈ Finset.Icc (K + 1) N, (S n - S (n - 1)) * w n) =
      S N * w N - S K * w (K + 1) +
        ∑ n ∈ Finset.Icc (K + 1) (N - 1), S n * (w n - w (n + 1)) := by
  induction N, hKN using Nat.le_induction with
  | base =>
    have h1 : Finset.Icc (K + 1) (K + 1) = {K + 1} := by ext n; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
    have h2 : Finset.Icc (K + 1) K = ∅ := by ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, h1, h2, Finset.sum_singleton, Finset.sum_empty, add_zero]; ring
  | succ m hm ih =>
    have hIcc1 : Finset.Icc (K + 1) (m + 1) = insert (m + 1) (Finset.Icc (K + 1) m) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : m + 1 ∉ Finset.Icc (K + 1) m := by simp
    have hIcc2 : Finset.Icc (K + 1) m = insert m (Finset.Icc (K + 1) (m - 1)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : m ∉ Finset.Icc (K + 1) (m - 1) := by simp; omega
    rw [hIcc1, Finset.sum_insert hnot1, ih, Nat.add_sub_cancel, hIcc2, Finset.sum_insert hnot2]
    ring

/-- **Uniform Quantitative Prime Ideal Theorem for `rayPi` (Nontrivial Characters & Frequencies)**:
    For fixed `M >= 1`, uniformly over all `(chi, j, k)` with `chi.isNontrivial ∨ (j, k) ≠ (0, 0)`
    and `|j|, |k| <= (log X)^3`, `||rayPi chi j k X|| <= C_pi * X / (log X)^10`. -/
theorem rayPi_quant_nontrivial {M : ℕ} (hM : 1 ≤ M) :
    ∃ (C_pi X₂ : ℝ), 0 < C_pi ∧ 16 ≤ X₂ ∧
      ∀ (χ : RayChar M) (j k : ℤ) (X : ℝ),
        (χ.isNontrivial ∨ (j, k) ≠ (0, 0)) →
        X₂ ≤ X → (|j| : ℝ) ≤ (Real.log X) ^ 3 → (|k| : ℝ) ≤ (Real.log X) ^ 3 →
        ‖rayPi χ j k X‖ ≤ C_pi * X / (Real.log X) ^ 10 := by
  obtain ⟨C_M, X₁, hCM_pos, hX1_ge16, hth⟩ := rayTheta_quant_uniform hM
  obtain ⟨C_th, X_th, hCth_pos, hXth_ge16, hcth⟩ := cubicTheta_quant_asymptotic
  set X₂ : ℝ := max (max ((X₁ + 1) ^ 2) ((X_th + 1) ^ 2)) (Real.exp 81)
  set C_pi : ℝ := 9 * (3 : ℝ) ^ 10 * C_M + 2 * (1 + C_th) * (20 : ℝ) ^ 10 + 1
  refine ⟨C_pi, X₂, by positivity,
    le_trans hX1_ge16 (le_trans (by nlinarith : X₁ ≤ (X₁ + 1) ^ 2)
      (le_trans (le_max_left _ _) (le_max_left _ _))),
    fun χ j k X hnt hX hj hk => ?_⟩
  have hX_ge_sq : (X₁ + 1) ^ 2 ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)
  have hX_ge_thsq : (X_th + 1) ^ 2 ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
  have hL_ge81 : 81 ≤ Real.log X := by
    rw [← Real.log_exp 81]; exact Real.log_le_log (Real.exp_pos 81) (le_trans (le_max_right _ _) hX)
  set L : ℝ := Real.log X
  have hL_pos : 0 < L := by linarith
  have hX_pos : 0 < X := by nlinarith
  set Y : ℝ := Real.sqrt X
  have hY_geX1 : X₁ + 1 ≤ Y := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ X₁ + 1)]; exact Real.sqrt_le_sqrt hX_ge_sq
  have hY_geXth : X_th ≤ Y := by
    have : X_th + 1 ≤ Y := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ X_th + 1)]; exact Real.sqrt_le_sqrt hX_ge_thsq
    linarith
  have hX1_le : 1 ≤ X := by nlinarith [hX_ge_sq, hX1_ge16]
  have hY_leX : Y ≤ X := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  set N : ℕ := ⌊X⌋₊
  set K : ℕ := ⌊Y⌋₊
  have hK_geX1 : X₁ ≤ (K : ℝ) := by
    have := Nat.lt_floor_add_one Y; linarith
  have hK_ge2 : 2 ≤ K := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (K : ℝ))
  have hKN_lt : K < N := by
    have hY_lt : Y + 1 < X := by
      have hY_sq : Y ^ 2 = X := Real.sq_sqrt hX_pos.le
      nlinarith
    have hK_le : (K : ℝ) ≤ Y := Nat.floor_le (by positivity)
    have hX_lt : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
    exact_mod_cast (by linarith : (K : ℝ) < (N : ℝ))
  have hsplit : rayPi χ j k X =
      (∑ n ∈ Finset.Icc 1 K, rayPrimeCoeff χ j k n) +
      (∑ n ∈ Finset.Icc (K + 1) N, rayPrimeCoeff χ j k n) := by
    unfold rayPi
    have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) N) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    have hunion : Finset.Icc 1 N = Finset.Icc 1 K ∪ Finset.Icc (K + 1) N := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
  have hsmall : ‖∑ n ∈ Finset.Icc 1 K, rayPrimeCoeff χ j k n‖ ≤ 2 * (1 + C_th) * Y := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hle_cth : ∑ n ∈ Finset.Icc 1 K, (primeIdealNormCount n : ℝ) ≤ 2 * cubicTheta Y := by
      unfold cubicTheta
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      by_cases hn1 : n = 1
      · subst hn1; simp [primeIdealNormCount_one]
      · have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
        have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
          hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
        nlinarith [Nat.cast_nonneg (α := ℝ) (primeIdealNormCount n)]
    have hcth_Y : cubicTheta Y ≤ (1 + C_th) * Y := by
      have h1 := (abs_le.mp (hcth Y hY_geXth)).2
      have hlogY_ge1 : 1 ≤ Real.log Y := by
        have hexp : Real.exp 1 ≤ Y := (Real.exp_one_lt_d9.le).trans (by linarith)
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp
      have hdiv : C_th * Y / (Real.log Y) ^ 10 ≤ C_th * Y :=
        div_le_self (by positivity) (one_le_pow₀ hlogY_ge1)
      linarith
    calc ‖∑ n ∈ Finset.Icc 1 K, rayPrimeCoeff χ j k n‖
        ≤ ∑ n ∈ Finset.Icc 1 K, ‖rayPrimeCoeff χ j k n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 K, (primeIdealNormCount n : ℝ) :=
          Finset.sum_le_sum fun n _ => norm_rayPrimeCoeff_le χ j k n
      _ ≤ 2 * cubicTheta Y := hle_cth
      _ ≤ 2 * ((1 + C_th) * Y) := by linarith
      _ = 2 * (1 + C_th) * Y := by ring
  have hY_small : 2 * (1 + C_th) * Y ≤ 2 * (1 + C_th) * (20 : ℝ) ^ 10 * X / L ^ 10 := by
    have h20 : L / 20 ≤ X ^ ((1 : ℝ) / 20) := by
      have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos ((1 : ℝ) / 20))
      rw [Real.log_rpow hX_pos] at hlog; linarith
    have hpow : L ^ 10 ≤ (20 : ℝ) ^ 10 * Y := by
      have h1 : L ≤ 20 * X ^ ((1 : ℝ) / 20) := by linarith
      calc L ^ 10 ≤ (20 * X ^ ((1 : ℝ) / 20)) ^ 10 := pow_le_pow_left₀ hL_pos.le h1 10
        _ = (20 : ℝ) ^ 10 * (X ^ ((1 : ℝ) / 20)) ^ 10 := by ring
        _ = (20 : ℝ) ^ 10 * Y := by
            rw [← Real.rpow_natCast (X ^ ((1 : ℝ) / 20)) 10, ← Real.rpow_mul hX_pos.le]
            have hhalf : ((1 : ℝ) / 20) * (10 : ℕ) = 1 / 2 := by norm_num
            rw [hhalf, ← Real.sqrt_eq_rpow]
    have hY2 : Y * Y = X := Real.mul_self_sqrt hX_pos.le
    rw [le_div_iff₀ (by positivity)]
    calc 2 * (1 + C_th) * Y * L ^ 10 ≤ 2 * (1 + C_th) * Y * ((20 : ℝ) ^ 10 * Y) := by gcongr
      _ = 2 * (1 + C_th) * (20 : ℝ) ^ 10 * (Y * Y) := by ring
      _ = 2 * (1 + C_th) * (20 : ℝ) ^ 10 * X := by rw [hY2]
  -- Lower bound `Real.log n ≥ L / 3` for all `n ≥ K`
  have hlog_ge : ∀ n : ℕ, K ≤ n → L / 3 ≤ Real.log (n : ℝ) := by
    intro n hnK
    have hK_ge_half : Y / 2 ≤ (n : ℝ) := by
      have h1 : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnK
      have h2 := Nat.lt_floor_add_one Y
      linarith
    have hlogY : Real.log Y = L / 2 := by rw [Real.log_sqrt hX_pos.le]
    have hlog2 : Real.log 2 ≤ 1 := by
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
        _ = 1 := Real.log_exp 1
    calc L / 3 ≤ L / 2 - Real.log 2 := by linarith
      _ = Real.log (Y / 2) := by rw [Real.log_div (by positivity) (by norm_num), hlogY]
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hK_ge_half
  -- Uniform bound `‖rayTheta χ j k n‖ ≤ 3^10 * C_M * X / L^10` for all `K ≤ n ≤ N`
  have hth_bnd : ∀ n : ℕ, K ≤ n → n ≤ N →
      ‖rayTheta χ j k (n : ℝ)‖ ≤ (3 : ℝ) ^ 10 * C_M * X / L ^ 10 := by
    intro n hnK hnN
    have hn_geX1 : X₁ ≤ (n : ℝ) := le_trans hK_geX1 (by exact_mod_cast hnK)
    have hn_leX : (n : ℝ) ≤ X := le_trans (by exact_mod_cast hnN) (Nat.floor_le hX_pos.le)
    have hlogn_ge : L / 3 ≤ Real.log (n : ℝ) := hlog_ge n hnK
    have hL3_4 : L ^ 3 ≤ (Real.log (n : ℝ)) ^ 4 := by
      have h1 : (1 : ℝ) ≤ L / 81 := by rw [one_le_div (by norm_num)]; linarith
      calc L ^ 3 = 1 * L ^ 3 := (one_mul _).symm
        _ ≤ (L / 81) * L ^ 3 := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (L / 3) ^ 4 := by ring
        _ ≤ (Real.log (n : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hlogn_ge 4
    have h1 := hth χ j k (n : ℝ) hn_geX1 (hj.trans hL3_4) (hk.trans hL3_4)
    simp only [hnt, ↓reduceIte, sub_zero] at h1
    have hpow10 : (L / 3) ^ 10 ≤ (Real.log (n : ℝ)) ^ 10 := pow_le_pow_left₀ (by positivity) hlogn_ge 10
    calc ‖rayTheta χ j k (n : ℝ)‖
        ≤ C_M * (n : ℝ) / (Real.log (n : ℝ)) ^ 10 := h1
      _ ≤ C_M * X / (L / 3) ^ 10 := div_le_div₀ (by positivity) (by gcongr) (by positivity) hpow10
      _ = (3 : ℝ) ^ 10 * C_M * X / L ^ 10 := by ring
  -- Rewrite the tail sum via `abel_summation_Icc`
  have hrew : (∑ n ∈ Finset.Icc (K + 1) N, rayPrimeCoeff χ j k n) =
      ∑ n ∈ Finset.Icc (K + 1) N,
        (rayTheta χ j k (n : ℝ) - rayTheta χ j k ((n - 1 : ℕ) : ℝ)) *
          ((1 / Real.log (n : ℝ) : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hlog_ne : (Real.log (n : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
    have hsucc := rayTheta_nat_succ_sub χ j k (n - 1)
    have hnm1 : n - 1 + 1 = n := by omega
    rw [hnm1] at hsucc
    rw [hsucc, Complex.ofReal_div, Complex.ofReal_one, mul_one_div, mul_div_cancel_right₀ _ hlog_ne]
  have hbig : ‖∑ n ∈ Finset.Icc (K + 1) N, rayPrimeCoeff χ j k n‖ ≤
      9 * (3 : ℝ) ^ 10 * C_M * X / L ^ 10 := by
    rw [hrew, abel_summation_Icc (fun n => rayTheta χ j k (n : ℝ))
      (fun n => ((1 / Real.log (n : ℝ) : ℝ) : ℂ)) hKN_lt]
    set M_th : ℝ := (3 : ℝ) ^ 10 * C_M * X / L ^ 10
    have hMth_nn : 0 ≤ M_th := by positivity
    have hlogN_ge : L / 3 ≤ Real.log (N : ℝ) := hlog_ge N hKN_lt.le
    have hlogK1_ge : L / 3 ≤ Real.log ((K + 1 : ℕ) : ℝ) := hlog_ge (K + 1) (Nat.le_succ K)
    have hterm1 : ‖rayTheta χ j k (N : ℝ) * ((1 / Real.log (N : ℝ) : ℝ) : ℂ)‖ ≤ M_th * (3 / L) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hinv : 1 / Real.log (N : ℝ) ≤ 3 / L := by
        calc 1 / Real.log (N : ℝ) ≤ 1 / (L / 3) := one_div_le_one_div_of_le (by positivity) hlogN_ge
          _ = 3 / L := by ring
      exact mul_le_mul (hth_bnd N hKN_lt.le le_rfl) hinv (by positivity) hMth_nn
    have hterm2 : ‖rayTheta χ j k (K : ℝ) * ((1 / Real.log ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ)‖ ≤ M_th * (3 / L) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hinv : 1 / Real.log ((K + 1 : ℕ) : ℝ) ≤ 3 / L := by
        calc 1 / Real.log ((K + 1 : ℕ) : ℝ) ≤ 1 / (L / 3) := one_div_le_one_div_of_le (by positivity) hlogK1_ge
          _ = 3 / L := by ring
      exact mul_le_mul (hth_bnd K le_rfl hKN_lt.le) hinv (by positivity) hMth_nn
    have hterm3 : ‖∑ n ∈ Finset.Icc (K + 1) (N - 1),
        rayTheta χ j k (n : ℝ) * (((1 / Real.log (n : ℝ) : ℝ) : ℂ) -
          ((1 / Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))‖ ≤ M_th * (3 / L) := by
      have hmono : ∀ n ∈ Finset.Icc (K + 1) (N - 1),
          0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
        intro n hn
        have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
        have h1 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast Nat.le_succ n)
        have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        linarith [one_div_le_one_div_of_le hpos h1]
      have htele : ∑ n ∈ Finset.Icc (K + 1) (N - 1),
          (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
          1 / Real.log ((K + 1 : ℕ) : ℝ) - 1 / Real.log (N : ℝ) := by
        have htele_gen : ∀ m : ℕ, K < m →
            ∑ n ∈ Finset.Icc (K + 1) (m - 1),
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
              1 / Real.log ((K + 1 : ℕ) : ℝ) - 1 / Real.log (m : ℝ) := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base =>
            have h2 : Finset.Icc (K + 1) K = ∅ := by ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, h2, Finset.sum_empty, sub_self]
          | succ r hr ih =>
            have hIcc : Finset.Icc (K + 1) r = insert r (Finset.Icc (K + 1) (r - 1)) := by
              ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : r ∉ Finset.Icc (K + 1) (r - 1) := by simp; omega
            rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert hnot, ih]; ring
        exact htele_gen N hKN_lt
      calc ‖∑ n ∈ Finset.Icc (K + 1) (N - 1),
            rayTheta χ j k (n : ℝ) * (((1 / Real.log (n : ℝ) : ℝ) : ℂ) -
              ((1 / Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))‖
          ≤ ∑ n ∈ Finset.Icc (K + 1) (N - 1),
            ‖rayTheta χ j k (n : ℝ) * (((1 / Real.log (n : ℝ) : ℝ) : ℂ) -
              ((1 / Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc (K + 1) (N - 1),
            M_th * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (hmono n hn)]
            have hmem := Finset.mem_Icc.mp hn
            exact mul_le_mul_of_nonneg_right (hth_bnd n (by omega) (by omega)) (hmono n hn)
        _ = M_th * (1 / Real.log ((K + 1 : ℕ) : ℝ) - 1 / Real.log (N : ℝ)) := by
            rw [← Finset.mul_sum, htele]
        _ ≤ M_th * (3 / L) := by
            refine mul_le_mul_of_nonneg_left ?_ hMth_nn
            have h1 : 1 / Real.log ((K + 1 : ℕ) : ℝ) ≤ 3 / L := by
              calc 1 / Real.log ((K + 1 : ℕ) : ℝ) ≤ 1 / (L / 3) := one_div_le_one_div_of_le (by positivity) hlogK1_ge
                _ = 3 / L := by ring
            have h2 : 0 ≤ 1 / Real.log (N : ℝ) := by positivity
            linarith
    have htri : ‖rayTheta χ j k (N : ℝ) * ((1 / Real.log (N : ℝ) : ℝ) : ℂ) -
        rayTheta χ j k (K : ℝ) * ((1 / Real.log ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ) +
        ∑ n ∈ Finset.Icc (K + 1) (N - 1),
          rayTheta χ j k (n : ℝ) * (((1 / Real.log (n : ℝ) : ℝ) : ℂ) -
            ((1 / Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))‖ ≤
        ‖rayTheta χ j k (N : ℝ) * ((1 / Real.log (N : ℝ) : ℝ) : ℂ)‖ +
        ‖rayTheta χ j k (K : ℝ) * ((1 / Real.log ((K + 1 : ℕ) : ℝ) : ℝ) : ℂ)‖ +
        ‖∑ n ∈ Finset.Icc (K + 1) (N - 1),
          rayTheta χ j k (n : ℝ) * (((1 / Real.log (n : ℝ) : ℝ) : ℂ) -
            ((1 / Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have h3L_le1 : 3 / L ≤ 1 := by rw [div_le_one hL_pos]; linarith
    calc _ ≤ M_th * (3 / L) + M_th * (3 / L) + M_th * (3 / L) := by linarith
      _ = 3 * M_th * (3 / L) := by ring
      _ ≤ 9 * M_th := by
          have : 3 / L ≤ 3 := by linarith
          nlinarith
      _ = 9 * (3 : ℝ) ^ 10 * C_M * X / L ^ 10 := by dsimp only [M_th]; ring
  rw [hsplit]
  have hcomb := (norm_add_le _ _).trans (add_le_add (hsmall.trans hY_small) hbig)
  have hCpi_le : 2 * (1 + C_th) * (20 : ℝ) ^ 10 + 9 * (3 : ℝ) ^ 10 * C_M ≤ C_pi := by
    dsimp only [C_pi]; linarith
  have hCpi_ge : (2 * (1 + C_th) * (20 : ℝ) ^ 10 + 9 * (3 : ℝ) ^ 10 * C_M) * X / L ^ 10 ≤ C_pi * X / L ^ 10 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCpi_le (by positivity)) (by positivity)
  have hrew_sum : 2 * (1 + C_th) * (20 : ℝ) ^ 10 * X / L ^ 10 + 9 * (3 : ℝ) ^ 10 * C_M * X / L ^ 10 =
      (2 * (1 + C_th) * (20 : ℝ) ^ 10 + 9 * (3 : ℝ) ^ 10 * C_M) * X / L ^ 10 := by ring
  linarith

/-- **Short-Interval Quantitative Prime Ideal Theorem for Trivial Ray Character**:
    For fixed `M >= 1`, `chi : RayChar M` trivial, `X >= X₂`, and `0 <= Δ <= X`,
    `‖rayPi χ 0 0 (X + Δ) - rayPi χ 0 0 X - (Δ / Real.log X : ℂ)‖ ≤ C * (X / (log X)^10 + Δ^2 / (X * (log X)^2))`. -/
theorem rayPi_short_interval_trivial {M : ℕ} (hM : 1 ≤ M) :
    ∃ (C_tr X₂ : ℝ), 0 < C_tr ∧ 16 ≤ X₂ ∧
      ∀ (χ : RayChar M) (X Δ : ℝ),
        ¬ χ.isNontrivial → X₂ ≤ X → 0 ≤ Δ → Δ ≤ X →
        ‖rayPi χ 0 0 (X + Δ) - rayPi χ 0 0 X - ((Δ / Real.log X : ℝ) : ℂ)‖ ≤
          C_tr * (X / (Real.log X) ^ 10 + Δ ^ 2 / (X * (Real.log X) ^ 2)) := by
  obtain ⟨C_M, X₁, hCM_pos, hX1_ge16, hth⟩ := rayTheta_quant_uniform hM
  set X₂ : ℝ := max X₁ (Real.exp 4)
  set C_tr : ℝ := 4 * C_M + 3 * Real.log 4 + 2
  refine ⟨C_tr, X₂, by positivity, le_trans hX1_ge16 (le_max_left _ _),
    fun χ X Δ htriv hX hΔ0 hΔX => ?_⟩
  have hX_geX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hL_ge4 : 4 ≤ Real.log X := by
    rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) (le_trans (le_max_right _ _) hX)
  set L : ℝ := Real.log X
  have hL_pos : 0 < L := by linarith
  have hX_pos : 0 < X := by linarith
  have hnot_nt : ¬ (χ.isNontrivial ∨ ((0 : ℤ), (0 : ℤ)) ≠ (0, 0)) := by simp [htriv]
  have hth_X := hth χ 0 0 X hX_geX1 (by positivity) (by positivity)
  have hth_XD := hth χ 0 0 (X + Δ) (by linarith) (by positivity) (by positivity)
  simp only [hnot_nt, ↓reduceIte] at hth_X hth_XD
  have hlogXD_ge : L ≤ Real.log (X + Δ) := Real.log_le_log hX_pos (by linarith)
  have hth_diff : ‖(rayTheta χ 0 0 (X + Δ) - rayTheta χ 0 0 X) - (Δ : ℂ)‖ ≤
      3 * C_M * X / L ^ 10 := by
    have hsp : (rayTheta χ 0 0 (X + Δ) - rayTheta χ 0 0 X) - (Δ : ℂ) =
        (rayTheta χ 0 0 (X + Δ) - ((X + Δ : ℝ) : ℂ)) - (rayTheta χ 0 0 X - (X : ℂ)) := by
      push_cast; ring
    rw [hsp]
    have hXD_bnd : C_M * (X + Δ) / (Real.log (X + Δ)) ^ 10 ≤ 2 * C_M * X / L ^ 10 :=
      div_le_div₀ (by positivity) (by nlinarith) (by positivity)
        (pow_le_pow_left₀ hL_pos.le hlogXD_ge 10)
    have htri := norm_sub_le (rayTheta χ 0 0 (X + Δ) - ((X + Δ : ℝ) : ℂ))
      (rayTheta χ 0 0 X - (X : ℂ))
    have hX_bnd : ‖rayTheta χ 0 0 X - (X : ℂ)‖ ≤ C_M * X / L ^ 10 := hth_X
    have hXD_bnd2 : ‖rayTheta χ 0 0 (X + Δ) - ((X + Δ : ℝ) : ℂ)‖ ≤ 2 * C_M * X / L ^ 10 :=
      hth_XD.trans hXD_bnd
    have hadd : 2 * C_M * X / L ^ 10 + C_M * X / L ^ 10 = 3 * C_M * X / L ^ 10 := by ring
    linarith
  -- Compare `rayPi(X + Δ) - rayPi(X)` with `(rayTheta(X + Δ) - rayTheta(X)) / L`
  have hpi_diff : rayPi χ 0 0 (X + Δ) - rayPi χ 0 0 X =
      ∑ n ∈ Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊, rayPrimeCoeff χ 0 0 n := by
    unfold rayPi
    have hle : ⌊X⌋₊ ≤ ⌊X + Δ⌋₊ := Nat.floor_mono (by linarith)
    have hdisj : Disjoint (Finset.Icc 1 ⌊X⌋₊) (Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊) := by
      rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hunion : Finset.Icc 1 ⌊X + Δ⌋₊ = Finset.Icc 1 ⌊X⌋₊ ∪ Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊ := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]; ring
  have hth_diff_sum : rayTheta χ 0 0 (X + Δ) - rayTheta χ 0 0 X =
      ∑ n ∈ Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊, rayPrimeCoeff χ 0 0 n * (Real.log (n : ℝ) : ℂ) := by
    unfold rayTheta
    have hle : ⌊X⌋₊ ≤ ⌊X + Δ⌋₊ := Nat.floor_mono (by linarith)
    have hdisj : Disjoint (Finset.Icc 1 ⌊X⌋₊) (Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊) := by
      rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hunion : Finset.Icc 1 ⌊X + Δ⌋₊ = Finset.Icc 1 ⌊X⌋₊ ∪ Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊ := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]; ring
  have hlog_err : ‖(rayPi χ 0 0 (X + Δ) - rayPi χ 0 0 X) -
      (rayTheta χ 0 0 (X + Δ) - rayTheta χ 0 0 X) / (L : ℂ)‖ ≤
      (3 * C_M * X / L ^ 10 + Δ) * (Δ / (X * L ^ 2)) := by
    rw [hpi_diff, hth_diff_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    have hlog_step : ∀ n ∈ Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊,
        0 ≤ Real.log (n : ℝ) - L ∧ Real.log (n : ℝ) - L ≤ Δ / X := by
      intro n hn
      have hmem := Finset.mem_Icc.mp hn
      have hn_gtX : X < (n : ℝ) := by
        have h1 : (⌊X⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmem.1
        linarith [Nat.lt_floor_add_one X]
      have hn_leXD : (n : ℝ) ≤ X + Δ := le_trans (by exact_mod_cast hmem.2) (Nat.floor_le (by linarith))
      constructor
      · linarith [Real.log_le_log hX_pos hn_gtX.le]
      · have h1 : Real.log (n : ℝ) ≤ Real.log (X + Δ) := Real.log_le_log (by linarith) hn_leXD
        have h2 : Real.log (X + Δ) - L = Real.log ((X + Δ) / X) := (Real.log_div (by linarith) hX_pos.ne').symm
        have h3 : Real.log ((X + Δ) / X) ≤ (X + Δ) / X - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (by linarith) hX_pos)
        have h4 : (X + Δ) / X - 1 = Δ / X := by field_simp [hX_pos.ne']; ring
        linarith
    have hcoeff_nonneg_real : ∀ n : ℕ, ‖rayPrimeCoeff χ 0 0 n‖ = (rayPrimeCoeff χ 0 0 n).re := by
      intro n
      have hterm_eq : ∀ p ∈ primeIdealNormFinset n,
          rayGrossenchar χ 0 0 p = if p.norm.natAbs.Coprime M then 1 else 0 := by
        intro p hp
        simp only [primeIdealNormFinset, Finset.mem_filter] at hp
        have hp0 : p ≠ 0 := hp.2.ne_zero
        have hval_all : ∀ z : CubicInt, z.norm.natAbs.Coprime M → χ.val z = 1 := by
          intro z hcop
          have hmod_mem : cubicMod M z ∈ cubicUnitResidues M :=
            Finset.mem_filter.mpr ⟨cubicMod_mem_cubicResidueFinset hM z,
              (coprime_norm_of_cubicCongr (cubicCongr_cubicMod z)).mp hcop⟩
          rw [χ.periodic _ _ (cubicCongr_cubicMod z)]
          by_contra hne; exact htriv ⟨cubicMod M z, hmod_mem, hne⟩
        have hdel0 : deltaOf χ = false := by
          unfold deltaOf; rw [hval_all (-1) (by simp [CubicInt.norm])]; norm_num
        have hth0 : thetaOf χ = 0 := by
          unfold thetaOf; rw [hval_all CubicInt.fundUnit (by simp [CubicInt.norm_fundUnit])]; simp
        by_cases hcop : p.norm.natAbs.Coprime M
        · simp [hcop, rayGrossenchar, hval_all p hcop, hth0, hdel0, grossencharReal, hp0]
        · simp only [hcop, ↓reduceIte, rayGrossenchar, χ.eq_zero_of_not_coprime p hcop, zero_mul]
      have hsum_nat : rayPrimeCoeff χ 0 0 n =
          (((primeIdealNormFinset n).filter (fun p => p.norm.natAbs.Coprime M)).card : ℂ) := by
        unfold rayPrimeCoeff
        rw [Finset.sum_congr rfl hterm_eq, Finset.sum_boole]
      rw [hsum_nat, Complex.norm_natCast, Complex.natCast_re]
    have hsum_pos : ∑ n ∈ Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊,
        ‖rayPrimeCoeff χ 0 0 n‖ * Real.log (n : ℝ) ≤ 3 * C_M * X / L ^ 10 + Δ := by
      have heq_re : ∑ n ∈ Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊,
          ‖rayPrimeCoeff χ 0 0 n‖ * Real.log (n : ℝ) =
          (rayTheta χ 0 0 (X + Δ) - rayTheta χ 0 0 X).re := by
        rw [hth_diff_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [hcoeff_nonneg_real n, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [heq_re]
      have hre_le := (abs_le.mp ((Complex.abs_re_le_norm _).trans hth_diff)).2
      rw [Complex.sub_re, Complex.ofReal_re] at hre_le
      linarith
    calc ‖∑ n ∈ Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊,
          (rayPrimeCoeff χ 0 0 n - rayPrimeCoeff χ 0 0 n * (Real.log (n : ℝ) : ℂ) / (L : ℂ))‖
        ≤ ∑ n ∈ Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊,
          ‖rayPrimeCoeff χ 0 0 n‖ * ((Real.log (n : ℝ) - L) / L) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
          have hrew : rayPrimeCoeff χ 0 0 n - rayPrimeCoeff χ 0 0 n * (Real.log (n : ℝ) : ℂ) / (L : ℂ) =
              -(rayPrimeCoeff χ 0 0 n * (((Real.log (n : ℝ) - L) / L : ℝ) : ℂ)) := by
            push_cast; field_simp [show (L : ℂ) ≠ 0 by exact_mod_cast hL_pos.ne']; ring
          rw [hrew, norm_neg, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (hlog_step n hn).1 hL_pos.le)]
      _ ≤ (Δ / (X * L ^ 2)) * ∑ n ∈ Finset.Icc (⌊X⌋₊ + 1) ⌊X + Δ⌋₊,
            ‖rayPrimeCoeff χ 0 0 n‖ * Real.log (n : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun n hn => ?_
          have hstep := hlog_step n hn
          have hlogn_geL : L ≤ Real.log (n : ℝ) := by linarith
          have hrat : (Real.log (n : ℝ) - L) / L ≤ (Δ / (X * L ^ 2)) * Real.log (n : ℝ) := by
            calc (Real.log (n : ℝ) - L) / L ≤ (Δ / X) / L :=
                  div_le_div_of_nonneg_right hstep.2 hL_pos.le
              _ = (Δ / (X * L ^ 2)) * L := by field_simp [hX_pos.ne', hL_pos.ne']
              _ ≤ (Δ / (X * L ^ 2)) * Real.log (n : ℝ) :=
                  mul_le_mul_of_nonneg_left hlogn_geL (by positivity)
          have hmul := mul_le_mul_of_nonneg_left hrat (norm_nonneg (rayPrimeCoeff χ 0 0 n))
          linarith
      _ ≤ (3 * C_M * X / L ^ 10 + Δ) * (Δ / (X * L ^ 2)) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hsum_pos (by positivity)
  -- Combine `hlog_err` and `hth_diff / L`
  have hmain_div : ‖(rayTheta χ 0 0 (X + Δ) - rayTheta χ 0 0 X) / (L : ℂ) - ((Δ / L : ℝ) : ℂ)‖ ≤
      3 * C_M * X / L ^ 10 := by
    have hrew : (rayTheta χ 0 0 (X + Δ) - rayTheta χ 0 0 X) / (L : ℂ) - ((Δ / L : ℝ) : ℂ) =
        ((rayTheta χ 0 0 (X + Δ) - rayTheta χ 0 0 X) - (Δ : ℂ)) / (L : ℂ) := by
      push_cast; field_simp [show (L : ℂ) ≠ 0 by exact_mod_cast hL_pos.ne']
    rw [hrew, norm_div, Complex.norm_real, Real.norm_of_nonneg hL_pos.le]
    calc ‖(rayTheta χ 0 0 (X + Δ) - rayTheta χ 0 0 X) - (Δ : ℂ)‖ / L
        ≤ (3 * C_M * X / L ^ 10) / L := div_le_div_of_nonneg_right hth_diff hL_pos.le
      _ ≤ 3 * C_M * X / L ^ 10 := div_le_self (by positivity) (by linarith)
  have hsp : rayPi χ 0 0 (X + Δ) - rayPi χ 0 0 X - ((Δ / L : ℝ) : ℂ) =
      ((rayPi χ 0 0 (X + Δ) - rayPi χ 0 0 X) - (rayTheta χ 0 0 (X + Δ) - rayTheta χ 0 0 X) / (L : ℂ)) +
      ((rayTheta χ 0 0 (X + Δ) - rayTheta χ 0 0 X) / (L : ℂ) - ((Δ / L : ℝ) : ℂ)) := by ring
  rw [hsp]
  have htri := (norm_add_le _ _).trans (add_le_add hlog_err hmain_div)
  have hcross : (3 * C_M * X / L ^ 10 + Δ) * (Δ / (X * L ^ 2)) ≤
      C_M * X / L ^ 10 + Δ ^ 2 / (X * L ^ 2) := by
    have h1 : Δ / (X * L ^ 2) ≤ 1 / 3 := by
      have hL2 : (16 : ℝ) ≤ L ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h2 : (3 * C_M * X / L ^ 10) * (Δ / (X * L ^ 2)) ≤ C_M * X / L ^ 10 := by
      calc (3 * C_M * X / L ^ 10) * (Δ / (X * L ^ 2))
          ≤ (3 * C_M * X / L ^ 10) * (1 / 3) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C_M * X / L ^ 10 := by ring
    have h3 : Δ * (Δ / (X * L ^ 2)) = Δ ^ 2 / (X * L ^ 2) := by ring
    linarith
  have hfinal : 4 * C_M * X / L ^ 10 + Δ ^ 2 / (X * L ^ 2) ≤
      C_tr * (X / L ^ 10 + Δ ^ 2 / (X * L ^ 2)) := by
    dsimp only [C_tr]
    have h1 : 0 ≤ X / L ^ 10 := by positivity
    have h2 : 0 ≤ Δ ^ 2 / (X * L ^ 2) := by positivity
    have h3 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h4 : 4 * C_M * X / L ^ 10 = 4 * C_M * (X / L ^ 10) := by ring
    rw [h4]; nlinarith
  have hadd : C_M * X / L ^ 10 + 3 * C_M * X / L ^ 10 = 4 * C_M * X / L ^ 10 := by ring
  linarith

end

end HeathBrown2001

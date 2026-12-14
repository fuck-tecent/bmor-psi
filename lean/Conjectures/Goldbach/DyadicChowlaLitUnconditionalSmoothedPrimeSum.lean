import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.DyadicChowlaLitLiouvilleVkPrincipalDecay

namespace SmoothedPrimeSumAux
noncomputable section

private theorem ne_one_of_isPrimitive {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) : χ ≠ 1 := by
  intro h1
  have hc : χ.conductor = q := hprim
  rw [h1, DirichletCharacter.conductor_one] at hc
  omega

private theorem nonprincipal_psi_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (τ : ℝ) (X : ℕ), 2 ≤ X →
        ‖∑ n ∈ Finset.range (X + 1), VkdAux.blk4_coef χ τ n‖ ≤
          D * Real.sqrt (X : ℝ) * Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (X : ℝ)) ^ 2 := by
  obtain ⟨D, hD, hEst⟩ := VkdAux.blk4_twisted_estimate LFunction_eq_zero_re
  refine ⟨D + 1, by linarith, ?_⟩
  intro q _ χ hχ τ X hX
  have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hsq : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.2 hX0
  have hsqle : Real.sqrt (X : ℝ) ≤ X := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith
  have hArg : 2 * (X : ℝ) ≤ 2 * ((q : ℝ) * (2 + |τ|)) * (X : ℝ) := by
    have : (1 : ℝ) ≤ (q : ℝ) * (2 + |τ|) := by nlinarith [abs_nonneg τ]
    nlinarith
  have hL1 : 1 ≤ Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (X : ℝ)) :=
    VkdAux.blk4_one_le_log (by linarith)
  have hlog2X : Real.log (2 * (X : ℝ)) ≤
      Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (X : ℝ)) ^ 2 := by
    have h1 := Real.log_le_log (by linarith) hArg
    nlinarith
  have ha : ∀ n : ℕ, (n : ℝ) ≤ (X : ℝ) + Real.sqrt X →
      ‖VkdAux.blk4_coef χ τ n‖ ≤ Real.log (2 * (X : ℝ)) := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · rw [VkdAux.blk4_coef_zero, norm_zero]
      exact Real.log_nonneg (by linarith)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    calc ‖VkdAux.blk4_coef χ τ n‖
        ≤ ArithmeticFunction.vonMangoldt n := VkdAux.blk4_norm_coef_le χ τ n
      _ ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log hnR (by linarith)
  have hsharp := GoldbachSmoothing.norm_cutoff_sub_sharp (VkdAux.blk4_coef χ τ) X hsq
    (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * X)) ha
  have hest := hEst q χ τ X hX
  have hflag : Goldbach.principalFlag χ = 0 := by
    simp only [Goldbach.principalFlag, hχ, ↓reduceIte]
  rw [hflag, zero_mul, sub_zero] at hest
  have htri : ∀ A S : ℂ, ‖S‖ ≤ ‖A - S‖ + ‖A‖ := fun A S => by
    calc ‖S‖ = ‖-(A - S) + A‖ := by congr 1; ring
      _ ≤ ‖-(A - S)‖ + ‖A‖ := norm_add_le _ _
      _ = ‖A - S‖ + ‖A‖ := by rw [norm_neg]
  have h3 := htri
    (∑' n, VkdAux.blk4_coef χ τ n * GoldbachSmoothing.cutoff (X : ℝ) (Real.sqrt X) n)
    (∑ n ∈ Finset.range (X + 1), VkdAux.blk4_coef χ τ n)
  have hsqL := mul_le_mul_of_nonneg_left hlog2X hsq.le
  linarith [h3, hsharp, hest, hsqL]

private theorem nonprincipal_theta_bound :
    ∃ E : ℝ, 0 < E ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (τ u : ℝ), 2 ≤ u →
        ‖∑ k ∈ Finset.Icc 0 ⌊u⌋₊, VkdAux.blk4_th χ τ k‖ ≤
          E * Real.sqrt u * Real.log (2 * ((q : ℝ) * (2 + |τ|)) * u) ^ 2 := by
  obtain ⟨D, hD, hψ⟩ := nonprincipal_psi_bound
  refine ⟨D + 2, by linarith, ?_⟩
  intro q _ χ hχ τ u hu
  have hu0 : 0 < u := by linarith
  have hN2 : 2 ≤ ⌊u⌋₊ := Nat.le_floor (by exact_mod_cast hu)
  have hNR : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0.le
  have hN2R : (2 : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast hN2
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hQ1 : (1 : ℝ) ≤ (q : ℝ) * (2 + |τ|) := by nlinarith [abs_nonneg τ]
  have hsplit : ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, VkdAux.blk4_th χ τ k =
      ∑ k ∈ Finset.range (⌊u⌋₊ + 1), VkdAux.blk4_coef χ τ k -
        ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, (if k.Prime then 0 else VkdAux.blk4_coef χ τ k) := by
    rw [Nat.range_succ_eq_Icc_zero, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => (VkdAux.blk4_coef_split χ τ k).symm
  have hpp : ‖∑ k ∈ Finset.Icc 0 ⌊u⌋₊, (if k.Prime then 0 else VkdAux.blk4_coef χ τ k)‖ ≤
      2 * Real.sqrt (⌊u⌋₊ : ℝ) * Real.log (⌊u⌋₊ : ℝ) := by
    calc ‖∑ k ∈ Finset.Icc 0 ⌊u⌋₊, (if k.Prime then 0 else VkdAux.blk4_coef χ τ k)‖
        ≤ ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, ‖(if k.Prime then 0 else VkdAux.blk4_coef χ τ k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 0 ⌊u⌋₊,
            (if k.Prime then 0 else ArithmeticFunction.vonMangoldt k) := by
          apply Finset.sum_le_sum
          intro k _
          by_cases hk : k.Prime
          · simp only [hk, ↓reduceIte, norm_zero, le_rfl]
          · simp only [hk, ↓reduceIte]
            exact VkdAux.blk4_norm_coef_le χ τ k
      _ = Chebyshev.psi (⌊u⌋₊ : ℝ) - Chebyshev.theta (⌊u⌋₊ : ℝ) := by
          rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
            Finset.sum_filter, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k.Prime
          · simp only [hk, ↓reduceIte, ArithmeticFunction.vonMangoldt_apply_prime hk, sub_self]
          · simp only [hk, ↓reduceIte, sub_zero]
      _ ≤ |Chebyshev.psi (⌊u⌋₊ : ℝ) - Chebyshev.theta (⌊u⌋₊ : ℝ)| := le_abs_self _
      _ ≤ 2 * Real.sqrt (⌊u⌋₊ : ℝ) * Real.log (⌊u⌋₊ : ℝ) :=
          Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith)
  have hψN := hψ q χ hχ τ ⌊u⌋₊ hN2
  have hQpos : 0 < 2 * ((q : ℝ) * (2 + |τ|)) := by positivity
  set Lu := Real.log (2 * ((q : ℝ) * (2 + |τ|)) * u) with hLu
  have hLu1 : 1 ≤ Lu := VkdAux.blk4_one_le_log (by nlinarith)
  have hLN : Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (⌊u⌋₊ : ℝ)) ≤ Lu :=
    Real.log_le_log (mul_pos hQpos (by linarith)) (mul_le_mul_of_nonneg_left hNR hQpos.le)
  have hLN0 : 0 ≤ Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (⌊u⌋₊ : ℝ)) :=
    Real.log_nonneg (by nlinarith)
  have hLNsq : Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (⌊u⌋₊ : ℝ)) ^ 2 ≤ Lu ^ 2 :=
    pow_le_pow_left₀ hLN0 hLN 2
  have hsqN : Real.sqrt (⌊u⌋₊ : ℝ) ≤ Real.sqrt u := Real.sqrt_le_sqrt hNR
  have hlogN : Real.log (⌊u⌋₊ : ℝ) ≤ Lu ^ 2 := by
    have h1 : Real.log (⌊u⌋₊ : ℝ) ≤ Lu :=
      Real.log_le_log (by linarith) (by nlinarith)
    nlinarith
  have hlogN0 : 0 ≤ Real.log (⌊u⌋₊ : ℝ) := Real.log_nonneg (by linarith)
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  have hA1 : D * Real.sqrt (⌊u⌋₊ : ℝ) *
      Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (⌊u⌋₊ : ℝ)) ^ 2 ≤ D * Real.sqrt u * Lu ^ 2 := by
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul hsqN hLNsq (sq_nonneg _) (Real.sqrt_nonneg _)) hD.le
    simpa only [mul_assoc] using this
  have hA2 : 2 * Real.sqrt (⌊u⌋₊ : ℝ) * Real.log (⌊u⌋₊ : ℝ) ≤ 2 * Real.sqrt u * Lu ^ 2 := by
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul hsqN hlogN hlogN0 (Real.sqrt_nonneg _)) (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [mul_assoc] using this
  linarith

end
end SmoothedPrimeSumAux

theorem Conjectures.Goldbach.DyadicChowlaLitUnconditionalSmoothedPrimeSum : (
∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ (X₀ R θ ε δ t : ℝ), 16 ≤ X₀ → 16 ≤ R → (q : ℝ) ≤ X₀ → R ≤ X₀ → |t| ≤ X₀ → 0 < θ → θ ≤ (1 : ℝ) / 2 → 0 < ε → ε ≤ 1 → R ^ (-((1 : ℝ) / 4)) ≤ δ → δ ≤ ε / 4 → (∀ (σ γ : ℝ), 1 - θ < σ → |γ - t| ≤ δ ^ (-2 : ℤ) * (Real.log X₀) ^ (2 : ℕ) + 4 → DirichletCharacter.LFunction χ ((σ : ℂ) + (γ : ℂ) * Complex.I) ≠ 0) → ‖Finset.sum ((Finset.Ioc ⌊R⌋₊ ⌊R * (1 + ε)⌋₊).filter Nat.Prime) (fun p : ℕ => χ (p : ZMod q) * ((p : ℂ) ^ (-(1 : ℂ) - (t : ℂ) * Complex.I)))‖ ≤ C * (δ + δ ^ (-2 : ℤ) * (Real.log X₀) ^ (4 : ℕ) * R ^ (-θ))
) := by
  obtain ⟨E, hE, hθ⟩ := SmoothedPrimeSumAux.nonprincipal_theta_bound
  refine ⟨128 * E, by positivity, ?_⟩
  intro q _ hq2 χ hprim X₀ R θ ε δ t hX₀ hR hqX hRX htX hθpos hθhalf hεpos hε1 hδlo hδhi _
  have hχne : χ ≠ 1 := SmoothedPrimeSumAux.ne_one_of_isPrimitive hq2 hprim
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hR3 : 3 ≤ R := by linarith
  have hX0 : 0 < X₀ := by linarith
  have hL1 : 1 ≤ Real.log X₀ := VkdAux.blk4_one_le_log (by linarith)
  have hlogR1 : 1 ≤ Real.log R := VkdAux.blk4_one_le_log hR3
  have hyy : R ≤ R * (1 + ε) := by nlinarith
  have hy2 : R * (1 + ε) ≤ 2 * R := by nlinarith
  set B : ℝ := 32 * E * Real.sqrt R * Real.log X₀ ^ 2
  have hB : ∀ u : ℝ, R ≤ u → u ≤ R * (1 + ε) →
      ‖∑ k ∈ Finset.Icc 0 ⌊u⌋₊, VkdAux.blk4_th χ t k‖ ≤ B := by
    intro u hu1 hu2
    have hu2' : 2 ≤ u := by linarith
    have hu0 : 0 < u := by linarith
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    have hsqu : Real.sqrt u ≤ 2 * Real.sqrt R := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt hR0.le]
    have harg1 : 1 ≤ 2 * ((q : ℝ) * (2 + |t|)) * u := by
      have : (1 : ℝ) ≤ (q : ℝ) * (2 + |t|) := by nlinarith [abs_nonneg t]
      nlinarith
    have hargX : 2 * ((q : ℝ) * (2 + |t|)) * u ≤ X₀ ^ 4 := by
      have ht2 : 2 + |t| ≤ 2 * X₀ := by linarith
      have huX : u ≤ 2 * X₀ := by linarith
      have h1 : (q : ℝ) * (2 + |t|) ≤ X₀ * (2 * X₀) :=
        mul_le_mul hqX ht2 (by positivity) hX0.le
      have h2 : 2 * ((q : ℝ) * (2 + |t|)) * u ≤ 2 * (X₀ * (2 * X₀)) * (2 * X₀) := by
        have h1' : 2 * ((q : ℝ) * (2 + |t|)) ≤ 2 * (X₀ * (2 * X₀)) := by linarith
        exact mul_le_mul h1' huX hu0.le (by positivity)
      have h3 : 2 * (X₀ * (2 * X₀)) * (2 * X₀) = 8 * X₀ ^ 3 := by ring
      have h4 : 8 * X₀ ^ 3 ≤ X₀ ^ 4 := by
        have : 8 * X₀ ^ 3 ≤ 16 * X₀ ^ 3 := by nlinarith [pow_pos hX0 3]
        have : 16 * X₀ ^ 3 ≤ X₀ * X₀ ^ 3 :=
          mul_le_mul_of_nonneg_right hX₀ (pow_nonneg hX0.le 3)
        linarith [show X₀ * X₀ ^ 3 = X₀ ^ 4 by ring]
      linarith
    have hlog0 : 0 ≤ Real.log (2 * ((q : ℝ) * (2 + |t|)) * u) := Real.log_nonneg harg1
    have hlog4 : Real.log (2 * ((q : ℝ) * (2 + |t|)) * u) ≤ 4 * Real.log X₀ := by
      calc Real.log (2 * ((q : ℝ) * (2 + |t|)) * u)
          ≤ Real.log (X₀ ^ 4) := Real.log_le_log (by linarith) hargX
        _ = 4 * Real.log X₀ := by rw [Real.log_pow]; push_cast; ring
    have hlogsq : Real.log (2 * ((q : ℝ) * (2 + |t|)) * u) ^ 2 ≤ 16 * Real.log X₀ ^ 2 := by
      have := pow_le_pow_left₀ hlog0 hlog4 2
      nlinarith
    have hbound := hθ q χ hχne t u hu2'
    refine hbound.trans ?_
    calc E * Real.sqrt u * Real.log (2 * ((q : ℝ) * (2 + |t|)) * u) ^ 2
        ≤ E * (2 * Real.sqrt R) * (16 * Real.log X₀ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqu hE.le) hlogsq (sq_nonneg _) (by positivity)
      _ = B := by dsimp only [B]; ring
  have hP := VkdAux.blk4_abel χ t R (R * (1 + ε)) B hR3 hyy hy2 hB
  have hSeq : Finset.sum ((Finset.Ioc ⌊R⌋₊ ⌊R * (1 + ε)⌋₊).filter Nat.Prime)
      (fun p : ℕ => χ (p : ZMod q) * ((p : ℂ) ^ (-(1 : ℂ) - (t : ℂ) * Complex.I))) =
      VkdAux.primePoly (fun n => χ (n : ZMod q)) R (R * (1 + ε)) t := by
    unfold VkdAux.primePoly
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 2
    ring
  rw [hSeq]
  refine hP.trans ?_
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hstep1 : 4 * B / (R * Real.log R) ≤ 4 * B / R := by
    apply div_le_div_of_nonneg_left (by positivity) hR0
    nlinarith
  refine hstep1.trans ?_
  have hsqrt_div : Real.sqrt R / R = R ^ (-((1 : ℝ) / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hR0.le, div_eq_mul_inv]
    have h1 : R ^ ((1 : ℝ) / 2) * R ^ ((1 : ℝ) / 2) = R := by
      rw [← Real.rpow_add hR0]
      norm_num
    have hpos : 0 < R ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hR0 _
    field_simp [hpos.ne', hR0.ne']
    linarith
  have hstep2 : 4 * B / R = 128 * E * (Real.log X₀ ^ 2 * R ^ (-((1 : ℝ) / 2))) := by
    dsimp only [B]
    rw [← hsqrt_div]
    ring
  rw [hstep2]
  have hrpow : R ^ (-((1 : ℝ) / 2)) ≤ R ^ (-θ) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hlog24 : Real.log X₀ ^ 2 ≤ Real.log X₀ ^ (4 : ℕ) :=
    pow_le_pow_right₀ hL1 (by norm_num)
  have hδpos : 0 < δ := lt_of_lt_of_le (Real.rpow_pos_of_pos hR0 _) hδlo
  have hδle1 : δ ≤ 1 := by linarith
  have hδsq : δ ^ (2 : ℕ) ≤ 1 := by nlinarith
  have hδinv : 1 ≤ δ ^ (-2 : ℤ) := by
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    exact one_le_inv₀ (pow_pos hδpos 2) |>.mpr hδsq
  have hprod : Real.log X₀ ^ 2 * R ^ (-((1 : ℝ) / 2)) ≤
      δ ^ (-2 : ℤ) * Real.log X₀ ^ (4 : ℕ) * R ^ (-θ) := by
    have h1 : Real.log X₀ ^ 2 * R ^ (-((1 : ℝ) / 2)) ≤
        Real.log X₀ ^ (4 : ℕ) * R ^ (-θ) :=
      mul_le_mul hlog24 hrpow (Real.rpow_nonneg hR0.le _) (by positivity)
    have h2 : Real.log X₀ ^ (4 : ℕ) * R ^ (-θ) ≤
        δ ^ (-2 : ℤ) * (Real.log X₀ ^ (4 : ℕ) * R ^ (-θ)) :=
      le_mul_of_one_le_left (mul_nonneg (by positivity) (Real.rpow_nonneg hR0.le _)) hδinv
    linarith [show δ ^ (-2 : ℤ) * (Real.log X₀ ^ (4 : ℕ) * R ^ (-θ)) =
      δ ^ (-2 : ℤ) * Real.log X₀ ^ (4 : ℕ) * R ^ (-θ) by ring]
  have hsum : Real.log X₀ ^ 2 * R ^ (-((1 : ℝ) / 2)) ≤
      δ + δ ^ (-2 : ℤ) * Real.log X₀ ^ (4 : ℕ) * R ^ (-θ) := by linarith
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

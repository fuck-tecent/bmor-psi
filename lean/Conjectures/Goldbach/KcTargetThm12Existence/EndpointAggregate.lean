import Mathlib
import Conjectures.Goldbach.KcTargetThm12Existence.V26MinorReduction

open scoped BigOperators
open Finset

namespace KcThm26.MinRed

/-- Single-scale interpolation retaining the label mass of the endpoint vector. -/
theorem piece4_single_scale_mass_bound
    {L C_β E E₀ C₂ C₄ V ι θ₂ ζ sD : ℝ} {D Y M N₀ J R k : ℕ} {pairA T_R avgM : ℂ}
    (hL : 1 < L) (hC₂ : 0 < C₂) (hC₄ : 0 < C₄)
    (hE₀ : E + 2 * C_β - 2 * ζ ≤ E₀) (hsD : 0 ≤ sD)
    (hD1 : 1 ≤ D) (hY1 : 1 ≤ Y) (hM1 : 1 ≤ M) (hN₀1 : 1 ≤ N₀)
    (hJ1 : 1 ≤ J) (hR1 : 1 ≤ R) (hk1 : 1 ≤ k)
    (hD_hi : D ≤ (4 * Y) ^ (2 * J))
    (hJ_le : (J : ℝ) ≤ L ^ ι)
    (hlog4Y : Real.log ((4 * Y : ℕ) : ℝ) ≤ 3 * (k : ℝ) * L ^ θ₂)
    (h2R_gt : L ^ (θ₂ + ι) < 2 * (R : ℝ))
    (hpairA : ‖pairA‖ ≤ 1040 * ((D : ℝ) * (Y : ℝ)) ^ (1 / (2 * (R : ℝ))) * L ^ (2 * C_β) *
      ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
      (‖T_R‖ / ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ))) ^ (1 / (2 * (R : ℝ))) *
      (9 * L ^ (-2 * ζ) * sD) ^ (1 - 1 / (2 * (R : ℝ))))
    (htrans : ‖T_R / (((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) : ℂ) - avgM‖ ≤
      C₂ * L ^ (-(2 * (R : ℝ)) * E₀))
    (havg : ‖avgM‖ ≤ 15 * (C₄ * L ^ (-(2 * (R : ℝ)) * E₀))) :
    ‖((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * pairA‖ ≤
      V ^ 2 * (9 * (1040 * Real.exp (9 * (k : ℝ)) * (C₂ + 15 * C₄ + 1))) *
        ((M : ℝ) * (N₀ : ℝ) * (Y : ℝ)) / L ^ E *
        L ^ (2 * ζ * (1 / (2 * (R : ℝ)))) * sD ^ (1 - 1 / (2 * (R : ℝ))) := by
  let θ : ℝ := 1 / (2 * (R : ℝ))
  let W : ℝ := (9 * L ^ (-2 * ζ) * sD) ^ (1 - θ)
  let A_Q := E₀ - 2 * C_β - 2
  let C := 1040 * Real.exp (9 * (k : ℝ)) * (C₂ + 15 * C₄ + 1)
  let X := (M : ℝ) * (N₀ : ℝ) * (Y : ℝ)
  let S : ℂ := ((V ^ 2 / (D : ℝ) : ℝ) : ℂ)
  change ‖S * pairA‖ ≤ V ^ 2 * (9 * C) * X / L ^ E * L ^ (2 * ζ * θ) * sD ^ (1 - θ)
  change ‖pairA‖ ≤ _ * W at hpairA
  have hLpos : 0 < L := zero_lt_one.trans hL
  have hRpos : (0 : ℝ) < 2 * (R : ℝ) := by positivity
  have hθ : 0 ≤ θ := (div_pos zero_lt_one hRpos).le
  have hθ1 : θ ≤ 1 := by
    dsimp only [θ]
    rw [div_le_one hRpos]
    have h : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    linarith only [h]
  have hW : 0 ≤ W := Real.rpow_nonneg (mul_nonneg (by positivity) hsD) _
  rcases hW.eq_or_lt with hWzero | hWpos
  · rw [← hWzero, mul_zero] at hpairA
    have hz : pairA = 0 := norm_le_zero_iff.mp hpairA
    rw [hz, mul_zero, norm_zero]
    positivity
  have hWnorm : ‖(W : ℂ)‖ = W := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hWpos]
  have hweight : ‖pairA / (W : ℂ)‖ ≤
      1040 * ((D : ℝ) * (Y : ℝ)) ^ θ * L ^ (2 * C_β) *
        ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
        (‖T_R‖ / ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ))) ^ θ := by
    rw [norm_div, hWnorm, div_le_iff₀ hWpos]
    exact hpairA
  have hbase := piece4_single_scale_bound (A_Q := A_Q) (V := V) (k := k)
    hL hC₂ hC₄ (by dsimp only [A_Q]; ring) hD1 hY1 hM1 hN₀1 hJ1 hR1 hk1
    hD_hi hJ_le hlog4Y h2R_gt hweight htrans havg
  have hbase' : ‖S * (pairA / (W : ℂ))‖ ≤ V ^ 2 * C * X / (L ^ A_Q * (L * L)) := by
    simpa only [S, C, X, mul_assoc] using hbase
  have hWupper : W ≤ 9 * L ^ (-2 * ζ * (1 - θ)) * sD ^ (1 - θ) := by
    have h9 : (9 : ℝ) ^ (1 - θ) ≤ 9 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 9)
        (by linarith only [hθ] : 1 - θ ≤ 1)).trans_eq (Real.rpow_one 9)
    dsimp only [W]
    rw [Real.mul_rpow (by positivity : 0 ≤ 9 * L ^ (-2 * ζ)) hsD,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 9) (by positivity), ← Real.rpow_mul hLpos.le]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h9 (by positivity)) (by positivity)
  have hPowers :
      (L ^ A_Q * (L * L))⁻¹ * L ^ (-2 * ζ * (1 - θ)) ≤ L ^ (-E + 2 * ζ * θ) := by
    rw [show L * L = L ^ (2 : ℝ) by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq],
      ← Real.rpow_add hLpos, ← Real.rpow_neg hLpos.le, ← Real.rpow_add hLpos]
    apply Real.rpow_le_rpow_of_exponent_le hL.le
    dsimp only [A_Q]
    nlinarith only [hE₀]
  calc
    ‖S * pairA‖ = ‖(S * (pairA / (W : ℂ))) * (W : ℂ)‖ := by
      rw [mul_assoc, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hWpos.ne')]
    _ = ‖S * (pairA / (W : ℂ))‖ * W := by rw [norm_mul, hWnorm]
    _ ≤ (V ^ 2 * C * X / (L ^ A_Q * (L * L))) * W :=
      mul_le_mul_of_nonneg_right hbase' hWpos.le
    _ ≤ (V ^ 2 * C * X / (L ^ A_Q * (L * L))) *
          (9 * L ^ (-2 * ζ * (1 - θ)) * sD ^ (1 - θ)) :=
      mul_le_mul_of_nonneg_left hWupper (by positivity)
    _ = (V ^ 2 * (9 * C) * X) *
        ((L ^ A_Q * (L * L))⁻¹ * L ^ (-2 * ζ * (1 - θ))) * sD ^ (1 - θ) := by
      rw [div_eq_mul_inv]
      ring
    _ ≤ (V ^ 2 * (9 * C) * X) * L ^ (-E + 2 * ζ * θ) * sD ^ (1 - θ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowers (by positivity)) (by positivity)
    _ = _ := by rw [Real.rpow_add hLpos, Real.rpow_neg hLpos.le, div_eq_mul_inv]; ring

/-- Sum the normalized endpoint estimates using Hölder on the label masses. -/
theorem sum_endpoint_mass_bound {I : Type*} (DyadicR : Finset I)
    (term : I → ℂ) (sD : I → ℝ) {L E ζ V VBound C X Kθ : ℝ} {R : ℕ}
    (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hV : V ^ 2 ≤ VBound) (hC : 0 ≤ C) (hX : 0 ≤ X)
    (hcard : (DyadicR.card : ℝ) ≤ L)
    (hsD : ∀ r ∈ DyadicR, 0 ≤ sD r)
    (hmass : (∑ r ∈ DyadicR, sD r) ≤ 6)
    (hK : L ^ ((2 * ζ + 1) * (1 / (2 * (R : ℝ)))) ≤ Kθ)
    (hper : ∀ r ∈ DyadicR, ‖term r‖ ≤
      V ^ 2 * C * X / L ^ E * L ^ (2 * ζ * (1 / (2 * (R : ℝ)))) *
        (sD r) ^ (1 - 1 / (2 * (R : ℝ)))) :
    ‖∑ r ∈ DyadicR, term r‖ ≤ 6 * Kθ * VBound * C * X / L ^ E := by
  let θ : ℝ := 1 / (2 * (R : ℝ))
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hRpos : (0 : ℝ) < 2 * (R : ℝ) := by positivity
  have hθ : 0 ≤ θ := (div_pos zero_lt_one hRpos).le
  have hθ1 : θ ≤ 1 := by
    dsimp only [θ]
    rw [div_le_one hRpos]
    have h : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith only [h]
  have hhold : (∑ r ∈ DyadicR, (sD r) ^ (1 - θ)) ≤
      (∑ r ∈ DyadicR, sD r) ^ (1 - θ) * (DyadicR.card : ℝ) ^ θ := by
    simpa only [θ, Real.one_rpow, mul_one, sum_const, nsmul_eq_mul, mul_one] using
      holder_sum_rpow DyadicR sD (fun _ => (1 : ℝ)) hsD (fun _ _ => zero_le_one) hR
  have hMass : (∑ r ∈ DyadicR, sD r) ^ (1 - θ) ≤ 6 := by
    calc
      _ ≤ (6 : ℝ) ^ (1 - θ) := Real.rpow_le_rpow (sum_nonneg hsD) hmass (sub_nonneg.mpr hθ1)
      _ ≤ (6 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hθ])
      _ = 6 := Real.rpow_one _
  have hHolder : (∑ r ∈ DyadicR, (sD r) ^ (1 - θ)) ≤ 6 * L ^ θ :=
    hhold.trans (mul_le_mul hMass (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard hθ)
      (by positivity) (by norm_num))
  have hPower : L ^ (2 * ζ * θ) * L ^ θ ≤ Kθ := by
    rw [← Real.rpow_add hLpos, show 2 * ζ * θ + θ = (2 * ζ + 1) * θ by ring]
    exact hK
  have hK' : 0 ≤ Kθ := (show 0 ≤ L ^ (2 * ζ * θ) * L ^ θ by positivity).trans hPower
  have hScale : 0 ≤ V ^ 2 * C * X / L ^ E := by positivity
  calc
    ‖∑ r ∈ DyadicR, term r‖ ≤ ∑ r ∈ DyadicR, ‖term r‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ DyadicR, V ^ 2 * C * X / L ^ E * L ^ (2 * ζ * θ) * sD r ^ (1 - θ) :=
      sum_le_sum hper
    _ = (V ^ 2 * C * X / L ^ E * L ^ (2 * ζ * θ)) *
          ∑ r ∈ DyadicR, sD r ^ (1 - θ) := (mul_sum _ _ _).symm
    _ ≤ (V ^ 2 * C * X / L ^ E * L ^ (2 * ζ * θ)) * (6 * L ^ θ) :=
      mul_le_mul_of_nonneg_left hHolder (mul_nonneg hScale (by positivity))
    _ = (6 * (V ^ 2 * C * X / L ^ E)) * (L ^ (2 * ζ * θ) * L ^ θ) := by ring
    _ ≤ (6 * (V ^ 2 * C * X / L ^ E)) * Kθ :=
      mul_le_mul_of_nonneg_left hPower (by positivity)
    _ = (6 * Kθ * C * X / L ^ E) * V ^ 2 := by ring
    _ ≤ (6 * Kθ * C * X / L ^ E) * VBound := mul_le_mul_of_nonneg_left hV (by positivity)
    _ = _ := by ring

/-- A fixed loss for the residual exponent. The baseline inequality
`L^(θ₂ + ι) < 2R` suffices with `a := θ₂ + ι`. -/
theorem endpoint_theta_rpow_le {L a ζ : ℝ} {R : ℕ}
    (hL : 1 ≤ L) (ha : 0 < a) (hζ : ζ ≤ 1)
    (hR : L ^ a < 2 * (R : ℝ)) :
    L ^ ((2 * ζ + 1) * (1 / (2 * (R : ℝ)))) ≤ Real.exp (3 / a) := by
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hRpos : (0 : ℝ) < 2 * (R : ℝ) := (Real.rpow_pos_of_pos hLpos _).trans hR
  have hlogDiv : Real.log L / (2 * (R : ℝ)) ≤ 1 / a := by
    apply (div_le_iff₀ hRpos).mpr
    calc
      _ ≤ L ^ a / a := Real.log_le_rpow_div hLpos.le ha
      _ ≤ (2 * (R : ℝ)) / a := div_le_div_of_nonneg_right hR.le ha.le
      _ = _ := by ring
  rw [Real.rpow_def_of_pos hLpos]
  apply Real.exp_le_exp.mpr
  calc
    _ = (2 * ζ + 1) * (Real.log L / (2 * (R : ℝ))) := by ring
    _ ≤ 3 * (1 / a) := mul_le_mul (by linarith only [hζ]) hlogDiv
      (div_nonneg (Real.log_nonneg hL) hRpos.le) (by norm_num)
    _ = _ := by ring


end KcThm26.MinRed

import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationSqrtBothSignsPairCount.BadSet

/-!
Elementary inequalities used in the final assembly: the choice of the arc level, the
combination of the dual bound, and the comparison of logarithmic powers with `√M`.
-/

open Real Filter

noncomputable section

namespace KcSqrtPair

/-- The sup bound at arc level `Q ≈ L^(2 k₂)`. -/
theorem sup_param {Cs : ℝ} (hCs : 0 < Cs) {d θ k₂ κ : ℕ} (hκ : κ = θ + k₂ + 1)
    (hk₂ : 2 * θ + 2 ≤ k₂) {L r W M Q : ℝ} (hL : 1 ≤ L) (hr : 0 < r) (hM : M = r ^ 2)
    (hlog : 2 * Real.log M + 1 ≤ 2 * L) (hM1 : 1 ≤ M) (hW : W = 2 ^ (d + 5) * r * L ^ κ)
    (hQ1 : Q ≤ L ^ (2 * k₂)) (hQ2 : L ^ (2 * k₂) ≤ 2 * Q) (hpoly : 32 * L ^ (4 * k₂) ≤ r) :
    32 * Q ^ 2 + Cs * (Real.sqrt (Q * M) + W ^ 2 / (Q * Real.sqrt M)) * (2 * Real.log M + 1) ≤
      (1 + 2 * Cs + 2 ^ (2 * d + 12) * Cs) * W / L ^ θ := by
  have hL0 : 0 < L := by linarith
  have hLk : 0 < L ^ (2 * k₂) := pow_pos hL0 _
  have hQ0 : 0 < Q := by linarith
  have hsqM : Real.sqrt M = r := by rw [hM, Real.sqrt_sq hr.le]
  have hM0 : 0 < M := by rw [hM]; positivity
  have hlogM : 0 ≤ 2 * Real.log M + 1 := by
    have : 0 ≤ Real.log M := Real.log_nonneg hM1
    linarith
  -- the main pieces as multiples of r * L^(k₂+1)
  set R : ℝ := r * L ^ (k₂ + 1) with hR
  have hR0 : 0 < R := by rw [hR]; positivity
  have hWLθ : W / L ^ θ = 2 ^ (d + 5) * R := by
    rw [hW, hκ, hR, pow_add, pow_add]
    field_simp
    ring
  -- T0
  have hT0 : 32 * Q ^ 2 ≤ R := by
    have h1 : Q ^ 2 ≤ L ^ (4 * k₂) := by
      calc Q ^ 2 ≤ (L ^ (2 * k₂)) ^ 2 := pow_le_pow_left₀ hQ0.le hQ1 2
        _ = L ^ (4 * k₂) := by rw [← pow_mul]; ring_nf
    have h2 : r ≤ R := by
      rw [hR]
      exact le_mul_of_one_le_right hr.le (one_le_pow₀ hL)
    nlinarith
  -- T1
  have hT1 : Cs * Real.sqrt (Q * M) * (2 * Real.log M + 1) ≤ 2 * Cs * R := by
    have hs : Real.sqrt (Q * M) ≤ L ^ k₂ * r := by
      rw [← hsqM]
      calc Real.sqrt (Q * M) ≤ Real.sqrt (L ^ (2 * k₂) * M) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = L ^ k₂ * Real.sqrt M := by
            rw [Real.sqrt_mul (by positivity), show L ^ (2 * k₂) = (L ^ k₂) ^ 2 by ring,
              Real.sqrt_sq (by positivity)]
    calc Cs * Real.sqrt (Q * M) * (2 * Real.log M + 1)
        ≤ Cs * (L ^ k₂ * r) * (2 * L) := by gcongr
      _ = 2 * Cs * R := by rw [hR, pow_succ]; ring
  -- T2
  have hT2 : Cs * (W ^ 2 / (Q * Real.sqrt M)) * (2 * Real.log M + 1) ≤
      2 ^ (2 * d + 12) * Cs * R := by
    rw [hsqM]
    have hQr : W ^ 2 / (Q * r) ≤ 2 * W ^ 2 / (L ^ (2 * k₂) * r) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ W ^ 2 * r := by positivity
      nlinarith
    have hexp : 2 * W ^ 2 / (L ^ (2 * k₂) * r) * L = 2 ^ (2 * d + 11) * r * L ^ (2 * θ + 3) := by
      rw [hW, hκ]
      field_simp
      ring
    have hLθ : L ^ (2 * θ + 3) ≤ L ^ (k₂ + 1) := pow_le_pow_right₀ hL (by omega)
    calc Cs * (W ^ 2 / (Q * r)) * (2 * Real.log M + 1)
        ≤ Cs * (2 * W ^ 2 / (L ^ (2 * k₂) * r)) * (2 * L) := by gcongr
      _ = 2 * Cs * (2 * W ^ 2 / (L ^ (2 * k₂) * r) * L) := by ring
      _ = 2 * Cs * (2 ^ (2 * d + 11) * r * L ^ (2 * θ + 3)) := by rw [hexp]
      _ ≤ 2 * Cs * (2 ^ (2 * d + 11) * r * L ^ (k₂ + 1)) := by gcongr
      _ = 2 ^ (2 * d + 12) * Cs * R := by rw [hR]; ring
  have h2d : (1 : ℝ) ≤ 2 ^ (d + 5) := one_le_pow₀ (by norm_num)
  have hsum : 32 * Q ^ 2 + Cs * (Real.sqrt (Q * M) + W ^ 2 / (Q * Real.sqrt M)) *
      (2 * Real.log M + 1) ≤ (1 + 2 * Cs + 2 ^ (2 * d + 12) * Cs) * R := by
    have : Cs * (Real.sqrt (Q * M) + W ^ 2 / (Q * Real.sqrt M)) * (2 * Real.log M + 1) =
        Cs * Real.sqrt (Q * M) * (2 * Real.log M + 1) +
          Cs * (W ^ 2 / (Q * Real.sqrt M)) * (2 * Real.log M + 1) := by ring
    rw [this]
    linarith
  have hca : 0 ≤ 1 + 2 * Cs + 2 ^ (2 * d + 12) * Cs := by positivity
  calc _ ≤ (1 + 2 * Cs + 2 ^ (2 * d + 12) * Cs) * R := hsum
    _ ≤ (1 + 2 * Cs + 2 ^ (2 * d + 12) * Cs) * (2 ^ (d + 5) * R) := by
        gcongr
        nlinarith
    _ = (1 + 2 * Cs + 2 ^ (2 * d + 12) * Cs) * W / L ^ θ := by
        rw [mul_div_assoc, hWLθ]

/-- From the squared dual bound to a bound for the number of bad shifts. -/
theorem combine_bound {b W Y L t a J₀ cL K : ℝ} {m : ℕ} (hb0 : 0 ≤ b) (hW : 0 < W) (hY : 0 < Y)
    (hL : 1 ≤ L) (ht : t = Y / L ^ 3) (hcL : 0 ≤ cL) (hK : 0 ≤ K)
    (hJ : a ^ 2 / t ^ (m - 2) * J₀ ≤ K * W * Y ^ 2 / L ^ 5)
    (hmain : (b * (W / 8)) ^ 2 ≤ (t ^ 2 * (cL * W * L) + a ^ 2 / t ^ (m - 2) * J₀) * (cL * W * L)) :
    b ≤ 8 * (cL + K + 1) * Y / L ^ 2 := by
  have hL0 : 0 < L := by linarith
  have ht2 : t ^ 2 * (cL * W * L) = cL * W * Y ^ 2 / L ^ 5 := by
    rw [ht]
    field_simp
  have hbr : t ^ 2 * (cL * W * L) + a ^ 2 / t ^ (m - 2) * J₀ ≤ (cL + K) * W * Y ^ 2 / L ^ 5 := by
    rw [ht2]
    have : (cL + K) * W * Y ^ 2 / L ^ 5 = cL * W * Y ^ 2 / L ^ 5 + K * W * Y ^ 2 / L ^ 5 := by ring
    rw [this]
    linarith
  have hcLWL : 0 ≤ cL * W * L := by positivity
  have h1 : (b * (W / 8)) ^ 2 ≤ (cL + K) * W * Y ^ 2 / L ^ 5 * (cL * W * L) :=
    hmain.trans (mul_le_mul_of_nonneg_right hbr hcLWL)
  have h2 : (cL + K) * W * Y ^ 2 / L ^ 5 * (cL * W * L) = ((cL + K) * cL) * W ^ 2 * Y ^ 2 / L ^ 4 := by
    field_simp
  rw [h2] at h1
  -- b^2 ≤ 64 (cL+K) cL Y^2 / L^4 ≤ (8 (cL+K+1) Y / L^2)^2
  have h3 : b ^ 2 ≤ (8 * (cL + K + 1) * Y / L ^ 2) ^ 2 := by
    have hW2 : 0 < W ^ 2 := by positivity
    have h4 : b ^ 2 * W ^ 2 / 64 ≤ ((cL + K) * cL) * W ^ 2 * Y ^ 2 / L ^ 4 := by
      have : (b * (W / 8)) ^ 2 = b ^ 2 * W ^ 2 / 64 := by ring
      rw [← this]; exact h1
    have h5 : b ^ 2 ≤ 64 * ((cL + K) * cL) * Y ^ 2 / L ^ 4 := by
      have h6 : b ^ 2 * W ^ 2 ≤ 64 * ((cL + K) * cL) * Y ^ 2 / L ^ 4 * W ^ 2 := by
        have := mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 64)
        calc b ^ 2 * W ^ 2 = 64 * (b ^ 2 * W ^ 2 / 64) := by ring
          _ ≤ 64 * (((cL + K) * cL) * W ^ 2 * Y ^ 2 / L ^ 4) := this
          _ = 64 * ((cL + K) * cL) * Y ^ 2 / L ^ 4 * W ^ 2 := by ring
      exact le_of_mul_le_mul_right h6 hW2
    have h7 : 64 * ((cL + K) * cL) * Y ^ 2 / L ^ 4 ≤ (8 * (cL + K + 1) * Y / L ^ 2) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, ← pow_mul]
      have hL4 : 0 < L ^ (2 * 2) := by positivity
      rw [show (2 * 2 : ℕ) = 4 by norm_num]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (cL + K) * cL ≤ (cL + K + 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg Y]
    linarith
  have h8 : 0 ≤ 8 * (cL + K + 1) * Y / L ^ 2 := by positivity
  exact (pow_le_pow_iff_left₀ hb0 h8 (by norm_num)).mp h3

/-- `d = 2`: the fourth-moment contribution. -/
theorem alg_d2 {W Y L t a J₀ ca : ℝ} (hY : 0 < Y) (hL : 1 ≤ L) (ht : t = Y / L ^ 3)
    (ha : a = ca * W / L ^ 6) (hW : W = 128 * Y ^ 2) (hJ : J₀ = 36 * Y ^ 2 * L) :
    a ^ 2 / t ^ (4 - 2) * J₀ ≤ (4608 * ca ^ 2) * W * Y ^ 2 / L ^ 5 := by
  have hL0 : 0 < L := by linarith
  apply le_of_eq
  rw [ht, ha, hJ, show (4 - 2 : ℕ) = 2 by norm_num, hW]
  field_simp
  ring

/-- `d ≥ 3`: the high-moment contribution, with `n = 2^d`. -/
theorem alg_d3 {W Y L t a J₀ ca Cp : ℝ} {d n : ℕ} (hY : 0 < Y) (hL : 1 ≤ L) (ht : t = Y / L ^ 3)
    (ha : a = ca * W / L ^ (3 * n + 3)) (hW : W = 2 ^ (d + 5) * Y ^ d) (hdn : d ≤ 2 * n + 2)
    (hJ : J₀ = Cp * Y ^ (2 * n + 2 - d)) (hCp : 0 ≤ Cp) :
    a ^ 2 / t ^ (2 * n + 2 - 2) * J₀ ≤ (ca ^ 2 * Cp * 2 ^ (d + 5)) * W * Y ^ 2 / L ^ 5 := by
  have hL0 : 0 < L := by linarith
  have hYd : Y ^ (2 * n + 2 - d) * Y ^ d = Y ^ (2 * n) * Y ^ 2 := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hsub : 2 * n + 2 - 2 = 2 * n := by omega
  rw [hsub, ht, ha, hJ]
  have hlhs : (ca * W / L ^ (3 * n + 3)) ^ 2 / (Y / L ^ 3) ^ (2 * n) * (Cp * Y ^ (2 * n + 2 - d)) =
      ca ^ 2 * Cp * W * (W * Y ^ (2 * n + 2 - d)) / (Y ^ (2 * n) * L ^ 6) := by
    rw [div_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul]
    have h1 : L ^ ((3 * n + 3) * 2) = L ^ (3 * (2 * n)) * L ^ 6 := by
      rw [← pow_add]; congr 1; ring
    rw [h1, show L ^ (3 * (2 * n)) = (L ^ 3) ^ (2 * n) by rw [← pow_mul]]
    field_simp
  rw [hlhs]
  have hWY : W * Y ^ (2 * n + 2 - d) = 2 ^ (d + 5) * (Y ^ (2 * n) * Y ^ 2) := by
    rw [hW, mul_assoc, mul_comm (Y ^ d), hYd]
  rw [hWY]
  have hY2n : 0 < Y ^ (2 * n) := pow_pos hY _
  have hrw : ca ^ 2 * Cp * W * (2 ^ (d + 5) * (Y ^ (2 * n) * Y ^ 2)) / (Y ^ (2 * n) * L ^ 6) =
      (ca ^ 2 * Cp * 2 ^ (d + 5)) * W * Y ^ 2 / L ^ 6 := by
    field_simp
  rw [hrw]
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hc : 0 ≤ (ca ^ 2 * Cp * 2 ^ (d + 5)) * W * Y ^ 2 := by positivity
  apply div_le_div_of_nonneg_left hc (by positivity)
  calc L ^ 5 = L ^ 5 * 1 := (mul_one _).symm
    _ ≤ L ^ 5 * L := by gcongr
    _ = L ^ 6 := by ring

/-- Logarithmic powers are eventually below `√x`. -/
theorem eventually_logpow_le_sqrt (c : ℝ) (K : ℕ) :
    ∀ᶠ x : ℝ in atTop, c * Real.log (3 * x) ^ K ≤ Real.sqrt x := by
  have h := KcWPM.eventually_log_pow_le_rpow (max c 0 * 2 ^ K) K (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hl3 : Real.log (3 * x) ≤ 2 * (Real.log x + 1) := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    have : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    linarith
  have hl30 : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
  have hpow : Real.log (3 * x) ^ K ≤ 2 ^ K * (Real.log x + 1) ^ K := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hl30 hl3 K
  rw [Real.sqrt_eq_rpow]
  calc c * Real.log (3 * x) ^ K ≤ max c 0 * Real.log (3 * x) ^ K := by
        gcongr; exact le_max_left _ _
    _ ≤ max c 0 * (2 ^ K * (Real.log x + 1) ^ K) := by
        gcongr
    _ = max c 0 * 2 ^ K * (Real.log x + 1) ^ K := by ring
    _ ≤ x ^ (1 / 2 : ℝ) := hx

end KcSqrtPair

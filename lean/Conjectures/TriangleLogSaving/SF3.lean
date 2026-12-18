import Conjectures.TriangleLogSaving.SF3.Part4

open Finset MeasureTheory Filter Topology

noncomputable section

private lemma sf3_fac300_pos : (0 : ℝ) < ((300 : ℕ).factorial : ℝ) :=
  Nat.cast_pos.mpr (Nat.factorial_pos 300)

private lemma sf3_log2_ceil_le (x : ℝ) (hx : 1 ≤ x) :
    (Nat.log 2 ⌈x⌉₊ : ℝ) + 1 ≤ 400 * x ^ (1 / 100 : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  have hN_pos : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  have h2pow : ((2 ^ Nat.log 2 ⌈x⌉₊ : ℕ) : ℝ) ≤ 2 * x := by
    have h1 : 2 ^ Nat.log 2 ⌈x⌉₊ ≤ ⌈x⌉₊ := Nat.pow_log_le_self 2 (by omega)
    have h1r : ((2 ^ Nat.log 2 ⌈x⌉₊ : ℕ) : ℝ) ≤ (⌈x⌉₊ : ℝ) := by exact_mod_cast h1
    have h2r : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
    linarith
  have h2rpow : (2 : ℝ) ^ (1 / 100 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 100 : ℝ) ≤ 1)
  calc
    (Nat.log 2 ⌈x⌉₊ : ℝ) + 1
      ≤ 200 * ((2 ^ Nat.log 2 ⌈x⌉₊ : ℕ) : ℝ) ^ (1 / 100 : ℝ) := sf3_nat_log_rpow_le _
    _ ≤ 200 * (2 * x) ^ (1 / 100 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact Real.rpow_le_rpow (by positivity) h2pow (by norm_num)
    _ = 200 * (2 : ℝ) ^ (1 / 100 : ℝ) * x ^ (1 / 100 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hx0]; ring
    _ ≤ 200 * 2 * x ^ (1 / 100 : ℝ) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2rpow (by norm_num)) (by positivity)
    _ = 400 * x ^ (1 / 100 : ℝ) := by ring

private lemma sf3_log2_nat_le (n : ℕ) (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) + 1 ≤ 200 * (n : ℝ) ^ (1 / 100 : ℝ) := by
  have h1 : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  calc
    (Nat.log 2 n : ℝ) + 1 ≤ 200 * ((2 ^ Nat.log 2 n : ℕ) : ℝ) ^ (1 / 100 : ℝ) := sf3_nat_log_rpow_le _
    _ ≤ 200 * (n : ℝ) ^ (1 / 100 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)

private def sf3_C_mid_0 (c d C_d F300 : ℝ) : ℝ :=
  24 * (2 * C_d * c +
    2 * (40000 * d ^ 2) *
      (300000 * c * d + 65536 * 8 * (3 / 2) * c * d + 2048 * c + 1024 * 4002) +
    4 * F300 * d) + 4 * d

private def sf3_C_tail_0 (c d : ℝ) : ℝ :=
  48 * c * d + 128 * 12 * 1600 * c ^ 2 * d ^ 2 + 144 * 1600 * c ^ (3 / 2 : ℝ) * d + 6 * c ^ 2 * d

private def sf3_C_err (c d C_d F300 : ℝ) : ℝ :=
  12 * sf3_C_mid_0 c d C_d F300 + 6 * sf3_C_tail_0 c d + 1

set_option maxHeartbeats 1200000 in
private lemma sf3_mid_general_bound (c d C_d F300 h Y : ℝ) (A Z K T0 T1 : ℕ)
    (hc : 0 < c) (hd : 1 ≤ d) (hCd : 0 < C_d) (hF300 : F300 = ((300 : ℕ).factorial : ℝ)) (hF300_pos : 0 < F300)
    (hh1 : 1 ≤ h) (hh0 : 0 < h) (hY_pos : 0 < Y) (hY_lo : h ^ (5 / 2 : ℝ) / d ≤ Y)
    (h40c : 40 * c ≤ h ^ (1 / 50 : ℝ)) (h40d : 40 * d ≤ h ^ (1 / 50 : ℝ)) (hd_le_h50 : d ≤ h ^ (1 / 50 : ℝ))
    (hu1 : 1 ≤ c * h) (hA1 : 1 ≤ A) (hA_lo' : h ^ (51 / 100 : ℝ) / 2 ≤ (A : ℝ)) (hA_u : 2 * (c * h) ≤ ((A : ℝ) / 2) ^ 2)
    (hZ_hi : (Z : ℝ) ≤ Y ^ (1 / 4 : ℝ) * h ^ (3 / 10 : ℝ)) (hZ_hi_h : (Z : ℝ) ≤ d ^ (1 / 4 : ℝ) * h ^ (57 / 40 : ℝ))
    (hZ_sq_le_Y : (Z : ℝ) ^ 2 ≤ Y)
    (hT0_1 : 1 ≤ T0) (hT01 : T0 ≤ T1) (hT0_lo : h ^ (2 / 5 : ℝ) / 2 ≤ (T0 : ℝ)) (hT0_hi : (T0 : ℝ) ≤ h ^ (2 / 5 : ℝ))
    (hT1_lo : h ^ (11 / 20 : ℝ) / 2 ≤ (T1 : ℝ)) (hT1_hi : (T1 : ℝ) ≤ h ^ (11 / 20 : ℝ)) (hT1_u : c * h ≤ (T1 : ℝ) ^ 2)
    (hK1 : 1 ≤ K) (hK_lo : h ^ (10 : ℕ) ≤ (K : ℝ)) (hK_hi : (K : ℝ) ≤ 2 * h ^ (10 : ℕ))
    (hlogK_le : (Nat.log 2 K : ℝ) + 2 ≤ 4002 * h ^ (1 / 100 : ℝ))
    (hmid : ∀ (L0 R0 u θ : ℝ) (A U K T0 T1 : ℕ),
      L0 ≤ R0 → 0 < R0 - L0 → 1 ≤ u → 1 ≤ A → A ≤ U → 1 ≤ K →
      0 < θ → θ ≤ 1 / (16 * u) → 4 * (U : ℝ) ^ 2 * θ ≤ 1 / 2 →
      2 * u ≤ ((A : ℝ) / 2) ^ 2 → 1 ≤ T0 → T0 ≤ T1 → u ≤ (T1 : ℝ) ^ 2 →
      ∫ x in Set.Icc L0 R0, (∑ r ∈ Ioc A U, sf3_mu r * sf3_D u (r ^ 2) x) ^ 2 ≤
        24 * (R0 - L0) * (C_d * u / (A : ℝ) +
          2 * ((Nat.log 2 U : ℝ) + 1) ^ 2 *
            (200000 * u * (U : ℝ) ^ 2 * θ +
             65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3 +
             1024 * u / (T1 : ℝ) + 1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2)) +
          ((300 : ℕ).factorial : ℝ) * (U : ℝ) ^ 2 * (K : ℝ) ^ 2 /
            (Real.pi * ((R0 - L0) * θ) ^ 2) ^ 300) +
        2 * (U : ℝ) ^ 2 * ((R0 - L0) + (U : ℝ) ^ 2) / (K : ℝ))
    (L0 R0 : ℝ) (U : ℕ) (hLR : L0 ≤ R0) (hW_lo : Y ≤ R0 - L0) (_hW_hi : R0 - L0 ≤ (3 / 2 : ℝ) * Y)
    (hAU : A ≤ U) (hUZ : U ≤ Z) :
    ∫ x in Set.Icc L0 R0, (∑ r ∈ Ioc A U, sf3_mu r * sf3_D (c * h) (r ^ 2) x) ^ 2 ≤
      sf3_C_mid_0 c d C_d F300 * (R0 - L0) * h ^ (99 / 200 : ℝ) := by
  let u := c * h
  let W0 := R0 - L0
  have hW_pos : 0 < W0 := by dsimp [W0]; linarith
  let θ : ℝ := h ^ (1 / 20 : ℝ) / W0
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_u : θ ≤ 1 / (16 * u) := by
    have hc16 : 16 * c * d ≤ h ^ (29 / 20 : ℝ) := by
      have h1 : 16 * c * d ≤ h ^ (1 / 50 : ℝ) * h ^ (1 / 50 : ℝ) :=
        mul_le_mul ((by linarith : 16 * c ≤ 40 * c).trans h40c) hd_le_h50 (by positivity) (by positivity)
      have h2 : h ^ (1 / 50 : ℝ) * h ^ (1 / 50 : ℝ) = h ^ (1 / 25 : ℝ) := by
        rw [← Real.rpow_add hh0]; norm_num
      exact h1.trans (h2.trans_le (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)))
    have h16u : 16 * u * h ^ (1 / 20 : ℝ) ≤ W0 := by
      calc
        16 * u * h ^ (1 / 20 : ℝ) = (16 * c * d) * h ^ (21 / 20 : ℝ) / d := by
          have hpow21 : h * h ^ (1 / 20 : ℝ) = h ^ (21 / 20 : ℝ) := by
            rw [← Real.rpow_one_add' hh0.le (by norm_num : (1 : ℝ) + 1 / 20 ≠ 0)]; norm_num
          have hd0 : d ≠ 0 := by linarith
          calc
            16 * u * h ^ (1 / 20 : ℝ) = 16 * c * (h * h ^ (1 / 20 : ℝ)) := by dsimp [u]; ring
            _ = 16 * c * h ^ (21 / 20 : ℝ) := by rw [hpow21]
            _ = (16 * c * d) * h ^ (21 / 20 : ℝ) / d := by field_simp
        _ ≤ h ^ (29 / 20 : ℝ) * h ^ (21 / 20 : ℝ) / d := by
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc16 (by positivity)) (by positivity)
        _ = h ^ (5 / 2 : ℝ) / d := by
            rw [← Real.rpow_add hh0]; norm_num
        _ ≤ Y := hY_lo
        _ ≤ W0 := hW_lo
    dsimp [θ]
    rw [div_le_div_iff₀ hW_pos (by positivity)]
    linarith
  have hθ_U : 4 * (U : ℝ) ^ 2 * θ ≤ 1 / 2 := by
    have hUZr : (U : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hUZ
    have hU2 : (U : ℝ) ^ 2 ≤ Y ^ (1 / 2 : ℝ) * h ^ (3 / 5 : ℝ) := by
      calc
        (U : ℝ) ^ 2 ≤ (Z : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hUZr 2
        _ ≤ (Y ^ (1 / 4 : ℝ) * h ^ (3 / 10 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hZ_hi 2
        _ = Y ^ (1 / 2 : ℝ) * h ^ (3 / 5 : ℝ) := by
            rw [mul_pow, ← Real.rpow_two, ← Real.rpow_two, ← Real.rpow_mul hY_pos.le,
              ← Real.rpow_mul hh0.le]
            norm_num
    have hY_neg : Y ^ (-1 / 2 : ℝ) ≤ d ^ (1 / 2 : ℝ) * h ^ (-5 / 4 : ℝ) := by
      have hY_lo' : h ^ (5 / 2 : ℝ) / d ≤ Y := hY_lo
      have hpow := Real.rpow_le_rpow (by positivity) hY_lo' (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hinv : Y ^ (-1 / 2 : ℝ) = (Y ^ (1 / 2 : ℝ))⁻¹ := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hY_pos.le]
      rw [hinv]
      calc
        (Y ^ (1 / 2 : ℝ))⁻¹ ≤ (((h ^ (5 / 2 : ℝ) / d) ^ (1 / 2 : ℝ)))⁻¹ :=
          inv_anti₀ (by positivity) hpow
        _ = (h ^ (5 / 4 : ℝ) / d ^ (1 / 2 : ℝ))⁻¹ := by
            rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hh0.le]
            norm_num
        _ = d ^ (1 / 2 : ℝ) * (h ^ (5 / 4 : ℝ))⁻¹ := by rw [inv_div]; ring
        _ = d ^ (1 / 2 : ℝ) * h ^ (-5 / 4 : ℝ) := by
            rw [← Real.rpow_neg hh0.le]; norm_num
    have hd_half : d ^ (1 / 2 : ℝ) ≤ d := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hd8 : 8 * d ≤ h ^ (3 / 5 : ℝ) :=
      (by linarith : 8 * d ≤ 40 * d).trans (h40d.trans (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)))
    calc
      4 * (U : ℝ) ^ 2 * θ ≤ 4 * (Y ^ (1 / 2 : ℝ) * h ^ (3 / 5 : ℝ)) * (h ^ (1 / 20 : ℝ) / Y) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hU2 (by norm_num)) ?_ hθ_pos.le (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) hY_pos hW_lo
      _ = 4 * Y ^ (-1 / 2 : ℝ) * h ^ (13 / 20 : ℝ) := by
          have hYdiv : Y ^ (1 / 2 : ℝ) / Y = Y ^ (-1 / 2 : ℝ) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one Y, ← Real.rpow_add hY_pos]
            norm_num
          have hhadd : h ^ (3 / 5 : ℝ) * h ^ (1 / 20 : ℝ) = h ^ (13 / 20 : ℝ) := by
            rw [← Real.rpow_add hh0]; norm_num
          calc
            4 * (Y ^ (1 / 2 : ℝ) * h ^ (3 / 5 : ℝ)) * (h ^ (1 / 20 : ℝ) / Y)
              = 4 * (Y ^ (1 / 2 : ℝ) / Y) * (h ^ (3 / 5 : ℝ) * h ^ (1 / 20 : ℝ)) := by ring
            _ = 4 * Y ^ (-1 / 2 : ℝ) * h ^ (13 / 20 : ℝ) := by rw [hYdiv, hhadd]
      _ ≤ 4 * (d ^ (1 / 2 : ℝ) * h ^ (-5 / 4 : ℝ)) * h ^ (13 / 20 : ℝ) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY_neg (by norm_num)) (by positivity)
      _ = 4 * d ^ (1 / 2 : ℝ) * h ^ (-3 / 5 : ℝ) := by
          rw [mul_assoc, mul_assoc, ← Real.rpow_add hh0]; norm_num; ring
      _ ≤ 4 * d / h ^ (3 / 5 : ℝ) := by
          rw [show (-3 / 5 : ℝ) = -(3 / 5 : ℝ) by ring, Real.rpow_neg hh0.le, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 4 * d / (8 * d) := div_le_div_of_nonneg_left (by positivity) (by positivity) hd8
      _ = 1 / 2 := by field_simp; ring
  have hU1 : 1 ≤ U := hA1.trans hAU
  have hU_hi : (U : ℝ) ≤ d ^ (1 / 4 : ℝ) * h ^ (57 / 40 : ℝ) :=
    (by exact_mod_cast hUZ : (U : ℝ) ≤ (Z : ℝ)).trans hZ_hi_h
  have hlogU_sq : ((Nat.log 2 U : ℝ) + 1) ^ 2 ≤ 40000 * d ^ 2 * h ^ (3 / 100 : ℝ) := by
    have h1 : (Nat.log 2 U : ℝ) + 1 ≤ 200 * (U : ℝ) ^ (1 / 100 : ℝ) := sf3_log2_nat_le U hU1
    have h2 : (U : ℝ) ^ (1 / 100 : ℝ) ≤ d * h ^ (3 / 200 : ℝ) := by
      calc
        (U : ℝ) ^ (1 / 100 : ℝ) ≤ (d ^ (1 / 4 : ℝ) * h ^ (57 / 40 : ℝ)) ^ (1 / 100 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hU_hi (by norm_num)
        _ = d ^ (1 / 400 : ℝ) * h ^ (57 / 4000 : ℝ) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
              ← Real.rpow_mul hh0.le]
            norm_num
        _ ≤ d * h ^ (3 / 200 : ℝ) := by
            refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)) (by positivity) (by positivity)
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd (by norm_num : (1 / 400 : ℝ) ≤ 1)
    have h3 : (Nat.log 2 U : ℝ) + 1 ≤ 200 * d * h ^ (3 / 200 : ℝ) := by linarith
    calc
      ((Nat.log 2 U : ℝ) + 1) ^ 2 ≤ (200 * d * h ^ (3 / 200 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      _ = 40000 * d ^ 2 * h ^ (3 / 100 : ℝ) := by
          rw [mul_pow, mul_pow, ← Real.rpow_two (h ^ (3 / 200 : ℝ)), ← Real.rpow_mul hh0.le]; norm_num
  have hY_neg : Y ^ (-1 / 2 : ℝ) ≤ d ^ (1 / 2 : ℝ) * h ^ (-5 / 4 : ℝ) := by
    have hpow := Real.rpow_le_rpow (by positivity) hY_lo (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hY_pos.le]
    calc
      (Y ^ (1 / 2 : ℝ))⁻¹ ≤ ((h ^ (5 / 2 : ℝ) / d) ^ (1 / 2 : ℝ))⁻¹ := inv_anti₀ (by positivity) hpow
      _ = d ^ (1 / 2 : ℝ) * h ^ (-5 / 4 : ℝ) := by
          rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hh0.le, inv_div,
            div_eq_mul_inv, ← Real.rpow_neg hh0.le]
          norm_num
  have hd_half : d ^ (1 / 2 : ℝ) ≤ d := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hU_sq_Y : (U : ℝ) ^ 2 ≤ Y ^ (1 / 2 : ℝ) * h ^ (3 / 5 : ℝ) := by
    have hUZr : (U : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hUZ
    calc
      (U : ℝ) ^ 2 ≤ (Z : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hUZr 2
      _ ≤ (Y ^ (1 / 4 : ℝ) * h ^ (3 / 10 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hZ_hi 2
      _ = Y ^ (1 / 2 : ℝ) * h ^ (3 / 5 : ℝ) := by
          rw [mul_pow, ← Real.rpow_two, ← Real.rpow_two, ← Real.rpow_mul hY_pos.le,
            ← Real.rpow_mul hh0.le]; norm_num
  have h_uU2θ : u * (U : ℝ) ^ 2 * θ ≤ c * d * h ^ (2 / 5 : ℝ) := by
    calc
      u * (U : ℝ) ^ 2 * θ ≤ (c * h) * (Y ^ (1 / 2 : ℝ) * h ^ (3 / 5 : ℝ)) * (h ^ (1 / 20 : ℝ) / Y) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hU_sq_Y (by positivity)) ?_ hθ_pos.le (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) hY_pos hW_lo
      _ = c * Y ^ (-1 / 2 : ℝ) * h ^ (33 / 20 : ℝ) := by
          have hYdiv : Y ^ (1 / 2 : ℝ) / Y = Y ^ (-1 / 2 : ℝ) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one Y, ← Real.rpow_add hY_pos]; norm_num
          have hhadd : h * h ^ (3 / 5 : ℝ) * h ^ (1 / 20 : ℝ) = h ^ (33 / 20 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hh0, ← Real.rpow_one_add' hh0.le (by norm_num : (1 : ℝ) + (3 / 5 + 1 / 20) ≠ 0)]; norm_num
          calc
            c * h * (Y ^ (1 / 2 : ℝ) * h ^ (3 / 5 : ℝ)) * (h ^ (1 / 20 : ℝ) / Y)
              = c * (Y ^ (1 / 2 : ℝ) / Y) * (h * h ^ (3 / 5 : ℝ) * h ^ (1 / 20 : ℝ)) := by ring
            _ = c * Y ^ (-1 / 2 : ℝ) * h ^ (33 / 20 : ℝ) := by rw [hYdiv, hhadd]
      _ ≤ c * (d ^ (1 / 2 : ℝ) * h ^ (-5 / 4 : ℝ)) * h ^ (33 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY_neg hc.le) (by positivity)
      _ = c * d ^ (1 / 2 : ℝ) * h ^ (2 / 5 : ℝ) := by
          rw [mul_assoc, mul_assoc, ← Real.rpow_add hh0]; norm_num; ring
      _ ≤ c * d * h ^ (2 / 5 : ℝ) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_half hc.le) (by positivity)
  have ht1 : C_d * u / (A : ℝ) ≤ 2 * C_d * c * h ^ (99 / 200 : ℝ) := by
    calc
      C_d * u / (A : ℝ) ≤ C_d * (c * h) / (h ^ (51 / 100 : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hA_lo'
      _ = 2 * C_d * c * h ^ (49 / 100 : ℝ) := by
          rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hh0.le]
          calc
            C_d * (c * h) * 2 * h ^ (-(51 / 100 : ℝ))
              = 2 * C_d * c * (h * h ^ (-(51 / 100 : ℝ))) := by ring
            _ = 2 * C_d * c * h ^ (49 / 100 : ℝ) := by
              rw [← Real.rpow_one_add' hh0.le (by norm_num)]; norm_num
      _ ≤ 2 * C_d * c * h ^ (99 / 200 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)) (by positivity)
  have ht2 : 200000 * u * (U : ℝ) ^ 2 * θ ≤ 200000 * c * d * h ^ (2 / 5 : ℝ) := by
    calc
      200000 * u * (U : ℝ) ^ 2 * θ = 200000 * (u * (U : ℝ) ^ 2 * θ) := by ring
      _ ≤ 200000 * (c * d * h ^ (2 / 5 : ℝ)) := mul_le_mul_of_nonneg_left h_uU2θ (by norm_num)
      _ = 200000 * c * d * h ^ (2 / 5 : ℝ) := by ring
  have ht3 : 65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3 ≤
      65536 * 8 * c * d * h ^ (2 / 5 : ℝ) := by
    have hT_ratio : (T1 : ℝ) ^ 2 / (T0 : ℝ) ^ 3 ≤ 8 := by
      have h1 : (T1 : ℝ) ^ 2 ≤ h ^ (11 / 10 : ℝ) := by
        calc
          (T1 : ℝ) ^ 2 ≤ (h ^ (11 / 20 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hT1_hi 2
          _ = h ^ (11 / 10 : ℝ) := by rw [← Real.rpow_two, ← Real.rpow_mul hh0.le]; norm_num
      have h2 : h ^ (6 / 5 : ℝ) / 8 ≤ (T0 : ℝ) ^ 3 := by
        calc
          h ^ (6 / 5 : ℝ) / 8 = (h ^ (2 / 5 : ℝ) / 2) ^ (3 : ℕ) := by
            rw [div_pow, ← Real.rpow_natCast (h ^ (2 / 5 : ℝ)) 3, ← Real.rpow_mul hh0.le]; norm_num
          _ ≤ (T0 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hT0_lo 3
      calc
        (T1 : ℝ) ^ 2 / (T0 : ℝ) ^ 3 ≤ h ^ (11 / 10 : ℝ) / (h ^ (6 / 5 : ℝ) / 8) :=
          div_le_div₀ (by positivity) h1 (by positivity) h2
        _ = 8 * h ^ (-1 / 10 : ℝ) := by
            rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hh0.le]
            calc
              h ^ (11 / 10 : ℝ) * 8 * h ^ (-(6 / 5 : ℝ))
                = 8 * (h ^ (11 / 10 : ℝ) * h ^ (-(6 / 5 : ℝ))) := by ring
              _ = 8 * h ^ (-1 / 10 : ℝ) := by rw [← Real.rpow_add hh0]; norm_num
        _ ≤ 8 * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact Real.rpow_le_one_of_one_le_of_nonpos hh1 (by norm_num)
        _ = 8 := mul_one 8
    calc
      65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3
        = 65536 * (u * (U : ℝ) ^ 2 * θ) * ((T1 : ℝ) ^ 2 / (T0 : ℝ) ^ 3) := by ring
      _ ≤ 65536 * (c * d * h ^ (2 / 5 : ℝ)) * 8 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h_uU2θ (by norm_num)) hT_ratio (by positivity) (by positivity)
      _ = 65536 * 8 * c * d * h ^ (2 / 5 : ℝ) := by ring
  have ht4 : 1024 * u / (T1 : ℝ) ≤ 2048 * c * h ^ (9 / 20 : ℝ) := by
    calc
      1024 * u / (T1 : ℝ) ≤ 1024 * (c * h) / (h ^ (11 / 20 : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hT1_lo
      _ = 2048 * c * h ^ (9 / 20 : ℝ) := by
          rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hh0.le]
          calc
            1024 * (c * h) * 2 * h ^ (-(11 / 20 : ℝ))
              = 2048 * c * (h * h ^ (-(11 / 20 : ℝ))) := by ring
            _ = 2048 * c * h ^ (9 / 20 : ℝ) := by
              rw [← Real.rpow_one_add' hh0.le (by norm_num)]; norm_num
  have ht5 : 1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2) ≤ 1024 * 4002 * h ^ (41 / 100 : ℝ) := by
    calc
      1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2)
        ≤ 1024 * h ^ (2 / 5 : ℝ) * (4002 * h ^ (1 / 100 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hT0_hi (by norm_num)) hlogK_le (by positivity) (by positivity)
      _ = 1024 * 4002 * h ^ (41 / 100 : ℝ) := by
          rw [mul_assoc, mul_assoc, mul_comm (h ^ (2 / 5 : ℝ)), mul_assoc, ← Real.rpow_add hh0]; norm_num; try ring
  have hnear_sum : 2 * ((Nat.log 2 U : ℝ) + 1) ^ 2 *
        (200000 * u * (U : ℝ) ^ 2 * θ +
         65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3 +
         1024 * u / (T1 : ℝ) + 1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2)) ≤
      2 * (40000 * d ^ 2) *
        (300000 * c * d + 65536 * 8 * (3 / 2) * c * d + 2048 * c + 1024 * 4002) * h ^ (99 / 200 : ℝ) := by
    have hbr_le : 200000 * u * (U : ℝ) ^ 2 * θ +
        65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3 +
        1024 * u / (T1 : ℝ) + 1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2) ≤
        (300000 * c * d + 65536 * 8 * (3 / 2) * c * d + 2048 * c + 1024 * 4002) * h ^ (9 / 20 : ℝ) := by
      have hp1 : h ^ (2 / 5 : ℝ) ≤ h ^ (9 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)
      have hp2 : h ^ (41 / 100 : ℝ) ≤ h ^ (9 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)
      calc
        _ ≤ 200000 * c * d * h ^ (2 / 5 : ℝ) + 65536 * 8 * c * d * h ^ (2 / 5 : ℝ) +
            2048 * c * h ^ (9 / 20 : ℝ) + 1024 * 4002 * h ^ (41 / 100 : ℝ) := by linarith
        _ ≤ 300000 * c * d * h ^ (9 / 20 : ℝ) + 65536 * 8 * (3 / 2) * c * d * h ^ (9 / 20 : ℝ) +
            2048 * c * h ^ (9 / 20 : ℝ) + 1024 * 4002 * h ^ (9 / 20 : ℝ) := by
            have h920_nn : 0 ≤ h ^ (9 / 20 : ℝ) := by positivity
            have ha1 : 200000 * c * d * h ^ (2 / 5 : ℝ) ≤ 300000 * c * d * h ^ (9 / 20 : ℝ) :=
              (mul_le_mul_of_nonneg_left hp1 (by positivity)).trans
                (mul_le_mul_of_nonneg_right (by nlinarith [hc, hd]) h920_nn)
            have ha2 : 65536 * 8 * c * d * h ^ (2 / 5 : ℝ) ≤ 65536 * 8 * (3 / 2) * c * d * h ^ (9 / 20 : ℝ) :=
              (mul_le_mul_of_nonneg_left hp1 (by positivity)).trans
                (mul_le_mul_of_nonneg_right (by nlinarith [hc, hd]) h920_nn)
            have ha4 : 1024 * 4002 * h ^ (41 / 100 : ℝ) ≤ 1024 * 4002 * h ^ (9 / 20 : ℝ) :=
              mul_le_mul_of_nonneg_left hp2 (by norm_num)
            linarith
        _ = _ := by ring
    calc
      2 * ((Nat.log 2 U : ℝ) + 1) ^ 2 * _
        ≤ 2 * (40000 * d ^ 2 * h ^ (3 / 100 : ℝ)) *
            ((300000 * c * d + 65536 * 8 * (3 / 2) * c * d + 2048 * c + 1024 * 4002) * h ^ (9 / 20 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlogU_sq (by norm_num)) hbr_le (by positivity) (by positivity)
      _ = 2 * (40000 * d ^ 2) *
            (300000 * c * d + 65536 * 8 * (3 / 2) * c * d + 2048 * c + 1024 * 4002) * h ^ (48 / 100 : ℝ) := by
          have hadd : h ^ (3 / 100 : ℝ) * h ^ (9 / 20 : ℝ) = h ^ (48 / 100 : ℝ) := by
            rw [← Real.rpow_add hh0]; norm_num
          rw [show 2 * (40000 * d ^ 2 * h ^ (3 / 100 : ℝ)) *
              ((300000 * c * d + 65536 * 8 * (3 / 2) * c * d + 2048 * c + 1024 * 4002) * h ^ (9 / 20 : ℝ)) =
              2 * (40000 * d ^ 2) *
                (300000 * c * d + 65536 * 8 * (3 / 2) * c * d + 2048 * c + 1024 * 4002) *
                (h ^ (3 / 100 : ℝ) * h ^ (9 / 20 : ℝ)) by ring, hadd]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)) (by positivity)
  have hU2_h : (U : ℝ) ^ 2 ≤ d * h ^ (3 : ℕ) := by
    calc
      (U : ℝ) ^ 2 ≤ (d ^ (1 / 4 : ℝ) * h ^ (57 / 40 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hU_hi 2
      _ = d ^ (1 / 2 : ℝ) * h ^ (57 / 20 : ℝ) := by
          rw [mul_pow, ← Real.rpow_two, ← Real.rpow_two, ← Real.rpow_mul (by positivity),
            ← Real.rpow_mul hh0.le]; norm_num
      _ ≤ d * h ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast h 3]
          exact mul_le_mul hd_half (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)) (by positivity) (by positivity)
  have ht_tail : F300 * (U : ℝ) ^ 2 * (K : ℝ) ^ 2 / (Real.pi * (W0 * θ) ^ 2) ^ 300 ≤
      4 * F300 * d * h ^ (99 / 200 : ℝ) := by
    have hWθ : W0 * θ = h ^ (1 / 20 : ℝ) := by dsimp [θ]; field_simp
    have hden : h ^ (30 : ℕ) ≤ (Real.pi * (W0 * θ) ^ 2) ^ 300 := by
      rw [hWθ]
      have h1 : h ^ (1 / 10 : ℝ) ≤ Real.pi * (h ^ (1 / 20 : ℝ)) ^ 2 := by
        have : (h ^ (1 / 20 : ℝ)) ^ 2 = h ^ (1 / 10 : ℝ) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hh0.le]; norm_num
        rw [this]
        exact le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])
      calc
        h ^ (30 : ℕ) = (h ^ (1 / 10 : ℝ)) ^ (300 : ℕ) := by
          rw [← Real.rpow_natCast h 30, ← Real.rpow_natCast (h ^ (1 / 10 : ℝ)) 300, ← Real.rpow_mul hh0.le]; norm_num
        _ ≤ (Real.pi * (h ^ (1 / 20 : ℝ)) ^ 2) ^ 300 := pow_le_pow_left₀ (by positivity) h1 300
    have hK2_h : (K : ℝ) ^ 2 ≤ 4 * h ^ (20 : ℕ) := by
      calc
        (K : ℝ) ^ 2 ≤ (2 * h ^ (10 : ℕ)) ^ 2 := pow_le_pow_left₀ (by positivity) hK_hi 2
        _ = 4 * h ^ (20 : ℕ) := by ring
    calc
      F300 * (U : ℝ) ^ 2 * (K : ℝ) ^ 2 / (Real.pi * (W0 * θ) ^ 2) ^ 300
        ≤ F300 * (d * h ^ (3 : ℕ)) * (4 * h ^ (20 : ℕ)) / h ^ (30 : ℕ) := by
          exact div_le_div₀
            (mul_nonneg (mul_nonneg hF300_pos.le (mul_nonneg (by linarith) (pow_nonneg hh0.le 3)))
              (mul_nonneg (by norm_num) (pow_nonneg hh0.le 20)))
            (mul_le_mul (mul_le_mul_of_nonneg_left hU2_h hF300_pos.le) hK2_h (sq_nonneg _)
              (mul_nonneg hF300_pos.le (mul_nonneg (by linarith) (pow_nonneg hh0.le 3))))
            (pow_pos hh0 30) hden
      _ = 4 * F300 * d * (h ^ (23 : ℕ) / h ^ (30 : ℕ)) := by
          have hpow23 : h ^ (3 : ℕ) * h ^ (20 : ℕ) = h ^ (23 : ℕ) := by rw [← pow_add]
          have halg (f1 d1 a1 b1 c1 : ℝ) :
              f1 * (d1 * a1) * (4 * b1) / c1 = 4 * f1 * d1 * ((a1 * b1) / c1) := by ring
          rw [halg, hpow23]
      _ ≤ 4 * F300 * d * h ^ (99 / 200 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by norm_num) hF300_pos.le) (by linarith))
          have : h ^ (23 : ℕ) / h ^ (30 : ℕ) ≤ 1 :=
            div_le_one_of_le₀ (pow_le_pow_right₀ hh1 (by norm_num)) (pow_nonneg hh0.le 30)
          exact this.trans (Real.one_le_rpow hh1 (by norm_num))
  have ht_E : 2 * (U : ℝ) ^ 2 * (W0 + (U : ℝ) ^ 2) / (K : ℝ) ≤ 4 * d * W0 * h ^ (99 / 200 : ℝ) := by
    have hUZr : (U : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hUZ
    have hU2_W : (U : ℝ) ^ 2 ≤ W0 := ((pow_le_pow_left₀ (by positivity) hUZr 2).trans hZ_sq_le_Y).trans hW_lo
    calc
      2 * (U : ℝ) ^ 2 * (W0 + (U : ℝ) ^ 2) / (K : ℝ)
        ≤ 2 * (d * h ^ (3 : ℕ)) * (W0 + W0) / h ^ (10 : ℕ) := by
          exact div_le_div₀ (by positivity)
            (mul_le_mul (mul_le_mul_of_nonneg_left hU2_h (by norm_num)) (by linarith) (by positivity) (by positivity))
            (by positivity) hK_lo
      _ = 4 * d * W0 * (h ^ (3 : ℕ) / h ^ (10 : ℕ)) := by ring
      _ ≤ 4 * d * W0 * h ^ (99 / 200 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (div_le_one_of_le₀ (pow_le_pow_right₀ hh1 (by norm_num)) (by positivity)).trans
            (Real.one_le_rpow hh1 (by norm_num))
  have hbase := hmid L0 R0 u θ A U K T0 T1 hLR hW_pos hu1 hA1 hAU hK1 hθ_pos hθ_u hθ_U hA_u hT0_1 hT01 hT1_u
  rw [← hF300] at hbase
  calc
    ∫ x in Set.Icc L0 R0, (∑ r ∈ Ioc A U, sf3_mu r * sf3_D u (r ^ 2) x) ^ 2
      ≤ 24 * W0 * (2 * C_d * c * h ^ (99 / 200 : ℝ) +
          2 * (40000 * d ^ 2) *
            (300000 * c * d + 65536 * 8 * (3 / 2) * c * d + 2048 * c + 1024 * 4002) * h ^ (99 / 200 : ℝ) +
          4 * F300 * d * h ^ (99 / 200 : ℝ)) +
        4 * d * W0 * h ^ (99 / 200 : ℝ) := by
        refine hbase.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hW_pos.le)) ht_E)
        exact add_le_add (add_le_add ht1 hnear_sum) ht_tail
    _ = sf3_C_mid_0 c d C_d F300 * W0 * h ^ (99 / 200 : ℝ) := by unfold sf3_C_mid_0; ring

set_option maxHeartbeats 1200000 in
private lemma sf3_part3_bound (c d C_d F300 h Y : ℝ) (A Z : ℕ)
    (hc : 0 < c) (hd : 1 ≤ d) (hCmid_pos : 0 < sf3_C_mid_0 c d C_d F300)
    (hh1 : 1 ≤ h) (hh0 : 0 < h) (hY_pos : 0 < Y) (hY_ge2 : 2 ≤ Y)
    (hY_lo : h ^ (5 / 2 : ℝ) / d ≤ Y) (hY_hi : Y ≤ d * h ^ (9 / 2 : ℝ))
    (hu1 : 1 ≤ c * h) (hu_Y : c * h ≤ Y / 2) (hd_qtr_le : d ^ (1 / 4 : ℝ) ≤ d)
    (hA_eq : A = ⌊Real.sqrt (h ^ (51 / 50 : ℝ))⌋₊)
    (hZ1 : 1 ≤ Z) (hAZ : A ≤ Z) (hZ_M : Z ≤ ⌈Real.sqrt (3 * Y)⌉₊ + 1)
    (hZ_arg_lo : h ^ (37 / 40 : ℝ) / d ^ (1 / 4 : ℝ) ≤ Y ^ (1 / 4 : ℝ) * h ^ (3 / 10 : ℝ))
    (hZ_lo : Y ^ (1 / 4 : ℝ) * h ^ (3 / 10 : ℝ) / 2 ≤ (Z : ℝ))
    (h_mid_Z : ∫ y in Set.Icc (Y / 2) (2 * Y), (∑ r ∈ Ioc A Z, sf3_mu r * sf3_D (c * h) (r ^ 2) y) ^ 2 ≤
      sf3_C_mid_0 c d C_d F300 * (2 * Y - Y / 2) * h ^ (99 / 200 : ℝ)) :
    (∫ y in Set.Icc (Y / 2) (2 * Y),
      ((∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + c * h⌋₊, (sf3_mu n) ^ 2) - 6 * (c * h) / Real.pi ^ 2 -
        ∑ r ∈ Icc 1 ⌊Real.sqrt (h ^ (51 / 50 : ℝ))⌋₊, sf3_mu r * sf3_D (c * h) (r ^ 2) y) ^ 2) ≤
      sf3_C_err c d C_d F300 * Y * h ^ (99 / 200 : ℝ) := by
  let u := c * h
  let R := h ^ (51 / 50 : ℝ)
  let M : ℕ := ⌈Real.sqrt (3 * Y)⌉₊ + 1
  have hM_sq : 3 * Y ≤ (M : ℝ) ^ 2 := by
    have h1 : Real.sqrt (3 * Y) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp [M]; exact_mod_cast Nat.le_succ _)
    calc
      3 * Y = (Real.sqrt (3 * Y)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  let T1_fn : ℝ → ℝ := fun y => ∑ r ∈ Ioc A Z, sf3_mu r * sf3_D u (r ^ 2) y
  let T2_fn : ℝ → ℝ := fun y =>
    ∑ r ∈ Ioc Z M, sf3_mu r * ((⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ))
  let T3_c : ℝ := u * (6 / Real.pi ^ 2 - ∑ r ∈ Icc 1 Z, sf3_mu r / (r : ℝ) ^ 2)
  let D_fn : ℝ → ℝ := fun y =>
    (∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + u⌋₊, (sf3_mu n) ^ 2) - 6 * u / Real.pi ^ 2 -
      ∑ r ∈ Icc 1 ⌊Real.sqrt R⌋₊, sf3_mu r * sf3_D u (r ^ 2) y
  have heq_on : Set.EqOn D_fn (fun y => T1_fn y + T2_fn y - T3_c) (Set.Icc (Y / 2) (2 * Y)) := by
    intro y hy
    exact sf3_D_decomp R y u A Z M (by linarith [hy.1]) (by positivity) hA_eq hAZ hZ_M (by linarith [hy.2, hu_Y, hM_sq])
  have hT1_int : IntegrableOn (fun y => (T1_fn y) ^ 2) (Set.Icc (Y / 2) (2 * Y)) := by
    refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := (Z : ℝ) ^ 2)).mono' ?_ ?_
    · have hm : Measurable (fun y => (T1_fn y) ^ 2) := by
        dsimp only [T1_fn, sf3_D]
        refine (Finset.measurable_sum _ fun r _ => measurable_const.mul ?_).pow_const 2
        exact (((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
            (Int.measurable_floor.comp ((measurable_id.add_const u).div_const _))).sub
          ((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
            (Int.measurable_floor.comp (measurable_id.div_const _)))).sub measurable_const
      exact hm.aestronglyMeasurable
    · refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have habs : |T1_fn y| ≤ (Z : ℝ) := by
        dsimp [T1_fn]
        calc
          |∑ r ∈ Ioc A Z, sf3_mu r * sf3_D u (r ^ 2) y|
            ≤ ∑ r ∈ Ioc A Z, |sf3_mu r| * |sf3_D u (r ^ 2) y| := by
              simpa only [abs_mul] using
                abs_sum_le_sum_abs (fun r => sf3_mu r * sf3_D u (r ^ 2) y) (Ioc A Z)
          _ ≤ ∑ _r ∈ Ioc A Z, (1 : ℝ) := sum_le_sum fun r _ => by
              calc |sf3_mu r| * |sf3_D u (r ^ 2) y| ≤ 1 * 1 :=
                    mul_le_mul (sf3_mu_abs r) (sf3_D_abs u (r ^ 2) y) (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
          _ ≤ (Z : ℝ) := by
              rw [sum_const, nsmul_eq_mul, mul_one]
              exact_mod_cast (card_le_card (Ioc_subset_Ioc_left (Nat.zero_le A))).trans (by simp)
      rw [← sq_abs (T1_fn y)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hT2_int : IntegrableOn (fun y => (T2_fn y) ^ 2) (Set.Icc (Y / 2) (2 * Y)) := by
    refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
        (C := ((M : ℝ) * (2 * (2 * Y + u) + 2)) ^ 2)).mono' ?_ ?_
    · have hm : Measurable (fun y => (T2_fn y) ^ 2) := by
        dsimp [T2_fn]
        refine (Finset.measurable_sum _ fun r _ => measurable_const.mul ?_).pow_const 2
        exact ((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
            (Int.measurable_floor.comp ((measurable_id.add_const u).div_const _))).sub
          ((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
            (Int.measurable_floor.comp (measurable_id.div_const _)))
      exact hm.aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Icc fun y hy => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have habs : |T2_fn y| ≤ (M : ℝ) * (2 * (2 * Y + u) + 2) := by
        dsimp [T2_fn]
        calc
          |∑ r ∈ Ioc Z M, sf3_mu r * ((⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ))|
            ≤ ∑ r ∈ Ioc Z M, |sf3_mu r| * |(⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ)| := by
              simpa only [abs_mul] using
                abs_sum_le_sum_abs
                  (fun r => sf3_mu r * ((⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ)))
                  (Ioc Z M)
          _ ≤ ∑ _r ∈ Ioc Z M, (2 * (2 * Y + u) + 2) := by
              refine sum_le_sum fun r hr => ?_
              have hr1 : (1 : ℝ) ≤ ((r ^ 2 : ℕ) : ℝ) := by
                have : 1 ≤ r := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hr).1
                exact_mod_cast Nat.one_le_pow 2 r this
              have hfl1 : |(⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ)| ≤ 2 * Y + u + 1 := by
                have hnn : 0 ≤ (y + u) / ((r ^ 2 : ℕ) : ℝ) := by
                  refine div_nonneg (by linarith [hy.1]) (by positivity)
                rw [abs_of_nonneg (by exact_mod_cast Int.floor_nonneg.mpr hnn)]
                have h1 : (⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) ≤ (y + u) / ((r ^ 2 : ℕ) : ℝ) := Int.floor_le _
                have h2 : (y + u) / ((r ^ 2 : ℕ) : ℝ) ≤ 2 * Y + u :=
                  (div_le_self (by linarith [hy.1]) hr1).trans (by linarith [hy.2])
                linarith
              have hfl2 : |(⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ)| ≤ 2 * Y + u + 1 := by
                have hnn : 0 ≤ y / ((r ^ 2 : ℕ) : ℝ) := div_nonneg (by linarith [hy.1]) (by positivity)
                rw [abs_of_nonneg (by exact_mod_cast Int.floor_nonneg.mpr hnn)]
                have h1 : (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) ≤ y / ((r ^ 2 : ℕ) : ℝ) := Int.floor_le _
                have h2 : y / ((r ^ 2 : ℕ) : ℝ) ≤ 2 * Y + u :=
                  (div_le_self (by linarith [hy.1]) hr1).trans (by linarith [hy.2])
                linarith
              have hdiff : |(⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ)| ≤
                  2 * (2 * Y + u) + 2 := by
                calc
                  _ ≤ |(⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ)| + |(⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ)| := abs_sub _ _
                  _ ≤ (2 * Y + u + 1) + (2 * Y + u + 1) := add_le_add hfl1 hfl2
                  _ = 2 * (2 * Y + u) + 2 := by ring
              calc
                |sf3_mu r| * |(⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ)|
                  ≤ 1 * (2 * (2 * Y + u) + 2) := mul_le_mul (sf3_mu_abs r) hdiff (abs_nonneg _) zero_le_one
                _ = 2 * (2 * Y + u) + 2 := one_mul _
          _ ≤ (M : ℝ) * (2 * (2 * Y + u) + 2) := by
              rw [sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast (card_le_card (Ioc_subset_Ioc_left (Nat.zero_le Z))).trans (by simp)
      rw [← sq_abs (T2_fn y)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hT3_int : IntegrableOn (fun _y : ℝ => T3_c ^ 2) (Set.Icc (Y / 2) (2 * Y)) :=
    integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  have hD_eq_int : ∫ y in Set.Icc (Y / 2) (2 * Y), (D_fn y) ^ 2 =
      ∫ y in Set.Icc (Y / 2) (2 * Y), (T1_fn y + T2_fn y - T3_c) ^ 2 :=
    setIntegral_congr_fun measurableSet_Icc fun y hy => by rw [heq_on hy]
  have h_tri : ∫ y in Set.Icc (Y / 2) (2 * Y), (T1_fn y + T2_fn y - T3_c) ^ 2 ≤
      3 * (∫ y in Set.Icc (Y / 2) (2 * Y), (T1_fn y) ^ 2) +
      3 * (∫ y in Set.Icc (Y / 2) (2 * Y), (T2_fn y) ^ 2) +
      3 * (∫ y in Set.Icc (Y / 2) (2 * Y), T3_c ^ 2) := by
    have h12_int : IntegrableOn (fun y => 3 * (T1_fn y) ^ 2 + 3 * (T2_fn y) ^ 2)
        (Set.Icc (Y / 2) (2 * Y)) :=
      (hT1_int.const_mul 3).add (hT2_int.const_mul 3)
    have hrhs_int : IntegrableOn (fun y => 3 * (T1_fn y) ^ 2 + 3 * (T2_fn y) ^ 2 + 3 * T3_c ^ 2)
        (Set.Icc (Y / 2) (2 * Y)) :=
      h12_int.add (hT3_int.const_mul 3)
    have hsum_int : IntegrableOn (fun y => (T1_fn y + T2_fn y - T3_c) ^ 2) (Set.Icc (Y / 2) (2 * Y)) := by
      refine hrhs_int.mono' ?_ (Eventually.of_forall fun y => ?_)
      · have hm : Measurable (fun y => (T1_fn y + T2_fn y - T3_c) ^ 2) := by
          have hm1 : Measurable T1_fn := by
            dsimp only [T1_fn, sf3_D]
            refine Finset.measurable_sum _ fun r _ => measurable_const.mul ?_
            exact (((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
                (Int.measurable_floor.comp ((measurable_id.add_const u).div_const _))).sub
              ((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
                (Int.measurable_floor.comp (measurable_id.div_const _)))).sub measurable_const
          have hm2 : Measurable T2_fn := by
            dsimp [T2_fn]; refine Finset.measurable_sum _ fun r _ => measurable_const.mul ?_
            exact ((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
                (Int.measurable_floor.comp ((measurable_id.add_const u).div_const _))).sub
              ((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
                (Int.measurable_floor.comp (measurable_id.div_const _)))
          exact ((hm1.add hm2).sub measurable_const).pow_const 2
        exact hm.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (T1_fn y - T2_fn y), sq_nonneg (T1_fn y + T3_c), sq_nonneg (T2_fn y + T3_c)]
    calc
      ∫ y in Set.Icc (Y / 2) (2 * Y), (T1_fn y + T2_fn y - T3_c) ^ 2
        ≤ ∫ y in Set.Icc (Y / 2) (2 * Y), (3 * (T1_fn y) ^ 2 + 3 * (T2_fn y) ^ 2 + 3 * T3_c ^ 2) := by
          refine setIntegral_mono hsum_int hrhs_int fun y => ?_
          nlinarith [sq_nonneg (T1_fn y - T2_fn y), sq_nonneg (T1_fn y + T3_c), sq_nonneg (T2_fn y + T3_c)]
      _ = 3 * (∫ y in Set.Icc (Y / 2) (2 * Y), (T1_fn y) ^ 2) +
          3 * (∫ y in Set.Icc (Y / 2) (2 * Y), (T2_fn y) ^ 2) +
          3 * (∫ y in Set.Icc (Y / 2) (2 * Y), T3_c ^ 2) := by
          rw [integral_add h12_int (hT3_int.const_mul 3),
            integral_add (hT1_int.const_mul 3) (hT2_int.const_mul 3),
            MeasureTheory.integral_const_mul (3 : ℝ) (fun y => (T1_fn y) ^ 2),
            MeasureTheory.integral_const_mul (3 : ℝ) (fun y => (T2_fn y) ^ 2),
            MeasureTheory.integral_const_mul (3 : ℝ) (fun _y => T3_c ^ 2)]
  have hT1_bd : ∫ y in Set.Icc (Y / 2) (2 * Y), (T1_fn y) ^ 2 ≤ 2 * sf3_C_mid_0 c d C_d F300 * Y * h ^ (99 / 200 : ℝ) := by
    have hm := h_mid_Z
    rw [show 2 * Y - Y / 2 = (3 / 2 : ℝ) * Y by ring] at hm
    refine hm.trans ?_
    calc
      sf3_C_mid_0 c d C_d F300 * ((3 / 2 : ℝ) * Y) * h ^ (99 / 200 : ℝ)
        = (3 / 2 * sf3_C_mid_0 c d C_d F300) * (Y * h ^ (99 / 200 : ℝ)) := by ring
      _ ≤ (2 * sf3_C_mid_0 c d C_d F300) * (Y * h ^ (99 / 200 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith [hCmid_pos]) (by positivity)
      _ = 2 * sf3_C_mid_0 c d C_d F300 * Y * h ^ (99 / 200 : ℝ) := by ring
  have huZ_bd : u / (Z : ℝ) ≤ 2 * c * d ^ (1 / 4 : ℝ) * h ^ (3 / 40 : ℝ) := by
    have hZ_lo_h : h ^ (37 / 40 : ℝ) / (2 * d ^ (1 / 4 : ℝ)) ≤ (Z : ℝ) := by
      calc
        h ^ (37 / 40 : ℝ) / (2 * d ^ (1 / 4 : ℝ)) = (h ^ (37 / 40 : ℝ) / d ^ (1 / 4 : ℝ)) / 2 := by ring
        _ ≤ (Y ^ (1 / 4 : ℝ) * h ^ (3 / 10 : ℝ)) / 2 := by linarith [hZ_arg_lo]
        _ ≤ (Z : ℝ) := hZ_lo
    calc
      u / (Z : ℝ) ≤ (c * h) / (h ^ (37 / 40 : ℝ) / (2 * d ^ (1 / 4 : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hZ_lo_h
      _ = 2 * c * d ^ (1 / 4 : ℝ) * h ^ (3 / 40 : ℝ) := by
          rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hh0.le]
          calc
            c * h * (2 * d ^ (1 / 4 : ℝ)) * h ^ (-(37 / 40 : ℝ))
              = 2 * c * d ^ (1 / 4 : ℝ) * (h * h ^ (-(37 / 40 : ℝ))) := by ring
            _ = 2 * c * d ^ (1 / 4 : ℝ) * h ^ (3 / 40 : ℝ) := by
              rw [← Real.rpow_one_add' hh0.le (by norm_num)]; norm_num
  have hY_Z2_bd : Y / (Z : ℝ) ^ 2 ≤ 4 * Y ^ (1 / 2 : ℝ) * h ^ (-3 / 5 : ℝ) := by
    have hZ2_lo : Y ^ (1 / 2 : ℝ) * h ^ (3 / 5 : ℝ) / 4 ≤ (Z : ℝ) ^ 2 := by
      calc
        Y ^ (1 / 2 : ℝ) * h ^ (3 / 5 : ℝ) / 4 = (Y ^ (1 / 4 : ℝ) * h ^ (3 / 10 : ℝ) / 2) ^ 2 := by
          rw [div_pow, mul_pow, ← Real.rpow_two, ← Real.rpow_two,
            ← Real.rpow_mul hY_pos.le, ← Real.rpow_mul hh0.le]; norm_num
        _ ≤ (Z : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hZ_lo 2
    have hY_eq : Y = Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hY_pos]; norm_num
    calc
      Y / (Z : ℝ) ^ 2 ≤ Y / (Y ^ (1 / 2 : ℝ) * h ^ (3 / 5 : ℝ) / 4) :=
        div_le_div_of_nonneg_left hY_pos.le (by positivity) hZ2_lo
      _ = 4 * ((Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)) / (Y ^ (1 / 2 : ℝ) * h ^ (3 / 5 : ℝ))) := by
          nth_rw 1 [hY_eq]
          ring
      _ = 4 * (Y ^ (1 / 2 : ℝ) / h ^ (3 / 5 : ℝ)) := by
          have hYp : Y ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hY_pos _).ne'
          rw [mul_div_mul_left _ _ hYp]
      _ = 4 * Y ^ (1 / 2 : ℝ) * h ^ (-3 / 5 : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hh0.le]
          ring
  have hY_neg : Y ^ (-1 / 2 : ℝ) ≤ d ^ (1 / 2 : ℝ) * h ^ (-5 / 4 : ℝ) := by
    have hpow := Real.rpow_le_rpow (by positivity) hY_lo (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hY_pos.le]
    calc
      (Y ^ (1 / 2 : ℝ))⁻¹ ≤ ((h ^ (5 / 2 : ℝ) / d) ^ (1 / 2 : ℝ))⁻¹ := inv_anti₀ (by positivity) hpow
      _ = d ^ (1 / 2 : ℝ) * h ^ (-5 / 4 : ℝ) := by
          rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hh0.le, inv_div,
            div_eq_mul_inv, ← Real.rpow_neg hh0.le]; norm_num
  have hd_half : d ^ (1 / 2 : ℝ) ≤ d := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hlogM_bd : (Nat.log 2 M : ℝ) + 1 ≤ 1600 * d * h ^ (1 / 40 : ℝ) := by
    have hM1 : 1 ≤ M := by dsimp [M]; omega
    have hM_hi : (M : ℝ) ≤ 4 * d * h ^ (9 / 4 : ℝ) := by
      have hY_sqrt : Real.sqrt (3 * Y) ≤ 2 * d * h ^ (9 / 4 : ℝ) := by
        calc
          Real.sqrt (3 * Y) ≤ Real.sqrt (4 * (d * h ^ (9 / 2 : ℝ))) :=
            Real.sqrt_le_sqrt (by linarith [hY_hi])
          _ = 2 * d ^ (1 / 2 : ℝ) * h ^ (9 / 4 : ℝ) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by positivity),
                Real.sqrt_eq_rpow d, Real.sqrt_eq_rpow (h ^ (9 / 2 : ℝ)), ← Real.rpow_mul hh0.le]
              norm_num; try ring
          _ ≤ 2 * d * h ^ (9 / 4 : ℝ) := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_half (by norm_num)) (by positivity)
      have hlt : (⌈Real.sqrt (3 * Y)⌉₊ : ℝ) < Real.sqrt (3 * Y) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
      have hd94 : 2 ≤ 2 * d * h ^ (9 / 4 : ℝ) := by
        have : 1 ≤ h ^ (9 / 4 : ℝ) := Real.one_le_rpow hh1 (by norm_num)
        nlinarith
      dsimp [M]; push_cast; linarith
    have h1 : (Nat.log 2 M : ℝ) + 1 ≤ 200 * (M : ℝ) ^ (1 / 100 : ℝ) := sf3_log2_nat_le M hM1
    calc
      (Nat.log 2 M : ℝ) + 1 ≤ 200 * (4 * d * h ^ (9 / 4 : ℝ)) ^ (1 / 100 : ℝ) :=
        h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hM_hi (by norm_num)) (by norm_num))
      _ = 200 * (4 : ℝ) ^ (1 / 100 : ℝ) * d ^ (1 / 100 : ℝ) * h ^ (9 / 400 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_mul hh0.le]; norm_num; try ring
      _ ≤ 200 * 8 * d * h ^ (1 / 40 : ℝ) := by
          have h4le : (4 : ℝ) ^ (1 / 100 : ℝ) ≤ 8 := by
            have : (4 : ℝ) ^ (1 / 100 : ℝ) ≤ 4 := by
              simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : (1 / 100 : ℝ) ≤ 1)
            linarith
          have hdle : d ^ (1 / 100 : ℝ) ≤ d := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd (by norm_num : (1 / 100 : ℝ) ≤ 1)
          have hhle : h ^ (9 / 400 : ℝ) ≤ h ^ (1 / 40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h4le (by norm_num)) hdle (by positivity) (by positivity))
            hhle (by positivity) (by positivity)
      _ = 1600 * d * h ^ (1 / 40 : ℝ) := by ring
  have hT2_bd : ∫ y in Set.Icc (Y / 2) (2 * Y), (T2_fn y) ^ 2 ≤
      (48 * c * d + 128 * 12 * 1600 * c ^ 2 * d ^ 2 + 144 * 1600 * c ^ (3 / 2 : ℝ) * d) * Y * h ^ (99 / 200 : ℝ) := by
    have htl := sf3_tail_L2 Y u Z M hY_ge2 hu1 hu_Y hZ1 hZ_M
    have hs1 : 24 * Y * u / (Z : ℝ) ≤ 48 * c * d * Y * h ^ (99 / 200 : ℝ) := by
      calc
        24 * Y * u / (Z : ℝ) = 24 * Y * (u / (Z : ℝ)) := by ring
        _ ≤ 24 * Y * (2 * c * d ^ (1 / 4 : ℝ) * h ^ (3 / 40 : ℝ)) :=
            mul_le_mul_of_nonneg_left huZ_bd (by positivity)
        _ ≤ 48 * c * d * Y * h ^ (99 / 200 : ℝ) := by
            have hle : d ^ (1 / 4 : ℝ) * h ^ (3 / 40 : ℝ) ≤ d * h ^ (99 / 200 : ℝ) :=
              mul_le_mul hd_qtr_le (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)) (by positivity) (by linarith)
            have : 0 ≤ 48 * c * Y := by positivity
            nlinarith [show 48 * c * d * Y * h ^ (99 / 200 : ℝ) = 48 * c * Y * (d * h ^ (99 / 200 : ℝ)) by ring,
              show 24 * Y * (2 * c * d ^ (1 / 4 : ℝ) * h ^ (3 / 40 : ℝ)) = 48 * c * Y * (d ^ (1 / 4 : ℝ) * h ^ (3 / 40 : ℝ)) by ring]
    have hs2 : u * ((Nat.log 2 M : ℝ) + 1) * (128 * u * (3 * Y / (Z : ℝ) ^ 2)) ≤
        128 * 12 * 1600 * c ^ 2 * d ^ 2 * Y * h ^ (99 / 200 : ℝ) := by
      have hY_eq : Y ^ (1 / 2 : ℝ) = Y * Y ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_one_add' hY_pos.le (by norm_num : (1 : ℝ) + (-1 / 2) ≠ 0)]; norm_num
      have hu2_Y : u ^ 2 * (3 * Y / (Z : ℝ) ^ 2) ≤ 12 * c ^ 2 * d * Y * h ^ (3 / 20 : ℝ) := by
        calc
          u ^ 2 * (3 * Y / (Z : ℝ) ^ 2) = 3 * (c * h) ^ 2 * (Y / (Z : ℝ) ^ 2) := by dsimp [u]; ring
          _ ≤ 3 * (c ^ 2 * h ^ 2) * (4 * Y ^ (1 / 2 : ℝ) * h ^ (-3 / 5 : ℝ)) := by
              rw [mul_pow]; exact mul_le_mul_of_nonneg_left hY_Z2_bd (by positivity)
          _ = 12 * c ^ 2 * Y * Y ^ (-1 / 2 : ℝ) * (h ^ (2 : ℝ) * h ^ (-3 / 5 : ℝ)) := by
              rw [hY_eq, Real.rpow_two h]; ring
          _ ≤ 12 * c ^ 2 * Y * (d ^ (1 / 2 : ℝ) * h ^ (-5 / 4 : ℝ)) * h ^ (7 / 5 : ℝ) := by
              have hadd : h ^ (2 : ℝ) * h ^ (-3 / 5 : ℝ) = h ^ (7 / 5 : ℝ) := by
                rw [← Real.rpow_add hh0]; norm_num
              rw [hadd]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY_neg (by positivity)) (by positivity)
          _ = 12 * c ^ 2 * d ^ (1 / 2 : ℝ) * Y * h ^ (3 / 20 : ℝ) := by
              have hadd : h ^ (-5 / 4 : ℝ) * h ^ (7 / 5 : ℝ) = h ^ (3 / 20 : ℝ) := by
                rw [← Real.rpow_add hh0]; norm_num
              rw [show 12 * c ^ 2 * Y * (d ^ (1 / 2 : ℝ) * h ^ (-5 / 4 : ℝ)) * h ^ (7 / 5 : ℝ) =
                12 * c ^ 2 * d ^ (1 / 2 : ℝ) * Y * (h ^ (-5 / 4 : ℝ) * h ^ (7 / 5 : ℝ)) by ring, hadd]
          _ ≤ 12 * c ^ 2 * d * Y * h ^ (3 / 20 : ℝ) := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_half (by positivity)) hY_pos.le) (by positivity)
      calc
        u * ((Nat.log 2 M : ℝ) + 1) * (128 * u * (3 * Y / (Z : ℝ) ^ 2))
          = 128 * ((Nat.log 2 M : ℝ) + 1) * (u ^ 2 * (3 * Y / (Z : ℝ) ^ 2)) := by ring
        _ ≤ 128 * (1600 * d * h ^ (1 / 40 : ℝ)) * (12 * c ^ 2 * d * Y * h ^ (3 / 20 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlogM_bd (by norm_num)) hu2_Y (by positivity) (by positivity)
        _ = 128 * 12 * 1600 * c ^ 2 * d ^ 2 * Y * h ^ (7 / 40 : ℝ) := by
            have hadd : h ^ (1 / 40 : ℝ) * h ^ (3 / 20 : ℝ) = h ^ (7 / 40 : ℝ) := by
              rw [← Real.rpow_add hh0]; norm_num
            rw [show 128 * (1600 * d * h ^ (1 / 40 : ℝ)) * (12 * c ^ 2 * d * Y * h ^ (3 / 20 : ℝ)) =
              128 * 12 * 1600 * c ^ 2 * d ^ 2 * Y * (h ^ (1 / 40 : ℝ) * h ^ (3 / 20 : ℝ)) by ring, hadd]
        _ ≤ 128 * 12 * 1600 * c ^ 2 * d ^ 2 * Y * h ^ (99 / 200 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)) (by positivity)
    have hs3 : u * ((Nat.log 2 M : ℝ) + 1) * ((3 * Y / (Z : ℝ) ^ 2) ^ 2 * Real.sqrt u) ≤
        144 * 1600 * c ^ (3 / 2 : ℝ) * d * Y * h ^ (99 / 200 : ℝ) := by
      have hY2_Z4 : (3 * Y / (Z : ℝ) ^ 2) ^ 2 ≤ 144 * Y * h ^ (-6 / 5 : ℝ) := by
        calc
          (3 * Y / (Z : ℝ) ^ 2) ^ 2 = 9 * (Y / (Z : ℝ) ^ 2) ^ 2 := by ring
          _ ≤ 9 * (4 * Y ^ (1 / 2 : ℝ) * h ^ (-3 / 5 : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hY_Z2_bd 2) (by norm_num)
          _ = 144 * Y * h ^ (-6 / 5 : ℝ) := by
              rw [mul_pow, mul_pow, ← Real.rpow_two (Y ^ (1 / 2 : ℝ)), ← Real.rpow_two (h ^ (-3 / 5 : ℝ)),
                ← Real.rpow_mul hY_pos.le, ← Real.rpow_mul hh0.le]; norm_num; ring
      have hu32 : u * Real.sqrt u = c ^ (3 / 2 : ℝ) * h ^ (3 / 2 : ℝ) := by
        dsimp [u]
        rw [Real.sqrt_eq_rpow, Real.mul_rpow hc.le hh0.le]
        calc
          c * h * (c ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ))
            = (c * c ^ (1 / 2 : ℝ)) * (h * h ^ (1 / 2 : ℝ)) := by ring
          _ = c ^ (3 / 2 : ℝ) * h ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_one_add' hc.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0),
                ← Real.rpow_one_add' hh0.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]; norm_num
      calc
        u * ((Nat.log 2 M : ℝ) + 1) * ((3 * Y / (Z : ℝ) ^ 2) ^ 2 * Real.sqrt u)
          = (u * Real.sqrt u) * ((Nat.log 2 M : ℝ) + 1) * (3 * Y / (Z : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ (c ^ (3 / 2 : ℝ) * h ^ (3 / 2 : ℝ)) * (1600 * d * h ^ (1 / 40 : ℝ)) * (144 * Y * h ^ (-6 / 5 : ℝ)) := by
            rw [hu32]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hlogM_bd (by positivity)) hY2_Z4 (by positivity) (by positivity)
        _ = 144 * 1600 * c ^ (3 / 2 : ℝ) * d * Y * h ^ (13 / 40 : ℝ) := by
            have hadd : h ^ (3 / 2 : ℝ) * h ^ (1 / 40 : ℝ) * h ^ (-6 / 5 : ℝ) = h ^ (13 / 40 : ℝ) := by
              rw [← Real.rpow_add hh0, ← Real.rpow_add hh0]; norm_num
            rw [show c ^ (3 / 2 : ℝ) * h ^ (3 / 2 : ℝ) * (1600 * d * h ^ (1 / 40 : ℝ)) * (144 * Y * h ^ (-6 / 5 : ℝ)) =
              144 * 1600 * c ^ (3 / 2 : ℝ) * d * Y * (h ^ (3 / 2 : ℝ) * h ^ (1 / 40 : ℝ) * h ^ (-6 / 5 : ℝ)) by ring, hadd]
        _ ≤ 144 * 1600 * c ^ (3 / 2 : ℝ) * d * Y * h ^ (99 / 200 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)) (by positivity)
    calc
      ∫ y in Set.Icc (Y / 2) (2 * Y), (T2_fn y) ^ 2
        ≤ 24 * Y * u / (Z : ℝ) +
            u * ((Nat.log 2 M : ℝ) + 1) * (128 * u * (3 * Y / (Z : ℝ) ^ 2)) +
            u * ((Nat.log 2 M : ℝ) + 1) * ((3 * Y / (Z : ℝ) ^ 2) ^ 2 * Real.sqrt u) := by
            refine htl.trans ?_; ring_nf; exact le_rfl
      _ ≤ _ := by linarith
  have hT3_bd : ∫ y in Set.Icc (Y / 2) (2 * Y), T3_c ^ 2 ≤ 6 * c ^ 2 * d * Y * h ^ (99 / 200 : ℝ) := by
    have hzt := sf3_zeta_two_tail hZ1
    have hT3_abs : |T3_c| ≤ u / (Z : ℝ) := by
      dsimp [T3_c]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ u)]
      calc
        u * |6 / Real.pi ^ 2 - ∑ r ∈ Icc 1 Z, sf3_mu r / (r : ℝ) ^ 2|
          ≤ u * (1 / (Z : ℝ)) := mul_le_mul_of_nonneg_left hzt (by positivity)
        _ = u / (Z : ℝ) := by ring
    have hT3_sq : T3_c ^ 2 ≤ 4 * c ^ 2 * d * h ^ (99 / 200 : ℝ) := by
      calc
        T3_c ^ 2 = |T3_c| ^ 2 := (sq_abs _).symm
        _ ≤ (u / (Z : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hT3_abs 2
        _ ≤ (2 * c * d ^ (1 / 4 : ℝ) * h ^ (3 / 40 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) huZ_bd 2
        _ = 4 * c ^ 2 * d ^ (1 / 2 : ℝ) * h ^ (3 / 20 : ℝ) := by
            rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_two (d ^ (1 / 4 : ℝ)), ← Real.rpow_two (h ^ (3 / 40 : ℝ)),
              ← Real.rpow_mul (by positivity), ← Real.rpow_mul hh0.le]; norm_num
        _ ≤ 4 * c ^ 2 * d * h ^ (99 / 200 : ℝ) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hd_half (by positivity))
              (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)) (by positivity) (by positivity)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    calc
      (2 * Y - Y / 2) * T3_c ^ 2 ≤ ((3 / 2 : ℝ) * Y) * (4 * c ^ 2 * d * h ^ (99 / 200 : ℝ)) := by
        rw [show 2 * Y - Y / 2 = (3 / 2 : ℝ) * Y by ring]
        exact mul_le_mul_of_nonneg_left hT3_sq (by positivity)
      _ = 6 * c ^ 2 * d * Y * h ^ (99 / 200 : ℝ) := by ring
  refine hD_eq_int.trans_le (h_tri.trans ?_)
  have hCtail_pos : 0 < sf3_C_tail_0 c d := by unfold sf3_C_tail_0; positivity
  have hsum : 3 * (∫ y in Set.Icc (Y / 2) (2 * Y), (T1_fn y) ^ 2) +
      3 * (∫ y in Set.Icc (Y / 2) (2 * Y), (T2_fn y) ^ 2) +
      3 * (∫ y in Set.Icc (Y / 2) (2 * Y), T3_c ^ 2) ≤
      (12 * sf3_C_mid_0 c d C_d F300 + 6 * sf3_C_tail_0 c d) * Y * h ^ (99 / 200 : ℝ) := by
    have hYh_nn : 0 ≤ Y * h ^ (99 / 200 : ℝ) := by positivity
    calc
      3 * (∫ y in Set.Icc (Y / 2) (2 * Y), (T1_fn y) ^ 2) +
          3 * (∫ y in Set.Icc (Y / 2) (2 * Y), (T2_fn y) ^ 2) +
          3 * (∫ y in Set.Icc (Y / 2) (2 * Y), T3_c ^ 2)
        ≤ 3 * (2 * sf3_C_mid_0 c d C_d F300 * Y * h ^ (99 / 200 : ℝ)) +
          3 * ((48 * c * d + 128 * 12 * 1600 * c ^ 2 * d ^ 2 + 144 * 1600 * c ^ (3 / 2 : ℝ) * d) * Y * h ^ (99 / 200 : ℝ)) +
          3 * (6 * c ^ 2 * d * Y * h ^ (99 / 200 : ℝ)) := by linarith [hT1_bd, hT2_bd, hT3_bd]
      _ = (6 * sf3_C_mid_0 c d C_d F300 + 3 * sf3_C_tail_0 c d) * (Y * h ^ (99 / 200 : ℝ)) := by
          unfold sf3_C_tail_0; ring
      _ ≤ (12 * sf3_C_mid_0 c d C_d F300 + 6 * sf3_C_tail_0 c d) * (Y * h ^ (99 / 200 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ hYh_nn
          linarith [hCmid_pos, hCtail_pos]
      _ = (12 * sf3_C_mid_0 c d C_d F300 + 6 * sf3_C_tail_0 c d) * Y * h ^ (99 / 200 : ℝ) := by ring
  refine hsum.trans ?_
  have hCerr_ge : 12 * sf3_C_mid_0 c d C_d F300 + 6 * sf3_C_tail_0 c d ≤ sf3_C_err c d C_d F300 := by
    unfold sf3_C_err; linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCerr_ge hY_pos.le) (by positivity)

set_option maxHeartbeats 1200000 in
private lemma sf3_core_bound (c d C_sf2 C_d : ℝ) (hc : 0 < c) (hd : 1 ≤ d) (hCsf : 0 < C_sf2)
    (hCd : 0 < C_d)
    (hmid : ∀ (L0 R0 u θ : ℝ) (A U K T0 T1 : ℕ),
      L0 ≤ R0 → 0 < R0 - L0 → 1 ≤ u → 1 ≤ A → A ≤ U → 1 ≤ K →
      0 < θ → θ ≤ 1 / (16 * u) → 4 * (U : ℝ) ^ 2 * θ ≤ 1 / 2 →
      2 * u ≤ ((A : ℝ) / 2) ^ 2 → 1 ≤ T0 → T0 ≤ T1 → u ≤ (T1 : ℝ) ^ 2 →
      ∫ x in Set.Icc L0 R0, (∑ r ∈ Ioc A U, sf3_mu r * sf3_D u (r ^ 2) x) ^ 2 ≤
        24 * (R0 - L0) * (C_d * u / (A : ℝ) +
          2 * ((Nat.log 2 U : ℝ) + 1) ^ 2 *
            (200000 * u * (U : ℝ) ^ 2 * θ +
             65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3 +
             1024 * u / (T1 : ℝ) + 1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2)) +
          ((300 : ℕ).factorial : ℝ) * (U : ℝ) ^ 2 * (K : ℝ) ^ 2 /
            (Real.pi * ((R0 - L0) * θ) ^ 2) ^ 300) +
        2 * (U : ℝ) ^ 2 * ((R0 - L0) + (U : ℝ) ^ 2) / (K : ℝ))
    (hsf2 : ∀ R B u x Δ : ℝ, 1 ≤ R → R ≤ B → 1 ≤ u → 0 ≤ Δ →
      (∫ y in Set.Icc x (x + Δ), (∑ r ∈ Icc 1 ⌊Real.sqrt R⌋₊, sf3_mu r * sf3_D u (r ^ 2) y) ^ 2) ≤
        C_sf2 * (Δ + R ^ 2) * Real.sqrt u) :
    ∃ H_min C_err : ℝ, 2 ≤ H_min ∧ 0 < C_err ∧
    ∀ h Y : ℝ, H_min ≤ h → h ^ (5 / 2 : ℝ) / d ≤ Y → Y ≤ d * h ^ (9 / 2 : ℝ) →
      let u := c * h
      let R := h ^ (51 / 50 : ℝ)
      let B := h ^ (27 / 20 : ℝ)
      let D : ℝ → ℝ := fun x =>
        (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (sf3_mu n) ^ 2) - 6 * u / Real.pi ^ 2 -
          ∑ r ∈ Icc 1 ⌊Real.sqrt R⌋₊, sf3_mu r * sf3_D u (r ^ 2) x
      u ≤ Y / 2 ∧
      (∫ x in Set.Icc Y (2 * Y), (∑ r ∈ Icc 1 ⌊Real.sqrt R⌋₊, sf3_mu r * sf3_D u (r ^ 2) x) ^ 2) ≤
        (2 * C_sf2 * Real.sqrt c) * Y * Real.sqrt h ∧
      (∫ x in Set.Icc Y (2 * Y), (∑ r ∈ Icc 1 ⌊Real.sqrt B⌋₊, sf3_mu r * sf3_D u (r ^ 2) x -
          ∑ r ∈ Icc 1 ⌊Real.sqrt R⌋₊, sf3_mu r * sf3_D u (r ^ 2) x) ^ 2) ≤
        C_err * Y * h ^ (99 / 200 : ℝ) ∧
      (∫ y in Set.Icc (Y / 2) (2 * Y), (D y) ^ 2) ≤ C_err * Y * h ^ (99 / 200 : ℝ) := by
  let P : ℝ := c + 1 / c + d
  have hP1 : 1 ≤ P := by dsimp [P]; linarith [show 0 < 1 / c by positivity]
  obtain ⟨Q50, hQ50⟩ : ∃ Q50 : ℝ, Q50 = (40 * P) ^ 50 := ⟨(40 * P) ^ 50, rfl⟩
  have hQ50_nn : 0 ≤ Q50 := by
    rw [hQ50]
    exact pow_nonneg (mul_nonneg (by norm_num) (by linarith)) 50
  let H_min : ℝ := Q50 + 10000
  have hH_min2 : 2 ≤ H_min := by
    dsimp only [H_min]; linarith
  obtain ⟨F300, hF300⟩ : ∃ F300 : ℝ, F300 = ((300 : ℕ).factorial : ℝ) := ⟨((300 : ℕ).factorial : ℝ), rfl⟩
  have hF300_pos : 0 < F300 := by rw [hF300]; exact sf3_fac300_pos
  have hCmid_pos : 0 < sf3_C_mid_0 c d C_d F300 := by
    have h1 : 0 < 2 * C_d * c := mul_pos (mul_pos (by norm_num) hCd) hc
    have h2 : 0 ≤ 2 * (40000 * d ^ 2) *
        (300000 * c * d + 65536 * 8 * (3 / 2) * c * d + 2048 * c + 1024 * 4002) := by positivity
    have h3 : 0 < 4 * F300 * d :=
      mul_pos (mul_pos (by norm_num) hF300_pos) (lt_of_lt_of_le zero_lt_one hd)
    unfold sf3_C_mid_0
    linarith
  have hCtail_pos : 0 < sf3_C_tail_0 c d := by
    unfold sf3_C_tail_0; positivity
  have hCerr_pos : 0 < sf3_C_err c d C_d F300 := by
    unfold sf3_C_err
    linarith
  refine ⟨H_min, sf3_C_err c d C_d F300, hH_min2, hCerr_pos, ?_⟩
  intro h Y hh_min hY_lo hY_hi
  have hh10000 : 10000 ≤ h := by
    dsimp only [H_min] at hh_min; linarith
  have hh1 : 1 ≤ h := by linarith [hh10000]
  have hh0 : 0 < h := by linarith [hh10000]
  have hh_rpow50 : 40 * P ≤ h ^ (1 / 50 : ℝ) := by
    have h1 : (40 * P) ^ 50 ≤ h := by
      have hq : Q50 ≤ h := by dsimp only [H_min] at hh_min; linarith
      rwa [hQ50] at hq
    calc
      40 * P = ((40 * P) ^ (50 : ℕ)) ^ (1 / 50 : ℝ) := by
        rw [← Real.rpow_natCast _ 50, ← Real.rpow_mul (by positivity)]
        norm_num
      _ ≤ h ^ (1 / 50 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  clear hh_min hH_min2 H_min hQ50 hQ50_nn Q50
  have h1c_pos : 0 < 1 / c := by positivity
  have h40c : 40 * c ≤ h ^ (1 / 50 : ℝ) :=
    (show 40 * c ≤ 40 * P by dsimp only [P]; linarith).trans hh_rpow50
  have h40inv : 40 / c ≤ h ^ (1 / 50 : ℝ) := by
    have h1 : 40 / c ≤ 40 * P := by
      dsimp only [P]
      have h2 : 40 / c = 40 * (1 / c) := by ring
      linarith
    exact h1.trans hh_rpow50
  have h40d : 40 * d ≤ h ^ (1 / 50 : ℝ) :=
    (show 40 * d ≤ 40 * P by dsimp only [P]; linarith).trans hh_rpow50
  let u := c * h
  let R := h ^ (51 / 50 : ℝ)
  let B := h ^ (27 / 20 : ℝ)
  have hu1 : 1 ≤ u := by
    have hpow : 40 / c ≤ h :=
      h40inv.trans ((Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num : (1 / 50 : ℝ) ≤ 1)).trans_eq (Real.rpow_one h))
    dsimp [u]
    calc
      1 ≤ 40 := by norm_num
      _ = c * (40 / c) := by field_simp
      _ ≤ c * h := mul_le_mul_of_nonneg_left hpow hc.le
  have hR1 : 1 ≤ R := Real.one_le_rpow hh1 (by norm_num)
  have hRB : R ≤ B := Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)
  have hY_pos : 0 < Y := lt_of_lt_of_le (by positivity) hY_lo
  have hR2_le_Y : R ^ 2 ≤ Y := by
    have hpow : d ≤ h ^ (23 / 50 : ℝ) :=
      (by linarith : d ≤ 40 * d).trans (h40d.trans (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)))
    calc
      R ^ 2 = (h ^ (51 / 50 : ℝ)) ^ (2 : ℝ) := by rw [← Real.rpow_two]
      _ = h ^ (51 / 25 : ℝ) := by rw [← Real.rpow_mul hh0.le]; norm_num
      _ = (h ^ (5 / 2 : ℝ) / h ^ (23 / 50 : ℝ)) := by
          rw [← Real.rpow_sub hh0]; norm_num
      _ ≤ h ^ (5 / 2 : ℝ) / d := div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ ≤ Y := hY_lo
  have h_part1 : (∫ x in Set.Icc Y (2 * Y), (∑ r ∈ Icc 1 ⌊Real.sqrt R⌋₊, sf3_mu r * sf3_D u (r ^ 2) x) ^ 2) ≤
      (2 * C_sf2 * Real.sqrt c) * Y * Real.sqrt h := by
    have heq : (2 * Y) = Y + Y := by ring
    rw [heq]
    refine (hsf2 R B u Y Y hR1 hRB hu1 hY_pos.le).trans ?_
    have hYR : Y + R ^ 2 ≤ 2 * Y := by linarith
    have hsq : Real.sqrt u = Real.sqrt c * Real.sqrt h := Real.sqrt_mul hc.le h
    rw [hsq]
    calc
      C_sf2 * (Y + R ^ 2) * (Real.sqrt c * Real.sqrt h)
        ≤ C_sf2 * (2 * Y) * (Real.sqrt c * Real.sqrt h) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYR hCsf.le) (by positivity)
      _ = (2 * C_sf2 * Real.sqrt c) * Y * Real.sqrt h := by ring
  let A : ℕ := ⌊Real.sqrt R⌋₊
  let UB : ℕ := ⌊Real.sqrt B⌋₊
  let Z : ℕ := ⌊Y ^ (1 / 4 : ℝ) * h ^ (3 / 10 : ℝ)⌋₊
  let M : ℕ := ⌈Real.sqrt (3 * Y)⌉₊ + 1
  let K : ℕ := ⌈h ^ (10 : ℕ)⌉₊
  let T0 : ℕ := ⌊h ^ (2 / 5 : ℝ)⌋₊
  let T1 : ℕ := ⌊h ^ (11 / 20 : ℝ)⌋₊
  have hd_le_h50 : d ≤ h ^ (1 / 50 : ℝ) := (by linarith : d ≤ 40 * d).trans h40d
  have hY_16 : 16 ≤ Y := by
    have hpow1 : d ≤ h ^ (1 / 2 : ℝ) :=
      hd_le_h50.trans (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num))
    have hpow2 : 16 ≤ h ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith [hh10000]
    calc
      16 ≤ h ^ (2 : ℝ) * 1 := by linarith
      _ ≤ h ^ (2 : ℝ) * (h ^ (1 / 2 : ℝ) / d) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (le_div_iff₀ (by positivity)).mpr (by linarith)
      _ = h ^ (5 / 2 : ℝ) / d := by
          rw [mul_div_assoc', ← Real.rpow_add hh0]; norm_num
      _ ≤ Y := hY_lo
  have hY_ge2 : 2 ≤ Y := by linarith
  have hY2_ge2 : 2 ≤ Y / 2 := by linarith
  have hu_Y : u ≤ Y / 2 := by
    have hc_le : 2 * c ≤ h ^ (1 / 50 : ℝ) := (by linarith : 2 * c ≤ 40 * c).trans h40c
    have hcd_le : 2 * c * d ≤ h ^ (3 / 2 : ℝ) := by
      have h1 : 2 * c * d ≤ h ^ (1 / 50 : ℝ) * h ^ (1 / 50 : ℝ) :=
        mul_le_mul hc_le hd_le_h50 (by positivity) (by positivity)
      have h2 : h ^ (1 / 50 : ℝ) * h ^ (1 / 50 : ℝ) = h ^ (1 / 25 : ℝ) := by
        rw [← Real.rpow_add hh0]; norm_num
      exact h1.trans (h2.trans_le (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)))
    calc
      u = c * h := rfl
      _ ≤ (h ^ (3 / 2 : ℝ) / (2 * d)) * h := by
          refine mul_le_mul_of_nonneg_right ?_ hh0.le
          exact (le_div_iff₀ (by positivity)).mpr (by linarith)
      _ = (h ^ (5 / 2 : ℝ) / d) / 2 := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add_one hh0.ne']
          ring_nf
      _ ≤ Y / 2 := by linarith
  have hR_sqrt : Real.sqrt R = h ^ (51 / 100 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show R = h ^ (51 / 50 : ℝ) by rfl, ← Real.rpow_mul hh0.le]
    norm_num
  have hB_sqrt : Real.sqrt B = h ^ (27 / 40 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show B = h ^ (27 / 20 : ℝ) by rfl, ← Real.rpow_mul hh0.le]
    norm_num
  have hR_sqrt_ge4 : 4 ≤ Real.sqrt R := by
    rw [hR_sqrt]
    have h100 : (100 : ℝ) ≤ h ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    exact (by norm_num : (4 : ℝ) ≤ 100).trans (h100.trans (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)))
  have hA1 : 1 ≤ A := by
    dsimp [A]
    exact Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ Real.sqrt R by push_cast; linarith)
  have hA_lo : Real.sqrt R / 2 ≤ (A : ℝ) := by
    dsimp [A]
    have hlt := Nat.lt_floor_add_one (Real.sqrt R)
    linarith
  have hA_u : 2 * u ≤ ((A : ℝ) / 2) ^ 2 := by
    have h1 : h ^ (51 / 50 : ℝ) / 16 ≤ ((A : ℝ) / 2) ^ 2 := by
      have hsq : (h ^ (51 / 100 : ℝ) / 2) ≤ (A : ℝ) := by rw [← hR_sqrt]; exact hA_lo
      have : (h ^ (51 / 100 : ℝ) / 4) ^ 2 ≤ ((A : ℝ) / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      calc
        h ^ (51 / 50 : ℝ) / 16 = (h ^ (51 / 100 : ℝ) / 4) ^ 2 := by
          rw [div_pow, ← Real.rpow_two, ← Real.rpow_mul hh0.le]; norm_num
        _ ≤ ((A : ℝ) / 2) ^ 2 := this
    have h2 : 2 * u ≤ h ^ (51 / 50 : ℝ) / 16 := by
      have hc32 : 32 * c ≤ h ^ (1 / 50 : ℝ) := (by linarith : 32 * c ≤ 40 * c).trans h40c
      calc
        2 * u = 2 * c * h := by dsimp [u]; ring
        _ = (32 * c) * h / 16 := by ring
        _ ≤ h ^ (1 / 50 : ℝ) * h / 16 := by
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc32 hh0.le) (by norm_num)
        _ = h ^ (51 / 50 : ℝ) / 16 := by
            rw [← Real.rpow_add_one hh0.ne']; norm_num
    exact h2.trans h1
  have hY_qtr : h ^ (5 / 8 : ℝ) / d ^ (1 / 4 : ℝ) ≤ Y ^ (1 / 4 : ℝ) := by
    calc
      h ^ (5 / 8 : ℝ) / d ^ (1 / 4 : ℝ)
        = (h ^ (5 / 2 : ℝ)) ^ (1 / 4 : ℝ) / d ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul hh0.le]; norm_num
      _ = (h ^ (5 / 2 : ℝ) / d) ^ (1 / 4 : ℝ) := by
          rw [Real.div_rpow (by positivity) (by positivity)]
      _ ≤ Y ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hY_lo (by norm_num)
  have hY_qtr_hi : Y ^ (1 / 4 : ℝ) ≤ d ^ (1 / 4 : ℝ) * h ^ (9 / 8 : ℝ) := by
    calc
      Y ^ (1 / 4 : ℝ) ≤ (d * h ^ (9 / 2 : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hY_pos.le hY_hi (by norm_num)
      _ = d ^ (1 / 4 : ℝ) * (h ^ (9 / 2 : ℝ)) ^ (1 / 4 : ℝ) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = d ^ (1 / 4 : ℝ) * h ^ (9 / 8 : ℝ) := by
          rw [← Real.rpow_mul hh0.le]; norm_num
  have hd_qtr_le : d ^ (1 / 4 : ℝ) ≤ d := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hZ_arg_lo : h ^ (37 / 40 : ℝ) / d ^ (1 / 4 : ℝ) ≤ Y ^ (1 / 4 : ℝ) * h ^ (3 / 10 : ℝ) := by
    calc
      h ^ (37 / 40 : ℝ) / d ^ (1 / 4 : ℝ)
        = (h ^ (5 / 8 : ℝ) / d ^ (1 / 4 : ℝ)) * h ^ (3 / 10 : ℝ) := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hh0]; norm_num
      _ ≤ Y ^ (1 / 4 : ℝ) * h ^ (3 / 10 : ℝ) := mul_le_mul_of_nonneg_right hY_qtr (by positivity)
  have hZ_arg_ge4 : 4 ≤ Y ^ (1 / 4 : ℝ) * h ^ (3 / 10 : ℝ) := by
    have h1 : 4 * d ≤ h ^ (1 / 4 : ℝ) :=
      (by linarith : 4 * d ≤ 40 * d).trans (h40d.trans (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)))
    have h2 : 4 * d ^ (1 / 4 : ℝ) ≤ h ^ (37 / 40 : ℝ) :=
      (by linarith [hd_qtr_le] : 4 * d ^ (1 / 4 : ℝ) ≤ 4 * d).trans
        (h1.trans (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)))
    exact ((le_div_iff₀ (by positivity : 0 < d ^ (1 / 4 : ℝ))).mpr h2).trans hZ_arg_lo
  have hZ_lo : Y ^ (1 / 4 : ℝ) * h ^ (3 / 10 : ℝ) / 2 ≤ (Z : ℝ) := by
    dsimp [Z]; linarith [Nat.lt_floor_add_one (Y ^ (1 / 4 : ℝ) * h ^ (3 / 10 : ℝ))]
  have hZ_hi : (Z : ℝ) ≤ Y ^ (1 / 4 : ℝ) * h ^ (3 / 10 : ℝ) := by
    dsimp [Z]; exact Nat.floor_le (by positivity)
  have hZ_hi_h : (Z : ℝ) ≤ d ^ (1 / 4 : ℝ) * h ^ (57 / 40 : ℝ) := by
    calc
      (Z : ℝ) ≤ Y ^ (1 / 4 : ℝ) * h ^ (3 / 10 : ℝ) := hZ_hi
      _ ≤ (d ^ (1 / 4 : ℝ) * h ^ (9 / 8 : ℝ)) * h ^ (3 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_right hY_qtr_hi (by positivity)
      _ = d ^ (1 / 4 : ℝ) * h ^ (57 / 40 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hh0]; norm_num
  have hUB_Z : UB ≤ Z := by
    have h1 : 4 * d ^ (1 / 4 : ℝ) ≤ h ^ (1 / 4 : ℝ) :=
      (by linarith [hd_qtr_le] : 4 * d ^ (1 / 4 : ℝ) ≤ 40 * d).trans
        (h40d.trans (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)))
    have h2 : 2 * Real.sqrt B ≤ Y ^ (1 / 4 : ℝ) * h ^ (3 / 10 : ℝ) := by
      have hdiv : 2 ≤ h ^ (1 / 4 : ℝ) / d ^ (1 / 4 : ℝ) :=
        (le_div_iff₀ (by positivity : 0 < d ^ (1 / 4 : ℝ))).mpr (by linarith [show 0 < d ^ (1 / 4 : ℝ) by positivity])
      calc
        2 * Real.sqrt B ≤ (h ^ (1 / 4 : ℝ) / d ^ (1 / 4 : ℝ)) * h ^ (27 / 40 : ℝ) := by
          rw [hB_sqrt]; exact mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = h ^ (37 / 40 : ℝ) / d ^ (1 / 4 : ℝ) := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hh0]; norm_num
        _ ≤ Y ^ (1 / 4 : ℝ) * h ^ (3 / 10 : ℝ) := hZ_arg_lo
    have h3 : Real.sqrt B ≤ (Z : ℝ) := by linarith
    dsimp [UB]
    exact Nat.floor_le_of_le h3
  have hA_UB : A ≤ UB := by
    dsimp [A, UB]
    exact Nat.floor_mono (Real.sqrt_le_sqrt hRB)
  have hZ_M : Z ≤ M := by
    have h1 : h ^ (3 / 10 : ℝ) ≤ Y ^ (1 / 4 : ℝ) := by
      have hd1 : d ^ (1 / 4 : ℝ) ≤ h ^ (13 / 40 : ℝ) :=
        hd_qtr_le.trans (hd_le_h50.trans (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)))
      calc
        h ^ (3 / 10 : ℝ) ≤ h ^ (3 / 10 : ℝ) * (h ^ (13 / 40 : ℝ) / d ^ (1 / 4 : ℝ)) := by
          refine le_mul_of_one_le_right (by positivity) ?_
          exact (one_le_div (by positivity)).mpr hd1
        _ = h ^ (5 / 8 : ℝ) / d ^ (1 / 4 : ℝ) := by
          rw [mul_div_assoc', ← Real.rpow_add hh0]; norm_num
        _ ≤ Y ^ (1 / 4 : ℝ) := hY_qtr
    have h2 : (Z : ℝ) ≤ Real.sqrt (3 * Y) := by
      calc
        (Z : ℝ) ≤ Y ^ (1 / 4 : ℝ) * h ^ (3 / 10 : ℝ) := hZ_hi
        _ ≤ Y ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Y ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hY_pos]; norm_num
        _ = Real.sqrt Y := (Real.sqrt_eq_rpow Y).symm
        _ ≤ Real.sqrt (3 * Y) := Real.sqrt_le_sqrt (by linarith)
    have h3 : (Z : ℝ) ≤ (⌈Real.sqrt (3 * Y)⌉₊ : ℝ) := h2.trans (Nat.le_ceil _)
    dsimp [M]
    exact (Nat.cast_le.mp h3).trans (Nat.le_succ _)
  have hM_sq : 3 * Y ≤ (M : ℝ) ^ 2 := by
    have h1 : Real.sqrt (3 * Y) ≤ (M : ℝ) := by
      dsimp [M]
      exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ ⌈Real.sqrt (3 * Y)⌉₊)
    calc
      3 * Y = (Real.sqrt (3 * Y)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hZ_sq_le_Y : (Z : ℝ) ^ 2 ≤ Y := by
    have h1 : (Z : ℝ) ≤ Real.sqrt Y := by
      have h1' : h ^ (3 / 10 : ℝ) ≤ Y ^ (1 / 4 : ℝ) := by
        have hd1 : d ^ (1 / 4 : ℝ) ≤ h ^ (13 / 40 : ℝ) :=
          hd_qtr_le.trans (hd_le_h50.trans (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)))
        calc
          h ^ (3 / 10 : ℝ) ≤ h ^ (3 / 10 : ℝ) * (h ^ (13 / 40 : ℝ) / d ^ (1 / 4 : ℝ)) :=
            le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).mpr hd1)
          _ = h ^ (5 / 8 : ℝ) / d ^ (1 / 4 : ℝ) := by
            rw [mul_div_assoc', ← Real.rpow_add hh0]; norm_num
          _ ≤ Y ^ (1 / 4 : ℝ) := hY_qtr
      calc
        (Z : ℝ) ≤ Y ^ (1 / 4 : ℝ) * h ^ (3 / 10 : ℝ) := hZ_hi
        _ ≤ Y ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left h1' (by positivity)
        _ = Y ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hY_pos]; norm_num
        _ = Real.sqrt Y := (Real.sqrt_eq_rpow Y).symm
    calc
      (Z : ℝ) ^ 2 ≤ (Real.sqrt Y) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = Y := Real.sq_sqrt hY_pos.le
  have hT0_lo : h ^ (2 / 5 : ℝ) / 2 ≤ (T0 : ℝ) := by
    dsimp [T0]
    have h4 : 4 ≤ h ^ (2 / 5 : ℝ) := by
      have : (4 : ℝ) ≤ 100 := by norm_num
      have h100 : (100 : ℝ) ≤ h ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      have h20 : (4 : ℝ) ≤ h ^ (2 / 5 : ℝ) := by
        have h4_10 : (2 : ℝ) ≤ h ^ (1 / 5 : ℝ) := by
          have h16 : (16 : ℝ) ≤ h ^ (4 / 5 : ℝ) := by
            have : (16 : ℝ) ≤ 10000 ^ (4 / 5 : ℝ) := by
              have h10k : (10000 : ℝ) = (10 : ℝ) ^ (4 : ℕ) := by norm_num
              rw [h10k, ← Real.rpow_natCast (10 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
              calc (16 : ℝ) ≤ (10 : ℝ) ^ (3 : ℝ) := by norm_num
                _ ≤ (10 : ℝ) ^ (4 * (4 / 5) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            exact this.trans (Real.rpow_le_rpow (by positivity) hh10000 (by norm_num))
          calc
            (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
              rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ (h ^ (4 / 5 : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h16 (by norm_num)
            _ = h ^ (1 / 5 : ℝ) := by rw [← Real.rpow_mul hh0.le]; norm_num
        calc
          (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ (h ^ (1 / 5 : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) h4_10 2
          _ = h ^ (2 / 5 : ℝ) := by rw [← Real.rpow_two, ← Real.rpow_mul hh0.le]; norm_num
      exact h20
    linarith [Nat.lt_floor_add_one (h ^ (2 / 5 : ℝ))]
  have hT0_1 : 1 ≤ T0 := by
    dsimp [T0]
    have : (1 : ℝ) ≤ h ^ (2 / 5 : ℝ) := Real.one_le_rpow hh1 (by norm_num)
    exact Nat.le_floor this
  have hT01 : T0 ≤ T1 := by
    dsimp [T0, T1]
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num))
  have hT1_lo : h ^ (11 / 20 : ℝ) / 2 ≤ (T1 : ℝ) := by
    dsimp [T1]
    have h4 : 4 ≤ h ^ (11 / 20 : ℝ) := by
      have hsq100 : (100 : ℝ) ≤ h ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      exact (by norm_num : (4 : ℝ) ≤ 100).trans (hsq100.trans (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)))
    linarith [Nat.lt_floor_add_one (h ^ (11 / 20 : ℝ))]
  have hT1_hi : (T1 : ℝ) ≤ h ^ (11 / 20 : ℝ) := by
    dsimp [T1]; exact Nat.floor_le (by positivity)
  have hT0_hi : (T0 : ℝ) ≤ h ^ (2 / 5 : ℝ) := by
    dsimp [T0]; exact Nat.floor_le (by positivity)
  have hT1_u : u ≤ (T1 : ℝ) ^ 2 := by
    have hc4 : 4 * c ≤ h ^ (1 / 10 : ℝ) :=
      (by linarith : 4 * c ≤ 40 * c).trans (h40c.trans (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)))
    calc
      u = c * h := rfl
      _ ≤ (h ^ (1 / 10 : ℝ) / 4) * h := mul_le_mul_of_nonneg_right (by linarith) hh0.le
      _ = (h ^ (11 / 20 : ℝ) / 2) ^ 2 := by
          rw [div_pow, ← Real.rpow_two, ← Real.rpow_mul hh0.le, div_mul_eq_mul_div, ← Real.rpow_add_one hh0.ne']
          norm_num
      _ ≤ (T1 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hT1_lo 2
  have hK1 : 1 ≤ K := by
    dsimp [K]
    exact Nat.one_le_ceil_iff.mpr (by positivity)
  have hK_lo : h ^ (10 : ℕ) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_hi : (K : ℝ) ≤ 2 * h ^ (10 : ℕ) := by
    dsimp [K]
    have h1 : (⌈h ^ (10 : ℕ)⌉₊ : ℝ) < h ^ (10 : ℕ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ h ^ (10 : ℕ) := one_le_pow₀ hh1
    linarith
  have hlogK_le : (Nat.log 2 K : ℝ) + 2 ≤ 4002 * h ^ (1 / 100 : ℝ) := by
    let H := ⌈h⌉₊
    have hH1 : 1 ≤ H := Nat.one_le_ceil_iff.mpr (by linarith)
    have hK_le_H10 : K ≤ H ^ 10 := by
      dsimp [K]
      rw [Nat.ceil_le]
      push_cast
      exact pow_le_pow_left₀ hh0.le (Nat.le_ceil h) 10
    have hlogK_lt : Nat.log 2 K < 10 * (Nat.log 2 H + 1) := by
      refine Nat.log_lt_of_lt_pow' (by omega) ?_
      calc
        K ≤ H ^ 10 := hK_le_H10
        _ < (2 ^ (Nat.log 2 H + 1)) ^ 10 :=
            Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two H) (by norm_num)
        _ = 2 ^ ((Nat.log 2 H + 1) * 10) := (Nat.pow_mul 2 _ 10).symm
        _ = 2 ^ (10 * (Nat.log 2 H + 1)) := by ring_nf
    have hlogH := sf3_log2_ceil_le h hh1
    have h1 : (Nat.log 2 K : ℝ) + 2 ≤ 10 * ((Nat.log 2 H : ℝ) + 1) + 2 := by
      exact_mod_cast (by omega : Nat.log 2 K + 2 ≤ 10 * (Nat.log 2 H + 1) + 2)
    have hr1 : 1 ≤ h ^ (1 / 100 : ℝ) := Real.one_le_rpow hh1 (by norm_num)
    calc
      (Nat.log 2 K : ℝ) + 2 ≤ 10 * (400 * h ^ (1 / 100 : ℝ)) + 2 := by linarith
      _ ≤ 4000 * h ^ (1 / 100 : ℝ) + 2 * h ^ (1 / 100 : ℝ) := by linarith
      _ = 4002 * h ^ (1 / 100 : ℝ) := by ring
  have hA_lo' : h ^ (51 / 100 : ℝ) / 2 ≤ (A : ℝ) := by rw [← hR_sqrt]; exact hA_lo
  have h_mid_general (L0 R0 : ℝ) (U : ℕ) (hLR : L0 ≤ R0)
      (hW_lo : Y ≤ R0 - L0) (hW_hi : R0 - L0 ≤ (3 / 2 : ℝ) * Y)
      (hAU : A ≤ U) (hUZ : U ≤ Z) :
      ∫ x in Set.Icc L0 R0, (∑ r ∈ Ioc A U, sf3_mu r * sf3_D u (r ^ 2) x) ^ 2 ≤
        sf3_C_mid_0 c d C_d F300 * (R0 - L0) * h ^ (99 / 200 : ℝ) :=
    sf3_mid_general_bound c d C_d F300 h Y A Z K T0 T1
      hc hd hCd hF300 hF300_pos hh1 hh0 hY_pos hY_lo
      h40c h40d hd_le_h50 hu1 hA1 hA_lo' hA_u
      hZ_hi hZ_hi_h hZ_sq_le_Y
      hT0_1 hT01 hT0_lo hT0_hi hT1_lo hT1_hi hT1_u
      hK1 hK_lo hK_hi hlogK_le hmid
      L0 R0 U hLR hW_lo hW_hi hAU hUZ
  have h_part2 :
      (∫ x in Set.Icc Y (2 * Y), (∑ r ∈ Icc 1 ⌊Real.sqrt B⌋₊, sf3_mu r * sf3_D u (r ^ 2) x -
          ∑ r ∈ Icc 1 ⌊Real.sqrt R⌋₊, sf3_mu r * sf3_D u (r ^ 2) x) ^ 2) ≤
        sf3_C_err c d C_d F300 * Y * h ^ (99 / 200 : ℝ) := by
    have heq_sub (x : ℝ) :
        (∑ r ∈ Icc 1 ⌊Real.sqrt B⌋₊, sf3_mu r * sf3_D u (r ^ 2) x -
          ∑ r ∈ Icc 1 ⌊Real.sqrt R⌋₊, sf3_mu r * sf3_D u (r ^ 2) x) =
        ∑ r ∈ Ioc A UB, sf3_mu r * sf3_D u (r ^ 2) x := by
      have hsplit : Icc 1 UB = Icc 1 A ∪ Ioc A UB := by
        ext r; simp only [mem_union, mem_Icc, mem_Ioc]; omega
      have hdisj : Disjoint (Icc 1 A) (Ioc A UB) := by
        rw [disjoint_left]; intro r h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
      change ∑ r ∈ Icc 1 UB, sf3_mu r * sf3_D u (r ^ 2) x -
          ∑ r ∈ Icc 1 A, sf3_mu r * sf3_D u (r ^ 2) x = _
      rw [hsplit, sum_union hdisj]
      ring
    simp_rw [heq_sub]
    have hm1 := h_mid_general Y (2 * Y) UB (by linarith) (by linarith) (by linarith) hA_UB hUB_Z
    rw [show 2 * Y - Y = Y by ring] at hm1
    refine hm1.trans ?_
    have hCerr_ge : sf3_C_mid_0 c d C_d F300 ≤ sf3_C_err c d C_d F300 := by
      unfold sf3_C_err; linarith [hCmid_pos, hCtail_pos]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCerr_ge hY_pos.le) (by positivity)
  have hZ1 : 1 ≤ Z := by
    dsimp [Z]; exact Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ Y ^ (1 / 4 : ℝ) * h ^ (3 / 10 : ℝ) by push_cast; linarith [hZ_arg_ge4])
  have hAZ : A ≤ Z := hA_UB.trans hUB_Z
  have h_part3 :
      (∫ y in Set.Icc (Y / 2) (2 * Y),
        ((∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + u⌋₊, (sf3_mu n) ^ 2) - 6 * u / Real.pi ^ 2 -
          ∑ r ∈ Icc 1 ⌊Real.sqrt R⌋₊, sf3_mu r * sf3_D u (r ^ 2) y) ^ 2) ≤
        sf3_C_err c d C_d F300 * Y * h ^ (99 / 200 : ℝ) :=
    sf3_part3_bound c d C_d F300 h Y A Z
      hc hd hCmid_pos hh1 hh0 hY_pos hY_ge2 hY_lo hY_hi
      hu1 hu_Y hd_qtr_le rfl hZ1 hAZ hZ_M hZ_arg_lo hZ_lo
      (h_mid_general (Y / 2) (2 * Y) Z (by linarith) (by linarith) (by linarith) hAZ le_rfl)
  exact ⟨hu_Y, h_part1, h_part2, h_part3⟩

set_option maxHeartbeats 800000 in
theorem Conjectures.TriangleLogSaving.SF3 : (let μ : ℕ → ℝ := fun r => (ArithmeticFunction.moebius r:ℝ)
let S : ℝ → ℝ → ℝ → ℝ := fun R x u =>
  ∑ r ∈ Finset.Icc 1 ⌊Real.sqrt R⌋₊, μ r *
   ((⌊(x+u)/(r:ℝ)^2⌋:ℝ) - (⌊x/(r:ℝ)^2⌋:ℝ) - u/(r:ℝ)^2)
∀ c d ε : ℝ, 0 < c → 1 ≤ d → 0 < ε → ∃ h₀ : ℝ, 2 ≤ h₀ ∧
∀ h Y : ℝ, h₀ ≤ h → h^(5/2:ℝ)/d ≤ Y → Y ≤ d*h^(9/2:ℝ) →
 let u := c*h
 let R := h^(51/50:ℝ)
 let B := h^(27/20:ℝ)
 let D : ℝ → ℝ := fun x =>
   (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x+u⌋₊, (μ n)^2) - 6*u/Real.pi^2 - S R x u
 let I := Set.Icc Y (2*Y)
 |∫ x in I, S R x u*(S B x u-S R x u)| +
 (∫ x in I, (D x)^2+(D (x-u))^2) ≤ ε*Y*Real.sqrt h) := by
  dsimp only
  intro c d ε hc hd hε
  obtain ⟨C_sf2, hCsf2, hSF2⟩ := Conjectures.TriangleLogSaving.SF2
  obtain ⟨C_d, hCd, hmid⟩ := sf3_mid_L2
  have hsf2' : ∀ R B u x Δ : ℝ, 1 ≤ R → R ≤ B → 1 ≤ u → 0 ≤ Δ →
      (∫ y in Set.Icc x (x + Δ), (∑ r ∈ Icc 1 ⌊Real.sqrt R⌋₊, sf3_mu r * sf3_D u (r ^ 2) y) ^ 2) ≤
        C_sf2 * (Δ + R ^ 2) * Real.sqrt u := by
    intro R B u x Δ hR hRB hu hΔ
    have h1 := (hSF2 R B u x Δ hR hRB hu hΔ).1
    refine (le_of_eq ?_).trans h1
    congr 1; ext y; congr 1
    refine sum_congr rfl fun r _ => ?_
    unfold sf3_mu sf3_D; push_cast; ring
  obtain ⟨H_min, C_err, hH_min2, hCerr_pos, hcore⟩ :=
    sf3_core_bound c d C_sf2 C_d hc hd hCsf2 hCd hmid hsf2'
  let δ : ℝ := ε / (8 * C_sf2 * Real.sqrt c + 1)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let C_tot : ℝ := C_err / (4 * δ) + 2 * C_err + 1
  have hCtot_pos : 0 < C_tot := by dsimp [C_tot]; positivity
  let h₀ : ℝ := max H_min ((2 * C_tot / ε) ^ (200 : ℕ))
  refine ⟨h₀, le_trans hH_min2 (le_max_left _ _), ?_⟩
  intro h Y hh0 hY_lo hY_hi
  have hh_min : H_min ≤ h := (le_max_left _ _).trans hh0
  have hh1 : 1 ≤ h := (by norm_num : (1 : ℝ) ≤ 2).trans (hH_min2.trans hh_min)
  have hh0_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh1
  have h200 : 2 * C_tot / ε ≤ h ^ (1 / 200 : ℝ) := by
    have hh_dec : (2 * C_tot / ε) ^ (200 : ℕ) ≤ h := (le_max_right _ _).trans hh0
    calc
      2 * C_tot / ε = ((2 * C_tot / ε) ^ (200 : ℕ)) ^ (1 / 200 : ℝ) := by
        rw [← Real.rpow_natCast _ 200, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ h ^ (1 / 200 : ℝ) := Real.rpow_le_rpow (by positivity) hh_dec (by positivity)
  clear hh0 h₀
  have hY_pos : 0 < Y := lt_of_lt_of_le (by positivity) hY_lo
  obtain ⟨hu_Y2_raw, hS1, hS2, hD_bd⟩ := hcore h Y hh_min hY_lo hY_hi
  let u := c * h
  let R := h ^ (51 / 50 : ℝ)
  let B := h ^ (27 / 20 : ℝ)
  let S_fn : ℝ → ℝ → ℝ → ℝ := fun R' x u' =>
    ∑ r ∈ Finset.Icc 1 ⌊Real.sqrt R'⌋₊, (ArithmeticFunction.moebius r : ℝ) *
      ((⌊(x + u') / (r : ℝ) ^ 2⌋ : ℝ) - (⌊x / (r : ℝ) ^ 2⌋ : ℝ) - u' / (r : ℝ) ^ 2)
  let D_fn : ℝ → ℝ := fun x =>
    (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, ((ArithmeticFunction.moebius n : ℝ)) ^ 2) - 6 * u / Real.pi ^ 2 - S_fn R x u
  let I := Set.Icc Y (2 * Y)
  let J := Set.Icc (Y / 2) (2 * Y)
  have hS_eq (R' x : ℝ) :
      S_fn R' x u = ∑ r ∈ Icc 1 ⌊Real.sqrt R'⌋₊, sf3_mu r * sf3_D u (r ^ 2) x := by
    refine sum_congr rfl fun r _ => ?_
    unfold sf3_mu sf3_D; push_cast; ring
  have hS_meas (R' : ℝ) : Measurable (fun x => S_fn R' x u) := by
    dsimp [S_fn]
    refine Finset.measurable_sum _ fun r _ => measurable_const.mul ?_
    exact (((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
        (Int.measurable_floor.comp ((measurable_id.add_const u).div_const _))).sub
      ((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
        (Int.measurable_floor.comp (measurable_id.div_const _)))).sub measurable_const
  have hS_bd (R' x : ℝ) : |S_fn R' x u| ≤ (⌊Real.sqrt R'⌋₊ : ℝ) := by
    rw [hS_eq]
    calc
      |∑ r ∈ Icc 1 ⌊Real.sqrt R'⌋₊, sf3_mu r * sf3_D u (r ^ 2) x|
        ≤ ∑ r ∈ Icc 1 ⌊Real.sqrt R'⌋₊, |sf3_mu r| * |sf3_D u (r ^ 2) x| := by
          simpa only [abs_mul] using
            abs_sum_le_sum_abs (fun r => sf3_mu r * sf3_D u (r ^ 2) x) (Icc 1 ⌊Real.sqrt R'⌋₊)
      _ ≤ ∑ _r ∈ Icc 1 ⌊Real.sqrt R'⌋₊, (1 : ℝ) := sum_le_sum fun r _ => by
          calc |sf3_mu r| * |sf3_D u (r ^ 2) x| ≤ 1 * 1 :=
                mul_le_mul (sf3_mu_abs r) (sf3_D_abs u (r ^ 2) x) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ ≤ (⌊Real.sqrt R'⌋₊ : ℝ) := by
          simp only [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          exact_mod_cast (by omega : ⌊Real.sqrt R'⌋₊ + 1 - 1 ≤ ⌊Real.sqrt R'⌋₊)
  have hSR_sq_int : IntegrableOn (fun x => (S_fn R x u) ^ 2) I := by
    refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := (⌊Real.sqrt R⌋₊ : ℝ) ^ 2)).mono'
      (((hS_meas R).pow_const 2).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (S_fn R x u)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hS_bd R x) 2
  have hSdiff_sq_int : IntegrableOn (fun x => (S_fn B x u - S_fn R x u) ^ 2) I := by
    refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
        (C := ((⌊Real.sqrt B⌋₊ : ℝ) + (⌊Real.sqrt R⌋₊ : ℝ)) ^ 2)).mono'
      ((((hS_meas B).sub (hS_meas R)).pow_const 2).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have habs : |S_fn B x u - S_fn R x u| ≤ (⌊Real.sqrt B⌋₊ : ℝ) + (⌊Real.sqrt R⌋₊ : ℝ) :=
      (abs_sub _ _).trans (add_le_add (hS_bd B x) (hS_bd R x))
    rw [← sq_abs (S_fn B x u - S_fn R x u)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hSprod_int : IntegrableOn (fun x => S_fn R x u * (S_fn B x u - S_fn R x u)) I := by
    refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
        (C := (⌊Real.sqrt R⌋₊ : ℝ) * ((⌊Real.sqrt B⌋₊ : ℝ) + (⌊Real.sqrt R⌋₊ : ℝ)))).mono'
      (((hS_meas R).mul ((hS_meas B).sub (hS_meas R))).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hS_bd R x) ((abs_sub _ _).trans (add_le_add (hS_bd B x) (hS_bd R x))) (abs_nonneg _) (by positivity)
  have h_cross_bd : |∫ x in I, S_fn R x u * (S_fn B x u - S_fn R x u)| ≤
      (ε / 4) * Y * Real.sqrt h + (C_err / (4 * δ)) * Y * h ^ (99 / 200 : ℝ) := by
    have hpt (x : ℝ) : |S_fn R x u * (S_fn B x u - S_fn R x u)| ≤
        δ * (S_fn R x u) ^ 2 + (S_fn B x u - S_fn R x u) ^ 2 / (4 * δ) := by
      have hmul : 4 * δ * |S_fn R x u * (S_fn B x u - S_fn R x u)| ≤
          4 * δ * (δ * (S_fn R x u) ^ 2) + (S_fn B x u - S_fn R x u) ^ 2 := by
        have hsq : 0 ≤ (2 * δ * |S_fn R x u| - |S_fn B x u - S_fn R x u|) ^ 2 := sq_nonneg _
        rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs] at hsq
        rw [abs_mul]
        linarith
      have hpos4 : 0 < 4 * δ := by positivity
      calc
        |S_fn R x u * (S_fn B x u - S_fn R x u)|
          = (4 * δ * |S_fn R x u * (S_fn B x u - S_fn R x u)|) / (4 * δ) := by
            field_simp [hpos4.ne']
        _ ≤ (4 * δ * (δ * (S_fn R x u) ^ 2) + (S_fn B x u - S_fn R x u) ^ 2) / (4 * δ) :=
            div_le_div_of_nonneg_right hmul hpos4.le
        _ = δ * (S_fn R x u) ^ 2 + (S_fn B x u - S_fn R x u) ^ 2 / (4 * δ) := by
            field_simp [hpos4.ne']
    have hrhs_int : IntegrableOn (fun x => δ * (S_fn R x u) ^ 2 + (S_fn B x u - S_fn R x u) ^ 2 / (4 * δ)) I :=
      (hSR_sq_int.const_mul δ).add (hSdiff_sq_int.div_const (4 * δ))
    have h1 := (abs_integral_le_integral_abs (f := fun x => S_fn R x u * (S_fn B x u - S_fn R x u))
      (μ := volume.restrict I)).trans
      (setIntegral_mono hSprod_int.abs hrhs_int hpt)
    rw [integral_add (hSR_sq_int.const_mul δ) (hSdiff_sq_int.div_const (4 * δ)),
      integral_const_mul, integral_div] at h1
    have hSR_eq : ∫ x in I, (S_fn R x u) ^ 2 =
        ∫ x in Set.Icc Y (2 * Y), (∑ r ∈ Icc 1 ⌊Real.sqrt R⌋₊, sf3_mu r * sf3_D u (r ^ 2) x) ^ 2 := by
      congr 1; ext x; rw [hS_eq R x]
    have hSdiff_eq : ∫ x in I, (S_fn B x u - S_fn R x u) ^ 2 =
        ∫ x in Set.Icc Y (2 * Y), (∑ r ∈ Icc 1 ⌊Real.sqrt B⌋₊, sf3_mu r * sf3_D u (r ^ 2) x -
          ∑ r ∈ Icc 1 ⌊Real.sqrt R⌋₊, sf3_mu r * sf3_D u (r ^ 2) x) ^ 2 := by
      congr 1; ext x; rw [hS_eq B x, hS_eq R x]
    rw [hSR_eq, hSdiff_eq] at h1
    have hδ_le : δ * (2 * C_sf2 * Real.sqrt c) ≤ ε / 4 := by
      dsimp [δ]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.sqrt_nonneg c]
    have ht1 : δ * ((2 * C_sf2 * Real.sqrt c) * Y * Real.sqrt h) ≤ (ε / 4) * Y * Real.sqrt h := by
      have : 0 ≤ Y * Real.sqrt h := by positivity
      calc
        δ * ((2 * C_sf2 * Real.sqrt c) * Y * Real.sqrt h)
          = (δ * (2 * C_sf2 * Real.sqrt c)) * (Y * Real.sqrt h) := by ring
        _ ≤ (ε / 4) * (Y * Real.sqrt h) := mul_le_mul_of_nonneg_right hδ_le this
        _ = (ε / 4) * Y * Real.sqrt h := by ring
    have ht2 : (C_err * Y * h ^ (99 / 200 : ℝ)) / (4 * δ) = (C_err / (4 * δ)) * Y * h ^ (99 / 200 : ℝ) := by ring
    exact h1.trans (add_le_add ((mul_le_mul_of_nonneg_left hS1 hδ_pos.le).trans ht1)
      ((div_le_div_of_nonneg_right hS2 (by positivity)).trans_eq ht2))
  -- Now bound ∫_I (D x)^2 + (D (x - u))^2
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu_Y2 : u ≤ Y / 2 := hu_Y2_raw
  have hD_meas_on_J : IntegrableOn (fun x => (D_fn x) ^ 2) J := by
    let M : ℕ := ⌈3 * Y⌉₊ + 1
    let g_fn : ℝ → ℝ := fun y =>
      (∑ n ∈ Icc 0 M, if (⌊y⌋₊ < n ∧ n ≤ ⌊y + u⌋₊) then ((ArithmeticFunction.moebius n : ℝ)) ^ 2 else 0) -
        6 * u / Real.pi ^ 2 - S_fn R y u
    have hIoc_eq (y : ℝ) (hy : y ∈ J) :
        (∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + u⌋₊, ((ArithmeticFunction.moebius n : ℝ)) ^ 2) =
        ∑ n ∈ Icc 0 M, if (⌊y⌋₊ < n ∧ n ≤ ⌊y + u⌋₊) then ((ArithmeticFunction.moebius n : ℝ)) ^ 2 else 0 := by
      have hy0 : 0 ≤ y := by linarith [hy.1]
      have hM_ge : ⌊y + u⌋₊ ≤ M := by
        have h1 : (⌊y + u⌋₊ : ℝ) ≤ y + u := Nat.floor_le (by linarith)
        have h3Y : 3 * Y ≤ (M : ℝ) := (Nat.le_ceil (3 * Y)).trans (by dsimp [M]; exact_mod_cast Nat.le_succ _)
        have h2 : y + u ≤ (M : ℝ) := by linarith [hy.2, hu_Y2]
        exact_mod_cast h1.trans h2
      rw [← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext n; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
    have hg_meas : Measurable (fun y => (g_fn y) ^ 2) := by
      dsimp [g_fn]
      have hsum_meas : Measurable (fun y : ℝ =>
          ∑ n ∈ Icc 0 M, if (⌊y⌋₊ < n ∧ n ≤ ⌊y + u⌋₊) then ((ArithmeticFunction.moebius n : ℝ)) ^ 2 else 0) := by
        refine Finset.measurable_sum _ fun n _ => ?_
        refine Measurable.ite ?_ measurable_const measurable_const
        exact (measurableSet_lt Nat.measurable_floor measurable_const).inter
          (measurableSet_le measurable_const (Nat.measurable_floor.comp (measurable_id.add_const u)))
      exact ((hsum_meas.sub measurable_const).sub (hS_meas R)).pow_const 2
    have hg_bd (y : ℝ) (hy : y ∈ J) : |(g_fn y) ^ 2| ≤ (((M : ℝ) + 1) + 6 * u / Real.pi ^ 2 + (⌊Real.sqrt R⌋₊ : ℝ)) ^ 2 := by
      have hg_abs : |g_fn y| ≤ (M : ℝ) + 1 + 6 * u / Real.pi ^ 2 + (⌊Real.sqrt R⌋₊ : ℝ) := by
        dsimp [g_fn]
        have hs_bd : |∑ n ∈ Icc 0 M, if (⌊y⌋₊ < n ∧ n ≤ ⌊y + u⌋₊) then ((ArithmeticFunction.moebius n : ℝ)) ^ 2 else 0| ≤
            (M : ℝ) + 1 := by
          calc
            _ ≤ ∑ n ∈ Icc 0 M, |if (⌊y⌋₊ < n ∧ n ≤ ⌊y + u⌋₊) then ((ArithmeticFunction.moebius n : ℝ)) ^ 2 else 0| :=
                abs_sum_le_sum_abs _ _
            _ ≤ ∑ _n ∈ Icc 0 M, (1 : ℝ) := sum_le_sum fun n _ => by
                split_ifs
                · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
                  have := sf3_mu_abs n; unfold sf3_mu at this; nlinarith [abs_nonneg (ArithmeticFunction.moebius n : ℝ)]
                · simp
            _ = (M : ℝ) + 1 := by simp [Nat.card_Icc]
        let S0 : ℝ := ∑ n ∈ Icc 0 M, if (⌊y⌋₊ < n ∧ n ≤ ⌊y + u⌋₊) then ((ArithmeticFunction.moebius n : ℝ)) ^ 2 else 0
        calc
          |S0 - 6 * u / Real.pi ^ 2 - S_fn R y u|
            ≤ |S0| + |6 * u / Real.pi ^ 2| + |S_fn R y u| := by
              have h1 := abs_sub (S0 - 6 * u / Real.pi ^ 2) (S_fn R y u)
              have h2 := abs_sub S0 (6 * u / Real.pi ^ 2)
              linarith
          _ ≤ ((M : ℝ) + 1) + 6 * u / Real.pi ^ 2 + (⌊Real.sqrt R⌋₊ : ℝ) := by
              rw [abs_of_nonneg (by positivity : 0 ≤ 6 * u / Real.pi ^ 2)]
              exact add_le_add (add_le_add hs_bd le_rfl) (hS_bd R y)
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (g_fn y)]
      exact pow_le_pow_left₀ (abs_nonneg _) hg_abs 2
    have hg_int : IntegrableOn (fun y => (g_fn y) ^ 2) J := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
          (C := (((M : ℝ) + 1) + 6 * u / Real.pi ^ 2 + (⌊Real.sqrt R⌋₊ : ℝ)) ^ 2)).mono'
        hg_meas.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Icc fun y hy => ?_)
      rw [Real.norm_eq_abs]
      exact hg_bd y hy
    refine hg_int.congr_fun (fun y hy => ?_) measurableSet_Icc
    dsimp [D_fn, g_fn]
    rw [hIoc_eq y hy]
  have hD_I_int : IntegrableOn (fun x => (D_fn x) ^ 2) I :=
    hD_meas_on_J.mono_set (Set.Icc_subset_Icc (by linarith) le_rfl)
  have hD_shift_int : IntegrableOn (fun x => (D_fn (x - u)) ^ 2) I := by
    have hsub : Set.Icc (Y - u) (2 * Y - u) ⊆ J := Set.Icc_subset_Icc (by linarith) (by linarith)
    have hJ_int : IntervalIntegrable (fun y => (D_fn y) ^ 2) volume (Y - u) (2 * Y - u) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
        (hD_meas_on_J.mono_set hsub)
    have hcomp : IntervalIntegrable (fun x => (D_fn (x - u)) ^ 2) volume Y (2 * Y) := by
      simpa only [sub_add_cancel] using hJ_int.comp_sub_right u
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hcomp
  have hD_I_le : ∫ x in I, (D_fn x) ^ 2 ≤ ∫ y in J, (D_fn y) ^ 2 :=
    setIntegral_mono_set hD_meas_on_J (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ hx => Set.Icc_subset_Icc (by linarith) le_rfl hx)
  have hD_shift_le : ∫ x in I, (D_fn (x - u)) ^ 2 ≤ ∫ y in J, (D_fn y) ^ 2 := by
    have h1 : ∫ x in I, (D_fn (x - u)) ^ 2 = ∫ y in Set.Icc (Y - u) (2 * Y - u), (D_fn y) ^ 2 := by
      dsimp [I]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_comp_sub_right (fun y => (D_fn y) ^ 2) u,
        intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    rw [h1]
    exact setIntegral_mono_set hD_meas_on_J (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ hx => Set.Icc_subset_Icc (by linarith) (by linarith) hx)
  have hD_total_bd : ∫ x in I, (D_fn x) ^ 2 + (D_fn (x - u)) ^ 2 ≤ 2 * C_err * Y * h ^ (99 / 200 : ℝ) := by
    rw [integral_add hD_I_int hD_shift_int]
    have hJ_eq : ∫ y in J, (D_fn y) ^ 2 =
        ∫ y in Set.Icc (Y / 2) (2 * Y),
          ((∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + u⌋₊, (sf3_mu n) ^ 2) - 6 * u / Real.pi ^ 2 -
            ∑ r ∈ Icc 1 ⌊Real.sqrt R⌋₊, sf3_mu r * sf3_D u (r ^ 2) y) ^ 2 := by
      congr 1; ext y; dsimp [D_fn]; rw [hS_eq R y]; unfold sf3_mu; rfl
    rw [hJ_eq] at hD_I_le hD_shift_le
    linarith [hD_bd]
  have h_dec_eps : C_tot * h ^ (99 / 200 : ℝ) ≤ (ε / 2) * Real.sqrt h := by
    have hC_div : C_tot / h ^ (1 / 200 : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 2 * C_tot / ε * ε = 2 * C_tot := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right h200 hε.le]
    have hmul_eq : h ^ (99 / 200 : ℝ) * h ^ (1 / 200 : ℝ) = Real.sqrt h := by
      rw [← Real.rpow_add hh0_pos, Real.sqrt_eq_rpow]; norm_num
    calc
      C_tot * h ^ (99 / 200 : ℝ) = (C_tot / h ^ (1 / 200 : ℝ)) * (h ^ (99 / 200 : ℝ) * h ^ (1 / 200 : ℝ)) := by
        have hp : h ^ (1 / 200 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hh0_pos _).ne'
        field_simp
      _ ≤ (ε / 2) * Real.sqrt h := by
          rw [hmul_eq]
          exact mul_le_mul_of_nonneg_right hC_div (Real.sqrt_nonneg h)
  calc
    |∫ x in I, S_fn R x u * (S_fn B x u - S_fn R x u)| +
        (∫ x in I, (D_fn x) ^ 2 + (D_fn (x - u)) ^ 2)
      ≤ ((ε / 4) * Y * Real.sqrt h + (C_err / (4 * δ)) * Y * h ^ (99 / 200 : ℝ)) +
          2 * C_err * Y * h ^ (99 / 200 : ℝ) := add_le_add h_cross_bd hD_total_bd
    _ ≤ (ε / 4) * Y * Real.sqrt h + Y * (C_tot * h ^ (99 / 200 : ℝ)) := by
        have hcle : (C_err / (4 * δ)) + 2 * C_err ≤ C_tot := by dsimp [C_tot]; linarith
        have : (C_err / (4 * δ)) * Y * h ^ (99 / 200 : ℝ) + 2 * C_err * Y * h ^ (99 / 200 : ℝ) ≤
            Y * (C_tot * h ^ (99 / 200 : ℝ)) := by
          nlinarith [show 0 ≤ Y * h ^ (99 / 200 : ℝ) by positivity]
        linarith
    _ ≤ (ε / 4) * Y * Real.sqrt h + Y * ((ε / 2) * Real.sqrt h) :=
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left h_dec_eps hY_pos.le))
    _ ≤ ε * Y * Real.sqrt h := by
        have hYh : 0 ≤ Y * Real.sqrt h := by positivity
        have hr1 : (ε / 4) * Y * Real.sqrt h + Y * ((ε / 2) * Real.sqrt h) =
            (3 * ε / 4) * (Y * Real.sqrt h) := by ring
        have hr2 : ε * Y * Real.sqrt h = ε * (Y * Real.sqrt h) := by ring
        rw [hr1, hr2]
        exact mul_le_mul_of_nonneg_right (by linarith) hYh

end

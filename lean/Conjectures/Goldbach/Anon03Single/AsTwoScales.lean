import Conjectures.Goldbach.Anon03Single.AsInner

/- Adapted from Goldbach-Proofs contributors (Apache-2.0),
   ChowlaLiouvilleUniformShifts.CuTypicalCore, with separate cutoffs
   at exponents 1 / 50 and 1 / 40. -/
open Filter ChowlaPoolTypeI

namespace ASingle.TI

private lemma ceil_bound {X : ℕ} {u : ℝ} (hX : 1 ≤ (X:ℝ)) (hu : 0 ≤ u) :
    (⌈(X:ℝ) ^ u⌉₊ : ℝ) ≤ 2 * (X:ℝ) ^ u := by
  have hx := Real.one_le_rpow hX hu
  linarith only [hx, Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg X) u)]

private lemma wall_product {X S : ℕ} (hX : 1 ≤ (X:ℝ))
    (hS : (S:ℝ) ≤ (X:ℝ) ^ (1/200:ℝ)) (hc : 8 ≤ (X:ℝ) ^ (1/200:ℝ)) :
    (((2 * Wall X) * S * Wall X : ℕ) : ℝ) ≤ (X:ℝ) ^ (3/50:ℝ) := by
  have hXp : 0 < (X:ℝ) := zero_lt_one.trans_le hX
  have hw : (Wall X:ℝ) ≤ 2 * (X:ℝ) ^ (1/40:ℝ) := ceil_bound hX (by norm_num)
  have h8 : 8 * (S:ℝ) ≤ (X:ℝ) ^ (1/100:ℝ) := by
    rw [show (1/100:ℝ) = 1/200 + 1/200 by norm_num, Real.rpow_add hXp]
    exact mul_le_mul hc hS (Nat.cast_nonneg S) (Real.rpow_nonneg hXp.le _)
  push_cast
  calc
    _ ≤ 2 * (2 * (X:ℝ) ^ (1/40:ℝ)) * (S:ℝ) * (2 * (X:ℝ) ^ (1/40:ℝ)) := by gcongr
    _ = (8 * (S:ℝ)) * ((X:ℝ) ^ (1/40:ℝ) * (X:ℝ) ^ (1/40:ℝ)) := by ring
    _ ≤ (X:ℝ) ^ (1/100:ℝ) * ((X:ℝ) ^ (1/40:ℝ) * (X:ℝ) ^ (1/40:ℝ)) :=
      mul_le_mul_of_nonneg_right h8 (by positivity)
    _ = (X:ℝ) ^ (3/50:ℝ) := by
      rw [← Real.rpow_add hXp, ← Real.rpow_add hXp]; congr 1; norm_num

lemma scales_two {ε B A_pos A_box : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hB : 0 < B)
    (hApos : 1 ≤ A_pos) (hAbox : 1 ≤ A_box) :
    ∀ᶠ H : ℕ in atTop, ∀ X h : ℕ, Valid B H X h →
      let W₀ := ⌈(X:ℝ) ^ (1/50:ℝ)⌉₊
      let W := Wall X
      let L := Real.log (H:ℝ)
      4 ≤ X ∧ h ≤ X ∧ 1 ≤ Cut ε H ∧ 4 ≤ W ∧ W₀ ≤ W ∧
      (W₀:ℝ) / W ≤ L ^ (-A_pos) ∧
      (((2 * W) * Cut ε H * W : ℕ) : ℝ) ≤ (X:ℝ) ^ (3/50:ℝ) ∧
      2 / (W:ℝ) ≤ 1 / L ^ A_box ∧ Real.exp (L/100) ≤ (X:ℝ) ^ (1/50:ℝ) ∧ h ≤ W₀ := by
  obtain ⟨L₀, _, hpoly⟩ := exp_rpow_beats_poly (C := 2) (α := B + A_pos + A_box)
    (c := 1/400) (β := 1) (by norm_num) (by norm_num) zero_lt_one
  have hlog : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he := (tendsto_rpow_atTop (by linarith only [hε0] : 0 < ε/16)).comp hlog
  filter_upwards [eventually_ge_atTop 1, hlog.eventually (eventually_ge_atTop 4000),
    hlog.eventually (eventually_ge_atTop L₀), he.eventually (eventually_ge_atTop 400)]
    with H hH hL hL₀ heH
  rintro X h ⟨_, _, hh, hXL, _⟩
  dsimp only
  set L := Real.log (H:ℝ)
  have hL1 : 1 ≤ L := by linarith only [hL]
  have hLp : 0 < L := zero_lt_one.trans_le hL1
  change 400 ≤ L ^ (ε/16) at heH
  have hs : L ^ (1-ε/16) ≤ L/400 := by
    have hm := mul_le_mul_of_nonneg_left heH (Real.rpow_nonneg hLp.le (1-ε/16))
    rw [← Real.rpow_add hLp, show (1-ε/16)+ε/16=1 by ring, Real.rpow_one] at hm
    linarith only [hm]
  have hXlo : Real.exp (L/2) ≤ (X:ℝ) := by
    have h35 : L ^ (3/5:ℝ) ≤ L ^ (1-ε/16) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hε1])
    have hHL : Real.exp L = (H:ℝ) := Real.exp_log (Nat.cast_pos.mpr hH)
    refine le_trans ?_ hXL
    rw [← hHL, ← Real.exp_add, Real.exp_le_exp]
    linarith only [h35, hs, hLp]
  have hX4 : (4:ℝ) ≤ (X:ℝ) := by
    linarith only [hXlo, hL, Real.add_one_le_exp (L/2)]
  have hX1 : (1:ℝ) ≤ X := by linarith only [hX4]
  have hXp : (0:ℝ) < X := zero_lt_one.trans_le hX1
  have hr : Real.exp (L/400) ≤ (X:ℝ) ^ (1/200:ℝ) := by
    rw [show L/400=L/2*(1/200) by ring, Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_nonneg _) hXlo (by norm_num)
  have h8 : 8 ≤ (X:ℝ) ^ (1/200:ℝ) := by
    linarith only [hr, hL, Real.add_one_le_exp (L/400)]
  have hsmall (u : ℝ) (hu : u ≤ B + A_pos + A_box) :
      2 * L ^ u ≤ (X:ℝ) ^ (1/200:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 hu)
      (by norm_num : (0:ℝ) ≤ 2)).trans (le_trans ?_ hr)
    simpa only [Real.rpow_one, one_div_mul_eq_div] using hpoly L hL₀
  have hcut : (Cut ε H : ℝ) ≤ (X:ℝ) ^ (1/200:ℝ) :=
    (Nat.floor_le (Real.exp_nonneg _)).trans ((Real.exp_le_exp.mpr hs).trans hr)
  have hcut1 : 1 ≤ Cut ε H := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact Real.one_le_exp_iff.mpr (Real.rpow_nonneg hLp.le _)
  have hh' : (h:ℝ) ≤ (X:ℝ) ^ (1/200:ℝ) := by
    have hp := hsmall B (by linarith only [hApos,hAbox])
    linarith only [hh, hp, Nat.cast_nonneg (α := ℝ) h]
  have hpow (u : ℝ) (hu : 1/200 ≤ u) : (X:ℝ) ^ (1/200:ℝ) ≤ (X:ℝ) ^ u :=
    Real.rpow_le_rpow_of_exponent_le hX1 hu
  have hXh : (h:ℝ) ≤ X := (hh'.trans (hpow 1 (by norm_num))).trans_eq (Real.rpow_one _)
  have hW : (X:ℝ) ^ (1/40:ℝ) ≤ (Wall X : ℝ) := Nat.le_ceil _
  have hW4 : (4:ℝ) ≤ (Wall X : ℝ) :=
    ((le_trans (by norm_num : (4:ℝ) ≤ 8) h8).trans (hpow _ (by norm_num))).trans hW
  have hWp : 0 < (Wall X : ℝ) := by linarith only [hW4]
  refine ⟨by exact_mod_cast hX4, by exact_mod_cast hXh, hcut1, by exact_mod_cast hW4,
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)), ?_,
    wall_product hX1 hcut h8, ?_, ?_, ?_⟩
  · rw [Real.rpow_neg hLp.le, ← one_div, div_le_div_iff₀ hWp (Real.rpow_pos_of_pos hLp _), one_mul]
    have hsm := hsmall A_pos (by linarith only [hB,hAbox])
    calc
      _ ≤ 2 * (X:ℝ) ^ (1/50:ℝ) * L ^ A_pos :=
        mul_le_mul_of_nonneg_right (ceil_bound hX1 (by norm_num)) (by positivity)
      _ = (X:ℝ) ^ (1/50:ℝ) * (2 * L ^ A_pos) := by ring
      _ ≤ (X:ℝ) ^ (1/50:ℝ) * (X:ℝ) ^ (1/200:ℝ) := mul_le_mul_of_nonneg_left hsm (by positivity)
      _ = (X:ℝ) ^ (1/40:ℝ) := by rw [← Real.rpow_add hXp]; congr 1; norm_num
      _ ≤ _ := hW
  · rw [div_le_div_iff₀ hWp (Real.rpow_pos_of_pos hLp _), one_mul]
    exact ((hsmall A_box (by linarith only [hB,hApos])).trans (hpow _ (by norm_num))).trans hW
  · rw [show L/100=L/2*(1/50) by ring, Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_nonneg _) hXlo (by norm_num)
  · exact Nat.cast_le.mp ((hh'.trans (hpow (1/50) (by norm_num))).trans (Nat.le_ceil _))

end ASingle.TI

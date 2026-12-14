import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.QuadLargeSieveFISlices

/-!
# Heath-Brown (1995) Quadratic Large Sieve: Remainder Slice Bounds (`M₃` err & `M₄` err)

For fixed off-diagonal gcd `g < N₀` and fixed mod-4 residue slices `S₁, S₂ ⊆ oddSqf (2 * N₀ / g)`,
this module proves the two `m₀ ≤ K` remainder slice bounds:
- `M3Err_slice_bound`: `M₃` remainder (`m₀ ≤ K`), using `wSixHat_jac_sq_err_C2_bound`.
- `M4Err_slice_bound`: `M₄` remainder (`m₀ ≤ K`), using `wSix_odd_sq_err_bound`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators
open Real Complex Finset

/-! ## Section 2: `M₃` remainder slice bound (`m₀ ≤ K`) -/

/-- Helper: single `(j₁, j₂)` numerical bound inside `m3Err_block_bound`. -/
private lemma m3Err_j12_bound {C_IH δ ξ : ℝ} {M N₀ g d K j_m j₁ j₂ : ℕ}
    (hC : 0 < C_IH) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hξ1 : 1 < ξ) (hξ2 : ξ ≤ 2)
    (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀) (hM_ge : (N₀ : ℝ) ^ (2 - 1 / ξ) ≤ (M : ℝ))
    (hK_le_real : (K : ℝ) ≤ (N₀ : ℝ) ^ 2 / (M : ℝ)) (hK_le_M : K ≤ M)
    (hg_pos : 0 < g) (hd_pos : 0 < d) (h2jm_le : 2 ^ j_m ≤ K) :
    let N' : ℕ := 2 * N₀ / g
    let N'_r : ℝ := (N₀ : ℝ) / (g : ℝ)
    let M₀ : ℕ := 2 ^ j_m
    let B_dyad : ℝ := 100000 * min 1 (Real.sqrt 2 * ((d : ℝ) * N'_r) /
      (Real.sqrt (M₀ : ℝ) * ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (M : ℝ)))
    let B₁ : ℝ := 4 * C_IH * ((((2 * M₀) * max 1 (N' / 2 ^ j₁) : ℕ) : ℝ) ^ δ) *
      (((N' / 2 ^ j₁ : ℕ) : ℝ) + ((2 * M₀ : ℕ) : ℝ) ^ ξ)
    let B₂ : ℝ := 4 * C_IH * ((((2 * M₀) * max 1 (N' / 2 ^ j₂) : ℕ) : ℝ) ^ δ) *
      (((N' / 2 ^ j₂ : ℕ) : ℝ) + ((2 * M₀ : ℕ) : ℝ) ^ ξ)
    ((M : ℝ) / (d : ℝ)) * (B_dyad * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ * B₂)) / N'_r ≤
      (5 * (10 : ℝ) ^ 7) * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) := by
  intro N' N'_r M₀ B_dyad B₁ B₂
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN₀_ge1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀
  have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hNr_pos : 0 < N'_r := div_pos hN₀_pos hg_r
  have hNr_le_N₀ : N'_r ≤ (N₀ : ℝ) := div_le_self hN₀_pos.le (by exact_mod_cast hg_pos)
  have hN'_le_2Nr : (N' : ℝ) ≤ 2 * N'_r := by
    dsimp only [N', N'_r]; rw [← mul_div_assoc, le_div_iff₀ hg_r]
    exact_mod_cast Nat.div_mul_le_self (2 * N₀) g
  have hM₀_ge1 : 1 ≤ M₀ := Nat.one_le_pow j_m 2 (by norm_num)
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_ge1
  have hM₀_le_real : (M₀ : ℝ) ≤ (N₀ : ℝ) ^ 2 / (M : ℝ) := le_trans (by exact_mod_cast h2jm_le) hK_le_real
  have hHB_m := (heath_brown_rpow_bounds hξ1 hξ2 hN₀_ge1 hM_ge).2.1 (M₀ : ℝ) hM₀_pos hM₀_le_real
  set A_r : ℝ := ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ)
  have hA_ge1 : (1 : ℝ) ≤ A_r := by
    dsimp only [A_r]
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Nat.one_le_pow j₁ 2 (by norm_num)) (Nat.one_le_pow j₂ 2 (by norm_num)))
  have hE1_ge1 : (1 : ℝ) ≤ ((2 ^ j₁ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow j₁ 2 (by norm_num)
  have hE2_ge1 : (1 : ℝ) ≤ ((2 ^ j₂ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow j₂ 2 (by norm_num)
  have hdel_le : ∀ k : ℕ, (((2 * M₀ * max 1 (N' / 2 ^ k) : ℕ) : ℝ) ^ δ) ≤ 4 * (((M * N₀ : ℕ) : ℝ) ^ δ) := fun k => by
    have hmax_le : max 1 (N' / 2 ^ k) ≤ 2 * N₀ :=
      max_le (by omega) ((Nat.div_le_self N' (2 ^ k)).trans (Nat.div_le_self (2 * N₀) g))
    have hprod_le : ((2 * M₀ * max 1 (N' / 2 ^ k) : ℕ) : ℝ) ≤ 4 * ((M * N₀ : ℕ) : ℝ) := by
      have hnat : 2 * M₀ * max 1 (N' / 2 ^ k) ≤ 2 * M * (2 * N₀) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (h2jm_le.trans hK_le_M)) hmax_le
      exact (by exact_mod_cast hnat : ((2 * M₀ * max 1 (N' / 2 ^ k) : ℕ) : ℝ) ≤ ((2 * M * (2 * N₀) : ℕ) : ℝ)).trans
        (le_of_eq (by push_cast; ring))
    calc (((2 * M₀ * max 1 (N' / 2 ^ k) : ℕ) : ℝ) ^ δ)
        ≤ (4 * ((M * N₀ : ℕ) : ℝ)) ^ δ := Real.rpow_le_rpow (by positivity) hprod_le hδ_pos.le
      _ = (4 : ℝ) ^ δ * (((M * N₀ : ℕ) : ℝ) ^ δ) := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ 4 * (((M * N₀ : ℕ) : ℝ) ^ δ) :=
          mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : δ ≤ 1)).trans (le_of_eq (Real.rpow_one 4))) (by positivity)
  have hNk_le : ∀ k : ℕ, ((N' / 2 ^ k : ℕ) : ℝ) ≤ 2 * N'_r / ((2 ^ k : ℕ) : ℝ) := fun k => by
    rw [le_div_iff₀ (by positivity)]
    exact (by exact_mod_cast Nat.div_mul_le_self N' (2 ^ k) : ((N' / 2 ^ k : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤ (N' : ℝ)).trans hN'_le_2Nr
  have h2M0_xi : ((2 * M₀ : ℕ) : ℝ) ^ ξ ≤ 4 * (M₀ : ℝ) ^ ξ := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow two_pos.le hM₀_pos.le]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hξ2).trans (by norm_num)) (by positivity)
  set P : ℝ := 16 * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ)
  have hB12_le : Real.sqrt (B₁ * B₂) ≤
      P * (2 * N'_r / Real.sqrt A_r + 8 * Real.sqrt (N₀ : ℝ) * (M₀ : ℝ) ^ (ξ / 2) + 4 * (M₀ : ℝ) ^ ξ) := by
    have hB1_le : B₁ ≤ P * (2 * N'_r / ((2 ^ j₁ : ℕ) : ℝ) + 4 * (M₀ : ℝ) ^ ξ) := by
      dsimp only [B₁, P]
      have hpre : 4 * C_IH * (((2 * M₀ * max 1 (N' / 2 ^ j₁) : ℕ) : ℝ) ^ δ) ≤ P :=
        (mul_le_mul_of_nonneg_left (hdel_le j₁) (by positivity)).trans (le_of_eq (by dsimp only [P]; ring))
      exact mul_le_mul hpre (add_le_add (hNk_le j₁) h2M0_xi) (by positivity) (by positivity)
    have hB2_le : B₂ ≤ P * (2 * N'_r / ((2 ^ j₂ : ℕ) : ℝ) + 4 * (M₀ : ℝ) ^ ξ) := by
      dsimp only [B₂, P]
      have hpre : 4 * C_IH * (((2 * M₀ * max 1 (N' / 2 ^ j₂) : ℕ) : ℝ) ^ δ) ≤ P :=
        (mul_le_mul_of_nonneg_left (hdel_le j₂) (by positivity)).trans (le_of_eq (by dsimp only [P]; ring))
      exact mul_le_mul hpre (add_le_add (hNk_le j₂) h2M0_xi) (by positivity) (by positivity)
    have hsq4 := sqrt_prod_four_terms (by positivity : (0 : ℝ) ≤ 2 * N'_r / ((2 ^ j₁ : ℕ) : ℝ))
      (by positivity : (0 : ℝ) ≤ 2 * N'_r / ((2 ^ j₂ : ℕ) : ℝ)) (by positivity : (0 : ℝ) ≤ 4 * (M₀ : ℝ) ^ ξ)
    have ht1 : Real.sqrt ((2 * N'_r / ((2 ^ j₁ : ℕ) : ℝ)) * (2 * N'_r / ((2 ^ j₂ : ℕ) : ℝ))) = 2 * N'_r / Real.sqrt A_r := by
      rw [show (2 * N'_r / ((2 ^ j₁ : ℕ) : ℝ)) * (2 * N'_r / ((2 ^ j₂ : ℕ) : ℝ)) = (2 * N'_r) ^ 2 / A_r by
        dsimp only [A_r]; push_cast; ring, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have ht23 : ∀ k : ℕ, (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) →
        Real.sqrt (2 * N'_r / ((2 ^ k : ℕ) : ℝ)) * Real.sqrt (4 * (M₀ : ℝ) ^ ξ) ≤ 4 * Real.sqrt (N₀ : ℝ) * (M₀ : ℝ) ^ (ξ / 2) := by
      intro k hk
      have ha : Real.sqrt (2 * N'_r / ((2 ^ k : ℕ) : ℝ)) ≤ 2 * Real.sqrt (N₀ : ℝ) := by
        have h1 : 2 * N'_r / ((2 ^ k : ℕ) : ℝ) ≤ 4 * (N₀ : ℝ) := (div_le_self (by positivity) hk).trans (by linarith)
        exact (Real.sqrt_le_sqrt h1).trans (le_of_eq (by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]))
      have hb : Real.sqrt (4 * (M₀ : ℝ) ^ ξ) = 2 * (M₀ : ℝ) ^ (ξ / 2) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hM₀_pos.le, show ξ * (1 / 2 : ℝ) = ξ / 2 by ring]
      rw [hb]; nlinarith [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 2 * (M₀ : ℝ) ^ (ξ / 2))]
    calc Real.sqrt (B₁ * B₂)
        ≤ Real.sqrt ((P * (2 * N'_r / ((2 ^ j₁ : ℕ) : ℝ) + 4 * (M₀ : ℝ) ^ ξ)) *
            (P * (2 * N'_r / ((2 ^ j₂ : ℕ) : ℝ) + 4 * (M₀ : ℝ) ^ ξ))) :=
          Real.sqrt_le_sqrt (mul_le_mul hB1_le hB2_le (by dsimp only [B₂]; positivity) (by positivity))
      _ = P * Real.sqrt ((2 * N'_r / ((2 ^ j₁ : ℕ) : ℝ) + 4 * (M₀ : ℝ) ^ ξ) *
            (2 * N'_r / ((2 ^ j₂ : ℕ) : ℝ) + 4 * (M₀ : ℝ) ^ ξ)) := by
          rw [show (P * (2 * N'_r / ((2 ^ j₁ : ℕ) : ℝ) + 4 * (M₀ : ℝ) ^ ξ)) *
              (P * (2 * N'_r / ((2 ^ j₂ : ℕ) : ℝ) + 4 * (M₀ : ℝ) ^ ξ)) =
              P ^ 2 * ((2 * N'_r / ((2 ^ j₁ : ℕ) : ℝ) + 4 * (M₀ : ℝ) ^ ξ) *
                (2 * N'_r / ((2 ^ j₂ : ℕ) : ℝ) + 4 * (M₀ : ℝ) ^ ξ)) by ring,
            Real.sqrt_mul (sq_nonneg P), Real.sqrt_sq (by positivity)]
      _ ≤ P * (2 * N'_r / Real.sqrt A_r + 8 * Real.sqrt (N₀ : ℝ) * (M₀ : ℝ) ^ (ξ / 2) + 4 * (M₀ : ℝ) ^ ξ) :=
          mul_le_mul_of_nonneg_left (hsq4.trans (by linarith [ht1, ht23 j₁ hE1_ge1, ht23 j₂ hE2_ge1])) (by positivity)
  set mVal : ℝ := min 1 (Real.sqrt 2 * ((d : ℝ) * N'_r) / (Real.sqrt (M₀ : ℝ) * A_r * Real.sqrt (M : ℝ)))
  have hm_le1 : mVal ≤ 1 := min_le_left _ _
  have hm_le2 : mVal ≤ Real.sqrt 2 * ((d : ℝ) * N'_r) / (Real.sqrt (M₀ : ℝ) * A_r * Real.sqrt (M : ℝ)) := min_le_right _ _
  have hA_sq_ge1 : (1 : ℝ) ≤ Real.sqrt A_r := Real.one_le_sqrt.mpr hA_ge1
  have hsq2_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hMsq_div : (M : ℝ) / Real.sqrt (M : ℝ) = Real.sqrt (M : ℝ) := by
    rw [div_eq_iff (Real.sqrt_pos.mpr hM_pos).ne', Real.mul_self_sqrt hM_pos.le]
  have hAsq_div : Real.sqrt A_r / A_r = 1 / Real.sqrt A_r := by
    rw [div_eq_div_iff (by positivity) (Real.sqrt_pos.mpr (by positivity : 0 < A_r)).ne',
      Real.mul_self_sqrt (by positivity), one_mul]
  have hT1 : ((M : ℝ) / ((d : ℝ) * N'_r)) * mVal * Real.sqrt A_r * (2 * N'_r / Real.sqrt A_r) ≤ 2 * (M : ℝ) := by
    have heq : ((M : ℝ) / ((d : ℝ) * N'_r)) * mVal * Real.sqrt A_r * (2 * N'_r / Real.sqrt A_r) =
        (2 * (M : ℝ) / (d : ℝ)) * mVal := by
      field_simp [hd_r.ne', hNr_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < A_r)).ne']
    rw [heq]
    calc (2 * (M : ℝ) / (d : ℝ)) * mVal ≤ (2 * (M : ℝ) / (d : ℝ)) * 1 := mul_le_mul_of_nonneg_left hm_le1 (by positivity)
      _ = 2 * (M : ℝ) / (d : ℝ) := mul_one _
      _ ≤ 2 * (M : ℝ) := div_le_self (by positivity) hd_ge1
  have hT23 : ((M : ℝ) / ((d : ℝ) * N'_r)) * mVal * Real.sqrt A_r * (8 * Real.sqrt (N₀ : ℝ) * (M₀ : ℝ) ^ (ξ / 2)) ≤ 16 * (M : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le2 (by positivity : 0 ≤ (M : ℝ) / ((d : ℝ) * N'_r)))
      (by positivity : 0 ≤ Real.sqrt A_r * (8 * Real.sqrt (N₀ : ℝ) * (M₀ : ℝ) ^ (ξ / 2)))
    have heq : ((M : ℝ) / ((d : ℝ) * N'_r)) * (Real.sqrt 2 * ((d : ℝ) * N'_r) / (Real.sqrt (M₀ : ℝ) * A_r * Real.sqrt (M : ℝ))) *
        (Real.sqrt A_r * (8 * Real.sqrt (N₀ : ℝ) * (M₀ : ℝ) ^ (ξ / 2))) =
        8 * Real.sqrt 2 * (Real.sqrt (M : ℝ) * (M₀ : ℝ) ^ ((ξ - 1) / 2) * Real.sqrt (N₀ : ℝ)) / Real.sqrt A_r := by
      have hM0_pow : (M₀ : ℝ) ^ (ξ / 2) / Real.sqrt (M₀ : ℝ) = (M₀ : ℝ) ^ ((ξ - 1) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hM₀_pos, show ξ / 2 - 1 / 2 = (ξ - 1) / 2 by ring]
      calc _ = 8 * Real.sqrt 2 * ((M : ℝ) / Real.sqrt (M : ℝ)) * ((M₀ : ℝ) ^ (ξ / 2) / Real.sqrt (M₀ : ℝ)) *
            Real.sqrt (N₀ : ℝ) * (Real.sqrt A_r / A_r) * (((d : ℝ) * N'_r) / ((d : ℝ) * N'_r)) := by ring
        _ = 8 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (M₀ : ℝ) ^ ((ξ - 1) / 2) * Real.sqrt (N₀ : ℝ) * (1 / Real.sqrt A_r) * 1 := by
            rw [hMsq_div, hM0_pow, hAsq_div, div_self (by positivity : ((d : ℝ) * N'_r) ≠ 0)]
        _ = _ := by ring
    calc _ = ((M : ℝ) / ((d : ℝ) * N'_r)) * mVal * (Real.sqrt A_r * (8 * Real.sqrt (N₀ : ℝ) * (M₀ : ℝ) ^ (ξ / 2))) := by ring
      _ ≤ 8 * Real.sqrt 2 * (Real.sqrt (M : ℝ) * (M₀ : ℝ) ^ ((ξ - 1) / 2) * Real.sqrt (N₀ : ℝ)) / Real.sqrt A_r := h1.trans (le_of_eq heq)
      _ ≤ 8 * Real.sqrt 2 * (Real.sqrt (M : ℝ) * (M₀ : ℝ) ^ ((ξ - 1) / 2) * Real.sqrt (N₀ : ℝ)) := div_le_self (by positivity) hA_sq_ge1
      _ ≤ 8 * 2 * (M : ℝ) := mul_le_mul (by linarith) hHB_m.2 (by positivity) (by norm_num)
      _ = 16 * (M : ℝ) := by ring
  have hT4 : ((M : ℝ) / ((d : ℝ) * N'_r)) * mVal * Real.sqrt A_r * (4 * (M₀ : ℝ) ^ ξ) ≤ 8 * (M : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le2 (by positivity : 0 ≤ (M : ℝ) / ((d : ℝ) * N'_r)))
      (by positivity : 0 ≤ Real.sqrt A_r * (4 * (M₀ : ℝ) ^ ξ))
    have heq : ((M : ℝ) / ((d : ℝ) * N'_r)) * (Real.sqrt 2 * ((d : ℝ) * N'_r) / (Real.sqrt (M₀ : ℝ) * A_r * Real.sqrt (M : ℝ))) *
        (Real.sqrt A_r * (4 * (M₀ : ℝ) ^ ξ)) =
        4 * Real.sqrt 2 * (Real.sqrt (M : ℝ) * (M₀ : ℝ) ^ (ξ - 1 / 2)) / Real.sqrt A_r := by
      have hM0_pow : (M₀ : ℝ) ^ ξ / Real.sqrt (M₀ : ℝ) = (M₀ : ℝ) ^ (ξ - 1 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hM₀_pos]
      calc _ = 4 * Real.sqrt 2 * ((M : ℝ) / Real.sqrt (M : ℝ)) * ((M₀ : ℝ) ^ ξ / Real.sqrt (M₀ : ℝ)) *
            (Real.sqrt A_r / A_r) * (((d : ℝ) * N'_r) / ((d : ℝ) * N'_r)) := by ring
        _ = 4 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (M₀ : ℝ) ^ (ξ - 1 / 2) * (1 / Real.sqrt A_r) * 1 := by
            rw [hMsq_div, hM0_pow, hAsq_div, div_self (by positivity : ((d : ℝ) * N'_r) ≠ 0)]
        _ = _ := by ring
    calc _ = ((M : ℝ) / ((d : ℝ) * N'_r)) * mVal * (Real.sqrt A_r * (4 * (M₀ : ℝ) ^ ξ)) := by ring
      _ ≤ 4 * Real.sqrt 2 * (Real.sqrt (M : ℝ) * (M₀ : ℝ) ^ (ξ - 1 / 2)) / Real.sqrt A_r := h1.trans (le_of_eq heq)
      _ ≤ 4 * Real.sqrt 2 * (Real.sqrt (M : ℝ) * (M₀ : ℝ) ^ (ξ - 1 / 2)) := div_le_self (by positivity) hA_sq_ge1
      _ ≤ 4 * 2 * (M : ℝ) := mul_le_mul (by linarith) hHB_m.1 (by positivity) (by norm_num)
      _ = 8 * (M : ℝ) := by ring
  calc ((M : ℝ) / (d : ℝ)) * (B_dyad * Real.sqrt A_r * Real.sqrt (B₁ * B₂)) / N'_r
      ≤ ((M : ℝ) / (d : ℝ)) * (B_dyad * Real.sqrt A_r *
          (P * (2 * N'_r / Real.sqrt A_r + 8 * Real.sqrt (N₀ : ℝ) * (M₀ : ℝ) ^ (ξ / 2) + 4 * (M₀ : ℝ) ^ ξ))) / N'_r :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hB12_le (by dsimp only [B_dyad]; positivity)) (by positivity)) hNr_pos.le
    _ = 100000 * P * (((M : ℝ) / ((d : ℝ) * N'_r)) * mVal * Real.sqrt A_r * (2 * N'_r / Real.sqrt A_r) +
          ((M : ℝ) / ((d : ℝ) * N'_r)) * mVal * Real.sqrt A_r * (8 * Real.sqrt (N₀ : ℝ) * (M₀ : ℝ) ^ (ξ / 2)) +
          ((M : ℝ) / ((d : ℝ) * N'_r)) * mVal * Real.sqrt A_r * (4 * (M₀ : ℝ) ^ ξ)) := by
        have hBd : B_dyad = 100000 * mVal := rfl
        rw [hBd]; ring
    _ ≤ 100000 * P * (2 * (M : ℝ) + 16 * (M : ℝ) + 8 * (M : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hT1 hT23) hT4) (by positivity)
    _ = 41600000 * (C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ)) := by dsimp only [P]; ring
    _ ≤ (5 * (10 : ℝ) ^ 7) * (C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

/-- Helper: single dyadic `m₀`-block bound inside `M3Err_slice_bound`. -/
private lemma m3Err_block_bound {C_IH δ ξ c_scale D_max : ℝ}
    {M N₀ g d K u_ref j_m : ℕ}
    (hC : 0 < C_IH) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hξ1 : 1 < ξ) (hξ2 : ξ ≤ 2) (hc_ge : 1 / 2 ≤ c_scale) (hD_nn : 0 ≤ D_max)
    (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀) (hM_ge : (N₀ : ℝ) ^ (2 - 1 / ξ) ≤ (M : ℝ))
    (hK_le_real : (K : ℝ) ≤ (N₀ : ℝ) ^ 2 / (M : ℝ)) (hK_le_M : K ≤ M)
    (hg_pos : 0 < g) (hN'_ge1 : 1 ≤ 2 * N₀ / g) (h2jm_le : 2 ^ j_m ≤ K)
    (hd_odd : Odd d) (hd_sqf : Squarefree d) (hd_dvd : d ∣ g)
    (hIH : ∀ X Y : ℕ, 1 ≤ X → 1 ≤ Y →
      QuadSieveBound X Y (C_IH * ((X * Y : ℝ) ^ δ) * ((X : ℝ) + (Y : ℝ) ^ ξ)))
    (S₁ S₂ : Finset ℕ) (hS1 : S₁ ⊆ oddSqf (2 * N₀ / g)) (hS2 : S₂ ⊆ oddSqf (2 * N₀ / g))
    (hS1_rng : ∀ u ∈ S₁, (N₀ : ℝ) / (g : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * ((N₀ : ℝ) / (g : ℝ)))
    (hS2_rng : ∀ u ∈ S₂, (N₀ : ℝ) / (g : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * ((N₀ : ℝ) / (g : ℝ)))
    (hD1 : ∀ u ∈ S₁, (u.divisors.card : ℝ) ≤ D_max)
    (hD2 : ∀ u ∈ S₂, (u.divisors.card : ℝ) ≤ D_max)
    (a₁ a₂ : ℕ → ℂ) :
    let Block := ((Finset.Ico (2 ^ j_m) (2 * 2 ^ j_m)).filter (· ≤ K)).filter (fun m₀ => Odd m₀ ∧ Squarefree m₀)
    ‖∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
        a₁ u₁ * a₂ u₂ * (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
        ∑ m₀ ∈ Block, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
          ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              (wSixHatSqErr u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) *
                ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
      else 0‖ ≤
      (10 : ℝ) ^ 10 * C_IH * D_max ^ 2 * ((Nat.log 2 (2 * N₀ / g) + 1 : ℝ) ^ 2) *
        (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
        Real.sqrt (∑ u₁ ∈ S₁, ‖a₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2) := by
  intro Block
  set N' : ℕ := 2 * N₀ / g
  set N'_r : ℝ := (N₀ : ℝ) / (g : ℝ)
  set M₀ : ℕ := 2 ^ j_m
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN₀_ge1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀
  have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hd_pos : 0 < d := by rcases hd_odd with ⟨t, rfl⟩; omega
  have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hNr_pos : 0 < N'_r := div_pos hN₀_pos hg_r
  have hNr_le_N₀ : N'_r ≤ (N₀ : ℝ) := div_le_self hN₀_pos.le (by exact_mod_cast hg_pos)
  have hN'_le_2Nr : (N' : ℝ) ≤ 2 * N'_r := by
    dsimp only [N', N'_r]; rw [← mul_div_assoc, le_div_iff₀ hg_r]
    exact_mod_cast Nat.div_mul_le_self (2 * N₀) g
  have hS1_pos : ∀ u ∈ S₁, 0 < u ∧ u ≤ N' := fun u hu => by
    have hm := hS1 hu; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm; exact hm.1
  have hS2_pos : ∀ u ∈ S₂, 0 < u ∧ u ≤ N' := fun u hu => by
    have hm := hS2 hu; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm; exact hm.1
  have hM₀_ge1 : 1 ≤ M₀ := Nat.one_le_pow j_m 2 (by norm_num)
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_ge1
  have hM₀_le_real : (M₀ : ℝ) ≤ (N₀ : ℝ) ^ 2 / (M : ℝ) := le_trans (by exact_mod_cast h2jm_le) hK_le_real
  have hBlock_sub : Block ⊆ oddSqf (2 * M₀) := by
    intro m₀ hm₀
    simp only [Block, Finset.mem_filter, Finset.mem_Ico] at hm₀
    simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_trans hM₀_ge1 hm₀.1.1.1, le_of_lt hm₀.1.1.2⟩, hm₀.2⟩
  have hc_pos : 0 < c_scale := by linarith
  let w₁ : ℕ → ℂ := fun u => a₁ u / ((Real.sqrt (u : ℝ) : ℝ) : ℂ)
  let w₂ : ℕ → ℂ := fun u => a₂ u / ((Real.sqrt (u : ℝ) : ℝ) : ℂ)
  let Φ : ℕ → ℕ → ℕ → ℝ → ℝ := fun e₁ e₂ m₀ t =>
    wSixHatSqErr u_ref ((c_scale * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) *
      ((M : ℝ) / (d : ℝ)) / (N'_r ^ 2)) * Real.exp (-t))
  let B_dyad : ℕ → ℕ → ℝ := fun j₁ j₂ =>
    100000 * min 1 (Real.sqrt 2 * ((d : ℝ) * N'_r) / (Real.sqrt (M₀ : ℝ) * ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (M : ℝ)))
  let B₁ : ℕ → ℝ := fun j₁ =>
    4 * C_IH * ((((2 * M₀) * max 1 (N' / 2 ^ j₁) : ℕ) : ℝ) ^ δ) * (((N' / 2 ^ j₁ : ℕ) : ℝ) + ((2 * M₀ : ℕ) : ℝ) ^ ξ)
  let B₂ : ℕ → ℝ := fun j₂ =>
    4 * C_IH * ((((2 * M₀) * max 1 (N' / 2 ^ j₂) : ℕ) : ℝ) ^ δ) * (((N' / 2 ^ j₂ : ℕ) : ℝ) + ((2 * M₀ : ℕ) : ℝ) ^ ξ)
  have hrew : (∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
        a₁ u₁ * a₂ u₂ * (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
        ∑ m₀ ∈ Block, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
          ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              (wSixHatSqErr u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) *
                ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
      else 0) =
      (((M : ℝ) / (d : ℝ) : ℝ) : ℂ) *
      ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
        w₁ u₁ * w₂ u₂ * ∑ m₀ ∈ Block, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
          ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              (Φ e₁ e₂ m₀ (Real.log ((u₁ : ℝ) / N'_r) + Real.log ((u₂ : ℝ) / N'_r)) : ℂ)
      else 0 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u₁ hu1
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u₂ hu2
    by_cases hcop : Nat.Coprime u₁ u₂
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcop), ite_eq_left_of_eq_true _ _ (eq_true hcop)]
      have hu1_p : (0 : ℝ) < (u₁ : ℝ) := by exact_mod_cast (hS1_pos u₁ hu1).1
      have hu2_p : (0 : ℝ) < (u₂ : ℝ) := by exact_mod_cast (hS2_pos u₂ hu2).1
      have harg_eq : ∀ e₁ e₂ m₀ : ℕ,
          c_scale * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ) =
          (c_scale * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / (N'_r ^ 2)) *
            Real.exp (-(Real.log ((u₁ : ℝ) / N'_r) + Real.log ((u₂ : ℝ) / N'_r))) := fun e₁ e₂ m₀ => by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (div_pos hu1_p hNr_pos),
          Real.exp_log (div_pos hu2_p hNr_pos), Nat.cast_mul]
        push_cast; field_simp [hu1_p.ne', hu2_p.ne', hNr_pos.ne']
      have hsum_congr : (∑ m₀ ∈ Block, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
          ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              (wSixHatSqErr u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) *
                ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)) =
          ∑ m₀ ∈ Block, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
          ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              (Φ e₁ e₂ m₀ (Real.log ((u₁ : ℝ) / N'_r) + Real.log ((u₂ : ℝ) / N'_r)) : ℂ) :=
        Finset.sum_congr rfl (fun m₀ _ => congrArg _ (Finset.sum_congr rfl (fun e₁ _ =>
          Finset.sum_congr rfl (fun e₂ _ => congrArg _ (congrArg (fun r : ℝ => (wSixHatSqErr u_ref r : ℂ)) (harg_eq e₁ e₂ m₀))))))
      rw [hsum_congr]
      have hsqrt_u : Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) = Real.sqrt (u₁ : ℝ) * Real.sqrt (u₂ : ℝ) := by
        rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
      have hu1_sq_ne : ((Real.sqrt (u₁ : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hu1_p).ne'
      have hu2_sq_ne : ((Real.sqrt (u₂ : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hu2_p).ne'
      dsimp only [w₁, w₂]; rw [hsqrt_u]; push_cast; field_simp [hu1_sq_ne, hu2_sq_ne]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcop), ite_eq_right_of_eq_false _ _ (eq_false hcop), mul_zero]
  rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hM_pos.le hd_r.le)]
  have hdiv_bd := divisors_trilinear_C2_dyadic_bound hN'_ge1 hNr_pos hD_nn
    S₁ S₂ hS1 hS2 hS1_rng hS2_rng hD1 hD2 Block hBlock_sub w₁ w₂ Φ
    B_dyad (fun j₁ j₂ => by dsimp only [B_dyad]; positivity)
    B₁ B₂ (fun j₁ => by dsimp only [B₁]; positivity) (fun j₂ => by dsimp only [B₂]; positivity)
    (fun j₁ _ => quadSieveBound_IH_symm hC (by linarith) hIH (by omega : 1 ≤ 2 * M₀))
    (fun j₂ _ => quadSieveBound_IH_symm hC (by linarith) hIH (by omega : 1 ≤ 2 * M₀))
    (fun j₁ _ j₂ _ e₁ he₁ e₂ he₂ m₀ hm₀ => by
      have he1_ge : 2 ^ j₁ ≤ e₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp he₁).1).1
      have he2_ge : 2 ^ j₂ ≤ e₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp he₂).1).1
      have hm_ge : M₀ ≤ m₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm₀).1).1).1
      have hm_os := (Finset.mem_filter.mp hm₀).2
      have hpk_pos : 0 < pairK0 m₀ d := by rcases (pairK0_spec hd_odd hd_sqf hm_os.1 hm_os.2).1 with ⟨t, ht⟩; omega
      have hpk_ge : (M₀ : ℝ) / (d : ℝ) ≤ (pairK0 m₀ d : ℝ) :=
        (div_le_div_of_nonneg_right (by exact_mod_cast hm_ge) hd_r.le).trans (div_le_pairK0 hd_odd hd_sqf hm_os.1 hm_os.2)
      set α : ℝ := c_scale * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / (N'_r ^ 2)
      have hα_pos : 0 < α := by
        have he1p : 0 < e₁ := lt_of_lt_of_le (Nat.one_le_pow j₁ 2 (by norm_num)) he1_ge
        have he2p : 0 < e₂ := lt_of_lt_of_le (Nat.one_le_pow j₂ 2 (by norm_num)) he2_ge
        positivity
      obtain ⟨F', F'', h1, h2, h3, h4⟩ := wSixHat_jac_sq_err_C2_bound u_ref hα_pos
      have hα_ge : (M₀ : ℝ) * (((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) ^ 2) * (M : ℝ) / (2 * ((d : ℝ) * N'_r) ^ 2) ≤ α := by
        have he12_ge : ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) ≤ ((e₁ * e₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul he1_ge he2_ge
        have hprod : (M₀ : ℝ) / (d : ℝ) * (((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) ^ 2) ≤ ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) := by
          rw [Nat.cast_mul (pairK0 m₀ d), Nat.cast_pow (e₁ * e₂) 2]
          exact mul_le_mul hpk_ge (pow_le_pow_left₀ (by positivity) he12_ge 2) (by positivity) (by positivity)
        dsimp only [α]
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul hc_ge hprod (by positivity) (by positivity)) (div_nonneg hM_pos.le hd_r.le)
        exact (le_of_eq (by ring)).trans (div_le_div_of_nonneg_right hmul (sq_nonneg N'_r))
      have hinv_le : (Real.sqrt α)⁻¹ ≤
          Real.sqrt 2 * ((d : ℝ) * N'_r) / (Real.sqrt (M₀ : ℝ) * ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (M : ℝ)) := by
        have hsq : Real.sqrt ((M₀ : ℝ) * (((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) ^ 2) * (M : ℝ) / (2 * ((d : ℝ) * N'_r) ^ 2)) ≤ Real.sqrt α :=
          Real.sqrt_le_sqrt hα_ge
        have hsq_eq : Real.sqrt ((M₀ : ℝ) * (((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) ^ 2) * (M : ℝ) / (2 * ((d : ℝ) * N'_r) ^ 2)) =
            Real.sqrt (M₀ : ℝ) * ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (M : ℝ) / (Real.sqrt 2 * ((d : ℝ) * N'_r)) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
        rw [hsq_eq] at hsq
        exact (inv_anti₀ (by positivity) hsq).trans (le_of_eq (inv_div _ _))
      have hB_le : 100000 * min 1 (Real.sqrt α)⁻¹ ≤ B_dyad j₁ j₂ :=
        mul_le_mul_of_nonneg_left (min_le_min le_rfl hinv_le) (by norm_num)
      refine ⟨F', F'', h1, h2, h3, fun t ht => ?_⟩
      have hb := h4 t ht
      exact ⟨hb.1.trans hB_le, hb.2.1.trans hB_le, hb.2.2.trans hB_le⟩)
  set W₁ : ℝ := Real.sqrt (∑ u₁ ∈ S₁, ‖a₁ u₁‖ ^ 2)
  set W₂ : ℝ := Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2)
  have hW_prod : Real.sqrt (∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2) ≤ W₁ * W₂ / N'_r := by
    have h1 : Real.sqrt (∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2) ≤ W₁ / Real.sqrt N'_r := by
      have hle : (∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2) ≤ (∑ u₁ ∈ S₁, ‖a₁ u₁‖ ^ 2) / N'_r := by
        rw [Finset.sum_div]; refine Finset.sum_le_sum (fun u₁ hu1 => ?_)
        dsimp only [w₁]; rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (Nat.cast_nonneg _)]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hNr_pos (hS1_rng u₁ hu1).1
      exact (Real.sqrt_le_sqrt hle).trans (le_of_eq (Real.sqrt_div (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) _))
    have h2 : Real.sqrt (∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2) ≤ W₂ / Real.sqrt N'_r := by
      have hle : (∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2) ≤ (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2) / N'_r := by
        rw [Finset.sum_div]; refine Finset.sum_le_sum (fun u₂ hu2 => ?_)
        dsimp only [w₂]; rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (Nat.cast_nonneg _)]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hNr_pos (hS2_rng u₂ hu2).1
      exact (Real.sqrt_le_sqrt hle).trans (le_of_eq (Real.sqrt_div (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) _))
    calc _ ≤ (W₁ / Real.sqrt N'_r) * (W₂ / Real.sqrt N'_r) := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      _ = W₁ * W₂ / (Real.sqrt N'_r * Real.sqrt N'_r) := by ring
      _ = W₁ * W₂ / N'_r := by rw [Real.mul_self_sqrt hNr_pos.le]
  have hterm_j12 : ∀ j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∀ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
      ((M : ℝ) / (d : ℝ)) * (B_dyad j₁ j₂ * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ j₁ * B₂ j₂)) / N'_r ≤
        (5 * (10 : ℝ) ^ 7) * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) := fun j₁ _ j₂ _ =>
    m3Err_j12_bound hC hδ_pos hδ_le hξ1 hξ2 hM hN₀ hM_ge hK_le_real hK_le_M hg_pos hd_pos h2jm_le
  have hsum_j12 : ((M : ℝ) / (d : ℝ)) *
      (∑ j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∑ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
        B_dyad j₁ j₂ * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ j₁ * B₂ j₂)) / N'_r ≤
      ((Nat.log 2 N' + 1 : ℝ) ^ 2) * ((5 * (10 : ℝ) ^ 7) * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ)) := by
    rw [Finset.mul_sum, Finset.sum_div]
    calc _ = ∑ j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∑ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
          ((M : ℝ) / (d : ℝ)) * (B_dyad j₁ j₂ * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ j₁ * B₂ j₂)) / N'_r := by
          apply Finset.sum_congr rfl; intro j₁ _; rw [Finset.mul_sum, Finset.sum_div]
      _ ≤ ∑ _j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∑ _j₂ ∈ Finset.range (Nat.log 2 N' + 1),
          ((5 * (10 : ℝ) ^ 7) * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ)) :=
          Finset.sum_le_sum (fun j₁ hj₁ => Finset.sum_le_sum (fun j₂ hj₂ => hterm_j12 j₁ hj₁ j₂ hj₂))
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  calc ((M : ℝ) / (d : ℝ)) * ‖∑ u₁ ∈ S₁, _‖
      ≤ ((M : ℝ) / (d : ℝ)) * (80 * D_max ^ 2 *
          (∑ j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∑ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
            B_dyad j₁ j₂ * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ j₁ * B₂ j₂)) *
          Real.sqrt (∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hdiv_bd (by positivity)
    _ = 80 * D_max ^ 2 * (((M : ℝ) / (d : ℝ)) *
          (∑ j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∑ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
            B_dyad j₁ j₂ * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ j₁ * B₂ j₂))) *
          (Real.sqrt (∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2)) := by ring
    _ ≤ 80 * D_max ^ 2 * (((M : ℝ) / (d : ℝ)) *
          (∑ j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∑ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
            B_dyad j₁ j₂ * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ j₁ * B₂ j₂))) *
          (W₁ * W₂ / N'_r) := by
        have hnn : 0 ≤ 80 * D_max ^ 2 * (((M : ℝ) / (d : ℝ)) *
            (∑ j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∑ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
              B_dyad j₁ j₂ * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ j₁ * B₂ j₂))) :=
          mul_nonneg (by positivity) (mul_nonneg (by positivity)
            (Finset.sum_nonneg (fun j₁ _ => Finset.sum_nonneg (fun j₂ _ => by dsimp only [B_dyad]; positivity))))
        exact mul_le_mul_of_nonneg_left hW_prod hnn
    _ = 80 * D_max ^ 2 * (((M : ℝ) / (d : ℝ)) *
          (∑ j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∑ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
            B_dyad j₁ j₂ * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ j₁ * B₂ j₂)) / N'_r) *
          (W₁ * W₂) := by ring
    _ ≤ 80 * D_max ^ 2 * (((Nat.log 2 N' + 1 : ℝ) ^ 2) * ((5 * (10 : ℝ) ^ 7) * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ))) *
          (W₁ * W₂) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_j12 (by positivity)) (by positivity)
    _ ≤ (10 : ℝ) ^ 10 * C_IH * D_max ^ 2 * ((Nat.log 2 N' + 1 : ℝ) ^ 2) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) * W₁ * W₂ := by
        have hfac : 0 ≤ C_IH * D_max ^ 2 * ((Nat.log 2 N' + 1 : ℝ) ^ 2) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) * W₁ * W₂ := by positivity
        calc 80 * D_max ^ 2 * (((Nat.log 2 N' + 1 : ℝ) ^ 2) * ((5 * (10 : ℝ) ^ 7) * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ))) * (W₁ * W₂)
            = (4 * (10 : ℝ) ^ 9) * (C_IH * D_max ^ 2 * ((Nat.log 2 N' + 1 : ℝ) ^ 2) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) * W₁ * W₂) := by ring
          _ ≤ (10 : ℝ) ^ 10 * (C_IH * D_max ^ 2 * ((Nat.log 2 N' + 1 : ℝ) ^ 2) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) * W₁ * W₂) :=
              mul_le_mul_of_nonneg_right (by norm_num) hfac
          _ = _ := by ring

/-- **Slice Bound 2 (`M₃` remainder, `m₀ ≤ K`)**:
for fixed `g < N₀`, `d ∣ g`, mod-4 slices `S₁, S₂` of `[N₀/g, 2 N₀/g]`, and scale `c_scale ≥ 1/2`. -/
theorem M3Err_slice_bound {C_IH δ ξ c_scale D_max : ℝ}
    {M N₀ g d K u_ref : ℕ}
    (hC : 0 < C_IH) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hξ1 : 1 < ξ) (hξ2 : ξ ≤ 2) (hc_ge : 1 / 2 ≤ c_scale) (hD_nn : 0 ≤ D_max)
    (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀) (hM_ge : (N₀ : ℝ) ^ (2 - 1 / ξ) ≤ (M : ℝ))
    (hK_le_real : (K : ℝ) ≤ (N₀ : ℝ) ^ 2 / (M : ℝ)) (hK_le_M : K ≤ M)
    (hg_pos : 0 < g) (_hg_lt : g < N₀)
    (hd_odd : Odd d) (hd_sqf : Squarefree d) (hd_dvd : d ∣ g)
    (hIH : ∀ X Y : ℕ, 1 ≤ X → 1 ≤ Y →
      QuadSieveBound X Y (C_IH * ((X * Y : ℝ) ^ δ) * ((X : ℝ) + (Y : ℝ) ^ ξ)))
    (S₁ S₂ : Finset ℕ) (hS1 : S₁ ⊆ oddSqf (2 * N₀ / g)) (hS2 : S₂ ⊆ oddSqf (2 * N₀ / g))
    (hS1_rng : ∀ u ∈ S₁, (N₀ : ℝ) / (g : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * ((N₀ : ℝ) / (g : ℝ)))
    (hS2_rng : ∀ u ∈ S₂, (N₀ : ℝ) / (g : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * ((N₀ : ℝ) / (g : ℝ)))
    (hD1 : ∀ u ∈ S₁, (u.divisors.card : ℝ) ≤ D_max)
    (hD2 : ∀ u ∈ S₂, (u.divisors.card : ℝ) ≤ D_max)
    (a₁ a₂ : ℕ → ℂ) :
    ‖∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
        a₁ u₁ * a₂ u₂ * (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
        ∑ m₀ ∈ oddSqf K, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
          ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              (wSixHatSqErr u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) *
                ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
      else 0‖ ≤
      (10 : ℝ) ^ 10 * C_IH * D_max ^ 2 * ((Nat.log 2 (max 1 (2 * N₀ / g)) + 1 : ℝ) ^ 2) *
        ((Nat.log 2 (max 1 K) + 1 : ℝ)) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
        Real.sqrt (∑ u₁ ∈ S₁, ‖a₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2) := by
  set N' : ℕ := 2 * N₀ / g
  by_cases hN'0 : N' = 0
  · have hS1_emp : S₁ = ∅ := by
      ext u; simp only [Finset.notMem_empty, iff_false]; intro hu
      have hm := hS1 hu; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm; omega
    simp only [hS1_emp, Finset.sum_empty, norm_zero]; positivity
  by_cases hK0 : K = 0
  · subst hK0
    have hemp : oddSqf 0 = ∅ := by
      ext n; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp only [hemp, Finset.sum_empty, mul_zero, ite_self, Finset.sum_const_zero, norm_zero]; positivity
  have hN'_ge1 : 1 ≤ N' := Nat.pos_of_ne_zero hN'0
  have hK_ge1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
  rw [max_eq_right hN'_ge1, max_eq_right hK_ge1]
  have hsplit_K : (∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
        a₁ u₁ * a₂ u₂ * (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
        ∑ m₀ ∈ oddSqf K, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
          ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              (wSixHatSqErr u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) *
                ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
      else 0) =
      ∑ j_m ∈ Finset.range (Nat.log 2 K + 1),
        ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
          a₁ u₁ * a₂ u₂ * (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑ m₀ ∈ ((Finset.Ico (2 ^ j_m) (2 * 2 ^ j_m)).filter (· ≤ K)).filter (fun m₀ => Odd m₀ ∧ Squarefree m₀),
            (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
              ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
                (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                  (wSixHatSqErr u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) *
                    ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
        else 0 := by
    have hinner : ∀ u₁ u₂ : ℕ,
        (if Nat.Coprime u₁ u₂ then
          a₁ u₁ * a₂ u₂ * (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑ m₀ ∈ oddSqf K, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
            ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
              (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                (wSixHatSqErr u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) *
                  ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
        else 0) =
        ∑ j_m ∈ Finset.range (Nat.log 2 K + 1),
          if Nat.Coprime u₁ u₂ then
            a₁ u₁ * a₂ u₂ * (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑ m₀ ∈ ((Finset.Ico (2 ^ j_m) (2 * 2 ^ j_m)).filter (· ≤ K)).filter (fun m₀ => Odd m₀ ∧ Squarefree m₀),
              (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
                ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
                  (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                    (wSixHatSqErr u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) *
                      ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
          else 0 := fun u₁ u₂ => by
      by_cases hcop : Nat.Coprime u₁ u₂
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcop)]
        simp_rw [ite_eq_left_of_eq_true _ _ (eq_true hcop)]
        rw [← Finset.mul_sum]; refine congrArg _ ?_
        unfold oddSqf; rw [Finset.sum_filter, dyadic_Icc_partition hK_ge1]
        apply Finset.sum_congr rfl; intro j_m _; symm; rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun _ _ => by congr 1
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcop)]
        simp_rw [ite_eq_right_of_eq_false _ _ (eq_false hcop), Finset.sum_const_zero]
    calc _ = ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, ∑ j_m ∈ Finset.range (Nat.log 2 K + 1), _ :=
          Finset.sum_congr rfl (fun u₁ _ => Finset.sum_congr rfl (fun u₂ _ => hinner u₁ u₂))
      _ = ∑ u₁ ∈ S₁, ∑ j_m ∈ Finset.range (Nat.log 2 K + 1), ∑ u₂ ∈ S₂, _ :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  rw [hsplit_K]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j_m ∈ Finset.range (Nat.log 2 K + 1), ‖∑ u₁ ∈ S₁, _‖
      ≤ ∑ _j_m ∈ Finset.range (Nat.log 2 K + 1),
          ((10 : ℝ) ^ 10 * C_IH * D_max ^ 2 * ((Nat.log 2 N' + 1 : ℝ) ^ 2) *
            (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
            Real.sqrt (∑ u₁ ∈ S₁, ‖a₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2)) := by
        refine Finset.sum_le_sum (fun j_m hj_m => ?_)
        have h2jm : 2 ^ j_m ≤ K :=
          (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_m))).trans
            (Nat.pow_log_le_self 2 hK0)
        exact m3Err_block_bound (u_ref := u_ref) (j_m := j_m)
          hC hδ_pos hδ_le hξ1 hξ2 hc_ge hD_nn hM hN₀ hM_ge hK_le_real hK_le_M
          hg_pos hN'_ge1 h2jm hd_odd hd_sqf hd_dvd hIH S₁ S₂ hS1 hS2 hS1_rng hS2_rng hD1 hD2 a₁ a₂
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-! ## Section 3: `M₄` remainder slice bound (`m₀ ≤ K`) -/

/-- Helper: single dyadic `m₀`-block bound inside `M4Err_slice_bound`. -/
private lemma m4Err_block_bound {C_IH δ ξ D_max : ℝ}
    {M N₀ g e₀ K j_m : ℕ}
    (hC : 0 < C_IH) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hξ1 : 1 < ξ) (hξ2 : ξ ≤ 2) (hD_nn : 0 ≤ D_max)
    (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀) (hM_ge : (N₀ : ℝ) ^ (2 - 1 / ξ) ≤ (M : ℝ))
    (hK_le_real : (K : ℝ) ≤ (N₀ : ℝ) ^ 2 / (M : ℝ)) (hK_le_M : K ≤ M)
    (hg_pos : 0 < g) (he₀_pos : 1 ≤ e₀) (hN'_ge1 : 1 ≤ 2 * N₀ / g) (h2jm_le : 2 ^ j_m ≤ K)
    (hIH : ∀ X Y : ℕ, 1 ≤ X → 1 ≤ Y →
      QuadSieveBound X Y (C_IH * ((X * Y : ℝ) ^ δ) * ((X : ℝ) + (Y : ℝ) ^ ξ)))
    (S₁ S₂ : Finset ℕ) (hS1 : S₁ ⊆ oddSqf (2 * N₀ / g)) (hS2 : S₂ ⊆ oddSqf (2 * N₀ / g))
    (hS1_rng : ∀ u ∈ S₁, (N₀ : ℝ) / (g : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * ((N₀ : ℝ) / (g : ℝ)))
    (hS2_rng : ∀ u ∈ S₂, (N₀ : ℝ) / (g : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * ((N₀ : ℝ) / (g : ℝ)))
    (hD1 : ∀ u ∈ S₁, (u.divisors.card : ℝ) ≤ D_max)
    (hD2 : ∀ u ∈ S₂, (u.divisors.card : ℝ) ≤ D_max)
    (a₁ a₂ : ℕ → ℂ) :
    let Block := ((Finset.Ico (2 ^ j_m) (2 * 2 ^ j_m)).filter (· ≤ K)).filter (fun m₀ => (Odd m₀ ∧ Squarefree m₀) ∧ Nat.Coprime m₀ g)
    ‖∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
        a₁ u₁ * a₂ u₂ * ∑ m₀ ∈ Block, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
          ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              (wSixOddSqErr (((m₀ * (e₀ * e₁ * e₂) ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ)
      else 0‖ ≤
      (10 : ℝ) ^ 7 * C_IH * D_max ^ 2 * ((Nat.log 2 (2 * N₀ / g) + 1 : ℝ) ^ 2) *
        (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
        Real.sqrt (∑ u₁ ∈ S₁, ‖a₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2) := by
  intro Block
  set N' : ℕ := 2 * N₀ / g
  set N'_r : ℝ := (N₀ : ℝ) / (g : ℝ)
  set M₀ : ℕ := 2 ^ j_m
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN₀_ge1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀
  have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have he0_ge1 : (1 : ℝ) ≤ (e₀ : ℝ) := by exact_mod_cast he₀_pos
  have hNr_pos : 0 < N'_r := div_pos hN₀_pos hg_r
  have hNr_le_N₀ : N'_r ≤ (N₀ : ℝ) := div_le_self hN₀_pos.le (by exact_mod_cast hg_pos)
  have hN'_le_2Nr : (N' : ℝ) ≤ 2 * N'_r := by
    dsimp only [N', N'_r]; rw [← mul_div_assoc, le_div_iff₀ hg_r]
    exact_mod_cast Nat.div_mul_le_self (2 * N₀) g
  have hM₀_ge1 : 1 ≤ M₀ := Nat.one_le_pow j_m 2 (by norm_num)
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_ge1
  have hM₀_le_real : (M₀ : ℝ) ≤ (N₀ : ℝ) ^ 2 / (M : ℝ) := le_trans (by exact_mod_cast h2jm_le) hK_le_real
  have hBlock_sub : Block ⊆ oddSqf (2 * M₀) := by
    intro m₀ hm₀
    simp only [Block, Finset.mem_filter, Finset.mem_Ico] at hm₀
    simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_trans hM₀_ge1 hm₀.1.1.1, le_of_lt hm₀.1.1.2⟩, hm₀.2.1⟩
  let Φ : ℕ → ℕ → ℕ → ℝ → ℝ := fun e₁ e₂ m₀ _ =>
    wSixOddSqErr (((m₀ * (e₀ * e₁ * e₂) ^ 2 : ℕ) : ℝ) / (M : ℝ))
  let B_dyad : ℕ → ℕ → ℝ := fun j₁ j₂ =>
    16 * min 1 (Real.sqrt (M : ℝ) / (Real.sqrt (M₀ : ℝ) * (e₀ : ℝ) * ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ)))
  let B₁ : ℕ → ℝ := fun j₁ =>
    4 * C_IH * ((((2 * M₀) * max 1 (N' / 2 ^ j₁) : ℕ) : ℝ) ^ δ) * (((N' / 2 ^ j₁ : ℕ) : ℝ) + ((2 * M₀ : ℕ) : ℝ) ^ ξ)
  let B₂ : ℕ → ℝ := fun j₂ =>
    4 * C_IH * ((((2 * M₀) * max 1 (N' / 2 ^ j₂) : ℕ) : ℝ) ^ δ) * (((N' / 2 ^ j₂ : ℕ) : ℝ) + ((2 * M₀ : ℕ) : ℝ) ^ ξ)
  have hdiv_bd := divisors_trilinear_C2_dyadic_bound hN'_ge1 hNr_pos hD_nn
    S₁ S₂ hS1 hS2 hS1_rng hS2_rng hD1 hD2 Block hBlock_sub a₁ a₂ Φ
    B_dyad (fun j₁ j₂ => by dsimp only [B_dyad]; positivity)
    B₁ B₂ (fun j₁ => by dsimp only [B₁]; positivity) (fun j₂ => by dsimp only [B₂]; positivity)
    (fun j₁ _ => quadSieveBound_IH_symm hC (by linarith) hIH (by omega : 1 ≤ 2 * M₀))
    (fun j₂ _ => quadSieveBound_IH_symm hC (by linarith) hIH (by omega : 1 ≤ 2 * M₀))
    (fun j₁ _ j₂ _ e₁ he₁ e₂ he₂ m₀ hm₀ => by
      have he1_ge : 2 ^ j₁ ≤ e₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp he₁).1).1
      have he2_ge : 2 ^ j₂ ≤ e₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp he₂).1).1
      have hm_ge : M₀ ≤ m₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm₀).1).1).1
      set β : ℝ := ((m₀ * (e₀ * e₁ * e₂) ^ 2 : ℕ) : ℝ) / (M : ℝ)
      have hβ_pos : 0 < β := by
        have he1p : 0 < e₁ := lt_of_lt_of_le (Nat.one_le_pow j₁ 2 (by norm_num)) he1_ge
        have he2p : 0 < e₂ := lt_of_lt_of_le (Nat.one_le_pow j₂ 2 (by norm_num)) he2_ge
        have hmp : 0 < m₀ := lt_of_lt_of_le hM₀_ge1 hm_ge
        positivity
      have hβ_ge : (M₀ : ℝ) * ((e₀ : ℝ) * ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ)) ^ 2 / (M : ℝ) ≤ β := by
        dsimp only [β]
        have he12 : ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) ≤ ((e₁ * e₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul he1_ge he2_ge
        have hsq : ((e₀ : ℝ) * ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ)) ^ 2 ≤ ((e₀ * e₁ * e₂ : ℕ) : ℝ) ^ 2 := by
          rw [show ((e₀ * e₁ * e₂ : ℕ) : ℝ) = (e₀ : ℝ) * ((e₁ * e₂ : ℕ) : ℝ) by push_cast; ring]
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left he12 (by positivity)) 2
        refine div_le_div_of_nonneg_right ?_ hM_pos.le
        rw [Nat.cast_mul m₀, Nat.cast_pow (e₀ * e₁ * e₂) 2]
        exact mul_le_mul (by exact_mod_cast hm_ge) hsq (by positivity) (by positivity)
      have hinv_le : (Real.sqrt β)⁻¹ ≤
          Real.sqrt (M : ℝ) / (Real.sqrt (M₀ : ℝ) * (e₀ : ℝ) * ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ)) := by
        have hsq := Real.sqrt_le_sqrt hβ_ge
        have hsq_eq : Real.sqrt ((M₀ : ℝ) * ((e₀ : ℝ) * ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ)) ^ 2 / (M : ℝ)) =
            Real.sqrt (M₀ : ℝ) * (e₀ : ℝ) * ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) / Real.sqrt (M : ℝ) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul hM₀_pos.le, Real.sqrt_sq (by positivity)]; ring
        rw [hsq_eq] at hsq
        exact (inv_anti₀ (by positivity) hsq).trans (le_of_eq (inv_div _ _))
      have herr : |wSixOddSqErr β| ≤ B_dyad j₁ j₂ := by
        unfold wSixOddSqErr
        exact (wSix_odd_sq_err_bound hβ_pos).trans (mul_le_mul_of_nonneg_left (min_le_min le_rfl hinv_le) (by norm_num))
      refine ⟨fun _ => 0, fun _ => 0, fun t _ => hasDerivAt_const t _, fun t _ => hasDerivAt_const t 0,
        continuousOn_const, fun t _ => ⟨herr, by simp; dsimp only [B_dyad]; positivity, by simp; dsimp only [B_dyad]; positivity⟩⟩)
  have hHB := heath_brown_rpow_bounds hξ1 hξ2 hN₀_ge1 hM_ge
  have hHB_m := hHB.2.1 (M₀ : ℝ) hM₀_pos hM₀_le_real
  have hterm_j12 : ∀ j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∀ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
      B_dyad j₁ j₂ * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ j₁ * B₂ j₂) ≤
        (10 : ℝ) ^ 5 * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) := by
    intro j₁ _ j₂ _
    set A_r : ℝ := ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ)
    have hA_ge1 : (1 : ℝ) ≤ A_r := by
      dsimp only [A_r]
      exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Nat.one_le_pow j₁ 2 (by norm_num)) (Nat.one_le_pow j₂ 2 (by norm_num)))
    have hE1_ge1 : (1 : ℝ) ≤ ((2 ^ j₁ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow j₁ 2 (by norm_num)
    have hE2_ge1 : (1 : ℝ) ≤ ((2 ^ j₂ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow j₂ 2 (by norm_num)
    have hdel_le : ∀ k : ℕ, (((2 * M₀ * max 1 (N' / 2 ^ k) : ℕ) : ℝ) ^ δ) ≤ 4 * (((M * N₀ : ℕ) : ℝ) ^ δ) := fun k => by
      have hmax_le : max 1 (N' / 2 ^ k) ≤ 2 * N₀ :=
        max_le (by omega) ((Nat.div_le_self N' (2 ^ k)).trans (Nat.div_le_self (2 * N₀) g))
      have hprod_le : ((2 * M₀ * max 1 (N' / 2 ^ k) : ℕ) : ℝ) ≤ 4 * ((M * N₀ : ℕ) : ℝ) := by
        have hnat : 2 * M₀ * max 1 (N' / 2 ^ k) ≤ 2 * M * (2 * N₀) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 (h2jm_le.trans hK_le_M)) hmax_le
        exact (by exact_mod_cast hnat : ((2 * M₀ * max 1 (N' / 2 ^ k) : ℕ) : ℝ) ≤ ((2 * M * (2 * N₀) : ℕ) : ℝ)).trans
          (le_of_eq (by push_cast; ring))
      calc (((2 * M₀ * max 1 (N' / 2 ^ k) : ℕ) : ℝ) ^ δ)
          ≤ (4 * ((M * N₀ : ℕ) : ℝ)) ^ δ := Real.rpow_le_rpow (by positivity) hprod_le hδ_pos.le
        _ = (4 : ℝ) ^ δ * (((M * N₀ : ℕ) : ℝ) ^ δ) := Real.mul_rpow (by positivity) (by positivity)
        _ ≤ 4 * (((M * N₀ : ℕ) : ℝ) ^ δ) :=
            mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : δ ≤ 1)).trans (le_of_eq (Real.rpow_one 4))) (by positivity)
    have hNk_le : ∀ k : ℕ, ((N' / 2 ^ k : ℕ) : ℝ) ≤ 2 * N'_r / ((2 ^ k : ℕ) : ℝ) := fun k => by
      rw [le_div_iff₀ (by positivity)]
      exact (by exact_mod_cast Nat.div_mul_le_self N' (2 ^ k) : ((N' / 2 ^ k : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤ (N' : ℝ)).trans hN'_le_2Nr
    have h2M0_xi : ((2 * M₀ : ℕ) : ℝ) ^ ξ ≤ 4 * (M₀ : ℝ) ^ ξ := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow two_pos.le hM₀_pos.le]
      exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hξ2).trans (by norm_num)) (by positivity)
    set P : ℝ := 16 * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ)
    have hB12_le : Real.sqrt (B₁ j₁ * B₂ j₂) ≤
        P * (2 * N'_r / Real.sqrt A_r + 8 * Real.sqrt (N₀ : ℝ) * (M₀ : ℝ) ^ (ξ / 2) + 4 * (M₀ : ℝ) ^ ξ) := by
      have hB1_le : B₁ j₁ ≤ P * (2 * N'_r / ((2 ^ j₁ : ℕ) : ℝ) + 4 * (M₀ : ℝ) ^ ξ) := by
        dsimp only [B₁, P]
        have hpre : 4 * C_IH * (((2 * M₀ * max 1 (N' / 2 ^ j₁) : ℕ) : ℝ) ^ δ) ≤ P :=
          (mul_le_mul_of_nonneg_left (hdel_le j₁) (by positivity)).trans (le_of_eq (by dsimp only [P]; ring))
        exact mul_le_mul hpre (add_le_add (hNk_le j₁) h2M0_xi) (by positivity) (by positivity)
      have hB2_le : B₂ j₂ ≤ P * (2 * N'_r / ((2 ^ j₂ : ℕ) : ℝ) + 4 * (M₀ : ℝ) ^ ξ) := by
        dsimp only [B₂, P]
        have hpre : 4 * C_IH * (((2 * M₀ * max 1 (N' / 2 ^ j₂) : ℕ) : ℝ) ^ δ) ≤ P :=
          (mul_le_mul_of_nonneg_left (hdel_le j₂) (by positivity)).trans (le_of_eq (by dsimp only [P]; ring))
        exact mul_le_mul hpre (add_le_add (hNk_le j₂) h2M0_xi) (by positivity) (by positivity)
      have hsq4 := sqrt_prod_four_terms (by positivity : (0 : ℝ) ≤ 2 * N'_r / ((2 ^ j₁ : ℕ) : ℝ))
        (by positivity : (0 : ℝ) ≤ 2 * N'_r / ((2 ^ j₂ : ℕ) : ℝ)) (by positivity : (0 : ℝ) ≤ 4 * (M₀ : ℝ) ^ ξ)
      have ht1 : Real.sqrt ((2 * N'_r / ((2 ^ j₁ : ℕ) : ℝ)) * (2 * N'_r / ((2 ^ j₂ : ℕ) : ℝ))) = 2 * N'_r / Real.sqrt A_r := by
        rw [show (2 * N'_r / ((2 ^ j₁ : ℕ) : ℝ)) * (2 * N'_r / ((2 ^ j₂ : ℕ) : ℝ)) = (2 * N'_r) ^ 2 / A_r by
          dsimp only [A_r]; push_cast; ring, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have ht23 : ∀ k : ℕ, (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) →
          Real.sqrt (2 * N'_r / ((2 ^ k : ℕ) : ℝ)) * Real.sqrt (4 * (M₀ : ℝ) ^ ξ) ≤ 4 * Real.sqrt (N₀ : ℝ) * (M₀ : ℝ) ^ (ξ / 2) := by
        intro k hk
        have ha : Real.sqrt (2 * N'_r / ((2 ^ k : ℕ) : ℝ)) ≤ 2 * Real.sqrt (N₀ : ℝ) := by
          have h1 : 2 * N'_r / ((2 ^ k : ℕ) : ℝ) ≤ 4 * (N₀ : ℝ) := (div_le_self (by positivity) hk).trans (by linarith)
          exact (Real.sqrt_le_sqrt h1).trans (le_of_eq (by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]))
        have hb : Real.sqrt (4 * (M₀ : ℝ) ^ ξ) = 2 * (M₀ : ℝ) ^ (ξ / 2) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num, Real.sqrt_eq_rpow,
            ← Real.rpow_mul hM₀_pos.le, show ξ * (1 / 2 : ℝ) = ξ / 2 by ring]
        rw [hb]; nlinarith [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 2 * (M₀ : ℝ) ^ (ξ / 2))]
      calc Real.sqrt (B₁ j₁ * B₂ j₂)
          ≤ Real.sqrt ((P * (2 * N'_r / ((2 ^ j₁ : ℕ) : ℝ) + 4 * (M₀ : ℝ) ^ ξ)) *
              (P * (2 * N'_r / ((2 ^ j₂ : ℕ) : ℝ) + 4 * (M₀ : ℝ) ^ ξ))) :=
            Real.sqrt_le_sqrt (mul_le_mul hB1_le hB2_le (by dsimp only [B₂]; positivity) (by positivity))
        _ = P * Real.sqrt ((2 * N'_r / ((2 ^ j₁ : ℕ) : ℝ) + 4 * (M₀ : ℝ) ^ ξ) *
              (2 * N'_r / ((2 ^ j₂ : ℕ) : ℝ) + 4 * (M₀ : ℝ) ^ ξ)) := by
            rw [show (P * (2 * N'_r / ((2 ^ j₁ : ℕ) : ℝ) + 4 * (M₀ : ℝ) ^ ξ)) *
                (P * (2 * N'_r / ((2 ^ j₂ : ℕ) : ℝ) + 4 * (M₀ : ℝ) ^ ξ)) =
                P ^ 2 * ((2 * N'_r / ((2 ^ j₁ : ℕ) : ℝ) + 4 * (M₀ : ℝ) ^ ξ) *
                  (2 * N'_r / ((2 ^ j₂ : ℕ) : ℝ) + 4 * (M₀ : ℝ) ^ ξ)) by ring,
              Real.sqrt_mul (sq_nonneg P), Real.sqrt_sq (by positivity)]
        _ ≤ P * (2 * N'_r / Real.sqrt A_r + 8 * Real.sqrt (N₀ : ℝ) * (M₀ : ℝ) ^ (ξ / 2) + 4 * (M₀ : ℝ) ^ ξ) :=
            mul_le_mul_of_nonneg_left (hsq4.trans (by linarith [ht1, ht23 j₁ hE1_ge1, ht23 j₂ hE2_ge1])) (by positivity)
    set mVal : ℝ := min 1 (Real.sqrt (M : ℝ) / (Real.sqrt (M₀ : ℝ) * (e₀ : ℝ) * A_r))
    have hm_le1 : mVal ≤ 1 := min_le_left _ _
    have hm_le2 : mVal ≤ Real.sqrt (M : ℝ) / (Real.sqrt (M₀ : ℝ) * (e₀ : ℝ) * A_r) := min_le_right _ _
    have hA_sq_ge1 : (1 : ℝ) ≤ Real.sqrt A_r := Real.one_le_sqrt.mpr hA_ge1
    have hT1 : mVal * Real.sqrt A_r * (2 * N'_r / Real.sqrt A_r) ≤ 2 * (M : ℝ) := by
      have heq : mVal * Real.sqrt A_r * (2 * N'_r / Real.sqrt A_r) = 2 * N'_r * mVal := by
        field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < A_r)).ne']
      rw [heq]
      calc 2 * N'_r * mVal ≤ 2 * N'_r * 1 := mul_le_mul_of_nonneg_left hm_le1 (by positivity)
        _ = 2 * N'_r := mul_one _
        _ ≤ 2 * (M : ℝ) := by linarith [hNr_le_N₀, hHB.1]
    have hAsq_div : Real.sqrt A_r / A_r = 1 / Real.sqrt A_r := by
      rw [div_eq_div_iff (by positivity) (Real.sqrt_pos.mpr (by positivity : 0 < A_r)).ne',
        Real.mul_self_sqrt (by positivity), one_mul]
    have hT23 : mVal * Real.sqrt A_r * (8 * Real.sqrt (N₀ : ℝ) * (M₀ : ℝ) ^ (ξ / 2)) ≤ 8 * (M : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hm_le2 (by positivity : 0 ≤ Real.sqrt A_r * (8 * Real.sqrt (N₀ : ℝ) * (M₀ : ℝ) ^ (ξ / 2)))
      have heq : (Real.sqrt (M : ℝ) / (Real.sqrt (M₀ : ℝ) * (e₀ : ℝ) * A_r)) *
          (Real.sqrt A_r * (8 * Real.sqrt (N₀ : ℝ) * (M₀ : ℝ) ^ (ξ / 2))) =
          8 * (Real.sqrt (M : ℝ) * (M₀ : ℝ) ^ ((ξ - 1) / 2) * Real.sqrt (N₀ : ℝ)) / ((e₀ : ℝ) * Real.sqrt A_r) := by
        have hM0_pow : (M₀ : ℝ) ^ (ξ / 2) / Real.sqrt (M₀ : ℝ) = (M₀ : ℝ) ^ ((ξ - 1) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hM₀_pos, show ξ / 2 - 1 / 2 = (ξ - 1) / 2 by ring]
        calc _ = 8 * Real.sqrt (M : ℝ) * ((M₀ : ℝ) ^ (ξ / 2) / Real.sqrt (M₀ : ℝ)) * Real.sqrt (N₀ : ℝ) *
              (Real.sqrt A_r / A_r) / (e₀ : ℝ) := by ring
          _ = 8 * Real.sqrt (M : ℝ) * (M₀ : ℝ) ^ ((ξ - 1) / 2) * Real.sqrt (N₀ : ℝ) * (1 / Real.sqrt A_r) / (e₀ : ℝ) := by
              rw [hM0_pow, hAsq_div]
          _ = _ := by ring
      calc _ = mVal * (Real.sqrt A_r * (8 * Real.sqrt (N₀ : ℝ) * (M₀ : ℝ) ^ (ξ / 2))) := by ring
        _ ≤ 8 * (Real.sqrt (M : ℝ) * (M₀ : ℝ) ^ ((ξ - 1) / 2) * Real.sqrt (N₀ : ℝ)) / ((e₀ : ℝ) * Real.sqrt A_r) := h1.trans (le_of_eq heq)
        _ ≤ 8 * (Real.sqrt (M : ℝ) * (M₀ : ℝ) ^ ((ξ - 1) / 2) * Real.sqrt (N₀ : ℝ)) :=
            div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le he0_ge1 hA_sq_ge1)
        _ ≤ 8 * (M : ℝ) := mul_le_mul_of_nonneg_left hHB_m.2 (by norm_num)
    have hT4 : mVal * Real.sqrt A_r * (4 * (M₀ : ℝ) ^ ξ) ≤ 4 * (M : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hm_le2 (by positivity : 0 ≤ Real.sqrt A_r * (4 * (M₀ : ℝ) ^ ξ))
      have heq : (Real.sqrt (M : ℝ) / (Real.sqrt (M₀ : ℝ) * (e₀ : ℝ) * A_r)) * (Real.sqrt A_r * (4 * (M₀ : ℝ) ^ ξ)) =
          4 * (Real.sqrt (M : ℝ) * (M₀ : ℝ) ^ (ξ - 1 / 2)) / ((e₀ : ℝ) * Real.sqrt A_r) := by
        have hM0_pow : (M₀ : ℝ) ^ ξ / Real.sqrt (M₀ : ℝ) = (M₀ : ℝ) ^ (ξ - 1 / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hM₀_pos]
        calc _ = 4 * Real.sqrt (M : ℝ) * ((M₀ : ℝ) ^ ξ / Real.sqrt (M₀ : ℝ)) * (Real.sqrt A_r / A_r) / (e₀ : ℝ) := by ring
          _ = 4 * Real.sqrt (M : ℝ) * (M₀ : ℝ) ^ (ξ - 1 / 2) * (1 / Real.sqrt A_r) / (e₀ : ℝ) := by
              rw [hM0_pow, hAsq_div]
          _ = _ := by ring
      calc _ = mVal * (Real.sqrt A_r * (4 * (M₀ : ℝ) ^ ξ)) := by ring
        _ ≤ 4 * (Real.sqrt (M : ℝ) * (M₀ : ℝ) ^ (ξ - 1 / 2)) / ((e₀ : ℝ) * Real.sqrt A_r) := h1.trans (le_of_eq heq)
        _ ≤ 4 * (Real.sqrt (M : ℝ) * (M₀ : ℝ) ^ (ξ - 1 / 2)) :=
            div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le he0_ge1 hA_sq_ge1)
        _ ≤ 4 * (M : ℝ) := mul_le_mul_of_nonneg_left hHB_m.1 (by norm_num)
    calc B_dyad j₁ j₂ * Real.sqrt A_r * Real.sqrt (B₁ j₁ * B₂ j₂)
        ≤ B_dyad j₁ j₂ * Real.sqrt A_r *
            (P * (2 * N'_r / Real.sqrt A_r + 8 * Real.sqrt (N₀ : ℝ) * (M₀ : ℝ) ^ (ξ / 2) + 4 * (M₀ : ℝ) ^ ξ)) :=
          mul_le_mul_of_nonneg_left hB12_le (by dsimp only [B_dyad]; positivity)
      _ = 16 * P * (mVal * Real.sqrt A_r * (2 * N'_r / Real.sqrt A_r) +
            mVal * Real.sqrt A_r * (8 * Real.sqrt (N₀ : ℝ) * (M₀ : ℝ) ^ (ξ / 2)) +
            mVal * Real.sqrt A_r * (4 * (M₀ : ℝ) ^ ξ)) := by
          have hBd : B_dyad j₁ j₂ = 16 * mVal := rfl
          rw [hBd]; ring
      _ ≤ 16 * P * (2 * (M : ℝ) + 8 * (M : ℝ) + 4 * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add hT1 hT23) hT4) (by positivity)
      _ = 3584 * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) := by dsimp only [P]; ring
      _ ≤ (10 : ℝ) ^ 5 * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) := by
          have hfac : 0 ≤ C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) := by positivity
          calc 3584 * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ)
              = 3584 * (C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ)) := by ring
            _ ≤ (10 : ℝ) ^ 5 * (C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ)) :=
                mul_le_mul_of_nonneg_right (by norm_num) hfac
            _ = _ := by ring
  refine hdiv_bd.trans ?_
  have hsum_j12 : (∑ j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∑ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
      B_dyad j₁ j₂ * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ j₁ * B₂ j₂)) ≤
      ((Nat.log 2 N' + 1 : ℝ) ^ 2) * ((10 : ℝ) ^ 5 * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ)) := by
    calc _ ≤ ∑ _j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∑ _j₂ ∈ Finset.range (Nat.log 2 N' + 1),
          ((10 : ℝ) ^ 5 * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ)) :=
          Finset.sum_le_sum (fun j₁ hj₁ => Finset.sum_le_sum (fun j₂ hj₂ => hterm_j12 j₁ hj₁ j₂ hj₂))
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  calc 80 * D_max ^ 2 * (∑ j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∑ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
        B_dyad j₁ j₂ * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ j₁ * B₂ j₂)) *
        Real.sqrt (∑ u₁ ∈ S₁, ‖a₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2)
      ≤ 80 * D_max ^ 2 * (((Nat.log 2 N' + 1 : ℝ) ^ 2) * ((10 : ℝ) ^ 5 * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ))) *
          Real.sqrt (∑ u₁ ∈ S₁, ‖a₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_j12 (by positivity)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ ≤ (10 : ℝ) ^ 7 * C_IH * D_max ^ 2 * ((Nat.log 2 N' + 1 : ℝ) ^ 2) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
          Real.sqrt (∑ u₁ ∈ S₁, ‖a₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2) := by
        have hfac : 0 ≤ C_IH * D_max ^ 2 * ((Nat.log 2 N' + 1 : ℝ) ^ 2) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
            Real.sqrt (∑ u₁ ∈ S₁, ‖a₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2) := by positivity
        calc 80 * D_max ^ 2 * (((Nat.log 2 N' + 1 : ℝ) ^ 2) * ((10 : ℝ) ^ 5 * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ))) *
              Real.sqrt (∑ u₁ ∈ S₁, ‖a₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2)
            = (8 * (10 : ℝ) ^ 6) * (C_IH * D_max ^ 2 * ((Nat.log 2 N' + 1 : ℝ) ^ 2) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
                Real.sqrt (∑ u₁ ∈ S₁, ‖a₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2)) := by ring
          _ ≤ (10 : ℝ) ^ 7 * (C_IH * D_max ^ 2 * ((Nat.log 2 N' + 1 : ℝ) ^ 2) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
                Real.sqrt (∑ u₁ ∈ S₁, ‖a₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2)) :=
              mul_le_mul_of_nonneg_right (by norm_num) hfac
          _ = _ := by ring

/-- **Slice Bound 3 (`M₄` remainder, `m₀ ≤ K`)**:
for fixed `g < N₀`, `e₀ ∣ g`, and slices `S₁, S₂` of `[N₀/g, 2 N₀/g]`. -/
theorem M4Err_slice_bound {C_IH δ ξ D_max : ℝ}
    {M N₀ g e₀ K : ℕ}
    (hC : 0 < C_IH) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hξ1 : 1 < ξ) (hξ2 : ξ ≤ 2) (hD_nn : 0 ≤ D_max)
    (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀) (hM_ge : (N₀ : ℝ) ^ (2 - 1 / ξ) ≤ (M : ℝ))
    (hK_le_real : (K : ℝ) ≤ (N₀ : ℝ) ^ 2 / (M : ℝ)) (hK_le_M : K ≤ M)
    (hg_pos : 0 < g) (he₀_pos : 1 ≤ e₀)
    (hIH : ∀ X Y : ℕ, 1 ≤ X → 1 ≤ Y →
      QuadSieveBound X Y (C_IH * ((X * Y : ℝ) ^ δ) * ((X : ℝ) + (Y : ℝ) ^ ξ)))
    (S₁ S₂ : Finset ℕ) (hS1 : S₁ ⊆ oddSqf (2 * N₀ / g)) (hS2 : S₂ ⊆ oddSqf (2 * N₀ / g))
    (hS1_rng : ∀ u ∈ S₁, (N₀ : ℝ) / (g : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * ((N₀ : ℝ) / (g : ℝ)))
    (hS2_rng : ∀ u ∈ S₂, (N₀ : ℝ) / (g : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * ((N₀ : ℝ) / (g : ℝ)))
    (hD1 : ∀ u ∈ S₁, (u.divisors.card : ℝ) ≤ D_max)
    (hD2 : ∀ u ∈ S₂, (u.divisors.card : ℝ) ≤ D_max)
    (a₁ a₂ : ℕ → ℂ) :
    ‖∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
        a₁ u₁ * a₂ u₂ * ∑ m₀ ∈ (oddSqf K).filter (fun m₀ => Nat.Coprime m₀ g), (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
          ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              (wSixOddSqErr (((m₀ * (e₀ * e₁ * e₂) ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ)
      else 0‖ ≤
      (10 : ℝ) ^ 7 * C_IH * D_max ^ 2 * ((Nat.log 2 (max 1 (2 * N₀ / g)) + 1 : ℝ) ^ 2) *
        ((Nat.log 2 (max 1 K) + 1 : ℝ)) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
        Real.sqrt (∑ u₁ ∈ S₁, ‖a₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2) := by
  set N' : ℕ := 2 * N₀ / g
  by_cases hN'0 : N' = 0
  · have hS1_emp : S₁ = ∅ := by
      ext u; simp only [Finset.notMem_empty, iff_false]; intro hu
      have hm := hS1 hu; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm; omega
    simp only [hS1_emp, Finset.sum_empty, norm_zero]; positivity
  by_cases hK0 : K = 0
  · subst hK0
    have hemp : oddSqf 0 = ∅ := by
      ext n; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp only [hemp, Finset.filter_empty, Finset.sum_empty, mul_zero, ite_self, Finset.sum_const_zero, norm_zero]; positivity
  have hN'_ge1 : 1 ≤ N' := Nat.pos_of_ne_zero hN'0
  have hK_ge1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
  rw [max_eq_right hN'_ge1, max_eq_right hK_ge1]
  have hsplit_K : (∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
        a₁ u₁ * a₂ u₂ * ∑ m₀ ∈ (oddSqf K).filter (fun m₀ => Nat.Coprime m₀ g), (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
          ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              (wSixOddSqErr (((m₀ * (e₀ * e₁ * e₂) ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ)
      else 0) =
      ∑ j_m ∈ Finset.range (Nat.log 2 K + 1),
        ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
          a₁ u₁ * a₂ u₂ * ∑ m₀ ∈ ((Finset.Ico (2 ^ j_m) (2 * 2 ^ j_m)).filter (· ≤ K)).filter (fun m₀ => (Odd m₀ ∧ Squarefree m₀) ∧ Nat.Coprime m₀ g),
            (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
              ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
                (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                  (wSixOddSqErr (((m₀ * (e₀ * e₁ * e₂) ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ)
        else 0 := by
    have hinner : ∀ u₁ u₂ : ℕ,
        (if Nat.Coprime u₁ u₂ then
          a₁ u₁ * a₂ u₂ * ∑ m₀ ∈ (oddSqf K).filter (fun m₀ => Nat.Coprime m₀ g), (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
            ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
              (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                (wSixOddSqErr (((m₀ * (e₀ * e₁ * e₂) ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ)
        else 0) =
        ∑ j_m ∈ Finset.range (Nat.log 2 K + 1),
          if Nat.Coprime u₁ u₂ then
            a₁ u₁ * a₂ u₂ * ∑ m₀ ∈ ((Finset.Ico (2 ^ j_m) (2 * 2 ^ j_m)).filter (· ≤ K)).filter (fun m₀ => (Odd m₀ ∧ Squarefree m₀) ∧ Nat.Coprime m₀ g),
              (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
                ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
                  (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                    (wSixOddSqErr (((m₀ * (e₀ * e₁ * e₂) ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ)
          else 0 := fun u₁ u₂ => by
      by_cases hcop : Nat.Coprime u₁ u₂
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcop)]
        simp_rw [ite_eq_left_of_eq_true _ _ (eq_true hcop)]
        rw [← Finset.mul_sum]; refine congrArg _ ?_
        unfold oddSqf; rw [Finset.filter_filter, Finset.sum_filter, dyadic_Icc_partition hK_ge1]
        apply Finset.sum_congr rfl; intro j_m _; symm; rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun _ _ => by congr 1
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcop)]
        simp_rw [ite_eq_right_of_eq_false _ _ (eq_false hcop), Finset.sum_const_zero]
    calc _ = ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, ∑ j_m ∈ Finset.range (Nat.log 2 K + 1), _ :=
          Finset.sum_congr rfl (fun u₁ _ => Finset.sum_congr rfl (fun u₂ _ => hinner u₁ u₂))
      _ = ∑ u₁ ∈ S₁, ∑ j_m ∈ Finset.range (Nat.log 2 K + 1), ∑ u₂ ∈ S₂, _ :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  rw [hsplit_K]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j_m ∈ Finset.range (Nat.log 2 K + 1), ‖∑ u₁ ∈ S₁, _‖
      ≤ ∑ _j_m ∈ Finset.range (Nat.log 2 K + 1),
          ((10 : ℝ) ^ 7 * C_IH * D_max ^ 2 * ((Nat.log 2 N' + 1 : ℝ) ^ 2) *
            (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
            Real.sqrt (∑ u₁ ∈ S₁, ‖a₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2)) := by
        refine Finset.sum_le_sum (fun j_m hj_m => ?_)
        have h2jm : 2 ^ j_m ≤ K :=
          (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_m))).trans
            (Nat.pow_log_le_self 2 hK0)
        exact m4Err_block_bound (j_m := j_m)
          hC hδ_pos hδ_le hξ1 hξ2 hD_nn hM hN₀ hM_ge hK_le_real hK_le_M
          hg_pos he₀_pos hN'_ge1 h2jm hIH S₁ S₂ hS1 hS2 hS1_rng hS2_rng hD1 hD2 a₁ a₂
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

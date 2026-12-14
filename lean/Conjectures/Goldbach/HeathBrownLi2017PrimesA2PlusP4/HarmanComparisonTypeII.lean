import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.HarmanComparisonTypeIIAux

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators
open Filter

section OffdiagBoundInstantiation

/-- Helper 1a for `offdiagBoundTerm`: bounds terms 1, 2, 4, 5 with atomic parameters. -/
lemma offdiagBound_t1245_of_atomic {δ : ℝ} {X z₀ H M : ℕ}
    (hδ : 0 < δ) (hδ_le : δ ≤ (1 : ℝ) / 1000) (hX100 : 100000 ≤ X)
    (hsqrt_z0 : (Real.log (X : ℝ)) ^ 15 / 2 ≤ (Nat.sqrt z₀ : ℝ))
    (hz₀_half : (Real.log (X : ℝ)) ^ 30 / 2 ≤ (z₀ : ℝ))
    (hH_le : (H : ℝ) ≤ (X : ℝ) ^ (δ / 100))
    (hH_ge : (X : ℝ) ^ (δ / 100) / 2 ≤ (H : ℝ))
    (hM_le : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ))
    (hQ4_le_X : 4 * M ≤ X)
    (hlog_bnd : 100000 * (Real.log (X : ℝ) + 1) ^ 30 ≤ (X : ℝ) ^ (δ / 200)) :
    let P₂ := boxP2 X
    let W : ℕ := (P₂ - (boxP1 X - 1)) / H + 1
    let Q := 2 * M
    let Q4 := 4 * M
    (M : ℝ) ^ 2 +
    (M : ℝ) * (P₂ : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 / (Nat.sqrt z₀ : ℝ) +
    (M : ℝ) * (H : ℝ) ^ 2 * (Real.log (Q4 : ℝ) + 1) ^ 4 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2 +
    (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log (Q4 : ℝ) + 1) ^ 2 ≤
    ((38 : ℝ) / 4) * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) := by
  dsimp only
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX1 : 1 ≤ X := by omega
  have hlogX_ge10 : 10 ≤ Real.log (X : ℝ) := log_X_ge_ten hX100
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hP2_le : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := boxP2_le_rpow_quarter hX100
  have hP2_2 : (boxP2 X : ℝ) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
    calc (boxP2 X : ℝ) ^ 2 ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hP2_le 2
      _ = (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
  have hQ_le_X : 2 * M ≤ X := by omega
  have hlog_Q : Real.log ((2 * M : ℕ) : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by
    have := log_natCast_add_one_le hX1 hQ_le_X; linarith
  have hlog_Q4 : Real.log ((4 * M : ℕ) : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by
    have := log_natCast_add_one_le hX1 hQ4_le_X; linarith
  have hlogQ_nn : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) + 1 := log_natCast_add_one_nonneg (2 * M)
  have hlogQ4_nn : 0 ≤ Real.log ((4 * M : ℕ) : ℝ) + 1 := log_natCast_add_one_nonneg (4 * M)
  have hlog20 : 100000 * (Real.log (X : ℝ) + 1) ^ 20 ≤ (X : ℝ) ^ (δ / 200) := by
    have hp : (Real.log (X : ℝ) + 1) ^ 20 ≤ (Real.log (X : ℝ) + 1) ^ 30 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hlog13_le : (Real.log (X : ℝ)) ^ 13 ≤ (X : ℝ) ^ (δ / 200) := by
    have h1 : (Real.log (X : ℝ)) ^ 13 ≤ (Real.log (X : ℝ) + 1) ^ 20 :=
      le_trans (pow_le_pow_left₀ hlogX_pos.le (by linarith) 13)
        (pow_le_pow_right₀ (by linarith) (by norm_num))
    have hnn20 : 0 ≤ (Real.log (X : ℝ) + 1) ^ 20 := by positivity
    linarith only [h1, hnn20, hlog20]
  -- Term 1
  have ht1 : (M : ℝ) ^ 2 ≤ (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13 := by
    rw [le_div_iff₀ (by positivity), sq]
    have h1 : (M : ℝ) * (Real.log (X : ℝ)) ^ 13 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
      calc (M : ℝ) * (Real.log (X : ℝ)) ^ 13
          ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ) * (X : ℝ) ^ (δ / 200) :=
            mul_le_mul hM_le hlog13_le (by positivity) (by positivity)
        _ = (X : ℝ) ^ ((1 : ℝ) / 2 - δ + δ / 200) := by rw [← Real.rpow_add hX_pos]
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    calc (M : ℝ) * (M : ℝ) * (Real.log (X : ℝ)) ^ 13
        = (M : ℝ) * ((M : ℝ) * (Real.log (X : ℝ)) ^ 13) := by ring
      _ ≤ (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  -- Term 2
  have ht2 : (M : ℝ) * (boxP2 X : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 2 / (Nat.sqrt z₀ : ℝ) ≤
      8 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) := by
    have hnum : (M : ℝ) * (boxP2 X : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 2 ≤
        (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) * (4 * (Real.log (X : ℝ)) ^ 2) := by
      have hsq : (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
        calc _ ≤ (2 * Real.log (X : ℝ)) ^ 2 := pow_le_pow_left₀ hlogQ_nn hlog_Q 2
          _ = 4 * (Real.log (X : ℝ)) ^ 2 := by ring
      exact mul_le_mul (mul_le_mul_of_nonneg_left hP2_2 (Nat.cast_nonneg _)) hsq (by positivity) (by positivity)
    calc (M : ℝ) * (boxP2 X : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 2 / (Nat.sqrt z₀ : ℝ)
        ≤ ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) * (4 * (Real.log (X : ℝ)) ^ 2)) /
            ((Real.log (X : ℝ)) ^ 15 / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hsqrt_z0
      _ = 8 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) := by
          have hne : Real.log (X : ℝ) ≠ 0 := ne_of_gt hlogX_pos
          field_simp; ring
  -- Bound on W
  set W : ℕ := (boxP2 X - (boxP1 X - 1)) / H + 1
  have hW_le : (W : ℝ) ≤ 3 * (X : ℝ) ^ ((1 : ℝ) / 4) / (X : ℝ) ^ (δ / 100) := by
    have hdiv_le : (((boxP2 X - (boxP1 X - 1)) / H : ℕ) : ℝ) ≤ (boxP2 X : ℝ) / (H : ℝ) := by
      have hH_pos : (0 : ℝ) < (H : ℝ) := by
        have : (0 : ℝ) < (X : ℝ) ^ (δ / 100) / 2 := by positivity
        linarith
      rw [le_div_iff₀ hH_pos]
      exact_mod_cast le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)
    have h1 : (boxP2 X : ℝ) / (H : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 4) / (X : ℝ) ^ (δ / 100) := by
      calc (boxP2 X : ℝ) / (H : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / ((X : ℝ) ^ (δ / 100) / 2) :=
            div_le_div₀ (by positivity) hP2_le (by positivity) hH_ge
        _ = 2 * (X : ℝ) ^ ((1 : ℝ) / 4) / (X : ℝ) ^ (δ / 100) := by ring
    have h1_le : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / (X : ℝ) ^ (δ / 100) := by
      rw [one_le_div (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    have hW_cast : (W : ℝ) = (((boxP2 X - (boxP1 X - 1)) / H : ℕ) : ℝ) + 1 := by
      dsimp only [W]; push_cast; ring
    have hrew : 3 * (X : ℝ) ^ ((1 : ℝ) / 4) / (X : ℝ) ^ (δ / 100) =
        2 * (X : ℝ) ^ ((1 : ℝ) / 4) / (X : ℝ) ^ (δ / 100) +
        (X : ℝ) ^ ((1 : ℝ) / 4) / (X : ℝ) ^ (δ / 100) := by ring
    linarith only [hdiv_le, h1, h1_le, hW_cast, hrew]
  -- Term 4
  have ht4 : (M : ℝ) * (H : ℝ) ^ 2 * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ 4 *
      ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2 ≤
      (1 : ℝ) / 4 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) := by
    have hHW : (H : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 2) ≤ 8 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30 := by
      have h1 : (H : ℝ) * ((W : ℝ) / (z₀ : ℝ)) ≤ 6 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30 := by
        have hHW1 : (H : ℝ) * (W : ℝ) ≤ 3 * (X : ℝ) ^ ((1 : ℝ) / 4) := by
          calc (H : ℝ) * (W : ℝ) ≤ (X : ℝ) ^ (δ / 100) * (3 * (X : ℝ) ^ ((1 : ℝ) / 4) / (X : ℝ) ^ (δ / 100)) :=
                mul_le_mul hH_le hW_le (Nat.cast_nonneg _) (by positivity)
            _ = 3 * (X : ℝ) ^ ((1 : ℝ) / 4) := by
                have : (X : ℝ) ^ (δ / 100) ≠ 0 := ne_of_gt (by positivity)
                field_simp
        calc (H : ℝ) * ((W : ℝ) / (z₀ : ℝ)) = ((H : ℝ) * (W : ℝ)) / (z₀ : ℝ) := by ring
          _ ≤ (3 * (X : ℝ) ^ ((1 : ℝ) / 4)) / ((Real.log (X : ℝ)) ^ 30 / 2) :=
              div_le_div₀ (by positivity) hHW1 (by positivity) hz₀_half
          _ = 6 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30 := by ring
      have h2 : (H : ℝ) * 2 ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30 := by
        rw [le_div_iff₀ (by positivity)]
        have ha : (Real.log (X : ℝ)) ^ 30 ≤ (X : ℝ) ^ (δ / 200) := by
          have hp30 : (Real.log (X : ℝ)) ^ 30 ≤ (Real.log (X : ℝ) + 1) ^ 30 :=
            pow_le_pow_left₀ hlogX_pos.le (by linarith) 30
          have hnn30 : 0 ≤ (Real.log (X : ℝ) + 1) ^ 30 := by positivity
          linarith only [hp30, hnn30, hlog_bnd]
        calc (H : ℝ) * 2 * (Real.log (X : ℝ)) ^ 30
            = 2 * ((H : ℝ) * (Real.log (X : ℝ)) ^ 30) := by ring
          _ ≤ 2 * ((X : ℝ) ^ (δ / 100) * (X : ℝ) ^ (δ / 200)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hH_le ha (by positivity) (by positivity)) (by norm_num)
          _ = 2 * (X : ℝ) ^ (δ / 100 + δ / 200) := by rw [← Real.rpow_add hX_pos]
          _ ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)) (by norm_num)
      have hdist := mul_add (H : ℝ) ((W : ℝ) / (z₀ : ℝ)) 2
      have hrew8 : 8 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30 =
          6 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30 +
          2 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30 := by ring
      linarith only [h1, h2, hdist, hrew8]
    have hHW_sq : (H : ℝ) ^ 2 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2 ≤
        64 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 60 := by
      have h1 := pow_le_pow_left₀ (by positivity) hHW 2
      have hsq : (8 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30) ^ 2 =
          64 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 60 := by
        rw [div_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 4)) 2,
            ← Real.rpow_mul hX_pos.le]
        norm_num
      rw [mul_pow] at h1; linarith
    have hlog4_4 : (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ 4 ≤ 16 * (Real.log (X : ℝ)) ^ 4 := by
      calc _ ≤ (2 * Real.log (X : ℝ)) ^ 4 := pow_le_pow_left₀ hlogQ4_nn hlog_Q4 4
        _ = 16 * (Real.log (X : ℝ)) ^ 4 := by ring
    have hlog43 : (4096 : ℝ) ≤ (Real.log (X : ℝ)) ^ 43 := by
      have h4 : (4096 : ℝ) ≤ 10 ^ 4 := by norm_num
      have h4_le : (10 : ℝ) ^ 4 ≤ (Real.log (X : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) hlogX_ge10 4
      have h43 : (Real.log (X : ℝ)) ^ 4 ≤ (Real.log (X : ℝ)) ^ 43 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have hstep1 : (M : ℝ) * (H : ℝ) ^ 2 * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ 4 *
          ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2 ≤
        (M : ℝ) * ((16 * (Real.log (X : ℝ)) ^ 4) *
            (64 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 60)) := by
      calc (M : ℝ) * (H : ℝ) ^ 2 * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ 4 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2
          = (M : ℝ) * ((Real.log ((4 * M : ℕ) : ℝ) + 1) ^ 4 *
              ((H : ℝ) ^ 2 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hlog4_4 hHW_sq (by positivity) (by positivity))
            (Nat.cast_nonneg _)
    have hstep2 : (M : ℝ) * ((16 * (Real.log (X : ℝ)) ^ 4) *
          (64 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 60)) ≤
        (1 : ℝ) / 4 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) := by
      have h60 : (Real.log (X : ℝ)) ^ 60 =
          (Real.log (X : ℝ)) ^ 4 * ((Real.log (X : ℝ)) ^ 13 * (Real.log (X : ℝ)) ^ 43) := by
        rw [← pow_add, ← pow_add]
      rw [h60]
      have hcanc : (16 * (Real.log (X : ℝ)) ^ 4) *
          (64 * (X : ℝ) ^ ((1 : ℝ) / 2) /
            ((Real.log (X : ℝ)) ^ 4 * ((Real.log (X : ℝ)) ^ 13 * (Real.log (X : ℝ)) ^ 43))) =
          1024 * (X : ℝ) ^ ((1 : ℝ) / 2) / ((Real.log (X : ℝ)) ^ 13 * (Real.log (X : ℝ)) ^ 43) := by
        have hne : (Real.log (X : ℝ)) ^ 4 ≠ 0 := pow_ne_zero 4 (ne_of_gt hlogX_pos)
        calc (16 * (Real.log (X : ℝ)) ^ 4) *
              (64 * (X : ℝ) ^ ((1 : ℝ) / 2) /
                ((Real.log (X : ℝ)) ^ 4 * ((Real.log (X : ℝ)) ^ 13 * (Real.log (X : ℝ)) ^ 43)))
            = ((Real.log (X : ℝ)) ^ 4 * (1024 * (X : ℝ) ^ ((1 : ℝ) / 2))) /
                ((Real.log (X : ℝ)) ^ 4 * ((Real.log (X : ℝ)) ^ 13 * (Real.log (X : ℝ)) ^ 43)) := by
              rw [mul_div_assoc']; apply congrArg (· / _); ring
          _ = 1024 * (X : ℝ) ^ ((1 : ℝ) / 2) / ((Real.log (X : ℝ)) ^ 13 * (Real.log (X : ℝ)) ^ 43) :=
              mul_div_mul_left _ _ hne
      rw [hcanc]
      have hdiv : 1024 * (X : ℝ) ^ ((1 : ℝ) / 2) / ((Real.log (X : ℝ)) ^ 13 * (Real.log (X : ℝ)) ^ 43) ≤
          (1 : ℝ) / 4 * ((X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have hnn : 0 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (X : ℝ)) ^ 13 := by positivity
        nlinarith only [hlog43, hnn]
      calc (M : ℝ) * (1024 * (X : ℝ) ^ ((1 : ℝ) / 2) / ((Real.log (X : ℝ)) ^ 13 * (Real.log (X : ℝ)) ^ 43))
          ≤ (M : ℝ) * ((1 : ℝ) / 4 * ((X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13)) :=
            mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
        _ = (1 : ℝ) / 4 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) := by ring
    exact le_trans hstep1 hstep2
  -- Term 5
  have ht5 : (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ 2 ≤
      (1 : ℝ) / 4 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) := by
    have hHW2 : (H : ℝ) * (W : ℝ) ^ 2 ≤ 9 * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100) := by
      have hW2 : (W : ℝ) ^ 2 ≤ 9 * (X : ℝ) ^ ((1 : ℝ) / 2) / (X : ℝ) ^ (2 * δ / 100) := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hW_le 2
        have hsq : (3 * (X : ℝ) ^ ((1 : ℝ) / 4) / (X : ℝ) ^ (δ / 100)) ^ 2 =
            9 * (X : ℝ) ^ ((1 : ℝ) / 2) / (X : ℝ) ^ (2 * δ / 100) := by
          rw [div_pow, mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 4)) 2,
              ← Real.rpow_mul hX_pos.le, ← Real.rpow_natCast ((X : ℝ) ^ (δ / 100)) 2,
              ← Real.rpow_mul hX_pos.le]
          norm_num; ring_nf
        linarith
      calc (H : ℝ) * (W : ℝ) ^ 2
          ≤ (X : ℝ) ^ (δ / 100) * (9 * (X : ℝ) ^ ((1 : ℝ) / 2) / (X : ℝ) ^ (2 * δ / 100)) :=
            mul_le_mul hH_le hW2 (by positivity) (by positivity)
        _ = 9 * ((X : ℝ) ^ (δ / 100 + (1 : ℝ) / 2 - 2 * δ / 100)) := by
            rw [mul_div_assoc', ← mul_assoc, mul_comm ((X : ℝ) ^ (δ / 100)) 9, mul_assoc,
                ← Real.rpow_add hX_pos, mul_div_assoc, ← Real.rpow_sub hX_pos]
        _ = 9 * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100) := by congr 2; ring
    have hlog2 : (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
      calc _ ≤ (2 * Real.log (X : ℝ)) ^ 2 := pow_le_pow_left₀ hlogQ4_nn hlog_Q4 2
        _ = 4 * (Real.log (X : ℝ)) ^ 2 := by ring
    calc (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ 2
        = (M : ℝ) * (((H : ℝ) * (W : ℝ) ^ 2) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ 2) := by ring
      _ ≤ (M : ℝ) * ((9 * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100)) * (4 * (Real.log (X : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hHW2 hlog2 (by positivity) (by positivity))
            (Nat.cast_nonneg _)
      _ ≤ (1 : ℝ) / 4 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) := by
          rw [mul_div_assoc', le_div_iff₀ (by positivity)]
          have h1 : 144 * (Real.log (X : ℝ)) ^ 15 ≤ (X : ℝ) ^ (δ / 100) := by
            have hpow : (Real.log (X : ℝ)) ^ 15 ≤ (Real.log (X : ℝ) + 1) ^ 20 :=
              le_trans (pow_le_pow_left₀ hlogX_pos.le (by linarith) 15)
                (pow_le_pow_right₀ (by linarith) (by norm_num))
            have hexp : (X : ℝ) ^ (δ / 200) ≤ (X : ℝ) ^ (δ / 100) :=
              Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
            have hnn20 : 0 ≤ (Real.log (X : ℝ) + 1) ^ 20 := by positivity
            linarith only [hpow, hnn20, hlog20, hexp]
          have h2 : 4 * ((9 * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100)) * (4 * (Real.log (X : ℝ)) ^ 2)) *
              (Real.log (X : ℝ)) ^ 13 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
            calc _ = (144 * (Real.log (X : ℝ)) ^ 15) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100) := by ring
              _ ≤ (X : ℝ) ^ (δ / 100) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
          have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M)
          have hrew3 : (M : ℝ) * ((9 * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100)) * (4 * (Real.log (X : ℝ)) ^ 2)) *
              (Real.log (X : ℝ)) ^ 13 =
              (1 : ℝ) / 4 * ((M : ℝ) * (4 * ((9 * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100)) *
                (4 * (Real.log (X : ℝ)) ^ 2)) * (Real.log (X : ℝ)) ^ 13)) := by ring
          have hrew4 : (1 : ℝ) / 4 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2)) =
              (1 : ℝ) / 4 * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) := by ring
          linarith only [h3, hrew3, hrew4]
  linarith only [ht1, ht2, ht4, ht5]

/-- Helper 1b for `offdiagBoundTerm`: bounds term 6 (L2 square-root part) with atomic parameters. -/
lemma offdiagBound_t6_of_atomic {δ : ℝ} {X z₀ H M k Q₀ : ℕ}
    (hδ : 0 < δ) (_hδ_le : δ ≤ (1 : ℝ) / 1000) (hX100 : 100000 ≤ X)
    (hH_le : (H : ℝ) ≤ (X : ℝ) ^ (δ / 100))
    (hQ4_le_X : 4 * M ≤ X)
    (hL2 : offdiagL2Term (δ / 200) X z₀ M k Q₀ ≤ (X : ℝ) ^ (1 - 7 * δ / 100))
    (hlog20 : 100000 * (Real.log (X : ℝ) + 1) ^ 20 ≤ (X : ℝ) ^ (δ / 200)) :
    (H : ℝ) ^ 2 * Real.sqrt (((4 * M : ℕ) : ℝ) ^ (δ / 200) * (M : ℝ) ^ 2 *
      (Real.log ((2 * M : ℕ) : ℝ) + 1) * offdiagL2Term (δ / 200) X z₀ M k Q₀) ≤
    (1 : ℝ) / 4 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX1 : 1 ≤ X := by omega
  have hlogX_ge10 : 10 ≤ Real.log (X : ℝ) := log_X_ge_ten hX100
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hQ_le_X : 2 * M ≤ X := by omega
  have hlog_Q : Real.log ((2 * M : ℕ) : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by
    have := log_natCast_add_one_le hX1 hQ_le_X; linarith
  have hlogQ_nn : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) + 1 := log_natCast_add_one_nonneg (2 * M)
  have hQ4_eps : ((4 * M : ℕ) : ℝ) ^ (δ / 200) ≤ (X : ℝ) ^ (δ / 200) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hQ4_le_X) (by positivity)
  have hH2 : (H : ℝ) ^ 2 ≤ (X : ℝ) ^ (2 * δ / 100) := by
    calc (H : ℝ) ^ 2 ≤ ((X : ℝ) ^ (δ / 100)) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hH_le 2
      _ = (X : ℝ) ^ (2 * δ / 100) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 1; ring
  have hL2_nn : 0 ≤ offdiagL2Term (δ / 200) X z₀ M k Q₀ := by
    unfold offdiagL2Term
    have := log_natCast_add_one_nonneg (4 * M)
    have := log_natCast_add_one_nonneg Q₀
    have := log_natCast_add_one_nonneg z₀
    have := log_natCast_add_one_nonneg (boxP2 X)
    positivity
  have hrad : ((4 * M : ℕ) : ℝ) ^ (δ / 200) * (M : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) *
      offdiagL2Term (δ / 200) X z₀ M k Q₀ ≤
      ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) * (2 * Real.log (X : ℝ))) ^ 2 := by
    have h1 : ((4 * M : ℕ) : ℝ) ^ (δ / 200) * (Real.log ((2 * M : ℕ) : ℝ) + 1) *
        offdiagL2Term (δ / 200) X z₀ M k Q₀ ≤
        (2 * Real.log (X : ℝ)) * (X : ℝ) ^ (1 - 65 * δ / 1000) := by
      have ha : ((4 * M : ℕ) : ℝ) ^ (δ / 200) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ≤
          (X : ℝ) ^ (δ / 200) * (2 * Real.log (X : ℝ)) :=
        mul_le_mul hQ4_eps hlog_Q hlogQ_nn (by positivity)
      calc _ ≤ ((X : ℝ) ^ (δ / 200) * (2 * Real.log (X : ℝ))) * (X : ℝ) ^ (1 - 7 * δ / 100) :=
            mul_le_mul ha hL2 hL2_nn (by positivity)
        _ = (2 * Real.log (X : ℝ)) * ((X : ℝ) ^ (δ / 200) * (X : ℝ) ^ (1 - 7 * δ / 100)) := by ring
        _ = (2 * Real.log (X : ℝ)) * (X : ℝ) ^ (1 - 65 * δ / 1000) := by
            rw [← Real.rpow_add hX_pos]; congr 2; ring
    have h2 : (2 * Real.log (X : ℝ)) * (X : ℝ) ^ (1 - 65 * δ / 1000) ≤
        (2 * Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (1 - 6 * δ / 100) := by
      have ha : 2 * Real.log (X : ℝ) ≤ (2 * Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlogX_ge10]
      have hb : (X : ℝ) ^ (1 - 65 * δ / 1000) ≤ (X : ℝ) ^ (1 - 6 * δ / 100) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
      exact mul_le_mul ha hb (by positivity) (by positivity)
    have h3 : ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) * (2 * Real.log (X : ℝ))) ^ 2 =
        (M : ℝ) ^ 2 * ((2 * Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (1 - 6 * δ / 100)) := by
      have hsq : ((X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100)) ^ (2 : ℕ) = (X : ℝ) ^ (1 - 6 * δ / 100) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 1; ring
      calc _ = (M : ℝ) ^ 2 * ((2 * Real.log (X : ℝ)) ^ 2 *
            ((X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100)) ^ (2 : ℕ)) := by ring
        _ = (M : ℝ) ^ 2 * ((2 * Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (1 - 6 * δ / 100)) := by rw [hsq]
    rw [h3]
    calc ((4 * M : ℕ) : ℝ) ^ (δ / 200) * (M : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) *
          offdiagL2Term (δ / 200) X z₀ M k Q₀
        = (M : ℝ) ^ 2 * (((4 * M : ℕ) : ℝ) ^ (δ / 200) * (Real.log ((2 * M : ℕ) : ℝ) + 1) *
            offdiagL2Term (δ / 200) X z₀ M k Q₀) := by ring
      _ ≤ (M : ℝ) ^ 2 * ((2 * Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (1 - 6 * δ / 100)) :=
          mul_le_mul_of_nonneg_left (le_trans h1 h2) (sq_nonneg _)
  have hsqrt : Real.sqrt (((4 * M : ℕ) : ℝ) ^ (δ / 200) * (M : ℝ) ^ 2 *
      (Real.log ((2 * M : ℕ) : ℝ) + 1) * offdiagL2Term (δ / 200) X z₀ M k Q₀) ≤
      (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) * (2 * Real.log (X : ℝ)) := by
    rw [Real.sqrt_le_left (by positivity)]; exact hrad
  calc (H : ℝ) ^ 2 * Real.sqrt (((4 * M : ℕ) : ℝ) ^ (δ / 200) * (M : ℝ) ^ 2 *
        (Real.log ((2 * M : ℕ) : ℝ) + 1) * offdiagL2Term (δ / 200) X z₀ M k Q₀)
      ≤ (X : ℝ) ^ (2 * δ / 100) * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) *
          (2 * Real.log (X : ℝ))) :=
        mul_le_mul hH2 hsqrt (Real.sqrt_nonneg _) (by positivity)
    _ = (M : ℝ) * (2 * Real.log (X : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100)) := by
        have hx : (X : ℝ) ^ (2 * δ / 100) * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) =
            (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
        calc (X : ℝ) ^ (2 * δ / 100) * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) *
              (2 * Real.log (X : ℝ)))
            = (M : ℝ) * (2 * Real.log (X : ℝ) *
              ((X : ℝ) ^ (2 * δ / 100) * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100))) := by ring
          _ = (M : ℝ) * (2 * Real.log (X : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100)) := by rw [hx]
    _ ≤ (1 : ℝ) / 4 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        have h1 : 8 * (Real.log (X : ℝ)) ^ 14 ≤ (X : ℝ) ^ (δ / 100) := by
          have hpow : (Real.log (X : ℝ)) ^ 14 ≤ (Real.log (X : ℝ) + 1) ^ 20 :=
            le_trans (pow_le_pow_left₀ hlogX_pos.le (by linarith) 14)
              (pow_le_pow_right₀ (by linarith) (by norm_num))
          have hexp : (X : ℝ) ^ (δ / 200) ≤ (X : ℝ) ^ (δ / 100) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
          have hnn20 : 0 ≤ (Real.log (X : ℝ) + 1) ^ 20 := by positivity
          linarith only [hpow, hnn20, hlog20, hexp]
        have h2 : 4 * (2 * Real.log (X : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100)) *
            (Real.log (X : ℝ)) ^ 13 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
          calc _ = (8 * (Real.log (X : ℝ)) ^ 14) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100) := by ring
            _ ≤ (X : ℝ) ^ (δ / 100) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
        have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M)
        have hrew3 : (M : ℝ) * (2 * Real.log (X : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100)) *
            (Real.log (X : ℝ)) ^ 13 =
            (1 : ℝ) / 4 * ((M : ℝ) * (4 * (2 * Real.log (X : ℝ) *
              (X : ℝ) ^ ((1 : ℝ) / 2 - δ / 100)) * (Real.log (X : ℝ)) ^ 13)) := by ring
        have hrew4 : (1 : ℝ) / 4 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2)) =
            (1 : ℝ) / 4 * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) := by ring
        linarith only [h3, hrew3, hrew4]

/-- Helper 2 for `offdiagBoundTerm`: bounds term 3 (non-coprime part) with atomic parameters. -/
lemma offdiagBound_t3_of_atomic {δ : ℝ} {X z₀ M k Q₀ : ℕ}
    (hδ : 0 < δ) (hδ_le : δ ≤ (1 : ℝ) / 1000) (hX100 : 100000 ≤ X)
    (hz₀_ge3 : 3 ≤ z₀)
    (hz₀_le_X : (z₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100))
    (hz₀_2k : (z₀ : ℝ) ^ (2 * k) ≤ (X : ℝ) ^ ((3 : ℝ) / 100))
    (hE_le : (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ) ≤
      (X : ℝ) ^ (-(1 : ℝ) / 2002))
    (hQ₀_le : (Q₀ : ℝ) ≤ (X : ℝ) ^ (δ / 10))
    (hQ₀_ge : (X : ℝ) ^ (δ / 10) / 2 ≤ (Q₀ : ℝ))
    (hM_le : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ))
    (hQ_le_X : 2 * M ≤ X)
    (hlog_bnd : 100000 * (Real.log (X : ℝ) + 1) ^ 20 ≤ (X : ℝ) ^ (δ / 200)) :
    let P₂ := boxP2 X
    let Q := 2 * M
    let E : ℝ := (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)
    (Q : ℝ) ^ (2 * (δ / 200)) * (M : ℝ) * (Real.log (Q : ℝ) + 1) *
      (Real.sqrt (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * E ^ 2 / (Nat.sqrt z₀ : ℝ) +
        Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (P₂ : ℝ) + 1) *
          (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) +
        (P₂ : ℝ) ^ (3 * (δ / 200)) * (P₂ : ℝ) ^ 2 / (Real.sqrt (Q₀ : ℝ) * (Nat.sqrt z₀ : ℝ)) +
        (P₂ : ℝ) ^ (3 * (δ / 200)) * Real.sqrt (Q : ℝ) * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) ^ 2) ≤
    (1 : ℝ) / 4 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) := by
  dsimp only
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX1 : 1 ≤ X := by omega
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith [log_X_ge_ten hX100]
  have hP2_le : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := boxP2_le_rpow_quarter hX100
  have hP2_2 : (boxP2 X : ℝ) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
    calc (boxP2 X : ℝ) ^ 2 ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hP2_le 2
      _ = (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
  have hQ_le : ((2 * M : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2 - δ) := by push_cast; linarith
  have hlog_Q : Real.log ((2 * M : ℕ) : ℝ) + 1 ≤ 2 * (Real.log (X : ℝ) + 1) := by
    have := log_natCast_add_one_le hX1 hQ_le_X; linarith
  have hlog_P2 : Real.log (boxP2 X : ℝ) + 1 ≤ Real.log (X : ℝ) + 1 :=
    log_natCast_add_one_le hX1 (boxP2_le_X_nat hX100)
  have hlogQ_nn : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) + 1 := log_natCast_add_one_nonneg (2 * M)
  have hlogP2_nn : 0 ≤ Real.log (boxP2 X : ℝ) + 1 := log_natCast_add_one_nonneg (boxP2 X)
  have hQ_2eps : ((2 * M : ℕ) : ℝ) ^ (2 * (δ / 200)) ≤ (X : ℝ) ^ (δ / 100) := by
    calc ((2 * M : ℕ) : ℝ) ^ (2 * (δ / 200)) ≤ (X : ℝ) ^ (2 * (δ / 200)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hQ_le_X) (by positivity)
      _ = (X : ℝ) ^ (δ / 100) := by congr 1; ring
  have hP2_3eps : (boxP2 X : ℝ) ^ (3 * (δ / 200)) ≤ (X : ℝ) ^ (3 * δ / 800) := by
    calc (boxP2 X : ℝ) ^ (3 * (δ / 200)) ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ (3 * (δ / 200)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hP2_le (by positivity)
      _ = (X : ℝ) ^ (3 * δ / 800) := by rw [← Real.rpow_mul hX_pos.le]; congr 1; ring
  have hsqrt_Q0_le : Real.sqrt (Q₀ : ℝ) ≤ (X : ℝ) ^ (δ / 20) := by
    rw [Real.sqrt_eq_rpow]
    calc (Q₀ : ℝ) ^ ((1 : ℝ) / 2) ≤ ((X : ℝ) ^ (δ / 10)) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hQ₀_le (by norm_num)
      _ = (X : ℝ) ^ (δ / 20) := by rw [← Real.rpow_mul hX_pos.le]; congr 1; ring
  have hsqrt_Q0_ge : (X : ℝ) ^ (δ / 20) / 2 ≤ Real.sqrt (Q₀ : ℝ) := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
    calc ((X : ℝ) ^ (δ / 20) / 2) ^ 2 = ((X : ℝ) ^ (δ / 20)) ^ (2 : ℕ) / 4 := by ring
      _ = (X : ℝ) ^ (δ / 10) / 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 2; ring
      _ ≤ (X : ℝ) ^ (δ / 10) / 2 := by
          have : 0 ≤ (X : ℝ) ^ (δ / 10) := by positivity
          linarith
      _ ≤ (Q₀ : ℝ) := hQ₀_ge
  have hsqrt_z0_ge1 : (1 : ℝ) ≤ (Nat.sqrt z₀ : ℝ) := by
    have : 1 ≤ Nat.sqrt z₀ := Nat.sqrt_pos.mpr (by omega)
    exact_mod_cast this
  have h3a : Real.sqrt (Q₀ : ℝ) * (boxP2 X : ℝ) ^ 2 *
      ((Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) ^ 2 /
        (Nat.sqrt z₀ : ℝ) ≤
      100 * (Real.log (X : ℝ) + 1) ^ 3 * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) := by
    have hE_nn : 0 ≤ (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ) :=
      div_nonneg (pow_nonneg (log_natCast_add_one_nonneg z₀) _) (Nat.cast_nonneg _)
    have hE_2 : ((Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) ^ 2 ≤
        (X : ℝ) ^ (-(2 : ℝ) / 2002) := by
      calc _ ≤ ((X : ℝ) ^ (-(1 : ℝ) / 2002)) ^ (2 : ℕ) := pow_le_pow_left₀ hE_nn hE_le 2
        _ = (X : ℝ) ^ (-(2 : ℝ) / 2002) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    have hnum : Real.sqrt (Q₀ : ℝ) * (boxP2 X : ℝ) ^ 2 *
        ((Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) ^ 2 ≤
        (X : ℝ) ^ (δ / 20) * (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ (-(2 : ℝ) / 2002) :=
      mul_le_mul (mul_le_mul hsqrt_Q0_le hP2_2 (by positivity) (by positivity)) hE_2 (by positivity) (by positivity)
    have hexp : (X : ℝ) ^ (δ / 20) * (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ (-(2 : ℝ) / 2002) ≤
        (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) := by
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    have hdiv : _ / (Nat.sqrt z₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) :=
      (div_le_iff₀ (by linarith)).mpr (le_trans (le_trans hnum hexp)
        (le_mul_of_one_le_right (by positivity) hsqrt_z0_ge1))
    exact le_trans hdiv (le_mul_of_one_le_left (by positivity) (by
      have := one_le_pow₀ (show (1 : ℝ) ≤ Real.log (X : ℝ) + 1 by linarith) (n := 3); linarith))
  have h3b : Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (boxP2 X : ℝ) + 1) *
      (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 * (boxP2 X : ℝ) *
        (Real.log (boxP2 X : ℝ) + 1) ≤
      100 * (Real.log (X : ℝ) + 1) ^ 3 * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) := by
    have hQz : (Q₀ : ℝ) + (z₀ : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 100) := by
      have hQ1 : (Q₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) :=
        le_trans hQ₀_le (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith))
      linarith
    have hsq : (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 ≤ 4 * (X : ℝ) ^ ((8 : ℝ) / 100) := by
      have hp : ((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 100) := by
        calc _ ≤ (2 * (X : ℝ) ^ ((1 : ℝ) / 100)) * (X : ℝ) ^ ((3 : ℝ) / 100) :=
              mul_le_mul hQz hz₀_2k (by positivity) (by positivity)
          _ = 2 * ((X : ℝ) ^ ((1 : ℝ) / 100) * (X : ℝ) ^ ((3 : ℝ) / 100)) := by ring
          _ = 2 * (X : ℝ) ^ ((4 : ℝ) / 100) := by rw [← Real.rpow_add hX_pos]; norm_num
      calc _ ≤ (2 * (X : ℝ) ^ ((4 : ℝ) / 100)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hp 2
        _ = 4 * ((X : ℝ) ^ ((4 : ℝ) / 100)) ^ (2 : ℕ) := by ring
        _ = 4 * (X : ℝ) ^ ((8 : ℝ) / 100) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    have hlog_sq : Real.sqrt (Real.log (boxP2 X : ℝ) + 1) * (Real.log (boxP2 X : ℝ) + 1) ≤
        4 * (Real.log (X : ℝ) + 1) ^ 3 := by
      have hge1 : 1 ≤ Real.log (boxP2 X : ℝ) + 1 := by
        have hp := box_params_ge hX100
        have h1 : (1 : ℝ) ≤ (boxP2 X : ℝ) := by exact_mod_cast (by omega : 1 ≤ boxP2 X)
        linarith [Real.log_nonneg h1]
      have hs : Real.sqrt (Real.log (boxP2 X : ℝ) + 1) ≤ Real.log (boxP2 X : ℝ) + 1 := by
        rw [Real.sqrt_le_left (by linarith only [hge1])]; nlinarith only [hge1]
      have h3 : (Real.log (boxP2 X : ℝ) + 1) * (Real.log (boxP2 X : ℝ) + 1) ≤
          4 * (Real.log (X : ℝ) + 1) ^ 2 := by nlinarith only [hlogP2_nn, hlog_P2]
      have h4 : (Real.log (X : ℝ) + 1) ^ 2 ≤ (Real.log (X : ℝ) + 1) ^ 3 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      have hs_nn : 0 ≤ Real.sqrt (Real.log (boxP2 X : ℝ) + 1) := Real.sqrt_nonneg _
      have hprod1 := mul_le_mul_of_nonneg_right hs hlogP2_nn
      linarith only [hprod1, h3, h4]
    have hexp : (X : ℝ) ^ (δ / 20) * (X : ℝ) ^ ((8 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 4) ≤
        (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) := by
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    calc Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (boxP2 X : ℝ) + 1) *
          (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 * (boxP2 X : ℝ) *
            (Real.log (boxP2 X : ℝ) + 1)
        = (Real.sqrt (Real.log (boxP2 X : ℝ) + 1) * (Real.log (boxP2 X : ℝ) + 1)) *
          (Real.sqrt (Q₀ : ℝ) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 * (boxP2 X : ℝ)) := by ring
      _ ≤ (4 * (Real.log (X : ℝ) + 1) ^ 3) *
          ((X : ℝ) ^ (δ / 20) * (4 * (X : ℝ) ^ ((8 : ℝ) / 100)) * (X : ℝ) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul hlog_sq (mul_le_mul (mul_le_mul hsqrt_Q0_le hsq (by positivity) (by positivity))
            hP2_le (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = 16 * (Real.log (X : ℝ) + 1) ^ 3 *
          ((X : ℝ) ^ (δ / 20) * (X : ℝ) ^ ((8 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ ≤ 16 * (Real.log (X : ℝ) + 1) ^ 3 * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ 100 * (Real.log (X : ℝ) + 1) ^ 3 * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) := by
          have : 0 ≤ (Real.log (X : ℝ) + 1) ^ 3 * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) := by positivity
          linarith
  have h3c : (boxP2 X : ℝ) ^ (3 * (δ / 200)) * (boxP2 X : ℝ) ^ 2 /
      (Real.sqrt (Q₀ : ℝ) * (Nat.sqrt z₀ : ℝ)) ≤
      100 * (Real.log (X : ℝ) + 1) ^ 3 * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) := by
    have hden : (X : ℝ) ^ (δ / 20) / 2 ≤ Real.sqrt (Q₀ : ℝ) * (Nat.sqrt z₀ : ℝ) :=
      le_trans hsqrt_Q0_ge (le_mul_of_one_le_right (Real.sqrt_nonneg _) hsqrt_z0_ge1)
    have hnum : (boxP2 X : ℝ) ^ (3 * (δ / 200)) * (boxP2 X : ℝ) ^ 2 ≤
        (X : ℝ) ^ (3 * δ / 800) * (X : ℝ) ^ ((1 : ℝ) / 2) :=
      mul_le_mul hP2_3eps hP2_2 (by positivity) (by positivity)
    calc (boxP2 X : ℝ) ^ (3 * (δ / 200)) * (boxP2 X : ℝ) ^ 2 / (Real.sqrt (Q₀ : ℝ) * (Nat.sqrt z₀ : ℝ))
        ≤ ((X : ℝ) ^ (3 * δ / 800) * (X : ℝ) ^ ((1 : ℝ) / 2)) / ((X : ℝ) ^ (δ / 20) / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 2 * ((X : ℝ) ^ (3 * δ / 800 + (1 : ℝ) / 2 - δ / 20)) := by
          rw [← Real.rpow_add hX_pos, div_div_eq_mul_div, mul_comm _ 2, mul_div_assoc,
              ← Real.rpow_sub hX_pos]
      _ ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)) (by norm_num)
      _ ≤ 100 * (Real.log (X : ℝ) + 1) ^ 3 * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) := by
          have hp3 : (1 : ℝ) ≤ (Real.log (X : ℝ) + 1) ^ 3 :=
            one_le_pow₀ (show (1 : ℝ) ≤ Real.log (X : ℝ) + 1 by linarith)
          exact mul_le_mul_of_nonneg_right (by linarith only [hp3]) (by positivity)
  have h3d : (boxP2 X : ℝ) ^ (3 * (δ / 200)) * Real.sqrt ((2 * M : ℕ) : ℝ) * (boxP2 X : ℝ) *
        (Real.log (boxP2 X : ℝ) + 1) ^ 2 ≤
      100 * (Real.log (X : ℝ) + 1) ^ 3 * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) := by
    have hsqrt_Q : Real.sqrt ((2 * M : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 4 - δ / 2) := by
      rw [Real.sqrt_le_left (by positivity)]
      calc ((2 * M : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2 - δ) := hQ_le
        _ ≤ 4 * ((X : ℝ) ^ ((1 : ℝ) / 4 - δ / 2)) ^ (2 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
            push_cast
            have heq : ((1 : ℝ) / 4 - δ / 2) * (2 : ℝ) = (1 : ℝ) / 2 - δ := by ring
            rw [heq]; linarith [Real.rpow_pos_of_pos hX_pos ((1 : ℝ) / 2 - δ)]
        _ = (2 * (X : ℝ) ^ ((1 : ℝ) / 4 - δ / 2)) ^ 2 := by ring
    have hlog2 : (Real.log (boxP2 X : ℝ) + 1) ^ 2 ≤ 4 * (Real.log (X : ℝ) + 1) ^ 3 := by
      have ha := pow_le_pow_left₀ hlogP2_nn hlog_P2 2
      have hb : (Real.log (X : ℝ) + 1) ^ 2 ≤ (Real.log (X : ℝ) + 1) ^ 3 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      have hc : 0 ≤ (Real.log (X : ℝ) + 1) ^ 3 := by positivity
      linarith only [ha, hb, hc]
    have hexp : (X : ℝ) ^ (3 * δ / 800) * (X : ℝ) ^ ((1 : ℝ) / 4 - δ / 2) * (X : ℝ) ^ ((1 : ℝ) / 4) ≤
        (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) := by
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    calc (boxP2 X : ℝ) ^ (3 * (δ / 200)) * Real.sqrt ((2 * M : ℕ) : ℝ) * (boxP2 X : ℝ) *
          (Real.log (boxP2 X : ℝ) + 1) ^ 2
        ≤ ((X : ℝ) ^ (3 * δ / 800) * (2 * (X : ℝ) ^ ((1 : ℝ) / 4 - δ / 2)) * (X : ℝ) ^ ((1 : ℝ) / 4)) *
          (4 * (Real.log (X : ℝ) + 1) ^ 3) :=
          mul_le_mul (mul_le_mul (mul_le_mul hP2_3eps hsqrt_Q (by positivity) (by positivity))
            hP2_le (by positivity) (by positivity)) hlog2 (by positivity) (by positivity)
      _ = 8 * (Real.log (X : ℝ) + 1) ^ 3 *
          ((X : ℝ) ^ (3 * δ / 800) * (X : ℝ) ^ ((1 : ℝ) / 4 - δ / 2) * (X : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ ≤ 8 * (Real.log (X : ℝ) + 1) ^ 3 * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ 100 * (Real.log (X : ℝ) + 1) ^ 3 * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) := by
          have : 0 ≤ (Real.log (X : ℝ) + 1) ^ 3 * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) := by positivity
          linarith
  have hsum3 :
      Real.sqrt (Q₀ : ℝ) * (boxP2 X : ℝ) ^ 2 *
        ((Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) ^ 2 /
          (Nat.sqrt z₀ : ℝ) +
      Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (boxP2 X : ℝ) + 1) *
        (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 * (boxP2 X : ℝ) *
          (Real.log (boxP2 X : ℝ) + 1) +
      (boxP2 X : ℝ) ^ (3 * (δ / 200)) * (boxP2 X : ℝ) ^ 2 / (Real.sqrt (Q₀ : ℝ) * (Nat.sqrt z₀ : ℝ)) +
      (boxP2 X : ℝ) ^ (3 * (δ / 200)) * Real.sqrt ((2 * M : ℕ) : ℝ) * (boxP2 X : ℝ) *
          (Real.log (boxP2 X : ℝ) + 1) ^ 2 ≤
      400 * (Real.log (X : ℝ) + 1) ^ 3 * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) := by
    linarith only [h3a, h3b, h3c, h3d]
  have hpref3 : ((2 * M : ℕ) : ℝ) ^ (2 * (δ / 200)) * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ≤
      (M : ℝ) * (2 * (Real.log (X : ℝ) + 1) * (X : ℝ) ^ (δ / 100)) := by
    have h1 : ((2 * M : ℕ) : ℝ) ^ (2 * (δ / 200)) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ≤
        (X : ℝ) ^ (δ / 100) * (2 * (Real.log (X : ℝ) + 1)) :=
      mul_le_mul hQ_2eps hlog_Q hlogQ_nn (by positivity)
    calc ((2 * M : ℕ) : ℝ) ^ (2 * (δ / 200)) * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1)
        = (M : ℝ) * (((2 * M : ℕ) : ℝ) ^ (2 * (δ / 200)) * (Real.log ((2 * M : ℕ) : ℝ) + 1)) := by ring
      _ ≤ (M : ℝ) * ((X : ℝ) ^ (δ / 100) * (2 * (Real.log (X : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = (M : ℝ) * (2 * (Real.log (X : ℝ) + 1) * (X : ℝ) ^ (δ / 100)) := by ring
  have hinner3_nn : 0 ≤
      Real.sqrt (Q₀ : ℝ) * (boxP2 X : ℝ) ^ 2 *
        ((Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) ^ 2 /
          (Nat.sqrt z₀ : ℝ) +
      Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (boxP2 X : ℝ) + 1) *
        (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 * (boxP2 X : ℝ) *
          (Real.log (boxP2 X : ℝ) + 1) +
      (boxP2 X : ℝ) ^ (3 * (δ / 200)) * (boxP2 X : ℝ) ^ 2 / (Real.sqrt (Q₀ : ℝ) * (Nat.sqrt z₀ : ℝ)) +
      (boxP2 X : ℝ) ^ (3 * (δ / 200)) * Real.sqrt ((2 * M : ℕ) : ℝ) * (boxP2 X : ℝ) *
          (Real.log (boxP2 X : ℝ) + 1) ^ 2 := by
    have := log_natCast_add_one_nonneg z₀
    positivity
  calc ((2 * M : ℕ) : ℝ) ^ (2 * (δ / 200)) * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) * _
      ≤ ((M : ℝ) * (2 * (Real.log (X : ℝ) + 1) * (X : ℝ) ^ (δ / 100))) *
          (400 * (Real.log (X : ℝ) + 1) ^ 3 * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100)) :=
        mul_le_mul hpref3 hsum3 hinner3_nn (by positivity)
    _ = (M : ℝ) * (800 * (Real.log (X : ℝ) + 1) ^ 4 * (X : ℝ) ^ ((1 : ℝ) / 2 - 2 * δ / 100)) := by
        have : (X : ℝ) ^ (δ / 100) * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100) =
            (X : ℝ) ^ ((1 : ℝ) / 2 - 2 * δ / 100) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
        rw [show (M : ℝ) * (2 * (Real.log (X : ℝ) + 1) * (X : ℝ) ^ (δ / 100)) *
            (400 * (Real.log (X : ℝ) + 1) ^ 3 * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100)) =
            (M : ℝ) * (800 * (Real.log (X : ℝ) + 1) ^ 4 *
              ((X : ℝ) ^ (δ / 100) * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * δ / 100))) by ring, this]
    _ ≤ (1 : ℝ) / 4 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        have h1 : 3200 * (Real.log (X : ℝ) + 1) ^ 4 * (Real.log (X : ℝ)) ^ 13 ≤
            (X : ℝ) ^ (2 * δ / 100) := by
          have hpow : (Real.log (X : ℝ) + 1) ^ 4 * (Real.log (X : ℝ)) ^ 13 ≤
              (Real.log (X : ℝ) + 1) ^ 20 := by
            have ha : (Real.log (X : ℝ)) ^ 13 ≤ (Real.log (X : ℝ) + 1) ^ 13 :=
              pow_le_pow_left₀ hlogX_pos.le (by linarith) 13
            calc _ ≤ (Real.log (X : ℝ) + 1) ^ 4 * (Real.log (X : ℝ) + 1) ^ 13 :=
                  mul_le_mul_of_nonneg_left ha (by positivity)
              _ = (Real.log (X : ℝ) + 1) ^ 17 := by ring
              _ ≤ (Real.log (X : ℝ) + 1) ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
          have hexp : (X : ℝ) ^ (δ / 200) ≤ (X : ℝ) ^ (2 * δ / 100) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
          have hmul3200 : 3200 * (Real.log (X : ℝ) + 1) ^ 4 * (Real.log (X : ℝ)) ^ 13 ≤
              3200 * (Real.log (X : ℝ) + 1) ^ 20 := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow (by norm_num)
          have hnn20 : 0 ≤ (Real.log (X : ℝ) + 1) ^ 20 := by positivity
          linarith only [hmul3200, hnn20, hlog_bnd, hexp]
        have h2 : 4 * (800 * (Real.log (X : ℝ) + 1) ^ 4 * (X : ℝ) ^ ((1 : ℝ) / 2 - 2 * δ / 100)) *
            (Real.log (X : ℝ)) ^ 13 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
          calc _ = (3200 * (Real.log (X : ℝ) + 1) ^ 4 * (Real.log (X : ℝ)) ^ 13) *
                (X : ℝ) ^ ((1 : ℝ) / 2 - 2 * δ / 100) := by ring
            _ ≤ (X : ℝ) ^ (2 * δ / 100) * (X : ℝ) ^ ((1 : ℝ) / 2 - 2 * δ / 100) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
        have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M)
        have hrew3 : (M : ℝ) * (800 * (Real.log (X : ℝ) + 1) ^ 4 * (X : ℝ) ^ ((1 : ℝ) / 2 - 2 * δ / 100)) *
            (Real.log (X : ℝ)) ^ 13 =
            (1 : ℝ) / 4 * ((M : ℝ) * (4 * (800 * (Real.log (X : ℝ) + 1) ^ 4 *
              (X : ℝ) ^ ((1 : ℝ) / 2 - 2 * δ / 100)) * (Real.log (X : ℝ)) ^ 13)) := by ring
        have hrew4 : (1 : ℝ) / 4 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2)) =
            (1 : ℝ) / 4 * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) := by ring
        linarith only [h3, hrew3, hrew4]

/-- Instantiated `offdiagBoundTerm` upper bound:
    `offdiagBoundTerm ε X z₀ H M k Q₀ ≤ 10 * M * X^(1/2) / (log X)^13`. -/
lemma offdiagBoundTerm_instantiated_bound (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ (1 : ℝ) / 1000) :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let ε := δ / 200
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      let H := Nat.floor ((X : ℝ) ^ (δ / 100))
      let k := Nat.floor (Real.log (X : ℝ) / (2000 * Real.log (Real.log (X : ℝ))))
      let Q₀ := Nat.floor ((X : ℝ) ^ (δ / 10))
      ∀ M : ℕ,
        Nat.floor ((X : ℝ) ^ ((2504 : ℝ) / 10000)) ≤ M →
        M ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ)) →
        offdiagBoundTerm ε X z₀ H M k Q₀ ≤
          10 * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13 := by
  obtain ⟨X_E, hXE_100, hXE⟩ := typeII_E_and_z0_pow_bounds
  obtain ⟨X_L2, hXL2_100, hXL2⟩ := offdiagL2Term_instantiated_bound δ hδ hδ_le
  obtain ⟨X_a, hXa_100, hXa⟩ :=
    eventually_mul_log_add_one_pow_le_rpow 100000 30 (show 0 < δ / 200 by positivity)
  obtain ⟨X_b, hXb_100, hXb⟩ :=
    eventually_mul_log_add_one_pow_le_rpow 1 30 (show (0 : ℝ) < 1 / 100 by norm_num)
  refine ⟨max X_E (max X_L2 (max X_a X_b)), le_trans hXE_100 (le_max_left _ _), fun X hX => ?_⟩
  have hX_E : X_E ≤ X := le_trans (le_max_left _ _) hX
  have hX_L2 : X_L2 ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
  have hX_a : X_a ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX))
  have hX_b : X_b ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX))
  have hX100 : 100000 ≤ X := le_trans hXE_100 hX_E
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_ge1
  obtain ⟨hz₀_ge3, _, hsqrt_z0, hz₀_half, hz₀_le, hz₀_2k, hE_le⟩ := hXE X hX_E
  dsimp only
  intro M hM_lo hM_hi
  have hlog30 : 100000 * (Real.log (X : ℝ) + 1) ^ 30 ≤ (X : ℝ) ^ (δ / 200) := hXa X hX_a
  have hlog20 : 100000 * (Real.log (X : ℝ) + 1) ^ 20 ≤ (X : ℝ) ^ (δ / 200) := by
    have hp : (Real.log (X : ℝ) + 1) ^ 20 ≤ (Real.log (X : ℝ) + 1) ^ 30 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hz₀_le_X : (Nat.floor ((Real.log (X : ℝ)) ^ 30) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := by
    have hb := hXb X hX_b
    have h1 : (Real.log (X : ℝ)) ^ 30 ≤ (Real.log (X : ℝ) + 1) ^ 30 :=
      pow_le_pow_left₀ hlogX_nn (by linarith) 30
    linarith
  have hbig_δ : (100000 : ℝ) ≤ (X : ℝ) ^ (δ / 200) := by
    have hp1 : (1 : ℝ) ≤ (Real.log (X : ℝ) + 1) ^ 30 := one_le_pow₀ (by linarith)
    linarith only [hlog30, hp1]
  have hH_le : (Nat.floor ((X : ℝ) ^ (δ / 100)) : ℝ) ≤ (X : ℝ) ^ (δ / 100) :=
    Nat.floor_le (by positivity)
  have hH_ge : (X : ℝ) ^ (δ / 100) / 2 ≤ (Nat.floor ((X : ℝ) ^ (δ / 100)) : ℝ) := by
    have h1 : (X : ℝ) ^ (δ / 100) - 1 < (Nat.floor ((X : ℝ) ^ (δ / 100)) : ℝ) := by
      have := Nat.lt_floor_add_one ((X : ℝ) ^ (δ / 100)); linarith
    have h2 : (X : ℝ) ^ (δ / 200) ≤ (X : ℝ) ^ (δ / 100) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    linarith
  have hQ₀_le : (Nat.floor ((X : ℝ) ^ (δ / 10)) : ℝ) ≤ (X : ℝ) ^ (δ / 10) :=
    Nat.floor_le (by positivity)
  have hQ₀_ge : (X : ℝ) ^ (δ / 10) / 2 ≤ (Nat.floor ((X : ℝ) ^ (δ / 10)) : ℝ) := by
    have h1 : (X : ℝ) ^ (δ / 10) - 1 < (Nat.floor ((X : ℝ) ^ (δ / 10)) : ℝ) := by
      have := Nat.lt_floor_add_one ((X : ℝ) ^ (δ / 10)); linarith
    have h2 : (X : ℝ) ^ (δ / 200) ≤ (X : ℝ) ^ (δ / 10) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    linarith
  have hQ₀_ge1 : 1 ≤ Nat.floor ((X : ℝ) ^ (δ / 10)) := by
    have h2 : (X : ℝ) ^ (δ / 200) ≤ (X : ℝ) ^ (δ / 10) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    exact Nat.le_floor (by linarith)
  have hM_le : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ) :=
    le_trans (by exact_mod_cast hM_hi) (Nat.floor_le (by positivity))
  have hQ4_le_X : 4 * M ≤ X := by
    have h1 : (4 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
      have h16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 16 ≤ X)
      have h2 := Real.rpow_le_rpow (by norm_num) h16 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h3 : (16 : ℝ) ^ ((1 : ℝ) / 2) = 4 := by
        rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have h2 : (X : ℝ) ^ ((1 : ℝ) / 2 - δ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    have h3 : ((4 * M : ℕ) : ℝ) ≤ (X : ℝ) := by
      calc ((4 * M : ℕ) : ℝ) ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2 - δ) := by push_cast; linarith
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (X : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
    exact_mod_cast h3
  have hL2 := hXL2 X hX_L2 M hM_lo hM_hi
  have hpA := offdiagBound_t1245_of_atomic hδ hδ_le hX100 hsqrt_z0 hz₀_half
    hH_le hH_ge hM_le hQ4_le_X hlog30
  have hpC := offdiagBound_t6_of_atomic hδ hδ_le hX100 hH_le hQ4_le_X hL2 hlog20
  have hpB := offdiagBound_t3_of_atomic hδ hδ_le hX100 hz₀_ge3 hz₀_le_X hz₀_2k hE_le
    hQ₀_le hQ₀_ge hM_le (by omega) hlog20
  have _ := hQ₀_ge1
  unfold offdiagBoundTerm
  dsimp only at hpA hpB hpC ⊢
  have htarget_eq : 10 * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13 =
      10 * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) := by ring
  linarith only [hpA, hpB, hpC, htarget_eq]

end OffdiagBoundInstantiation

section DyadicTypeIIBound

/-- Atomic-parameter combination step for `harman_typeII_dyadic_bound`. -/
lemma harman_typeII_combine_of_atomic {C_off ε : ℝ} {X z₀ H M k Q₀ C_div C_gauss : ℕ}
    (hCoff_pos : 0 < C_off) (hX100 : 100000 ≤ X)
    (hz₀_ge3 : 3 ≤ z₀)
    (hz₀_half : (Real.log (X : ℝ)) ^ 30 / 2 ≤ (z₀ : ℝ))
    (hM_pos : 1 ≤ M)
    (hM_ge : (X : ℝ) ^ ((2504 : ℝ) / 10000) / 2 ≤ (M : ℝ))
    (hCdiv_le : (C_div : ℝ) ≤ 900 * (Real.log (X : ℝ) + 1) ^ 2)
    (hCgauss_le : (C_gauss : ℝ) ≤ 3600 * (Real.log (X : ℝ) + 1) ^ 2)
    (hoff : offdiagBoundTerm ε X z₀ H M k Q₀ ≤
      10 * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13)
    (hlog_diag : 1000000 * (Real.log (X : ℝ) + 1) ^ 18 ≤ (X : ℝ) ^ ((4 : ℝ) / 10000))
    (hlog_C1 : 36 * (1 + 10 * C_off) ≤ Real.log (X : ℝ)) :
    (1 : ℝ) ^ 2 * ((C_div : ℝ) + (C_gauss : ℝ)) *
      (2 * (boxK X : ℝ) * (boxP2 X : ℝ) / (z₀ : ℝ)) +
    3 * (1 : ℝ) ^ 2 * Real.sqrt (((X / M : ℕ) : ℝ) *
      ((C_gauss : ℝ) * (boxK X : ℝ) * (boxP2 X : ℝ) + C_off * offdiagBoundTerm ε X z₀ H M k Q₀)) ≤
    (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6 := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_ge10 : 10 ≤ Real.log (X : ℝ) := log_X_ge_ten hX100
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hKP2 : (boxK X : ℝ) * (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by
    calc (boxK X : ℝ) * (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4) :=
          mul_le_mul (boxK_le_rpow_half hX100) (boxP2_le_rpow_quarter hX100)
            (Nat.cast_nonneg _) (by positivity)
      _ = (X : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hX_pos]; norm_num
  -- Part 1
  have hp1 : (1 : ℝ) ^ 2 * ((C_div : ℝ) + (C_gauss : ℝ)) *
      (2 * (boxK X : ℝ) * (boxP2 X : ℝ) / (z₀ : ℝ)) ≤
      (1 : ℝ) / 2 * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6) := by
    have hlog1 : Real.log (X : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by linarith
    have hsumC2 : (C_div : ℝ) + (C_gauss : ℝ) ≤ 18000 * (Real.log (X : ℝ)) ^ 2 := by
      have hsq : (Real.log (X : ℝ) + 1) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
        calc _ ≤ (2 * Real.log (X : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) hlog1 2
          _ = 4 * (Real.log (X : ℝ)) ^ 2 := by ring
      linarith
    have hfrac : 2 * (boxK X : ℝ) * (boxP2 X : ℝ) / (z₀ : ℝ) ≤
        4 * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30 := by
      have h2kp : 2 * (boxK X : ℝ) * (boxP2 X : ℝ) ≤ 2 * (X : ℝ) ^ ((3 : ℝ) / 4) := by linarith
      calc 2 * (boxK X : ℝ) * (boxP2 X : ℝ) / (z₀ : ℝ)
          ≤ (2 * (X : ℝ) ^ ((3 : ℝ) / 4)) / ((Real.log (X : ℝ)) ^ 30 / 2) :=
            div_le_div₀ (by positivity) h2kp (by positivity) hz₀_half
        _ = 4 * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30 := by ring
    have hstep1 : (1 : ℝ) ^ 2 * ((C_div : ℝ) + (C_gauss : ℝ)) *
          (2 * (boxK X : ℝ) * (boxP2 X : ℝ) / (z₀ : ℝ)) ≤
        (18000 * (Real.log (X : ℝ)) ^ 2) * (4 * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30) := by
      rw [one_pow, one_mul]
      exact mul_le_mul hsumC2 hfrac (by positivity) (by positivity)
    have hstep2 : (18000 * (Real.log (X : ℝ)) ^ 2) *
          (4 * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30) ≤
        (1 : ℝ) / 2 * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6) := by
      have h30 : (Real.log (X : ℝ)) ^ 30 =
          (Real.log (X : ℝ)) ^ 2 * ((Real.log (X : ℝ)) ^ 6 * (Real.log (X : ℝ)) ^ 22) := by
        rw [← pow_add, ← pow_add]
      rw [h30]
      have hcanc : (18000 * (Real.log (X : ℝ)) ^ 2) *
          (4 * (X : ℝ) ^ ((3 : ℝ) / 4) /
            ((Real.log (X : ℝ)) ^ 2 * ((Real.log (X : ℝ)) ^ 6 * (Real.log (X : ℝ)) ^ 22))) =
          72000 * (X : ℝ) ^ ((3 : ℝ) / 4) / ((Real.log (X : ℝ)) ^ 6 * (Real.log (X : ℝ)) ^ 22) := by
        have hne : (Real.log (X : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hlogX_pos)
        calc _ = ((Real.log (X : ℝ)) ^ 2 * (72000 * (X : ℝ) ^ ((3 : ℝ) / 4))) /
                ((Real.log (X : ℝ)) ^ 2 * ((Real.log (X : ℝ)) ^ 6 * (Real.log (X : ℝ)) ^ 22)) := by
              rw [mul_div_assoc']; congr 1; ring
          _ = _ := mul_div_mul_left _ _ hne
      rw [hcanc, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h144k : (144000 : ℝ) ≤ (Real.log (X : ℝ)) ^ 22 := by
        have h6 : (144000 : ℝ) ≤ 10 ^ 6 := by norm_num
        have h6_le : (10 : ℝ) ^ 6 ≤ (Real.log (X : ℝ)) ^ 6 := pow_le_pow_left₀ (by norm_num) hlogX_ge10 6
        have h22 : (Real.log (X : ℝ)) ^ 6 ≤ (Real.log (X : ℝ)) ^ 22 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
        linarith
      have hnn : 0 ≤ (X : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (X : ℝ)) ^ 6 := by positivity
      nlinarith only [h144k, hnn]
    exact le_trans hstep1 hstep2
  -- Part 2
  have hp2 : 3 * (1 : ℝ) ^ 2 * Real.sqrt (((X / M : ℕ) : ℝ) *
      ((C_gauss : ℝ) * (boxK X : ℝ) * (boxP2 X : ℝ) + C_off * offdiagBoundTerm ε X z₀ H M k Q₀)) ≤
      (1 : ℝ) / 2 * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6) := by
    have hdiag : (C_gauss : ℝ) * (boxK X : ℝ) * (boxP2 X : ℝ) ≤
        (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13 := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (C_gauss : ℝ) * (Real.log (X : ℝ)) ^ 13 ≤ (X : ℝ) ^ ((4 : ℝ) / 10000) / 2 := by
        have hpow : (Real.log (X : ℝ) + 1) ^ 2 * (Real.log (X : ℝ)) ^ 13 ≤
            (Real.log (X : ℝ) + 1) ^ 18 := by
          have ha : (Real.log (X : ℝ)) ^ 13 ≤ (Real.log (X : ℝ) + 1) ^ 13 :=
            pow_le_pow_left₀ hlogX_pos.le (by linarith) 13
          calc _ ≤ (Real.log (X : ℝ) + 1) ^ 2 * (Real.log (X : ℝ) + 1) ^ 13 :=
                mul_le_mul_of_nonneg_left ha (by positivity)
            _ = (Real.log (X : ℝ) + 1) ^ 15 := by ring
            _ ≤ (Real.log (X : ℝ) + 1) ^ 18 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have hmul1 := mul_le_mul_of_nonneg_right hCgauss_le (show 0 ≤ (Real.log (X : ℝ)) ^ 13 by positivity)
        have hnn18 : 0 ≤ (Real.log (X : ℝ) + 1) ^ 18 := by positivity
        linarith only [hmul1, hpow, hlog_diag, hnn18]
      calc (C_gauss : ℝ) * (boxK X : ℝ) * (boxP2 X : ℝ) * (Real.log (X : ℝ)) ^ 13
          = ((C_gauss : ℝ) * (Real.log (X : ℝ)) ^ 13) * ((boxK X : ℝ) * (boxP2 X : ℝ)) := by ring
        _ ≤ ((X : ℝ) ^ ((4 : ℝ) / 10000) / 2) * (X : ℝ) ^ ((3 : ℝ) / 4) :=
            mul_le_mul h1 hKP2 (by positivity) (by positivity)
        _ = ((X : ℝ) ^ ((2504 : ℝ) / 10000) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
            have : (X : ℝ) ^ ((4 : ℝ) / 10000) * (X : ℝ) ^ ((3 : ℝ) / 4) =
                (X : ℝ) ^ ((2504 : ℝ) / 10000) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; norm_num
            linarith
        _ ≤ (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hM_ge (by positivity)
    have hinner : (C_gauss : ℝ) * (boxK X : ℝ) * (boxP2 X : ℝ) +
        C_off * offdiagBoundTerm ε X z₀ H M k Q₀ ≤
        (1 + 10 * C_off) * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) := by
      have hm := mul_le_mul_of_nonneg_left hoff hCoff_pos.le
      have heq : C_off * (10 * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) =
          10 * C_off * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) := by ring
      linarith only [hdiag, hm, heq]
    have hXM_le : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := by
      have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      rw [le_div_iff₀ hM_rpos]
      exact_mod_cast Nat.div_mul_le_self X M
    have hoff_nn : 0 ≤ offdiagBoundTerm ε X z₀ H M k Q₀ := by
      unfold offdiagBoundTerm
      have := log_natCast_add_one_nonneg (2 * M)
      have := log_natCast_add_one_nonneg (4 * M)
      have := log_natCast_add_one_nonneg z₀
      have := log_natCast_add_one_nonneg (boxP2 X)
      have := hz₀_ge3
      positivity
    have hrad : ((X / M : ℕ) : ℝ) *
        ((C_gauss : ℝ) * (boxK X : ℝ) * (boxP2 X : ℝ) + C_off * offdiagBoundTerm ε X z₀ H M k Q₀) ≤
        (1 + 10 * C_off) * ((X : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) := by
      have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast (by omega : 0 < M))
      calc _ ≤ ((X : ℝ) / (M : ℝ)) *
            ((1 + 10 * C_off) * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13)) :=
            mul_le_mul hXM_le hinner (by positivity) (by positivity)
        _ = (1 + 10 * C_off) * (((X : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2)) / (Real.log (X : ℝ)) ^ 13) := by
            field_simp
        _ = (1 + 10 * C_off) * ((X : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) := by
            congr 2
            conv_lhs => lhs; rw [← Real.rpow_one (X : ℝ)]
            rw [← Real.rpow_add hX_pos]; norm_num
    have hrad2 : (1 + 10 * C_off) * ((X : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 13) ≤
        ((1 : ℝ) / 6 * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6)) ^ 2 := by
      have hsq : ((1 : ℝ) / 6 * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6)) ^ 2 =
          (1 : ℝ) / 36 * ((X : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 12) := by
        rw [mul_pow, div_pow, div_pow, ← pow_mul, ← Real.rpow_natCast ((X : ℝ) ^ ((3 : ℝ) / 4)) 2,
            ← Real.rpow_mul hX_pos.le]
        norm_num
      rw [hsq, mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h13 : (Real.log (X : ℝ)) ^ 13 = (Real.log (X : ℝ)) ^ 12 * Real.log (X : ℝ) := by ring
      rw [h13]
      have hnn : 0 ≤ (X : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (X : ℝ)) ^ 12 := by positivity
      nlinarith only [hlog_C1, hnn]
    have hsqrt : Real.sqrt (((X / M : ℕ) : ℝ) *
        ((C_gauss : ℝ) * (boxK X : ℝ) * (boxP2 X : ℝ) + C_off * offdiagBoundTerm ε X z₀ H M k Q₀)) ≤
        (1 : ℝ) / 6 * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6) := by
      rw [Real.sqrt_le_left (by positivity)]
      exact le_trans hrad hrad2
    rw [one_pow, mul_one]
    linarith
  linarith [hp1, hp2]

/-- Main instantiated Type II dyadic comparison bound for `HarmanComparison`. -/
theorem harman_typeII_dyadic_bound (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ (1 : ℝ) / 1000) :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      let H := Nat.floor ((X : ℝ) ^ (δ / 100))
      ∀ (M : ℕ) (α β : ℕ → ℝ),
        Nat.floor ((X : ℝ) ^ ((2504 : ℝ) / 10000)) ≤ M →
        M ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ)) →
        (∀ m, |α m| ≤ 1) → (∀ r, |β r| ≤ 1) →
        (∀ n ∈ Finset.Icc 2 X,
          ((Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ n)).card ≤
            100 * (Nat.log 2 X + 1) ^ 2) →
        (∀ n ∈ Finset.Icc 2 X,
          ((primaryPrimitiveSet M).filter (fun w => α w.norm.natAbs ≠ 0 ∧ w.norm.natAbs ∣ n)).card ≤
            400 * (Nat.log 2 X + 1) ^ 2) →
        |∑ m ∈ Finset.Icc M (2 * M), ∑ r ∈ Finset.Icc 1 (X / M),
          if 2 ≤ m * r ∧ m * r ≤ X then
            α m * β r * ((boxPrimeCount X (m * r) : ℝ) - boxRoughSeqPiecewise X z₀ H (m * r))
          else 0| ≤
        (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6 := by
  have hε : 0 < δ / 200 := by positivity
  obtain ⟨C_off, hCoff_pos, hTII⟩ := prime_to_smooth_typeII_parametric (δ / 200) hε
  obtain ⟨X_E, hXE_100, hXE⟩ := typeII_E_and_z0_pow_bounds
  obtain ⟨X_off, hXoff_100, hXoff⟩ := offdiagBoundTerm_instantiated_bound δ hδ hδ_le
  obtain ⟨X_diag, hXdiag_100, hXdiag⟩ :=
    eventually_mul_log_add_one_pow_le_rpow 1000000 18 (show (0 : ℝ) < 4 / 10000 by norm_num)
  obtain ⟨X_small, hXsmall_100, hXsmall⟩ :=
    eventually_mul_log_add_one_pow_le_rpow 100000 10 (show 0 < δ / 100 by positivity)
  obtain ⟨R, hR⟩ := (Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (36 * (1 + 10 * C_off)))).exists_forall_of_atTop
  set X_C := max 100000 (Nat.ceil R)
  refine ⟨max X_E (max X_off (max X_diag (max X_small X_C))),
    le_trans hXE_100 (le_max_left _ _), fun X hX => ?_⟩
  have hX_E : X_E ≤ X := le_trans (le_max_left _ _) hX
  have hX_off : X_off ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
  have hX_diag : X_diag ≤ X :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX))
  have hX_small : X_small ≤ X :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)))
  have hX_C : X_C ≤ X :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)))
  have hX100 : 100000 ≤ X := le_trans hXE_100 hX_E
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  obtain ⟨hz₀_ge3, hz₀_le_P1, _, hz₀_half, _, _, _⟩ := hXE X hX_E
  have hlog_C1 : 36 * (1 + 10 * C_off) ≤ Real.log (X : ℝ) :=
    hR (X : ℝ) (le_trans (Nat.le_ceil R) (by exact_mod_cast le_trans (le_max_right _ _) hX_C))
  dsimp only
  have hbig_δ : (100000 : ℝ) ≤ (X : ℝ) ^ (δ / 100) := by
    have hs := hXsmall X hX_small
    have hp1 : (1 : ℝ) ≤ (Real.log (X : ℝ) + 1) ^ 10 :=
      one_le_pow₀ (by linarith [Real.log_nonneg hX_ge1])
    linarith only [hs, hp1]
  have hH_ge1 : 1 ≤ Nat.floor ((X : ℝ) ^ (δ / 100)) := Nat.le_floor (by linarith)
  have hLH : 4 * Nat.floor ((X : ℝ) ^ (δ / 100)) ≤ boxP2 X - (boxP1 X - 1) := by
    have hH_le : (Nat.floor ((X : ℝ) ^ (δ / 100)) : ℝ) ≤ (X : ℝ) ^ (δ / 100) :=
      Nat.floor_le (by positivity)
    have hdiff : (X : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ ((boxP2 X - (boxP1 X - 1) : ℕ) : ℝ) :=
      boxP2_sub_boxP1_ge_rpow_quarter_div_8 hX100
    have h1 : (32 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4 - δ / 100) :=
      le_trans (by norm_num) (le_trans hbig_δ (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)))
    have h2 : 32 * (X : ℝ) ^ (δ / 100) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      calc 32 * (X : ℝ) ^ (δ / 100)
          ≤ (X : ℝ) ^ ((1 : ℝ) / 4 - δ / 100) * (X : ℝ) ^ (δ / 100) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (X : ℝ) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_add hX_pos]; ring_nf
    have hr : ((4 * Nat.floor ((X : ℝ) ^ (δ / 100)) : ℕ) : ℝ) ≤
        ((boxP2 X - (boxP1 X - 1) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hr
  have hQ₀_ge2 : 2 ≤ Nat.floor ((X : ℝ) ^ (δ / 10)) := by
    have h1 : (X : ℝ) ^ (δ / 100) ≤ (X : ℝ) ^ (δ / 10) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    exact Nat.le_floor (by linarith)
  intro M α β hM_lo hM_hi hα hβ hC_div hC_gauss
  have hM_ge : (X : ℝ) ^ ((2504 : ℝ) / 10000) / 2 ≤ (M : ℝ) := by
    have h1 : (X : ℝ) ^ ((2504 : ℝ) / 10000) - 1 <
        (Nat.floor ((X : ℝ) ^ ((2504 : ℝ) / 10000)) : ℝ) := by
      have := Nat.lt_floor_add_one ((X : ℝ) ^ ((2504 : ℝ) / 10000)); linarith
    have h2 : (Nat.floor ((X : ℝ) ^ ((2504 : ℝ) / 10000)) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_lo
    have h3 : (2 : ℝ) ≤ (X : ℝ) ^ ((2504 : ℝ) / 10000) := by
      have h16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 16 ≤ X)
      have h4 := Real.rpow_le_rpow (by norm_num) h16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h5 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
      have h6 : (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) ^ ((2504 : ℝ) / 10000) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      linarith
    linarith
  have hM_pos : 1 ≤ M := by
    have h1 : (2 : ℝ) ≤ (X : ℝ) ^ ((2504 : ℝ) / 10000) := by
      have h16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 16 ≤ X)
      have h4 := Real.rpow_le_rpow (by norm_num) h16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h5 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
      have h6 : (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) ^ ((2504 : ℝ) / 10000) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      linarith
    have h2 : (1 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast h2
  have hXM_pos : 1 ≤ X / M := by
    have hM_le_X : M ≤ X := by
      have h1 : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ) :=
        le_trans (by exact_mod_cast hM_hi) (Nat.floor_le (by positivity))
      have h2 : (X : ℝ) ^ ((1 : ℝ) / 2 - δ) ≤ (X : ℝ) :=
        le_trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (show (1 : ℝ) / 2 - δ ≤ 1 by linarith))
          (by rw [Real.rpow_one])
      exact_mod_cast le_trans h1 h2
    exact Nat.div_pos hM_le_X hM_pos
  have hQ₀_le_2M : Nat.floor ((X : ℝ) ^ (δ / 10)) ≤ 2 * M := by
    have h1 : (Nat.floor ((X : ℝ) ^ (δ / 10)) : ℝ) ≤ (X : ℝ) ^ (δ / 10) :=
      Nat.floor_le (by positivity)
    have h2 : (X : ℝ) ^ (δ / 10) ≤ (X : ℝ) ^ ((2504 : ℝ) / 10000) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    have h3 : (Nat.floor ((X : ℝ) ^ (δ / 10)) : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  have hmain := hTII X (Nat.floor ((Real.log (X : ℝ)) ^ 30)) (Nat.floor ((X : ℝ) ^ (δ / 100)))
    M (Nat.floor (Real.log (X : ℝ) / (2000 * Real.log (Real.log (X : ℝ)))))
    (Nat.floor ((X : ℝ) ^ (δ / 10)))
    (100 * (Nat.log 2 X + 1) ^ 2) (400 * (Nat.log 2 X + 1) ^ 2) 1 α β
    hX100 hz₀_ge3 hz₀_le_P1 hH_ge1 hLH hM_pos hXM_pos hQ₀_ge2 hQ₀_le_2M
    (by norm_num) hα hβ hC_div hC_gauss
  have hlog2_le : (Nat.log 2 X : ℝ) + 1 ≤ 3 * (Real.log (X : ℝ) + 1) := by
    have h1 := nat_log2_le_two_mul_log (show 1 ≤ X by omega)
    have h2 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_ge1
    linarith
  have hCdiv_le : ((100 * (Nat.log 2 X + 1) ^ 2 : ℕ) : ℝ) ≤ 900 * (Real.log (X : ℝ) + 1) ^ 2 := by
    push_cast
    have hsq := pow_le_pow_left₀ (by positivity) hlog2_le 2
    linarith
  have hCgauss_le : ((400 * (Nat.log 2 X + 1) ^ 2 : ℕ) : ℝ) ≤ 3600 * (Real.log (X : ℝ) + 1) ^ 2 := by
    push_cast
    have hsq := pow_le_pow_left₀ (by positivity) hlog2_le 2
    linarith
  have hcomb := harman_typeII_combine_of_atomic hCoff_pos hX100 hz₀_ge3 hz₀_half hM_pos hM_ge
    hCdiv_le hCgauss_le (hXoff X hX_off M hM_lo hM_hi) (hXdiag X hX_diag) hlog_C1
  exact le_trans hmain hcomb

end DyadicTypeIIBound

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

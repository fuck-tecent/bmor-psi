import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Boxes

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.MinorScale (Apache-2.0). -/

open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold.Minor

variable {K : Type} [Field K] [NumberField K]

/-- Elementary bounds for the integer logarithmic cutoffs. -/
theorem log_ge (C : ℝ) : ∀ᶠ X : ℕ in atTop, C ≤ Real.log (X : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

theorem scale_le (A X : ℕ) : (scale A X : ℝ) ≤ Real.log (X : ℝ) ^ A :=
  Nat.floor_le (pow_nonneg (Real.log_natCast_nonneg X) _)

theorem scale_pos (A : ℕ) {X : ℕ} (h : 1 ≤ Real.log (X : ℝ)) : 1 ≤ scale A X :=
  Nat.le_floor (by simpa using one_le_pow₀ (n := A) h)

theorem scale_mono {A B X : ℕ} (h : 1 ≤ Real.log (X : ℝ)) (hab : A ≤ B) :
    scale A X ≤ scale B X :=
  Nat.floor_mono (pow_le_pow_right₀ h hab)

theorem major_mono {A B X : ℕ} {t : Fr K} (hab : A ≤ B) (ht : major A X t) :
    major B X t := by
  obtain ⟨r, hr, hrA, hw⟩ := ht
  exact ⟨r, hr, hrA.trans hab, hw.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast hab) (Nat.cast_nonneg X))⟩

theorem scale_small (A : ℕ) : ∀ᶠ X : ℕ in atTop, scale A X < X := by
  have he := ((isLittleO_log_rpow_rpow_atTop (A : ℝ) (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he, eventually_gt_atTop 0] with X h hx
  have hX : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hx
  change ‖Real.log (X : ℝ) ^ (A : ℝ)‖ ≤ (1 / 2 : ℝ) * ‖(X : ℝ) ^ (1 : ℝ)‖ at h
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg hX.le,
    Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) _)] at h
  exact_mod_cast (lt_of_le_of_lt (scale_le A X) (by linarith : Real.log (X : ℝ) ^ A < (X : ℝ)))

theorem scale_large (A : ℕ) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C * Real.log (X : ℝ) ^ A ≤ (scale (A + 1) X : ℝ) := by
  filter_upwards [log_ge (C + 1), log_ge 1] with X h h1
  have hp : 1 ≤ Real.log (X : ℝ) ^ A := one_le_pow₀ h1
  have hmul := mul_le_mul_of_nonneg_left h (zero_le_one.trans hp)
  have hf : Real.log (X : ℝ) ^ (A + 1) < (scale (A + 1) X : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  rw [pow_succ] at hf
  linarith

theorem scale_growth (A d : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ X : ℕ in atTop, C * (scale A X : ℝ) ^ d ≤ (scale (A * d + 1) X : ℝ) := by
  filter_upwards [scale_large (A * d) C] with X h
  rw [pow_mul] at h
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (scale_le A X) d) hC) h

/-- The estimate is uniform in the bounded integer argument, including zero. -/
theorem log_bound (d : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, (n : ℝ) ≤ C * (X : ℝ) ^ d →
      1 + Real.log (n : ℝ) ≤ Real.log (X : ℝ) ^ 2 := by
  filter_upwards [log_ge (1 + Real.log C + (d : ℝ)), log_ge 1, eventually_gt_atTop 0] with X h h1 hx
  intro n hn
  have hCpos := lt_of_lt_of_le zero_lt_one hC
  have hX : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hx
  by_cases h0 : n = 0
  · subst n
    simpa using one_le_pow₀ (n := 2) h1
  have hb := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0) hn
  rw [Real.log_mul hCpos.ne' (pow_pos hX _).ne', Real.log_pow] at hb
  have hlogC := Real.log_nonneg hC
  nlinarith only [hb, mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg X),
    mul_le_mul_of_nonneg_left h1 (add_nonneg zero_le_one hlogC)]

theorem dyadic_count (d : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, (n : ℝ) ≤ C * (X : ℝ) ^ d →
      (Nat.log 2 n : ℝ) + 1 ≤ Real.log (X : ℝ) ^ 3 := by
  filter_upwards [log_bound d hC, log_ge 2] with X h h2
  intro n hn
  have hlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    by_cases hn0 : n = 0
    · simp [hn0]
    have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hn0
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) hpow
  have hb : (Nat.log 2 n : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) ^ 2 := by
    have ht : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith only [h n hn, hlog, mul_le_mul_of_nonneg_left ht
      (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))]
  rw [pow_succ, mul_comm (Real.log _ ^ 2)]
  exact hb.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))

theorem skip_nonneg (K : Type) [Field K] [NumberField K] (B X : ℕ) :
    0 ≤ skipBound K B X :=
  div_nonneg (by positivity) (pow_nonneg (Real.log_natCast_nonneg X) _)

theorem skip_mul (K : Type) [Field K] [NumberField K] (B k : ℕ)
    {X : ℕ} (hX : 0 < Real.log (X : ℝ)) :
    Real.log (X : ℝ) ^ k * skipBound K (B + k) X = skipBound K B X := by
  unfold skipBound
  rw [pow_add]
  field_simp

end CMGold.Minor
end

import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.ShortDefs

/-! Scale comparisons for a moving interval and a short Fourier window. -/

namespace GranTwist

open Filter

private theorem loglog_envelope (A : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ X : ℝ, 1 ≤ Real.log X → Real.log X ≤ L ^ (A+1) →
      Real.log (Real.log X) ^ 8 ≤ L ^ (9/10:ℝ) := by
  let K : ℝ := ((A + 1 : ℕ) : ℝ)
  have hk : 0 < K := by unfold K; positivity
  have hs := (isLittleO_log_rpow_rpow_atTop 8 (show (0:ℝ) < 9/10 by norm_num)).bound
    (show 0 < (K ^ 8)⁻¹ by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ), hs] with L hL h
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hlog := Real.log_nonneg hL
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
    Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _), ← Nat.cast_ofNat (n := 8),
    Real.rpow_natCast, le_inv_mul_iff₀ (by positivity)] at h
  intro X hX hX'
  calc
    _ ≤ Real.log (L ^ (A + 1)) ^ 8 :=
      pow_le_pow_left₀ (Real.log_nonneg hX)
        (Real.log_le_log (lt_of_lt_of_le zero_lt_one hX) hX') _
    _ ≤ _ := by rw [Real.log_pow, mul_pow]; exact h

private theorem log_half_lower :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℕ, Real.exp (L ^ (199/200:ℝ)) / 2 ≤ (D:ℝ) →
      L ^ (9/10:ℝ) ≤ Real.log ((D:ℝ)/2) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (show (0:ℝ) < 19/200 by norm_num)).eventually (eventually_ge_atTop 2),
    (tendsto_rpow_atTop (show (0:ℝ) < 9/10 by norm_num)).eventually (eventually_ge_atTop 16)]
    with L hL h1 h2
  intro D hD
  have hd : 0 < (D:ℝ) := lt_of_lt_of_le (by positivity) hD
  have he : L ^ (199/200:ℝ) ≤ Real.log (4 * ((D:ℝ)/2)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith
  rw [Real.log_mul (by norm_num) (by positivity),
    show (199/200:ℝ) = 19/200 + 9/10 by norm_num, Real.rpow_add hL] at he
  linarith only [he, h2, mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ L ^ (9/10:ℝ)),
    Real.log_le_self (show (0:ℝ) ≤ 4 by norm_num)]

theorem short_params (A : ℕ) (hA : 1000 ≤ A) (X₀ : ℝ) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧
      ∀ N Y T : ℝ, Real.exp (L^A) ≤ N → N ≤ Real.exp (2 * L^A) →
      N ≤ Y → Y ≤ N * L → N ^ (11/10:ℝ) ≤ |T| → |T| ≤ N^3 →
      ∀ (X : ℝ) (D : ℕ), Y/2 ≤ X → X ≤ Y * Real.exp (200 * L) →
      Real.exp (L ^ (199/200:ℝ)) / 2 ≤ (D:ℝ) → (D:ℝ) ≤ Real.exp (2 * L) →
        X₀ ≤ X ∧ 1 ≤ X ∧ shortRange X ((D:ℝ)/2) ∧
        X ^ (21/20:ℝ) ≤ |T| ∧ |T| ≤ X^4 ∧ L ^ (9/10:ℝ) ≤ Real.log ((D:ℝ)/2) := by
  filter_upwards [eventually_ge_atTop (100000:ℝ), eventually_ge_atTop X₀,
    loglog_envelope A, log_half_lower,
    (tendsto_rpow_atTop (show (0:ℝ) < 9/10 by norm_num)).eventually (eventually_ge_atTop 16)]
    with L hL hL₀ henv hhalf hpow
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  refine ⟨hL1, ?_⟩
  intro N Y T hN hN' hY hY' hT hT' X D hX hX' hD hD'
  have hN0 := lt_of_lt_of_le (Real.exp_pos _) hN
  have hY0 := lt_of_lt_of_le hN0 hY
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hNlow := (Real.le_log_iff_exp_le hN0).mpr hN
  have hNhigh := (Real.log_le_iff_le_exp hN0).mpr hN'
  have hg : 100000 * L ≤ L ^ A := by
    calc
      _ ≤ L ^ 2 := by rw [sq]; gcongr
      _ ≤ _ := pow_le_pow_right₀ hL1 (by omega)
  have hxl : Real.log N - 2 ≤ Real.log X := by
    have h := Real.log_le_log (by positivity : 0 < N / 2) (by linarith : N/2 ≤ X)
    rw [Real.log_div hN0.ne' (by norm_num)] at h
    linarith only [h, Real.log_le_self (show (0:ℝ) ≤ 2 by norm_num)]
  have hxu : Real.log X ≤ Real.log N + 201 * L := by
    have h := Real.log_le_log hX0
      (hX'.trans (mul_le_mul_of_nonneg_right hY' (Real.exp_pos _).le))
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hN0.ne' hL0.ne',
      Real.log_exp] at h
    linarith only [h, Real.log_le_self hL0.le]
  have hLX : L ≤ Real.log X := by linarith only [hL1, hg, hNlow, hxl]
  have hXlog := hL1.trans hLX
  have hx := hLX.trans (Real.log_le_self hX0.le)
  have hH := hhalf D hD
  refine ⟨hL₀.trans hx, hL1.trans hx, ⟨?_, ?_, ?_⟩, ?_, ?_, hH⟩
  · exact hpow.trans (hH.trans (Real.log_le_self (by positivity)))
  · refine (show (D:ℝ) / 2 ≤ Real.exp (2 * L) by linarith).trans ?_
    rw [Real.rpow_def_of_pos hX0, Real.exp_le_exp]
    linarith only [hL1, hg, hNlow, hxl]
  · refine (henv X hXlog ?_).trans hH
    rw [pow_succ]
    have hmul := mul_le_mul_of_nonneg_left (show 3 ≤ L by linarith)
      (by positivity : 0 ≤ L ^ A)
    linarith only [hL1, hxu, hNhigh, hg, hmul]
  · refine le_trans ?_ hT
    rw [Real.rpow_def_of_pos hX0, Real.rpow_def_of_pos hN0, Real.exp_le_exp]
    linarith only [hL1, hg, hNlow, hxu]
  · refine le_trans hT' ?_
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
    linarith only [hL1, hg, hNlow, hxl]

end GranTwist

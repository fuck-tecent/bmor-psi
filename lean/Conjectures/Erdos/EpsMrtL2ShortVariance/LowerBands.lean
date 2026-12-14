import Conjectures.Erdos.P1201

namespace MrtShortVariance

open Filter Finset OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical Topology

noncomputable section

def bandLength (L H : ℝ) : ℝ := min H (Real.exp (L ^ (1 / 20 : ℝ)))

def lengthRate (H : ℝ) : ℝ := (Real.log (Real.log H) / Real.log H) ^ 2

private theorem lower_band_length_bounds :
    ∀ᶠ h : ℝ in atTop,
      let P := mellinFirstPrime h
      let Q := mellinLastPrime h
      let R := mellinResolution h
      10 ≤ h ∧ 2 * Real.exp 1 ≤ P ∧ P ≤ Q ∧ 2 ≤ Real.log P ∧ 1 ≤ Real.log Q ∧
      8192 * (Real.log (Real.log Q) + 1) ≤ (1 / 12 : ℝ) * Real.log P ∧
      2 ≤ R ∧ Q ≤ h ∧
      Real.log (⌈h ^ 2⌉₊ : ℝ) ≤ P * Real.log 2 ∧
      (Real.log P / Real.log Q) ^ 2 = (600000 : ℝ) ^ 2 * lengthRate h ∧
      1 / h ≤ lengthRate h ∧ 1 / P ≤ lengthRate h ∧ 1 / R ≤ lengthRate h := by
  have hh := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_mellin_application_scales, mellinResolution_eventually,
    eventually_ge_atTop (10 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 4,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1, hh]
    with h hsc hres h10 hlog hll hh
  dsimp only
  let P := mellinFirstPrime h
  let Q := mellinLastPrime h
  let R := mellinResolution h
  let L := Real.log h
  have hh₀ : 0 < h := by linarith
  have hL₀ : 0 < L := by dsimp [L]; linarith
  have hL₁ : 1 ≤ L := by dsimp [L]; linarith
  obtain ⟨hP, hPQ, hLP, hLQ, hbudget, hR⟩ := hsc
  have hQ : Q ≤ h := Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
  have hLogP : Real.log P = 300000 * Real.log L := Real.log_rpow hL₀ _
  have hLogQ : Real.log Q = L / 2 := by
    unfold Q mellinLastPrime
    rw [Real.log_rpow hh₀]
    ring
  have hRatio : (Real.log P / Real.log Q) ^ 2 = (600000 : ℝ) ^ 2 * lengthRate h := by
    rw [hLogP, hLogQ]
    unfold lengthRate L
    ring
  have hk : (⌈h ^ 2⌉₊ : ℝ) ≤ 2 * h ^ 2 := by
    linarith [Nat.ceil_lt_add_one (sq_nonneg h), one_le_pow₀ (by linarith : 1 ≤ h) (n := 2)]
  have hd : Real.log (⌈h ^ 2⌉₊ : ℝ) ≤ P * Real.log 2 := by
    have hpos : (0 : ℝ) < (⌈h ^ 2⌉₊ : ℝ) :=
      (sq_pos_of_pos hh₀).trans_le (Nat.le_ceil _)
    have hL₂ : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at hh
      exact hh
    have hLP : 6 * L ≤ P := by
      have hL₄ : 4 ≤ L := hlog
      calc
        _ ≤ L ^ (3 : ℕ) := by
          have hh := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by norm_num) hL₄ 2) hL₀.le
          nlinarith only [hh, hL₀]
        _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
    calc
      _ ≤ Real.log (2 * h ^ 2) := Real.log_le_log hpos hk
      _ ≤ 3 * L := by rw [Real.log_mul (by norm_num) (pow_ne_zero _ hh₀.ne'), Real.log_pow]; norm_num; linarith
      _ ≤ _ := by
        have hh := mul_le_mul hLP h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (show 0 ≤ P by linarith [Real.exp_pos 1])
        linarith
  have hHpow : L ^ 2 ≤ h := by
    simpa only [id_eq, Real.norm_of_nonneg (sq_nonneg (Real.log h)),
      Real.norm_of_nonneg hh₀.le, one_mul] using hh
  have hPpow : L ^ 2 ≤ P := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
  have hRpow : L ^ 2 ≤ R := by
    change _ ≤ mellinResolution h
    rw [hres, ← Real.rpow_natCast, Real.rpow_def_of_pos hL₀]
    apply Real.exp_le_exp.mpr
    have hhalf := Real.log_nonpos (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    change 1 ≤ Real.log L at hll
    norm_num
    linarith
  have hr : 1 / L ^ 2 ≤ lengthRate h := by
    unfold lengthRate
    rw [div_pow]
    exact div_le_div_of_nonneg_right (one_le_pow₀ hll) (sq_nonneg _)
  exact ⟨h10, hP, hPQ, hLP, hLQ, hbudget, hR, hQ, hd, hRatio,
    (one_div_le_one_div_of_le (sq_pos_of_pos hL₀) hHpow).trans hr,
    (one_div_le_one_div_of_le (sq_pos_of_pos hL₀) hPpow).trans hr,
    (one_div_le_one_div_of_le (sq_pos_of_pos hL₀) hRpow).trans hr⟩

private theorem cap_length_rate :
    ∀ᶠ L : ℝ in atTop, lengthRate (Real.exp (L ^ (1 / 20 : ℝ))) ≤ 1 / L ^ (1 / 50 : ℝ) := by
  have hh := (log_power_div_power_tendsto_zero 2 (by norm_num : (0 : ℝ) < 2 / 25)).eventually
    (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hh, eventually_ge_atTop (1 : ℝ)] with L hh hL
  have hL₀ : 0 < L := by linarith
  unfold lengthRate
  rw [Real.log_exp, Real.log_rpow hL₀, div_pow, mul_pow, ← Real.rpow_mul_natCast hL₀.le]
  rw [Real.rpow_ofNat, div_le_iff₀ (Real.rpow_pos_of_pos hL₀ _), one_mul] at hh
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
    (by positivity)).trans
  rw [mul_div_assoc, ← Real.rpow_sub hL₀, show (2 / 25 : ℝ) - 1 / 20 * (2 : ℕ) = -(1 / 50) by norm_num,
    Real.rpow_neg hL₀.le]
  simpa only [one_div] using mul_le_of_le_one_left
    (show 0 ≤ (L ^ (1 / 50 : ℝ))⁻¹ by positivity) (show ((1 / 20 : ℝ) ^ 2) ≤ 1 by norm_num)

set_option maxHeartbeats 1300000 in
theorem lower_band_parameters :
    ∃ H₀ : ℝ, 10 ≤ H₀ ∧ ∀ᶠ L : ℝ in atTop,
      ∀ H : ℝ, H₀ ≤ H →
      let h := bandLength L H
      let P := mellinFirstPrime h
      let Q := mellinLastPrime h
      let R := mellinResolution h
      ∃ hQ : 1 ≤ Real.log Q,
      let J := mellinBandCount Q (Real.sqrt L) hQ
      1 ≤ h ∧ h ≤ H ∧ 2 * Real.exp 1 ≤ P ∧ P ≤ Q ∧ 2 ≤ Real.log P ∧
      8192 * (Real.log (Real.log Q) + 1) ≤ (1 / 12 : ℝ) * Real.log P ∧
      2 ≤ R ∧ R ≤ L ^ (1250 : ℝ) ∧ 8 ≤ J ∧ Q ≤ H ∧
      Real.log (⌈h ^ 2⌉₊ : ℝ) ≤ P * Real.log 2 ∧
      (Real.log P / Real.log Q) ^ 2 ≤ (600000 : ℝ) ^ 2 * (lengthRate H + 1 / L ^ (1 / 50 : ℝ)) ∧
      1 / h ≤ lengthRate H + 1 / L ^ (1 / 50 : ℝ) ∧
      1 / P ≤ lengthRate H + 1 / L ^ (1 / 50 : ℝ) ∧
      1 / R ≤ lengthRate H + 1 / L ^ (1 / 50 : ℝ) := by
  obtain ⟨H₁, hlen⟩ := eventually_atTop.mp lower_band_length_bounds
  let H₀ := max 10 H₁
  refine ⟨H₀, le_max_left _ _, ?_⟩
  have htop := Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20))
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_ge_atTop ((8 : ℝ) ^ 34)
  filter_upwards [htop.eventually_ge_atTop H₀, hlarge, cap_length_rate, eventually_ge_atTop (1 : ℝ)]
    with L htop hlarge hcap hL
  intro H hH
  dsimp only
  let h := bandLength L H
  let P := mellinFirstPrime h
  let Q := mellinLastPrime h
  let R := mellinResolution h
  have hh : H₀ ≤ h := le_min hH htop
  have hhcap : h ≤ Real.exp (L ^ (1 / 20 : ℝ)) := min_le_right _ _
  have hhH : h ≤ H := min_le_left _ _
  obtain ⟨hh10, hP, hPQ, hLP, hQ, hres, hR, hQh, hD, hrate, hih, hiP, hiR⟩ :=
    hlen h ((le_max_right 10 H₁).trans hh)
  let J := mellinBandCount Q (Real.sqrt L) hQ
  have hL₀ : 0 < L := by linarith
  have hh₀ : 0 < h := by linarith
  have hlogScale : Real.log h ≤ L ^ (1 / 20 : ℝ) := by
    have hh := Real.log_le_log hh₀ hhcap
    rwa [Real.log_exp] at hh
  have hJ : 8 ≤ J := by
    by_contra! hj
    have hb := (mellinBandCount_next Q (Real.sqrt L) hQ).trans_le
      (mrt_log_band_upper_mono hQ (by omega) (show J + 1 ≤ 8 by omega))
    have hq : Real.log Q ≤ L ^ (1 / 20 : ℝ) := Real.log_le_log
      (Real.rpow_pos_of_pos hh₀ _) hQh |>.trans hlogScale
    have hmax : Real.log (mrtBandUpper Q 8) ≤ Real.sqrt L := by
      calc
        _ ≤ (8 : ℝ) ^ 34 * (L ^ (1 / 20 : ℝ)) ^ (8 : ℕ) := by
          simp only [mrtBandUpper, Real.log_exp, Nat.cast_ofNat]
          gcongr
        _ = (8 : ℝ) ^ 34 * L ^ (2 / 5 : ℝ) := by rw [← Real.rpow_mul_natCast hL₀.le]; norm_num
        _ ≤ L ^ (1 / 10 : ℝ) * L ^ (2 / 5 : ℝ) := mul_le_mul_of_nonneg_right hlarge (by positivity)
        _ = _ := by rw [← Real.rpow_add hL₀, Real.sqrt_eq_rpow]; norm_num
    exact (not_lt_of_ge hmax) hb
  have hRcap : R ≤ L ^ (1250 : ℝ) := by
    have hlogQ : 0 ≤ Real.log (Real.log Q) := Real.log_nonneg hQ
    calc
      _ ≤ Real.exp ((1 / 12 : ℝ) * Real.log P) := by
        unfold R mellinResolution mrtBaseResolution
        apply Real.exp_le_exp.mpr
        linarith
      _ = (Real.log h) ^ (25000 : ℕ) := by
        rw [show Real.log P = 300000 * Real.log (Real.log h) from
          Real.log_rpow (Real.log_pos (by linarith)) _, ← Real.rpow_natCast,
          Real.rpow_def_of_pos (Real.log_pos (by linarith))]
        congr 1
        push_cast
        ring
      _ ≤ (L ^ (1 / 20 : ℝ)) ^ (25000 : ℕ) := pow_le_pow_left₀
        (Real.log_nonneg (by linarith)) hlogScale _
      _ = _ := by rw [← Real.rpow_mul_natCast hL₀.le]; norm_num
  have hRate : lengthRate h ≤ lengthRate H + 1 / L ^ (1 / 50 : ℝ) := by
    rcases le_total H (Real.exp (L ^ (1 / 20 : ℝ))) with hle | hle
    · rw [show h = H from min_eq_left hle]
      exact le_add_of_nonneg_right (by positivity)
    · rw [show h = Real.exp (L ^ (1 / 20 : ℝ)) from min_eq_right hle]
      exact hcap.trans (le_add_of_nonneg_left (sq_nonneg _))
  exact ⟨hQ, by linarith, hhH, hP, hPQ, hLP, hres, hR, hRcap, hJ, hQh.trans hhH, hD,
    hrate.trans_le (mul_le_mul_of_nonneg_left hRate (by positivity)), hih.trans hRate,
    hiP.trans hRate, hiR.trans hRate⟩

end

end MrtShortVariance

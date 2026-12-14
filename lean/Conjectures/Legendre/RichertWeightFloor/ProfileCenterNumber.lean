import Mathlib

section ProfileCenterDefPart

namespace LegendreFloor.Sieve
noncomputable section

/-- The limiting one-dimensional sieve density at unit logarithmic cutoff. -/
def center := Real.exp (-Real.eulerMascheroniConstant)

theorem center_pos : 0 < center := Real.exp_pos _

end
end LegendreFloor.Sieve

end ProfileCenterDefPart

section ProfileLogPart

open Finset

namespace LegendreFloor.Sieve

noncomputable section

/-- The first twenty terms of the logarithm series in the variable
`x = (a - 1) / (a + 1)`. -/
def profileLogLow (x : ℝ) : ℝ :=
  2 * ∑ i ∈ range 20, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)

/-- The finite sum with a geometric upper bound for its tail. -/
def profileLogHigh (x : ℝ) : ℝ :=
  profileLogLow x + 2 * (x ^ 41 / (41 * (1 - x ^ 2)))

private theorem profileLog_tail {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    1 / 2 * Real.log ((1 + x) / (1 - x)) ≤
      (∑ i ∈ range 20, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) +
        x ^ 41 / (41 * (1 - x ^ 2)) := by
  let E (y : ℝ) :=
    y ^ 41 / (41 * (1 - x ^ 2)) -
      (1 / 2 * Real.log ((1 + y) / (1 - y)) -
        (∑ i ∈ range 20, y ^ (2 * i + 1) / (2 * (i : ℝ) + 1)))
  let E' (y : ℝ) := y ^ 40 / (1 - x ^ 2) - y ^ 40 / (1 - y ^ 2)
  have hden : 0 < 1 - x ^ 2 := sub_pos.mpr (by
    simpa using pow_lt_pow_left₀ hx₁ hx₀ (by norm_num : 2 ≠ 0))
  have hE (y : ℝ) (hy : y ∈ Set.Icc 0 x) : HasDerivAt E (E' y) y := by
    have h₁ := Real.hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range 20
      (show -1 < y by linarith only [hy.1]) (hy.2.trans_lt hx₁)
    have h₂ := (hasDerivAt_pow 41 y).div_const (41 * (1 - x ^ 2))
    convert h₂.sub h₁ using 1
    dsimp only [E']
    rw [← pow_mul]
    norm_num
    field_simp [hden.ne']
  have hmono : MonotoneOn E (Set.Icc 0 x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
      (fun y hy => (hE y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hE y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have hy' : y ∈ Set.Icc 0 x := interior_subset hy
    have hysq := pow_le_pow_left₀ hy'.1 hy'.2 2
    have hden' := sub_le_sub_left hysq 1
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) hden hden')
  have h := hmono ⟨le_rfl, hx₀⟩ ⟨hx₀, le_rfl⟩ hx₀
  have hE₀ : E 0 = 0 := by simp [E, pow_add]
  rw [hE₀] at h
  dsimp only [E] at h
  linarith only [h]

theorem profileLog_bounds (a : ℝ) (ha : 1 ≤ a) :
    profileLogLow ((a - 1) / (a + 1)) ≤ Real.log a ∧
      Real.log a ≤ profileLogHigh ((a - 1) / (a + 1)) := by
  let x := (a - 1) / (a + 1)
  have ha₁ : 0 < a + 1 := by linarith only [ha]
  have hx₀ : 0 ≤ x := div_nonneg (sub_nonneg.mpr ha) ha₁.le
  have hx₁ : x < 1 := (div_lt_one ha₁).2 (by linarith)
  have harg : (1 + x) / (1 - x) = a := by
    apply (div_eq_iff (sub_pos.mpr hx₁).ne').2
    dsimp only [x]
    field_simp [ha₁.ne']
    ring
  have hlo := Real.sum_range_le_log_div hx₀ hx₁ 20
  have hhi := profileLog_tail hx₀ hx₁
  rw [harg] at hlo hhi
  change profileLogLow x ≤ Real.log a ∧ Real.log a ≤ profileLogHigh x
  constructor
  · unfold profileLogLow
    linarith only [hlo]
  · unfold profileLogHigh profileLogLow
    linarith only [hhi]

/-- The two bounds differ by at most one billionth for inputs between one and four. -/
theorem profileLog_gap_le {a : ℝ} (ha : 1 ≤ a) (ha₄ : a ≤ 4) :
    profileLogHigh ((a - 1) / (a + 1)) - profileLogLow ((a - 1) / (a + 1)) ≤
      1 / 1000000000 := by
  let x := (a - 1) / (a + 1)
  have ha₁ : 0 < a + 1 := by linarith only [ha]
  have hx₀ : 0 ≤ x := div_nonneg (sub_nonneg.mpr ha) ha₁.le
  have hx₃ : x ≤ 3 / 5 := (div_le_iff₀ ha₁).2 (by linarith only [ha₄])
  have hden : 41 * (1 - (3 / 5 : ℝ) ^ 2) ≤ 41 * (1 - x ^ 2) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ hx₀ hx₃ 2) 1) (by norm_num)
  change profileLogHigh x - profileLogLow x ≤ _
  simp only [profileLogHigh, add_sub_cancel_left]
  calc
    _ ≤ 2 * ((3 / 5 : ℝ) ^ 41 / (41 * (1 - (3 / 5 : ℝ) ^ 2))) :=
      mul_le_mul_of_nonneg_left
        (div_le_div₀ (by positivity) (pow_le_pow_left₀ hx₀ hx₃ 41) (by norm_num) hden)
        (by norm_num)
    _ ≤ _ := by norm_num

theorem profile_log_five_thirds : Real.log (5 / 3) ≤ 5108257 / 10000000 := by
  refine (profileLog_bounds (5 / 3) (by norm_num)).2.trans ?_
  norm_num [profileLogHigh, profileLogLow, sum_range_succ]

end

end LegendreFloor.Sieve

end ProfileLogPart

section ProfileCenterNumberPart

open Filter Set
open scoped Topology

namespace LegendreFloor.Sieve

noncomputable section

private def emCorrection (b x : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * x⁻¹ + (1 / 12 : ℝ) * (x⁻¹) ^ 2 -
    (1 / 120 : ℝ) * (x⁻¹) ^ 4 + b * (x⁻¹) ^ 6

private def emCorrectionDeriv (b x : ℝ) : ℝ :=
  1 / (2 * x ^ 2) - 1 / (6 * x ^ 3) + 1 / (30 * x ^ 5) - (6 * b) / x ^ 7

private theorem hasDerivAt_emCorrection (b : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (emCorrection b) (emCorrectionDeriv b x) x := by
  let h := hasDerivAt_inv hx
  apply ((((h.const_mul (-(1 / 2 : ℝ))).fun_add ((h.fun_pow 2).const_mul (1 / 12 : ℝ))).fun_sub
    ((h.fun_pow 4).const_mul (1 / 120 : ℝ))).fun_add ((h.fun_pow 6).const_mul b)).congr_deriv
  norm_num [emCorrectionDeriv]
  field_simp [hx]
  ring

private def emStep (b x : ℝ) : ℝ :=
  (x + 1)⁻¹ - (Real.log (x + 1) - Real.log x) +
    (emCorrection b (x + 1) - emCorrection b x)

private def emStepDeriv (b x : ℝ) : ℝ :=
  -((x + 1) ^ 2)⁻¹ - ((x + 1)⁻¹ - x⁻¹) +
    (emCorrectionDeriv b (x + 1) - emCorrectionDeriv b x)

private theorem hasDerivAt_emStep (b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (emStep b) (emStepDeriv b x) x := by
  have h₁ : 0 < x + 1 := by linarith only [hx]
  have hd := (hasDerivAt_id' x).add_const 1
  have hi := (hasDerivAt_inv h₁.ne').comp x hd
  have hl := ((Real.hasDerivAt_log h₁.ne').comp x hd).fun_sub (Real.hasDerivAt_log hx.ne')
  have hc := ((hasDerivAt_emCorrection b h₁.ne').comp x hd).fun_sub (hasDerivAt_emCorrection b hx.ne')
  unfold emStep emStepDeriv
  simpa only [Function.comp_def, mul_one] using (hi.fun_sub hl).fun_add hc

private theorem emStepDeriv_lower {x : ℝ} (hx : 0 < x) :
    emStepDeriv 0 x ≤ 0 := by
  have hx₁ : 0 < x + 1 := by linarith only [hx]
  have he : emStepDeriv 0 x =
      -(7 * x ^ 2 + 49 * x ^ 3 + 112 * x ^ 4 + 105 * x ^ 5 + 35 * x ^ 6) /
        (210 * x ^ 7 * (x + 1) ^ 7) := by
    unfold emStepDeriv emCorrectionDeriv
    field_simp [hx.ne', hx₁.ne']
    ring
  rw [he]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

private theorem emStepDeriv_upper {x : ℝ} (hx : 0 < x) :
    0 ≤ emStepDeriv (1 / 252) x := by
  have hx₁ : 0 < x + 1 := by linarith only [hx]
  have he : emStepDeriv (1 / 252) x =
      (5 + 35 * x + 98 * x ^ 2 + 126 * x ^ 3 + 63 * x ^ 4) /
        (210 * x ^ 7 * (x + 1) ^ 7) := by
    unfold emStepDeriv emCorrectionDeriv
    field_simp [hx.ne', hx₁.ne']
    ring
  rw [he]
  positivity

private theorem tendsto_emCorrection (b : ℝ) : Tendsto (emCorrection b) atTop (𝓝 0) := by
  let h : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  unfold emCorrection
  simpa using ((((h.const_mul (-(1 / 2 : ℝ))).add ((h.pow 2).const_mul (1 / 12 : ℝ))).sub
    ((h.pow 4).const_mul (1 / 120 : ℝ))).add ((h.pow 6).const_mul b))

private theorem tendsto_emStep (b : ℝ) : Tendsto (emStep b) atTop (𝓝 0) := by
  have hAdd : Tendsto (fun x : ℝ => x + 1) atTop atTop := tendsto_atTop_add_const_right atTop 1 tendsto_id
  have hInv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hAdd
  have hCorr := tendsto_emCorrection b
  unfold emStep
  simpa only [Function.comp_def, sub_zero, add_zero] using
    (hInv.sub (Real.tendsto_log_comp_add_sub_log 1)).add ((hCorr.comp hAdd).sub hCorr)

private theorem emStep_lower {x : ℝ} (hx : 0 < x) : 0 ≤ emStep 0 x := by
  have h : AntitoneOn (emStep 0) (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht => (hasDerivAt_emStep 0 ht).continuousAt.continuousWithinAt)
    · intro t ht
      rw [interior_Ioi] at ht
      exact (hasDerivAt_emStep 0 ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      rw [(hasDerivAt_emStep 0 ht).deriv]
      exact emStepDeriv_lower ht
  apply le_of_tendsto (tendsto_emStep 0)
  filter_upwards [eventually_ge_atTop x] with t ht
  exact h hx (hx.trans_le ht) ht

private theorem emStep_upper {x : ℝ} (hx : 0 < x) : emStep (1 / 252) x ≤ 0 := by
  have h : MonotoneOn (emStep (1 / 252)) (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht => (hasDerivAt_emStep (1 / 252) ht).continuousAt.continuousWithinAt)
    · intro t ht
      rw [interior_Ioi] at ht
      exact (hasDerivAt_emStep (1 / 252) ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      rw [(hasDerivAt_emStep (1 / 252) ht).deriv]
      exact emStepDeriv_upper ht
  apply ge_of_tendsto (tendsto_emStep (1 / 252))
  filter_upwards [eventually_ge_atTop x] with t ht
  exact h hx (hx.trans_le ht) ht

private def emApprox (b : ℝ) (n : ℕ) : ℝ :=
  (harmonic (n + 1) : ℝ) - Real.log ((n : ℝ) + 1) + emCorrection b ((n : ℝ) + 1)

private theorem emApprox_step (b : ℝ) (n : ℕ) :
    emApprox b (n + 1) - emApprox b n = emStep b ((n : ℝ) + 1) := by
  unfold emApprox emStep
  rw [harmonic_succ (n + 1)]
  push_cast
  ring

private theorem tendsto_emApprox (b : ℝ) :
    Tendsto (emApprox b) atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hAdd : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have h := (Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)).add
    ((tendsto_emCorrection b).comp hAdd)
  unfold emApprox
  simpa only [Function.comp_def, Nat.cast_succ, add_zero] using h

private theorem emApprox_bounds (n : ℕ) :
    emApprox 0 n ≤ Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant ≤ emApprox (1 / 252) n := by
  have hlo : Monotone (emApprox 0) := by
    apply monotone_nat_of_le_succ
    intro m
    apply sub_nonneg.mp
    rw [emApprox_step]
    exact emStep_lower (by positivity)
  have hhi : Antitone (emApprox (1 / 252)) := by
    apply antitone_nat_of_succ_le
    intro m
    apply sub_nonpos.mp
    rw [emApprox_step]
    exact emStep_upper (by positivity)
  exact ⟨hlo.ge_of_tendsto (tendsto_emApprox 0) n, hhi.le_of_tendsto (tendsto_emApprox (1 / 252)) n⟩

private theorem harmonic32_bounds :
    (4058495195436520102 / 1000000000000000000 : ℚ) ≤ harmonic 32 ∧
      harmonic 32 ≤ (4058495195436520103 / 1000000000000000000 : ℚ) := by
  decide +kernel

private theorem log_two_center_bounds :
    (693147180559945309 / 1000000000000000000 : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ (693147180559945310 / 1000000000000000000 : ℝ) := by
  obtain ⟨hl, hu⟩ := profileLog_bounds 2 (by norm_num)
  exact ⟨le_trans (by norm_num [profileLogLow, Finset.sum_range_succ]) hl,
    hu.trans (by norm_num [profileLogHigh, profileLogLow, Finset.sum_range_succ])⟩

private theorem eulerGamma_center_bounds :
    (5772156648978 / 10000000000000 : ℝ) ≤ Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant ≤ (5772156649016 / 10000000000000 : ℝ) := by
  have hHlo := Rat.cast_le (K := ℝ).mpr harmonic32_bounds.1
  have hHhi := Rat.cast_le (K := ℝ).mpr harmonic32_bounds.2
  obtain ⟨hlo, hhi⟩ := emApprox_bounds 31
  have hlog : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    norm_num
  norm_num [emApprox, emCorrection] at hlo hhi
  rw [hlog] at hlo hhi
  norm_num at hHlo hHhi
  exact ⟨by linarith only [hHlo, log_two_center_bounds.2, hlo],
    by linarith only [hHhi, log_two_center_bounds.1, hhi]⟩

theorem center_lower : (56145948356 / 100000000000 : ℝ) ≤ center := by
  have h := (profileLog_bounds (100000000000 / 56145948356) (by norm_num)).1
  have hb : (5772156649016 / 10000000000000 : ℝ) ≤
      profileLogLow (((100000000000 / 56145948356 : ℝ) - 1) /
        ((100000000000 / 56145948356 : ℝ) + 1)) := by
    norm_num [profileLogLow, Finset.sum_range_succ]
  have hγ := eulerGamma_center_bounds.2.trans (hb.trans h)
  unfold center
  apply (Real.log_le_iff_le_exp (by norm_num)).mp
  have hlog : Real.log (56145948356 / 100000000000 : ℝ) =
      -Real.log (100000000000 / 56145948356 : ℝ) := by
    rw [← Real.log_inv]
    congr 1
    norm_num
  rw [hlog]
  exact neg_le_neg hγ

theorem center_upper : center ≤ (56145948357 / 100000000000 : ℝ) := by
  have h := (profileLog_bounds (100000000000 / 56145948357) (by norm_num)).2
  have hb : profileLogHigh (((100000000000 / 56145948357 : ℝ) - 1) /
        ((100000000000 / 56145948357 : ℝ) + 1)) ≤
      (5772156648978 / 10000000000000 : ℝ) := by
    norm_num [profileLogHigh, profileLogLow, Finset.sum_range_succ]
  have hγ := h.trans (hb.trans eulerGamma_center_bounds.1)
  unfold center
  apply (Real.le_log_iff_exp_le (by norm_num)).mp
  have hlog : Real.log (56145948357 / 100000000000 : ℝ) =
      -Real.log (100000000000 / 56145948357 : ℝ) := by
    rw [← Real.log_inv]
    congr 1
    norm_num
  rw [hlog]
  exact neg_le_neg hγ

end

end LegendreFloor.Sieve

end ProfileCenterNumberPart

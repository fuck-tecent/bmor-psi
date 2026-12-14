import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.V4ToV0Core
import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace HeathBrown1979

open Complex Real MeasureTheory Set Filter
open scoped Topology
open AnalyticNumberTheory.AnalyticTools.Gamma
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

noncomputable section

/-! ### Section 1: `G4 t (c + iv)` vs `(t / (2π))^{2(c+iv)}` and `V4 - V0` -/

set_option maxHeartbeats 800000 in
/-- Explicit `O((1 + |v|)³ / t²)` asymptotic for `G4 t (c + iv)` vs `(t / (2π))^{2(c+iv)}`. -/
lemma norm_G4_sub_pow_le {c : ℝ} (hc : 0 < c) :
    ∃ K T0 : ℝ, 0 < K ∧ 4 ≤ T0 ∧ ∀ {t v : ℝ}, T0 ≤ t → |v| ≤ Real.sqrt t →
      ‖G4 t ((c : ℂ) + (v : ℂ) * Complex.I) -
        (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((c : ℂ) + (v : ℂ) * Complex.I)))‖ ≤
        K * (1 + |v|) ^ 3 * t ^ (2 * c - 2) := by
  obtain ⟨KR, hKR, hR⟩ := norm_stirlingRemainder_diff_le hc
  let c1 : ℝ := (1 + c) ^ 3
  let K0 : ℝ := 2 * KR + 400 * c1 + 400 * (1 + c) ^ 2
  let T0 : ℝ := max (max 16 (16 * c ^ 2)) (max (16 * (c + 2) ^ 2) ((16 * K0) ^ 2 + 16))
  have hK0 : 0 < K0 := by dsimp [K0, c1]; positivity
  have hT0_16 : 16 ≤ T0 := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨200 * K0 * (2 * Real.pi) ^ (-2 * c) + 1, T0, by positivity, by linarith only [hT0_16], ?_⟩
  intro t v ht hv
  have ht16 : 16 ≤ t := le_trans hT0_16 ht
  have ht_pos : 0 < t := by linarith only [ht16]
  have hy_pos : 0 < t / 2 := by linarith only [ht16]
  have ht_R : max 16 (16 * c ^ 2) ≤ t := le_trans (le_max_left _ _) ht
  have ht_c2 : 16 * (c + 2) ^ 2 ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)
  let w : ℂ := (c : ℂ) + (v : ℂ) * Complex.I
  let a : ℂ := (1 / 4 : ℂ) + w / 2
  let b : ℂ := (1 / 4 : ℂ)
  have hw_norm : ‖w‖ ≤ (c + 1) * (1 + |v|) := by
    have h1 : ‖w‖ ≤ c + |v| := by
      calc ‖w‖ ≤ ‖(c : ℂ)‖ + ‖(v : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = c + |v| := by simp [Complex.norm_real, abs_of_pos hc]
    nlinarith only [h1, hc, abs_nonneg v]
  have ha_norm : ‖a‖ ≤ (c + 1) * (1 + |v|) := by
    have h1 : ‖a‖ ≤ 1 / 4 + ‖w‖ / 2 := by
      calc ‖a‖ ≤ ‖(1 / 4 : ℂ)‖ + ‖w / 2‖ := norm_add_le _ _
        _ = 1 / 4 + ‖w‖ / 2 := by simp
    nlinarith only [h1, hw_norm, hc, abs_nonneg v]
  have hcv_le : (c + 1) * (1 + |v|) ≤ t / 2 := by
    have hsq : Real.sqrt t ≤ t / (4 * (c + 2)) := by
      rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
      have h1 : 16 * (c + 2) ^ 2 * t ≤ t * t := by nlinarith only [ht_c2, ht_pos]
      linarith only [h1, show (4 * (c + 2)) ^ 2 = 16 * (c + 2) ^ 2 by ring]
    have h1_le : 1 ≤ t / (4 * (c + 2)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [ht_c2, hc]
    have h1v_le : 1 + |v| ≤ 2 * (t / (4 * (c + 2))) := by linarith only [hv.trans hsq, h1_le]
    have hmul : (c + 1) * (1 + |v|) ≤ (c + 2) * (2 * (t / (4 * (c + 2)))) :=
      mul_le_mul (by linarith only [hc]) h1v_le (by positivity) (by positivity)
    have hsimp : (c + 2) * (2 * (t / (4 * (c + 2)))) = t / 2 := by
      field_simp [(by linarith only [hc] : c + 2 ≠ 0)]; ring
    linarith only [hmul, hsimp]
  have ha_le_half : ‖a‖ ≤ (t / 2) / 2 := by
    have ha1 : ‖a‖ ≤ (c + 1) * (1 + |v|) / 2 := by
      have h1 : ‖a‖ ≤ 1 / 4 + (c + |v|) / 2 := by
        have h1a : ‖w‖ ≤ c + |v| := by
          calc ‖w‖ ≤ ‖(c : ℂ)‖ + ‖(v : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = c + |v| := by simp [Complex.norm_real, abs_of_pos hc]
        have h1b : ‖a‖ ≤ 1 / 4 + ‖w‖ / 2 := by
          calc ‖a‖ ≤ ‖(1 / 4 : ℂ)‖ + ‖w / 2‖ := norm_add_le _ _
            _ = 1 / 4 + ‖w‖ / 2 := by simp
        linarith only [h1a, h1b]
      nlinarith only [h1, hc, abs_nonneg v]
    linarith only [ha1, hcv_le]
  have hb_le_half : ‖b‖ ≤ (t / 2) / 2 := by
    dsimp [b]; simp only [norm_div, norm_one, Complex.norm_ofNat]; linarith only [ht16]
  have hu_a : ‖a / (((t / 2 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 2 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy_pos, Complex.norm_I, mul_one,
      div_le_iff₀ hy_pos]
    linarith only [ha_le_half]
  have hu_b : ‖b / (((t / 2 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 2 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy_pos, Complex.norm_I, mul_one,
      div_le_iff₀ hy_pos]
    linarith only [hb_le_half]
  have hslit_ap : a + ((t / 2 : ℝ) : ℂ) * Complex.I ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left; simp [a, w]; linarith only [hc]
  have hslit_am : a - ((t / 2 : ℝ) : ℂ) * Complex.I ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left; simp [a, w]; linarith only [hc]
  have hslit_bp : b + ((t / 2 : ℝ) : ℂ) * Complex.I ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left; simp [b]
  have hslit_bm : b - ((t / 2 : ℝ) : ℂ) * Complex.I ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left; simp [b]
  have hlog_a := clog_add_I_mul_eq hy_pos ha_le_half
  have hlog_b := clog_add_I_mul_eq hy_pos hb_le_half
  let yC : ℂ := ((t / 2 : ℝ) : ℂ) * Complex.I
  have hyC_ne : yC ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne') Complex.I_ne_zero
  have hyC_norm : ‖yC‖ = t / 2 := by
    dsimp [yC]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy_pos, Complex.norm_I, mul_one]
  let Ea : ℂ := (a - 1 / 2 + yC) * Complex.log (1 + a / yC) +
    (a - 1 / 2 - yC) * Complex.log (1 - a / yC) - 2 * a
  let Eb : ℂ := (b - 1 / 2 + yC) * Complex.log (1 + b / yC) +
    (b - 1 / 2 - yC) * Complex.log (1 - b / yC) - 2 * b
  let ER : ℂ := (stirlingRemainder (a + yC) - stirlingRemainder (b + yC)) +
    (stirlingRemainder (a - yC) - stirlingRemainder (b - yC))
  have hgam_ratio :
      (Complex.Gamma (a + yC) * Complex.Gamma (a - yC)) /
        (Complex.Gamma (b + yC) * Complex.Gamma (b - yC)) =
      Complex.exp (w * ((Real.log (t / 2) : ℝ) : ℂ) + (Ea - Eb + ER)) := by
    rw [complex_gamma_eq_stirling hslit_ap, complex_gamma_eq_stirling hslit_am,
      complex_gamma_eq_stirling hslit_bp, complex_gamma_eq_stirling hslit_bm]
    have hne_ap : a + yC ≠ 0 := Complex.slitPlane_ne_zero hslit_ap
    have hne_am : a - yC ≠ 0 := Complex.slitPlane_ne_zero hslit_am
    have hne_bp : b + yC ≠ 0 := Complex.slitPlane_ne_zero hslit_bp
    have hne_bm : b - yC ≠ 0 := Complex.slitPlane_ne_zero hslit_bm
    have hsq_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [Complex.cpow_def_of_ne_zero hne_ap, Complex.cpow_def_of_ne_zero hne_am,
      Complex.cpow_def_of_ne_zero hne_bp, Complex.cpow_def_of_ne_zero hne_bm]
    have hcombine : ∀ (s1 s2 z1 z2 : ℂ),
        ((Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp z1 * Complex.exp s1) *
          ((Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp z2 * Complex.exp s2) =
        ((Real.sqrt (2 * Real.pi) : ℂ) ^ 2) * Complex.exp (z1 + s1 + z2 + s2) := fun s1 s2 z1 z2 => by
      have h1 : Complex.exp (z1 + s1 + z2 + s2) =
          Complex.exp z1 * Complex.exp s1 * Complex.exp z2 * Complex.exp s2 := by
        simp only [Complex.exp_add]
      rw [h1]; ring
    rw [hcombine, hcombine, mul_div_mul_left _ _ (pow_ne_zero 2 hsq_ne), ← Complex.exp_sub]
    congr 1
    change (Complex.log (a + yC) * (a + yC - 1 / 2) + (-(a + yC) + stirlingRemainder (a + yC)) +
        Complex.log (a - yC) * (a - yC - 1 / 2) + (-(a - yC) + stirlingRemainder (a - yC))) -
      (Complex.log (b + yC) * (b + yC - 1 / 2) + (-(b + yC) + stirlingRemainder (b + yC)) +
        Complex.log (b - yC) * (b - yC - 1 / 2) + (-(b - yC) + stirlingRemainder (b - yC))) = _
    rw [hlog_a.1, hlog_a.2, hlog_b.1, hlog_b.2]
    dsimp only [Ea, Eb, ER, a, b, yC]
    ring
  have hEa_bd : ‖Ea‖ ≤ 96 * (c + 1) ^ 3 * (1 + |v|) ^ 3 / t ^ 2 := by
    let ua : ℂ := a / yC
    have h2a : yC * (2 * ua) = 2 * a := by
      dsimp [ua]; rw [← mul_assoc, mul_comm yC 2, mul_assoc, mul_div_cancel₀ _ hyC_ne]
    have hsplit : Ea = (a - 1 / 2) * (Complex.log (1 + ua) + Complex.log (1 - ua)) +
        yC * (Complex.log (1 + ua) - Complex.log (1 - ua) - 2 * ua) := by
      dsimp only [Ea, ua]
      have h1 : yC * (Complex.log (1 + a / yC) - Complex.log (1 - a / yC) - 2 * (a / yC)) =
          yC * Complex.log (1 + a / yC) - yC * Complex.log (1 - a / yC) - 2 * a := by
        rw [mul_sub, mul_sub, h2a]
      rw [h1]; ring
    have hlog_u := norm_clog_one_add_sub_one_sub_le hu_a
    have hua_norm : ‖ua‖ = ‖a‖ / (t / 2) := by dsimp [ua]; rw [norm_div, hyC_norm]
    have ha12 : ‖a - 1 / 2‖ ≤ 2 * (c + 1) * (1 + |v|) := by
      have h1 : ‖a - 1 / 2‖ ≤ ‖a‖ + 1 / 2 := by simpa using norm_sub_le a (1 / 2 : ℂ)
      nlinarith only [h1, ha_norm, hc, abs_nonneg v]
    rw [hsplit]
    have htri : ‖(a - 1 / 2) * (Complex.log (1 + ua) + Complex.log (1 - ua)) +
          yC * (Complex.log (1 + ua) - Complex.log (1 - ua) - 2 * ua)‖ ≤
        ‖a - 1 / 2‖ * ‖Complex.log (1 + ua) + Complex.log (1 - ua)‖ +
          ‖yC‖ * ‖Complex.log (1 + ua) - Complex.log (1 - ua) - 2 * ua‖ := by
      calc ‖_ + _‖ ≤ ‖(a - 1 / 2) * (Complex.log (1 + ua) + Complex.log (1 - ua))‖ +
              ‖yC * (Complex.log (1 + ua) - Complex.log (1 - ua) - 2 * ua)‖ := norm_add_le _ _
        _ = _ := by rw [norm_mul, norm_mul]
    have ht1 : ‖a - 1 / 2‖ * ‖Complex.log (1 + ua) + Complex.log (1 - ua)‖ ≤
        (2 * (c + 1) * (1 + |v|)) * (8 * (‖a‖ / (t / 2)) ^ 2) := by
      rw [← hua_norm]
      exact mul_le_mul ha12 hlog_u.2 (norm_nonneg _) (by positivity)
    have ht2 : ‖yC‖ * ‖Complex.log (1 + ua) - Complex.log (1 - ua) - 2 * ua‖ ≤
        (t / 2) * (8 * (‖a‖ / (t / 2)) ^ 3) := by
      rw [hyC_norm, ← hua_norm]
      exact mul_le_mul_of_nonneg_left hlog_u.1 hy_pos.le
    have hpow2 : (‖a‖ / (t / 2)) ^ 2 ≤ ((c + 1) * (1 + |v|) / (t / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ha_norm hy_pos.le) 2
    have hpow3 : (‖a‖ / (t / 2)) ^ 3 ≤ ((c + 1) * (1 + |v|) / (t / 2)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ha_norm hy_pos.le) 3
    have ht1' : (2 * (c + 1) * (1 + |v|)) * (8 * (‖a‖ / (t / 2)) ^ 2) ≤
        64 * (c + 1) ^ 3 * (1 + |v|) ^ 3 / t ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow2 (by norm_num : (0 : ℝ) ≤ 8))
        (by positivity : 0 ≤ 2 * (c + 1) * (1 + |v|))
      have heq : (2 * (c + 1) * (1 + |v|)) * (8 * ((c + 1) * (1 + |v|) / (t / 2)) ^ 2) =
          64 * (c + 1) ^ 3 * (1 + |v|) ^ 3 / t ^ 2 := by field_simp [ht_pos.ne']; ring
      linarith only [h1, heq]
    have ht2' : (t / 2) * (8 * (‖a‖ / (t / 2)) ^ 3) ≤ 32 * (c + 1) ^ 3 * (1 + |v|) ^ 3 / t ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow3 (by norm_num : (0 : ℝ) ≤ 8)) hy_pos.le
      have heq : (t / 2) * (8 * ((c + 1) * (1 + |v|) / (t / 2)) ^ 3) =
          32 * (c + 1) ^ 3 * (1 + |v|) ^ 3 / t ^ 2 := by field_simp [ht_pos.ne']; ring
      linarith only [h1, heq]
    linarith only [htri, ht1, ht2, ht1', ht2',
      show 64 * (c + 1) ^ 3 * (1 + |v|) ^ 3 / t ^ 2 + 32 * (c + 1) ^ 3 * (1 + |v|) ^ 3 / t ^ 2 =
        96 * (c + 1) ^ 3 * (1 + |v|) ^ 3 / t ^ 2 by ring]
  have hEb_bd : ‖Eb‖ ≤ 100 / t ^ 2 := by
    let ub : ℂ := b / yC
    have h2b : yC * (2 * ub) = 2 * b := by
      dsimp [ub]; rw [← mul_assoc, mul_comm yC 2, mul_assoc, mul_div_cancel₀ _ hyC_ne]
    have hsplit : Eb = (b - 1 / 2) * (Complex.log (1 + ub) + Complex.log (1 - ub)) +
        yC * (Complex.log (1 + ub) - Complex.log (1 - ub) - 2 * ub) := by
      dsimp only [Eb, ub]
      have h1 : yC * (Complex.log (1 + b / yC) - Complex.log (1 - b / yC) - 2 * (b / yC)) =
          yC * Complex.log (1 + b / yC) - yC * Complex.log (1 - b / yC) - 2 * b := by
        rw [mul_sub, mul_sub, h2b]
      rw [h1]; ring
    have hlog_u := norm_clog_one_add_sub_one_sub_le hu_b
    have hub_norm : ‖ub‖ = (1 / 4 : ℝ) / (t / 2) := by
      dsimp [ub, b]; rw [norm_div, hyC_norm]; norm_num
    have hb12 : ‖b - 1 / 2‖ = 1 / 4 := by
      dsimp [b]; rw [show (1 / 4 : ℂ) - 1 / 2 = -(1 / 4 : ℂ) by ring, norm_neg]; norm_num
    rw [hsplit]
    have htri : ‖(b - 1 / 2) * (Complex.log (1 + ub) + Complex.log (1 - ub)) +
          yC * (Complex.log (1 + ub) - Complex.log (1 - ub) - 2 * ub)‖ ≤
        ‖b - 1 / 2‖ * ‖Complex.log (1 + ub) + Complex.log (1 - ub)‖ +
          ‖yC‖ * ‖Complex.log (1 + ub) - Complex.log (1 - ub) - 2 * ub‖ := by
      calc ‖_ + _‖ ≤ ‖(b - 1 / 2) * (Complex.log (1 + ub) + Complex.log (1 - ub))‖ +
              ‖yC * (Complex.log (1 + ub) - Complex.log (1 - ub) - 2 * ub)‖ := norm_add_le _ _
        _ = _ := by rw [norm_mul, norm_mul]
    have ht1 : ‖b - 1 / 2‖ * ‖Complex.log (1 + ub) + Complex.log (1 - ub)‖ ≤
        (1 / 4) * (8 * ((1 / 4 : ℝ) / (t / 2)) ^ 2) := by
      rw [hb12, ← hub_norm]; exact mul_le_mul_of_nonneg_left hlog_u.2 (by norm_num)
    have ht2 : ‖yC‖ * ‖Complex.log (1 + ub) - Complex.log (1 - ub) - 2 * ub‖ ≤
        (t / 2) * (8 * ((1 / 4 : ℝ) / (t / 2)) ^ 3) := by
      rw [hyC_norm, ← hub_norm]; exact mul_le_mul_of_nonneg_left hlog_u.1 hy_pos.le
    have heq : (1 / 4) * (8 * ((1 / 4 : ℝ) / (t / 2)) ^ 2) + (t / 2) * (8 * ((1 / 4 : ℝ) / (t / 2)) ^ 3) =
        1 / t ^ 2 := by field_simp [ht_pos.ne']; ring
    have hle100 : (1 : ℝ) / t ^ 2 ≤ 100 / t ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg t)
    linarith only [htri, ht1, ht2, heq, hle100]
  have hER_bd : ‖ER‖ ≤ 2 * KR * (1 + |v|) / t ^ 2 := by
    have hRp := hR ht_R hv
    dsimp only [ER, a, b, yC, w]
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ KR * (1 + |v|) / t ^ 2 + KR * (1 + |v|) / t ^ 2 := add_le_add hRp.1 hRp.2
      _ = 2 * KR * (1 + |v|) / t ^ 2 := by ring
  let Egam : ℂ := Ea - Eb + ER
  have h1v_ge1 : (1 : ℝ) ≤ 1 + |v| := by linarith only [abs_nonneg v]
  have h1v_le3 : 1 + |v| ≤ (1 + |v|) ^ 3 := le_self_pow₀ h1v_ge1 (by norm_num)
  have h1v2_le3 : (1 + |v|) ^ 2 ≤ (1 + |v|) ^ 3 := pow_le_pow_right₀ h1v_ge1 (by norm_num)
  have h1_le3 : (1 : ℝ) ≤ (1 + |v|) ^ 3 := one_le_pow₀ h1v_ge1
  have hEgam_bd : ‖Egam‖ ≤ K0 * (1 + |v|) ^ 3 / t ^ 2 := by
    have htri : ‖Egam‖ ≤ ‖Ea‖ + ‖Eb‖ + ‖ER‖ := by
      have h1 : ‖(Ea - Eb) + ER‖ ≤ ‖Ea - Eb‖ + ‖ER‖ := norm_add_le (Ea - Eb) ER
      have h2 : ‖Ea - Eb‖ ≤ ‖Ea‖ + ‖Eb‖ := norm_sub_le Ea Eb
      linarith only [h1, h2]
    have h1 : ‖Ea‖ ≤ 96 * c1 * (1 + |v|) ^ 3 / t ^ 2 := by
      dsimp [c1]; rw [add_comm 1 c]; exact hEa_bd
    have h2 : ‖Eb‖ ≤ 100 * c1 * (1 + |v|) ^ 3 / t ^ 2 := by
      have hc1 : 1 ≤ c1 := one_le_pow₀ (by linarith only [hc])
      refine hEb_bd.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg t))
      nlinarith only [hc1, h1_le3]
    have h3 : ‖ER‖ ≤ 2 * KR * (1 + |v|) ^ 3 / t ^ 2 :=
      hER_bd.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1v_le3 (by positivity)) (sq_nonneg t))
    have hK0_ge : 96 * c1 + 100 * c1 + 2 * KR ≤ K0 := by
      have hc1_nn : 0 ≤ c1 := by dsimp [c1]; positivity
      have hsq_nn : 0 ≤ (1 + c) ^ 2 := sq_nonneg _
      dsimp [K0]; linarith only [hc1_nn, hsq_nn]
    calc ‖Egam‖ ≤ (96 * c1 + 100 * c1 + 2 * KR) * (1 + |v|) ^ 3 / t ^ 2 := by
          linarith only [htri, h1, h2, h3,
            show 96 * c1 * (1 + |v|) ^ 3 / t ^ 2 + 100 * c1 * (1 + |v|) ^ 3 / t ^ 2 +
              2 * KR * (1 + |v|) ^ 3 / t ^ 2 = (96 * c1 + 100 * c1 + 2 * KR) * (1 + |v|) ^ 3 / t ^ 2 by ring]
      _ ≤ K0 * (1 + |v|) ^ 3 / t ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK0_ge (by positivity)) (sq_nonneg t)
  let P : ℂ := (((1 / 2 : ℂ) + w) ^ 2 + (t : ℂ) ^ 2) * ((-(1 / 2 : ℂ) + w) ^ 2 + (t : ℂ) ^ 2) /
    ((1 / 4 : ℂ) + (t : ℂ) ^ 2) ^ 2
  have hdenP_ne : (1 / 4 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [pow_two] at this; nlinarith only [this, ht16]
  have hdenP_ge : t ^ 2 ≤ ‖(1 / 4 : ℂ) + (t : ℂ) ^ 2‖ := by
    have hre : ((1 / 4 : ℂ) + (t : ℂ) ^ 2).re = 1 / 4 + t ^ 2 := by simp [pow_two]
    have := Complex.re_le_norm ((1 / 4 : ℂ) + (t : ℂ) ^ 2)
    linarith only [hre, this]
  have hP_sub_one : ‖P - 1‖ ≤ 8 * (1 + c) ^ 2 * (1 + |v|) ^ 2 / t ^ 2 := by
    let q1 : ℂ := (w + w ^ 2) / ((1 / 4 : ℂ) + (t : ℂ) ^ 2)
    let q2 : ℂ := (-w + w ^ 2) / ((1 / 4 : ℂ) + (t : ℂ) ^ 2)
    have hPeq : P - 1 = q1 + q2 + q1 * q2 := by
      have h1 : 1 + q1 = (((1 / 2 : ℂ) + w) ^ 2 + (t : ℂ) ^ 2) / ((1 / 4 : ℂ) + (t : ℂ) ^ 2) := by
        dsimp [q1]; rw [one_add_div hdenP_ne]; congr 1; ring
      have h2 : 1 + q2 = ((-(1 / 2 : ℂ) + w) ^ 2 + (t : ℂ) ^ 2) / ((1 / 4 : ℂ) + (t : ℂ) ^ 2) := by
        dsimp [q2]; rw [one_add_div hdenP_ne]; congr 1; ring
      have hPfac : P = (1 + q1) * (1 + q2) := by
        rw [h1, h2, div_mul_div_comm, ← sq]
      rw [hPfac]; ring
    have hw_sq_le : ‖w‖ ^ 2 ≤ (1 + c) ^ 2 * (1 + |v|) ^ 2 := by
      have h1' : ‖w‖ ≤ (1 + c) * (1 + |v|) := by rw [add_comm 1 c]; exact hw_norm
      exact (pow_le_pow_left₀ (norm_nonneg _) h1' 2).trans_eq (mul_pow _ _ 2)
    have hw_le2 : ‖w‖ ≤ (1 + c) ^ 2 * (1 + |v|) ^ 2 := by
      have h1' : ‖w‖ ≤ (1 + c) * (1 + |v|) := by rw [add_comm 1 c]; exact hw_norm
      have hc1 : 1 ≤ 1 + c := by linarith only [hc]
      have hprod : (1 + c) * (1 + |v|) ≤ ((1 + c) * (1 + |v|)) ^ 2 :=
        le_self_pow₀ (by nlinarith only [hc1, h1v_ge1]) (by norm_num)
      rw [mul_pow] at hprod; exact h1'.trans hprod
    have hq1_le : ‖q1‖ ≤ 2 * (1 + c) ^ 2 * (1 + |v|) ^ 2 / t ^ 2 := by
      dsimp [q1]; rw [norm_div]
      have htri : ‖w + w ^ 2‖ ≤ ‖w‖ + ‖w‖ ^ 2 := by
        have h := norm_add_le w (w ^ 2); rwa [norm_pow] at h
      exact div_le_div₀ (by positivity) (by linarith only [htri, hw_le2, hw_sq_le]) (by positivity) hdenP_ge
    have hq2_le : ‖q2‖ ≤ 2 * (1 + c) ^ 2 * (1 + |v|) ^ 2 / t ^ 2 := by
      dsimp [q2]; rw [norm_div]
      have htri : ‖-w + w ^ 2‖ ≤ ‖w‖ + ‖w‖ ^ 2 := by
        have h := norm_add_le (-w) (w ^ 2); rwa [norm_neg, norm_pow] at h
      exact div_le_div₀ (by positivity) (by linarith only [htri, hw_le2, hw_sq_le]) (by positivity) hdenP_ge
    have hq_small : 2 * (1 + c) ^ 2 * (1 + |v|) ^ 2 / t ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h3 : (1 + c) * (1 + |v|) ≤ t / 2 := by rw [add_comm 1 c]; exact hcv_le
      have hsq3 := pow_le_pow_left₀ (by positivity) h3 2
      rw [mul_pow] at hsq3; nlinarith only [hsq3]
    rw [hPeq]
    have htri : ‖q1 + q2 + q1 * q2‖ ≤ ‖q1‖ + ‖q2‖ + ‖q1‖ * ‖q2‖ := by
      have ha := norm_add_le (q1 + q2) (q1 * q2)
      have hb := norm_add_le q1 q2
      rw [norm_mul] at ha; linarith only [ha, hb]
    have hprod : ‖q1‖ * ‖q2‖ ≤ 2 * (1 + c) ^ 2 * (1 + |v|) ^ 2 / t ^ 2 := by
      calc ‖q1‖ * ‖q2‖ ≤ (2 * (1 + c) ^ 2 * (1 + |v|) ^ 2 / t ^ 2) * 1 :=
            mul_le_mul hq1_le (hq2_le.trans hq_small) (norm_nonneg _) (by positivity)
        _ = 2 * (1 + c) ^ 2 * (1 + |v|) ^ 2 / t ^ 2 := mul_one _
    have hnn : 0 ≤ (1 + c) ^ 2 * (1 + |v|) ^ 2 / t ^ 2 := by positivity
    have h8 : 8 * (1 + c) ^ 2 * (1 + |v|) ^ 2 / t ^ 2 = 8 * ((1 + c) ^ 2 * (1 + |v|) ^ 2 / t ^ 2) := by ring
    have h2 : 2 * (1 + c) ^ 2 * (1 + |v|) ^ 2 / t ^ 2 = 2 * ((1 + c) ^ 2 * (1 + |v|) ^ 2 / t ^ 2) := by ring
    linarith only [htri, hq1_le, hq2_le, hprod, hnn, h8, h2]
  let base : ℂ := ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w
  have hF_eq :
      (xiFac ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + w) * xiFac ((1 / 2 : ℂ) - (t : ℂ) * Complex.I + w)) /
        (xiFac ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * xiFac ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)) =
      base * (P * Complex.exp Egam) := by
    unfold xiFac Complex.Gammaℝ
    have hhalf_p : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + w) / 2 = a + yC := by
      dsimp [a, yC]; push_cast; ring
    have hhalf_m : ((1 / 2 : ℂ) - (t : ℂ) * Complex.I + w) / 2 = a - yC := by
      dsimp [a, yC]; push_cast; ring
    have hhalf_bp : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) / 2 = b + yC := by
      dsimp [b, yC]; push_cast; ring
    have hhalf_bm : ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) / 2 = b - yC := by
      dsimp [b, yC]; push_cast; ring
    rw [hhalf_p, hhalf_m, hhalf_bp, hhalf_bm]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpi_ratio :
        ((Real.pi : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I + w) / 2) *
          (Real.pi : ℂ) ^ (-((1 / 2 : ℂ) - (t : ℂ) * Complex.I + w) / 2)) /
        ((Real.pi : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I) / 2) *
          (Real.pi : ℂ) ^ (-((1 / 2 : ℂ) - (t : ℂ) * Complex.I) / 2)) =
        (Real.pi : ℂ) ^ (-w) := by
      rw [← Complex.cpow_add _ _ hpi_ne, ← Complex.cpow_add _ _ hpi_ne, ← Complex.cpow_sub _ _ hpi_ne]
      congr 1; ring
    have hpoly_ratio :
        (((1 / 2 : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + w) * (((1 / 2 : ℂ) + (t : ℂ) * Complex.I + w) - 1)) *
          ((1 / 2 : ℂ) * ((1 / 2 : ℂ) - (t : ℂ) * Complex.I + w) * (((1 / 2 : ℂ) - (t : ℂ) * Complex.I + w) - 1))) /
        (((1 / 2 : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1)) *
          ((1 / 2 : ℂ) * ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (((1 / 2 : ℂ) - (t : ℂ) * Complex.I) - 1))) = P := by
      dsimp [P]
      have h1 : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + w) * ((1 / 2 : ℂ) - (t : ℂ) * Complex.I + w) =
          ((1 / 2 : ℂ) + w) ^ 2 + (t : ℂ) ^ 2 := by ring_nf; simp [Complex.I_sq]
      have h2 : (((1 / 2 : ℂ) + (t : ℂ) * Complex.I + w) - 1) * (((1 / 2 : ℂ) - (t : ℂ) * Complex.I + w) - 1) =
          (-(1 / 2 : ℂ) + w) ^ 2 + (t : ℂ) ^ 2 := by ring_nf; simp [Complex.I_sq]
      have h3 : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) =
          (1 / 4 : ℂ) + (t : ℂ) ^ 2 := by ring_nf; simp [Complex.I_sq]
      have h4 : (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1) * (((1 / 2 : ℂ) - (t : ℂ) * Complex.I) - 1) =
          (1 / 4 : ℂ) + (t : ℂ) ^ 2 := by ring_nf; simp [Complex.I_sq]
      have hnum :
          ((1 / 2 : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + w) * (((1 / 2 : ℂ) + (t : ℂ) * Complex.I + w) - 1)) *
            ((1 / 2 : ℂ) * ((1 / 2 : ℂ) - (t : ℂ) * Complex.I + w) * (((1 / 2 : ℂ) - (t : ℂ) * Complex.I + w) - 1)) =
          (1 / 4 : ℂ) * ((((1 / 2 : ℂ) + w) ^ 2 + (t : ℂ) ^ 2) * ((-(1 / 2 : ℂ) + w) ^ 2 + (t : ℂ) ^ 2)) := by
        rw [← h1, ← h2]; ring
      have hden :
          ((1 / 2 : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1)) *
            ((1 / 2 : ℂ) * ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (((1 / 2 : ℂ) - (t : ℂ) * Complex.I) - 1)) =
          (1 / 4 : ℂ) * ((1 / 4 : ℂ) + (t : ℂ) ^ 2) ^ 2 := by
        calc ((1 / 2 : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1)) *
              ((1 / 2 : ℂ) * ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (((1 / 2 : ℂ) - (t : ℂ) * Complex.I) - 1))
            = (1 / 4 : ℂ) * ((((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)) *
                ((((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1) * (((1 / 2 : ℂ) - (t : ℂ) * Complex.I) - 1))) := by ring
          _ = (1 / 4 : ℂ) * (((1 / 4 : ℂ) + (t : ℂ) ^ 2) * ((1 / 4 : ℂ) + (t : ℂ) ^ 2)) := by rw [h3, h4]
          _ = (1 / 4 : ℂ) * ((1 / 4 : ℂ) + (t : ℂ) ^ 2) ^ 2 := by ring
      rw [hnum, hden, mul_div_mul_left _ _ (by norm_num : (1 / 4 : ℂ) ≠ 0)]
    have hbase : (Real.pi : ℂ) ^ (-w) * Complex.exp (w * ((Real.log (t / 2) : ℝ) : ℂ)) = base := by
      dsimp [base]
      have htpi : ((t / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      rw [Complex.cpow_def_of_ne_zero hpi_ne, Complex.cpow_def_of_ne_zero htpi, ← Complex.exp_add,
        ← Complex.ofReal_log Real.pi_pos.le, ← Complex.ofReal_log (by positivity : 0 ≤ t / (2 * Real.pi))]
      congr 1
      have hlog : Real.log (t / (2 * Real.pi)) = Real.log (t / 2) - Real.log Real.pi := by
        rw [show t / (2 * Real.pi) = (t / 2) / Real.pi by ring, Real.log_div hy_pos.ne' Real.pi_ne_zero]
      rw [hlog]; push_cast; ring
    have hrearr_gen : ∀ (p1 p2 r1 r2 g1 g2 p3 p4 r3 r4 g3 g4 : ℂ),
        (p1 * (r1 * g1) * (p2 * (r2 * g2))) / (p3 * (r3 * g3) * (p4 * (r4 * g4))) =
        ((p1 * p2) / (p3 * p4)) * ((r1 * r2) / (r3 * r4)) * ((g1 * g2) / (g3 * g4)) :=
      fun _ _ _ _ _ _ _ _ _ _ _ _ => by rw [div_mul_div_comm, div_mul_div_comm]; congr 1 <;> ring
    rw [hrearr_gen, hpoly_ratio, hpi_ratio, hgam_ratio, Complex.exp_add]
    calc P * (Real.pi : ℂ) ^ (-w) * (Complex.exp (w * ((Real.log (t / 2) : ℝ) : ℂ)) * Complex.exp Egam)
        = ((Real.pi : ℂ) ^ (-w) * Complex.exp (w * ((Real.log (t / 2) : ℝ) : ℂ))) * (P * Complex.exp Egam) := by ring
      _ = base * (P * Complex.exp Egam) := by rw [hbase]
  have hK_half : K0 * (1 + |v|) ^ 3 / t ^ 2 ≤ 1 / 2 := by
    have hv1 : 1 + |v| ≤ 2 * Real.sqrt t := by
      have : 1 ≤ Real.sqrt t := by rw [Real.le_sqrt (by norm_num) ht_pos.le]; linarith only [ht16]
      linarith only [hv, this]
    have hpow3 : (1 + |v|) ^ 3 ≤ 8 * t * Real.sqrt t := by
      calc (1 + |v|) ^ 3 ≤ (2 * Real.sqrt t) ^ 3 := pow_le_pow_left₀ (by positivity) hv1 3
        _ = 8 * (Real.sqrt t) ^ 2 * Real.sqrt t := by ring
        _ = 8 * t * Real.sqrt t := by rw [Real.sq_sqrt ht_pos.le]
    have ht_K0 : (16 * K0) ^ 2 ≤ t := by
      have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht); linarith only [this]
    have hK0_le : 16 * K0 ≤ Real.sqrt t := by rw [Real.le_sqrt (by positivity) ht_pos.le]; exact ht_K0
    rw [div_le_iff₀ (by positivity)]
    have hmul : K0 * (1 + |v|) ^ 3 ≤ (8 * K0) * t * Real.sqrt t := by
      have := mul_le_mul_of_nonneg_left hpow3 hK0.le; linarith only [this]
    have hsqt : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
    have hstep : (8 * K0) * t * Real.sqrt t ≤ (1 / 2) * Real.sqrt t * t * Real.sqrt t := by
      have h1 : 8 * K0 ≤ (1 / 2) * Real.sqrt t := by linarith only [hK0_le]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ t * Real.sqrt t)
      linarith only [h2]
    have hstep2 : (1 / 2) * Real.sqrt t * t * Real.sqrt t = (1 / 2) * t ^ 2 := by
      calc (1 / 2) * Real.sqrt t * t * Real.sqrt t = (1 / 2) * t * (Real.sqrt t * Real.sqrt t) := by ring
        _ = (1 / 2) * t * t := by rw [hsqt]
        _ = (1 / 2) * t ^ 2 := by ring
    linarith only [hmul, hstep, hstep2]
  have hEgam_le1 : ‖Egam‖ ≤ 1 := hEgam_bd.trans (by linarith only [hK_half])
  have hexp_sub : ‖Complex.exp Egam - 1‖ ≤ 3 * K0 * (1 + |v|) ^ 3 / t ^ 2 := by
    calc ‖Complex.exp Egam - 1‖ ≤ 3 * ‖Egam‖ := norm_cexp_sub_one_le hEgam_le1
      _ ≤ 3 * (K0 * (1 + |v|) ^ 3 / t ^ 2) := mul_le_mul_of_nonneg_left hEgam_bd (by norm_num)
      _ = 3 * K0 * (1 + |v|) ^ 3 / t ^ 2 := by ring
  let δ : ℂ := P * Complex.exp Egam - 1
  have hP_sub_K0 : ‖P - 1‖ ≤ K0 * (1 + |v|) ^ 3 / t ^ 2 := by
    have hK0_ge : 8 * (1 + c) ^ 2 ≤ K0 := by
      have hc1_nn : 0 ≤ c1 := by dsimp [c1]; positivity
      have hsq_nn : 0 ≤ (1 + c) ^ 2 := sq_nonneg _
      dsimp [K0]; linarith only [hKR, hc1_nn, hsq_nn]
    refine hP_sub_one.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg t))
    exact mul_le_mul hK0_ge h1v2_le3 (by positivity) hK0.le
  have hK_nn : 0 ≤ K0 * (1 + |v|) ^ 3 / t ^ 2 := by positivity
  have hδ_bd : ‖δ‖ ≤ 10 * (K0 * (1 + |v|) ^ 3 / t ^ 2) := by
    have hrew : δ = (P - 1) * (Complex.exp Egam - 1) + (P - 1) + (Complex.exp Egam - 1) := by dsimp [δ]; ring
    have htri : ‖δ‖ ≤ ‖P - 1‖ * ‖Complex.exp Egam - 1‖ + ‖P - 1‖ + ‖Complex.exp Egam - 1‖ := by
      rw [hrew]
      have ha := norm_add_le ((P - 1) * (Complex.exp Egam - 1) + (P - 1)) (Complex.exp Egam - 1)
      have hb := norm_add_le ((P - 1) * (Complex.exp Egam - 1)) (P - 1)
      rw [norm_mul] at hb
      linarith only [ha, hb]
    have hexp_le3 : ‖Complex.exp Egam - 1‖ ≤ 3 := (norm_cexp_sub_one_le hEgam_le1).trans (by linarith only [hEgam_le1])
    have hprod : ‖P - 1‖ * ‖Complex.exp Egam - 1‖ ≤ 3 * (K0 * (1 + |v|) ^ 3 / t ^ 2) := by
      calc ‖P - 1‖ * ‖Complex.exp Egam - 1‖ ≤ (K0 * (1 + |v|) ^ 3 / t ^ 2) * 3 :=
            mul_le_mul hP_sub_K0 hexp_le3 (norm_nonneg _) (by positivity)
        _ = 3 * (K0 * (1 + |v|) ^ 3 / t ^ 2) := by ring
    have hexp_sub' : ‖Complex.exp Egam - 1‖ ≤ 3 * (K0 * (1 + |v|) ^ 3 / t ^ 2) := by
      linarith only [hexp_sub, show 3 * K0 * (1 + |v|) ^ 3 / t ^ 2 = 3 * (K0 * (1 + |v|) ^ 3 / t ^ 2) by ring]
    linarith only [htri, hprod, hP_sub_K0, hexp_sub', hK_nn]
  have hδ_le5 : ‖δ‖ ≤ 5 := by linarith only [hδ_bd, hK_half]
  have hG4_eq : G4 t w - (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * w)) = base ^ 2 * (2 * δ + δ ^ 2) := by
    have hsq : G4 t w = (base * (P * Complex.exp Egam)) ^ 2 := by
      rw [← hF_eq]; unfold G4; rw [div_pow, mul_pow, mul_pow]
    have hpow2 : (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * w)) = base ^ 2 := by
      dsimp [base]
      rw [sq, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (by positivity))]
      congr 1; ring
    rw [hsq, hpow2]
    have hPexp : P * Complex.exp Egam = 1 + δ :=
      (fun x : ℂ => by ring : ∀ x : ℂ, x = 1 + (x - 1)) (P * Complex.exp Egam)
    rw [hPexp]
    exact (fun (A B : ℂ) => by ring : ∀ A B : ℂ, (A * (1 + B)) ^ 2 - A ^ 2 = A ^ 2 * (2 * B + B ^ 2)) base δ
  have hbase_norm : ‖base ^ 2‖ = (2 * Real.pi) ^ (-2 * c) * t ^ (2 * c) := by
    dsimp [base]
    rw [norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < t / (2 * Real.pi))]
    have hre : w.re = c := by simp [w]
    rw [hre, ← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul (by positivity),
      Real.div_rpow ht_pos.le (by positivity : 0 ≤ 2 * Real.pi),
      div_eq_mul_inv, ← Real.rpow_neg (by positivity : 0 ≤ 2 * Real.pi)]
    have hmul : c * 2 = 2 * c := mul_comm c 2
    rw [hmul, mul_comm]; congr 2; ring
  have hpow_sub : t ^ (2 * c) / t ^ 2 = t ^ (2 * c - 2) := by
    rw [Real.rpow_sub ht_pos, Real.rpow_two]
  rw [hG4_eq, norm_mul, hbase_norm]
  have h2δ : ‖2 * δ + δ ^ 2‖ ≤ 200 * K0 * (1 + |v|) ^ 3 / t ^ 2 := by
    have htri : ‖2 * δ + δ ^ 2‖ ≤ 2 * ‖δ‖ + ‖δ‖ ^ 2 := by
      calc ‖2 * δ + δ ^ 2‖ ≤ ‖2 * δ‖ + ‖δ ^ 2‖ := norm_add_le _ _
        _ = 2 * ‖δ‖ + ‖δ‖ ^ 2 := by rw [norm_mul, norm_pow, Complex.norm_ofNat]
    have hsq : ‖δ‖ ^ 2 ≤ 5 * ‖δ‖ := by rw [sq]; exact mul_le_mul_of_nonneg_right hδ_le5 (norm_nonneg _)
    have h200 : 200 * K0 * (1 + |v|) ^ 3 / t ^ 2 = 200 * (K0 * (1 + |v|) ^ 3 / t ^ 2) := by ring
    linarith only [htri, hsq, hδ_bd, hK_nn, h200]
  calc (2 * Real.pi) ^ (-2 * c) * t ^ (2 * c) * ‖2 * δ + δ ^ 2‖
      ≤ (2 * Real.pi) ^ (-2 * c) * t ^ (2 * c) * (200 * K0 * (1 + |v|) ^ 3 / t ^ 2) :=
        mul_le_mul_of_nonneg_left h2δ (by positivity)
    _ = (200 * K0 * (2 * Real.pi) ^ (-2 * c)) * (1 + |v|) ^ 3 * (t ^ (2 * c) / t ^ 2) := by ring
    _ = (200 * K0 * (2 * Real.pi) ^ (-2 * c)) * (1 + |v|) ^ 3 * t ^ (2 * c - 2) := by rw [hpow_sub]
    _ ≤ (200 * K0 * (2 * Real.pi) ^ (-2 * c) + 1) * (1 + |v|) ^ 3 * t ^ (2 * c - 2) := by
        have hnn : 0 ≤ (1 + |v|) ^ 3 * t ^ (2 * c - 2) := by positivity
        have hrew : (200 * K0 * (2 * Real.pi) ^ (-2 * c) + 1) * (1 + |v|) ^ 3 * t ^ (2 * c - 2) =
            (200 * K0 * (2 * Real.pi) ^ (-2 * c)) * (1 + |v|) ^ 3 * t ^ (2 * c - 2) +
              (1 + |v|) ^ 3 * t ^ (2 * c - 2) := by ring
        linarith only [hnn, hrew]

set_option maxHeartbeats 400000 in
/-- Pointwise `O(t⁻² (t²/x)^c)` bound on `V4 c t x - V0 c t x` for all `c > 0`, `t ≥ 4`, `x > 0`. -/
theorem norm_V4_sub_V0_le {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t x : ℝ}, 4 ≤ t → 0 < x →
      ‖V4 c t x - V0 c t x‖ ≤ C * t ^ (-2 : ℝ) * (t ^ 2 / x) ^ c := by
  obtain ⟨K1, T0, hK1, hT0, hG4sub⟩ := norm_G4_sub_pow_le hc
  obtain ⟨K2, hK2, hG4exp⟩ := norm_G4_exp_div_le (c := c) (by linarith only [hc]) hc.ne'
  obtain ⟨CV4, hCV4, hV4bd⟩ := norm_V4_le (c := c) (by linarith only [hc]) hc.ne'
  obtain ⟨CV0, hCV0, hV0bd⟩ := norm_V0_le hc
  let g1 : ℝ → ℝ := fun v => (1 + |v|) ^ 3 * Real.exp (-v ^ 2 / 4)
  have hg1_int : Integrable g1 volume := by
    have hdom : Integrable (fun v : ℝ => Real.exp (36 : ℝ) * Real.exp (-(1 / 8 : ℝ) * v ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul _
    refine hdom.mono' (by dsimp [g1]; fun_prop) (Eventually.of_forall fun v => ?_)
    dsimp [g1]
    rw [abs_of_nonneg (by positivity)]
    have h1 : (1 + |v|) ^ 3 ≤ Real.exp (3 * |v|) := by
      have h0 : 1 + |v| ≤ Real.exp |v| := by linarith only [Real.add_one_le_exp |v|]
      calc (1 + |v|) ^ 3 ≤ (Real.exp |v|) ^ 3 := pow_le_pow_left₀ (by positivity) h0 3
        _ = Real.exp (3 * |v|) := by rw [← Real.exp_nat_mul]; simp only [Nat.cast_ofNat]
    have h2 : Real.exp (3 * |v|) * Real.exp (-v ^ 2 / 4) ≤ Real.exp (36 : ℝ) * Real.exp (-(1 / 8 : ℝ) * v ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have hsq := sq_nonneg (|v| - 12)
      have habs := sq_abs v
      nlinarith only [hsq, habs]
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h2
  let I1 : ℝ := ∫ v : ℝ, g1 v
  have hI1_nn : 0 ≤ I1 := MeasureTheory.integral_nonneg fun v => by dsimp [g1]; positivity
  let Ccoef : ℝ := K1 * Real.exp (c ^ 2) / c + 32 * (K2 + Real.exp (c ^ 2) / (c * (2 * Real.pi) ^ (2 * c)))
  let M_bulk : ℝ := Ccoef * I1 / (2 * Real.pi)
  let M_small : ℝ := (CV4 + CV0) * T0 ^ 2
  refine ⟨max M_bulk M_small + 1, by positivity, ?_⟩
  intro t x ht hx
  have ht_pos : 0 < t := by linarith only [ht]
  have ht2 : 2 ≤ t := by linarith only [ht]
  have hpow_eq : t ^ (2 * c) * x ^ (-c) = (t ^ 2 / x) ^ c := by
    rw [Real.div_rpow (sq_nonneg t) hx.le, ← Real.rpow_natCast t 2, Nat.cast_ofNat,
      ← Real.rpow_mul ht_pos.le, Real.rpow_neg hx.le, div_eq_mul_inv]
  by_cases ht_big : T0 ≤ t
  · have hV4_int : Integrable (fun v : ℝ =>
        G4 t ((c : ℂ) + (v : ℂ) * Complex.I) * Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
          ((x : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) / ((c : ℂ) + (v : ℂ) * Complex.I)) volume := by
      have hdom : Integrable (fun v : ℝ => (K2 * t ^ (2 * c) * x ^ (-c)) * Real.exp (-v ^ 2 / 2)) volume :=
        integrable_exp_neg_half_sq.const_mul _
      refine hdom.mono' ?_ (Eventually.of_forall fun v => ?_)
      · have hc_g4 : Continuous (fun v : ℝ => G4 t ((c : ℂ) + (v : ℂ) * Complex.I)) := by
          rw [continuous_iff_continuousAt]
          intro v
          have h1 : DifferentiableAt ℂ (G4 t) ((c : ℂ) + (v : ℂ) * Complex.I) :=
            differentiableAt_G4 t (by simp; linarith only [hc])
          have h2 : ContinuousAt (fun u : ℝ => (c : ℂ) + (u : ℂ) * Complex.I) v := by fun_prop
          exact h1.continuousAt.comp (f := fun u : ℝ => (c : ℂ) + (u : ℂ) * Complex.I) h2
        have hne_w : ∀ v : ℝ, (c : ℂ) + (v : ℂ) * Complex.I ≠ 0 := fun v h => by
          have := congrArg Complex.re h; simp at this; linarith only [this, hc]
        have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
        have hc_pow : Continuous (fun v : ℝ => (x : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) :=
          Continuous.const_cpow ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg) (Or.inl hx_ne)
        have hc_all : Continuous (fun v : ℝ =>
            G4 t ((c : ℂ) + (v : ℂ) * Complex.I) * Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
              ((x : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) / ((c : ℂ) + (v : ℂ) * Complex.I)) := by
          fun_prop (disch := assumption)
        exact hc_all.aestronglyMeasurable
      · have hrearr :
            G4 t ((c : ℂ) + (v : ℂ) * Complex.I) * Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
              ((x : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) / ((c : ℂ) + (v : ℂ) * Complex.I) =
            (G4 t ((c : ℂ) + (v : ℂ) * Complex.I) * Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
              ((c : ℂ) + (v : ℂ) * Complex.I)) * ((x : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) := by ring
        rw [hrearr, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
        have hre : (-((c : ℂ) + (v : ℂ) * Complex.I)).re = -c := by simp
        rw [hre]
        have h1 := mul_le_mul_of_nonneg_right (hG4exp (t := t) (v := v) ht2) (Real.rpow_nonneg hx.le (-c))
        linarith only [h1]
    have hV0_int : Integrable (fun v : ℝ =>
        (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((c : ℂ) + (v : ℂ) * Complex.I))) *
          Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
          ((x : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) / ((c : ℂ) + (v : ℂ) * Complex.I)) volume := by
      have hdom : Integrable (fun v : ℝ =>
          ((Real.exp (c ^ 2) / (c * (2 * Real.pi) ^ (2 * c))) * (t ^ 2 / x) ^ c) * Real.exp (-v ^ 2 / 2)) volume :=
        integrable_exp_neg_half_sq.const_mul _
      refine hdom.mono' ?_ (Eventually.of_forall fun v => ?_)
      · have hne_w : ∀ v : ℝ, (c : ℂ) + (v : ℂ) * Complex.I ≠ 0 := fun v h => by
          have := congrArg Complex.re h; simp at this; linarith only [this, hc]
        have hc_p1 : Continuous (fun v : ℝ =>
            ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((c : ℂ) + (v : ℂ) * Complex.I))) :=
          Continuous.const_cpow (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
            (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))
        have hc_p2 : Continuous (fun v : ℝ => (x : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) :=
          Continuous.const_cpow ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg)
            (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
        have hc_all : Continuous (fun v : ℝ =>
            (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((c : ℂ) + (v : ℂ) * Complex.I))) *
              Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
              ((x : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) / ((c : ℂ) + (v : ℂ) * Complex.I)) := by
          fun_prop (disch := assumption)
        exact hc_all.aestronglyMeasurable
      · rw [norm_div, norm_mul, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < t / (2 * Real.pi)),
          Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp]
        have hre1 : (2 * ((c : ℂ) + (v : ℂ) * Complex.I)).re = 2 * c := by simp
        have hre2 : (-((c : ℂ) + (v : ℂ) * Complex.I)).re = -c := by simp
        have hre3 : (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2).re = c ^ 2 - v ^ 2 := by simp [pow_two]
        have hw : c ≤ ‖(c : ℂ) + (v : ℂ) * Complex.I‖ := by
          simpa [abs_of_pos hc] using Complex.abs_re_le_norm ((c : ℂ) + (v : ℂ) * Complex.I)
        rw [hre1, hre2, hre3, sub_eq_add_neg, Real.exp_add]
        have hpow : (t / (2 * Real.pi)) ^ (2 * c) * x ^ (-c) = (t ^ 2 / x) ^ c / (2 * Real.pi) ^ (2 * c) := by
          rw [Real.div_rpow ht_pos.le (by positivity : 0 ≤ 2 * Real.pi), ← hpow_eq, div_eq_mul_inv, div_eq_mul_inv]; ring
        have hev : Real.exp (-v ^ 2) ≤ Real.exp (-v ^ 2 / 2) := Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg v])
        have hnum : (t / (2 * Real.pi)) ^ (2 * c) * (Real.exp (c ^ 2) * Real.exp (-v ^ 2)) * x ^ (-c) ≤
            (t / (2 * Real.pi)) ^ (2 * c) * (Real.exp (c ^ 2) * Real.exp (-v ^ 2 / 2)) * x ^ (-c) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hev (Real.exp_pos _).le) (by positivity))
            (Real.rpow_nonneg hx.le (-c))
        calc (t / (2 * Real.pi)) ^ (2 * c) * (Real.exp (c ^ 2) * Real.exp (-v ^ 2)) * x ^ (-c) /
              ‖(c : ℂ) + (v : ℂ) * Complex.I‖
            ≤ (t / (2 * Real.pi)) ^ (2 * c) * (Real.exp (c ^ 2) * Real.exp (-v ^ 2 / 2)) * x ^ (-c) / c :=
              div_le_div₀ (by positivity) hnum hc hw
          _ = ((t / (2 * Real.pi)) ^ (2 * c) * x ^ (-c)) * (Real.exp (c ^ 2) / c) * Real.exp (-v ^ 2 / 2) := by ring
          _ = ((Real.exp (c ^ 2) / (c * (2 * Real.pi) ^ (2 * c))) * (t ^ 2 / x) ^ c) * Real.exp (-v ^ 2 / 2) := by
              rw [hpow]; ring
    have hdiff_eq : V4 c t x - V0 c t x =
        (1 / ((2 * Real.pi : ℝ) : ℂ)) *
          ∫ v : ℝ,
            (G4 t ((c : ℂ) + (v : ℂ) * Complex.I) -
              (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((c : ℂ) + (v : ℂ) * Complex.I)))) *
            Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
            ((x : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) /
            ((c : ℂ) + (v : ℂ) * Complex.I) := by
      unfold V4 V0
      rw [← mul_sub]
      congr 1
      rw [← MeasureTheory.integral_sub hV4_int hV0_int]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun v => by ring)
    rw [hdiff_eq, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hpt : ∀ v : ℝ,
        ‖(G4 t ((c : ℂ) + (v : ℂ) * Complex.I) -
            (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((c : ℂ) + (v : ℂ) * Complex.I)))) *
          Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
          ((x : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) /
          ((c : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        (Ccoef * t ^ (-2 : ℝ) * (t ^ 2 / x) ^ c) * g1 v := by
      intro v
      have hw : c ≤ ‖(c : ℂ) + (v : ℂ) * Complex.I‖ := by
        simpa [abs_of_pos hc] using Complex.abs_re_le_norm ((c : ℂ) + (v : ℂ) * Complex.I)
      have hre2 : (-((c : ℂ) + (v : ℂ) * Complex.I)).re = -c := by simp
      have hre3 : (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2).re = c ^ 2 - v ^ 2 := by simp [pow_two]
      have ht2_eq : t ^ (2 * c - 2) * x ^ (-c) = t ^ (-2 : ℝ) * (t ^ 2 / x) ^ c := by
        rw [← hpow_eq, sub_eq_add_neg, Real.rpow_add ht_pos]; ring
      by_cases hv : |v| ≤ Real.sqrt t
      · rw [norm_div, norm_mul, norm_mul, Complex.norm_exp, hre3, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre2,
          show c ^ 2 - v ^ 2 = c ^ 2 + (-v ^ 2) by ring, Real.exp_add]
        have hsub := hG4sub ht_big hv
        have hev : Real.exp (-v ^ 2) ≤ Real.exp (-v ^ 2 / 4) := Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg v])
        have hnum : ‖G4 t ((c : ℂ) + (v : ℂ) * Complex.I) -
              (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((c : ℂ) + (v : ℂ) * Complex.I)))‖ *
              (Real.exp (c ^ 2) * Real.exp (-v ^ 2)) * x ^ (-c) ≤
            (K1 * (1 + |v|) ^ 3 * t ^ (2 * c - 2)) * (Real.exp (c ^ 2) * Real.exp (-v ^ 2 / 4)) * x ^ (-c) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hsub (mul_le_mul_of_nonneg_left hev (Real.exp_pos _).le) (by positivity) (by positivity))
            (Real.rpow_nonneg hx.le (-c))
        calc ‖_‖ * (Real.exp (c ^ 2) * Real.exp (-v ^ 2)) * x ^ (-c) / ‖(c : ℂ) + (v : ℂ) * Complex.I‖
            ≤ (K1 * (1 + |v|) ^ 3 * t ^ (2 * c - 2)) * (Real.exp (c ^ 2) * Real.exp (-v ^ 2 / 4)) * x ^ (-c) / c :=
              div_le_div₀ (by positivity) hnum hc hw
          _ = ((K1 * Real.exp (c ^ 2) / c) * (t ^ (2 * c - 2) * x ^ (-c))) * g1 v := by dsimp [g1]; ring
          _ = ((K1 * Real.exp (c ^ 2) / c) * t ^ (-2 : ℝ) * (t ^ 2 / x) ^ c) * g1 v := by rw [ht2_eq]; ring
          _ ≤ (Ccoef * t ^ (-2 : ℝ) * (t ^ 2 / x) ^ c) * g1 v := by
              have hle : K1 * Real.exp (c ^ 2) / c ≤ Ccoef := by
                dsimp [Ccoef]
                have hnn : 0 ≤ 32 * (K2 + Real.exp (c ^ 2) / (c * (2 * Real.pi) ^ (2 * c))) := by positivity
                linarith only [hnn]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity))
                (by dsimp [g1]; positivity)
      · push Not at hv
        have hv2 : t ≤ v ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg t) hv.le 2
          rw [Real.sq_sqrt ht_pos.le, sq_abs] at this; exact this
        have htail : Real.exp (-v ^ 2 / 2) ≤ 32 * t ^ (-2 : ℝ) * Real.exp (-v ^ 2 / 4) := by
          have hexp_t : Real.exp (-t / 4) ≤ 32 * t ^ (-2 : ℝ) := by
            have h1 : (t / 4) ^ 2 / 2 ≤ Real.exp (t / 4) := by
              have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ t / 4 by linarith only [ht_pos]) 3
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
                Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
                pow_zero, pow_one, div_one] at hsum
              linarith only [hsum, ht_pos]
            rw [neg_div, Real.exp_neg, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_neg ht_pos.le, Real.rpow_natCast]
            have h3 : (Real.exp (t / 4))⁻¹ ≤ ((t / 4) ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) h1
            have h4 : ((t / 4) ^ 2 / 2)⁻¹ = 32 * (t ^ 2)⁻¹ := by field_simp [ht_pos.ne']; ring
            linarith only [h3, h4]
          have hsplit : Real.exp (-v ^ 2 / 2) = Real.exp (-v ^ 2 / 4) * Real.exp (-v ^ 2 / 4) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hsplit]
          have hle1 : Real.exp (-v ^ 2 / 4) ≤ Real.exp (-t / 4) := Real.exp_le_exp.mpr (by linarith only [hv2])
          exact (mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_right hexp_t (Real.exp_pos _).le)
        have hrew :
            (G4 t ((c : ℂ) + (v : ℂ) * Complex.I) -
              (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((c : ℂ) + (v : ℂ) * Complex.I)))) *
            Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
            ((x : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) /
            ((c : ℂ) + (v : ℂ) * Complex.I) =
            (G4 t ((c : ℂ) + (v : ℂ) * Complex.I) * Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
              ((c : ℂ) + (v : ℂ) * Complex.I) -
            (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((c : ℂ) + (v : ℂ) * Complex.I))) *
              Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
              ((c : ℂ) + (v : ℂ) * Complex.I)) * ((x : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) := by ring
        have htri :
            ‖(G4 t ((c : ℂ) + (v : ℂ) * Complex.I) -
                (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((c : ℂ) + (v : ℂ) * Complex.I)))) *
              Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
              ((x : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) /
              ((c : ℂ) + (v : ℂ) * Complex.I)‖ ≤
            (K2 + Real.exp (c ^ 2) / (c * (2 * Real.pi) ^ (2 * c))) * (t ^ 2 / x) ^ c * Real.exp (-v ^ 2 / 2) := by
          rw [hrew, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre2]
          have hb1 : ‖G4 t ((c : ℂ) + (v : ℂ) * Complex.I) * Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
              ((c : ℂ) + (v : ℂ) * Complex.I)‖ * x ^ (-c) ≤ K2 * (t ^ 2 / x) ^ c * Real.exp (-v ^ 2 / 2) := by
            have h1 := mul_le_mul_of_nonneg_right (hG4exp (t := t) (v := v) ht2) (Real.rpow_nonneg hx.le (-c))
            rw [← hpow_eq]; linarith only [h1]
          have hb2 : ‖(((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((c : ℂ) + (v : ℂ) * Complex.I))) *
              Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
              ((c : ℂ) + (v : ℂ) * Complex.I)‖ * x ^ (-c) ≤
              (Real.exp (c ^ 2) / (c * (2 * Real.pi) ^ (2 * c))) * (t ^ 2 / x) ^ c * Real.exp (-v ^ 2 / 2) := by
            rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < t / (2 * Real.pi)),
              Complex.norm_exp, hre3, sub_eq_add_neg, Real.exp_add]
            have hre1 : (2 * ((c : ℂ) + (v : ℂ) * Complex.I)).re = 2 * c := by simp
            rw [hre1]
            have hpow : (t / (2 * Real.pi)) ^ (2 * c) * x ^ (-c) = (t ^ 2 / x) ^ c / (2 * Real.pi) ^ (2 * c) := by
              rw [Real.div_rpow ht_pos.le (by positivity : 0 ≤ 2 * Real.pi), ← hpow_eq, div_eq_mul_inv, div_eq_mul_inv]; ring
            have hev : Real.exp (-v ^ 2) ≤ Real.exp (-v ^ 2 / 2) := Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg v])
            have hnum : (t / (2 * Real.pi)) ^ (2 * c) * (Real.exp (c ^ 2) * Real.exp (-v ^ 2)) ≤
                (t / (2 * Real.pi)) ^ (2 * c) * (Real.exp (c ^ 2) * Real.exp (-v ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hev (Real.exp_pos _).le) (by positivity)
            calc (t / (2 * Real.pi)) ^ (2 * c) * (Real.exp (c ^ 2) * Real.exp (-v ^ 2)) /
                  ‖(c : ℂ) + (v : ℂ) * Complex.I‖ * x ^ (-c)
                ≤ (t / (2 * Real.pi)) ^ (2 * c) * (Real.exp (c ^ 2) * Real.exp (-v ^ 2 / 2)) / c * x ^ (-c) :=
                  mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hnum hc hw) (Real.rpow_nonneg hx.le (-c))
              _ = ((t / (2 * Real.pi)) ^ (2 * c) * x ^ (-c)) * (Real.exp (c ^ 2) / c) * Real.exp (-v ^ 2 / 2) := by ring
              _ = (Real.exp (c ^ 2) / (c * (2 * Real.pi) ^ (2 * c))) * (t ^ 2 / x) ^ c * Real.exp (-v ^ 2 / 2) := by
                  rw [hpow]; ring
          have hsub := mul_le_mul_of_nonneg_right
            (norm_sub_le
              (G4 t ((c : ℂ) + (v : ℂ) * Complex.I) * Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
                ((c : ℂ) + (v : ℂ) * Complex.I))
              ((((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((c : ℂ) + (v : ℂ) * Complex.I))) *
                Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
                ((c : ℂ) + (v : ℂ) * Complex.I)))
            (Real.rpow_nonneg hx.le (-c))
          rw [add_mul] at hsub
          linarith only [hsub, hb1, hb2]
        have hg1_ge : Real.exp (-v ^ 2 / 4) ≤ g1 v := by
          have h1v3 : (1 : ℝ) ≤ (1 + |v|) ^ 3 := one_le_pow₀ (by linarith only [abs_nonneg v])
          dsimp [g1]; nlinarith only [h1v3, Real.exp_pos (-v ^ 2 / 4)]
        have hstep1 := mul_le_mul_of_nonneg_left htail
          (by positivity : 0 ≤ (K2 + Real.exp (c ^ 2) / (c * (2 * Real.pi) ^ (2 * c))) * (t ^ 2 / x) ^ c)
        have hstep2 := mul_le_mul_of_nonneg_left hg1_ge
          (by positivity : 0 ≤ 32 * (K2 + Real.exp (c ^ 2) / (c * (2 * Real.pi) ^ (2 * c))) * t ^ (-2 : ℝ) * (t ^ 2 / x) ^ c)
        have hle_C : 32 * (K2 + Real.exp (c ^ 2) / (c * (2 * Real.pi) ^ (2 * c))) ≤ Ccoef := by
          dsimp [Ccoef]
          have hnn : 0 ≤ K1 * Real.exp (c ^ 2) / c := by positivity
          linarith only [hnn]
        have hg1_nn : 0 ≤ g1 v := by dsimp [g1]; positivity
        have hstep3 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_C (by positivity : 0 ≤ t ^ (-2 : ℝ)))
            (by positivity : 0 ≤ (t ^ 2 / x) ^ c)) hg1_nn
        have hrew2 : (K2 + Real.exp (c ^ 2) / (c * (2 * Real.pi) ^ (2 * c))) * (t ^ 2 / x) ^ c *
            (32 * t ^ (-2 : ℝ) * Real.exp (-v ^ 2 / 4)) =
            32 * (K2 + Real.exp (c ^ 2) / (c * (2 * Real.pi) ^ (2 * c))) * t ^ (-2 : ℝ) * (t ^ 2 / x) ^ c *
              Real.exp (-v ^ 2 / 4) := by ring
        linarith only [htri, hstep1, hrew2, hstep2, hstep3]
    let Dint : ℝ → ℂ := fun v =>
      (G4 t ((c : ℂ) + (v : ℂ) * Complex.I) -
        (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((c : ℂ) + (v : ℂ) * Complex.I)))) *
      Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
      ((x : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) /
      ((c : ℂ) + (v : ℂ) * Complex.I)
    have hint_le : ‖∫ v : ℝ, Dint v‖ ≤ (Ccoef * t ^ (-2 : ℝ) * (t ^ 2 / x) ^ c) * I1 := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      calc ∫ v : ℝ, ‖Dint v‖
          ≤ ∫ v : ℝ, (Ccoef * t ^ (-2 : ℝ) * (t ^ 2 / x) ^ c) * g1 v :=
            MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (hg1_int.const_mul _) (Eventually.of_forall hpt)
        _ = (Ccoef * t ^ (-2 : ℝ) * (t ^ 2 / x) ^ c) * I1 := MeasureTheory.integral_const_mul _ _
    have hM_le : M_bulk ≤ max M_bulk M_small + 1 := (le_max_left _ _).trans (by linarith)
    calc (1 / (2 * Real.pi)) * ‖∫ v : ℝ, Dint v‖
        ≤ (1 / (2 * Real.pi)) * ((Ccoef * t ^ (-2 : ℝ) * (t ^ 2 / x) ^ c) * I1) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = M_bulk * t ^ (-2 : ℝ) * (t ^ 2 / x) ^ c := by dsimp [M_bulk]; ring
      _ ≤ (max M_bulk M_small + 1) * t ^ (-2 : ℝ) * (t ^ 2 / x) ^ c :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le (by positivity)) (by positivity)
  · push Not at ht_big
    have htri : ‖V4 c t x - V0 c t x‖ ≤ (CV4 + CV0) * (t ^ 2 / x) ^ c := by
      have h1 := hV4bd ht2 hx
      have h2 := hV0bd ht_pos hx
      linarith only [norm_sub_le (V4 c t x) (V0 c t x), h1, h2]
    have ht_inv : (1 : ℝ) ≤ T0 ^ 2 * t ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast,
        ← div_eq_mul_inv, one_le_div (by positivity)]
      exact pow_le_pow_left₀ ht_pos.le ht_big.le 2
    have hM_le : M_small ≤ max M_bulk M_small + 1 := (le_max_right _ _).trans (by linarith)
    have hstep1 : (CV4 + CV0) * (t ^ 2 / x) ^ c ≤ M_small * t ^ (-2 : ℝ) * (t ^ 2 / x) ^ c := by
      have h1 := mul_le_mul_of_nonneg_left ht_inv (by positivity : 0 ≤ CV4 + CV0)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (t ^ 2 / x) ^ c)
      dsimp [M_small]; linarith only [h2]
    exact htri.trans (hstep1.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le (by positivity)) (by positivity)))

/-! ### Section 2: `offDiagTerm0`, `offDiagSum0`, continuity, and `O(t⁻¹⁺ε)` pointwise comparison -/

def offDiagTerm0 (t : ℝ) (m h : ℕ) : ℂ :=
  ((m.divisors.card * (m + h).divisors.card : ℕ) : ℂ) /
    (Real.sqrt ((m * (m + h) : ℕ) : ℝ) : ℂ) *
    (((((m + h : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) *
    V0 1 t ((m * (m + h) : ℕ) : ℝ)

def offDiagSum0 (t : ℝ) : ℝ :=
  4 * (∑' h : ℕ, if h = 0 then (0 : ℂ) else
    ∑' m : ℕ, if m = 0 then (0 : ℂ) else offDiagTerm0 t m h).re

private lemma summable_rpow_neg_gt_one {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s)) := by
  have h1 := Real.summable_nat_rpow_inv.mpr hs
  refine h1.congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (by linarith only [hs] : s ≠ 0)]
  · simp only [hn, ↓reduceIte, Real.rpow_neg (Nat.cast_nonneg n)]

private lemma summable_divisors_rpow_gt_one {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n.divisors.card : ℝ) / (n : ℝ) ^ s) := by
  let δ : ℝ := (s - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith only [hs]
  obtain ⟨Cd, hCd, hd⟩ := divisor_card_le_rpow hδ
  have hs1 : 1 < s - δ := by dsimp [δ]; linarith only [hs]
  have hbase := (summable_rpow_neg_gt_one hs1).mul_left Cd
  refine hbase.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h1 := hd n (Nat.pos_of_ne_zero hn)
    calc (n.divisors.card : ℝ) / (n : ℝ) ^ s
        ≤ (Cd * (n : ℝ) ^ δ) / (n : ℝ) ^ s := div_le_div_of_nonneg_right h1 (by positivity)
      _ = Cd * ((n : ℝ) ^ δ / (n : ℝ) ^ s) := by ring
      _ = Cd * (n : ℝ) ^ (-(s - δ)) := by
          rw [← Real.rpow_sub hn_pos]; congr 2; ring

private lemma summable_prod_divisors_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun p : ℕ × ℕ =>
      if p.1 = 0 ∨ p.2 = 0 then (0 : ℝ)
      else ((p.1.divisors.card * (p.1 + p.2).divisors.card : ℕ) : ℝ) /
        ((p.1 * (p.1 + p.2) : ℕ) : ℝ) ^ s) := by
  let b : ℕ → ℝ := fun n => if n = 0 then 0 else (n.divisors.card : ℝ) / (n : ℝ) ^ s
  have hb : Summable b := summable_divisors_rpow_gt_one hs
  have hb_nn : ∀ n, 0 ≤ b n := fun n => by dsimp [b]; split_ifs <;> positivity
  have hprod : Summable (fun q : ℕ × ℕ => b q.1 * b q.2) := hb.mul_of_nonneg hb hb_nn hb_nn
  have hf_inj : Function.Injective (fun p : ℕ × ℕ => (p.1, p.1 + p.2)) := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)
  refine (hprod.comp_injective hf_inj).of_nonneg_of_le (fun p => by split_ifs <;> positivity) fun ⟨m, h⟩ => ?_
  dsimp only [Function.comp_def]
  by_cases hmh : m = 0 ∨ h = 0
  · simp only [hmh, ↓reduceIte]; exact mul_nonneg (hb_nn _) (hb_nn _)
  · push Not at hmh
    obtain ⟨hm, hh⟩ := hmh
    have hmh0 : m + h ≠ 0 := by omega
    simp only [hm, hh, or_self, ↓reduceIte]
    have hbm : b m = (m.divisors.card : ℝ) / (m : ℝ) ^ s := by dsimp [b]; rw [if_neg hm]
    have hbmh : b (m + h) = ((m + h).divisors.card : ℝ) / ((m + h : ℕ) : ℝ) ^ s := by dsimp [b]; rw [if_neg hmh0]
    rw [hbm, hbmh, Nat.cast_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg (m + h)), div_mul_div_comm]

private lemma norm_offDiagTerm_bound {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ} {m h : ℕ}, 2 ≤ t → m ≠ 0 → h ≠ 0 →
      ‖offDiagTerm t m h‖ ≤
        C * t ^ (2 * c) * (((m.divisors.card * (m + h).divisors.card : ℕ) : ℝ) /
          ((m * (m + h) : ℕ) : ℝ) ^ (c + 1 / 2)) := by
  obtain ⟨CV, hCV, hV⟩ := norm_V4_le (c := c) (by linarith only [hc]) hc.ne'
  refine ⟨CV, hCV, fun {t m h} ht hm hh => ?_⟩
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hmh0 : (0 : ℝ) < ((m + h : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod0 : (0 : ℝ) < ((m * (m + h) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero hm) (by omega))
  unfold offDiagTerm
  rw [V4_eq_of_pos zero_lt_one hc ht hprod0, norm_mul, norm_mul, norm_div, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hprod0),
    Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hmh0 hm0)]
  have hre : ((t : ℂ) * Complex.I).re = 0 := by simp
  rw [hre, Real.rpow_zero, mul_one]
  have hVb := hV ht hprod0
  have hpow : (t ^ 2 / ((m * (m + h) : ℕ) : ℝ)) ^ c / Real.sqrt ((m * (m + h) : ℕ) : ℝ) =
      t ^ (2 * c) / ((m * (m + h) : ℕ) : ℝ) ^ (c + 1 / 2) := by
    rw [Real.div_rpow (sq_nonneg t) hprod0.le, ← Real.rpow_natCast t 2, Nat.cast_ofNat,
      ← Real.rpow_mul (by linarith only [ht] : 0 ≤ t), Real.sqrt_eq_rpow, div_div, ← Real.rpow_add hprod0]
  calc ((m.divisors.card * (m + h).divisors.card : ℕ) : ℝ) / Real.sqrt ((m * (m + h) : ℕ) : ℝ) *
        ‖V4 c t ((m * (m + h) : ℕ) : ℝ)‖
      ≤ ((m.divisors.card * (m + h).divisors.card : ℕ) : ℝ) / Real.sqrt ((m * (m + h) : ℕ) : ℝ) *
        (CV * (t ^ 2 / ((m * (m + h) : ℕ) : ℝ)) ^ c) :=
        mul_le_mul_of_nonneg_left hVb (by positivity)
    _ = CV * ((m.divisors.card * (m + h).divisors.card : ℕ) : ℝ) *
        ((t ^ 2 / ((m * (m + h) : ℕ) : ℝ)) ^ c / Real.sqrt ((m * (m + h) : ℕ) : ℝ)) := by ring
    _ = CV * t ^ (2 * c) * (((m.divisors.card * (m + h).divisors.card : ℕ) : ℝ) /
        ((m * (m + h) : ℕ) : ℝ) ^ (c + 1 / 2)) := by rw [hpow]; ring

private lemma norm_offDiagTerm0_bound {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ} {m h : ℕ}, 2 ≤ t → m ≠ 0 → h ≠ 0 →
      ‖offDiagTerm0 t m h‖ ≤
        C * t ^ (2 * c) * (((m.divisors.card * (m + h).divisors.card : ℕ) : ℝ) /
          ((m * (m + h) : ℕ) : ℝ) ^ (c + 1 / 2)) := by
  obtain ⟨CV, hCV, hV⟩ := norm_V0_le hc
  refine ⟨CV, hCV, fun {t m h} ht hm hh => ?_⟩
  have ht_pos : 0 < t := by linarith only [ht]
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hmh0 : (0 : ℝ) < ((m + h : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod0 : (0 : ℝ) < ((m * (m + h) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero hm) (by omega))
  unfold offDiagTerm0
  rw [V0_eq_of_pos zero_lt_one hc ht_pos hprod0, norm_mul, norm_mul, norm_div, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hprod0),
    Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hmh0 hm0)]
  have hre : ((t : ℂ) * Complex.I).re = 0 := by simp
  rw [hre, Real.rpow_zero, mul_one]
  have hVb := hV ht_pos hprod0
  have hpow : (t ^ 2 / ((m * (m + h) : ℕ) : ℝ)) ^ c / Real.sqrt ((m * (m + h) : ℕ) : ℝ) =
      t ^ (2 * c) / ((m * (m + h) : ℕ) : ℝ) ^ (c + 1 / 2) := by
    rw [Real.div_rpow (sq_nonneg t) hprod0.le, ← Real.rpow_natCast t 2, Nat.cast_ofNat,
      ← Real.rpow_mul ht_pos.le, Real.sqrt_eq_rpow, div_div, ← Real.rpow_add hprod0]
  calc ((m.divisors.card * (m + h).divisors.card : ℕ) : ℝ) / Real.sqrt ((m * (m + h) : ℕ) : ℝ) *
        ‖V0 c t ((m * (m + h) : ℕ) : ℝ)‖
      ≤ ((m.divisors.card * (m + h).divisors.card : ℕ) : ℝ) / Real.sqrt ((m * (m + h) : ℕ) : ℝ) *
        (CV * (t ^ 2 / ((m * (m + h) : ℕ) : ℝ)) ^ c) :=
        mul_le_mul_of_nonneg_left hVb (by positivity)
    _ = CV * ((m.divisors.card * (m + h).divisors.card : ℕ) : ℝ) *
        ((t ^ 2 / ((m * (m + h) : ℕ) : ℝ)) ^ c / Real.sqrt ((m * (m + h) : ℕ) : ℝ)) := by ring
    _ = CV * t ^ (2 * c) * (((m.divisors.card * (m + h).divisors.card : ℕ) : ℝ) /
        ((m * (m + h) : ℕ) : ℝ) ^ (c + 1 / 2)) := by rw [hpow]; ring

lemma summable_offDiagTerm_prod {t : ℝ} (ht : 2 ≤ t) :
    Summable (fun p : ℕ × ℕ => if p.1 = 0 ∨ p.2 = 0 then (0 : ℂ) else offDiagTerm t p.1 p.2) := by
  obtain ⟨C, hC, hbd⟩ := norm_offDiagTerm_bound (c := 1) zero_lt_one
  refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ =>
      (C * t ^ 2) * (if p.1 = 0 ∨ p.2 = 0 then (0 : ℝ)
        else ((p.1.divisors.card * (p.1 + p.2).divisors.card : ℕ) : ℝ) /
          ((p.1 * (p.1 + p.2) : ℕ) : ℝ) ^ (3 / 2 : ℝ)))
    ((summable_prod_divisors_rpow (by norm_num)).mul_left _) fun ⟨m, h⟩ => ?_
  by_cases hmh : m = 0 ∨ h = 0
  · simp [hmh]
  · push Not at hmh
    simp only [hmh.1, hmh.2, or_self, ↓reduceIte]
    have h1 := hbd ht hmh.1 hmh.2
    rw [show (2 : ℝ) * 1 = (2 : ℝ) by norm_num, Real.rpow_two, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h1
    exact h1

lemma summable_offDiagTerm0_prod {t : ℝ} (ht : 2 ≤ t) :
    Summable (fun p : ℕ × ℕ => if p.1 = 0 ∨ p.2 = 0 then (0 : ℂ) else offDiagTerm0 t p.1 p.2) := by
  obtain ⟨C, hC, hbd⟩ := norm_offDiagTerm0_bound (c := 1) zero_lt_one
  refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ =>
      (C * t ^ 2) * (if p.1 = 0 ∨ p.2 = 0 then (0 : ℝ)
        else ((p.1.divisors.card * (p.1 + p.2).divisors.card : ℕ) : ℝ) /
          ((p.1 * (p.1 + p.2) : ℕ) : ℝ) ^ (3 / 2 : ℝ)))
    ((summable_prod_divisors_rpow (by norm_num)).mul_left _) fun ⟨m, h⟩ => ?_
  by_cases hmh : m = 0 ∨ h = 0
  · simp [hmh]
  · push Not at hmh
    simp only [hmh.1, hmh.2, or_self, ↓reduceIte]
    have h1 := hbd ht hmh.1 hmh.2
    rw [show (2 : ℝ) * 1 = (2 : ℝ) by norm_num, Real.rpow_two, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h1
    exact h1

lemma offDiagSum_eq_tsum_prod {t : ℝ} (ht : 2 ≤ t) :
    offDiagSum t = 4 * (∑' p : ℕ × ℕ, if p.1 = 0 ∨ p.2 = 0 then (0 : ℂ) else offDiagTerm t p.1 p.2).re := by
  unfold offDiagSum
  congr 2
  have hs := summable_offDiagTerm_prod ht
  have hs_swap : Summable (fun p : ℕ × ℕ => if p.2 = 0 ∨ p.1 = 0 then (0 : ℂ) else offDiagTerm t p.2 p.1) :=
    hs.comp_injective Prod.swap_injective
  have heq : (∑' p : ℕ × ℕ, if p.1 = 0 ∨ p.2 = 0 then (0 : ℂ) else offDiagTerm t p.1 p.2) =
      ∑' p : ℕ × ℕ, if p.2 = 0 ∨ p.1 = 0 then (0 : ℂ) else offDiagTerm t p.2 p.1 :=
    (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => if p.2 = 0 ∨ p.1 = 0 then (0 : ℂ) else offDiagTerm t p.2 p.1)
  rw [heq, hs_swap.tsum_prod]
  refine tsum_congr fun h => ?_
  by_cases hh : h = 0
  · simp [hh]
  · simp only [hh, or_false, ↓reduceIte]

lemma offDiagSum0_eq_tsum_prod {t : ℝ} (ht : 2 ≤ t) :
    offDiagSum0 t = 4 * (∑' p : ℕ × ℕ, if p.1 = 0 ∨ p.2 = 0 then (0 : ℂ) else offDiagTerm0 t p.1 p.2).re := by
  unfold offDiagSum0
  congr 2
  have hs := summable_offDiagTerm0_prod ht
  have hs_swap : Summable (fun p : ℕ × ℕ => if p.2 = 0 ∨ p.1 = 0 then (0 : ℂ) else offDiagTerm0 t p.2 p.1) :=
    hs.comp_injective Prod.swap_injective
  have heq : (∑' p : ℕ × ℕ, if p.1 = 0 ∨ p.2 = 0 then (0 : ℂ) else offDiagTerm0 t p.1 p.2) =
      ∑' p : ℕ × ℕ, if p.2 = 0 ∨ p.1 = 0 then (0 : ℂ) else offDiagTerm0 t p.2 p.1 :=
    (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => if p.2 = 0 ∨ p.1 = 0 then (0 : ℂ) else offDiagTerm0 t p.2 p.1)
  rw [heq, hs_swap.tsum_prod]
  refine tsum_congr fun h => ?_
  by_cases hh : h = 0
  · simp [hh]
  · simp only [hh, or_false, ↓reduceIte]

/-- Pointwise `O(t⁻¹⁺ε)` error for replacing `offDiagSum t` by `offDiagSum0 t`. -/
theorem abs_offDiagSum_sub_offDiagSum0_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 4 ≤ t → |offDiagSum t - offDiagSum0 t| ≤ C * t ^ (-1 + ε) := by
  let δ : ℝ := min (ε / 10) (1 / 10)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le : δ ≤ 1 / 10 := min_le_right _ _
  have hδ_eps : 10 * δ ≤ ε := by have := min_le_left (ε / 10) (1 / 10); linarith only [this]
  obtain ⟨C1, hC1, hsub_small⟩ := norm_V4_sub_V0_le hδ
  obtain ⟨C2, hC2, hsub_large⟩ := norm_V4_sub_V0_le (c := 2) (by norm_num)
  obtain ⟨Cd, hCd, hd⟩ := divisor_card_le_rpow hδ
  have hsum_tail : Summable (fun p : ℕ × ℕ =>
      if p.1 = 0 ∨ p.2 = 0 then (0 : ℝ) else ((p.1 * (p.1 + p.2) : ℕ) : ℝ) ^ (-(1 + δ))) := by
    let b : ℕ → ℝ := fun n => if n = 0 then 0 else (n : ℝ) ^ (-(1 + δ))
    have hb : Summable b := summable_rpow_neg_gt_one (by linarith only [hδ])
    have hb_nn : ∀ n, 0 ≤ b n := fun n => by dsimp [b]; split_ifs <;> positivity
    have hprod := hb.mul_of_nonneg hb hb_nn hb_nn
    have hf_inj : Function.Injective (fun p : ℕ × ℕ => (p.1, p.1 + p.2)) := by
      intro ⟨a1, b1⟩ ⟨a2, b2⟩ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
    refine (hprod.comp_injective hf_inj).of_nonneg_of_le (fun p => by split_ifs <;> positivity) fun ⟨m, h⟩ => ?_
    dsimp only [Function.comp_def]
    by_cases hmh : m = 0 ∨ h = 0
    · simp only [hmh, ↓reduceIte]; exact mul_nonneg (hb_nn _) (hb_nn _)
    · push Not at hmh
      have hmh0 : m + h ≠ 0 := by omega
      simp only [hmh.1, hmh.2, or_self, ↓reduceIte]
      have hbm : b m = (m : ℝ) ^ (-(1 + δ)) := if_neg hmh.1
      have hbmh : b (m + h) = ((m + h : ℕ) : ℝ) ^ (-(1 + δ)) := if_neg hmh0
      rw [hbm, hbmh, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg (m + h))]
  let S_tail : ℝ := ∑' p : ℕ × ℕ, if p.1 = 0 ∨ p.2 = 0 then (0 : ℝ) else ((p.1 * (p.1 + p.2) : ℕ) : ℝ) ^ (-(1 + δ))
  have hS_tail_nn : 0 ≤ S_tail := tsum_nonneg fun p => by split_ifs <;> positivity
  refine ⟨4 * (C1 + C2) * Cd ^ 2 * (S_tail + 1), by positivity, fun t ht => ?_⟩
  have ht_pos : 0 < t := by linarith only [ht]
  have ht1 : (1 : ℝ) ≤ t := by linarith only [ht]
  have ht2 : 2 ≤ t := by linarith only [ht]
  let D : ℕ × ℕ → ℂ := fun p =>
    (if p.1 = 0 ∨ p.2 = 0 then (0 : ℂ) else offDiagTerm t p.1 p.2) -
    (if p.1 = 0 ∨ p.2 = 0 then (0 : ℂ) else offDiagTerm0 t p.1 p.2)
  have hD_sum : Summable D := (summable_offDiagTerm_prod ht2).sub (summable_offDiagTerm0_prod ht2)
  have hrew_diff : offDiagSum t - offDiagSum0 t = 4 * (∑' p : ℕ × ℕ, D p).re := by
    rw [offDiagSum_eq_tsum_prod ht2, offDiagSum0_eq_tsum_prod ht2, ← mul_sub, ← Complex.sub_re,
      ← (summable_offDiagTerm_prod ht2).tsum_sub (summable_offDiagTerm0_prod ht2)]
  rw [hrew_diff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hre_le : |(∑' p : ℕ × ℕ, D p).re| ≤ ‖∑' p : ℕ × ℕ, D p‖ := Complex.abs_re_le_norm _
  have hterm_le : ∀ p : ℕ × ℕ,
      ‖D p‖ ≤ ((C1 + C2) * Cd ^ 2 * t ^ (-1 + ε)) *
        (if p.1 = 0 ∨ p.2 = 0 then (0 : ℝ) else ((p.1 * (p.1 + p.2) : ℕ) : ℝ) ^ (-(1 + δ))) := by
    intro ⟨m, h⟩
    by_cases hmh : m = 0 ∨ h = 0
    · simp [D, hmh]
    · push Not at hmh
      obtain ⟨hm, hh⟩ := hmh
      simp only [D, hm, hh, or_self, ↓reduceIte]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hmh_pos : (0 : ℝ) < ((m + h : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      let x : ℝ := ((m * (m + h) : ℕ) : ℝ)
      have hx_pos : 0 < x := by dsimp [x]; exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero hm) (by omega))
      have hdiv_prod : ((m.divisors.card * (m + h).divisors.card : ℕ) : ℝ) ≤ Cd ^ 2 * x ^ δ := by
        rw [Nat.cast_mul]
        have h1 := hd m (Nat.pos_of_ne_zero hm)
        have h2 := hd (m + h) (by omega)
        calc (m.divisors.card : ℝ) * ((m + h).divisors.card : ℝ)
            ≤ (Cd * (m : ℝ) ^ δ) * (Cd * ((m + h : ℕ) : ℝ) ^ δ) := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = Cd ^ 2 * (((m : ℝ) * ((m + h : ℕ) : ℝ)) ^ δ) := by
              rw [Real.mul_rpow hm_pos.le hmh_pos.le]; ring
          _ = Cd ^ 2 * x ^ δ := by dsimp [x]; rw [Nat.cast_mul]
      have hdiff_factor : offDiagTerm t m h - offDiagTerm0 t m h =
          ((m.divisors.card * (m + h).divisors.card : ℕ) : ℂ) / (Real.sqrt x : ℂ) *
            (((((m + h : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) *
            (V4 1 t x - V0 1 t x) := by
        unfold offDiagTerm offDiagTerm0; dsimp [x]; ring
      rw [hdiff_factor, norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hx_pos),
        Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hmh_pos hm_pos)]
      have hre0 : ((t : ℂ) * Complex.I).re = 0 := by simp
      rw [hre0, Real.rpow_zero, mul_one]
      have hx_half : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
      have ht_exp : t ^ (-2 : ℝ) * t ^ (1 + 4 * δ) ≤ t ^ (-1 + ε) := by
        rw [← Real.rpow_add ht_pos]
        exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith only [hδ_eps, hδ])
      by_cases hx_le : x ≤ t ^ 2
      · rw [V4_eq_of_pos zero_lt_one hδ ht2 hx_pos, V0_eq_of_pos zero_lt_one hδ ht_pos hx_pos]
        have hV := hsub_small ht hx_pos
        have hx_pow : x ^ (1 / 2 + δ) ≤ t ^ (1 + 2 * δ) := by
          calc x ^ (1 / 2 + δ) ≤ (t ^ 2) ^ (1 / 2 + δ) := Real.rpow_le_rpow hx_pos.le hx_le (by positivity)
            _ = t ^ (1 + 2 * δ) := by
                rw [← Real.rpow_natCast t 2, Nat.cast_ofNat, ← Real.rpow_mul ht_pos.le]; congr 1; ring
        have hpow_comb : x ^ δ / Real.sqrt x * (t ^ 2 / x) ^ δ ≤ t ^ (1 + 4 * δ) * x ^ (-(1 + δ)) := by
          rw [hx_half, Real.div_rpow (sq_nonneg t) hx_pos.le, ← Real.rpow_natCast t 2, Nat.cast_ofNat,
            ← Real.rpow_mul ht_pos.le]
          have h1 : x ^ δ / x ^ (1 / 2 : ℝ) * (t ^ (2 * δ) / x ^ δ) = t ^ (2 * δ) * x ^ (-(1 / 2 : ℝ)) := by
            have hne : x ^ δ ≠ 0 := (Real.rpow_pos_of_pos hx_pos δ).ne'
            rw [Real.rpow_neg hx_pos.le]; field_simp [hne]
          rw [h1]
          have h2 : x ^ (-(1 / 2 : ℝ)) = x ^ (1 / 2 + δ) * x ^ (-(1 + δ)) := by
            rw [← Real.rpow_add hx_pos]; congr 1; ring
          rw [h2]
          calc t ^ (2 * δ) * (x ^ (1 / 2 + δ) * x ^ (-(1 + δ)))
              ≤ t ^ (2 * δ) * (t ^ (1 + 2 * δ) * x ^ (-(1 + δ))) := by gcongr
            _ = (t ^ (2 * δ) * t ^ (1 + 2 * δ)) * x ^ (-(1 + δ)) := by ring
            _ = t ^ (1 + 4 * δ) * x ^ (-(1 + δ)) := by rw [← Real.rpow_add ht_pos]; congr 2; ring
        calc ((m.divisors.card * (m + h).divisors.card : ℕ) : ℝ) / Real.sqrt x * ‖V4 δ t x - V0 δ t x‖
            ≤ (Cd ^ 2 * x ^ δ) / Real.sqrt x * (C1 * t ^ (-2 : ℝ) * (t ^ 2 / x) ^ δ) :=
              mul_le_mul (div_le_div_of_nonneg_right hdiv_prod (Real.sqrt_nonneg x)) hV (norm_nonneg _) (by positivity)
          _ = C1 * Cd ^ 2 * t ^ (-2 : ℝ) * (x ^ δ / Real.sqrt x * (t ^ 2 / x) ^ δ) := by ring
          _ ≤ C1 * Cd ^ 2 * t ^ (-2 : ℝ) * (t ^ (1 + 4 * δ) * x ^ (-(1 + δ))) :=
              mul_le_mul_of_nonneg_left hpow_comb (by positivity)
          _ = C1 * Cd ^ 2 * (t ^ (-2 : ℝ) * t ^ (1 + 4 * δ)) * x ^ (-(1 + δ)) := by ring
          _ ≤ (C1 + C2) * Cd ^ 2 * t ^ (-1 + ε) * x ^ (-(1 + δ)) := by
              have hC : C1 ≤ C1 + C2 := by linarith only [hC2]
              gcongr
      · push Not at hx_le
        rw [V4_eq_of_pos zero_lt_one (by norm_num : (0 : ℝ) < 2) ht2 hx_pos,
          V0_eq_of_pos zero_lt_one (by norm_num : (0 : ℝ) < 2) ht_pos hx_pos]
        have hV := hsub_large ht hx_pos
        have hx_pow : x ^ (-(3 / 2 - 2 * δ)) ≤ t ^ (-(3 - 4 * δ)) := by
          have hexp : 0 < 3 / 2 - 2 * δ := by linarith only [hδ_le]
          calc x ^ (-(3 / 2 - 2 * δ)) = (x ^ (3 / 2 - 2 * δ))⁻¹ := Real.rpow_neg hx_pos.le _
            _ ≤ ((t ^ 2) ^ (3 / 2 - 2 * δ))⁻¹ :=
                inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hx_le.le hexp.le)
            _ = (t ^ (3 - 4 * δ))⁻¹ := by
                rw [← Real.rpow_natCast t 2, Nat.cast_ofNat, ← Real.rpow_mul ht_pos.le]; congr 2; ring
            _ = t ^ (-(3 - 4 * δ)) := (Real.rpow_neg ht_pos.le _).symm
        have hpow_comb : x ^ δ / Real.sqrt x * (t ^ 2 / x) ^ (2 : ℝ) ≤ t ^ (1 + 4 * δ) * x ^ (-(1 + δ)) := by
          rw [hx_half, Real.div_rpow (sq_nonneg t) hx_pos.le, ← Real.rpow_natCast t 2, Nat.cast_ofNat,
            ← Real.rpow_mul ht_pos.le]
          have h1a : x ^ δ / x ^ (1 / 2 : ℝ) / x ^ (2 : ℝ) = x ^ (-(3 / 2 - 2 * δ)) * x ^ (-(1 + δ)) := by
            rw [← Real.rpow_sub hx_pos, ← Real.rpow_sub hx_pos, ← Real.rpow_add hx_pos]; congr 1; ring
          have h1 : x ^ δ / x ^ (1 / 2 : ℝ) * (t ^ (2 * 2 : ℝ) / x ^ (2 : ℝ)) =
              t ^ (4 : ℝ) * x ^ (-(3 / 2 - 2 * δ)) * x ^ (-(1 + δ)) := by
            rw [show (2 : ℝ) * 2 = 4 by norm_num]
            calc x ^ δ / x ^ (1 / 2 : ℝ) * (t ^ (4 : ℝ) / x ^ (2 : ℝ))
                = t ^ (4 : ℝ) * (x ^ δ / x ^ (1 / 2 : ℝ) / x ^ (2 : ℝ)) := by ring
              _ = t ^ (4 : ℝ) * (x ^ (-(3 / 2 - 2 * δ)) * x ^ (-(1 + δ))) := by rw [h1a]
              _ = t ^ (4 : ℝ) * x ^ (-(3 / 2 - 2 * δ)) * x ^ (-(1 + δ)) := by ring
          rw [h1]
          calc t ^ (4 : ℝ) * x ^ (-(3 / 2 - 2 * δ)) * x ^ (-(1 + δ))
              ≤ t ^ (4 : ℝ) * t ^ (-(3 - 4 * δ)) * x ^ (-(1 + δ)) := by gcongr
            _ = t ^ (1 + 4 * δ) * x ^ (-(1 + δ)) := by rw [← Real.rpow_add ht_pos]; congr 2; ring
        calc ((m.divisors.card * (m + h).divisors.card : ℕ) : ℝ) / Real.sqrt x * ‖V4 2 t x - V0 2 t x‖
            ≤ (Cd ^ 2 * x ^ δ) / Real.sqrt x * (C2 * t ^ (-2 : ℝ) * (t ^ 2 / x) ^ (2 : ℝ)) :=
              mul_le_mul (div_le_div_of_nonneg_right hdiv_prod (Real.sqrt_nonneg x)) hV (norm_nonneg _) (by positivity)
          _ = C2 * Cd ^ 2 * t ^ (-2 : ℝ) * (x ^ δ / Real.sqrt x * (t ^ 2 / x) ^ (2 : ℝ)) := by ring
          _ ≤ C2 * Cd ^ 2 * t ^ (-2 : ℝ) * (t ^ (1 + 4 * δ) * x ^ (-(1 + δ))) :=
              mul_le_mul_of_nonneg_left hpow_comb (by positivity)
          _ = C2 * Cd ^ 2 * (t ^ (-2 : ℝ) * t ^ (1 + 4 * δ)) * x ^ (-(1 + δ)) := by ring
          _ ≤ (C1 + C2) * Cd ^ 2 * t ^ (-1 + ε) * x ^ (-(1 + δ)) := by
              have hC : C2 ≤ C1 + C2 := by linarith only [hC1]
              gcongr
  have hnorm_sum : ‖∑' p : ℕ × ℕ, D p‖ ≤ ((C1 + C2) * Cd ^ 2 * t ^ (-1 + ε)) * S_tail := by
    refine (norm_tsum_le_tsum_norm hD_sum.norm).trans ?_
    have hle := Summable.tsum_le_tsum hterm_le hD_sum.norm (hsum_tail.mul_left _)
    rw [tsum_mul_left] at hle
    exact hle
  have h1 := hre_le.trans hnorm_sum
  calc 4 * |(∑' p : ℕ × ℕ, D p).re|
      ≤ 4 * (((C1 + C2) * Cd ^ 2 * t ^ (-1 + ε)) * S_tail) := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ ≤ 4 * (C1 + C2) * Cd ^ 2 * (S_tail + 1) * t ^ (-1 + ε) := by
        have hnn : 0 ≤ 4 * (C1 + C2) * Cd ^ 2 * t ^ (-1 + ε) := by positivity
        nlinarith only [hnn]

lemma continuousOn_offDiagTerm0 (m h : ℕ) :
    ContinuousOn (fun t : ℝ => if m = 0 ∨ h = 0 then (0 : ℂ) else offDiagTerm0 t m h) (Set.Ici (2 : ℝ)) := by
  by_cases hmh : m = 0 ∨ h = 0
  · simp only [hmh, ↓reduceIte]; exact continuousOn_const
  · push Not at hmh
    simp only [hmh.1, hmh.2, or_self, ↓reduceIte]
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmh.1)
    have hmh0 : (0 : ℝ) < ((m + h : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hprod0 : (0 : ℝ) < ((m * (m + h) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero hmh.1) (by omega))
    have hratio_ne : ((((m + h : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos hmh0 hm0).ne'
    have hc1 : ContinuousOn (fun t : ℝ => ((((m + h : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I))
        (Set.Ici (2 : ℝ)) :=
      (Continuous.const_cpow (Complex.continuous_ofReal.mul continuous_const) (Or.inl hratio_ne)).continuousOn
    have hc2 : ContinuousOn (fun t : ℝ => V0 1 t ((m * (m + h) : ℕ) : ℝ)) (Set.Ici (2 : ℝ)) := by
      have hcongr : Set.EqOn (fun t : ℝ => V0 1 t ((m * (m + h) : ℕ) : ℝ))
          (fun t : ℝ => (gCDF (Real.log (t ^ 2 / (4 * Real.pi ^ 2 * ((m * (m + h) : ℕ) : ℝ)))) : ℂ))
          (Set.Ici (2 : ℝ)) := fun t ht => V0_eq_gCDF (by linarith only [Set.mem_Ici.mp ht]) hprod0
      refine ContinuousOn.congr ?_ hcongr
      have hg_cont : Continuous gCDF := continuous_iff_continuousAt.mpr fun L => (hasDerivAt_gCDF L).continuousAt
      refine Complex.continuous_ofReal.comp_continuousOn (hg_cont.comp_continuousOn ?_)
      refine ContinuousOn.log ?_ fun t ht => ne_of_gt (by have : 2 ≤ t := ht; positivity)
      exact ((continuous_pow 2).div_const _).continuousOn
    unfold offDiagTerm0
    exact (continuousOn_const.mul hc1).mul hc2

lemma continuousOn_offDiagSum0 : ContinuousOn offDiagSum0 (Set.Ici (2 : ℝ)) := by
  intro t₀ ht₀
  obtain ⟨C, hC, hbd⟩ := norm_offDiagTerm0_bound (c := 1) zero_lt_one
  let B : ℝ := t₀ + 1
  let g : ℕ × ℕ → ℝ → ℂ := fun p t => if p.1 = 0 ∨ p.2 = 0 then 0 else offDiagTerm0 t p.1 p.2
  let u : ℕ × ℕ → ℝ := fun p =>
    (C * B ^ 2) * (if p.1 = 0 ∨ p.2 = 0 then (0 : ℝ)
      else ((p.1.divisors.card * (p.1 + p.2).divisors.card : ℕ) : ℝ) /
        ((p.1 * (p.1 + p.2) : ℕ) : ℝ) ^ (3 / 2 : ℝ))
  have hu : Summable u := (summable_prod_divisors_rpow (by norm_num)).mul_left _
  have hcont_tsum : ContinuousOn (fun t : ℝ => ∑' p : ℕ × ℕ, g p t) (Set.Icc 2 B) := by
    refine continuousOn_tsum (fun p => (continuousOn_offDiagTerm0 p.1 p.2).mono fun t ht => ht.1) hu ?_
    intro ⟨m, h⟩ t ht
    by_cases hmh : m = 0 ∨ h = 0
    · simp [g, u, hmh]
    · push Not at hmh
      simp only [g, u, hmh.1, hmh.2, or_self, ↓reduceIte]
      have h1 := hbd ht.1 hmh.1 hmh.2
      rw [show (2 : ℝ) * 1 = (2 : ℝ) by norm_num, Real.rpow_two, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h1
      have htB : t ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by linarith only [ht.1]) ht.2 2
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htB hC.le) (by positivity))
  have hcont_at : ContinuousWithinAt (fun t : ℝ => 4 * (∑' p : ℕ × ℕ, g p t).re) (Set.Icc 2 B) t₀ :=
    continuousWithinAt_const.mul (Complex.continuous_re.continuousAt.comp_continuousWithinAt
      (hcont_tsum t₀ ⟨ht₀, by dsimp [B]; linarith⟩))
  have hmem : Set.Icc 2 B ∈ nhdsWithin t₀ (Set.Ici (2 : ℝ)) := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio B, isOpen_Iio, show t₀ < B by dsimp [B]; linarith, fun t ht => ⟨ht.2, ht.1.le⟩⟩
  have hcont_ici : ContinuousWithinAt (fun t : ℝ => 4 * (∑' p : ℕ × ℕ, g p t).re) (Set.Ici (2 : ℝ)) t₀ :=
    hcont_at.mono_of_mem_nhdsWithin hmem
  exact hcont_ici.congr (fun t ht => offDiagSum0_eq_tsum_prod ht) (offDiagSum0_eq_tsum_prod ht₀)

lemma continuousOn_offDiagSum : ContinuousOn offDiagSum (Set.Ici (2 : ℝ)) := by
  have hcongr : Set.EqOn offDiagSum
      (fun t : ℝ => ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 - diagSum t)
      (Set.Ici (2 : ℝ)) := fun t ht => by linarith [norm_zeta_pow_four_eq t ht]
  exact (continuous_norm_zeta_half_pow_four.continuousOn.sub continuousOn_diagSum).congr hcongr

/-- Exact swap of `∫_{a}^{b} W t * offDiagSum0 t dt` with the double `tsum` over `(m, h)`. -/
theorem integral_mul_offDiagSum0_eq_tsum {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    {W : ℝ → ℝ} (hW : ContinuousOn W (Set.Icc a b)) :
    (∫ t in a..b, W t * offDiagSum0 t) =
      4 * (∑' p : ℕ × ℕ,
        if p.1 = 0 ∨ p.2 = 0 then (0 : ℂ)
        else ∫ t in a..b, (W t : ℂ) * offDiagTerm0 t p.1 p.2).re := by
  obtain ⟨MW, hMW⟩ := isCompact_Icc.exists_bound_of_continuousOn hW
  let M : ℝ := max MW 0
  obtain ⟨C, hC, hbd⟩ := norm_offDiagTerm0_bound (c := 1) zero_lt_one
  let f : ℕ × ℕ → ℝ → ℂ := fun p t =>
    if p.1 = 0 ∨ p.2 = 0 then 0 else (W t : ℂ) * offDiagTerm0 t p.1 p.2
  have hf_cont : ∀ p : ℕ × ℕ, ContinuousOn (f p) (Set.Icc a b) := fun ⟨m, h⟩ => by
    by_cases hmh : m = 0 ∨ h = 0
    · simp only [f, hmh, ↓reduceIte]; exact continuousOn_const
    · push Not at hmh
      simp only [f, hmh.1, hmh.2, or_self, ↓reduceIte]
      have h1 := (continuousOn_offDiagTerm0 m h).mono fun t (ht : t ∈ Set.Icc a b) => ha.trans ht.1
      simp only [hmh.1, hmh.2, or_self, ↓reduceIte] at h1
      exact (Complex.continuous_ofReal.comp_continuousOn hW).mul h1
  let u : ℕ × ℕ → ℝ := fun p =>
    (M * C * b ^ 2) * (if p.1 = 0 ∨ p.2 = 0 then (0 : ℝ)
      else ((p.1.divisors.card * (p.1 + p.2).divisors.card : ℕ) : ℝ) /
        ((p.1 * (p.1 + p.2) : ℕ) : ℝ) ^ (3 / 2 : ℝ))
  have hu : Summable u := (summable_prod_divisors_rpow (by norm_num)).mul_left _
  have hf_bd : ∀ p : ℕ × ℕ, ∀ t ∈ Set.Icc a b, ‖f p t‖ ≤ u p := fun ⟨m, h⟩ t ht => by
    by_cases hmh : m = 0 ∨ h = 0
    · simp [f, u, hmh]
    · push Not at hmh
      simp only [f, u, hmh.1, hmh.2, or_self, ↓reduceIte]
      rw [norm_mul, Complex.norm_real]
      have hW_le : ‖W t‖ ≤ M := (hMW t ht).trans (le_max_left _ _)
      have h1 := hbd (ha.trans ht.1) hmh.1 hmh.2
      rw [show (2 : ℝ) * 1 = (2 : ℝ) by norm_num, Real.rpow_two, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h1
      have htb : t ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith only [ha, ht.1]) ht.2 2
      have h2 : ‖offDiagTerm0 t m h‖ ≤ C * b ^ 2 * (((m.divisors.card * (m + h).divisors.card : ℕ) : ℝ) /
          ((m * (m + h) : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :=
        h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htb hC.le) (by positivity))
      exact (mul_le_mul hW_le h2 (norm_nonneg _) (le_max_right _ _)).trans_eq (by ring)
  have hswap : ∫ t in a..b, ∑' p : ℕ × ℕ, f p t = ∑' p : ℕ × ℕ, ∫ t in a..b, f p t := by
    simp_rw [intervalIntegral.integral_of_le hab]
    have hmeas : ∀ p, AEStronglyMeasurable (f p) (volume.restrict (Set.Ioc a b)) := fun p =>
      ((hf_cont p).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
    have hlint : ∑' p : ℕ × ℕ, ∫⁻ t in Set.Ioc a b, ‖f p t‖ₑ ≠ ⊤ := by
      have hle_each : ∀ p, ∫⁻ t in Set.Ioc a b, ‖f p t‖ₑ ≤ ENNReal.ofReal (u p * (b - a)) := fun p => by
        have hpt : ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)), ‖f p t‖ₑ ≤ ENNReal.ofReal (u p) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hf_bd p t ⟨ht.1.le, ht.2⟩)
        calc ∫⁻ t in Set.Ioc a b, ‖f p t‖ₑ
            ≤ ∫⁻ _t in Set.Ioc a b, ENNReal.ofReal (u p) := MeasureTheory.lintegral_mono_ae hpt
          _ = ENNReal.ofReal (u p) * volume (Set.Ioc a b) := by simp
          _ = ENNReal.ofReal (u p * (b - a)) := by
              rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (by dsimp [u]; split_ifs <;> positivity)]
      have hlt : ∑' p : ℕ × ℕ, ∫⁻ t in Set.Ioc a b, ‖f p t‖ₑ < ⊤ := by
        calc ∑' p : ℕ × ℕ, ∫⁻ t in Set.Ioc a b, ‖f p t‖ₑ
            ≤ ∑' p : ℕ × ℕ, ENNReal.ofReal (u p * (b - a)) := tsum_le_tsum hle_each
          _ = ENNReal.ofReal (∑' p : ℕ × ℕ, u p * (b - a)) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun p => mul_nonneg (by dsimp [u]; split_ifs <;> positivity)
                (by linarith only [hab])) (hu.mul_right _)).symm
          _ < ⊤ := ENNReal.ofReal_lt_top
      exact hlt.ne
    exact MeasureTheory.integral_tsum hmeas hlint
  have hcongr_lhs : ∫ t in a..b, W t * offDiagSum0 t =
      4 * (∫ t in a..b, ∑' p : ℕ × ℕ, f p t).re := by
    have hpt : ∀ t ∈ Set.uIcc a b, W t * offDiagSum0 t = 4 * (∑' p : ℕ × ℕ, f p t).re := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      rw [offDiagSum0_eq_tsum_prod (ha.trans ht.1)]
      have hmul : ∑' p : ℕ × ℕ, f p t = (W t : ℂ) * ∑' p : ℕ × ℕ,
          if p.1 = 0 ∨ p.2 = 0 then (0 : ℂ) else offDiagTerm0 t p.1 p.2 := by
        rw [← tsum_mul_left]
        refine tsum_congr fun p => by dsimp [f]; split_ifs <;> simp
      rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul]
    congr 1
    have hint_tsum : IntervalIntegrable (fun t => ∑' p : ℕ × ℕ, f p t) volume a b := by
      have hc : ContinuousOn (fun t => ∑' p : ℕ × ℕ, f p t) (Set.Icc a b) :=
        continuousOn_tsum hf_cont hu hf_bd
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hc.integrableOn_Icc
    exact Complex.reCLM.intervalIntegral_comp_comm hint_tsum
  rw [hcongr_lhs, hswap]
  congr 2
  refine tsum_congr fun p => by dsimp [f]; split_ifs <;> simp

end

end HeathBrown1979

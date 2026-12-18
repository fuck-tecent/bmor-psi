import Mathlib
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.Setup
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.Fresnel
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.Counterexample
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.StationaryPhase
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.Estimates

namespace Conjectures.Cuts.RefuteSI13V2

lemma phase_and_norm_of_approx {z : ℂ} {θ r err : ℝ}
    (hr : 0 < r) (herr : err ≤ r / 2)
    (happ : ‖e (-θ) * z - (r : ℂ) * e (-(Real.pi / 4))‖ ≤ err) :
    z ≠ 0 ∧ r / 2 ≤ ‖z‖ ∧ ‖e (Complex.arg z) - e (θ - Real.pi / 4)‖ ≤ 4 * err / r := by
  let main_t : ℂ := (r : ℂ) * e (-(Real.pi / 4))
  have hmain_norm : ‖main_t‖ = r := by
    dsimp only [main_t]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, norm_e, mul_one]
  have hez_norm : ‖e (-θ) * z‖ = ‖z‖ := by rw [norm_mul, norm_e, one_mul]
  have hz_ge : r / 2 ≤ ‖z‖ := by
    have h1 := norm_sub_norm_le main_t (e (-θ) * z)
    rw [norm_sub_rev, hmain_norm, hez_norm] at h1
    linarith
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  refine ⟨hz_ne, hz_ge, ?_⟩
  have harg : e (Complex.arg z) = z / (‖z‖ : ℂ) := e_arg_eq_div_norm hz_ne
  have h1 : ‖z / (‖z‖ : ℂ) - e (θ - Real.pi / 4)‖ =
      ‖e (-θ) * (z / (‖z‖ : ℂ)) - e (-(Real.pi / 4))‖ := by
    have hmul : e (-θ) * (z / (‖z‖ : ℂ) - e (θ - Real.pi / 4)) =
        e (-θ) * (z / (‖z‖ : ℂ)) - e (-(Real.pi / 4)) := by
      rw [mul_sub, ← e_add]
      congr 2; ring
    rw [← hmul, norm_mul, norm_e, one_mul]
  rw [harg, h1]
  have hdiv : e (-θ) * (z / (‖z‖ : ℂ)) - e (-(Real.pi / 4)) =
      ((e (-θ) * z - main_t) + ((r - ‖z‖ : ℝ) : ℂ) * e (-(Real.pi / 4))) / (‖z‖ : ℂ) := by
    dsimp only [main_t]
    have hne : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz_ne
    field_simp
    push_cast
    ring
  rw [hdiv, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have htri := norm_add_le (e (-θ) * z - main_t) (((r - ‖z‖ : ℝ) : ℂ) * e (-(Real.pi / 4)))
  have h2 : ‖((r - ‖z‖ : ℝ) : ℂ) * e (-(Real.pi / 4))‖ ≤ err := by
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have ha := abs_norm_sub_norm_le (e (-θ) * z) main_t
    rw [hez_norm, hmain_norm, abs_sub_comm] at ha
    exact le_trans ha happ
  have hnum : ‖(e (-θ) * z - main_t) + ((r - ‖z‖ : ℝ) : ℂ) * e (-(Real.pi / 4))‖ ≤ 2 * err := by linarith
  have herr_nn : 0 ≤ err := le_trans (norm_nonneg _) happ
  calc ‖(e (-θ) * z - main_t) + ((r - ‖z‖ : ℝ) : ℂ) * e (-(Real.pi / 4))‖ / ‖z‖
      ≤ (2 * err) / ‖z‖ := div_le_div_of_nonneg_right hnum (by linarith)
    _ ≤ (2 * err) / (r / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hz_ge
    _ = 4 * err / r := by ring

lemma region_B_deriv_lower {X K0 t0 : ℝ} {k : ℕ}
    (hX_pos : 0 < X) (hk_pos : 1 ≤ k) (ht0_pos : 0 < t0) (ht0_lt : t0 < 1 / 20)
    (hLy_le : Ly_ctr X K0 ≤ 2 * Real.pi * (X / 200))
    (hφ_sm : ContDiff ℝ 3 (fun y : ℝ => B_ctr X K0 y + y * Real.log k))
    (hφ'_eq : deriv (fun y : ℝ => B_ctr X K0 y + y * Real.log k) =
      fun y => deriv (B_ctr X K0) y + Real.log k)
    (hφ''_le : ∀ y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X),
      deriv (deriv (fun y : ℝ => B_ctr X K0 y + y * Real.log k)) y ≤ -(1 / (6 * Real.pi * X)))
    (hY_left : ∀ y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X), y ≤ y0_ctr X →
      Real.exp (-deriv (B_ctr X K0) y) = y / (2 * Real.pi))
    (hY_right : ∀ y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X), y0_ctr X + Ly_ctr X K0 ≤ y →
      Real.exp (-deriv (B_ctr X K0) y) = y / (2 * Real.pi))
    (hnotA : 2 * Real.pi * (k : ℝ) ∉
      Set.Icc (u_ctr X + t0 * T_ctr X) (u_ctr X + (1 - t0) * T_ctr X)) :
    ∀ y ∈ Set.Icc (u_ctr X + 2 * t0 * T_ctr X) (u_ctr X + (1 - 2 * t0) * T_ctr X),
      (5 / 36) * t0 ≤ |deriv (fun y : ℝ => B_ctr X K0 y + y * Real.log k) y| := by
  let φ : ℝ → ℝ := fun y => B_ctr X K0 y + y * Real.log k
  have hT_pos : 0 < T_ctr X := T_ctr_pos hX_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hφ'_step : ∀ x y : ℝ, x ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X) →
      y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X) → x ≤ y →
      deriv φ y ≤ deriv φ x - (1 / (6 * Real.pi * X)) * (y - x) := by
    intro x y hx hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have hmvt := exists_hasDerivAt_eq_slope (deriv φ) (deriv (deriv φ)) hlt
        (contDiff_deriv_nat (n := 2) hφ_sm).continuous.continuousOn
        (fun z _ => ((contDiff_deriv_nat (n := 2) hφ_sm).differentiable (by simp) z).hasDerivAt)
      rcases hmvt with ⟨c, hc, hsl⟩
      have hcJ : c ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X) :=
        ⟨le_trans hx.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hy.2⟩
      have hbd := hφ''_le c hcJ
      rw [hsl, div_le_iff₀ (sub_pos.mpr hlt)] at hbd
      linarith
  have hTlo := (T_ctr_bounds hX_pos).1
  have hstep_ge : (5 / 36) * t0 ≤ (1 / (6 * Real.pi * X)) * (t0 * T_ctr X) := by
    have h1 : (1 / (6 * Real.pi * X)) * (t0 * ((5 / 6) * Real.pi * X)) = (5 / 36) * t0 := by
      field_simp; ring
    rw [← h1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_of_lt hTlo) (le_of_lt ht0_pos)) (by positivity)
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnotA
  intro y hy
  have hyJ : y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X) :=
    ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
  rcases hnotA with hlt | hgt
  · let y1 := u_ctr X + t0 * T_ctr X
    have hy1J : y1 ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X) :=
      ⟨by dsimp only [y1]; nlinarith, by dsimp only [y1]; nlinarith⟩
    have hy1_le_y0 : y1 ≤ y0_ctr X := by
      dsimp only [y1]; unfold y0_ctr
      nlinarith [(u_ctr_bounds hX_pos).2, (T_ctr_bounds hX_pos).2]
    have hYy1 : Real.exp (-deriv (B_ctr X K0) y1) = y1 / (2 * Real.pi) :=
      hY_left y1 hy1J hy1_le_y0
    have hderiv_y1 : deriv φ y1 < 0 := by
      rw [hφ'_eq]; dsimp only
      have h1 : deriv (B_ctr X K0) y1 = -Real.log (y1 / (2 * Real.pi)) := by
        have := congr_arg Real.log hYy1
        rw [Real.log_exp] at this; linarith
      rw [h1]
      have hk_lt : (k : ℝ) < y1 / (2 * Real.pi) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      linarith [Real.log_lt_log hk_pos_r hk_lt]
    have hstep := hφ'_step y1 y hy1J hyJ (by dsimp only [y1]; nlinarith [hy.1])
    have hdist : t0 * T_ctr X ≤ y - y1 := by dsimp only [y1]; linarith [hy.1]
    have hle : deriv φ y ≤ -((5 / 36) * t0) := by
      have h1 : (1 / (6 * Real.pi * X)) * (t0 * T_ctr X) ≤ (1 / (6 * Real.pi * X)) * (y - y1) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
      linarith
    rw [abs_of_nonpos (by linarith)]; linarith
  · let y2 := u_ctr X + (1 - t0) * T_ctr X
    have hy2J : y2 ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X) :=
      ⟨by dsimp only [y2]; nlinarith, by dsimp only [y2]; nlinarith⟩
    have hy0L_le_y2 : y0_ctr X + Ly_ctr X K0 ≤ y2 := by
      dsimp only [y2]; unfold y0_ctr
      have huT := (u_add_T_ctr_bounds hX_pos).1
      have hThi := (T_ctr_bounds hX_pos).2
      nlinarith [hLy_le]
    have hYy2 : Real.exp (-deriv (B_ctr X K0) y2) = y2 / (2 * Real.pi) :=
      hY_right y2 hy2J hy0L_le_y2
    have hderiv_y2 : 0 < deriv φ y2 := by
      rw [hφ'_eq]; dsimp only
      have h1 : deriv (B_ctr X K0) y2 = -Real.log (y2 / (2 * Real.pi)) := by
        have := congr_arg Real.log hYy2
        rw [Real.log_exp] at this; linarith
      rw [h1]
      have hk_gt : y2 / (2 * Real.pi) < (k : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      have hy2_pos : 0 < y2 / (2 * Real.pi) := by
        have hu_pos : 0 < u_ctr X := lt_trans (by positivity) (u_ctr_bounds hX_pos).1
        have h1mt0 : 0 < 1 - t0 := by linarith
        dsimp only [y2]; positivity
      linarith [Real.log_lt_log hy2_pos hk_gt]
    have hstep := hφ'_step y y2 hyJ hy2J (by dsimp only [y2]; nlinarith [hy.2])
    have hdist : t0 * T_ctr X ≤ y2 - y := by dsimp only [y2]; linarith [hy.2]
    have hge : (5 / 36) * t0 ≤ deriv φ y := by
      have h1 : (1 / (6 * Real.pi * X)) * (t0 * T_ctr X) ≤ (1 / (6 * Real.pi * X)) * (y2 - y) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
      linarith
    rw [abs_of_nonneg (by linarith)]; exact hge

lemma region_B_I_bound {X K0 : ℝ} {k : ℕ}
    (hX : 100 ≤ X) (hK0 : 100 ≤ K0) (hk_pos : 1 ≤ k)
    (hlogX : 1 < Real.log X)
    (hLy_le : Ly_ctr X K0 ≤ 2 * Real.pi * (X / 200))
    (hs : ∀ z ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X),
      5 / 7 ≤ 2 * Real.pi * deriv (fun t => Real.exp (-deriv (B_ctr X K0) t)) z ∧
      2 * Real.pi * deriv (fun t => Real.exp (-deriv (B_ctr X K0) t)) z ≤ 5 / 3)
    (hY_end : X / 2 ≤ Real.exp (-deriv (B_ctr X K0) (u_ctr X)) ∧
      Real.exp (-deriv (B_ctr X K0) (u_ctr X + T_ctr X)) ≤ 2 * X)
    (hY_left : ∀ y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X), y ≤ y0_ctr X →
      Real.exp (-deriv (B_ctr X K0) y) = y / (2 * Real.pi))
    (hY_right : ∀ y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X), y0_ctr X + Ly_ctr X K0 ≤ y →
      Real.exp (-deriv (B_ctr X K0) y) = y / (2 * Real.pi))
    (hnotA : 2 * Real.pi * (k : ℝ) ∉
      Set.Icc (u_ctr X + (1 / (20 * Real.log (K0 * Real.log X))) * T_ctr X)
              (u_ctr X + (1 - 1 / (20 * Real.log (K0 * Real.log X))) * T_ctr X)) :
    ‖∫ y : ℝ, (w0 ((y - u_ctr X) / T_ctr X) : ℂ) * e (B_ctr X K0 y + y * Real.log k)‖ ≤
      28 * Real.exp 4 * Real.sqrt (6 * Real.pi * X) / (K0 * Real.log X) ^ 10 +
      1440 * Real.log (K0 * Real.log X) := by
  have hX_pos : 0 < X := by linarith
  have hT_pos : 0 < T_ctr X := T_ctr_pos hX_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hK0log_ge : 100 ≤ K0 * Real.log X := by nlinarith
  have hlog_K0log_gt : 1 < Real.log (K0 * Real.log X) := by
    have h1 : Real.exp 1 < K0 * Real.log X := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) h1
  let t0 : ℝ := 1 / (20 * Real.log (K0 * Real.log X))
  have ht0_pos : 0 < t0 := by dsimp only [t0]; positivity
  have ht0_lt : t0 < 1 / 20 := by
    dsimp only [t0]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 20)]
    linarith
  let W : ℝ → ℝ := fun y => w0 ((y - u_ctr X) / T_ctr X)
  let φ : ℝ → ℝ := fun y => B_ctr X K0 y + y * Real.log k
  let b1 := u_ctr X + 2 * t0 * T_ctr X
  let mid := u_ctr X + T_ctr X / 2
  let b2 := u_ctr X + (1 - 2 * t0) * T_ctr X
  have hu_b1 : u_ctr X ≤ b1 := by dsimp only [b1]; nlinarith
  have hb1_mid : b1 ≤ mid := by dsimp only [b1, mid]; nlinarith
  have hmid_b2 : mid ≤ b2 := by dsimp only [mid, b2]; nlinarith
  have hb2_uT : b2 ≤ u_ctr X + T_ctr X := by dsimp only [b2]; nlinarith
  rw [I_ctr_eq_intervalIntegral X K0 hX_pos k]
  have hW_sm : ContDiff ℝ 2 W :=
    (w0_smooth 2).comp ((contDiff_id.sub contDiff_const).div_const (T_ctr X))
  have hφ_sm : ContDiff ℝ 3 φ :=
    (B_ctr_smooth hX_pos 3).add (contDiff_id.mul contDiff_const)
  have hφ_deriv : ∀ y, HasDerivAt φ (deriv (B_ctr X K0) y + Real.log k) y := fun y =>
    ((B_ctr_smooth hX_pos 1).differentiable (by simp) y).hasDerivAt.add
      (by simpa using (hasDerivAt_id y).mul_const (Real.log k))
  have hφ'_eq : deriv φ = fun y => deriv (B_ctr X K0) y + Real.log k :=
    funext fun y => (hφ_deriv y).deriv
  have hφ''_eq : deriv (deriv φ) = iteratedDeriv 2 (B_ctr X K0) := by
    rw [hφ'_eq]; funext y
    rw [deriv_add_const, iteratedDeriv_succ, iteratedDeriv_one]
  have hcont : Continuous (fun y : ℝ => (W y : ℂ) * e (φ y)) := by
    unfold e
    exact (Complex.continuous_ofReal.comp hW_sm.continuous).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφ_sm.continuous)))
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (u_ctr X) b1)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) b1 mid)
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (u_ctr X) mid)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) mid b2)
  have hsp3 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (u_ctr X) b2)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) b2 (u_ctr X + T_ctr X))
  rw [← hsp3, ← hsp2, ← hsp1]
  have hμ_pos : 0 < 1 / (6 * Real.pi * X) := by positivity
  have hφ''_le : ∀ y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X),
      deriv (deriv φ) y ≤ -(1 / (6 * Real.pi * X)) := by
    intro y hy
    rw [hφ''_eq]
    have h1 := (deriv2_B_ctr_bounds hX_pos hy hs hY_end).2
    have h2 : 1 / (6 * Real.pi * X) ≤ 5 / (28 * Real.pi * X) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have hw0_2t0 : w0 (2 * t0) ≤ Real.exp 4 / (K0 * Real.log X) ^ 10 := by
    have hoo : 2 * t0 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [w0_eq_exp hoo]
    have hprod : 2 * t0 * (1 - 2 * t0) ≤ 2 * t0 := by nlinarith
    have hinv : 1 / (2 * t0) ≤ 1 / (2 * t0 * (1 - 2 * t0)) :=
      one_div_le_one_div_of_le (mul_pos hoo.1 (sub_pos.mpr hoo.2)) hprod
    have h2t0_inv : 1 / (2 * t0) = 10 * Real.log (K0 * Real.log X) := by
      dsimp only [t0]; field_simp; ring
    have hexp_le : 4 - 1 / (2 * t0 * (1 - 2 * t0)) ≤ 4 - 10 * Real.log (K0 * Real.log X) := by linarith
    calc Real.exp (4 - 1 / (2 * t0 * (1 - 2 * t0)))
        ≤ Real.exp (4 - 10 * Real.log (K0 * Real.log X)) := Real.exp_le_exp.mpr hexp_le
      _ = Real.exp 4 / Real.exp (10 * Real.log (K0 * Real.log X)) := Real.exp_sub _ _
      _ = Real.exp 4 / (K0 * Real.log X) ^ 10 := by
          congr 1
          rw [show (10 : ℝ) * Real.log (K0 * Real.log X) = ((10 : ℕ) : ℝ) * Real.log (K0 * Real.log X) by norm_num,
            ← Real.log_pow, Real.exp_log (pow_pos (by linarith) 10)]
  -- Piece 1: [u, b1]
  have hp1 : ‖∫ y in (u_ctr X)..b1, (W y : ℂ) * e (φ y)‖ ≤
      14 * w0 (2 * t0) * Real.sqrt (6 * Real.pi * X) := by
    have hbd := vdc_signed_subinterval (a := u_ctr X) (b := b1) (M0 := w0 (2 * t0))
      (μ := 1 / (6 * Real.pi * X)) hu_b1 (w0_nonneg _) hμ_pos
      (fun y _ => hW_sm.differentiable (by simp) y)
      (contDiff_deriv_nat (n := 1) hW_sm).continuous.continuousOn
      (fun y _ => hφ_sm.differentiable (by simp) y)
      (fun y _ => (contDiff_deriv_nat (n := 2) hφ_sm).differentiable (by simp) y)
      (contDiff_deriv_nat (n := 1) (contDiff_deriv_nat (n := 2) hφ_sm)).continuous.continuousOn
      (fun y hy => hφ''_le y ⟨hy.1, le_trans hy.2 (le_trans hb1_mid (le_trans hmid_b2 hb2_uT))⟩)
      (fun y hy => by
        rw [abs_of_nonneg (w0_nonneg _)]
        have hs_mem : (y - u_ctr X) / T_ctr X ∈ Set.Icc (0 : ℝ) (1 / 2) := by
          constructor
          · exact div_nonneg (sub_nonneg.mpr hy.1) (le_of_lt hT_pos)
          · rw [div_le_iff₀ hT_pos]; dsimp only [b1] at hy; nlinarith [hy.2]
        have hs_le : (y - u_ctr X) / T_ctr X ≤ 2 * t0 := by
          rw [div_le_iff₀ hT_pos]; dsimp only [b1] at hy; linarith [hy.2]
        exact w0_mono hs_mem ⟨by linarith, by linarith⟩ hs_le)
      (Or.inl fun y hy => deriv_W_ctr_nonneg_left hX_pos ⟨hy.1, le_trans hy.2 hb1_mid⟩)
    have hsqrt_inv : 14 * w0 (2 * t0) / Real.sqrt (1 / (6 * Real.pi * X)) =
        14 * w0 (2 * t0) * Real.sqrt (6 * Real.pi * X) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < 6 * Real.pi * X))]
    linarith
  -- Piece 4: [b2, u + T]
  have hp4 : ‖∫ y in b2..(u_ctr X + T_ctr X), (W y : ℂ) * e (φ y)‖ ≤
      14 * w0 (2 * t0) * Real.sqrt (6 * Real.pi * X) := by
    have hbd := vdc_signed_subinterval (a := b2) (b := u_ctr X + T_ctr X) (M0 := w0 (2 * t0))
      (μ := 1 / (6 * Real.pi * X)) hb2_uT (w0_nonneg _) hμ_pos
      (fun y _ => hW_sm.differentiable (by simp) y)
      (contDiff_deriv_nat (n := 1) hW_sm).continuous.continuousOn
      (fun y _ => hφ_sm.differentiable (by simp) y)
      (fun y _ => (contDiff_deriv_nat (n := 2) hφ_sm).differentiable (by simp) y)
      (contDiff_deriv_nat (n := 1) (contDiff_deriv_nat (n := 2) hφ_sm)).continuous.continuousOn
      (fun y hy => hφ''_le y ⟨le_trans hu_b1 (le_trans hb1_mid (le_trans hmid_b2 hy.1)), hy.2⟩)
      (fun y hy => by
        rw [abs_of_nonneg (w0_nonneg _), ← w0_symm (2 * t0)]
        have hs_mem : (y - u_ctr X) / T_ctr X ∈ Set.Icc (1 / 2 : ℝ) 1 := by
          constructor
          · rw [le_div_iff₀ hT_pos]; dsimp only [b2] at hy; nlinarith [hy.1]
          · rw [div_le_one hT_pos]; linarith [hy.2]
        have hs_ge : 1 - 2 * t0 ≤ (y - u_ctr X) / T_ctr X := by
          rw [le_div_iff₀ hT_pos]; dsimp only [b2] at hy; linarith [hy.1]
        exact w0_anti ⟨by linarith, by linarith⟩ hs_mem hs_ge)
      (Or.inr fun y hy => deriv_W_ctr_nonpos_right hX_pos ⟨le_trans hmid_b2 hy.1, hy.2⟩)
    have hsqrt_inv : 14 * w0 (2 * t0) / Real.sqrt (1 / (6 * Real.pi * X)) =
        14 * w0 (2 * t0) * Real.sqrt (6 * Real.pi * X) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < 6 * Real.pi * X))]
    linarith
  -- Middle pieces [b1, mid] and [mid, b2]: |deriv φ y| >= (5 / 36) * t0
  have hφ'_mid : ∀ y ∈ Set.Icc b1 b2, (5 / 36) * t0 ≤ |deriv φ y| :=
    region_B_deriv_lower hX_pos hk_pos ht0_pos ht0_lt hLy_le hφ_sm hφ'_eq hφ''_le hY_left hY_right hnotA
  have hp2 : ‖∫ y in b1..mid, (W y : ℂ) * e (φ y)‖ ≤ 36 / t0 := by
    have hbd := ibp_oscillatory_bound_signed_deriv hb1_mid (m := (5 / 36) * t0) (M0 := 1)
      (by positivity) (by norm_num)
      (fun y _ => hW_sm.differentiable (by simp) y)
      (contDiff_deriv_nat (n := 1) hW_sm).continuous.continuousOn
      (fun y _ => hφ_sm.differentiable (by simp) y)
      (fun y _ => (contDiff_deriv_nat (n := 2) hφ_sm).differentiable (by simp) y)
      (contDiff_deriv_nat (n := 1) (contDiff_deriv_nat (n := 2) hφ_sm)).continuous.continuousOn
      (fun y hy => le_trans (hφ''_le y ⟨le_trans hu_b1 hy.1, le_trans hy.2 (le_trans hmid_b2 hb2_uT)⟩) (by linarith))
      (fun y hy => hφ'_mid y ⟨hy.1, le_trans hy.2 hmid_b2⟩)
      (fun y _ => by rw [abs_of_nonneg (w0_nonneg _)]; exact w0_le_one _)
      (Or.inl fun y hy => deriv_W_ctr_nonneg_left hX_pos ⟨le_trans hu_b1 hy.1, hy.2⟩)
    have hdiff : |W mid - W b1| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [w0_nonneg ((mid - u_ctr X) / T_ctr X),
        w0_le_one ((mid - u_ctr X) / T_ctr X), w0_nonneg ((b1 - u_ctr X) / T_ctr X),
        w0_le_one ((b1 - u_ctr X) / T_ctr X)]
    have hdiv : |W mid - W b1| / ((5 / 36) * t0) ≤ 1 / ((5 / 36) * t0) :=
      div_le_div_of_nonneg_right hdiff (by positivity)
    have heq : 4 * (1 : ℝ) / ((5 / 36) * t0) + 1 / ((5 / 36) * t0) = 36 / t0 := by field_simp; ring
    linarith
  have hp3 : ‖∫ y in mid..b2, (W y : ℂ) * e (φ y)‖ ≤ 36 / t0 := by
    have hbd := ibp_oscillatory_bound_signed_deriv hmid_b2 (m := (5 / 36) * t0) (M0 := 1)
      (by positivity) (by norm_num)
      (fun y _ => hW_sm.differentiable (by simp) y)
      (contDiff_deriv_nat (n := 1) hW_sm).continuous.continuousOn
      (fun y _ => hφ_sm.differentiable (by simp) y)
      (fun y _ => (contDiff_deriv_nat (n := 2) hφ_sm).differentiable (by simp) y)
      (contDiff_deriv_nat (n := 1) (contDiff_deriv_nat (n := 2) hφ_sm)).continuous.continuousOn
      (fun y hy => le_trans (hφ''_le y ⟨le_trans hu_b1 (le_trans hb1_mid hy.1), le_trans hy.2 hb2_uT⟩) (by linarith))
      (fun y hy => hφ'_mid y ⟨le_trans hb1_mid hy.1, hy.2⟩)
      (fun y _ => by rw [abs_of_nonneg (w0_nonneg _)]; exact w0_le_one _)
      (Or.inr fun y hy => deriv_W_ctr_nonpos_right hX_pos ⟨hy.1, le_trans hy.2 hb2_uT⟩)
    have hdiff : |W b2 - W mid| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [w0_nonneg ((mid - u_ctr X) / T_ctr X),
        w0_le_one ((mid - u_ctr X) / T_ctr X), w0_nonneg ((b2 - u_ctr X) / T_ctr X),
        w0_le_one ((b2 - u_ctr X) / T_ctr X)]
    have hdiv : |W b2 - W mid| / ((5 / 36) * t0) ≤ 1 / ((5 / 36) * t0) :=
      div_le_div_of_nonneg_right hdiff (by positivity)
    have heq : 4 * (1 : ℝ) / ((5 / 36) * t0) + 1 / ((5 / 36) * t0) = 36 / t0 := by field_simp; ring
    linarith
  have hn1 := norm_add_le
    (((∫ y in (u_ctr X)..b1, (W y : ℂ) * e (φ y)) + (∫ y in b1..mid, (W y : ℂ) * e (φ y))) +
      (∫ y in mid..b2, (W y : ℂ) * e (φ y)))
    (∫ y in b2..(u_ctr X + T_ctr X), (W y : ℂ) * e (φ y))
  have hn2 := norm_add_le
    ((∫ y in (u_ctr X)..b1, (W y : ℂ) * e (φ y)) + (∫ y in b1..mid, (W y : ℂ) * e (φ y)))
    (∫ y in mid..b2, (W y : ℂ) * e (φ y))
  have hn3 := norm_add_le
    (∫ y in (u_ctr X)..b1, (W y : ℂ) * e (φ y))
    (∫ y in b1..mid, (W y : ℂ) * e (φ y))
  have h72 : 36 / t0 + 36 / t0 = 1440 * Real.log (K0 * Real.log X) := by
    dsimp only [t0]; field_simp; ring
  have h28 : 14 * w0 (2 * t0) * Real.sqrt (6 * Real.pi * X) +
      14 * w0 (2 * t0) * Real.sqrt (6 * Real.pi * X) ≤
      28 * Real.exp 4 * Real.sqrt (6 * Real.pi * X) / (K0 * Real.log X) ^ 10 := by
    have h1 : 14 * w0 (2 * t0) * Real.sqrt (6 * Real.pi * X) +
        14 * w0 (2 * t0) * Real.sqrt (6 * Real.pi * X) =
        28 * w0 (2 * t0) * Real.sqrt (6 * Real.pi * X) := by ring
    rw [h1]
    calc 28 * w0 (2 * t0) * Real.sqrt (6 * Real.pi * X)
        ≤ 28 * (Real.exp 4 / (K0 * Real.log X) ^ 10) * Real.sqrt (6 * Real.pi * X) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw0_2t0 (by norm_num)) (Real.sqrt_nonneg _)
      _ = 28 * Real.exp 4 * Real.sqrt (6 * Real.pi * X) / (K0 * Real.log X) ^ 10 := by ring
  linarith only [hn1, hn2, hn3, hp1, hp2, hp3, hp4, h72, h28]

end Conjectures.Cuts.RefuteSI13V2

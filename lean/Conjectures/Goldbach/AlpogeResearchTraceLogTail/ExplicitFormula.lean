import Mathlib
import Conjectures.Goldbach.AlpogeResearchTraceLogTail.ThetaL
import Conjectures.Goldbach.AlpogeResearchTraceLogTail.AlgebraCore
import Conjectures.Goldbach.AlpogeResearchTraceLogTail.Algebra
import Conjectures.Goldbach.AlpogeResearchTraceLogTail.DigammaBounds
import Conjectures.Goldbach.AlpogeResearchTraceLogTail.ZeroDensity
import Conjectures.Goldbach.AlpogeResearchTraceLogTail.MellinContour
import Conjectures.Goldbach.GrhProgressionError

/-!
# Explicit formula, contour shift, and proof of `AlpogeResearchTraceLogTail`
-/

noncomputable section

open Complex Filter Topology MeasureTheory Set
open scoped Real ComplexConjugate BigOperators

namespace TraceLogTail

/-! ## Section 3: Mellin inversion on `Re(s) = 3` and contour shift to `Re(s) = -1/2` -/

/-- Helper: absolute summability of the twisted `cCoeff` Dirichlet series at `s = 2`. -/
private lemma smoothed_b_summable (t : ℝ) :
    Summable fun n : ℕ =>
      ‖LSeries.term (fun n => if n = 0 then (0 : ℂ) else (cCoeff n : ℂ) / (n : ℂ) ^ (1 + (t : ℂ) * I)) (2 : ℂ) n‖ := by
  let b : ℕ → ℂ := fun n => if n = 0 then 0 else (cCoeff n : ℂ) / (n : ℂ) ^ (1 + (t : ℂ) * I)
  have hΛ := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (3 : ℂ)) (by norm_num)).norm.mul_left 2
  refine hΛ.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    have hre2 : (2 : ℂ).re = 2 := rfl
    have hre3 : (3 : ℂ).re = 3 := rfl
    simp only [ite_eq_right hn, norm_div, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast_cpow_of_pos hn_pos, Complex.add_re, Complex.one_re,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_zero, add_zero, hre2, hre3]
    rw [div_div, ← Real.rpow_add (by exact_mod_cast hn_pos : (0 : ℝ) < n)]
    have h12 : (1 : ℝ) + 2 = 3 := by norm_num
    rw [h12, ← mul_div_assoc]
    have hle : |cCoeff n| ≤ 2 * |ArithmeticFunction.vonMangoldt n| := by
      rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]; exact abs_cCoeff_le n
    exact div_le_div_of_nonneg_right hle (by positivity)

/-- Helper: `LSeries` of the twisted `cCoeff` matches `-logDeriv LFun` on `Re(s) = 3`. -/
private lemma smoothed_LSeries_eq_neg_logDeriv (t u : ℝ) :
    LSeries (fun n => if n = 0 then (0 : ℂ) else (cCoeff n : ℂ) / (n : ℂ) ^ (1 + (t : ℂ) * I))
      ((2 : ℂ) + (u : ℂ) * I) = -logDeriv LFun (3 + ((u + t : ℝ) : ℂ) * I) := by
  have hs : 1 < (3 + ((u + t : ℝ) : ℂ) * I).re := by simp
  rw [(neg_logDeriv_LFun_eq_LSeries hs).2]
  unfold LSeries
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    simp only [ite_eq_right hn, div_div, ← Complex.cpow_add _ _ hnC]
    congr 2; push_cast; ring

/-- Mellin inversion on `Re(s) = 3` for the twisted `cCoeff` sum with `trapWeight a c Δ`. -/
lemma smoothed_sum_eq_vertical {a c Δ : ℝ} (ha : 0 < a) (hΔ : 0 < Δ) (hac : a + Δ ≤ c) (t : ℝ) :
    (∑' n : ℕ, (if n = 0 then (0 : ℂ) else (cCoeff n : ℂ) / (n : ℂ) ^ (1 + (t : ℂ) * I)) *
        trapWeight a c Δ n) =
      (1 / (2 * Real.pi)) • ∫ y : ℝ,
        (-logDeriv LFun (3 + (y : ℂ) * I)) * mellinTrap a c Δ (2 + ((y - t : ℝ) : ℂ) * I) := by
  have hc : 0 < c := by linarith
  let b : ℕ → ℂ := fun n => if n = 0 then 0 else (cCoeff n : ℂ) / (n : ℂ) ^ (1 + (t : ℂ) * I)
  have hb0 : b 0 = 0 := by simp [b]
  have h2C : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
  have hAbs : Summable fun n : ℕ => ‖LSeries.term b ((2 : ℝ) : ℂ) n‖ := by
    simpa only [h2C] using smoothed_b_summable t
  have hInv_c := GoldbachSmoothing.cutoff_tsum_eq_vertical b hb0 hc hΔ (by norm_num : (0 : ℝ) < 2) hAbs
  have hInv_a := GoldbachSmoothing.cutoff_tsum_eq_vertical b hb0 ha hΔ (by norm_num : (0 : ℝ) < 2) hAbs
  have hInt_c := GoldbachSmoothing.integrable_LSeries_mul_kernel b hc hΔ (by norm_num : (0 : ℝ) < 2) hAbs
  have hInt_a := GoldbachSmoothing.integrable_LSeries_mul_kernel b ha hΔ (by norm_num : (0 : ℝ) < 2) hAbs
  simp only [h2C] at hInv_c hInv_a hInt_c hInt_a
  have hsum_c : Summable fun n : ℕ => b n * GoldbachSmoothing.cutoff c Δ n := by
    refine summable_of_ne_finset_zero (s := Finset.range (⌊c + Δ⌋₊ + 1)) fun n hn => ?_
    have hge : c + Δ ≤ (n : ℝ) := by
      have h1 : ⌊c + Δ⌋₊ + 1 ≤ n := by rw [Finset.mem_range] at hn; omega
      have h2 : c + Δ < (⌊c + Δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      exact h2.le.trans (by exact_mod_cast h1)
    rw [GoldbachSmoothing.cutoff_eq_zero hΔ.le hge, mul_zero]
  have hsum_a : Summable fun n : ℕ => b n * GoldbachSmoothing.cutoff a Δ n := by
    refine summable_of_ne_finset_zero (s := Finset.range (⌊a + Δ⌋₊ + 1)) fun n hn => ?_
    have hge : a + Δ ≤ (n : ℝ) := by
      have h1 : ⌊a + Δ⌋₊ + 1 ≤ n := by rw [Finset.mem_range] at hn; omega
      have h2 : a + Δ < (⌊a + Δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      exact h2.le.trans (by exact_mod_cast h1)
    rw [GoldbachSmoothing.cutoff_eq_zero hΔ.le hge, mul_zero]
  have hdiff_tsum : (∑' n : ℕ, b n * trapWeight a c Δ n) =
      (∑' n : ℕ, b n * GoldbachSmoothing.cutoff c Δ n) -
      (∑' n : ℕ, b n * GoldbachSmoothing.cutoff a Δ n) := by
    rw [← hsum_c.tsum_sub hsum_a]
    refine tsum_congr fun n => ?_
    unfold trapWeight
    exact mul_sub _ _ _
  have hcongr : (∫ u : ℝ,
      LSeries b ((2 : ℂ) + (u : ℂ) * I) * GoldbachSmoothing.kernel c Δ ((2 : ℂ) + (u : ℂ) * I) -
      LSeries b ((2 : ℂ) + (u : ℂ) * I) * GoldbachSmoothing.kernel a Δ ((2 : ℂ) + (u : ℂ) * I)) =
      ∫ u : ℝ, (-logDeriv LFun (3 + ((u + t : ℝ) : ℂ) * I)) * mellinTrap a c Δ ((2 : ℂ) + (u : ℂ) * I) := by
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [← mul_sub, smoothed_LSeries_eq_neg_logDeriv t u,
      ← mellinTrap_eq_kernel_sub_of_pos_re ha hΔ hac (by simp : (0 : ℝ) < ((2 : ℂ) + (u : ℂ) * I).re)]
  change (∑' n : ℕ, b n * trapWeight a c Δ n) = _
  calc (∑' n : ℕ, b n * trapWeight a c Δ n)
      = (∑' n : ℕ, b n * GoldbachSmoothing.cutoff c Δ n) -
          (∑' n : ℕ, b n * GoldbachSmoothing.cutoff a Δ n) := hdiff_tsum
    _ = (1 / (2 * Real.pi)) •
          ((∫ u : ℝ, LSeries b ((2 : ℂ) + (u : ℂ) * I) * GoldbachSmoothing.kernel c Δ ((2 : ℂ) + (u : ℂ) * I)) -
            ∫ u : ℝ, LSeries b ((2 : ℂ) + (u : ℂ) * I) * GoldbachSmoothing.kernel a Δ ((2 : ℂ) + (u : ℂ) * I)) := by
        rw [hInv_c, hInv_a, ← smul_sub]
    _ = (1 / (2 * Real.pi)) • ∫ u : ℝ,
          (LSeries b ((2 : ℂ) + (u : ℂ) * I) * GoldbachSmoothing.kernel c Δ ((2 : ℂ) + (u : ℂ) * I) -
            LSeries b ((2 : ℂ) + (u : ℂ) * I) * GoldbachSmoothing.kernel a Δ ((2 : ℂ) + (u : ℂ) * I)) := by
        rw [← integral_sub hInt_c hInt_a]
    _ = (1 / (2 * Real.pi)) • ∫ u : ℝ,
          (-logDeriv LFun (3 + ((u + t : ℝ) : ℂ) * I)) * mellinTrap a c Δ ((2 : ℂ) + (u : ℂ) * I) := by
        rw [hcongr]
    _ = (1 / (2 * Real.pi)) • ∫ y : ℝ,
          (-logDeriv LFun (3 + (y : ℂ) * I)) * mellinTrap a c Δ (2 + ((y - t : ℝ) : ℂ) * I) := by
        refine congrArg ((1 / (2 * Real.pi)) • ·) ?_
        have hshift :
            (∫ u : ℝ, (-logDeriv LFun (3 + ((u + t : ℝ) : ℂ) * I)) * mellinTrap a c Δ ((2 : ℂ) + (u : ℂ) * I)) =
            ∫ u : ℝ, (-logDeriv LFun (3 + ((u + t : ℝ) : ℂ) * I)) * mellinTrap a c Δ (2 + ((u + t - t : ℝ) : ℂ) * I) := by
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          dsimp only
          rw [add_sub_cancel_right]
        exact hshift.trans (MeasureTheory.integral_add_right_eq_self
          (fun y : ℝ => (-logDeriv LFun (3 + (y : ℂ) * I)) * mellinTrap a c Δ (2 + ((y - t : ℝ) : ℂ) * I)) t)

/-- Elementary integral bound `∫ u in (1 : ℝ)..M, (1 + Real.log u) / u^2 ≤ 2` for `1 ≤ M`. -/
private lemma integral_one_add_log_div_sq_le {M : ℝ} (hM : 1 ≤ M) :
    (∫ u : ℝ in (1 : ℝ)..M, (1 + Real.log u) / u ^ 2) ≤ 2 := by
  let F : ℝ → ℝ := fun u => -(2 + Real.log u) / u
  have hF_deriv : ∀ u ∈ Set.uIcc (1 : ℝ) M, HasDerivAt F ((1 + Real.log u) / u ^ 2) u := fun u hu => by
    rw [Set.uIcc_of_le hM] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    have h1 : HasDerivAt (fun x : ℝ => -(2 + Real.log x)) (-u⁻¹) u := by
      have hlog : HasDerivAt (fun x : ℝ => 2 + Real.log x) u⁻¹ u :=
        (Real.hasDerivAt_log hu_pos.ne').const_add 2
      exact hlog.neg
    have hdiv := h1.div (hasDerivAt_id u) hu_pos.ne'
    have hval : (-u⁻¹ * u - -(2 + Real.log u) * 1) / u ^ 2 = (1 + Real.log u) / u ^ 2 := by
      field_simp [hu_pos.ne']; ring
    exact hdiv.congr_deriv hval
  have hcont : ContinuousOn (fun u : ℝ => (1 + Real.log u) / u ^ 2) (Set.uIcc 1 M) := by
    refine (continuousOn_const.add (Real.continuousOn_log.mono fun u hu => ?_)).div
      (continuousOn_pow 2) fun u hu => ?_
    · rw [Set.uIcc_of_le hM] at hu; exact (lt_of_lt_of_le zero_lt_one hu.1).ne'
    · rw [Set.uIcc_of_le hM] at hu; exact pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one hu.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont.intervalIntegrable]
  dsimp [F]
  rw [Real.log_one, add_zero, div_one]
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hneg : -(2 + Real.log M) / M ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

/-- Uniform bound on the left vertical integral `Re(s) = -1/2` over `[-H, H]`. -/
private lemma left_vertical_integral_bound {a c Δ t H C_left : ℝ}
    (ha : 0 < a) (hΔ : 0 < Δ) (hac : a + Δ ≤ c) (hH : 0 ≤ H) (hC_left : 0 ≤ C_left)
    (hL_left : ∀ y : ℝ, ‖logDeriv LFun ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 2 * Real.log (|y| + 2) + C_left) :
    ‖∫ y : ℝ in (-H)..H, (-logDeriv LFun ((-1 / 2 : ℂ) + (y : ℂ) * I)) *
        mellinTrap a c Δ ((-3 / 2 : ℂ) + ((y - t : ℝ) : ℂ) * I)‖ ≤
      2 * (2 * Real.log (|t| + 3) + C_left) * ((c + Δ - a) * a ^ (-5 / 2 : ℝ)) +
      (16 * a ^ (-1 / 2 : ℝ) / Δ) * (2 * Real.log (2 * (|t| + 2)) + 2 + C_left) := by
  -- Shift variable `u = y - t`, so `y ∈ [-H, H]` becomes `u ∈ [-H - t, H - t]`.
  let g : ℝ → ℂ := fun u =>
    (-logDeriv LFun ((-1 / 2 : ℂ) + ((u + t : ℝ) : ℂ) * I)) *
      mellinTrap a c Δ ((-3 / 2 : ℂ) + (u : ℂ) * I)
  have hshift : (∫ y : ℝ in (-H)..H, (-logDeriv LFun ((-1 / 2 : ℂ) + (y : ℂ) * I)) *
        mellinTrap a c Δ ((-3 / 2 : ℂ) + ((y - t : ℝ) : ℂ) * I)) =
      ∫ u : ℝ in (-H - t)..(H - t), g u := by
    have h := intervalIntegral.integral_comp_sub_right
      (f := fun u : ℝ => (-logDeriv LFun ((-1 / 2 : ℂ) + ((u + t : ℝ) : ℂ) * I)) *
        mellinTrap a c Δ ((-3 / 2 : ℂ) + (u : ℂ) * I)) (a := -H) (b := H) t
    simpa [g, sub_add_cancel] using h
  rw [hshift]
  -- Bound `‖g u‖` by an explicit nonnegative integrable majorant `B(u)`!
  let M_near : ℝ := (2 * Real.log (|t| + 3) + C_left) * ((c + Δ - a) * a ^ (-5 / 2 : ℝ))
  let M_far : ℝ := (4 * a ^ (-1 / 2 : ℝ) / Δ) * (2 * Real.log (2 * (|t| + 2)) + 2 + C_left)
  have hM_near_nn : 0 ≤ M_near := by
    dsimp [M_near]
    have h1 : 0 ≤ Real.log (|t| + 3) := Real.log_nonneg (by linarith [abs_nonneg t])
    have h2 : 0 ≤ c + Δ - a := by linarith
    have h3 : 0 ≤ a ^ (-5 / 2 : ℝ) := Real.rpow_nonneg ha.le _
    positivity
  have hM_far_nn : 0 ≤ M_far := by
    dsimp [M_far]
    have h1 : 0 ≤ Real.log (2 * (|t| + 2)) := Real.log_nonneg (by linarith [abs_nonneg t])
    have h2 : 0 ≤ a ^ (-1 / 2 : ℝ) := Real.rpow_nonneg ha.le _
    positivity
  let maj : ℝ → ℝ := fun u =>
    if |u| ≤ 1 then M_near else (4 * a ^ (-1 / 2 : ℝ) / Δ) *
      ((2 * Real.log (2 * (|t| + 2)) + C_left) * (1 / u ^ 2) + 2 * ((1 + Real.log |u|) / u ^ 2))
  have hmaj_nn (u : ℝ) : 0 ≤ maj u := by
    dsimp [maj]
    split_ifs with h
    · exact hM_near_nn
    · have hu1 : 1 < |u| := not_le.mp h
      have hlog1 : 0 ≤ Real.log |u| := Real.log_nonneg hu1.le
      have hlog2 : 0 ≤ Real.log (2 * (|t| + 2)) := Real.log_nonneg (by linarith [abs_nonneg t])
      have ha1 : 0 ≤ a ^ (-1 / 2 : ℝ) := Real.rpow_nonneg ha.le _
      positivity
  have hpoint (u : ℝ) : ‖g u‖ ≤ maj u := by
    dsimp only [g, maj]
    rw [norm_mul, norm_neg]
    have hL := hL_left (u + t)
    split_ifs with hu1
    · have hlog_le : Real.log (|u + t| + 2) ≤ Real.log (|t| + 3) := by
        apply Real.log_le_log (by positivity)
        linarith [abs_add_le u t]
      have hM := norm_mellinTrap_integral_bound ha hΔ hac ((-3 / 2 : ℂ) + (u : ℂ) * I)
      have hre : ((-3 / 2 : ℂ) + (u : ℂ) * I).re - 1 = -5 / 2 := by simp; norm_num
      rw [hre] at hM
      have hmax : max (a ^ (-5 / 2 : ℝ)) ((c + Δ) ^ (-5 / 2 : ℝ)) = a ^ (-5 / 2 : ℝ) :=
        max_eq_left (Real.rpow_le_rpow_of_nonpos ha (by linarith) (by norm_num))
      rw [hmax] at hM
      exact mul_le_mul (by linarith) hM (norm_nonneg _)
        (add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [abs_nonneg t]))) hC_left)
    · have hu_gt1 : 1 < |u| := not_le.mp hu1
      have hu_ne : u ≠ 0 := fun h => by rw [h, abs_zero] at hu_gt1; linarith
      have hM := norm_mellinTrap_closed_bound ha hΔ hac (w := (-3 / 2 : ℂ) + (u : ℂ) * I) (by simpa using hu_ne)
      have hre : ((-3 / 2 : ℂ) + (u : ℂ) * I).re + 1 = -1 / 2 := by simp; norm_num
      have him : ((-3 / 2 : ℂ) + (u : ℂ) * I).im = u := by simp
      rw [hre, him] at hM
      have hmax : max (a ^ (-1 / 2 : ℝ)) ((c + Δ) ^ (-1 / 2 : ℝ)) = a ^ (-1 / 2 : ℝ) :=
        max_eq_left (Real.rpow_le_rpow_of_nonpos ha (by linarith) (by norm_num))
      rw [hmax] at hM
      have hlog_le : Real.log (|u + t| + 2) ≤ Real.log (2 * (|t| + 2)) + Real.log |u| := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        apply Real.log_le_log (by positivity)
        have htri : |u + t| ≤ |u| + |t| := abs_add_le u t
        nlinarith [abs_nonneg t]
      have hL' : ‖logDeriv LFun ((-1 / 2 : ℂ) + ((u + t : ℝ) : ℂ) * I)‖ ≤
          (2 * Real.log (2 * (|t| + 2)) + C_left) + 2 * (1 + Real.log |u|) := by
        linarith
      calc ‖logDeriv LFun ((-1 / 2 : ℂ) + ((u + t : ℝ) : ℂ) * I)‖ *
              ‖mellinTrap a c Δ ((-3 / 2 : ℂ) + (u : ℂ) * I)‖
          ≤ ((2 * Real.log (2 * (|t| + 2)) + C_left) + 2 * (1 + Real.log |u|)) *
              (4 * a ^ (-1 / 2 : ℝ) / (Δ * u ^ 2)) :=
            mul_le_mul hL' hM (norm_nonneg _)
              (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [abs_nonneg t]))) hC_left)
                (mul_nonneg (by norm_num) (by linarith [Real.log_nonneg hu_gt1.le])))
        _ = (4 * a ^ (-1 / 2 : ℝ) / Δ) *
              ((2 * Real.log (2 * (|t| + 2)) + C_left) * (1 / u ^ 2) + 2 * ((1 + Real.log |u|) / u ^ 2)) := by
            ring
  -- Bound `∫ u in (-H - t)..(H - t), maj u` by enlarging to `[-L_max, L_max]` with `L_max = max 1 (H + |t|)`!
  let L_max : ℝ := max 1 (H + |t|)
  have hL_ge1 : 1 ≤ L_max := le_max_left _ _
  have hlo_le : -L_max ≤ -H - t := by
    have : H + |t| ≤ L_max := le_max_right _ _
    linarith [le_abs_self t]
  have hhi_le : H - t ≤ L_max := by
    have : H + |t| ≤ L_max := le_max_right _ _
    linarith [neg_abs_le t]
  have hmaj_int (p q : ℝ) : IntervalIntegrable maj volume p q := by
    have hmeas : Measurable maj := by
      dsimp only [maj]
      refine Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const ?_
      have h1 : Measurable (fun u : ℝ => u ^ 2) := measurable_id.pow_const 2
      have h2 : Measurable (fun u : ℝ => (1 : ℝ) / u ^ 2) := measurable_const.div h1
      have h3 : Measurable (fun u : ℝ => (1 + Real.log |u|) / u ^ 2) :=
        (measurable_const.add (Real.measurable_log.comp continuous_abs.measurable)).div h1
      exact measurable_const.mul ((measurable_const.mul h2).add (measurable_const.mul h3))
    let B_loc : ℝ := max M_near ((4 * a ^ (-1 / 2 : ℝ) / Δ) *
      ((2 * Real.log (2 * (|t| + 2)) + C_left) + 2 * (1 + Real.log (max 1 (max |p| |q|)))))
    have hbound : ∀ u ∈ Set.uIcc p q, ‖maj u‖ ≤ B_loc := fun u hu => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hmaj_nn u)]
      dsimp [maj]
      split_ifs with h
      · exact le_max_left _ _
      · have hu1 : 1 < |u| := not_le.mp h
        have hu2 : 1 ≤ u ^ 2 := by rw [← sq_abs u]; nlinarith
        have hinv : 1 / u ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hu2
        have hu_le : |u| ≤ max 1 (max |p| |q|) := by
          rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (abs_le.mpr ⟨by linarith [neg_abs_le p, le_max_left |p| |q|],
              by linarith [le_abs_self q, le_max_right |p| |q|]⟩).trans (le_max_right _ _)
          · exact (abs_le.mpr ⟨by linarith [neg_abs_le q, le_max_right |p| |q|],
              by linarith [le_abs_self p, le_max_left |p| |q|]⟩).trans (le_max_right _ _)
        have hlog_le : Real.log |u| ≤ Real.log (max 1 (max |p| |q|)) :=
          Real.log_le_log (by linarith) hu_le
        have hterm2 : (1 + Real.log |u|) / u ^ 2 ≤ 1 + Real.log (max 1 (max |p| |q|)) := by
          calc (1 + Real.log |u|) / u ^ 2 ≤ 1 + Real.log |u| :=
                div_le_self (by linarith [Real.log_nonneg hu1.le]) hu2
            _ ≤ 1 + Real.log (max 1 (max |p| |q|)) := by linarith
        refine le_trans ?_ (le_max_right _ _)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hnn1 : 0 ≤ 2 * Real.log (2 * (|t| + 2)) + C_left := by
          exact add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [abs_nonneg t]))) hC_left
        have hterm1 : (2 * Real.log (2 * (|t| + 2)) + C_left) * (1 / u ^ 2) ≤
            2 * Real.log (2 * (|t| + 2)) + C_left := by nlinarith
        linarith
    exact (intervalIntegrable_const (c := B_loc)).mono_fun' hmeas.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_uIoc).mono fun u hu => hbound u (Set.uIoc_subset_uIcc hu))
  have hg_norm_le : ‖∫ u : ℝ in (-H - t)..(H - t), g u‖ ≤ ∫ u : ℝ in (-H - t)..(H - t), maj u :=
    intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall fun u _ => hpoint u) (hmaj_int _ _)
  have henlarge : (∫ u : ℝ in (-H - t)..(H - t), maj u) ≤ ∫ u : ℝ in (-L_max)..L_max, maj u := by
    have hA : (∫ u : ℝ in (-L_max)..L_max, maj u) =
        (∫ u : ℝ in (-L_max)..(-H - t), maj u) +
        (∫ u : ℝ in (-H - t)..(H - t), maj u) +
        (∫ u : ℝ in (H - t)..L_max, maj u) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hmaj_int _ _) (hmaj_int _ _),
        intervalIntegral.integral_add_adjacent_intervals (hmaj_int _ _) (hmaj_int _ _)]
    have hI1 : 0 ≤ ∫ u : ℝ in (-L_max)..(-H - t), maj u :=
      intervalIntegral.integral_nonneg hlo_le (fun u _ => hmaj_nn u)
    have hI3 : 0 ≤ ∫ u : ℝ in (H - t)..L_max, maj u :=
      intervalIntegral.integral_nonneg hhi_le (fun u _ => hmaj_nn u)
    linarith
  -- Split `[-L_max, L_max]` into `[-L_max, -1]`, `[-1, 1]`, `[1, L_max]`!
  have hsplit3 : (∫ u : ℝ in (-L_max)..L_max, maj u) =
      (∫ u : ℝ in (-L_max)..(-1 : ℝ), maj u) +
      (∫ u : ℝ in (-1 : ℝ)..1, maj u) +
      (∫ u : ℝ in (1 : ℝ)..L_max, maj u) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hmaj_int _ _) (hmaj_int _ _),
      intervalIntegral.integral_add_adjacent_intervals (hmaj_int _ _) (hmaj_int _ _)]
  have hmid : (∫ u : ℝ in (-1 : ℝ)..1, maj u) = 2 * M_near := by
    have heq : (∫ u : ℝ in (-1 : ℝ)..1, maj u) = ∫ _u : ℝ in (-1 : ℝ)..1, M_near := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hu
      dsimp [maj]; rw [ite_eq_left (abs_le.mpr hu)]
    rw [heq, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hpos_tail : (∫ u : ℝ in (1 : ℝ)..L_max, maj u) ≤
      (4 * a ^ (-1 / 2 : ℝ) / Δ) * ((2 * Real.log (2 * (|t| + 2)) + C_left) * 2 + 2 * 2) := by
    have hle_integrand : ∀ u ∈ Set.Ioc (1 : ℝ) L_max,
        maj u ≤ (4 * a ^ (-1 / 2 : ℝ) / Δ) *
          ((2 * Real.log (2 * (|t| + 2)) + C_left) * ((1 + Real.log u) / u ^ 2) +
            2 * ((1 + Real.log u) / u ^ 2)) := fun u hu => by
      have hu1 : 1 < u := hu.1
      have habs : |u| = u := abs_of_pos (by linarith)
      dsimp [maj]
      rw [ite_eq_right (by linarith)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [habs]
      have h1 : 1 / u ^ 2 ≤ (1 + Real.log u) / u ^ 2 :=
        div_le_div_of_nonneg_right (by linarith [Real.log_nonneg hu1.le]) (sq_nonneg u)
      have hnn : 0 ≤ 2 * Real.log (2 * (|t| + 2)) + C_left := by
        exact add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [abs_nonneg t]))) hC_left
      nlinarith
    have hcont_f : ContinuousOn (fun u : ℝ => (1 + Real.log u) / u ^ 2) (Set.uIcc 1 L_max) := by
      refine (continuousOn_const.add (Real.continuousOn_log.mono fun u hu => ?_)).div
        (continuousOn_pow 2) fun u hu => ?_
      · rw [Set.uIcc_of_le hL_ge1] at hu; exact (lt_of_lt_of_le zero_lt_one hu.1).ne'
      · rw [Set.uIcc_of_le hL_ge1] at hu; exact pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one hu.1).ne'
    let K_far : ℝ := (4 * a ^ (-1 / 2 : ℝ) / Δ) * ((2 * Real.log (2 * (|t| + 2)) + C_left) + 2)
    have hK_nn : 0 ≤ K_far := by
      dsimp [K_far]
      have h1 : 0 ≤ Real.log (2 * (|t| + 2)) := Real.log_nonneg (by linarith [abs_nonneg t])
      have h2 : 0 ≤ a ^ (-1 / 2 : ℝ) := Real.rpow_nonneg ha.le _
      positivity
    have hstep : (∫ u : ℝ in (1 : ℝ)..L_max, maj u) ≤
        ∫ u : ℝ in (1 : ℝ)..L_max, K_far * ((1 + Real.log u) / u ^ 2) := by
      refine intervalIntegral.integral_mono_ae_restrict hL_ge1 (hmaj_int _ _)
        (hcont_f.intervalIntegrable.const_mul K_far) ?_
      have hne1 : ∀ᵐ u : ℝ ∂volume, u ≠ (1 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne1] with u hu hne
      have h1 := hle_integrand u ⟨lt_of_le_of_ne hu.1 hne.symm, hu.2⟩
      dsimp [K_far]; linarith
    calc ∫ u : ℝ in (1 : ℝ)..L_max, maj u
        ≤ K_far * ∫ u : ℝ in (1 : ℝ)..L_max, (1 + Real.log u) / u ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]; exact hstep
      _ ≤ K_far * 2 := mul_le_mul_of_nonneg_left (integral_one_add_log_div_sq_le hL_ge1) hK_nn
      _ = (4 * a ^ (-1 / 2 : ℝ) / Δ) * ((2 * Real.log (2 * (|t| + 2)) + C_left) * 2 + 2 * 2) := by
          dsimp [K_far]; ring
  have hneg_tail : (∫ u : ℝ in (-L_max)..(-1 : ℝ), maj u) = ∫ u : ℝ in (1 : ℝ)..L_max, maj u := by
    have heven : ∀ u : ℝ, maj (-u) = maj u := fun u => by simp [maj]
    have h := intervalIntegral.integral_comp_neg (f := maj) (a := (1 : ℝ)) (b := L_max)
    simpa [heven] using h.symm
  have htotal : (∫ u : ℝ in (-L_max)..L_max, maj u) ≤
      2 * M_near + (16 * a ^ (-1 / 2 : ℝ) / Δ) * (2 * Real.log (2 * (|t| + 2)) + 2 + C_left) := by
    rw [hsplit3, hneg_tail, hmid]
    have h2 : 2 * ((4 * a ^ (-1 / 2 : ℝ) / Δ) * ((2 * Real.log (2 * (|t| + 2)) + C_left) * 2 + 2 * 2)) =
        (16 * a ^ (-1 / 2 : ℝ) / Δ) * (2 * Real.log (2 * (|t| + 2)) + 2 + C_left) := by ring
    linarith
  exact ((hg_norm_le.trans henlarge).trans htotal).trans_eq (by dsimp [M_near]; ring)

/-- Helper: integrability of `y ↦ (-logDeriv LFun (3 + y * I)) * mellinTrap a c Δ (2 + (y - t) * I)`. -/
private lemma smoothed_right_integrable {a c Δ : ℝ} (ha : 0 < a) (hΔ : 0 < Δ) (hac : a + Δ ≤ c) (t : ℝ) :
    Integrable (fun y : ℝ =>
      (-logDeriv LFun ((3 : ℂ) + (y : ℂ) * I)) * mellinTrap a c Δ ((3 : ℂ) + (y : ℂ) * I - 1 - (t : ℂ) * I)) := by
  have hc : 0 < c := by linarith
  let b : ℕ → ℂ := fun n => if n = 0 then 0 else (cCoeff n : ℂ) / (n : ℂ) ^ (1 + (t : ℂ) * I)
  have h2C : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
  have hAbs : Summable fun n : ℕ => ‖LSeries.term b ((2 : ℝ) : ℂ) n‖ := by
    simpa only [h2C] using smoothed_b_summable t
  have hInt_c := GoldbachSmoothing.integrable_LSeries_mul_kernel b hc hΔ (by norm_num : (0 : ℝ) < 2) hAbs
  have hInt_a := GoldbachSmoothing.integrable_LSeries_mul_kernel b ha hΔ (by norm_num : (0 : ℝ) < 2) hAbs
  simp only [h2C] at hInt_c hInt_a
  have hInt_diff := (hInt_c.sub hInt_a).comp_sub_right t
  refine hInt_diff.congr (Eventually.of_forall fun y => ?_)
  have hL : LSeries b ((2 : ℂ) + ((y - t : ℝ) : ℂ) * I) = -logDeriv LFun (3 + (y : ℂ) * I) := by
    simpa [sub_add_cancel] using smoothed_LSeries_eq_neg_logDeriv t (y - t)
  have hK_eq : ((3 : ℂ) + (y : ℂ) * I - 1 - (t : ℂ) * I) = (2 : ℂ) + ((y - t : ℝ) : ℂ) * I := by
    push_cast; ring
  dsimp only [Pi.sub_apply]
  rw [← mul_sub, hL, hK_eq,
    ← mellinTrap_eq_kernel_sub_of_pos_re ha hΔ hac (by simp : (0 : ℝ) < ((2 : ℂ) + ((y - t : ℝ) : ℂ) * I).re)]

/-- Helper: `Real.log (4 * (k₀ + n) + 2) / (k₀ + n) → 0` as `n → ∞` for `20 ≤ k₀`. -/
private lemma tendsto_log_div_nat_add_zero {k₀ : ℕ} (hk₀ : 20 ≤ k₀) :
    Tendsto (fun n : ℕ => Real.log (4 * ((k₀ + n : ℕ) : ℝ) + 2) / ((k₀ + n : ℕ) : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun n : ℕ => 6 / Real.sqrt ((k₀ + n : ℕ) : ℝ)) ?_ ?_
  · filter_upwards with n
    have hk20 : (20 : ℝ) ≤ ((k₀ + n : ℕ) : ℝ) := by
      have : 20 ≤ k₀ + n := le_trans hk₀ (Nat.le_add_right _ _)
      exact_mod_cast this
    have hpos : (0 : ℝ) < ((k₀ + n : ℕ) : ℝ) := by linarith
    have hnn : 0 ≤ Real.log (4 * ((k₀ + n : ℕ) : ℝ) + 2) := Real.log_nonneg (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn hpos.le)]
    have hsq : Real.log (4 * ((k₀ + n : ℕ) : ℝ) + 2) =
        2 * Real.log (Real.sqrt (4 * ((k₀ + n : ℕ) : ℝ) + 2)) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt (by linarith)]
    have h1 : Real.log (Real.sqrt (4 * ((k₀ + n : ℕ) : ℝ) + 2)) ≤ Real.sqrt (4 * ((k₀ + n : ℕ) : ℝ) + 2) := by
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < 4 * ((k₀ + n : ℕ) : ℝ) + 2))]
    have h2 : Real.sqrt (4 * ((k₀ + n : ℕ) : ℝ) + 2) ≤ 3 * Real.sqrt ((k₀ + n : ℕ) : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    calc Real.log (4 * ((k₀ + n : ℕ) : ℝ) + 2) / ((k₀ + n : ℕ) : ℝ)
        ≤ (6 * Real.sqrt ((k₀ + n : ℕ) : ℝ)) / ((k₀ + n : ℕ) : ℝ) := by gcongr; linarith
      _ = 6 / Real.sqrt ((k₀ + n : ℕ) : ℝ) := by
          have hs_ne : Real.sqrt ((k₀ + n : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          have hsq' : Real.sqrt ((k₀ + n : ℕ) : ℝ) * Real.sqrt ((k₀ + n : ℕ) : ℝ) = ((k₀ + n : ℕ) : ℝ) :=
            Real.mul_self_sqrt hpos.le
          field_simp [hs_ne]; linarith
  · have hk_top : Tendsto (fun n : ℕ => ((k₀ + n : ℕ) : ℝ)) atTop atTop := by
      simpa [Nat.cast_add] using tendsto_atTop_add_const_left atTop (k₀ : ℝ) tendsto_natCast_atTop_atTop
    have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt ((k₀ + n : ℕ) : ℝ)) atTop atTop :=
      (Filter.tendsto_atTop_atTop.mpr fun b => ⟨max 0 b ^ 2, fun x hx => by
        calc b ≤ max 0 b := le_max_right _ _
          _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left _ _)).symm
          _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx⟩).comp hk_top
    simpa [div_eq_mul_inv, Function.comp_def] using (tendsto_inv_atTop_zero.comp hsqrt_top).const_mul (6 : ℝ)

/-- Helper: finite-height contour-shift bound on `[-1/2, 3] × [-H, H]` for a good height `H ≥ k`. -/
private lemma explicit_formula_finite_rect_bound
    {C_main C₂ C_left C_hor a c Δ t T₀ H : ℝ} {k : ℕ} {Z_H : Finset ℂ}
    (hC_left : 0 ≤ C_left) (hC_hor : 0 ≤ C_hor)
    (ha : 0 < a) (hΔ : 0 < Δ) (hac : a + Δ ≤ c) (hT₀ : 2 ≤ T₀)
    (hk20_nat : 20 ≤ k) (hkt_nat : ⌈2 * |t|⌉₊ + 4 ≤ k) (hHk : (k : ℝ) ≤ H)
    (hmain_win : ∀ (t₀ T : ℝ), 2 ≤ T → ∀ S : Finset ℂ,
      (∀ ρ ∈ S, Lambda ρ = 0) → (∀ ρ ∈ S, |ρ.im - t₀| ≤ T) →
      (∑ ρ ∈ S, (analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t₀) ^ 2)) ≤
        (2 / 3.05) * Real.log (|t₀| + T + 102) * Real.log (4 * (T + 100) + 2) +
          C_main * Real.log (|t₀| + T + 30004))
    (htail_win : ∀ (t₀ T : ℝ), 2 ≤ T → ∀ S : Finset ℂ,
      (∀ ρ ∈ S, Lambda ρ = 0) → (∀ ρ ∈ S, T < |ρ.im - t₀|) →
      (∑ ρ ∈ S, (analyticOrderNatAt Lambda ρ : ℝ) / (ρ.im - t₀) ^ 2) ≤
        C₂ * Real.log (|t₀| + T + 4) / T)
    (hL_left : ∀ y : ℝ, ‖logDeriv LFun ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 2 * Real.log (|y| + 2) + C_left)
    (hZ_iff : ∀ z ∈ Set.Icc (-1 / 2 : ℝ) 3 ×ℂ Set.Icc (-H) H, LFun z = 0 ↔ z ∈ insert (0 : ℂ) Z_H)
    (hZ_prop : ∀ ρ ∈ Z_H, Lambda ρ = 0 ∧ ρ.re = 1 / 2 ∧ |ρ.im| < H)
    (hHor_bd : ∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 3,
      ‖logDeriv LFun ((σ : ℂ) + (H : ℂ) * I)‖ ≤ C_hor * (k : ℝ) * Real.log (4 * (k : ℝ) + 2) ∧
      ‖logDeriv LFun ((σ : ℂ) + ((-H : ℝ) : ℂ) * I)‖ ≤ C_hor * (k : ℝ) * Real.log (4 * (k : ℝ) + 2)) :
    let K : ℂ → ℂ := fun z => mellinTrap a c Δ (z - 1 - (t : ℂ) * I)
    let f : ℂ → ℂ := fun z => (-logDeriv LFun z) * K z
    let M_pow : ℝ := max (max (a ^ (-1 / 2 : ℝ)) ((c + Δ) ^ (-1 / 2 : ℝ))) (max (a ^ (3 : ℝ)) ((c + Δ) ^ (3 : ℝ)))
    let C_edge_hor : ℝ := (1 / (2 * Real.pi)) * 2 * (7 / 2) * C_hor * (16 * M_pow / Δ)
    ‖(1 / (2 * Real.pi)) • ∫ y : ℝ in (-H)..H, f ((3 : ℂ) + (y : ℂ) * I)‖ ≤
      ((c ^ (-1 / 2 : ℝ) + a ^ (-1 / 2 : ℝ)) *
          ((2 / 3.05) * Real.log (|t| + T₀ + 102) * Real.log (4 * (T₀ + 100) + 2) +
            C_main * Real.log (|t| + T₀ + 30004)) +
        (4 * Real.sqrt (c + Δ) / Δ) * (C₂ * Real.log (|t| + T₀ + 4) / T₀) +
        (c + Δ - a) * max (a ^ (-2 : ℝ)) ((c + Δ) ^ (-2 : ℝ)) +
        (1 / (2 * Real.pi)) *
          (2 * (2 * Real.log (|t| + 3) + C_left) * ((c + Δ - a) * a ^ (-5 / 2 : ℝ)) +
            (16 * a ^ (-1 / 2 : ℝ) / Δ) * (2 * Real.log (2 * (|t| + 2)) + 2 + C_left))) +
      C_edge_hor * Real.log (4 * (k : ℝ) + 2) / (k : ℝ) := by
  intro K f M_pow C_edge_hor
  have hK_diff : Differentiable ℂ K := fun z =>
    (mellinTrap_differentiable ha hΔ hac (z - 1 - (t : ℂ) * I)).comp z
      ((differentiableAt_id.sub (differentiableAt_const _)).sub (differentiableAt_const _))
  have hK_an : AnalyticOnNhd ℂ K Set.univ := fun z _ => hK_diff.analyticAt z
  have hF_an : AnalyticOnNhd ℂ LFun Set.univ := fun z _ => LFun_differentiable.analyticAt z
  have hLFun_ne_top (w : ℂ) : analyticOrderAt LFun w ≠ ⊤ := by
    intro htop
    have h0 : LFun 2 = 0 :=
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hF_an
        isPreconnected_univ (Set.mem_univ w) (analyticOrderAt_eq_top.mp htop) (Set.mem_univ 2)
    exact LFun_ne_zero_of_one_le_re (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re) h0
  let kR : ℝ := (k : ℝ)
  have hk20 : 20 ≤ kR := by dsimp [kR]; exact_mod_cast hk20_nat
  have hk_t : 2 * |t| + 4 ≤ kR := by
    have h2 : 2 * |t| ≤ (⌈2 * |t|⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ((⌈2 * |t|⌉₊ + 4 : ℕ) : ℝ) ≤ kR := by dsimp [kR]; exact_mod_cast hkt_nat
    push_cast at h3; linarith only [h2, h3]
  have hH_ge : kR ≤ H := hHk
  have hH_pos : 0 < H := by linarith only [hk20, hH_ge]
  have hrect := Goldbach.rectBoundaryIntegral_neg_logDeriv_add_pole_mul
    (a := -1 / 2) (b := 3) (c := -H) (d := H) LFun K (insert 0 Z_H) 0
    (by norm_num) (by norm_num) (by linarith only [hH_pos]) hH_pos
    (fun z _ => hF_an z (Set.mem_univ z)) (fun z _ => hK_an z (Set.mem_univ z))
    hZ_iff
    (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hρ
      · exact ⟨by norm_num, by norm_num, by simp; linarith only [hH_pos], by simp; linarith only [hH_pos]⟩
      · obtain ⟨_, hre, him⟩ := hZ_prop p hρ
        have habs := abs_lt.mp him
        exact ⟨by linarith only [hre], by linarith only [hre], habs.1, habs.2⟩)
    (fun p _ => hLFun_ne_top p)
    (LFun_ne_zero_of_one_le_re (by norm_num : (1 : ℝ) ≤ (1 : ℂ).re))
  simp only [zero_div, add_zero, zero_mul, zero_sub] at hrect
  have hright_eq := Goldbach.right_vertical_integral_of_rect hrect
  have h0_not : (0 : ℂ) ∉ Z_H := fun h0 => by
    have := (hZ_prop 0 h0).2.1; simp at this
  have hsum_split : (∑ p ∈ insert (0 : ℂ) Z_H, (analyticOrderNatAt LFun p : ℂ) * K p) =
      K 0 + ∑ ρ ∈ Z_H, (analyticOrderNatAt Lambda ρ : ℂ) * K ρ := by
    rw [Finset.sum_insert h0_not, analyticOrderNatAt_LFun_zero, Nat.cast_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun ρ hρ => by
      rw [analyticOrderNatAt_LFun_eq_Lambda (hZ_prop ρ hρ).1]
  have hzeros_bd : ‖∑ ρ ∈ Z_H, (analyticOrderNatAt Lambda ρ : ℂ) * K ρ‖ ≤
      (c ^ (-1 / 2 : ℝ) + a ^ (-1 / 2 : ℝ)) *
        ((2 / 3.05) * Real.log (|t| + T₀ + 102) * Real.log (4 * (T₀ + 100) + 2) +
          C_main * Real.log (|t| + T₀ + 30004)) +
      (4 * Real.sqrt (c + Δ) / Δ) * (C₂ * Real.log (|t| + T₀ + 4) / T₀) := by
    let S_win := Z_H.filter (fun ρ => |ρ.im - t| ≤ T₀)
    let S_tail := Z_H.filter (fun ρ => ¬ |ρ.im - t| ≤ T₀)
    have hsp : (∑ ρ ∈ Z_H, (analyticOrderNatAt Lambda ρ : ℂ) * K ρ) =
        (∑ ρ ∈ S_win, (analyticOrderNatAt Lambda ρ : ℂ) * K ρ) +
        (∑ ρ ∈ S_tail, (analyticOrderNatAt Lambda ρ : ℂ) * K ρ) := by
      simpa [S_win, S_tail] using (Finset.sum_filter_add_sum_filter_not Z_H (fun ρ : ℂ => |ρ.im - t| ≤ T₀)
        (fun ρ => (analyticOrderNatAt Lambda ρ : ℂ) * K ρ)).symm
    have hwin_bd : ‖∑ ρ ∈ S_win, (analyticOrderNatAt Lambda ρ : ℂ) * K ρ‖ ≤
        (c ^ (-1 / 2 : ℝ) + a ^ (-1 / 2 : ℝ)) *
          ((2 / 3.05) * Real.log (|t| + T₀ + 102) * Real.log (4 * (T₀ + 100) + 2) +
            C_main * Real.log (|t| + T₀ + 30004)) := by
      calc ‖∑ ρ ∈ S_win, (analyticOrderNatAt Lambda ρ : ℂ) * K ρ‖
          ≤ ∑ ρ ∈ S_win, ‖(analyticOrderNatAt Lambda ρ : ℂ) * K ρ‖ := norm_sum_le _ _
        _ ≤ ∑ ρ ∈ S_win, (c ^ (-1 / 2 : ℝ) + a ^ (-1 / 2 : ℝ)) *
              ((analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2)) := by
            refine Finset.sum_le_sum fun ρ hρ => ?_
            have hre := (hZ_prop ρ (Finset.mem_filter.mp hρ).1).2.1
            have harg : ρ - 1 - (t : ℂ) * I = (-1 / 2 : ℂ) + ((ρ.im - t : ℝ) : ℂ) * I := by
              apply Complex.ext <;> simp [hre]; norm_num
            rw [norm_mul, Complex.norm_natCast]
            have hKbd : ‖K ρ‖ ≤ (c ^ (-1 / 2 : ℝ) + a ^ (-1 / 2 : ℝ)) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2) := by
              dsimp [K]; rw [harg]; exact norm_mellinTrap_neg_half_sharp ha hΔ hac (ρ.im - t)
            calc (analyticOrderNatAt Lambda ρ : ℝ) * ‖K ρ‖
                ≤ (analyticOrderNatAt Lambda ρ : ℝ) *
                    ((c ^ (-1 / 2 : ℝ) + a ^ (-1 / 2 : ℝ)) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2)) :=
                  mul_le_mul_of_nonneg_left hKbd (Nat.cast_nonneg _)
              _ = (c ^ (-1 / 2 : ℝ) + a ^ (-1 / 2 : ℝ)) *
                    ((analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2)) := by ring
        _ = (c ^ (-1 / 2 : ℝ) + a ^ (-1 / 2 : ℝ)) *
              ∑ ρ ∈ S_win, (analyticOrderNatAt Lambda ρ : ℝ) / Real.sqrt (1 / 4 + (ρ.im - t) ^ 2) := by
            rw [← Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left
              (hmain_win t T₀ hT₀ S_win
                (fun ρ hρ => (hZ_prop ρ (Finset.mem_filter.mp hρ).1).1)
                (fun ρ hρ => (Finset.mem_filter.mp hρ).2))
              (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg ha.le _))
    have htail_bd : ‖∑ ρ ∈ S_tail, (analyticOrderNatAt Lambda ρ : ℂ) * K ρ‖ ≤
        (4 * Real.sqrt (c + Δ) / Δ) * (C₂ * Real.log (|t| + T₀ + 4) / T₀) := by
      calc ‖∑ ρ ∈ S_tail, (analyticOrderNatAt Lambda ρ : ℂ) * K ρ‖
          ≤ ∑ ρ ∈ S_tail, ‖(analyticOrderNatAt Lambda ρ : ℂ) * K ρ‖ := norm_sum_le _ _
        _ ≤ ∑ ρ ∈ S_tail, (4 * Real.sqrt (c + Δ) / Δ) *
              ((analyticOrderNatAt Lambda ρ : ℝ) / (ρ.im - t) ^ 2) := by
            refine Finset.sum_le_sum fun ρ hρ => ?_
            have hre := (hZ_prop ρ (Finset.mem_filter.mp hρ).1).2.1
            have hgt : T₀ < |ρ.im - t| := not_le.mp (Finset.mem_filter.mp hρ).2
            have hne : ρ.im - t ≠ 0 := fun h => by rw [h, abs_zero] at hgt; linarith
            have harg : ρ - 1 - (t : ℂ) * I = (-1 / 2 : ℂ) + ((ρ.im - t : ℝ) : ℂ) * I := by
              apply Complex.ext <;> simp [hre]; norm_num
            rw [norm_mul, Complex.norm_natCast]
            have hKbd : ‖K ρ‖ ≤ 4 * Real.sqrt (c + Δ) / (Δ * (ρ.im - t) ^ 2) := by
              dsimp [K]; rw [harg]
              have hb := norm_mellinTrap_closed_bound ha hΔ hac
                (w := (-1 / 2 : ℂ) + ((ρ.im - t : ℝ) : ℂ) * I) (by simpa using hne)
              have hre1 : ((-1 / 2 : ℂ) + ((ρ.im - t : ℝ) : ℂ) * I).re + 1 = 1 / 2 := by simp; norm_num
              have him1 : ((-1 / 2 : ℂ) + ((ρ.im - t : ℝ) : ℂ) * I).im = ρ.im - t := by simp
              rw [hre1, him1] at hb
              have hmax : max (a ^ (1 / 2 : ℝ)) ((c + Δ) ^ (1 / 2 : ℝ)) = Real.sqrt (c + Δ) := by
                rw [max_eq_right (Real.rpow_le_rpow ha.le (by linarith) (by norm_num)), Real.sqrt_eq_rpow]
              rwa [hmax] at hb
            calc (analyticOrderNatAt Lambda ρ : ℝ) * ‖K ρ‖
                ≤ (analyticOrderNatAt Lambda ρ : ℝ) * (4 * Real.sqrt (c + Δ) / (Δ * (ρ.im - t) ^ 2)) :=
                  mul_le_mul_of_nonneg_left hKbd (Nat.cast_nonneg _)
              _ = (4 * Real.sqrt (c + Δ) / Δ) * ((analyticOrderNatAt Lambda ρ : ℝ) / (ρ.im - t) ^ 2) := by
                  field_simp [hΔ.ne', hne]
        _ = (4 * Real.sqrt (c + Δ) / Δ) * ∑ ρ ∈ S_tail, (analyticOrderNatAt Lambda ρ : ℝ) / (ρ.im - t) ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left
              (htail_win t T₀ hT₀ S_tail
                (fun ρ hρ => (hZ_prop ρ (Finset.mem_filter.mp hρ).1).1)
                (fun ρ hρ => not_le.mp (Finset.mem_filter.mp hρ).2))
              (by positivity)
    rw [hsp]
    exact (norm_add_le _ _).trans (add_le_add hwin_bd htail_bd)
  have hK0_bd : ‖K 0‖ ≤ (c + Δ - a) * max (a ^ (-2 : ℝ)) ((c + Δ) ^ (-2 : ℝ)) := by
    have h := norm_mellinTrap_integral_bound ha hΔ hac (0 - 1 - (t : ℂ) * I)
    have hre : (0 - 1 - (t : ℂ) * I).re - 1 = -2 := by simp; norm_num
    rwa [hre] at h
  have hhor_edge (y : ℝ) (hy : y = H ∨ y = -H) :
      ‖∫ x : ℝ in (-1 / 2 : ℝ)..3, f ((x : ℂ) + (y : ℂ) * I)‖ ≤
        (7 / 2) * (C_hor * kR * Real.log (4 * kR + 2)) * (16 * M_pow / (Δ * kR ^ 2)) := by
    have hbd : ∀ x ∈ Set.uIoc (-1 / 2 : ℝ) 3,
        ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ (C_hor * kR * Real.log (4 * kR + 2)) * (16 * M_pow / (Δ * kR ^ 2)) := by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num)] at hx
      have hσ : x ∈ Set.Icc (-1 / 2 : ℝ) 3 := ⟨hx.1.le, hx.2⟩
      have hL_bd : ‖logDeriv LFun ((x : ℂ) + (y : ℂ) * I)‖ ≤ C_hor * kR * Real.log (4 * kR + 2) := by
        rcases hy with rfl | rfl
        · exact (hHor_bd x hσ).1
        · exact (hHor_bd x hσ).2
      have him_ge : kR / 2 ≤ |y - t| := by
        have hy_abs : |y| = H := by rcases hy with rfl | rfl <;> simp [abs_of_pos hH_pos]
        have htri : |y| - |t| ≤ |y - t| := abs_sub_abs_le_abs_sub y t
        linarith only [hy_abs, htri, hH_ge, hk_t]
      have him_ne : y - t ≠ 0 := fun h => by rw [h, abs_zero] at him_ge; linarith only [him_ge, hk20]
      have hK_bd : ‖K ((x : ℂ) + (y : ℂ) * I)‖ ≤ 16 * M_pow / (Δ * kR ^ 2) := by
        dsimp [K]
        let w : ℂ := (x : ℂ) + (y : ℂ) * I - 1 - (t : ℂ) * I
        have hw_re : w.re + 1 = x := by simp [w]
        have hw_im : w.im = y - t := by simp [w]
        have hb := norm_mellinTrap_closed_bound ha hΔ hac (w := w) (by rw [hw_im]; exact him_ne)
        rw [hw_re, hw_im] at hb
        have hpow_le : max (a ^ x) ((c + Δ) ^ x) ≤ M_pow := by
          have h1 (r : ℝ) (hr : 0 < r) : r ^ x ≤ max (r ^ (-1 / 2 : ℝ)) (r ^ (3 : ℝ)) := by
            by_cases hr1 : r ≤ 1
            · exact (Real.rpow_le_rpow_of_exponent_ge hr hr1 hσ.1).trans (le_max_left _ _)
            · push Not at hr1
              exact (Real.rpow_le_rpow_of_exponent_le hr1.le hσ.2).trans (le_max_right _ _)
          have ha_le := h1 a ha
          have hd_le := h1 (c + Δ) (by linarith)
          dsimp [M_pow]
          exact max_le (ha_le.trans (max_le ((le_max_left _ _).trans (le_max_left _ _))
            ((le_max_left _ _).trans (le_max_right _ _))))
            (hd_le.trans (max_le ((le_max_right _ _).trans (le_max_left _ _))
              ((le_max_right _ _).trans (le_max_right _ _))))
        have hsq_ge : kR ^ 2 / 4 ≤ (y - t) ^ 2 := by
          rw [← sq_abs (y - t)]; nlinarith only [him_ge, hk20]
        calc ‖mellinTrap a c Δ w‖
            ≤ 4 * max (a ^ x) ((c + Δ) ^ x) / (Δ * (y - t) ^ 2) := hb
          _ ≤ 4 * M_pow / (Δ * (kR ^ 2 / 4)) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
                (by positivity) (mul_le_mul_of_nonneg_left hsq_ge hΔ.le)
          _ = 16 * M_pow / (Δ * kR ^ 2) := by ring
      dsimp [f]; rw [norm_mul, norm_neg]
      have hL_nn : 0 ≤ C_hor * kR * Real.log (4 * kR + 2) :=
        mul_nonneg (mul_nonneg hC_hor (by linarith only [hk20])) (Real.log_nonneg (by linarith only [hk20]))
      exact mul_le_mul hL_bd hK_bd (norm_nonneg _) hL_nn
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hlen : |(3 : ℝ) - (-1 / 2)| = 7 / 2 := by norm_num
    rw [hlen] at hi
    exact hi.trans_eq (by ring)
  have hleft_bd : ‖∫ y : ℝ in (-H)..H, f ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ ≤
      2 * (2 * Real.log (|t| + 3) + C_left) * ((c + Δ - a) * a ^ (-5 / 2 : ℝ)) +
      (16 * a ^ (-1 / 2 : ℝ) / Δ) * (2 * Real.log (2 * (|t| + 2)) + 2 + C_left) := by
    have heq : (∫ y : ℝ in (-H)..H, f ((-1 / 2 : ℂ) + (y : ℂ) * I)) =
        ∫ y : ℝ in (-H)..H, (-logDeriv LFun ((-1 / 2 : ℂ) + (y : ℂ) * I)) *
          mellinTrap a c Δ ((-3 / 2 : ℂ) + ((y - t : ℝ) : ℂ) * I) := by
      refine intervalIntegral.integral_congr fun y _ => ?_
      dsimp [f, K]; congr 2; push_cast; ring
    rw [heq]
    exact left_vertical_integral_bound ha hΔ hac hH_pos.le hC_left hL_left
  have hpi_pos : 0 < 1 / (2 * Real.pi) := div_pos one_pos (mul_pos two_pos Real.pi_pos)
  have h3C : ((3 : ℝ) : ℂ) = (3 : ℂ) := by norm_num
  have hmhalfC : ((-1 / 2 : ℝ) : ℂ) = (-1 / 2 : ℂ) := by push_cast; ring
  simp only [h3C, hmhalfC] at hright_eq
  have hright_eq' : (∫ y : ℝ in (-H)..H, f ((3 : ℂ) + (y : ℂ) * I)) =
      (∫ y : ℝ in (-H)..H, f ((-1 / 2 : ℂ) + (y : ℂ) * I)) +
        2 * (Real.pi : ℂ) * (-∑ p ∈ insert (0 : ℂ) Z_H, (analyticOrderNatAt LFun p : ℂ) * K p) +
        I * ((∫ x : ℝ in (-1 / 2 : ℝ)..3, f ((x : ℂ) + ((-H : ℝ) : ℂ) * I)) -
          ∫ x : ℝ in (-1 / 2 : ℝ)..3, f ((x : ℂ) + (H : ℂ) * I)) := hright_eq
  rw [hright_eq', norm_smul, Real.norm_eq_abs, abs_of_pos hpi_pos]
  have htri1 :
      ‖(∫ y : ℝ in (-H)..H, f ((-1 / 2 : ℂ) + (y : ℂ) * I)) +
          2 * (Real.pi : ℂ) * (-∑ p ∈ insert (0 : ℂ) Z_H, (analyticOrderNatAt LFun p : ℂ) * K p) +
          I * ((∫ x : ℝ in (-1 / 2 : ℝ)..3, f ((x : ℂ) + ((-H : ℝ) : ℂ) * I)) -
            ∫ x : ℝ in (-1 / 2 : ℝ)..3, f ((x : ℂ) + (H : ℂ) * I))‖ ≤
      ‖∫ y : ℝ in (-H)..H, f ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ +
        (2 * Real.pi) * (‖K 0‖ + ‖∑ ρ ∈ Z_H, (analyticOrderNatAt Lambda ρ : ℂ) * K ρ‖) +
        (‖∫ x : ℝ in (-1 / 2 : ℝ)..3, f ((x : ℂ) + ((-H : ℝ) : ℂ) * I)‖ +
          ‖∫ x : ℝ in (-1 / 2 : ℝ)..3, f ((x : ℂ) + (H : ℂ) * I)‖) := by
    have h1 := norm_add_le
      ((∫ y : ℝ in (-H)..H, f ((-1 / 2 : ℂ) + (y : ℂ) * I)) +
        2 * (Real.pi : ℂ) * (-∑ p ∈ insert (0 : ℂ) Z_H, (analyticOrderNatAt LFun p : ℂ) * K p))
      (I * ((∫ x : ℝ in (-1 / 2 : ℝ)..3, f ((x : ℂ) + ((-H : ℝ) : ℂ) * I)) -
        ∫ x : ℝ in (-1 / 2 : ℝ)..3, f ((x : ℂ) + (H : ℂ) * I)))
    have h2 := norm_add_le (∫ y : ℝ in (-H)..H, f ((-1 / 2 : ℂ) + (y : ℂ) * I))
      (2 * (Real.pi : ℂ) * (-∑ p ∈ insert (0 : ℂ) Z_H, (analyticOrderNatAt LFun p : ℂ) * K p))
    have h3 : ‖2 * (Real.pi : ℂ) * (-∑ p ∈ insert (0 : ℂ) Z_H, (analyticOrderNatAt LFun p : ℂ) * K p)‖ ≤
        (2 * Real.pi) * (‖K 0‖ + ‖∑ ρ ∈ Z_H, (analyticOrderNatAt Lambda ρ : ℂ) * K ρ‖) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, hsum_split]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    have h4 : ‖I * ((∫ x : ℝ in (-1 / 2 : ℝ)..3, f ((x : ℂ) + ((-H : ℝ) : ℂ) * I)) -
          ∫ x : ℝ in (-1 / 2 : ℝ)..3, f ((x : ℂ) + (H : ℂ) * I))‖ ≤
        ‖∫ x : ℝ in (-1 / 2 : ℝ)..3, f ((x : ℂ) + ((-H : ℝ) : ℂ) * I)‖ +
        ‖∫ x : ℝ in (-1 / 2 : ℝ)..3, f ((x : ℂ) + (H : ℂ) * I)‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]; exact norm_sub_le _ _
    linarith only [h1, h2, h3, h4]
  have hhor_sum :
      (1 / (2 * Real.pi)) *
        (‖∫ x : ℝ in (-1 / 2 : ℝ)..3, f ((x : ℂ) + ((-H : ℝ) : ℂ) * I)‖ +
          ‖∫ x : ℝ in (-1 / 2 : ℝ)..3, f ((x : ℂ) + (H : ℂ) * I)‖) ≤
      C_edge_hor * Real.log (4 * kR + 2) / kR := by
    have h1 := hhor_edge (-H) (Or.inr rfl)
    have h2 := hhor_edge H (Or.inl rfl)
    have hpos_k : kR ≠ 0 := by linarith only [hk20]
    calc (1 / (2 * Real.pi)) *
            (‖∫ x : ℝ in (-1 / 2 : ℝ)..3, f ((x : ℂ) + ((-H : ℝ) : ℂ) * I)‖ +
              ‖∫ x : ℝ in (-1 / 2 : ℝ)..3, f ((x : ℂ) + (H : ℂ) * I)‖)
        ≤ (1 / (2 * Real.pi)) *
            (2 * ((7 / 2) * (C_hor * kR * Real.log (4 * kR + 2)) * (16 * M_pow / (Δ * kR ^ 2)))) := by
          gcongr; linarith only [h1, h2]
      _ = C_edge_hor * Real.log (4 * kR + 2) / kR := by
          dsimp [C_edge_hor]; field_simp [hpos_k, hΔ.ne', Real.pi_pos.ne']
  have hpi_cancel : (1 / (2 * Real.pi)) * ((2 * Real.pi) *
      (‖K 0‖ + ‖∑ ρ ∈ Z_H, (analyticOrderNatAt Lambda ρ : ℂ) * K ρ‖)) =
      ‖K 0‖ + ‖∑ ρ ∈ Z_H, (analyticOrderNatAt Lambda ρ : ℂ) * K ρ‖ := by
    field_simp [Real.pi_pos.ne']
  calc (1 / (2 * Real.pi)) * ‖_‖
      ≤ (1 / (2 * Real.pi)) * ‖∫ y : ℝ in (-H)..H, f ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ +
          (‖K 0‖ + ‖∑ ρ ∈ Z_H, (analyticOrderNatAt Lambda ρ : ℂ) * K ρ‖) +
          (1 / (2 * Real.pi)) *
            (‖∫ x : ℝ in (-1 / 2 : ℝ)..3, f ((x : ℂ) + ((-H : ℝ) : ℂ) * I)‖ +
              ‖∫ x : ℝ in (-1 / 2 : ℝ)..3, f ((x : ℂ) + (H : ℂ) * I)‖) := by
        have := mul_le_mul_of_nonneg_left htri1 hpi_pos.le
        linarith only [this, hpi_cancel]
    _ ≤ _ := by
        have hleft' := mul_le_mul_of_nonneg_left hleft_bd hpi_pos.le
        linarith only [hleft', hK0_bd, hzeros_bd, hhor_sum]

/-- **Explicit formula bound** for the smoothed `cCoeff` sum by shifting the contour from `Re(s) = 3`
to `Re(s) = -1/2`. -/
theorem explicit_formula_smoothed_bound :
    ∃ (C_main C₂ C_left : ℝ), 0 ≤ C_main ∧ 0 ≤ C₂ ∧ 0 ≤ C_left ∧
      ∀ {a c Δ t T₀ : ℝ}, 0 < a → 0 < Δ → a + Δ ≤ c → 2 ≤ T₀ →
        ‖∑' n : ℕ, (if n = 0 then (0 : ℂ) else (cCoeff n : ℂ) / (n : ℂ) ^ (1 + (t : ℂ) * I)) *
            trapWeight a c Δ n‖ ≤
          (c ^ (-1 / 2 : ℝ) + a ^ (-1 / 2 : ℝ)) *
            ((2 / 3.05) * Real.log (|t| + T₀ + 102) * Real.log (4 * (T₀ + 100) + 2) +
              C_main * Real.log (|t| + T₀ + 30004)) +
          (4 * Real.sqrt (c + Δ) / Δ) * (C₂ * Real.log (|t| + T₀ + 4) / T₀) +
          (c + Δ - a) * max (a ^ (-2 : ℝ)) ((c + Δ) ^ (-2 : ℝ)) +
          (1 / (2 * Real.pi)) *
            (2 * (2 * Real.log (|t| + 3) + C_left) * ((c + Δ - a) * a ^ (-5 / 2 : ℝ)) +
              (16 * a ^ (-1 / 2 : ℝ) / Δ) * (2 * Real.log (2 * (|t| + 2)) + 2 + C_left)) := by
  obtain ⟨C_main, hC_main, hmain_win⟩ := zero_sum_main_window
  obtain ⟨C₂, hC₂, htail_win⟩ := zero_sum_tail
  obtain ⟨C_left, hC_left, hL_left⟩ := logDeriv_LFun_neg_half_norm_le
  obtain ⟨C_hor, hC_hor, hgood⟩ := exists_good_contour_height
  refine ⟨C_main, C₂, C_left, hC_main, hC₂, hC_left, fun {a c Δ t T₀} ha hΔ hac hT₀ => ?_⟩
  rw [smoothed_sum_eq_vertical ha hΔ hac t]
  let K : ℂ → ℂ := fun z => mellinTrap a c Δ (z - 1 - (t : ℂ) * I)
  let f : ℂ → ℂ := fun z => (-logDeriv LFun z) * K z
  have hright_int : Integrable (fun y : ℝ => f ((3 : ℂ) + (y : ℂ) * I)) :=
    smoothed_right_integrable ha hΔ hac t
  let RHS_bound : ℝ :=
    (c ^ (-1 / 2 : ℝ) + a ^ (-1 / 2 : ℝ)) *
      ((2 / 3.05) * Real.log (|t| + T₀ + 102) * Real.log (4 * (T₀ + 100) + 2) +
        C_main * Real.log (|t| + T₀ + 30004)) +
    (4 * Real.sqrt (c + Δ) / Δ) * (C₂ * Real.log (|t| + T₀ + 4) / T₀) +
    (c + Δ - a) * max (a ^ (-2 : ℝ)) ((c + Δ) ^ (-2 : ℝ)) +
    (1 / (2 * Real.pi)) *
      (2 * (2 * Real.log (|t| + 3) + C_left) * ((c + Δ - a) * a ^ (-5 / 2 : ℝ)) +
        (16 * a ^ (-1 / 2 : ℝ) / Δ) * (2 * Real.log (2 * (|t| + 2)) + 2 + C_left))
  let k₀ : ℕ := max 20 (⌈2 * |t|⌉₊ + 4)
  choose H hHk _hHk1 hZ_ex hHor_bd using fun n : ℕ => hgood (k₀ + n) (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
  have hH_top : Tendsto H atTop atTop := by
    have hk_top : Tendsto (fun n : ℕ => ((k₀ + n : ℕ) : ℝ)) atTop atTop := by
      simpa [Nat.cast_add] using tendsto_atTop_add_const_left atTop (k₀ : ℝ) tendsto_natCast_atTop_atTop
    exact tendsto_atTop_mono hHk hk_top
  have hH_bot : Tendsto (fun n : ℕ => -H n) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hH_top
  let M_pow : ℝ := max (max (a ^ (-1 / 2 : ℝ)) ((c + Δ) ^ (-1 / 2 : ℝ))) (max (a ^ (3 : ℝ)) ((c + Δ) ^ (3 : ℝ)))
  let C_edge_hor : ℝ := (1 / (2 * Real.pi)) * 2 * (7 / 2) * C_hor * (16 * M_pow / Δ)
  have hfinite_bd (n : ℕ) :
      ‖(1 / (2 * Real.pi)) • ∫ y : ℝ in (-H n)..(H n), f ((3 : ℂ) + (y : ℂ) * I)‖ ≤
        RHS_bound + C_edge_hor * Real.log (4 * ((k₀ + n : ℕ) : ℝ) + 2) / ((k₀ + n : ℕ) : ℝ) := by
    obtain ⟨Z_H, hZ_iff, hZ_prop⟩ := hZ_ex n
    exact explicit_formula_finite_rect_bound hC_left hC_hor ha hΔ hac hT₀
      (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
      (le_trans (le_max_right _ _) (Nat.le_add_right _ _))
      (hHk n) hmain_win htail_win hL_left hZ_iff hZ_prop (hHor_bd n)
  -- Take `n → ∞`: LHS tends to `‖(1/(2π)) • ∫ y, f (3 + y * I)‖` and RHS tends to `RHS_bound`!
  have hlhs_tendsto : Tendsto
      (fun n : ℕ => ‖(1 / (2 * Real.pi)) • ∫ y : ℝ in (-H n)..(H n), f ((3 : ℂ) + (y : ℂ) * I)‖)
      atTop (𝓝 ‖(1 / (2 * Real.pi)) • ∫ y : ℝ, f ((3 : ℂ) + (y : ℂ) * I)‖) := by
    have hi := intervalIntegral_tendsto_integral hright_int hH_bot hH_top
    exact (hi.const_smul (1 / (2 * Real.pi))).norm
  have hrhs_tendsto : Tendsto
      (fun n : ℕ => RHS_bound + C_edge_hor * Real.log (4 * ((k₀ + n : ℕ) : ℝ) + 2) / ((k₀ + n : ℕ) : ℝ))
      atTop (𝓝 RHS_bound) := by
    have hlog_div := tendsto_log_div_nat_add_zero (le_max_left 20 (⌈2 * |t|⌉₊ + 4))
    have hmul := hlog_div.const_mul C_edge_hor
    rw [mul_zero] at hmul
    have hadd := (tendsto_const_nhds (x := RHS_bound)).add hmul
    rw [add_zero] at hadd
    refine hadd.congr fun n => ?_
    rw [← mul_div_assoc]
  have hfinal := le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto (Eventually.of_forall hfinite_bd)
  have heq_int : (∫ y : ℝ, f ((3 : ℂ) + (y : ℂ) * I)) =
      ∫ y : ℝ, (-logDeriv LFun (3 + (y : ℂ) * I)) * mellinTrap a c Δ (2 + ((y - t : ℝ) : ℂ) * I) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp [f, K]; congr 2; push_cast; ring
  rw [heq_int] at hfinal
  exact hfinal

/-! ## Section 4: Ramp/prime-power comparison and final proof of `AlpogeResearchTraceLogTail` -/

/-- Real part of `(cCoeff n : ℂ) / (n : ℂ) ^ (1 + t * I)` equals `cCoeff n * cos(t * log n) / n`. -/
private lemma re_cCoeff_div_cpow {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ((cCoeff n : ℂ) / (n : ℂ) ^ (1 + (t : ℂ) * I)).re =
      cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcp : ((n : ℂ) ^ (1 + (t : ℂ) * I))⁻¹ = ((n : ℝ)⁻¹ : ℂ) * Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * I) := by
    rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hnC, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hnR.le]
    have harg : (Real.log (n : ℝ) : ℂ) * -(1 + (t : ℂ) * I) =
        ((-Real.log (n : ℝ) : ℝ) : ℂ) + ((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hnR, Complex.ofReal_inv]
  rw [div_eq_mul_inv, hcp, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  ring

/-- Comparison between the real part of the smoothed `cCoeff` sum and the sharp prime sum on `(X/2, X]`. -/
private lemma smoothed_vs_sharp_primes {X : ℕ} (hX100 : 100 ≤ X)
    {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔ_small : Δ ≤ (X : ℝ) / 4) (t : ℝ) :
    let a : ℝ := (X : ℝ) / 2
    let c : ℝ := (X : ℝ) - Δ
    let L : ℝ := Real.log (X : ℝ)
    let P := (Finset.Icc (24 : ℕ) X).filter Nat.Prime
    |(∑ p ∈ P, if X < 2 * p then wCubic p * Real.log p * Real.cos (t * Real.log p) / (p : ℝ) else 0) -
      (∑' n : ℕ, (if n = 0 then (0 : ℂ) else (cCoeff n : ℂ) / (n : ℂ) ^ (1 + (t : ℂ) * I)) *
        trapWeight a c Δ n).re| ≤
      (2 * Δ + 4) * (4 * L / (X : ℝ)) +
      (Real.sqrt (X : ℝ) + 1) * (4 * L / (X : ℝ)) +
      ((X : ℝ) ^ (1 / 3 : ℝ) + 1) * ((Real.log (X : ℝ) / Real.log 2) + 2) * (4 * L / (X : ℝ)) := by
  intro a c L P
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hL_nn : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hac : a + Δ ≤ c := by dsimp [a, c]; linarith
  -- Collapse the `tsum` to a finite sum over `Finset.Icc 1 X`!
  have htsum_eq : (∑' n : ℕ, (if n = 0 then (0 : ℂ) else (cCoeff n : ℂ) / (n : ℂ) ^ (1 + (t : ℂ) * I)) *
        trapWeight a c Δ n) =
      ∑ n ∈ Finset.Icc 1 X, if X < 2 * n then
        ((cCoeff n : ℂ) / (n : ℂ) ^ (1 + (t : ℂ) * I)) * trapWeight a c Δ n else 0 := by
    rw [tsum_eq_sum (s := Finset.Icc 1 X) fun n hn => ?_]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      by_cases h2n : X < 2 * n
      · rw [ite_eq_right hn0, ite_eq_left h2n]
      · rw [ite_eq_right h2n, trapWeight_eq_zero_of_le_left hΔ_pos (by linarith) (by
          dsimp [a]; have : 2 * n ≤ X := not_lt.mp h2n
          have : ((2 * n : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
          push_cast at this; linarith), mul_zero]
    · by_cases hn0 : n = 0
      · simp [hn0]
      · have hgt : X < n := by
          rw [Finset.mem_Icc] at hn; omega
        rw [trapWeight_eq_zero_of_ge_right hΔ_pos (by linarith) (by
          dsimp [c]; have : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt.le
          linarith), mul_zero]
  have hre_tsum : (∑' n : ℕ, (if n = 0 then (0 : ℂ) else (cCoeff n : ℂ) / (n : ℂ) ^ (1 + (t : ℂ) * I)) *
        trapWeight a c Δ n).re =
      ∑ n ∈ Finset.Icc 1 X, if X < 2 * n then
        (cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ)) * (trapWeight a c Δ n).re else 0 := by
    rw [htsum_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    by_cases h2n : X < 2 * n
    · rw [ite_eq_left h2n, ite_eq_left h2n, Complex.mul_re, trapWeight_im_eq_zero, mul_zero, sub_zero,
        re_cCoeff_div_cpow (Finset.mem_Icc.mp hn).1 t]
    · simp [h2n]
  -- Rewrite the sharp prime sum over `Finset.Icc 1 X` (for `X ≥ 100`, `X < 2 * p → 24 ≤ p`)!
  have hP_eq : (∑ p ∈ P, if X < 2 * p then wCubic p * Real.log p * Real.cos (t * Real.log p) / (p : ℝ) else 0) =
      ∑ n ∈ Finset.Icc 1 X, if X < 2 * n ∧ Nat.Prime n then
        cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have hfilt : (P.filter fun p => X < 2 * p) = (Finset.Icc 1 X).filter fun n => X < 2 * n ∧ Nat.Prime n := by
      ext n; simp only [P, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨h24, hle⟩, hp⟩, h2n⟩; exact ⟨⟨by omega, hle⟩, h2n, hp⟩
      · rintro ⟨⟨_, hle⟩, h2n, hp⟩; exact ⟨⟨⟨by omega, hle⟩, hp⟩, h2n⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun n hn => ?_
    have h1 := (Finset.mem_filter.mp hn).2
    have hn24 : 24 ≤ n := by omega
    rw [cCoeff_prime h1.2 hn24]
  -- Helper pointwise bound: for `n ∈ Icc 1 X` with `X < 2 * n`, `|cCoeff n * cos(t * log n) / n| ≤ 4 * L / X`.
  have hterm_bd (n : ℕ) (hn : n ∈ Finset.Icc 1 X) (h2n : X < 2 * n) :
      |cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ)| ≤ 4 * L / (X : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn_ge : (X : ℝ) / 2 ≤ (n : ℝ) := by
      have : (X : ℝ) < 2 * (n : ℝ) := by exact_mod_cast h2n
      linarith
    have hΛ_le : ArithmeticFunction.vonMangoldt n ≤ L := by
      have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      have h2 : Real.log (n : ℝ) ≤ L := Real.log_le_log hn_pos (by exact_mod_cast (Finset.mem_Icc.mp hn).2)
      exact h1.trans h2
    rw [abs_div, abs_mul, abs_of_pos hn_pos]
    calc |cCoeff n| * |Real.cos (t * Real.log (n : ℝ))| / (n : ℝ)
        ≤ (2 * L) * 1 / ((X : ℝ) / 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul ((abs_cCoeff_le n).trans (by linarith)) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
            (by positivity) hn_ge
      _ = 4 * L / (X : ℝ) := by ring
  -- Split into (1) `S_sharp_primes - S_sharp_all` (proper prime powers) + (2) `S_sharp_all - S_smooth` (ramps)!
  let S_all : ℝ := ∑ n ∈ Finset.Icc 1 X, if X < 2 * n then
    cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) else 0
  rw [hre_tsum, hP_eq]
  have htri :
      |(∑ n ∈ Finset.Icc 1 X, if X < 2 * n ∧ Nat.Prime n then cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) else 0) -
        (∑ n ∈ Finset.Icc 1 X, if X < 2 * n then (cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ)) * (trapWeight a c Δ n).re else 0)| ≤
      |S_all - ∑ n ∈ Finset.Icc 1 X, if X < 2 * n then (cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ)) * (trapWeight a c Δ n).re else 0| +
      |(∑ n ∈ Finset.Icc 1 X, if X < 2 * n ∧ Nat.Prime n then cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) else 0) - S_all| := by
    have h1 := abs_add_le
      ((∑ n ∈ Finset.Icc 1 X, if X < 2 * n ∧ Nat.Prime n then cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) else 0) - S_all)
      (S_all - ∑ n ∈ Finset.Icc 1 X, if X < 2 * n then (cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ)) * (trapWeight a c Δ n).re else 0)
    have h2 : ((∑ n ∈ Finset.Icc 1 X, if X < 2 * n ∧ Nat.Prime n then cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) else 0) - S_all) +
        (S_all - ∑ n ∈ Finset.Icc 1 X, if X < 2 * n then (cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ)) * (trapWeight a c Δ n).re else 0) =
        (∑ n ∈ Finset.Icc 1 X, if X < 2 * n ∧ Nat.Prime n then cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) else 0) -
        (∑ n ∈ Finset.Icc 1 X, if X < 2 * n then (cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ)) * (trapWeight a c Δ n).re else 0) := by
      ring
    rw [h2] at h1; linarith
  -- (1) Ramp error:
  have hramp_bd :
      |S_all - ∑ n ∈ Finset.Icc 1 X, if X < 2 * n then (cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ)) * (trapWeight a c Δ n).re else 0| ≤
        (2 * Δ + 4) * (4 * L / (X : ℝ)) := by
    dsimp [S_all]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    let R_left : Finset ℕ := Finset.Icc (X / 2) ⌊a + Δ⌋₊
    let R_right : Finset ℕ := Finset.Icc ⌊c⌋₊ X
    have hcard_L : (R_left.card : ℝ) ≤ Δ + 2 := by
      rw [Nat.card_Icc]
      have h1 : (⌊a + Δ⌋₊ : ℝ) ≤ a + Δ := Nat.floor_le (by dsimp [a]; linarith)
      have h2 : (X : ℝ) / 2 - 1 ≤ ((X / 2 : ℕ) : ℝ) := by
        have hdiv : X ≤ 2 * (X / 2) + 1 := by omega
        have : (X : ℝ) ≤ 2 * ((X / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
        linarith
      by_cases hle : X / 2 ≤ ⌊a + Δ⌋₊ + 1
      · rw [Nat.cast_sub hle]; push_cast; dsimp [a] at h1; linarith
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero]; linarith
    have hcard_R : (R_right.card : ℝ) ≤ Δ + 2 := by
      rw [Nat.card_Icc]
      have h1 : c - 1 < (⌊c⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one c]
      by_cases hle : ⌊c⌋₊ ≤ X + 1
      · rw [Nat.cast_sub hle]; push_cast; dsimp [c] at h1; linarith
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero]; linarith
    calc ∑ n ∈ Finset.Icc 1 X, |(if X < 2 * n then cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) else 0) -
            (if X < 2 * n then (cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ)) * (trapWeight a c Δ n).re else 0)|
        ≤ ∑ n ∈ R_left ∪ R_right, (4 * L / (X : ℝ)) := by
          have hsub_sum : ∑ n ∈ Finset.Icc 1 X,
              |(if X < 2 * n then cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) else 0) -
                (if X < 2 * n then (cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ)) * (trapWeight a c Δ n).re else 0)| =
            ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ∈ R_left ∪ R_right),
              |(if X < 2 * n then cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) else 0) -
                (if X < 2 * n then (cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ)) * (trapWeight a c Δ n).re else 0)| := by
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) (fun n => n ∈ R_left ∪ R_right)]
            have h0 : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ∉ R_left ∪ R_right),
                |(if X < 2 * n then cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) else 0) -
                  (if X < 2 * n then (cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ)) * (trapWeight a c Δ n).re else 0)| = 0 := by
              refine Finset.sum_eq_zero fun n hn => ?_
              have hnI := (Finset.mem_filter.mp hn).1
              have hnot := (Finset.mem_filter.mp hn).2
              by_cases h2n : X < 2 * n
              · rw [ite_eq_left h2n, ite_eq_left h2n]
                have hn_gt_left : a + Δ ≤ (n : ℝ) := by
                  by_contra hlt; push Not at hlt
                  have hfl : n ≤ ⌊a + Δ⌋₊ := Nat.le_floor hlt.le
                  exact hnot (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, hfl⟩))
                have hn_lt_right : (n : ℝ) ≤ c := by
                  by_contra hgt; push Not at hgt
                  have hfl : ⌊c⌋₊ ≤ n := Nat.floor_le_of_le hgt.le
                  exact hnot (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hfl, (Finset.mem_Icc.mp hnI).2⟩))
                rw [trapWeight_eq_one_of_mem hΔ_pos hn_gt_left hn_lt_right, Complex.one_re, mul_one, sub_self, abs_zero]
              · simp [h2n]
            rw [h0, add_zero]
          rw [hsub_sum]
          calc _ ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ∈ R_left ∪ R_right), (4 * L / (X : ℝ)) := by
                refine Finset.sum_le_sum fun n hn => ?_
                have hnI := (Finset.mem_filter.mp hn).1
                by_cases h2n : X < 2 * n
                · rw [ite_eq_left h2n, ite_eq_left h2n]
                  have hfac : cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) -
                      cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) * (trapWeight a c Δ n).re =
                      (cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ)) * (1 - (trapWeight a c Δ n).re) := by ring
                  rw [hfac, abs_mul]
                  obtain ⟨hlo, hhi⟩ := trapWeight_re_mem_Icc (x := (n : ℝ)) hΔ_pos hac
                  have h1m : |1 - (trapWeight a c Δ n).re| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
                  calc |cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ)| * |1 - (trapWeight a c Δ n).re|
                      ≤ (4 * L / (X : ℝ)) * 1 :=
                        mul_le_mul (hterm_bd n hnI h2n) h1m (abs_nonneg _) (by positivity)
                    _ = 4 * L / (X : ℝ) := mul_one _
                · simp [h2n]; positivity
            _ ≤ ∑ n ∈ R_left ∪ R_right, (4 * L / (X : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.mp hn).2) (fun _ _ _ => by positivity)
      _ = ((R_left ∪ R_right).card : ℝ) * (4 * L / (X : ℝ)) := by simp
      _ ≤ (2 * Δ + 4) * (4 * L / (X : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hu : ((R_left ∪ R_right).card : ℝ) ≤ (R_left.card : ℝ) + (R_right.card : ℝ) := by
            exact_mod_cast Finset.card_union_le R_left R_right
          linarith
  -- (2) Proper prime power error (`k = 2` and `k ≥ 3`):
  have hpp_bd :
      |(∑ n ∈ Finset.Icc 1 X, if X < 2 * n ∧ Nat.Prime n then cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) else 0) -
        S_all| ≤
      (Real.sqrt (X : ℝ) + 1) * (4 * L / (X : ℝ)) +
      ((X : ℝ) ^ (1 / 3 : ℝ) + 1) * ((Real.log (X : ℝ) / Real.log 2) + 2) * (4 * L / (X : ℝ)) := by
    dsimp [S_all]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    let S_sq : Finset ℕ := (Finset.range (⌊Real.sqrt (X : ℝ)⌋₊ + 1)).image (fun p => p ^ 2)
    let K_max : ℕ := ⌊Real.log (X : ℝ) / Real.log 2⌋₊ + 1
    let S_hi : Finset ℕ := ((Finset.range (⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊ + 1)) ×ˢ (Finset.range (K_max + 1))).image
      (fun pk => pk.1 ^ pk.2)
    have hcard_sq : (S_sq.card : ℝ) ≤ Real.sqrt (X : ℝ) + 1 := by
      have h1 : S_sq.card ≤ ⌊Real.sqrt (X : ℝ)⌋₊ + 1 :=
        (Finset.card_image_le).trans (by simp)
      have h2 : (⌊Real.sqrt (X : ℝ)⌋₊ : ℝ) ≤ Real.sqrt (X : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
      exact (by exact_mod_cast h1 : (S_sq.card : ℝ) ≤ (⌊Real.sqrt (X : ℝ)⌋₊ : ℝ) + 1).trans (by linarith)
    have hcard_hi : (S_hi.card : ℝ) ≤ ((X : ℝ) ^ (1 / 3 : ℝ) + 1) * ((Real.log (X : ℝ) / Real.log 2) + 2) := by
      have h1 : S_hi.card ≤ (⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊ + 1) * (K_max + 1) :=
        (Finset.card_image_le).trans (by simp)
      have h2 : (⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) :=
        Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
      have h3 : (K_max : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 + 1 := by
        dsimp [K_max]; push_cast
        linarith [Nat.floor_le (div_nonneg hL_nn (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)]
      have h4 : (S_hi.card : ℝ) ≤ ((⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) + 1) * ((K_max : ℝ) + 1) := by exact_mod_cast h1
      exact h4.trans (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
    -- Every non-prime `n ∈ Icc 1 X` with `cCoeff n ≠ 0` lies in `S_sq ∪ S_hi`!
    have hmem_pp (n : ℕ) (hn : n ∈ Finset.Icc 1 X) (hnp : ¬ Nat.Prime n) (hcne : cCoeff n ≠ 0) :
        n ∈ S_sq ∪ S_hi := by
      have hΛne : ArithmeticFunction.vonMangoldt n ≠ 0 := fun h0 => by
        have hle := abs_cCoeff_le n; rw [h0, mul_zero] at hle
        exact hcne (abs_nonpos_iff.mp hle)
      have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛne
      obtain ⟨p, k, hp, hk_pos, hpk⟩ := (isPrimePow_nat_iff n).mp hpp
      have hk_ne1 : k ≠ 1 := fun h1 => by rw [h1, pow_one] at hpk; exact hnp (hpk ▸ hp)
      have hnX : n ≤ X := (Finset.mem_Icc.mp hn).2
      by_cases hk2 : k = 2
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr ?_, by rw [← hk2, hpk]⟩)
        have hp2 : (p : ℝ) ^ 2 ≤ (X : ℝ) := by
          have : p ^ 2 ≤ X := by rw [← hk2, hpk]; exact hnX
          exact_mod_cast this
        have hp_le : (p : ℝ) ≤ Real.sqrt (X : ℝ) := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg p)]; exact Real.sqrt_le_sqrt hp2
        exact Nat.lt_succ_of_le (Nat.le_floor hp_le)
      · have hk3 : 3 ≤ k := by omega
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr ⟨?_, ?_⟩, hpk⟩)
        · rw [Finset.mem_range]
          have hp3 : (p : ℝ) ^ (3 : ℝ) ≤ (X : ℝ) := by
            have h1 : p ^ 3 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk3
            have h2 : p ^ 3 ≤ X := h1.trans (hpk ▸ hnX)
            simpa [Real.rpow_natCast] using (by exact_mod_cast h2 : ((p ^ 3 : ℕ) : ℝ) ≤ (X : ℝ))
          have hp_le : (p : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
            have := Real.rpow_le_rpow (by positivity) hp3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
            rw [← Real.rpow_mul (Nat.cast_nonneg p)] at this
            simpa using this
          exact Nat.lt_succ_of_le (Nat.le_floor hp_le)
        · rw [Finset.mem_range]
          have h2k : (2 : ℝ) ^ k ≤ (X : ℝ) := by
            have h1 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
            have h2 : 2 ^ k ≤ X := h1.trans (hpk ▸ hnX)
            exact_mod_cast h2
          have hk_le : (k : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := by
            rw [le_div_iff₀ (Real.log_pos (by norm_num))]
            have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) h2k
            rwa [Real.log_pow] at hlog
          have hfl : k ≤ ⌊Real.log (X : ℝ) / Real.log 2⌋₊ := Nat.le_floor hk_le
          dsimp [K_max]; omega
    have hsub_sum :
        (∑ n ∈ Finset.Icc 1 X,
            |(if X < 2 * n ∧ Nat.Prime n then cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) else 0) -
              (if X < 2 * n then cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) else 0)|) =
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ∈ S_sq ∪ S_hi),
            |(if X < 2 * n ∧ Nat.Prime n then cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) else 0) -
              (if X < 2 * n then cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) else 0)| := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) (fun n => n ∈ S_sq ∪ S_hi)]
      have h0 : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ∉ S_sq ∪ S_hi),
          |(if X < 2 * n ∧ Nat.Prime n then cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) else 0) -
            (if X < 2 * n then cCoeff n * Real.cos (t * Real.log (n : ℝ)) / (n : ℝ) else 0)| = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hnI := (Finset.mem_filter.mp hn).1
        have hnot := (Finset.mem_filter.mp hn).2
        by_cases h2n : X < 2 * n
        · by_cases hp : Nat.Prime n
          · simp [h2n, hp]
          · have hc0 : cCoeff n = 0 := by
              by_contra hne; exact hnot (hmem_pp n hnI hp hne)
            simp [h2n, hp, hc0]
        · simp [h2n]
      rw [h0, add_zero]
    rw [hsub_sum]
    calc _ ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ∈ S_sq ∪ S_hi), (4 * L / (X : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnI := (Finset.mem_filter.mp hn).1
          by_cases h2n : X < 2 * n
          · by_cases hp : Nat.Prime n
            · simp [h2n, hp]; positivity
            · rw [ite_eq_right (fun h => hp h.2), ite_eq_left h2n, zero_sub, abs_neg]
              exact hterm_bd n hnI h2n
          · simp [h2n]; positivity
      _ ≤ ∑ _n ∈ S_sq ∪ S_hi, (4 * L / (X : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.mp hn).2) (fun _ _ _ => by positivity)
      _ = ((S_sq ∪ S_hi).card : ℝ) * (4 * L / (X : ℝ)) := by simp
      _ ≤ ((Real.sqrt (X : ℝ) + 1) + ((X : ℝ) ^ (1 / 3 : ℝ) + 1) * ((Real.log (X : ℝ) / Real.log 2) + 2)) *
            (4 * L / (X : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hu : ((S_sq ∪ S_hi).card : ℝ) ≤ (S_sq.card : ℝ) + (S_hi.card : ℝ) := by
            exact_mod_cast Finset.card_union_le S_sq S_hi
          linarith
      _ = _ := by ring
  linarith

/-- **Main theorem** (`L-goldbach-alpoge-research-trace-log-tail`): for all sufficiently large `X`
and all `|t| ≤ X`,
`|∑ p ∈ P, if X < 2 * p then wCubic p * Real.log p * Real.cos (t * Real.log p) / p else 0| * √X ≤ (Real.log X)^2`. -/
theorem alpoge_research_trace_log_tail :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      let P := (Finset.Icc (24 : ℕ) X).filter Nat.Prime
      let L := Real.log (X : ℝ)
      ∀ t : ℝ, |t| ≤ (X : ℝ) →
        |∑ p ∈ P, if X < 2 * p then wCubic p * Real.log p * Real.cos (t * Real.log p) / (p : ℝ) else 0| *
          Real.sqrt (X : ℝ) ≤ L ^ 2 := by
  obtain ⟨C_main, C₂, C_left, hC_main, hC₂, hC_left, hexp⟩ := explicit_formula_smoothed_bound
  let M_L : ℝ := max 1000000 (1000 * (C_main + C₂ + C_left + 1))
  let M_X : ℝ := 10000
  have hEv_L : ∀ᶠ X : ℕ in atTop, M_L ≤ Real.log (X : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M_L
  have hEv_u : ∀ᶠ X : ℕ in atTop, M_X ≤ (X : ℝ) ^ (1 / 12 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop M_X
  have hEv_all : ∀ᶠ X : ℕ in atTop, 1000 ≤ X ∧ M_L ≤ Real.log (X : ℝ) ∧ M_X ≤ (X : ℝ) ^ (1 / 12 : ℝ) :=
    (eventually_ge_atTop 1000).and (hEv_L.and hEv_u)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hEv_all
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hX1000, hL_ge, hu_ge⟩ := hX₀ X hX
  dsimp only
  intro t ht
  set L : ℝ := Real.log (X : ℝ) with hL_def
  set u : ℝ := (X : ℝ) ^ (1 / 12 : ℝ) with hu_def
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hu_ge10k : (10000 : ℝ) ≤ u := hu_ge
  have hu_pos : 0 < u := by linarith
  have hL_ge1M : (1000000 : ℝ) ≤ L := (le_max_left _ _).trans hL_ge
  have hL_geC : 1000 * (C_main + C₂ + C_left + 1) ≤ L := (le_max_right _ _).trans hL_ge
  have hL_pos : 0 < L := by linarith
  -- Express powers of `X` in terms of `u = X^(1/12)`:
  have hu12 : u ^ 12 = (X : ℝ) := by
    rw [hu_def, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
  have hu6 : u ^ 6 = Real.sqrt (X : ℝ) := by
    rw [hu_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
  have hu4 : u ^ 4 = (X : ℝ) ^ (1 / 3 : ℝ) := by
    rw [hu_def, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
  have hsqX_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hX_pos
  have hsqX_sq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
  -- Elementary bound `L ≤ 12 * u`:
  have hL_le_12u : L ≤ 12 * u := by
    have h1 : L = 12 * Real.log u := by
      rw [hL_def, hu_def, Real.log_rpow hX_pos]; ring
    have h2 : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
    linarith
  -- Parameters for the explicit formula and trapezoidal smoothing:
  let Δ : ℝ := Real.sqrt (X : ℝ) / L
  let T₀ : ℝ := Real.sqrt (X : ℝ) * L
  let a : ℝ := (X : ℝ) / 2
  let c : ℝ := (X : ℝ) - Δ
  have hΔ_pos : 0 < Δ := div_pos hsqX_pos hL_pos
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hu6_ge : (10000 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [← hu6]
    have h6 : (10000 : ℝ) ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ (by norm_num) hu_ge10k 6
    linarith only [h6]
  have hT₀_ge : 10000 ≤ T₀ := by
    dsimp [T₀]; nlinarith only [hu6_ge, hL_ge1M]
  have hT₀_ge2 : 2 ≤ T₀ := by linarith only [hT₀_ge]
  have hΔ_le_X100 : Δ ≤ (X : ℝ) / 100 := by
    dsimp [Δ]
    rw [div_le_iff₀ hL_pos]
    have h1 : Real.sqrt (X : ℝ) * 100 ≤ Real.sqrt (X : ℝ) * (Real.sqrt (X : ℝ) * L) := by
      have : (100 : ℝ) ≤ T₀ := by linarith only [hT₀_ge]
      dsimp [T₀] at this
      exact mul_le_mul_of_nonneg_left this hsqX_pos.le
    have h2 : Real.sqrt (X : ℝ) * (Real.sqrt (X : ℝ) * L) = (X : ℝ) * L := by
      rw [← mul_assoc, hsqX_sq]
    linarith only [h1, h2]
  have hΔ_small : Δ ≤ (X : ℝ) / 4 := by linarith only [hΔ_le_X100, hX_pos]
  have hac : a + Δ ≤ c := by dsimp [a, c]; linarith only [hΔ_le_X100, hX_pos]
  have hca_eq : c + Δ = (X : ℝ) := by dsimp [c]; ring
  have hc_ge : 0.99 * (X : ℝ) ≤ c := by dsimp [c]; linarith only [hΔ_le_X100]
  -- Apply `smoothed_vs_sharp_primes` and `explicit_formula_smoothed_bound`:
  let S_smooth : ℂ := ∑' n : ℕ, (if n = 0 then (0 : ℂ) else (cCoeff n : ℂ) / (n : ℂ) ^ (1 + (t : ℂ) * I)) *
    trapWeight a c Δ n
  let S_sharp : ℝ := ∑ p ∈ (Finset.Icc (24 : ℕ) X).filter Nat.Prime,
    if X < 2 * p then wCubic p * Real.log p * Real.cos (t * Real.log p) / (p : ℝ) else 0
  have hcmp := smoothed_vs_sharp_primes (by omega : 100 ≤ X) hΔ_pos hΔ_small t
  have hsm := hexp ha_pos hΔ_pos hac hT₀_ge2 (t := t)
  have hS_re_le : |S_smooth.re| ≤ ‖S_smooth‖ := Complex.abs_re_le_norm S_smooth
  have hsharp_le : |S_sharp| ≤ |S_sharp - S_smooth.re| + ‖S_smooth‖ := by
    have htri := abs_add_le (S_sharp - S_smooth.re) S_smooth.re
    rw [sub_add_cancel] at htri
    linarith only [htri, hS_re_le]
  -- Useful upper bounds on arguments of `Real.log`:
  have hu5_ge : (10000 : ℝ) ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ (by norm_num) hu_ge10k 5
  have hT₀_plus_le_X : T₀ + 30004 ≤ (X : ℝ) := by
    dsimp [T₀]
    rw [← hu6, ← hu12]
    have h1 : u ^ 6 * L ≤ 12 * u ^ 7 := by
      have := mul_le_mul_of_nonneg_left hL_le_12u (pow_nonneg hu_pos.le 6)
      have heq : u ^ 6 * (12 * u) = 12 * u ^ 7 := by ring
      linarith only [this, heq]
    have h2 : (30004 : ℝ) ≤ u ^ 7 := by
      have h7 : (10000 : ℝ) ^ 7 ≤ u ^ 7 := pow_le_pow_left₀ (by norm_num) hu_ge10k 7
      linarith only [h7]
    have h3 : 13 * u ^ 7 ≤ u ^ 12 := by
      have h5 : (13 : ℝ) ≤ u ^ 5 := by linarith only [hu5_ge]
      have hm := mul_le_mul_of_nonneg_right h5 (pow_nonneg hu_pos.le 7)
      have heq : u ^ 5 * u ^ 7 = u ^ 12 := by ring
      linarith only [hm, heq]
    linarith only [h1, h2, h3]
  have hlog2X : Real.log (2 * (X : ℝ)) ≤ 1.01 * L := by
    rw [Real.log_mul (by norm_num) hX_pos.ne']
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hlog2, hL_ge1M]
  have hlog4X : Real.log (4 * (X : ℝ)) ≤ 1.01 * L := by
    rw [Real.log_mul (by norm_num) hX_pos.ne']
    have hlog4 : Real.log 4 ≤ 3 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith only [hlog4, hL_ge1M]
  have hlog_T₀_win : Real.log (4 * (T₀ + 100) + 2) ≤ 0.51 * L := by
    have harg : 4 * (T₀ + 100) + 2 ≤ 8 * (Real.sqrt (X : ℝ) * L) := by
      dsimp [T₀]; linarith only [hT₀_ge]
    have h1 : Real.log (4 * (T₀ + 100) + 2) ≤ Real.log (8 * (Real.sqrt (X : ℝ) * L)) :=
      Real.log_le_log (by linarith only [hT₀_ge]) harg
    rw [Real.log_mul (by norm_num) (mul_pos hsqX_pos hL_pos).ne',
      Real.log_mul hsqX_pos.ne' hL_pos.ne', Real.log_sqrt hX_pos.le] at h1
    have hlog8 : Real.log 8 ≤ 7 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
    have hlogL : Real.log L ≤ 0.002 * L := by
      have hsqL : Real.log L = 2 * Real.log (Real.sqrt L) := by
        rw [Real.log_sqrt hL_pos.le]; ring
      have hle_sqL : Real.log (Real.sqrt L) ≤ Real.sqrt L := by
        linarith only [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)]
      have h1000 : (1000 : ℝ) ≤ Real.sqrt L := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]
        exact Real.sqrt_le_sqrt (by linarith only [hL_ge1M])
      have hmul : 1000 * Real.sqrt L ≤ L := by
        have := mul_le_mul_of_nonneg_right h1000 (Real.sqrt_nonneg L)
        rwa [Real.mul_self_sqrt hL_pos.le] at this
      linarith only [hsqL, hle_sqL, hmul]
    linarith only [h1, hlog8, hlogL, hL_ge1M]
  -- Bound `(c^(-1/2) + a^(-1/2)) * √X ≤ 2.43`:
  have hca_sqX : (c ^ (-1 / 2 : ℝ) + a ^ (-1 / 2 : ℝ)) * Real.sqrt (X : ℝ) ≤ 2.43 := by
    have ha_fac : a ^ (-1 / 2 : ℝ) * Real.sqrt (X : ℝ) ≤ 1.42 := by
      dsimp [a]
      rw [Real.sqrt_eq_rpow, Real.div_rpow hX_pos.le (by norm_num : (0 : ℝ) ≤ 2)]
      have hmul : (X : ℝ) ^ (-1 / 2 : ℝ) / (2 : ℝ) ^ (-1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) =
          (2 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [div_mul_eq_mul_div, ← Real.rpow_add hX_pos]
        norm_num
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
      rw [hmul, ← Real.sqrt_eq_rpow]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.42)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hc_fac : c ^ (-1 / 2 : ℝ) * Real.sqrt (X : ℝ) ≤ 1.01 := by
      have h1 : c ^ (-1 / 2 : ℝ) ≤ (0.99 * (X : ℝ)) ^ (-1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hc_ge (by norm_num)
      have h2 : (0.99 * (X : ℝ)) ^ (-1 / 2 : ℝ) * Real.sqrt (X : ℝ) = (0.99 : ℝ) ^ (-1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hX_pos.le, Real.sqrt_eq_rpow, mul_assoc,
          ← Real.rpow_add hX_pos]
        norm_num
      have h3 : (0.99 : ℝ) ^ (-1 / 2 : ℝ) ≤ 1.01 := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 0.99),
          ← Real.sqrt_eq_rpow, inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr (by norm_num))]
        have hsq : (1 : ℝ) ≤ (1.01 * Real.sqrt 0.99) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith only [hsq, Real.sqrt_nonneg (0.99 : ℝ)]
      have h4 := mul_le_mul_of_nonneg_right h1 hsqX_pos.le
      linarith only [h2, h3, h4]
    linarith only [ha_fac, hc_fac]
  -- Now bound each piece multiplied by `√X`:
  -- Piece 1: Main zero window
  have hB1 : ((c ^ (-1 / 2 : ℝ) + a ^ (-1 / 2 : ℝ)) *
      ((2 / 3.05) * Real.log (|t| + T₀ + 102) * Real.log (4 * (T₀ + 100) + 2) +
        C_main * Real.log (|t| + T₀ + 30004))) * Real.sqrt (X : ℝ) ≤ 0.84 * L ^ 2 := by
    have hlog1 : Real.log (|t| + T₀ + 102) ≤ 1.01 * L :=
      (Real.log_le_log (by linarith only [abs_nonneg t, hT₀_ge]) (by linarith only [ht, hT₀_plus_le_X])).trans hlog2X
    have hlog2 : Real.log (|t| + T₀ + 30004) ≤ 1.01 * L :=
      (Real.log_le_log (by linarith only [abs_nonneg t, hT₀_ge]) (by linarith only [ht, hT₀_plus_le_X])).trans hlog2X
    have hlog1_nn : 0 ≤ Real.log (|t| + T₀ + 102) := Real.log_nonneg (by linarith only [abs_nonneg t, hT₀_ge])
    have hlog2_nn : 0 ≤ Real.log (|t| + T₀ + 30004) := Real.log_nonneg (by linarith only [abs_nonneg t, hT₀_ge])
    have hlogT_nn : 0 ≤ Real.log (4 * (T₀ + 100) + 2) := Real.log_nonneg (by linarith only [hT₀_ge])
    have hinner : (2 / 3.05) * Real.log (|t| + T₀ + 102) * Real.log (4 * (T₀ + 100) + 2) +
        C_main * Real.log (|t| + T₀ + 30004) ≤
        (2 / 3.05) * (1.01 * L) * (0.51 * L) + C_main * (1.01 * L) := by
      have hmul1 : Real.log (|t| + T₀ + 102) * Real.log (4 * (T₀ + 100) + 2) ≤ (1.01 * L) * (0.51 * L) :=
        mul_le_mul hlog1 hlog_T₀_win hlogT_nn (by linarith only [hL_pos])
      have hmul2 : C_main * Real.log (|t| + T₀ + 30004) ≤ C_main * (1.01 * L) :=
        mul_le_mul_of_nonneg_left hlog2 hC_main
      linarith only [hmul1, hmul2]
    have hinner_nn : 0 ≤ (2 / 3.05) * Real.log (|t| + T₀ + 102) * Real.log (4 * (T₀ + 100) + 2) +
        C_main * Real.log (|t| + T₀ + 30004) := by positivity
    have hrearr : ((c ^ (-1 / 2 : ℝ) + a ^ (-1 / 2 : ℝ)) *
        ((2 / 3.05) * Real.log (|t| + T₀ + 102) * Real.log (4 * (T₀ + 100) + 2) +
          C_main * Real.log (|t| + T₀ + 30004))) * Real.sqrt (X : ℝ) =
        ((c ^ (-1 / 2 : ℝ) + a ^ (-1 / 2 : ℝ)) * Real.sqrt (X : ℝ)) *
        ((2 / 3.05) * Real.log (|t| + T₀ + 102) * Real.log (4 * (T₀ + 100) + 2) +
          C_main * Real.log (|t| + T₀ + 30004)) := by ring
    rw [hrearr]
    have hprod := mul_le_mul hca_sqX hinner hinner_nn (by norm_num)
    have hCm : 2.43 * (C_main * (1.01 * L)) ≤ 0.01 * L ^ 2 := by
      nlinarith only [hC_main, hC₂, hC_left, hL_geC, hL_pos]
    have hlead : 2.43 * ((2 / 3.05) * (1.01 * L) * (0.51 * L)) ≤ 0.83 * L ^ 2 := by
      have hc : (2.43 : ℝ) * (2 / 3.05) * 1.01 * 0.51 ≤ 0.83 := by norm_num
      nlinarith only [hc, sq_nonneg L]
    linarith only [hprod, hCm, hlead]
  -- Piece 2: Tail zeros
  have hB2 : ((4 * Real.sqrt (c + Δ) / Δ) * (C₂ * Real.log (|t| + T₀ + 4) / T₀)) * Real.sqrt (X : ℝ) ≤
      0.01 * L ^ 2 := by
    rw [hca_eq]
    have hcancel : (4 * Real.sqrt (X : ℝ) / Δ) * (C₂ * Real.log (|t| + T₀ + 4) / T₀) * Real.sqrt (X : ℝ) =
        4 * C₂ * Real.log (|t| + T₀ + 4) := by
      dsimp [Δ, T₀]; field_simp [hsqX_pos.ne', hL_pos.ne']
    rw [hcancel]
    have hlog : Real.log (|t| + T₀ + 4) ≤ 1.01 * L :=
      (Real.log_le_log (by linarith only [abs_nonneg t, hT₀_ge]) (by linarith only [ht, hT₀_plus_le_X])).trans hlog2X
    have h1 : 4 * C₂ * Real.log (|t| + T₀ + 4) ≤ 4 * C₂ * (1.01 * L) :=
      mul_le_mul_of_nonneg_left hlog (by linarith only [hC₂])
    nlinarith only [h1, hC_main, hC₂, hC_left, hL_geC, hL_pos]
  -- Piece 3: Trivial zero `s = 0`
  have hB3 : ((c + Δ - a) * max (a ^ (-2 : ℝ)) ((c + Δ) ^ (-2 : ℝ))) * Real.sqrt (X : ℝ) ≤
      0.01 * L ^ 2 := by
    rw [hca_eq]
    have hmax : max (a ^ (-2 : ℝ)) ((X : ℝ) ^ (-2 : ℝ)) = a ^ (-2 : ℝ) :=
      max_eq_left (Real.rpow_le_rpow_of_nonpos ha_pos (by dsimp [a]; linarith only [hX_pos]) (by norm_num))
    rw [hmax]
    have hval : ((X : ℝ) - a) * a ^ (-2 : ℝ) * Real.sqrt (X : ℝ) = 2 / Real.sqrt (X : ℝ) := by
      dsimp [a]
      rw [show (X : ℝ) - (X : ℝ) / 2 = (X : ℝ) / 2 by ring,
        Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hsq : Real.sqrt (X : ℝ) ^ 2 = (X : ℝ) := Real.sq_sqrt hX_pos.le
      field_simp [hX_pos.ne', hsqX_pos.ne']; nlinarith only [hsq]
    rw [hval]
    have hle2 : 2 / Real.sqrt (X : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hsqX_pos]; linarith only [hu6_ge]
    nlinarith only [hle2, hL_ge1M]
  -- Piece 4: Left vertical line `Re(s) = -1/2`
  have hB4 : ((1 / (2 * Real.pi)) *
      (2 * (2 * Real.log (|t| + 3) + C_left) * ((c + Δ - a) * a ^ (-5 / 2 : ℝ)) +
        (16 * a ^ (-1 / 2 : ℝ) / Δ) * (2 * Real.log (2 * (|t| + 2)) + 2 + C_left))) *
      Real.sqrt (X : ℝ) ≤ 0.02 * L ^ 2 := by
    have hpi : (1 / (2 * Real.pi)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith only [Real.pi_gt_three]
    have hlogA : Real.log (|t| + 3) ≤ 1.01 * L :=
      (Real.log_le_log (by linarith only [abs_nonneg t]) (by linarith only [ht, hT₀_plus_le_X, hT₀_ge])).trans hlog2X
    have hlogB : Real.log (2 * (|t| + 2)) ≤ 1.01 * L :=
      (Real.log_le_log (by linarith only [abs_nonneg t]) (by linarith only [ht, hT₀_plus_le_X, hT₀_ge])).trans hlog4X
    have hlogA_nn : 0 ≤ Real.log (|t| + 3) := Real.log_nonneg (by linarith only [abs_nonneg t])
    have hlogB_nn : 0 ≤ Real.log (2 * (|t| + 2)) := Real.log_nonneg (by linarith only [abs_nonneg t])
    have hterm1 : (2 * (2 * Real.log (|t| + 3) + C_left) * ((c + Δ - a) * a ^ (-5 / 2 : ℝ))) *
        Real.sqrt (X : ℝ) ≤ 0.01 * L ^ 2 := by
      have ha52 : ((c + Δ - a) * a ^ (-5 / 2 : ℝ)) * Real.sqrt (X : ℝ) ≤ 4 / (X : ℝ) := by
        rw [hca_eq]
        dsimp [a]
        rw [show (X : ℝ) - (X : ℝ) / 2 = (X : ℝ) / 2 by ring]
        have h1 : ((X : ℝ) / 2) * ((X : ℝ) / 2) ^ (-5 / 2 : ℝ) = ((X : ℝ) / 2) ^ (-3 / 2 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one ((X : ℝ) / 2)]
          rw [← Real.rpow_add (by linarith only [hX_pos] : (0 : ℝ) < (X : ℝ) / 2)]; norm_num
        rw [h1, Real.div_rpow hX_pos.le (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow,
          div_mul_eq_mul_div, ← Real.rpow_add hX_pos]
        norm_num
        rw [Real.rpow_neg hX_pos.le, Real.rpow_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul, inv_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ hX_pos.le
        have : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        norm_num at this; exact this
      have hfac : 2 * (2 * Real.log (|t| + 3) + C_left) ≤ 6 * L := by
        linarith only [hlogA, hC_main, hC₂, hC_left, hL_geC]
      have hrearr : (2 * (2 * Real.log (|t| + 3) + C_left) * ((c + Δ - a) * a ^ (-5 / 2 : ℝ))) *
          Real.sqrt (X : ℝ) =
          (2 * (2 * Real.log (|t| + 3) + C_left)) * (((c + Δ - a) * a ^ (-5 / 2 : ℝ)) * Real.sqrt (X : ℝ)) := by ring
      rw [hrearr]
      have ha52_nn : 0 ≤ ((c + Δ - a) * a ^ (-5 / 2 : ℝ)) * Real.sqrt (X : ℝ) :=
        mul_nonneg (mul_nonneg (by rw [hca_eq]; dsimp [a]; linarith only [hX_pos])
          (Real.rpow_nonneg ha_pos.le _)) hsqX_pos.le
      have h1 := mul_le_mul hfac ha52 ha52_nn (by linarith only [hL_pos])
      have hL_le_X : L ≤ (X : ℝ) := by linarith only [Real.log_le_sub_one_of_pos hX_pos]
      have h2 : 6 * L * (4 / (X : ℝ)) ≤ 24 := by
        rw [mul_div_assoc', div_le_iff₀ hX_pos]; nlinarith only [hL_le_X]
      nlinarith only [h1, h2, hL_ge1M]
    have hterm2 : ((16 * a ^ (-1 / 2 : ℝ) / Δ) * (2 * Real.log (2 * (|t| + 2)) + 2 + C_left)) *
        Real.sqrt (X : ℝ) ≤ 0.01 * L ^ 2 := by
      have ha12 : (16 * a ^ (-1 / 2 : ℝ) / Δ) * Real.sqrt (X : ℝ) ≤ 1 := by
        have h1 : a ^ (-1 / 2 : ℝ) * Real.sqrt (X : ℝ) = Real.sqrt 2 := by
          dsimp [a]
          rw [Real.sqrt_eq_rpow, Real.div_rpow hX_pos.le (by norm_num : (0 : ℝ) ≤ 2),
            div_mul_eq_mul_div, ← Real.rpow_add hX_pos]
          norm_num
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv, Real.sqrt_eq_rpow]
        have h2 : (16 * a ^ (-1 / 2 : ℝ) / Δ) * Real.sqrt (X : ℝ) =
            16 * Real.sqrt 2 * L / Real.sqrt (X : ℝ) := by
          have h2a : (16 * a ^ (-1 / 2 : ℝ) / Δ) * Real.sqrt (X : ℝ) = 16 * (a ^ (-1 / 2 : ℝ) * Real.sqrt (X : ℝ)) * L / Real.sqrt (X : ℝ) := by dsimp [Δ]; field_simp [hsqX_pos.ne', hL_pos.ne']
          rw [h2a, h1]
        rw [h2, div_le_one hsqX_pos, ← hu6]
        have hsq2 : Real.sqrt 2 ≤ 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
        have h3 : 16 * Real.sqrt 2 * L ≤ 32 * (12 * u) := by
          nlinarith only [hsq2, hL_le_12u, hL_pos, Real.sqrt_nonneg (2 : ℝ)]
        have h4 : 32 * (12 * u) ≤ u ^ 6 := by
          have h5 : (384 : ℝ) ≤ u ^ 5 := by linarith only [hu5_ge]
          have hm := mul_le_mul_of_nonneg_right h5 hu_pos.le
          have heq : u ^ 5 * u = u ^ 6 := by ring
          linarith only [hm, heq]
        linarith only [h3, h4]
      have hfac : 2 * Real.log (2 * (|t| + 2)) + 2 + C_left ≤ 3 * L := by
        linarith only [hlogB, hC_main, hC₂, hC_left, hL_geC, hL_ge1M]
      have hrearr : ((16 * a ^ (-1 / 2 : ℝ) / Δ) * (2 * Real.log (2 * (|t| + 2)) + 2 + C_left)) *
          Real.sqrt (X : ℝ) =
          ((16 * a ^ (-1 / 2 : ℝ) / Δ) * Real.sqrt (X : ℝ)) * (2 * Real.log (2 * (|t| + 2)) + 2 + C_left) := by ring
      rw [hrearr]
      have h1 := mul_le_mul ha12 hfac (by positivity) (by norm_num)
      nlinarith only [h1, hL_ge1M]
    have hsum_nn : 0 ≤ (2 * (2 * Real.log (|t| + 3) + C_left) * ((c + Δ - a) * a ^ (-5 / 2 : ℝ)) +
        (16 * a ^ (-1 / 2 : ℝ) / Δ) * (2 * Real.log (2 * (|t| + 2)) + 2 + C_left)) * Real.sqrt (X : ℝ) := by
      have ha52_nn : 0 ≤ a ^ (-5 / 2 : ℝ) := Real.rpow_nonneg ha_pos.le _
      have ha12_nn : 0 ≤ a ^ (-1 / 2 : ℝ) := Real.rpow_nonneg ha_pos.le _
      have hca_nn : 0 ≤ c + Δ - a := by rw [hca_eq]; dsimp [a]; linarith only [hX_pos]
      positivity
    calc ((1 / (2 * Real.pi)) *
            (2 * (2 * Real.log (|t| + 3) + C_left) * ((c + Δ - a) * a ^ (-5 / 2 : ℝ)) +
              (16 * a ^ (-1 / 2 : ℝ) / Δ) * (2 * Real.log (2 * (|t| + 2)) + 2 + C_left))) * Real.sqrt (X : ℝ)
        = (1 / (2 * Real.pi)) *
            ((2 * (2 * Real.log (|t| + 3) + C_left) * ((c + Δ - a) * a ^ (-5 / 2 : ℝ)) +
              (16 * a ^ (-1 / 2 : ℝ) / Δ) * (2 * Real.log (2 * (|t| + 2)) + 2 + C_left)) * Real.sqrt (X : ℝ)) := by ring
      _ ≤ 1 * ((2 * (2 * Real.log (|t| + 3) + C_left) * ((c + Δ - a) * a ^ (-5 / 2 : ℝ)) +
              (16 * a ^ (-1 / 2 : ℝ) / Δ) * (2 * Real.log (2 * (|t| + 2)) + 2 + C_left)) * Real.sqrt (X : ℝ)) :=
          mul_le_mul_of_nonneg_right hpi hsum_nn
      _ ≤ 0.02 * L ^ 2 := by linarith only [hterm1, hterm2]
  -- Piece 5: Comparison error from `smoothed_vs_sharp_primes`
  have hB5 : ((2 * Δ + 4) * (4 * L / (X : ℝ)) +
      (Real.sqrt (X : ℝ) + 1) * (4 * L / (X : ℝ)) +
      ((X : ℝ) ^ (1 / 3 : ℝ) + 1) * ((Real.log (X : ℝ) / Real.log 2) + 2) * (4 * L / (X : ℝ))) *
      Real.sqrt (X : ℝ) ≤ 0.03 * L ^ 2 := by
    have hL_le_sqX : L ≤ Real.sqrt (X : ℝ) := by
      rw [← hu6]
      have h5 : (12 : ℝ) ≤ u ^ 5 := by linarith only [hu5_ge]
      have hm := mul_le_mul_of_nonneg_right h5 hu_pos.le
      have heq : u ^ 5 * u = u ^ 6 := by ring
      linarith only [hL_le_12u, hm, heq]
    have h5a : (2 * Δ + 4) * (4 * L / (X : ℝ)) * Real.sqrt (X : ℝ) ≤ 0.01 * L ^ 2 := by
      have heq : (2 * Δ + 4) * (4 * L / (X : ℝ)) * Real.sqrt (X : ℝ) =
          8 + 16 * L / Real.sqrt (X : ℝ) := by
        have hsq : Real.sqrt (X : ℝ) ^ 2 = (X : ℝ) := Real.sq_sqrt hX_pos.le
        dsimp [Δ]; field_simp [hX_pos.ne', hsqX_pos.ne', hL_pos.ne']; rw [hsq]; ring
      rw [heq]
      have hdiv : 16 * L / Real.sqrt (X : ℝ) ≤ 16 := by
        rw [div_le_iff₀ hsqX_pos]; linarith only [hL_le_sqX]
      nlinarith only [hdiv, hL_ge1M]
    have h5b : (Real.sqrt (X : ℝ) + 1) * (4 * L / (X : ℝ)) * Real.sqrt (X : ℝ) ≤ 0.01 * L ^ 2 := by
      have h1 : Real.sqrt (X : ℝ) + 1 ≤ 2 * Real.sqrt (X : ℝ) := by linarith only [hu6_ge]
      have h2 : (Real.sqrt (X : ℝ) + 1) * (4 * L / (X : ℝ)) * Real.sqrt (X : ℝ) ≤
          (2 * Real.sqrt (X : ℝ)) * (4 * L / (X : ℝ)) * Real.sqrt (X : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) hsqX_pos.le
      have h3 : (2 * Real.sqrt (X : ℝ)) * (4 * L / (X : ℝ)) * Real.sqrt (X : ℝ) = 8 * L := by
        field_simp [hX_pos.ne']; nlinarith only [hsqX_sq]
      nlinarith only [h2, h3, hL_ge1M]
    have h5c : ((X : ℝ) ^ (1 / 3 : ℝ) + 1) * ((L / Real.log 2) + 2) * (4 * L / (X : ℝ)) *
        Real.sqrt (X : ℝ) ≤ 0.01 * L ^ 2 := by
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hfac1 : (L / Real.log 2) + 2 ≤ 3 * L := by
        have hdiv : L / Real.log 2 ≤ 2 * L := by
          rw [div_le_iff₀ (by linarith only [hlog2_gt])]; nlinarith only [hlog2_gt, hL_pos]
        linarith only [hdiv, hL_ge1M]
      have hfac2 : (X : ℝ) ^ (1 / 3 : ℝ) + 1 ≤ 2 * u ^ 4 := by
        rw [← hu4]
        have h4 : (10000 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu_ge10k 4
        linarith only [h4]
      have h1 : ((X : ℝ) ^ (1 / 3 : ℝ) + 1) * ((L / Real.log 2) + 2) * (4 * L / (X : ℝ)) *
          Real.sqrt (X : ℝ) ≤
          (2 * u ^ 4) * (3 * L) * (4 * L / (X : ℝ)) * Real.sqrt (X : ℝ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hsqX_pos.le
        exact mul_le_mul hfac2 hfac1 (by positivity) (by positivity)
      have h2 : (2 * u ^ 4) * (3 * L) * (4 * L / (X : ℝ)) * Real.sqrt (X : ℝ) =
          (24 / u ^ 2) * L ^ 2 := by
        rw [← hu6, ← hu12]; field_simp [hu_pos.ne']; ring
      have h3 : 24 / u ^ 2 ≤ 0.01 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hu_ge10k]
      nlinarith only [h1, h2, h3, sq_nonneg L]
    linarith only [h5a, h5b, h5c]
  -- Combine all bounds:
  have hfinal : |S_sharp| * Real.sqrt (X : ℝ) ≤ 0.91 * L ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hsharp_le hsqX_pos.le
    have hcmp_mul := mul_le_mul_of_nonneg_right hcmp hsqX_pos.le
    have hsm_mul := mul_le_mul_of_nonneg_right hsm hsqX_pos.le
    change |S_sharp - S_smooth.re| * Real.sqrt (X : ℝ) ≤ _ at hcmp_mul
    change ‖S_smooth‖ * Real.sqrt (X : ℝ) ≤ _ at hsm_mul
    linarith only [hmul, hcmp_mul, hsm_mul, hB1, hB2, hB3, hB4, hB5]
  nlinarith only [hfinal, sq_nonneg L]

end TraceLogTail

import Mathlib
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff.SDZetaPow
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff.SDHankelGamma
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff.SDIterSmoothing
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff.SDSquareHankel
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff.SDContourShift

/-!
# Selberg-Delange Contour Package

Assembles the main Selberg-Delange contour asymptotic and the positive-majorant
short-interval difference bound using `ContourShift`.
-/

namespace KcOmegaSD

open Complex Real Filter MeasureTheory Set Topology
open scoped BigOperators Interval

noncomputable section

/-! ### Part 4: Main Selberg-Delange Contour Asymptotic and Short-Interval Difference Bound -/

/-- Auxiliary: `‖iterKernel k x h (σ + i t)‖` in the `(1 + |t|)^{-(k + 2)}` form needed by `contour_shift_keyhole`. -/
lemma norm_iterKernel_vertical_bd (k : ℕ) {x δ : ℝ} (hx : 0 < x) (hδ0 : 0 < δ)
    (hδ1 : ((k + 1 : ℕ) : ℝ) * δ ≤ 1) {σ t : ℝ} (hσ1 : 3 / 4 ≤ σ) (hσ2 : σ ≤ 2) :
    ‖iterKernel k x (δ * x) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ((2 : ℝ) ^ (2 * k + 4) * (3 : ℝ) ^ (k + 2) * x ^ σ / δ ^ (k + 1)) / (1 + |t|) ^ (k + 2) := by
  have hh : 0 < δ * x := mul_pos hδ0 hx
  have hs0 : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simp; linarith
  have hK := norm_iterKernel_le k hx hh hs0
  have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
  rw [hre] at hK
  have hx_le : x + ((k + 1 : ℕ) : ℝ) * (δ * x) ≤ 2 * x := by nlinarith
  have hnorm_ge : (1 + |t|) / 3 ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
    have hsq : ((1 + |t|) / 3) ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [add_re, ofReal_re, mul_I_re, ofReal_im,
        neg_zero, add_zero, add_im, mul_I_im, zero_add]
      have ht2 : |t| ^ 2 = t * t := by rw [sq_abs, sq]
      nlinarith [ht2, sq_nonneg (|t| - 1), hσ1]
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by linarith [abs_nonneg t]), Real.sqrt_sq (norm_nonneg _)] at h1
  have hnum : (2 : ℝ) ^ (k + 1) * (x + ((k + 1 : ℕ) : ℝ) * (δ * x)) ^ (σ + ((k + 1 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (2 * k + 4) * x ^ σ * x ^ (k + 1) := by
    have hpow : (x + ((k + 1 : ℕ) : ℝ) * (δ * x)) ^ (σ + ((k + 1 : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (k + 3) * (x ^ σ * x ^ (k + 1)) := by
      calc _ ≤ (2 * x) ^ (σ + ((k + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hx_le (by positivity)
        _ = (2 : ℝ) ^ (σ + ((k + 1 : ℕ) : ℝ)) * x ^ (σ + ((k + 1 : ℕ) : ℝ)) :=
            Real.mul_rpow (by norm_num) hx.le
        _ ≤ (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ)) * (x ^ σ * x ^ (k + 1)) := by
            rw [Real.rpow_add hx, Real.rpow_natCast]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
        _ = (2 : ℝ) ^ (k + 3) * (x ^ σ * x ^ (k + 1)) := by rw [Real.rpow_natCast]
    calc (2 : ℝ) ^ (k + 1) * (x + ((k + 1 : ℕ) : ℝ) * (δ * x)) ^ (σ + ((k + 1 : ℕ) : ℝ))
        ≤ (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (k + 3) * (x ^ σ * x ^ (k + 1))) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (2 : ℝ) ^ (2 * k + 4) * x ^ σ * x ^ (k + 1) := by
          rw [← mul_assoc, ← pow_add, show (k + 1) + (k + 3) = 2 * k + 4 by omega]; ring
  have hden : (δ * x) ^ (k + 1) * ((1 + |t|) / 3) ^ (k + 2) ≤
      (δ * x) ^ (k + 1) * ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ (k + 2) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [abs_nonneg t]) hnorm_ge _) (by positivity)
  calc ‖iterKernel k x (δ * x) ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ (2 : ℝ) ^ (k + 1) * (x + ((k + 1 : ℕ) : ℝ) * (δ * x)) ^ (σ + ((k + 1 : ℕ) : ℝ)) /
          ((δ * x) ^ (k + 1) * ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ (k + 2)) := hK
    _ ≤ ((2 : ℝ) ^ (2 * k + 4) * x ^ σ * x ^ (k + 1)) /
          ((δ * x) ^ (k + 1) * ((1 + |t|) / 3) ^ (k + 2)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = ((2 : ℝ) ^ (2 * k + 4) * (3 : ℝ) ^ (k + 2) * x ^ σ / δ ^ (k + 1)) / (1 + |t|) ^ (k + 2) := by
        rw [mul_pow, div_pow]
        field_simp [hx.ne', hδ0.ne', show (1 + |t|) ≠ 0 by linarith [abs_nonneg t] ]

/-- Local bound on `exp (w * logRegZeta s)` and `exp (w * logRegZeta s) - 1` for `‖s - 1‖ ≤ 1/4`. -/
private lemma exp_mul_logRegZeta_local_bd {M C_loc : ℝ} (hM : 1 ≤ M) (hCloc : 1 ≤ C_loc)
    (hlogLoc : ∀ s : ℂ, ‖s - 1‖ ≤ 1 / 4 → ‖logRegZeta s‖ ≤ C_loc * ‖s - 1‖)
    {w s : ℂ} (hw : ‖w‖ ≤ M) (hs : ‖s - 1‖ ≤ 1 / 4) :
    ‖Complex.exp (w * logRegZeta s)‖ ≤ Real.exp (M * C_loc) ∧
    ‖Complex.exp (w * logRegZeta s) - 1‖ ≤ Real.exp (M * C_loc) * (M * C_loc) * ‖s - 1‖ := by
  have hZ := hlogLoc s hs
  have hnorm_wz : ‖w * logRegZeta s‖ ≤ M * C_loc * ‖s - 1‖ := by
    rw [norm_mul]
    calc ‖w‖ * ‖logRegZeta s‖ ≤ M * (C_loc * ‖s - 1‖) := mul_le_mul hw hZ (norm_nonneg _) (by linarith)
      _ = M * C_loc * ‖s - 1‖ := by ring
  have hle1 : ‖w * logRegZeta s‖ ≤ M * C_loc := by
    calc ‖w * logRegZeta s‖ ≤ M * C_loc * ‖s - 1‖ := hnorm_wz
      _ ≤ M * C_loc * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = M * C_loc := mul_one _
  constructor
  · rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hle1)
  · set z : ℂ := w * logRegZeta s
    have hftc : Complex.exp z - 1 = ∫ t in (0 : ℝ)..1, z * Complex.exp ((t : ℂ) * z) := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ) * z)) (z * Complex.exp ((t : ℂ) * z)) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * z) z t := by
          simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
        exact h1.cexp.congr_deriv (mul_comm _ _)
      have hc : Continuous (fun t : ℝ => z * Complex.exp ((t : ℂ) * z)) :=
        continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).cexp)
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)).symm
    rw [hftc]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun t : ℝ => z * Complex.exp ((t : ℂ) * z)) (C := ‖z‖ * Real.exp (M * C_loc)) fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        rw [norm_mul, Complex.norm_exp]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
        calc ((t : ℂ) * z).re ≤ ‖(t : ℂ) * z‖ := Complex.re_le_norm _
          _ = t * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
          _ ≤ 1 * (M * C_loc) := mul_le_mul ht.2 hle1 (norm_nonneg _) zero_le_one
          _ = M * C_loc := one_mul _
    rw [sub_zero, abs_one, mul_one] at hbd
    calc ‖∫ t in (0 : ℝ)..1, z * Complex.exp ((t : ℂ) * z)‖
        ≤ ‖z‖ * Real.exp (M * C_loc) := hbd
      _ ≤ (M * C_loc * ‖s - 1‖) * Real.exp (M * C_loc) := mul_le_mul_of_nonneg_right hnorm_wz (Real.exp_pos _).le
      _ = Real.exp (M * C_loc) * (M * C_loc) * ‖s - 1‖ := by ring

/-- Linearity of `keyholeCut + keyholeBox` when `A = c * A₀ + A_err` and all three are continuous on `{σ₁ < s.re}`. -/
private lemma keyhole_linear_split {M σ₁ η' r : ℝ} (hM : 1 ≤ M) (hσ₁ : σ₁ < 1 - η')
    (hr0 : 0 < r) (h2r : 2 * r < η') {ξ c : ℂ} (hξ : ‖ξ‖ ≤ M)
    {A A₀ : ℂ → ℂ}
    (hA_cont : ContinuousOn A {s : ℂ | σ₁ < s.re})
    (hA₀_cont : ContinuousOn A₀ {s : ℂ | σ₁ < s.re}) :
    let A_err : ℂ → ℂ := fun s => A s - c * A₀ s
    let g : ℂ → ℂ := fun s => Complex.exp (-ξ * Complex.log (s - 1)) * A s
    let g₀ : ℂ → ℂ := fun s => Complex.exp (-ξ * Complex.log (s - 1)) * A₀ s
    let g_err : ℂ → ℂ := fun s => Complex.exp (-ξ * Complex.log (s - 1)) * A_err s
    keyholeCut A ξ η' r + keyholeBox g r =
      c * (keyholeCut A₀ ξ η' r + keyholeBox g₀ r) + (keyholeCut A_err ξ η' r + keyholeBox g_err r) := by
  intro A_err g g₀ g_err
  have hA_eq : ∀ s : ℂ, A s = c * A₀ s + A_err s := fun s => by dsimp only [A_err]; ring
  have hg_eq : ∀ s : ℂ, g s = c * g₀ s + g_err s := fun s => by dsimp only [g, g₀, g_err, A_err]; ring
  have hAerr_cont : ContinuousOn A_err {s : ℂ | σ₁ < s.re} :=
    hA_cont.sub (continuousOn_const.mul hA₀_cont)
  have hcut_sp : keyholeCut A ξ η' r = c * keyholeCut A₀ ξ η' r + keyholeCut A_err ξ η' r := by
    unfold keyholeCut
    have hsub_u : ∀ F : ℂ → ℂ, ContinuousOn F {s : ℂ | σ₁ < s.re} →
        IntervalIntegrable (fun u : ℝ => Complex.exp (-ξ * (Real.log u : ℂ)) * F (((1 - u : ℝ) : ℂ))) volume r η' := by
      intro F hFc
      have hc : ContinuousOn (fun u : ℝ => Complex.exp (-ξ * (Real.log u : ℂ)) * F (((1 - u : ℝ) : ℂ))) (Set.uIcc r η') := by
        rw [Set.uIcc_of_le (by linarith)]
        refine ContinuousOn.mul ?_ ?_
        · have hlog : ContinuousOn Real.log (Set.Icc r η') :=
            Real.continuousOn_log.mono fun u hu => ne_of_gt (lt_of_lt_of_le hr0 hu.1)
          exact ((Complex.continuous_ofReal.comp_continuousOn hlog).const_mul (-ξ)).cexp
        · exact hFc.comp (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn fun u hu => by
            change σ₁ < (((1 - u : ℝ) : ℂ)).re; simp; linarith [hu.2]
      exact hc.intervalIntegrable
    have hi0 := (hsub_u A₀ hA₀_cont).const_mul c
    have hi_err := hsub_u A_err hAerr_cont
    have hrew : (∫ u in r..η', Complex.exp (-ξ * (Real.log u : ℂ)) * A (((1 - u : ℝ) : ℂ))) =
        c * (∫ u in r..η', Complex.exp (-ξ * (Real.log u : ℂ)) * A₀ (((1 - u : ℝ) : ℂ))) +
        (∫ u in r..η', Complex.exp (-ξ * (Real.log u : ℂ)) * A_err (((1 - u : ℝ) : ℂ))) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi0 hi_err]
      refine intervalIntegral.integral_congr fun u _ => by rw [hA_eq]; ring
    rw [hrew]; ring
  have hbox_sp : keyholeBox g r = c * keyholeBox g₀ r + keyholeBox g_err r := by
    have hedge : ∀ (γ : ℝ → ℂ) (a b : ℝ), a ≤ b → Continuous γ →
        (∀ t ∈ Set.Icc a b, σ₁ < (γ t).re) →
        (∀ t ∈ Set.Ioo a b, γ t - 1 ∈ Complex.slitPlane) →
        (∀ t ∈ Set.Ioo a b, r ≤ ‖γ t - 1‖ ∧ ‖γ t - 1‖ ≤ 2 * r) →
        (∫ t in a..b, g (γ t)) = c * (∫ t in a..b, g₀ (γ t)) + (∫ t in a..b, g_err (γ t)) := by
      intro γ a b hab hγ hre_cc hslit hbd
      have hint_of : ∀ (F : ℂ → ℂ), ContinuousOn F {s : ℂ | σ₁ < s.re} →
          IntervalIntegrable (fun t : ℝ => Complex.exp (-ξ * Complex.log (γ t - 1)) * F (γ t)) volume a b := by
        intro F hFc
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        have hcont_oo : ContinuousOn (fun t : ℝ => Complex.exp (-ξ * Complex.log (γ t - 1)) * F (γ t)) (Set.Ioo a b) := by
          intro t ht
          have h1 : ContinuousAt (fun z : ℂ => Complex.exp (-ξ * Complex.log (z - 1))) (γ t) :=
            ((((Complex.hasDerivAt_log (hslit t ht)).continuousAt).comp (f := fun z : ℂ => z - 1)
              (continuous_id.sub continuous_const).continuousAt).const_mul (-ξ)).cexp
          have h2 : ContinuousAt F (γ t) :=
            hFc.continuousAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (hre_cc t (Set.Ioo_subset_Icc_self ht)))
          exact ((h1.mul h2).comp hγ.continuousAt).continuousWithinAt
        have hcomp : IsCompact (γ '' Set.Icc a b) := isCompact_Icc.image hγ
        have hsub : γ '' Set.Icc a b ⊆ {s : ℂ | σ₁ < s.re} := by
          rintro z ⟨t, ht, rfl⟩; exact hre_cc t ht
        obtain ⟨B_F, hBF⟩ := hcomp.exists_bound_of_continuousOn (hFc.mono hsub)
        let M_F : ℝ := max (r ^ (-ξ.re)) ((2 * r) ^ (-ξ.re)) * Real.exp (M * Real.pi) * max B_F 0
        have hint_oo : IntegrableOn (fun t : ℝ => Complex.exp (-ξ * Complex.log (γ t - 1)) * F (γ t)) (Set.Ioo a b) := by
          refine (integrableOn_const (C := M_F) (hs := measure_Ioo_lt_top.ne)).mono'
            (hcont_oo.aestronglyMeasurable measurableSet_Ioo) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hF_bd : ‖F (γ t)‖ ≤ max B_F 0 :=
            (hBF (γ t) ⟨t, Set.Ioo_subset_Icc_self ht, rfl⟩).trans (le_max_left _ _)
          have hge := (hbd t ht).1
          have hle := (hbd t ht).2
          have hpow : ‖γ t - 1‖ ^ (-ξ.re) ≤ max (r ^ (-ξ.re)) ((2 * r) ^ (-ξ.re)) := by
            rcases le_total (-ξ.re) 0 with h0 | h0
            · exact (Real.rpow_le_rpow_of_nonpos hr0 hge h0).trans (le_max_left _ _)
            · exact (Real.rpow_le_rpow (hr0.trans_le hge).le hle h0).trans (le_max_right _ _)
          have hexp_b : ‖Complex.exp (-ξ * Complex.log (γ t - 1))‖ ≤
              max (r ^ (-ξ.re)) ((2 * r) ^ (-ξ.re)) * Real.exp (M * Real.pi) := by
            rw [Complex.norm_exp]
            have hre_e : (-ξ * Complex.log (γ t - 1)).re = -ξ.re * Real.log ‖γ t - 1‖ + ξ.im * Complex.arg (γ t - 1) := by
              rw [mul_re, neg_re, neg_im, Complex.log_re, Complex.log_im]; ring
            rw [hre_e, Real.exp_add, show Real.exp (-ξ.re * Real.log ‖γ t - 1‖) = ‖γ t - 1‖ ^ (-ξ.re) by
              rw [Real.rpow_def_of_pos (hr0.trans_le hge), mul_comm] ]
            have him_e : ξ.im * Complex.arg (γ t - 1) ≤ M * Real.pi := by
              calc ξ.im * Complex.arg (γ t - 1) ≤ |ξ.im * Complex.arg (γ t - 1)| := le_abs_self _
                _ = |ξ.im| * |Complex.arg (γ t - 1)| := abs_mul _ _
                _ ≤ M * Real.pi := mul_le_mul ((Complex.abs_im_le_norm ξ).trans hξ) (Complex.abs_arg_le_pi _)
                    (abs_nonneg _) (by linarith)
            exact mul_le_mul hpow (Real.exp_le_exp.mpr him_e) (Real.exp_pos _).le
              (le_trans (Real.rpow_nonneg hr0.le _) (le_max_left _ _))
          rw [norm_mul]
          exact mul_le_mul hexp_b hF_bd (norm_nonneg _) (by positivity)
        unfold IntegrableOn at hint_oo ⊢
        rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hint_oo
      have hi0 : IntervalIntegrable (fun t : ℝ => g₀ (γ t)) volume a b := hint_of A₀ hA₀_cont
      have hi_err : IntervalIntegrable (fun t : ℝ => g_err (γ t)) volume a b := hint_of A_err hAerr_cont
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hi0.const_mul c) hi_err]
      exact intervalIntegral.integral_congr fun t _ => hg_eq (γ t)
    have hbot := hedge (fun x : ℝ => (x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) (1 - r) (1 + r) (by linarith)
      (Complex.continuous_ofReal.add continuous_const)
      (fun x hx => by simp; linarith [hx.1])
      (fun x _ => Or.inr (by simp; linarith))
      (fun x hx => ⟨by
        have h1 := Complex.abs_im_le_norm (((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) - 1)
        have him : (((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) - 1).im = -r := by simp
        rw [him, abs_neg, abs_of_pos hr0] at h1; exact h1, by
        calc ‖((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) - 1‖
            ≤ |(((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) - 1).re| + |(((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) - 1).im| :=
              Complex.norm_le_abs_re_add_abs_im _
          _ = |x - 1| + r := by simp [abs_of_pos hr0]
          _ ≤ 2 * r := by have : |x - 1| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩; linarith⟩)
    have hright := hedge (fun y : ℝ => ((1 + r : ℝ) : ℂ) + (y : ℂ) * Complex.I) (-r) r (by linarith)
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (fun y _ => by simp; linarith)
      (fun y _ => Or.inl (by simp; linarith))
      (fun y hy => ⟨by
        have h1 := Complex.abs_re_le_norm ((((1 + r : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1)
        have hre : ((((1 + r : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1).re = r := by simp
        rw [hre, abs_of_pos hr0] at h1; exact h1, by
        calc ‖(((1 + r : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1‖
            ≤ |((((1 + r : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1).re| + |((((1 + r : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1).im| :=
              Complex.norm_le_abs_re_add_abs_im _
          _ = r + |y| := by simp [abs_of_pos hr0]
          _ ≤ 2 * r := by have : |y| ≤ r := abs_le.mpr ⟨hy.1.le, hy.2.le⟩; linarith⟩)
    have htop := hedge (fun x : ℝ => (x : ℂ) + (r : ℂ) * Complex.I) (1 - r) (1 + r) (by linarith)
      (Complex.continuous_ofReal.add continuous_const)
      (fun x hx => by simp; linarith [hx.1])
      (fun x _ => Or.inr (by simp; linarith))
      (fun x hx => ⟨by
        have h1 := Complex.abs_im_le_norm (((x : ℂ) + (r : ℂ) * Complex.I) - 1)
        have him : (((x : ℂ) + (r : ℂ) * Complex.I) - 1).im = r := by simp
        rw [him, abs_of_pos hr0] at h1; exact h1, by
        calc ‖((x : ℂ) + (r : ℂ) * Complex.I) - 1‖
            ≤ |(((x : ℂ) + (r : ℂ) * Complex.I) - 1).re| + |(((x : ℂ) + (r : ℂ) * Complex.I) - 1).im| :=
              Complex.norm_le_abs_re_add_abs_im _
          _ = |x - 1| + r := by simp [abs_of_pos hr0]
          _ ≤ 2 * r := by have : |x - 1| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩; linarith⟩)
    have hlp := hedge (fun y : ℝ => ((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I) 0 r hr0.le
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (fun y _ => by simp; linarith)
      (fun y hy => Or.inr (by simp; linarith [hy.1]))
      (fun y hy => ⟨by
        have h1 := Complex.abs_re_le_norm ((((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1)
        have hre : ((((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1).re = -r := by simp
        rw [hre, abs_neg, abs_of_pos hr0] at h1; exact h1, by
        calc ‖(((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1‖
            ≤ |((((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1).re| + |((((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1).im| :=
              Complex.norm_le_abs_re_add_abs_im _
          _ = r + |y| := by simp [abs_of_pos hr0]
          _ ≤ 2 * r := by have : |y| ≤ r := abs_le.mpr ⟨by linarith [hy.1], hy.2.le⟩; linarith⟩)
    have hln := hedge (fun y : ℝ => ((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I) (-r) 0 (by linarith)
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (fun y _ => by simp; linarith)
      (fun y hy => Or.inr (by simp; linarith [hy.2]))
      (fun y hy => ⟨by
        have h1 := Complex.abs_re_le_norm ((((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1)
        have hre : ((((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1).re = -r := by simp
        rw [hre, abs_neg, abs_of_pos hr0] at h1; exact h1, by
        calc ‖(((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1‖
            ≤ |((((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1).re| + |((((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1).im| :=
              Complex.norm_le_abs_re_add_abs_im _
          _ = r + |y| := by simp [abs_of_pos hr0]
          _ ≤ 2 * r := by have : |y| ≤ r := abs_le.mpr ⟨hy.1.le, by linarith [hy.2]⟩; linarith⟩)
    unfold keyholeBox
    rw [hbot, hright, htop, hlp, hln]
    ring
  rw [hcut_sp, hbox_sp]; ring

/-- Local perturbation bound on `A_err s = exp(ξ logRegZeta s) H s K s - H 1 * X^s` for `s` on the keyhole. -/
private lemma partA_Aerr_local_bd {M C_loc X η η' r δ B_H : ℝ} {k : ℕ}
    (hM : 1 ≤ M) (hCloc : 1 ≤ C_loc)
    (hlogLoc : ∀ s : ℂ, ‖s - 1‖ ≤ 1 / 4 → ‖logRegZeta s‖ ≤ C_loc * ‖s - 1‖)
    (hX_pos : 0 < X) (hη14 : η ≤ 1 / 4) (hη'_eq : η' = η / 2)
    (h2r_lt : 2 * r < η') (hδ0 : 0 < δ) (h4kδ : 4 * ((k + 1 : ℕ) : ℝ) * δ ≤ 1)
    (hBH : 1 ≤ B_H) {ξ : ℂ} (hξ : ‖ξ‖ ≤ M) {H : ℂ → ℂ}
    (hH_bd : ∀ s : ℂ, 1 - η ≤ s.re → ‖H s‖ ≤ B_H)
    (hH_lip : ∀ s : ℂ, ‖s - 1‖ ≤ η → ‖H s - H 1‖ ≤ B_H * ‖s - 1‖) :
    let C_loc_A : ℝ := Real.exp (M * C_loc) * (M * C_loc + 2) * (2 * ((k + 1 : ℕ) : ℝ) + 2)
    let A_err : ℂ → ℂ := fun s =>
      Complex.exp (ξ * logRegZeta s) * H s * iterKernel k X (δ * X) s - H 1 * (X : ℂ) ^ s
    ∀ s : ℂ, 1 - η' ≤ s.re → s.re ≤ 1 + r → |s.im| ≤ r →
      ‖A_err s‖ ≤ ((C_loc_A * B_H) * ‖s - 1‖ + (C_loc_A * B_H * δ)) * X ^ s.re := by
  intro C_loc_A A_err s hs1 hs2 him
  have hs_dist : ‖s - 1‖ ≤ η := by
    calc ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im (s - 1)
      _ = |s.re - 1| + |s.im| := by simp
      _ ≤ η' + r := add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) him
      _ ≤ η := by linarith
  have hs14 : ‖s - 1‖ ≤ 1 / 4 := hs_dist.trans hη14
  have hs_re_lo : 1 / 2 ≤ s.re := by linarith
  have hs_re_hi : s.re ≤ 2 := by linarith
  have hs_norm_ge : 1 / 2 ≤ ‖s‖ := hs_re_lo.trans (Complex.re_le_norm s)
  have hs_ne : s ≠ 0 := norm_pos_iff.mp (by linarith)
  have hEZ := exp_mul_logRegZeta_local_bd hM hCloc hlogLoc hξ hs14
  have hH1 : ‖H 1‖ ≤ B_H := hH_bd 1 (by simp; linarith)
  have hHs : ‖H s‖ ≤ B_H := hH_bd s (by linarith)
  have hHdiff : ‖H s - H 1‖ ≤ B_H * ‖s - 1‖ := hH_lip s hs_dist
  have hK_diff : ‖iterKernel k X (δ * X) s - (X : ℂ) ^ s‖ ≤
      (2 * ((k + 1 : ℕ) : ℝ) * δ + 2 * ‖s - 1‖) * X ^ s.re := by
    have h1 := norm_iterKernel_sub_main_le k hX_pos (mul_pos hδ0 hX_pos)
      (by nlinarith) hs_re_lo hs_re_hi
    have hX_pow_eq : (δ * X) * X ^ (s.re - 1) = δ * X ^ s.re := by
      have hxp : X * X ^ (s.re - 1) = X ^ s.re := by
        conv_rhs => rw [show s.re = 1 + (s.re - 1) by ring, Real.rpow_add hX_pos, Real.rpow_one]
      rw [mul_assoc, hxp]
    have h1' : ‖iterKernel k X (δ * X) s - (X : ℂ) ^ s / s‖ ≤ 2 * ((k + 1 : ℕ) : ℝ) * δ * X ^ s.re := by
      calc ‖iterKernel k X (δ * X) s - (X : ℂ) ^ s / s‖
          ≤ 2 * ((k + 1 : ℕ) : ℝ) * (δ * X) * X ^ (s.re - 1) := h1
        _ = 2 * ((k + 1 : ℕ) : ℝ) * ((δ * X) * X ^ (s.re - 1)) := by ring
        _ = 2 * ((k + 1 : ℕ) : ℝ) * δ * X ^ s.re := by rw [hX_pow_eq]; ring
    have h2 : ‖(X : ℂ) ^ s / s - (X : ℂ) ^ s‖ ≤ 2 * ‖s - 1‖ * X ^ s.re := by
      rw [show (X : ℂ) ^ s / s - (X : ℂ) ^ s = (X : ℂ) ^ s * (1 - s) / s by field_simp [hs_ne],
        norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, norm_sub_rev]
      rw [div_le_iff₀ (by linarith : 0 < ‖s‖)]
      have : 0 ≤ X ^ s.re * ‖s - 1‖ := mul_nonneg (Real.rpow_pos_of_pos hX_pos _).le (norm_nonneg _)
      nlinarith
    have htri := norm_add_le (iterKernel k X (δ * X) s - (X : ℂ) ^ s / s) ((X : ℂ) ^ s / s - (X : ℂ) ^ s)
    have hsum : (iterKernel k X (δ * X) s - (X : ℂ) ^ s / s) + ((X : ℂ) ^ s / s - (X : ℂ) ^ s) =
        iterKernel k X (δ * X) s - (X : ℂ) ^ s := by ring
    rw [hsum] at htri
    linarith
  have hK_bd_s : ‖iterKernel k X (δ * X) s‖ ≤ (2 * ((k + 1 : ℕ) : ℝ) + 2) * X ^ s.re := by
    have htri := norm_add_le (iterKernel k X (δ * X) s - (X : ℂ) ^ s) ((X : ℂ) ^ s)
    rw [sub_add_cancel, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos] at htri
    have hδ1 : δ ≤ 1 := by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
    have hXnn : 0 ≤ X ^ s.re := (Real.rpow_pos_of_pos hX_pos _).le
    have h1' : (2 * ((k + 1 : ℕ) : ℝ) * δ + 2 * ‖s - 1‖) * X ^ s.re ≤
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * X ^ s.re := by
      refine mul_le_mul_of_nonneg_right ?_ hXnn
      nlinarith
    linarith
  have hdecomp : A_err s =
      (Complex.exp (ξ * logRegZeta s) - 1) * H s * iterKernel k X (δ * X) s +
      (H s - H 1) * iterKernel k X (δ * X) s +
      H 1 * (iterKernel k X (δ * X) s - (X : ℂ) ^ s) := by
    dsimp only [A_err]; ring
  rw [hdecomp]
  have ht1 : ‖(Complex.exp (ξ * logRegZeta s) - 1) * H s * iterKernel k X (δ * X) s‖ ≤
      Real.exp (M * C_loc) * (M * C_loc) * (2 * ((k + 1 : ℕ) : ℝ) + 2) * B_H * ‖s - 1‖ * X ^ s.re := by
    rw [norm_mul, norm_mul]
    calc _ ≤ (Real.exp (M * C_loc) * (M * C_loc) * ‖s - 1‖) * B_H * ((2 * ((k + 1 : ℕ) : ℝ) + 2) * X ^ s.re) :=
          mul_le_mul (mul_le_mul hEZ.2 hHs (norm_nonneg _) (by positivity)) hK_bd_s (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have ht2 : ‖(H s - H 1) * iterKernel k X (δ * X) s‖ ≤
      (2 * ((k + 1 : ℕ) : ℝ) + 2) * B_H * ‖s - 1‖ * X ^ s.re := by
    rw [norm_mul]
    calc _ ≤ (B_H * ‖s - 1‖) * ((2 * ((k + 1 : ℕ) : ℝ) + 2) * X ^ s.re) :=
          mul_le_mul hHdiff hK_bd_s (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have ht3 : ‖H 1 * (iterKernel k X (δ * X) s - (X : ℂ) ^ s)‖ ≤
      (2 * ((k + 1 : ℕ) : ℝ) + 2) * B_H * (‖s - 1‖ + δ) * X ^ s.re := by
    rw [norm_mul]
    calc _ ≤ B_H * ((2 * ((k + 1 : ℕ) : ℝ) * δ + 2 * ‖s - 1‖) * X ^ s.re) :=
          mul_le_mul hH1 hK_diff (norm_nonneg _) (by linarith)
      _ ≤ B_H * ((2 * ((k + 1 : ℕ) : ℝ) + 2) * (‖s - 1‖ + δ) * X ^ s.re) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hX_pos _).le) (by linarith)
          have hkp : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
          nlinarith [norm_nonneg (s - 1)]
      _ = _ := by ring
  have htri := (norm_add_le
      ((Complex.exp (ξ * logRegZeta s) - 1) * H s * iterKernel k X (δ * X) s +
        (H s - H 1) * iterKernel k X (δ * X) s)
      (H 1 * (iterKernel k X (δ * X) s - (X : ℂ) ^ s))).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hE1 : (1 : ℝ) ≤ Real.exp (M * C_loc) := Real.one_le_exp (by positivity)
  have h1' : ‖s - 1‖ ≤ ‖s - 1‖ + δ := by linarith
  have hXnn : 0 ≤ X ^ s.re := (Real.rpow_pos_of_pos hX_pos _).le
  have a1 : Real.exp (M * C_loc) * (M * C_loc) * (2 * ((k + 1 : ℕ) : ℝ) + 2) * B_H * ‖s - 1‖ * X ^ s.re ≤
      Real.exp (M * C_loc) * (M * C_loc) * (2 * ((k + 1 : ℕ) : ℝ) + 2) * B_H * (‖s - 1‖ + δ) * X ^ s.re :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' (by positivity)) hXnn
  have a2 : (2 * ((k + 1 : ℕ) : ℝ) + 2) * B_H * ‖s - 1‖ * X ^ s.re ≤
      Real.exp (M * C_loc) * (2 * ((k + 1 : ℕ) : ℝ) + 2) * B_H * (‖s - 1‖ + δ) * X ^ s.re := by
    have hstep1 : (2 * ((k + 1 : ℕ) : ℝ) + 2) * B_H * ‖s - 1‖ * X ^ s.re ≤
        (2 * ((k + 1 : ℕ) : ℝ) + 2) * B_H * (‖s - 1‖ + δ) * X ^ s.re :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' (by positivity)) hXnn
    calc _ ≤ 1 * ((2 * ((k + 1 : ℕ) : ℝ) + 2) * B_H * (‖s - 1‖ + δ) * X ^ s.re) := by simpa only [one_mul] using hstep1
      _ ≤ Real.exp (M * C_loc) * ((2 * ((k + 1 : ℕ) : ℝ) + 2) * B_H * (‖s - 1‖ + δ) * X ^ s.re) :=
          mul_le_mul_of_nonneg_right hE1 (by positivity)
      _ = _ := by ring
  have a3 : (2 * ((k + 1 : ℕ) : ℝ) + 2) * B_H * (‖s - 1‖ + δ) * X ^ s.re ≤
      Real.exp (M * C_loc) * (2 * ((k + 1 : ℕ) : ℝ) + 2) * B_H * (‖s - 1‖ + δ) * X ^ s.re := by
    calc _ = 1 * ((2 * ((k + 1 : ℕ) : ℝ) + 2) * B_H * (‖s - 1‖ + δ) * X ^ s.re) := (one_mul _).symm
      _ ≤ Real.exp (M * C_loc) * ((2 * ((k + 1 : ℕ) : ℝ) + 2) * B_H * (‖s - 1‖ + δ) * X ^ s.re) :=
          mul_le_mul_of_nonneg_right hE1 (by positivity)
      _ = _ := by ring
  calc ‖(Complex.exp (ξ * logRegZeta s) - 1) * H s * iterKernel k X (δ * X) s +
          (H s - H 1) * iterKernel k X (δ * X) s +
          H 1 * (iterKernel k X (δ * X) s - (X : ℂ) ^ s)‖
      ≤ Real.exp (M * C_loc) * (M * C_loc) * (2 * ((k + 1 : ℕ) : ℝ) + 2) * B_H * (‖s - 1‖ + δ) * X ^ s.re +
        Real.exp (M * C_loc) * (2 * ((k + 1 : ℕ) : ℝ) + 2) * B_H * (‖s - 1‖ + δ) * X ^ s.re +
        Real.exp (M * C_loc) * (2 * ((k + 1 : ℕ) : ℝ) + 2) * B_H * (‖s - 1‖ + δ) * X ^ s.re := by linarith
    _ = ((C_loc_A * B_H) * ‖s - 1‖ + (C_loc_A * B_H * δ)) * X ^ s.re := by dsimp only [C_loc_A]; ring

/-- Part A helper: main Selberg-Delange contour asymptotic. -/
private lemma selberg_delange_partA
    {M C_z C_loc C_t C_p A_req X σ₀ B_H : ℝ} {k : ℕ}
    (hM : 1 ≤ M) (hCz : 1 ≤ C_z) (hCloc : 1 ≤ C_loc) (hCt : 1 ≤ C_t) (hCp : 1 ≤ C_p)
    (hlogZ : ∀ σ t : ℝ, 3 / 4 ≤ σ → σ ≤ 2 → ‖logRegZeta (⟨σ, t⟩ : ℂ)‖ ≤ C_z * Real.log (4 + 2 * |t|))
    (hlogLoc : ∀ s : ℂ, ‖s - 1‖ ≤ 1 / 4 → ‖logRegZeta s‖ ≤ C_loc * ‖s - 1‖)
    (hmain_t : ∀ (X η : ℝ), Real.exp 4 ≤ X →
      let L : ℝ := Real.log X
      let r : ℝ := 1 / L
      2 * r < η → η ≤ 1 / 4 → ∀ ξ : ℂ, ‖ξ‖ ≤ M →
      let g₀ : ℂ → ℂ := fun s => Complex.exp (-ξ * Complex.log (s - 1)) * (X : ℂ) ^ s
      let A₀ : ℂ → ℂ := fun s => (X : ℂ) ^ s
      ‖(keyholeCut A₀ ξ η r + keyholeBox g₀ r) / (2 * (Real.pi : ℂ) * Complex.I) -
        (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log L : ℂ)) / Complex.Gamma ξ‖ ≤
        C_t * X * Real.exp ((ξ.re - 1) * Real.log L) * Real.exp (-(η * L) / 2))
    (hpert : ∀ (X η B_lin B_const : ℝ), Real.exp 4 ≤ X →
      let L : ℝ := Real.log X
      let r : ℝ := 1 / L
      2 * r < η → η ≤ 1 / 4 → 0 ≤ B_lin → 0 ≤ B_const →
      ∀ (ξ : ℂ), ‖ξ‖ ≤ M →
      ∀ (A_err : ℂ → ℂ),
        (∀ s : ℂ, 1 - η ≤ s.re → s.re ≤ 1 + r → |s.im| ≤ r →
          ‖A_err s‖ ≤ (B_lin * ‖s - 1‖ + B_const) * X ^ s.re) →
        let g_err : ℂ → ℂ := fun s => Complex.exp (-ξ * Complex.log (s - 1)) * A_err s
        ‖(keyholeCut A_err ξ η r + keyholeBox g_err r) / (2 * (Real.pi : ℂ) * Complex.I)‖ ≤
          C_p * X * (B_lin * Real.exp ((ξ.re - 2) * Real.log L) +
            B_const * Real.exp ((ξ.re - 1) * Real.log L)))
    (hk_ge : (C_z + 1) * M + 2 ≤ (k + 2 : ℝ))
    (hAreq : 2 ≤ A_req)
    (hX_e4 : Real.exp 4 ≤ X) (hX_pos : 0 < X)
    (hL_pos : 0 < Real.log X) (hL_100 : 100 ≤ Real.log X)
    (hη0 : 0 < 1 / Real.log (2 * Real.log X)) (hη14 : 1 / Real.log (2 * Real.log X) ≤ 1 / 4)
    (h2r_lt : 2 * (1 / Real.log X) < (1 / Real.log (2 * Real.log X)) / 2)
    (hδ0 : 0 < (Real.log X) ^ (-(2 * M + 4)))
    (hδ_le_r : (Real.log X) ^ (-(2 * M + 4)) ≤ 1 / Real.log X)
    (h4kδ : 4 * ((k + 1 : ℕ) : ℝ) * (Real.log X) ^ (-(2 * M + 4)) ≤ 1)
    (h1η'_pow : (1 / ((1 / Real.log (2 * Real.log X)) / 2)) ^ M ≤ (4 : ℝ) ^ M * (Real.log (Real.log X)) ^ M)
    (hdec_half : Real.exp (-(((1 / Real.log (2 * Real.log X)) / 2) * Real.log X) / 2) ≤ (Real.log X) ^ (-(A_req / 2)))
    (hXη'_dec : X ^ (1 - (1 / Real.log (2 * Real.log X)) / 2) / ((Real.log X) ^ (-(2 * M + 4))) ^ (k + 1) ≤
      X * (Real.log X) ^ (-M - 2))
    (hll_M_ge1 : 1 ≤ (Real.log (Real.log X)) ^ M)
    (hσ₀ : σ₀ < 1 - 1 / Real.log (2 * Real.log X)) (hBH : 1 ≤ B_H)
    {ξ : ℂ} (hξ : ‖ξ‖ ≤ M) {H : ℂ → ℂ}
    (hH_diff : DifferentiableOn ℂ H {s : ℂ | σ₀ < s.re})
    (hH_bd : ∀ s : ℂ, 1 - 1 / Real.log (2 * Real.log X) ≤ s.re → ‖H s‖ ≤ B_H)
    (hH_lip : ∀ s : ℂ, ‖s - 1‖ ≤ 1 / Real.log (2 * Real.log X) → ‖H s - H 1‖ ≤ B_H * ‖s - 1‖) :
    let L : ℝ := Real.log X
    let δ : ℝ := L ^ (-(2 * M + 4))
    let C_vert0 : ℝ := Real.exp (M * Real.pi) * (4 : ℝ) ^ M * (4 : ℝ) ^ ((C_z + 1) * M) *
      ((2 : ℝ) ^ (2 * k + 4) * (3 : ℝ) ^ (k + 2))
    let C_loc_A : ℝ := Real.exp (M * C_loc) * (M * C_loc + 2) * (2 * ((k + 1 : ℕ) : ℝ) + 2)
    ‖(1 / (2 * Real.pi)) • (∫ t : ℝ,
        zetaPow ξ (2 + (t : ℂ) * Complex.I) * H (2 + (t : ℂ) * Complex.I) *
          iterKernel k X (δ * X) (2 + (t : ℂ) * Complex.I)) -
      (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log L : ℂ)) * H 1 / Complex.Gamma ξ‖ ≤
      (C_vert0 + C_t + 2 * C_p * C_loc_A) * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) * (Real.log L) ^ M := by
  intro L δ C_vert0 C_loc_A
  let η : ℝ := 1 / Real.log (2 * L)
  let η' : ℝ := η / 2
  let r : ℝ := 1 / L
  have hη0' : 0 < η := hη0
  have hη14' : η ≤ 1 / 4 := hη14
  have h2r' : 2 * r < η' := h2r_lt
  have hδr' : δ ≤ r := hδ_le_r
  have hη'0 : 0 < η' := by dsimp only [η']; linarith
  have hη'14 : η' ≤ 1 / 4 := by dsimp only [η']; linarith
  have hσ₀' : σ₀ < 1 - η' := by dsimp only [η']; linarith
  have hr0 : 0 < r := by dsimp only [r]; positivity
  have hL_rpow_eq : ∀ α : ℝ, L ^ α = Real.exp (α * Real.log L) := fun α => by
    rw [Real.rpow_def_of_pos hL_pos, mul_comm]
  have hH_bd' : ∀ s : ℂ, 1 - η' ≤ s.re → ‖H s‖ ≤ B_H := fun s hs => hH_bd s (by dsimp only [η', η] at hs; linarith)
  have hK_bd : ∀ σ t : ℝ, 1 - η' ≤ σ → σ ≤ 2 →
      ‖iterKernel k X (δ * X) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        ((2 : ℝ) ^ (2 * k + 4) * (3 : ℝ) ^ (k + 2) * X ^ σ / δ ^ (k + 1)) / (1 + |t|) ^ (k + 2) :=
    fun σ t hσ1 hσ2 => norm_iterKernel_vertical_bd k hX_pos hδ0 (by linarith) (by dsimp only [η', η] at hσ1; linarith) hσ2
  have hK_bd_unif : ∀ σ t : ℝ, 1 - η' ≤ σ → σ ≤ 2 →
      ‖iterKernel k X (δ * X) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        ((2 : ℝ) ^ (2 * k + 4) * (3 : ℝ) ^ (k + 2) * X ^ (2 : ℝ) / δ ^ (k + 1)) / (1 + |t|) ^ (k + 2) := by
    intro σ t hσ1 hσ2
    refine (hK_bd σ t hσ1 hσ2).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (4 : ℝ)]) hσ2
  have hshift := contour_shift_keyhole hCz hM hlogZ hξ hσ₀' hη'0 hη'14 hr0 (by linarith) (by linarith) (by positivity)
    hk_ge hH_diff hH_bd' (differentiableOn_iterKernel k hX_pos (mul_pos hδ0 hX_pos)) hK_bd_unif
  have hL_tight : ‖(1 / (2 * Real.pi)) • (∫ t : ℝ,
      zetaPow ξ (((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        H (((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        iterKernel k X (δ * X) (((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      C_vert0 * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) * (Real.log L) ^ M := by
    have hint_L := hshift.2.1
    let C_L : ℝ := Real.exp (M * Real.pi) * (1 / η') ^ M * (4 : ℝ) ^ ((C_z + 1) * M) * B_H *
      ((2 : ℝ) ^ (2 * k + 4) * (3 : ℝ) ^ (k + 2) * X ^ (1 - η') / δ ^ (k + 1))
    have h1 : ‖∫ t : ℝ, zetaPow ξ (((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          H (((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          iterKernel k X (δ * X) (((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        ∫ t : ℝ, C_L * (1 + t ^ 2)⁻¹ := by
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono hint_L.norm (integrable_inv_one_add_sq.const_mul C_L) fun t => ?_)
      rw [norm_mul, norm_mul]
      have hdist : η' ≤ ‖((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1‖ := by
        have h' := Complex.abs_re_le_norm (((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1)
        have hre : (((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1).re = -η' := by simp
        rw [hre, abs_neg, abs_of_pos hη'0] at h'; exact h'
      have hZ := norm_zetaPow_away_one_le hCz hM hlogZ hξ (by dsimp only [η', η]; linarith) (by linarith) hη'0 hη'14 hdist
      have hH := hH_bd' (((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I) (by simp)
      have hK := hK_bd (1 - η') t le_rfl (by linarith)
      have hrat := rpow_div_one_add_abs_le (A := (C_z + 1) * M) (by positivity) hk_ge t
      calc _ ≤ (Real.exp (M * Real.pi) * (1 / η') ^ M * (4 + 2 * |t|) ^ ((C_z + 1) * M)) * B_H *
            (((2 : ℝ) ^ (2 * k + 4) * (3 : ℝ) ^ (k + 2) * X ^ (1 - η') / δ ^ (k + 1)) / (1 + |t|) ^ (k + 2)) :=
          mul_le_mul (mul_le_mul hZ hH (norm_nonneg _) (by positivity)) hK (norm_nonneg _) (by positivity)
        _ = Real.exp (M * Real.pi) * (1 / η') ^ M * B_H *
              ((2 : ℝ) ^ (2 * k + 4) * (3 : ℝ) ^ (k + 2) * X ^ (1 - η') / δ ^ (k + 1)) *
              ((4 + 2 * |t|) ^ ((C_z + 1) * M) / (1 + |t|) ^ (k + 2)) := by ring
        _ ≤ Real.exp (M * Real.pi) * (1 / η') ^ M * B_H *
              ((2 : ℝ) ^ (2 * k + 4) * (3 : ℝ) ^ (k + 2) * X ^ (1 - η') / δ ^ (k + 1)) *
              ((4 : ℝ) ^ ((C_z + 1) * M) * (1 + t ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = C_L * (1 + t ^ 2)⁻¹ := by dsimp only [C_L]; ring
    rw [integral_const_mul, integral_univ_inv_one_add_sq] at h1
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hξ_ge : -M - 2 ≤ ξ.re - 2 := by
      have := Complex.abs_re_le_norm ξ; linarith [(abs_le.mp (this.trans hξ)).1]
    have hLpow_le : L ^ (-M - 2) ≤ L ^ (ξ.re - 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) hξ_ge
    rw [← hL_rpow_eq]
    calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ, _‖
        ≤ (1 / (2 * Real.pi)) * (C_L * Real.pi) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C_L / 2 := by field_simp [Real.pi_pos.ne']
      _ ≤ C_L := by
          have hCL_nn : 0 ≤ C_L := by dsimp only [C_L]; positivity
          linarith
      _ = Real.exp (M * Real.pi) * (4 : ℝ) ^ ((C_z + 1) * M) *
            ((2 : ℝ) ^ (2 * k + 4) * (3 : ℝ) ^ (k + 2)) * B_H * (1 / η') ^ M * (X ^ (1 - η') / δ ^ (k + 1)) := by
          dsimp only [C_L]; ring
      _ ≤ Real.exp (M * Real.pi) * (4 : ℝ) ^ ((C_z + 1) * M) *
            ((2 : ℝ) ^ (2 * k + 4) * (3 : ℝ) ^ (k + 2)) * B_H * ((4 : ℝ) ^ M * (Real.log L) ^ M) *
            (X * L ^ (ξ.re - 2)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1η'_pow (by positivity))
            (hXη'_dec.trans (mul_le_mul_of_nonneg_left hLpow_le hX_pos.le)) (by positivity) (by positivity)
      _ = C_vert0 * B_H * X * L ^ (ξ.re - 2) * (Real.log L) ^ M := by dsimp only [C_vert0]; ring
  let A : ℂ → ℂ := fun s => Complex.exp (ξ * logRegZeta s) * H s * iterKernel k X (δ * X) s
  let g : ℂ → ℂ := fun s => zetaPow ξ s * H s * iterKernel k X (δ * X) s
  let A₀ : ℂ → ℂ := fun s => (X : ℂ) ^ s
  let g₀ : ℂ → ℂ := fun s => Complex.exp (-ξ * Complex.log (s - 1)) * A₀ s
  let A_err : ℂ → ℂ := fun s => A s - H 1 * A₀ s
  let g_err : ℂ → ℂ := fun s => Complex.exp (-ξ * Complex.log (s - 1)) * A_err s
  have hAerr_bd' := partA_Aerr_local_bd hM hCloc hlogLoc hX_pos hη14 rfl h2r_lt hδ0 h4kδ hBH hξ hH_bd hH_lip
  have hkey_split : keyholeCut A ξ η' r + keyholeBox g r =
      H 1 * (keyholeCut A₀ ξ η' r + keyholeBox g₀ r) + (keyholeCut A_err ξ η' r + keyholeBox g_err r) := by
    have hA_cont : ContinuousOn A {s : ℂ | max (1 / 2) σ₀ < s.re} := by
      intro s hs
      have h1 := (hasDerivAt_logRegZeta (lt_of_le_of_lt (le_max_left (1 / 2) σ₀) hs)).differentiableAt.const_mul ξ |>.cexp.continuousAt
      have h2 := (hH_diff.continuousOn.continuousAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (lt_of_le_of_lt (le_max_right (1 / 2) σ₀) hs)))
      have h3 := ((differentiableOn_iterKernel k hX_pos (mul_pos hδ0 hX_pos)).continuousOn.continuousAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (lt_of_le_of_lt (le_max_left (1 / 2) σ₀) hs))))
      exact ((h1.mul h2).mul h3).continuousWithinAt
    have hA₀_cont : Continuous A₀ := by
      have heq : A₀ = fun s : ℂ => Complex.exp ((Real.log X : ℂ) * s) := by
        funext s; dsimp only [A₀]; rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hX_pos.ne'),
          ← Complex.ofReal_log hX_pos.le]
      rw [heq]
      exact (continuous_const.mul continuous_id).cexp
    have hg_rew : g = fun s => Complex.exp (-ξ * Complex.log (s - 1)) * A s := by
      funext s; dsimp only [g, A]; unfold zetaPow
      rw [mul_sub, Complex.exp_sub, show Complex.exp (ξ * logRegZeta s) / Complex.exp (ξ * Complex.log (s - 1)) =
          Complex.exp (-ξ * Complex.log (s - 1)) * Complex.exp (ξ * logRegZeta s) by
        rw [neg_mul, Complex.exp_neg, div_eq_mul_inv, mul_comm] ]
      ring
    rw [hg_rew]
    exact keyhole_linear_split hM (max_lt (by dsimp only [η', η]; linarith) hσ₀') hr0 h2r_lt hξ hA_cont hA₀_cont.continuousOn
  have hmain := hmain_t X η' hX_e4 h2r_lt hη'14 ξ hξ
  have hpe_raw := hpert X η' (C_loc_A * B_H) (C_loc_A * B_H * δ) hX_e4 h2r_lt hη'14
    (by positivity) (by positivity) ξ hξ A_err hAerr_bd'
  have hpe : ‖(keyholeCut A_err ξ η' r + keyholeBox g_err r) / (2 * (Real.pi : ℂ) * Complex.I)‖ ≤
      (2 * C_p * C_loc_A) * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) := by
    have hδ_exp : δ * Real.exp ((ξ.re - 1) * Real.log L) ≤ Real.exp ((ξ.re - 2) * Real.log L) := by
      rw [← hL_rpow_eq, ← hL_rpow_eq]
      have hδL : δ ≤ L⁻¹ := by simpa only [r, one_div] using hδr'
      calc δ * L ^ (ξ.re - 1) ≤ L⁻¹ * L ^ (ξ.re - 1) :=
            mul_le_mul_of_nonneg_right hδL (Real.rpow_nonneg hL_pos.le _)
        _ = L ^ (ξ.re - 2) := by
            rw [show ξ.re - 2 = -1 + (ξ.re - 1) by ring, Real.rpow_add hL_pos, Real.rpow_neg_one]
    have hsum_le : (C_loc_A * B_H) * Real.exp ((ξ.re - 2) * Real.log L) +
        (C_loc_A * B_H * δ) * Real.exp ((ξ.re - 1) * Real.log L) ≤
        (2 * C_loc_A * B_H) * Real.exp ((ξ.re - 2) * Real.log L) := by
      have hcl : 0 ≤ C_loc_A * B_H := by positivity
      calc _ = (C_loc_A * B_H) * (Real.exp ((ξ.re - 2) * Real.log L) + δ * Real.exp ((ξ.re - 1) * Real.log L)) := by ring
        _ ≤ (C_loc_A * B_H) * (Real.exp ((ξ.re - 2) * Real.log L) + Real.exp ((ξ.re - 2) * Real.log L)) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hδ_exp) hcl
        _ = (2 * C_loc_A * B_H) * Real.exp ((ξ.re - 2) * Real.log L) := by ring
    calc _ ≤ C_p * X * ((C_loc_A * B_H) * Real.exp ((ξ.re - 2) * Real.log L) +
          (C_loc_A * B_H * δ) * Real.exp ((ξ.re - 1) * Real.log L)) := hpe_raw
      _ ≤ C_p * X * ((2 * C_loc_A * B_H) * Real.exp ((ξ.re - 2) * Real.log L)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (2 * C_p * C_loc_A) * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) := by ring
  have hH1 : ‖H 1‖ ≤ B_H := hH_bd 1 (by rw [one_re]; linarith)
  have htail_le : C_t * B_H * X * Real.exp ((ξ.re - 1) * Real.log L) * Real.exp (-(η' * L) / 2) ≤
      C_t * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) := by
    rw [← hL_rpow_eq, ← hL_rpow_eq]
    have h1 : L ^ (ξ.re - 1) * Real.exp (-(η' * L) / 2) ≤ L ^ (ξ.re - 2) := by
      calc L ^ (ξ.re - 1) * Real.exp (-(η' * L) / 2)
          ≤ L ^ (ξ.re - 1) * L ^ (-(A_req / 2)) := mul_le_mul_of_nonneg_left hdec_half (Real.rpow_nonneg hL_pos.le _)
        _ = L ^ (ξ.re - 1 - A_req / 2) := by rw [← Real.rpow_add hL_pos, ← sub_eq_add_neg]
        _ ≤ L ^ (ξ.re - 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc C_t * B_H * X * L ^ (ξ.re - 1) * Real.exp (-(η' * L) / 2)
        = (C_t * B_H * X) * (L ^ (ξ.re - 1) * Real.exp (-(η' * L) / 2)) := by ring
      _ ≤ (C_t * B_H * X) * L ^ (ξ.re - 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  rw [hshift.2.2.1, hkey_split, add_div]
  have hrew : (1 / (2 * Real.pi)) • (∫ t : ℝ, g (((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
      (H 1 * (keyholeCut A₀ ξ η' r + keyholeBox g₀ r) / (2 * (Real.pi : ℂ) * Complex.I) +
        (keyholeCut A_err ξ η' r + keyholeBox g_err r) / (2 * (Real.pi : ℂ) * Complex.I)) -
      (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log L : ℂ)) * H 1 / Complex.Gamma ξ =
      (1 / (2 * Real.pi)) • (∫ t : ℝ, g (((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
      H 1 * ((keyholeCut A₀ ξ η' r + keyholeBox g₀ r) / (2 * (Real.pi : ℂ) * Complex.I) -
        (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log L : ℂ)) / Complex.Gamma ξ) +
      (keyholeCut A_err ξ η' r + keyholeBox g_err r) / (2 * (Real.pi : ℂ) * Complex.I) := by ring
  rw [hrew]
  have htri := (norm_add_le
      ((1 / (2 * Real.pi)) • (∫ t : ℝ, g (((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
        H 1 * ((keyholeCut A₀ ξ η' r + keyholeBox g₀ r) / (2 * (Real.pi : ℂ) * Complex.I) -
          (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log L : ℂ)) / Complex.Gamma ξ))
      ((keyholeCut A_err ξ η' r + keyholeBox g_err r) / (2 * (Real.pi : ℂ) * Complex.I))).trans
      (add_le_add (norm_add_le _ _) le_rfl)
  have hm_bd : ‖H 1 * ((keyholeCut A₀ ξ η' r + keyholeBox g₀ r) / (2 * (Real.pi : ℂ) * Complex.I) -
      (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log L : ℂ)) / Complex.Gamma ξ)‖ ≤
      C_t * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) := by
    rw [norm_mul]
    calc ‖H 1‖ * _ ≤ B_H * (C_t * X * Real.exp ((ξ.re - 1) * Real.log L) * Real.exp (-(η' * L) / 2)) :=
          mul_le_mul hH1 hmain (norm_nonneg _) (by linarith)
      _ = C_t * B_H * X * Real.exp ((ξ.re - 1) * Real.log L) * Real.exp (-(η' * L) / 2) := by ring
      _ ≤ _ := htail_le
  have hE_nn : 0 ≤ B_H * X * Real.exp ((ξ.re - 2) * Real.log L) := by positivity
  calc _ ≤ C_vert0 * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) * (Real.log L) ^ M +
            C_t * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) * (Real.log L) ^ M +
            (2 * C_p * C_loc_A) * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) * (Real.log L) ^ M := by
          have h1' : C_t * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) ≤
              C_t * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) * (Real.log L) ^ M :=
            le_mul_of_one_le_right (by positivity) hll_M_ge1
          have h2' : (2 * C_p * C_loc_A) * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) ≤
              (2 * C_p * C_loc_A) * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) * (Real.log L) ^ M :=
            le_mul_of_one_le_right (by dsimp only [C_loc_A]; positivity) hll_M_ge1
          linarith
    _ = (C_vert0 + C_t + 2 * C_p * C_loc_A) * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) * (Real.log L) ^ M := by ring

/-- Vertical decay bound for `iterKernel k y (δ * X) (σ + i t)` when `y ∈ [X/2, 2X]`. -/
private lemma norm_iterKernel_scaled_vertical_bd (k : ℕ) {X y δ σ t : ℝ}
    (hX_pos : 0 < X) (hδ0 : 0 < δ) (h4kδ : 4 * ((k + 1 : ℕ) : ℝ) * δ ≤ 1)
    (hy1 : X / 2 ≤ y) (hy2 : y ≤ 2 * X) (hσ1 : 3 / 4 ≤ σ) (hσ2 : σ ≤ 2) :
    ‖iterKernel k y (δ * X) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ((2 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (2 * k + 5) * X ^ σ / δ ^ (k + 1)) / (1 + |t|) ^ (k + 2) := by
  have hy_pos : 0 < y := by linarith
  have hh_pos : 0 < δ * X := mul_pos hδ0 hX_pos
  have hs0 : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simp; linarith
  have hK := norm_iterKernel_le k hy_pos hh_pos hs0
  have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
  rw [hre] at hK
  have hy_le : y + ((k + 1 : ℕ) : ℝ) * (δ * X) ≤ 3 * X := by
    have : ((k + 1 : ℕ) : ℝ) * (δ * X) ≤ X := by nlinarith
    linarith
  have hnorm_ge : (1 + |t|) / 3 ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
    have hsq : ((1 + |t|) / 3) ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [add_re, ofReal_re, mul_I_re, ofReal_im,
        neg_zero, add_zero, add_im, mul_I_im, zero_add]
      have ht2 : |t| ^ 2 = t * t := by rw [sq_abs, sq]
      nlinarith [ht2, sq_nonneg (|t| - 1), hσ1]
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by linarith [abs_nonneg t]), Real.sqrt_sq (norm_nonneg _)] at h1
  have hnum : (2 : ℝ) ^ (k + 1) * (y + ((k + 1 : ℕ) : ℝ) * (δ * X)) ^ (σ + ((k + 1 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (k + 3) * X ^ σ * X ^ (k + 1) := by
    have hpow : (y + ((k + 1 : ℕ) : ℝ) * (δ * X)) ^ (σ + ((k + 1 : ℕ) : ℝ)) ≤
        (3 : ℝ) ^ (k + 3) * (X ^ σ * X ^ (k + 1)) := by
      calc _ ≤ (3 * X) ^ (σ + ((k + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hy_le (add_nonneg (by linarith) (Nat.cast_nonneg _))
        _ = (3 : ℝ) ^ (σ + ((k + 1 : ℕ) : ℝ)) * X ^ (σ + ((k + 1 : ℕ) : ℝ)) :=
            Real.mul_rpow (by norm_num) hX_pos.le
        _ ≤ (3 : ℝ) ^ (((k + 3 : ℕ) : ℝ)) * (X ^ σ * X ^ (k + 1)) := by
            rw [Real.rpow_add hX_pos, Real.rpow_natCast]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
        _ = (3 : ℝ) ^ (k + 3) * (X ^ σ * X ^ (k + 1)) := by rw [Real.rpow_natCast]
    calc (2 : ℝ) ^ (k + 1) * (y + ((k + 1 : ℕ) : ℝ) * (δ * X)) ^ (σ + ((k + 1 : ℕ) : ℝ))
        ≤ (2 : ℝ) ^ (k + 1) * ((3 : ℝ) ^ (k + 3) * (X ^ σ * X ^ (k + 1))) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  have hden : (δ * X) ^ (k + 1) * ((1 + |t|) / 3) ^ (k + 2) ≤
      (δ * X) ^ (k + 1) * ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ (k + 2) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [abs_nonneg t]) hnorm_ge _) (by positivity)
  have h3exp : (3 : ℝ) ^ (k + 3) * (3 : ℝ) ^ (k + 2) = (3 : ℝ) ^ (2 * k + 5) := by
    rw [← pow_add]; congr 1; omega
  calc ‖iterKernel k y (δ * X) ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ (2 : ℝ) ^ (k + 1) * (y + ((k + 1 : ℕ) : ℝ) * (δ * X)) ^ (σ + ((k + 1 : ℕ) : ℝ)) /
          ((δ * X) ^ (k + 1) * ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ (k + 2)) := hK
    _ ≤ ((2 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (k + 3) * X ^ σ * X ^ (k + 1)) /
          ((δ * X) ^ (k + 1) * ((1 + |t|) / 3) ^ (k + 2)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = ((2 : ℝ) ^ (k + 1) * ((3 : ℝ) ^ (k + 3) * (3 : ℝ) ^ (k + 2)) * X ^ σ / δ ^ (k + 1)) /
          (1 + |t|) ^ (k + 2) := by
        rw [mul_pow, div_pow]
        field_simp [hX_pos.ne', hδ0.ne', show (1 + |t|) ≠ 0 by linarith [abs_nonneg t] ]
    _ = ((2 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (2 * k + 5) * X ^ σ / δ ^ (k + 1)) / (1 + |t|) ^ (k + 2) := by
        rw [h3exp]

/-- Part B helper: short-interval positive-majorant difference bound. -/
private lemma selberg_delange_partB
    {M C_z C_loc C_p X σ₀ B_H : ℝ} {k : ℕ}
    (hM : 1 ≤ M) (hCz : 1 ≤ C_z) (hCloc : 1 ≤ C_loc) (hCp : 1 ≤ C_p)
    (hlogZ : ∀ σ t : ℝ, 3 / 4 ≤ σ → σ ≤ 2 → ‖logRegZeta (⟨σ, t⟩ : ℂ)‖ ≤ C_z * Real.log (4 + 2 * |t|))
    (hlogLoc : ∀ s : ℂ, ‖s - 1‖ ≤ 1 / 4 → ‖logRegZeta s‖ ≤ C_loc * ‖s - 1‖)
    (hpert : ∀ (X η B_lin B_const : ℝ), Real.exp 4 ≤ X →
      let L : ℝ := Real.log X
      let r : ℝ := 1 / L
      2 * r < η → η ≤ 1 / 4 → 0 ≤ B_lin → 0 ≤ B_const →
      ∀ (ξ : ℂ), ‖ξ‖ ≤ M →
      ∀ (A_err : ℂ → ℂ),
        (∀ s : ℂ, 1 - η ≤ s.re → s.re ≤ 1 + r → |s.im| ≤ r →
          ‖A_err s‖ ≤ (B_lin * ‖s - 1‖ + B_const) * X ^ s.re) →
        let g_err : ℂ → ℂ := fun s => Complex.exp (-ξ * Complex.log (s - 1)) * A_err s
        ‖(keyholeCut A_err ξ η r + keyholeBox g_err r) / (2 * (Real.pi : ℂ) * Complex.I)‖ ≤
          C_p * X * (B_lin * Real.exp ((ξ.re - 2) * Real.log L) +
            B_const * Real.exp ((ξ.re - 1) * Real.log L)))
    (hk_ge : (C_z + 1) * M + 2 ≤ (k + 2 : ℝ))
    (hX_e4 : Real.exp 4 ≤ X) (hX_pos : 0 < X)
    (hL_pos : 0 < Real.log X) (hL_100 : 100 ≤ Real.log X)
    (hη0 : 0 < 1 / Real.log (2 * Real.log X)) (hη14 : 1 / Real.log (2 * Real.log X) ≤ 1 / 4)
    (h2r_lt : 2 * (1 / Real.log X) < (1 / Real.log (2 * Real.log X)) / 2)
    (hδ0 : 0 < (Real.log X) ^ (-(2 * M + 4)))
    (h4kδ : 4 * ((k + 1 : ℕ) : ℝ) * (Real.log X) ^ (-(2 * M + 4)) ≤ 1)
    (h1η'_pow : (1 / ((1 / Real.log (2 * Real.log X)) / 2)) ^ M ≤ (4 : ℝ) ^ M * (Real.log (Real.log X)) ^ M)
    (hXη'_dec : X ^ (1 - (1 / Real.log (2 * Real.log X)) / 2) / ((Real.log X) ^ (-(2 * M + 4))) ^ (k + 1) ≤
      X * (Real.log X) ^ (-M - 2))
    (hll_M_ge1 : 1 ≤ (Real.log (Real.log X)) ^ M)
    (hσ₀ : σ₀ < 1 - 1 / Real.log (2 * Real.log X)) (hBH : 1 ≤ B_H)
    {ξ : ℂ} (hξ : ‖ξ‖ ≤ M) {H_pos : ℂ → ℂ}
    (hHp_diff : DifferentiableOn ℂ H_pos {s : ℂ | σ₀ < s.re})
    (hHp_bd : ∀ s : ℂ, 1 - 1 / Real.log (2 * Real.log X) ≤ s.re → ‖H_pos s‖ ≤ B_H) :
    let L : ℝ := Real.log X
    let δ : ℝ := L ^ (-(2 * M + 4))
    let Δ : ℝ := ((k + 1 : ℕ) : ℝ) * (δ * X)
    let C_vert_diff : ℝ := Real.exp (M * Real.pi) * (4 : ℝ) ^ M * (4 : ℝ) ^ ((C_z + 1) * M) *
      (2 * (2 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (2 * k + 5))
    let C_diff_A : ℝ := Real.exp (M * C_loc) * (16 * ((k + 1 : ℕ) : ℝ))
    4 * Δ ≤ X ∧
    ‖(1 / (2 * Real.pi)) • (∫ t : ℝ,
        zetaPow (‖ξ‖ : ℂ) (2 + (t : ℂ) * Complex.I) * H_pos (2 + (t : ℂ) * Complex.I) *
          (iterKernel k (X + Δ) (δ * X) (2 + (t : ℂ) * Complex.I) -
            iterKernel k (X - Δ) (δ * X) (2 + (t : ℂ) * Complex.I)))‖ ≤
      (C_vert_diff + C_p * C_diff_A) * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) * (Real.log L) ^ M := by
  intro L δ Δ C_vert_diff C_diff_A
  let η : ℝ := 1 / Real.log (2 * L)
  let η' : ℝ := η / 2
  let r : ℝ := 1 / L
  have hη0' : 0 < η := hη0
  have hη14' : η ≤ 1 / 4 := hη14
  have h2r' : 2 * r < η' := h2r_lt
  have hη'0 : 0 < η' := by dsimp only [η']; linarith
  have hη'14 : η' ≤ 1 / 4 := by dsimp only [η']; linarith
  have hσ₀' : σ₀ < 1 - η' := by dsimp only [η']; linarith
  have hr0 : 0 < r := by dsimp only [r]; positivity
  have hL_rpow_eq : ∀ α : ℝ, L ^ α = Real.exp (α * Real.log L) := fun α => by
    rw [Real.rpow_def_of_pos hL_pos, mul_comm]
  have h4Δ : 4 * Δ ≤ X := by dsimp only [Δ]; nlinarith
  refine ⟨h4Δ, ?_⟩
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hx1_pos : 0 < X + Δ := by linarith
  have hx2_pos : 0 < X - Δ := by linarith
  have hx1_le : X + Δ ≤ 2 * X := by linarith
  have hx2_ge : X / 2 ≤ X - Δ := by linarith
  have hHp_bd' : ∀ s : ℂ, 1 - η' ≤ s.re → ‖H_pos s‖ ≤ B_H := fun s hs => hHp_bd s (by dsimp only [η', η] at hs; linarith)
  let K_diff : ℂ → ℂ := fun s => iterKernel k (X + Δ) (δ * X) s - iterKernel k (X - Δ) (δ * X) s
  have hKd_diff : DifferentiableOn ℂ K_diff {s : ℂ | 0 < s.re} :=
    (differentiableOn_iterKernel k hx1_pos (mul_pos hδ0 hX_pos)).sub
      (differentiableOn_iterKernel k hx2_pos (mul_pos hδ0 hX_pos))
  have hKd_bd : ∀ σ t : ℝ, 1 - η' ≤ σ → σ ≤ 2 →
      ‖K_diff ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (2 * (2 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (2 * k + 5) * X ^ σ / δ ^ (k + 1)) / (1 + |t|) ^ (k + 2) := by
    intro σ t hσ1 hσ2
    have hσ34 : 3 / 4 ≤ σ := by linarith
    dsimp only [K_diff]
    have htri := norm_sub_le (iterKernel k (X + Δ) (δ * X) ((σ : ℂ) + (t : ℂ) * Complex.I))
      (iterKernel k (X - Δ) (δ * X) ((σ : ℂ) + (t : ℂ) * Complex.I))
    have ha := norm_iterKernel_scaled_vertical_bd k hX_pos hδ0 h4kδ (by linarith) hx1_le hσ34 hσ2 (t := t)
    have hb := norm_iterKernel_scaled_vertical_bd k hX_pos hδ0 h4kδ hx2_ge (by linarith) hσ34 hσ2 (t := t)
    calc ‖iterKernel k (X + Δ) (δ * X) ((σ : ℂ) + (t : ℂ) * Complex.I) -
            iterKernel k (X - Δ) (δ * X) ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ ‖iterKernel k (X + Δ) (δ * X) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ +
          ‖iterKernel k (X - Δ) (δ * X) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := htri
      _ ≤ ((2 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (2 * k + 5) * X ^ σ / δ ^ (k + 1)) / (1 + |t|) ^ (k + 2) +
          ((2 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (2 * k + 5) * X ^ σ / δ ^ (k + 1)) / (1 + |t|) ^ (k + 2) := add_le_add ha hb
      _ = (2 * (2 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (2 * k + 5) * X ^ σ / δ ^ (k + 1)) / (1 + |t|) ^ (k + 2) := by ring
  have hKd_unif : ∀ σ t : ℝ, 1 - η' ≤ σ → σ ≤ 2 →
      ‖K_diff ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (2 * (2 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (2 * k + 5) * X ^ (2 : ℝ) / δ ^ (k + 1)) / (1 + |t|) ^ (k + 2) := by
    intro σ t hσ1 hσ2
    refine (hKd_bd σ t hσ1 hσ2).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (4 : ℝ)]) hσ2
  set ξ_pos : ℂ := (‖ξ‖ : ℂ)
  have hξp_norm : ‖ξ_pos‖ ≤ M := by
    dsimp only [ξ_pos]; rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]; exact hξ
  have hCK_nn : 0 ≤ 2 * (2 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (2 * k + 5) * X ^ (2 : ℝ) / δ ^ (k + 1) :=
    div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hX_pos.le _)) (pow_nonneg hδ0.le _)
  have hshift := contour_shift_keyhole hCz hM hlogZ hξp_norm hσ₀' hη'0 hη'14 hr0 (by linarith)
    (by linarith) hCK_nn hk_ge hHp_diff hHp_bd' hKd_diff hKd_unif
  have hL_tight : ‖(1 / (2 * Real.pi)) • (∫ t : ℝ,
      zetaPow ξ_pos (((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        H_pos (((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        K_diff (((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      C_vert_diff * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) * (Real.log L) ^ M := by
    have hint_L := hshift.2.1
    let C_L : ℝ := Real.exp (M * Real.pi) * (1 / η') ^ M * (4 : ℝ) ^ ((C_z + 1) * M) * B_H *
      (2 * (2 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (2 * k + 5) * X ^ (1 - η') / δ ^ (k + 1))
    have h1 : ‖∫ t : ℝ, zetaPow ξ_pos (((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          H_pos (((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          K_diff (((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        ∫ t : ℝ, C_L * (1 + t ^ 2)⁻¹ := by
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono hint_L.norm (integrable_inv_one_add_sq.const_mul C_L) fun t => ?_)
      rw [norm_mul, norm_mul]
      have hdist : η' ≤ ‖((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1‖ := by
        have h' := Complex.abs_re_le_norm (((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1)
        have hre : (((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1).re = -η' := by simp
        rw [hre, abs_neg, abs_of_pos hη'0] at h'; exact h'
      have hZ := norm_zetaPow_away_one_le hCz hM hlogZ hξp_norm (by dsimp only [η', η]; linarith) (by linarith) hη'0 hη'14 hdist
      have hH := hHp_bd' (((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I) (by simp)
      have hK := hKd_bd (1 - η') t le_rfl (by linarith)
      have hrat := rpow_div_one_add_abs_le (A := (C_z + 1) * M) (by positivity) hk_ge t
      calc _ ≤ (Real.exp (M * Real.pi) * (1 / η') ^ M * (4 + 2 * |t|) ^ ((C_z + 1) * M)) * B_H *
            ((2 * (2 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (2 * k + 5) * X ^ (1 - η') / δ ^ (k + 1)) / (1 + |t|) ^ (k + 2)) :=
          mul_le_mul (mul_le_mul hZ hH (norm_nonneg _) (by positivity)) hK (norm_nonneg _) (by positivity)
        _ = Real.exp (M * Real.pi) * (1 / η') ^ M * B_H *
              (2 * (2 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (2 * k + 5) * X ^ (1 - η') / δ ^ (k + 1)) *
              ((4 + 2 * |t|) ^ ((C_z + 1) * M) / (1 + |t|) ^ (k + 2)) := by ring
        _ ≤ Real.exp (M * Real.pi) * (1 / η') ^ M * B_H *
              (2 * (2 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (2 * k + 5) * X ^ (1 - η') / δ ^ (k + 1)) *
              ((4 : ℝ) ^ ((C_z + 1) * M) * (1 + t ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = C_L * (1 + t ^ 2)⁻¹ := by dsimp only [C_L]; ring
    rw [integral_const_mul, integral_univ_inv_one_add_sq] at h1
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hξ_ge : -M - 2 ≤ ξ.re - 2 := by
      have := Complex.abs_re_le_norm ξ; linarith [(abs_le.mp (this.trans hξ)).1]
    have hLpow_le : L ^ (-M - 2) ≤ L ^ (ξ.re - 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) hξ_ge
    rw [← hL_rpow_eq]
    calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ, _‖
        ≤ (1 / (2 * Real.pi)) * (C_L * Real.pi) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C_L / 2 := by field_simp [Real.pi_pos.ne']
      _ ≤ C_L := by
          have hCL_nn : 0 ≤ C_L := by dsimp only [C_L]; positivity
          linarith
      _ = Real.exp (M * Real.pi) * (4 : ℝ) ^ ((C_z + 1) * M) *
            (2 * (2 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (2 * k + 5)) * B_H * (1 / η') ^ M * (X ^ (1 - η') / δ ^ (k + 1)) := by
          dsimp only [C_L]; ring
      _ ≤ Real.exp (M * Real.pi) * (4 : ℝ) ^ ((C_z + 1) * M) *
            (2 * (2 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (2 * k + 5)) * B_H * ((4 : ℝ) ^ M * (Real.log L) ^ M) *
            (X * L ^ (ξ.re - 2)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1η'_pow (by positivity))
            (hXη'_dec.trans (mul_le_mul_of_nonneg_left hLpow_le hX_pos.le)) (by positivity) (by positivity)
      _ = C_vert_diff * B_H * X * L ^ (ξ.re - 2) * (Real.log L) ^ M := by dsimp only [C_vert_diff]; ring
  let A_diff : ℂ → ℂ := fun s => Complex.exp (ξ_pos * logRegZeta s) * H_pos s * K_diff s
  let g_diff : ℂ → ℂ := fun s => zetaPow ξ_pos s * H_pos s * K_diff s
  have hAdiff_bd : ∀ s : ℂ, 1 - η' ≤ s.re → s.re ≤ 1 + r → |s.im| ≤ r →
      ‖A_diff s‖ ≤ (0 * ‖s - 1‖ + C_diff_A * B_H * δ) * X ^ s.re := by
    intro s hs1 hs2 him
    have hs_dist : ‖s - 1‖ ≤ η := by
      calc ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im (s - 1)
        _ = |s.re - 1| + |s.im| := by simp
        _ ≤ η' + r := add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) him
        _ ≤ η := by dsimp only [η', η] at h2r_lt ⊢; linarith
    have hs14 : ‖s - 1‖ ≤ 1 / 4 := hs_dist.trans hη14'
    have hs_re_lo : 1 / 2 ≤ s.re := by linarith
    have hs_re_hi : s.re ≤ 2 := by linarith
    have hEZ := (exp_mul_logRegZeta_local_bd hM hCloc hlogLoc hξp_norm hs14).1
    have hHs : ‖H_pos s‖ ≤ B_H := hHp_bd' s hs1
    have hKd_loc : ‖K_diff s‖ ≤ 16 * ((k + 1 : ℕ) : ℝ) * δ * X ^ s.re := by
      have h1 := norm_iterKernel_diff_le k hX_pos (mul_pos hδ0 hX_pos) (by nlinarith) hs_re_lo hs_re_hi
      have hX_pow_eq : (δ * X) * X ^ (s.re - 1) = δ * X ^ s.re := by
        have hxp : X * X ^ (s.re - 1) = X ^ s.re := by
          conv_rhs => rw [show s.re = 1 + (s.re - 1) by ring, Real.rpow_add hX_pos, Real.rpow_one]
        rw [mul_assoc, hxp]
      dsimp only [K_diff, Δ]
      calc ‖iterKernel k (X + ((k + 1 : ℕ) : ℝ) * (δ * X)) (δ * X) s -
              iterKernel k (X - ((k + 1 : ℕ) : ℝ) * (δ * X)) (δ * X) s‖
          ≤ 16 * ((k + 1 : ℕ) : ℝ) * (δ * X) * X ^ (s.re - 1) := h1
        _ = 16 * ((k + 1 : ℕ) : ℝ) * ((δ * X) * X ^ (s.re - 1)) := by ring
        _ = 16 * ((k + 1 : ℕ) : ℝ) * δ * X ^ s.re := by rw [hX_pow_eq]; ring
    dsimp only [A_diff]
    rw [norm_mul, norm_mul]
    calc ‖Complex.exp (ξ_pos * logRegZeta s)‖ * ‖H_pos s‖ * ‖K_diff s‖
        ≤ Real.exp (M * C_loc) * B_H * (16 * ((k + 1 : ℕ) : ℝ) * δ * X ^ s.re) :=
          mul_le_mul (mul_le_mul hEZ hHs (norm_nonneg _) (by positivity)) hKd_loc (norm_nonneg _) (by positivity)
      _ = (0 * ‖s - 1‖ + C_diff_A * B_H * δ) * X ^ s.re := by dsimp only [C_diff_A]; ring
  have hg_diff_eq : (fun s : ℂ => Complex.exp (-ξ_pos * Complex.log (s - 1)) * A_diff s) = g_diff := by
    funext s
    dsimp only [A_diff, g_diff]; unfold zetaPow
    rw [mul_sub ξ_pos, Complex.exp_sub, show Complex.exp (ξ_pos * logRegZeta s) / Complex.exp (ξ_pos * Complex.log (s - 1)) =
        Complex.exp (-ξ_pos * Complex.log (s - 1)) * Complex.exp (ξ_pos * logRegZeta s) by
      rw [neg_mul, Complex.exp_neg, div_eq_mul_inv, mul_comm] ]
    ring
  have hpe_raw := hpert X η' 0 (C_diff_A * B_H * δ) hX_e4 h2r_lt hη'14 le_rfl (by positivity)
    ξ_pos hξp_norm A_diff hAdiff_bd
  rw [hg_diff_eq] at hpe_raw
  have hkey_bd : ‖(keyholeCut A_diff ξ_pos η' r + keyholeBox g_diff r) / (2 * (Real.pi : ℂ) * Complex.I)‖ ≤
      (C_p * C_diff_A) * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) := by
    have hδ_pow : δ * Real.exp ((ξ_pos.re - 1) * Real.log L) ≤ Real.exp ((ξ.re - 2) * Real.log L) := by
      rw [← hL_rpow_eq, ← hL_rpow_eq]
      have hre_p : ξ_pos.re = ‖ξ‖ := by dsimp only [ξ_pos]; simp
      have hξ_neg : -M ≤ ξ.re := by
        have := Complex.abs_re_le_norm ξ; linarith [(abs_le.mp (this.trans hξ)).1]
      dsimp only [δ]
      rw [← Real.rpow_add hL_pos, hre_p]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    simp only [zero_mul, zero_add] at hpe_raw
    calc _ ≤ C_p * X * ((C_diff_A * B_H * δ) * Real.exp ((ξ_pos.re - 1) * Real.log L)) := hpe_raw
      _ = (C_p * C_diff_A * B_H * X) * (δ * Real.exp ((ξ_pos.re - 1) * Real.log L)) := by ring
      _ ≤ (C_p * C_diff_A * B_H * X) * Real.exp ((ξ.re - 2) * Real.log L) :=
          mul_le_mul_of_nonneg_left hδ_pow (by positivity)
      _ = (C_p * C_diff_A) * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) := by ring
  rw [hshift.2.2.1]
  have hE_nn : 0 ≤ B_H * X * Real.exp ((ξ.re - 2) * Real.log L) := by positivity
  calc ‖(1 / (2 * Real.pi)) • (∫ t : ℝ, g_diff (((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
          (keyholeCut A_diff ξ_pos η' r + keyholeBox g_diff r) / (2 * (Real.pi : ℂ) * Complex.I)‖
      ≤ ‖(1 / (2 * Real.pi)) • (∫ t : ℝ, g_diff (((1 - η' : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ +
        ‖(keyholeCut A_diff ξ_pos η' r + keyholeBox g_diff r) / (2 * (Real.pi : ℂ) * Complex.I)‖ := norm_add_le _ _
    _ ≤ C_vert_diff * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) * (Real.log L) ^ M +
        (C_p * C_diff_A) * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) * (Real.log L) ^ M := by
          have h2' : (C_p * C_diff_A) * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) ≤
              (C_p * C_diff_A) * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) * (Real.log L) ^ M :=
            le_mul_of_one_le_right (by dsimp only [C_diff_A]; positivity) hll_M_ge1
          linarith
    _ = (C_vert_diff + C_p * C_diff_A) * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) * (Real.log L) ^ M := by ring

/-- Main Selberg-Delange contour asymptotic + short-interval positive-majorant bound, packaged
for a single smoothing order `k` depending only on `M`! -/
theorem selberg_delange_contour_package (M : ℝ) (hM : 1 ≤ M) :
    ∃ (k : ℕ) (C_sd X₁ : ℝ), 1 ≤ C_sd ∧ Real.exp (Real.exp 4) ≤ X₁ ∧
      ∀ (X σ₀ B_H : ℝ), X₁ ≤ X →
        let L : ℝ := Real.log X
        let η : ℝ := 1 / Real.log (2 * L)
        let δ : ℝ := L ^ (-(2 * M + 4))
        σ₀ < 1 - η → 1 ≤ B_H →
        -- Part A: Main asymptotic for any holomorphic `H` bounded & Lipschitz by `B_H`
        (∀ (ξ : ℂ), ‖ξ‖ ≤ M → ∀ (H : ℂ → ℂ),
          DifferentiableOn ℂ H {s : ℂ | σ₀ < s.re} →
          (∀ s : ℂ, 1 - η ≤ s.re → ‖H s‖ ≤ B_H) →
          (∀ s : ℂ, ‖s - 1‖ ≤ η → ‖H s - H 1‖ ≤ B_H * ‖s - 1‖) →
          ‖(1 / (2 * Real.pi)) • (∫ t : ℝ,
              zetaPow ξ (2 + (t : ℂ) * Complex.I) * H (2 + (t : ℂ) * Complex.I) *
                iterKernel k X (δ * X) (2 + (t : ℂ) * Complex.I)) -
            (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log L : ℂ)) * H 1 / Complex.Gamma ξ‖ ≤
            C_sd * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) * (Real.log L) ^ M) ∧
        -- Part B: Short-interval difference bound for any positive-majorant `ξ_pos ∈ [0, M]` and `H_pos`
        (∀ (ξ : ℂ), ‖ξ‖ ≤ M → ∀ (H_pos : ℂ → ℂ),
          DifferentiableOn ℂ H_pos {s : ℂ | σ₀ < s.re} →
          (∀ s : ℂ, 1 - η ≤ s.re → ‖H_pos s‖ ≤ B_H) →
          let Δ : ℝ := ((k + 1 : ℕ) : ℝ) * (δ * X)
          4 * Δ ≤ X ∧
          ‖(1 / (2 * Real.pi)) • (∫ t : ℝ,
              zetaPow (‖ξ‖ : ℂ) (2 + (t : ℂ) * Complex.I) * H_pos (2 + (t : ℂ) * Complex.I) *
                (iterKernel k (X + Δ) (δ * X) (2 + (t : ℂ) * Complex.I) -
                  iterKernel k (X - Δ) (δ * X) (2 + (t : ℂ) * Complex.I)))‖ ≤
            C_sd * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) * (Real.log L) ^ M) := by
  obtain ⟨C_z, hCz, hlogZ⟩ := norm_logRegZeta_le_log
  obtain ⟨C_loc, hCloc, hlogLoc⟩ := norm_logRegZeta_near_one
  obtain ⟨C_t, hCt, hmain_t⟩ := keyhole_main_term_error hM
  obtain ⟨C_p, hCp, hpert⟩ := keyhole_perturbation_bound hM
  let k : ℕ := Nat.ceil ((C_z + 1) * M) + 1
  have hk_ge : (C_z + 1) * M + 2 ≤ (k + 2 : ℝ) := by
    have h1 : (C_z + 1) * M ≤ (Nat.ceil ((C_z + 1) * M) : ℝ) := Nat.le_ceil _
    dsimp only [k]; push_cast; linarith
  -- Required super-polynomial exponent `A_req` so `exp(-η L / 4) ≤ L^{-A_req}` beats BOTH `δ^{-(k+1)}` and `L^{M + 2}`
  let A_req : ℝ := 2 * (((k + 1 : ℕ) : ℝ) * (2 * M + 4) + M + 3)
  obtain ⟨X_dec, hXdec4, hdecay⟩ := exp_neg_eta_log_le_rpow A_req (by dsimp only [A_req]; positivity)
  -- Threshold `X₁` large enough for all elementary inequalities (`η ≤ 1/4`, `4 r < η`, `4 (k+1) δ ≤ 1`, `log (2 L) ≤ 2 log L`)
  let L₀ : ℝ := max (Real.exp 4) (max (4 * ((k + 1 : ℕ) : ℝ) + 4) 100)
  let X₁ : ℝ := max X_dec (Real.exp L₀)
  have hX₁4 : Real.exp (Real.exp 4) ≤ X₁ := hXdec4.trans (le_max_left _ _)
  -- Constants for vertical line, perturbation, and tail (using shift width `η' = η / 2` so `‖s - 1‖ ≤ η` on keyhole!)
  let C_vert0 : ℝ := Real.exp (M * Real.pi) * (4 : ℝ) ^ M * (4 : ℝ) ^ ((C_z + 1) * M) *
    ((2 : ℝ) ^ (2 * k + 4) * (3 : ℝ) ^ (k + 2))
  let C_vert_diff : ℝ := Real.exp (M * Real.pi) * (4 : ℝ) ^ M * (4 : ℝ) ^ ((C_z + 1) * M) *
    (2 * (2 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (2 * k + 5))
  let C_loc_A : ℝ := Real.exp (M * C_loc) * (M * C_loc + 2) * (2 * ((k + 1 : ℕ) : ℝ) + 2)
  let C_diff_A : ℝ := Real.exp (M * C_loc) * (16 * ((k + 1 : ℕ) : ℝ))
  let C_sd : ℝ := max 1 (C_vert0 + C_vert_diff + 2 * C_p * C_loc_A + C_p * C_diff_A + C_t)
  refine ⟨k, C_sd, X₁, le_max_left _ _, hX₁4, ?_⟩
  intro X σ₀ B_H hX L η δ hσ₀ hBH
  have hX_dec : X_dec ≤ X := (le_max_left _ _).trans hX
  have hX_L₀ : Real.exp L₀ ≤ X := (le_max_right _ _).trans hX
  have hL_ge : L₀ ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hX_L₀; rwa [Real.log_exp] at this
  have hL_exp4 : Real.exp 4 ≤ L := (le_max_left _ _).trans hL_ge
  have hL_100 : 100 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL_ge)
  have hL_k : 4 * ((k + 1 : ℕ) : ℝ) + 4 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL_ge)
  have hL_pos : 0 < L := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX_L₀
  have hX_e4 : Real.exp 4 ≤ X :=
    (Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (4 : ℝ)])).trans (hXdec4.trans hX_dec)
  have hll_ge4 : 4 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos 4) hL_exp4; rwa [Real.log_exp] at this
  have hlog2L_ge4 : 4 ≤ Real.log (2 * L) :=
    hll_ge4.trans (Real.log_le_log hL_pos (by linarith))
  have hlog2L_le2 : Real.log (2 * L) ≤ 2 * Real.log L := by
    rw [Real.log_mul two_ne_zero hL_pos.ne']
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
    linarith
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hη14 : η ≤ 1 / 4 := by
    dsimp only [η]; rw [one_div_le (by linarith : 0 < Real.log (2 * L)) (by norm_num)]; linarith
  let η' : ℝ := η / 2
  have hη'0 : 0 < η' := by dsimp only [η']; linarith
  have hη'14 : η' ≤ 1 / 4 := by dsimp only [η']; linarith
  have hσ₀' : σ₀ < 1 - η' := by dsimp only [η']; linarith
  let r : ℝ := 1 / L
  have hr0 : 0 < r := by dsimp only [r]; positivity
  have h2r_lt : 2 * r < η' := by
    dsimp only [r, η', η]
    have h1 : Real.log (2 * L) < L / 4 := by
      have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < 2 * L / 16)
      have h3 : Real.log (2 * L) = Real.log 16 + Real.log (2 * L / 16) := by
        rw [← Real.log_mul (by norm_num) (by linarith)]; congr 1; ring
      have h4 : Real.log 16 ≤ 4 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16 / 8)
        have h16 : (16 : ℝ) = 2 ^ 4 := by norm_num
        rw [h16, Real.log_pow]
        have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
        push_cast; linarith
      linarith
    rw [show 2 * (1 / L) = 2 / L by ring, div_div, div_lt_div_iff₀ hL_pos (by linarith)]
    linarith
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hL_pos _
  have hδ_le_r : δ ≤ r := by
    dsimp only [δ, r]
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h4kδ : 4 * ((k + 1 : ℕ) : ℝ) * δ ≤ 1 := by
    calc 4 * ((k + 1 : ℕ) : ℝ) * δ ≤ 4 * ((k + 1 : ℕ) : ℝ) * (1 / L) :=
          mul_le_mul_of_nonneg_left hδ_le_r (by positivity)
      _ = 4 * ((k + 1 : ℕ) : ℝ) / L := by ring
      _ ≤ 1 := (div_le_one hL_pos).mpr (by linarith)
  have h1η'_pow : (1 / η') ^ M ≤ (4 : ℝ) ^ M * (Real.log L) ^ M := by
    have h1 : 1 / η' = 2 * Real.log (2 * L) := by
      dsimp only [η', η]; field_simp [show Real.log (2 * L) ≠ 0 by linarith]
    rw [h1]
    calc (2 * Real.log (2 * L)) ^ M ≤ (4 * Real.log L) ^ M :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      _ = (4 : ℝ) ^ M * (Real.log L) ^ M := Real.mul_rpow (by norm_num) (by linarith)
  have hdec := hdecay X hX_dec
  have hdec_half : Real.exp (-(η' * L) / 2) ≤ L ^ (-(A_req / 2)) := by
    have hsq : Real.exp (-(η' * L) / 2) ^ 2 = Real.exp (-(1 / Real.log (2 * Real.log X)) * Real.log X / 2) := by
      rw [← Real.exp_nat_mul]; congr 1; dsimp only [η', η, L]; push_cast; ring
    have hsq_r : (L ^ (-(A_req / 2))) ^ 2 = L ^ (-A_req) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL_pos.le]; congr 1; push_cast; ring
    have hle_sq : Real.exp (-(η' * L) / 2) ^ 2 ≤ (L ^ (-(A_req / 2))) ^ 2 := by
      rw [hsq, hsq_r]; exact hdec
    exact le_of_sq_le_sq hle_sq (Real.rpow_nonneg hL_pos.le _)
  have hXη'_dec : X ^ (1 - η') / δ ^ (k + 1) ≤ X * L ^ (-M - 2) := by
    have hX1η' : X ^ (1 - η') = X * Real.exp (-(η' * L)) := by
      rw [Real.rpow_sub hX_pos, Real.rpow_one, Real.rpow_def_of_pos hX_pos,
        div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
    have hexp2 : Real.exp (-(η' * L)) ≤ Real.exp (-(η' * L) / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hpos : 0 ≤ η' * L := by positivity
      linarith
    have hδ_pow : (δ ^ (k + 1))⁻¹ = L ^ (((k + 1 : ℕ) : ℝ) * (2 * M + 4)) := by
      dsimp only [δ]
      rw [← Real.rpow_natCast _ (k + 1), ← Real.rpow_mul hL_pos.le, ← Real.rpow_neg hL_pos.le]
      congr 1; ring
    rw [hX1η', div_eq_mul_inv, mul_assoc, hδ_pow]
    refine mul_le_mul_of_nonneg_left ?_ hX_pos.le
    calc Real.exp (-(η' * L)) * L ^ (((k + 1 : ℕ) : ℝ) * (2 * M + 4))
        ≤ L ^ (-(A_req / 2)) * L ^ (((k + 1 : ℕ) : ℝ) * (2 * M + 4)) :=
          mul_le_mul_of_nonneg_right (hexp2.trans hdec_half) (Real.rpow_nonneg hL_pos.le _)
      _ = L ^ (-(A_req / 2) + ((k + 1 : ℕ) : ℝ) * (2 * M + 4)) := (Real.rpow_add hL_pos _ _).symm
      _ ≤ L ^ (-M - 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [A_req]; linarith)
  have hL_rpow_eq : ∀ α : ℝ, L ^ α = Real.exp (α * Real.log L) := fun α => by
    rw [Real.rpow_def_of_pos hL_pos, mul_comm]
  have hll_M_ge1 : 1 ≤ (Real.log L) ^ M := Real.one_le_rpow (by linarith) (by linarith)
  -- Local bound on `exp(ξ * logRegZeta s)` for `‖s - 1‖ ≤ 1/4`
  have hexpZ_bd : ∀ (w : ℂ), ‖w‖ ≤ M → ∀ s : ℂ, ‖s - 1‖ ≤ 1 / 4 →
      ‖Complex.exp (w * logRegZeta s)‖ ≤ Real.exp (M * C_loc) ∧
      ‖Complex.exp (w * logRegZeta s) - 1‖ ≤ Real.exp (M * C_loc) * (M * C_loc) * ‖s - 1‖ :=
    fun _ hw _ hs => exp_mul_logRegZeta_local_bd hM hCloc hlogLoc hw hs
  -- Split into Part A and Part B via the factored helpers
  have hAreq2 : 2 ≤ A_req := by
    dsimp only [A_req]
    have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (2 * M + 4) := by positivity
    linarith
  constructor
  · intro ξ hξ H hH_diff hH_bd hH_lip
    have hA := selberg_delange_partA hM hCz hCloc hCt hCp hlogZ hlogLoc hmain_t hpert hk_ge hAreq2
      hX_e4 hX_pos hL_pos hL_100 hη0 hη14 h2r_lt hδ0 hδ_le_r h4kδ h1η'_pow hdec_half hXη'_dec
      hll_M_ge1 hσ₀ hBH hξ hH_diff hH_bd hH_lip
    refine hA.trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (by positivity)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith)) hX_pos.le
    refine le_trans ?_ (le_max_right 1 _)
    have h1' : 0 ≤ C_vert_diff := by dsimp only [C_vert_diff]; positivity
    have h2' : 0 ≤ C_p * C_diff_A := by dsimp only [C_diff_A]; positivity
    linarith
  · intro ξ hξ H_pos hHp_diff hHp_bd Δ
    have hB := selberg_delange_partB hM hCz hCloc hCp hlogZ hlogLoc hpert hk_ge
      hX_e4 hX_pos hL_pos hL_100 hη0 hη14 h2r_lt hδ0 h4kδ h1η'_pow hXη'_dec
      hll_M_ge1 hσ₀ hBH hξ hHp_diff hHp_bd
    refine ⟨hB.1, hB.2.trans ?_⟩
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (by positivity)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith)) hX_pos.le
    refine le_trans ?_ (le_max_right 1 _)
    have h1' : 0 ≤ C_vert0 := by dsimp only [C_vert0]; positivity
    have h2' : 0 ≤ 2 * C_p * C_loc_A := by dsimp only [C_loc_A]; positivity
    linarith

end
end KcOmegaSD

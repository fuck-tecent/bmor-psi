import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart002
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart003
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart004

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLQuadraticConditionalPowerZeroFree

open Complex Set

namespace AnalyticNumberTheory.LargeSieve

open DirichletLGlobalConductorLogValueBound

open DirichletLGlobalConductorLogDerivativeBound

variable {q : ℕ} [NeZero q]

theorem norm_LFunction_sub_le_sixtyfour_mul_conductorHeightLogSq
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {σ₁ σ₂ t : ℝ}
    (hσ₁half : 1 / 2 ≤ σ₁)
    (hσ₁lower :
      1 - 1 / Real.log (dirichletLConductorHeightCutoff q t) ≤ σ₁)
    (hσ₁σ₂ : σ₁ ≤ σ₂) (hσ₂upper : σ₂ ≤ 2) :
    ‖χ.LFunction (σ₂ + t * I) - χ.LFunction (σ₁ + t * I)‖ ≤
      64 * (1 + Real.log (dirichletLConductorHeightCutoff q t)) ^ 2 *
        (σ₂ - σ₁) := by
  rw [← DirichletLWeakStripDifferenceBound.integral_deriv_LFunction_eq_sub
    χ hχ σ₁ σ₂ t]
  convert intervalIntegral.norm_integral_le_of_norm_le_const ?_ using 1
  · congr
    rw [abs_eq_self.mpr (sub_nonneg.mpr hσ₁σ₂)]
  · intro σ hσ
    rw [uIoc_of_le hσ₁σ₂, mem_Ioc] at hσ
    convert norm_deriv_LFunction_le_sixtyfour_mul_one_add_log_sq_conductorHeightCutoff
      χ hχ (hσ₁half.trans hσ.1.le) (hσ.2.trans hσ₂upper)
      (hσ₁lower.trans hσ.1.le) using 1; ring

noncomputable def dirichletLQuadraticConditionalPowerZeroFreeH
    (q : ℕ) (t : ℝ) : ℝ :=
  1 + Real.log (dirichletLConductorHeightCutoff q t) +
    if _ht : t = 0 then 0
    else 1 + Real.log (|2 * t| + 2) + 1 / |2 * t|

theorem norm_LFunction_vertical_sub_le_sixtyfour_mul_conductorHeightLogSq
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) :
    ‖χ.LFunction (1 + t * I) - χ.LFunction 1‖ ≤
      64 * (1 + Real.log (dirichletLConductorHeightCutoff q t)) ^ 2 * |t| := by
  let C : ℝ := 64 * (1 + Real.log (dirichletLConductorHeightCutoff q t)) ^ 2
  have hmain : ‖χ.LFunction (1 + t * I) - χ.LFunction 1‖ ≤
      C * ‖(1 + t * I : ℂ) - 1‖ :=
    (convex_segment (𝕜 := ℝ) (1 : ℂ) (1 + t * I)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℂ) (f := χ.LFunction) (C := C)
      (fun z _ => χ.differentiable_LFunction hχ z) (fun z hz => by
        rw [segment_eq_image_lineMap] at hz
        obtain ⟨u, hu, rfl⟩ := hz
        have hu0 : 0 ≤ u := hu.1
        have hu1 : u ≤ 1 := hu.2
        have hline : AffineMap.lineMap (1 : ℂ) (1 + t * I) u = 1 + (u * t) * I := by
          apply Complex.ext <;> simp [AffineMap.lineMap_apply]
        have him : |(AffineMap.lineMap (1 : ℂ) (1 + t * I) u).im| ≤ |t| := by
          rw [hline]
          simp only [add_im, one_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re,
            I_im, mul_one, mul_zero, zero_mul, add_zero, zero_add]
          rw [sub_zero, abs_mul, abs_of_nonneg hu0]
          exact mul_le_of_le_one_left (abs_nonneg t) hu1
        have hcut : dirichletLConductorHeightCutoff q
            (AffineMap.lineMap (1 : ℂ) (1 + t * I) u).im ≤
            dirichletLConductorHeightCutoff q t := by
          unfold dirichletLConductorHeightCutoff dirichletLHeightBlock
          exact Nat.mul_le_mul_left q (Nat.add_le_add_right (Nat.floor_mono him) 1)
        have hcutpos : (0 : ℝ) < dirichletLConductorHeightCutoff q
            (AffineMap.lineMap (1 : ℂ) (1 + t * I) u).im := by
          exact_mod_cast Nat.mul_pos (NeZero.pos q) (by simp [dirichletLHeightBlock])
        have hcutR : (dirichletLConductorHeightCutoff q
            (AffineMap.lineMap (1 : ℂ) (1 + t * I) u).im : ℝ) ≤
            dirichletLConductorHeightCutoff q t := by exact_mod_cast hcut
        have hlog : Real.log (dirichletLConductorHeightCutoff q
            (AffineMap.lineMap (1 : ℂ) (1 + t * I) u).im) ≤
            Real.log (dirichletLConductorHeightCutoff q t) :=
          Real.log_le_log hcutpos hcutR
        have hd := norm_deriv_LFunction_le_sixtyfour_mul_one_add_log_sq_conductorHeightCutoff
          χ hχ (σ := (AffineMap.lineMap (1 : ℂ) (1 + t * I) u).re)
            (t := (AffineMap.lineMap (1 : ℂ) (1 + t * I) u).im)
            (by rw [hline]; norm_num) (by rw [hline]; norm_num)
            (by
              have hp := log_conductorHeightCutoff_pos χ hχ
                (AffineMap.lineMap (1 : ℂ) (1 + t * I) u).im
              rw [show (AffineMap.lineMap (1 : ℂ) (1 + t * I) u).re = 1 by
                rw [hline]; simp]
              exact sub_le_self 1 (one_div_nonneg.mpr hp.le))
        rw [show (AffineMap.lineMap (1 : ℂ) (1 + t * I) u).re +
            I * (AffineMap.lineMap (1 : ℂ) (1 + t * I) u).im =
            AffineMap.lineMap (1 : ℂ) (1 + t * I) u by
              rw [mul_comm I]; exact Complex.re_add_im _] at hd
        dsimp only [C]
        calc
          ‖fderiv ℂ χ.LFunction (AffineMap.lineMap (1 : ℂ) (1 + t * I) u)‖ ≤
              64 * (1 + Real.log (dirichletLConductorHeightCutoff q
                (AffineMap.lineMap (1 : ℂ) (1 + t * I) u).im)) ^ 2 := by
                  rw [← norm_deriv_eq_norm_fderiv]
                  exact hd
          _ ≤ 64 * (1 + Real.log (dirichletLConductorHeightCutoff q t)) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            have hp := log_conductorHeightCutoff_pos χ hχ
              (AffineMap.lineMap (1 : ℂ) (1 + t * I) u).im
            exact pow_le_pow_left₀ (by linarith [hp]) (by linarith [hlog]) 2)
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hnorm : ‖(1 + t * I : ℂ) - 1‖ = |t| := by
    rw [show (1 + t * I : ℂ) - 1 = t * I by ring, norm_mul, norm_I, mul_one,
      norm_real, Real.norm_eq_abs]
  simpa only [C, hnorm] using hmain

theorem LFunction_ne_zero_lowHeight_of_twoSegmentBudgets
    (χ : DirichletCharacter ℂ q) (hquad : χ ^ 2 = 1) (hχ : χ ≠ 1)
    {β t Bh Bv : ℝ}
    (hhorizontal :
      ‖χ.LFunction (1 + t * I) - χ.LFunction (β + t * I)‖ ≤ Bh)
    (hvertical : ‖χ.LFunction (1 + t * I) - χ.LFunction 1‖ ≤ Bv)
    (hbudget : Bh + Bv < (χ.LFunction 1).re) :
    χ.LFunction (β + I * t) ≠ 0 := by
  intro hz
  have hz' : χ.LFunction (β + t * I) = 0 := by convert hz using 1; ring
  have hre := DirichletCharacter.LFunction_apply_one_re_pos_of_sq_eq_one hquad hχ
  have him := DirichletCharacter.LFunction_apply_one_im_eq_zero_of_sq_eq_one hquad hχ
  have hnormone : ‖χ.LFunction 1‖ = (χ.LFunction 1).re := by
    rw [Complex.norm_def, Complex.normSq_apply, him]
    simp only [mul_zero, add_zero]
    rw [← pow_two, Real.sqrt_sq_eq_abs, abs_of_pos hre]
  have htri : ‖χ.LFunction 1‖ ≤
      ‖χ.LFunction (1 + t * I) - χ.LFunction 1‖ +
        ‖χ.LFunction (1 + t * I) - χ.LFunction (β + t * I)‖ := by
    rw [hz', sub_zero]
    calc
      ‖χ.LFunction 1‖ = ‖χ.LFunction 1 - χ.LFunction (1 + t * I) +
          χ.LFunction (1 + t * I)‖ := by rw [sub_add_cancel]
      _ ≤ ‖χ.LFunction 1 - χ.LFunction (1 + t * I)‖ +
          ‖χ.LFunction (1 + t * I)‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev]
  rw [hnormone] at htri
  linarith

theorem norm_quadraticSquare_LFunction_le_principalPolePlusLog
    (Z : ℝ)
    (hzeta : ∀ (x u : ℝ), 0 < x → x ≤ 1 → u ≠ 0 →
      ‖riemannZeta (1 + x + I * u)‖ ≤
        Z * (1 + Real.log (|u| + 2) + 1 / |u|))
    (χ : DirichletCharacter ℂ q) (hquad : χ ^ 2 = 1)
    {x t : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (ht : t ≠ 0) :
    ‖(χ ^ 2).LFunction (1 + x + I * (2 * t))‖ ≤
      (1 + Real.log q) *
        (Z * (1 + Real.log (|2 * t| + 2) + 1 / |2 * t|)) := by
  have hu : 2 * t ≠ 0 := mul_ne_zero (by norm_num) ht
  have he := DirichletCharacter.norm_LFunction_sq_le_one_add_log_mul_riemannZeta
    χ hquad (s := 1 + x + I * (2 * t)) (by simp; linarith) (by
      intro h
      have hh := congrArg Complex.im h
      simp at hh
      exact ht hh)
  calc
    _ ≤ (1 + Real.log q) * ‖riemannZeta (1 + x + I * (2 * t))‖ := he
    _ ≤ (1 + Real.log q) *
        (Z * (1 + Real.log (|2 * t| + 2) + 1 / |2 * t|)) := by
      gcongr
      simpa only [ofReal_mul, ofReal_ofNat] using hzeta x (2 * t) hx hx1 hu

theorem LFunction_ne_zero_highHeight_of_valueProduct
    (Z : ℝ) (hZ : 0 < Z)
    (hzeta : ∀ (x u : ℝ), 0 < x → x ≤ 1 → u ≠ 0 →
      ‖riemannZeta (1 + x + I * u)‖ ≤
        Z * (1 + Real.log (|u| + 2) + 1 / |u|))
    (χ : DirichletCharacter ℂ q) (hquad : χ ^ 2 = 1) (_hχ : χ ≠ 1)
    {β t x D : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (ht : t ≠ 0)
    (htriv : ‖DirichletCharacter.LFunctionTrivChar q (1 + x)‖ ≤ 2 / x)
    (hright : ‖χ.LFunction (1 + x + I * t)‖ ≤ D * x)
    (hpay : 8 * (1 + Real.log q) *
        (Z * (1 + Real.log (|2 * t| + 2) + 1 / |2 * t|)) * (D * x) ^ 4 < x ^ 3) :
    χ.LFunction (β + I * t) ≠ 0 := by
  have hsquare := norm_quadraticSquare_LFunction_le_principalPolePlusLog
    Z hzeta χ hquad hx hx1 ht
  have hp := χ.norm_LFunction_product_ge_one hx t
  have hprod : 1 ≤
      ‖DirichletCharacter.LFunctionTrivChar q (1 + x)‖ ^ 3 *
        ‖χ.LFunction (1 + x + I * t)‖ ^ 4 *
        ‖(χ ^ 2).LFunction (1 + x + I * (2 * t))‖ := by
    convert (show 1 ≤
        ‖DirichletCharacter.LFunctionTrivChar q (1 + x)‖ ^ 3 *
          ‖χ.LFunction (1 + x + I * t)‖ ^ 4 *
          ‖(χ ^ 2).LFunction (1 + x + 2 * I * t)‖ by
      simpa only [norm_mul, norm_pow] using hp) using 1; ring
  have hmajor : 1 ≤ (2 / x) ^ 3 * (D * x) ^ 4 *
      ((1 + Real.log q) *
        (Z * (1 + Real.log (|2 * t| + 2) + 1 / |2 * t|))) := by
    calc
      1 ≤ ‖DirichletCharacter.LFunctionTrivChar q (1 + x)‖ ^ 3 *
          ‖χ.LFunction (1 + x + I * t)‖ ^ 4 *
          ‖(χ ^ 2).LFunction (1 + x + I * (2 * t))‖ := hprod
      _ ≤ _ := by gcongr
  have hm := mul_le_mul_of_nonneg_left hmajor (pow_nonneg hx.le 3)
  have hcontr : x ^ 3 ≤ 8 * (1 + Real.log q) *
      (Z * (1 + Real.log (|2 * t| + 2) + 1 / |2 * t|)) * (D * x) ^ 4 := by
    calc
      x ^ 3 = x ^ 3 * 1 := by ring
      _ ≤ x ^ 3 * ((2 / x) ^ 3 * (D * x) ^ 4 *
          ((1 + Real.log q) *
            (Z * (1 + Real.log (|2 * t| + 2) + 1 / |2 * t|)))) := hm
      _ = _ := by field_simp [ne_of_gt hx]; ring
  exact False.elim ((not_lt_of_ge hcontr) hpay)

theorem one_le_dirichletLQuadraticConditionalPowerZeroFreeH
    (q : ℕ) [NeZero q] (t : ℝ) :
    1 ≤ dirichletLQuadraticConditionalPowerZeroFreeH q t := by
  have hcut : (1 : ℝ) ≤ dirichletLConductorHeightCutoff q t := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
      exact Nat.mul_ne_zero (NeZero.ne q) (by simp [dirichletLHeightBlock]))
  have hlog : 0 ≤ Real.log (dirichletLConductorHeightCutoff q t) :=
    Real.log_nonneg hcut
  by_cases ht : t = 0
  · subst t
    simpa [dirichletLQuadraticConditionalPowerZeroFreeH] using
      (show (1 : ℝ) ≤ 1 + Real.log (dirichletLConductorHeightCutoff q 0) by linarith)
  · have habs : 0 < |2 * t| := abs_pos.mpr (mul_ne_zero (by norm_num) ht)
    have hlogtwo : 0 ≤ Real.log (|2 * t| + 2) :=
      Real.log_nonneg (by linarith [abs_nonneg (2 * t)])
    have hinv : 0 < 1 / |2 * t| := one_div_pos.mpr habs
    simp only [dirichletLQuadraticConditionalPowerZeroFreeH, dite_eq_right ht]
    linarith

theorem one_add_log_conductorHeightCutoff_le_quadraticH
    (q : ℕ) [NeZero q] (t : ℝ) :
    1 + Real.log (dirichletLConductorHeightCutoff q t) ≤
      dirichletLQuadraticConditionalPowerZeroFreeH q t := by
  by_cases ht : t = 0
  · simp [dirichletLQuadraticConditionalPowerZeroFreeH, ht]
  · have habs : 0 < |2 * t| := abs_pos.mpr (mul_ne_zero (by norm_num) ht)
    have hlogtwo : 0 ≤ Real.log (|2 * t| + 2) :=
      Real.log_nonneg (by linarith [abs_nonneg (2 * t)])
    have hinv : 0 < 1 / |2 * t| := one_div_pos.mpr habs
    simp only [dirichletLQuadraticConditionalPowerZeroFreeH, dite_eq_right ht]
    linarith

theorem one_add_log_twoHeight_add_inv_le_quadraticH
    (q : ℕ) [NeZero q] {t : ℝ} (ht : t ≠ 0) :
    1 + Real.log (|2 * t| + 2) + 1 / |2 * t| ≤
      dirichletLQuadraticConditionalPowerZeroFreeH q t := by
  have hcut : (1 : ℝ) ≤ dirichletLConductorHeightCutoff q t := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
      exact Nat.mul_ne_zero (NeZero.ne q) (by simp [dirichletLHeightBlock]))
  have hlog : 0 ≤ Real.log (dirichletLConductorHeightCutoff q t) :=
    Real.log_nonneg hcut
  simp only [dirichletLQuadraticConditionalPowerZeroFreeH, dite_eq_right ht]
  linarith

theorem exists_dirichletL_quadratic_conditional_powerZeroFree
    (c η : ℝ) (hc : 0 < c) (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (β t : ℝ),
        χ ^ 2 = 1 → χ ≠ 1 →
        c * (q : ℝ) ^ (-η) ≤ (χ.LFunction 1).re →
        β ∈ Set.Ico
          (1 - A * (q : ℝ) ^ (-2 * η) /
            (dirichletLQuadraticConditionalPowerZeroFreeH q t) ^ 12) 1 →
        χ.LFunction (β + I * t) ≠ 0 := by
  obtain ⟨Z, hZ, hzeta⟩ := zeta_pole_plus_log_bound
  let A : ℝ := min (1 / 2) (min (c / 256) (1 / (16 * Z * 128 ^ 4)))
  have hA : 0 < A := by
    dsimp only [A]
    exact lt_min (by norm_num) (lt_min (div_pos hc (by norm_num)) (by positivity))
  refine ⟨A, hA, ?_⟩
  intro q _ χ β t hquad hχ hSiegel hβ
  let H : ℝ := dirichletLQuadraticConditionalPowerZeroFreeH q t
  let p : ℝ := (q : ℝ) ^ (-2 * η)
  let r : ℝ := (q : ℝ) ^ (-η)
  let x : ℝ := A * p / H ^ 12
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hH1 : 1 ≤ H := one_le_dirichletLQuadraticConditionalPowerZeroFreeH q t
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one hH1
  have hp : 0 < p := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hq1) _
  have hr : 0 < r := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hq1) _
  have hpr : p ≤ r := by
    dsimp only [p, r]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    simpa using Real.rpow_le_rpow_of_exponent_le hq1 (by linarith : -2 * η ≤ 0)
  have hHpow : 1 ≤ H ^ 12 := one_le_pow₀ hH1
  have hx : 0 < x := div_pos (mul_pos hA hp) (pow_pos hH 12)
  have hAhalf : A ≤ 1 / 2 := by exact min_le_left _ _
  have hA1 : A ≤ 1 := hAhalf.trans (by norm_num)
  have hx1 : x ≤ 1 := by
    dsimp only [x]
    exact (div_le_one (pow_pos hH 12)).2
      (((mul_le_of_le_one_right hA.le hp1).trans hA1).trans hHpow)
  have hβleft : 1 - x ≤ β := by simpa only [x, p, H] using hβ.1
  have hβhalf : 1 / 2 ≤ β := by
    have hxhalf : x ≤ 1 / 2 := by
      have hsmall : A ≤ 1 / 2 := hAhalf
      dsimp only [x]
      calc
        A * p / H ^ 12 ≤ A := by
          rw [div_le_iff₀ (pow_pos hH 12)]
          nlinarith [hHpow, mul_le_of_le_one_right hA.le hp1]
        _ ≤ 1 / 2 := hsmall
    linarith

  have hnear :
      1 - 1 / Real.log (dirichletLConductorHeightCutoff q t) ≤ β := by
    have hlogpos := log_conductorHeightCutoff_pos χ hχ t
    have hone : x ≤ 1 / Real.log (dirichletLConductorHeightCutoff q t) := by
      have hlogle : Real.log (dirichletLConductorHeightCutoff q t) ≤ H := by
        have := one_add_log_conductorHeightCutoff_le_quadraticH q t
        linarith
      apply (le_div_iff₀ hlogpos).2
      calc
        x * Real.log (dirichletLConductorHeightCutoff q t) ≤ x * H :=
          mul_le_mul_of_nonneg_left hlogle hx.le
        _ ≤ 1 := by
          dsimp only [x]
          rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hH 12)]
          nlinarith [hHpow, one_le_pow₀ hH1 (n := 11),
            mul_le_of_le_one_right hA.le hp1]
    linarith
  have hlogH := one_add_log_conductorHeightCutoff_le_quadraticH q t
  by_cases htlow : |t| ≤ x
  · have hhorizontal := norm_LFunction_sub_le_sixtyfour_mul_conductorHeightLogSq
      χ hχ hβhalf hnear hβ.2.le (by norm_num : (1 : ℝ) ≤ 2)
    have hvertical :=
      norm_LFunction_vertical_sub_le_sixtyfour_mul_conductorHeightLogSq χ hχ t
    have hBh : ‖χ.LFunction (1 + t * I) - χ.LFunction (β + t * I)‖ ≤
        64 * H ^ 2 * x := by
      calc
        _ ≤ 64 * (1 + Real.log (dirichletLConductorHeightCutoff q t)) ^ 2 *
            (1 - β) := by simpa using hhorizontal
        _ ≤ 64 * H ^ 2 * x := by
          have hwidth : 1 - β ≤ x := by linarith
          have hnonneg : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2.le
          gcongr
    have hBv : ‖χ.LFunction (1 + t * I) - χ.LFunction 1‖ ≤
        64 * H ^ 2 * x := by
      calc
        _ ≤ 64 * (1 + Real.log (dirichletLConductorHeightCutoff q t)) ^ 2 * |t| :=
          hvertical
        _ ≤ 64 * H ^ 2 * x := by
          gcongr
    have hAlow : A ≤ c / 256 :=
      (min_le_right (1 / 2) _).trans (min_le_left _ _)
    have hbudget : 64 * H ^ 2 * x + 64 * H ^ 2 * x < (χ.LFunction 1).re := by
      have hpow10 : 1 ≤ H ^ 10 := one_le_pow₀ hH1
      have hcalc : 128 * H ^ 2 * x ≤ (c / 2) * r := by
        dsimp only [x]
        have heq : 128 * H ^ 2 * (A * p / H ^ 12) = 128 * A * p / H ^ 10 := by
          field_simp [ne_of_gt hH]
        rw [heq, div_le_iff₀ (pow_pos hH 10)]
        have hAp : A * p ≤ (c / 256) * r :=
          mul_le_mul hAlow hpr hp.le (by positivity)
        have hscale : (c / 2) * r ≤ (c / 2) * r * H ^ 10 :=
          le_mul_of_one_le_right (by positivity) hpow10
        nlinarith
      have : (c / 2) * r < c * r :=
        mul_lt_mul_of_pos_right (by linarith) hr
      linarith
    exact LFunction_ne_zero_lowHeight_of_twoSegmentBudgets χ hquad hχ hBh hBv hbudget
  · have ht : t ≠ 0 := by
      intro h
      subst t
      simp only [abs_zero] at htlow
      exact htlow hx.le
    have hright0 := norm_LFunction_sub_le_sixtyfour_mul_conductorHeightLogSq
      χ hχ (σ₁ := β) (σ₂ := 1 + x) (t := t) hβhalf
      hnear
      (by linarith [hβ.2]) (by linarith [hx1] : 1 + x ≤ 2)
    have htriv : ‖DirichletCharacter.LFunctionTrivChar q (1 + x)‖ ≤ 2 / x := by
      rw [DirichletCharacter.LFunctionTrivChar]
      calc
        ‖(1 : DirichletCharacter ℂ q).LFunction (1 + x)‖ ≤ 1 + 1 / x := by
          convert norm_dirichletLFunction_le
            (1 : DirichletCharacter ℂ q) (1 + x) 0 (by linarith) using 1 <;> norm_num
        _ ≤ 2 / x := by
          rw [le_div_iff₀ hx]
          field_simp [ne_of_gt hx]
          linarith
    intro hz
    have hz' : χ.LFunction (β + t * I) = 0 := by
      convert hz using 1; ring
    have hright : ‖χ.LFunction (1 + x + I * t)‖ ≤ (128 * H ^ 2) * x := by
      calc
        ‖χ.LFunction (1 + x + I * t)‖ =
            ‖χ.LFunction (1 + x + t * I) - χ.LFunction (β + t * I)‖ := by
              rw [hz', sub_zero]
              congr 2
              ring
        _ ≤ 64 * (1 + Real.log (dirichletLConductorHeightCutoff q t)) ^ 2 *
            ((1 + x) - β) := by
              convert hright0 using 1; push_cast; ring
        _ ≤ (128 * H ^ 2) * x := by
          have hwidth : 1 - β ≤ x := by linarith
          have hdiff : (1 + x) - β ≤ 2 * x := by linarith
          have hdiff0 : 0 ≤ (1 + x) - β := by linarith [hβ.2]
          have hlogH' :
              1 + Real.log (dirichletLConductorHeightCutoff q t) ≤ H := by
            simpa only [H] using hlogH
          calc
            64 * (1 + Real.log (dirichletLConductorHeightCutoff q t)) ^ 2 *
                ((1 + x) - β) ≤ 64 * H ^ 2 * ((1 + x) - β) := by gcongr
            _ ≤ 64 * H ^ 2 * (2 * x) := by gcongr
            _ = (128 * H ^ 2) * x := by ring
    have hqcut : q ≤ dirichletLConductorHeightCutoff q t := by
      unfold dirichletLConductorHeightCutoff
      exact Nat.le_mul_of_pos_right q (by simp [dirichletLHeightBlock])
    have hlogq : 1 + Real.log q ≤ H := by
      have hqpos : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq1
      have hcast : (q : ℝ) ≤ dirichletLConductorHeightCutoff q t := by
        exact_mod_cast hqcut
      have hl := Real.log_le_log hqpos hcast
      have hh := one_add_log_conductorHeightCutoff_le_quadraticH q t
      linarith
    let S : ℝ := 1 + Real.log (|2 * t| + 2) + 1 / |2 * t|
    have hSpos : 0 < S := by
      dsimp only [S]
      have habs : 0 < |2 * t| := abs_pos.mpr (mul_ne_zero (by norm_num) ht)
      have hlogtwo : 0 ≤ Real.log (|2 * t| + 2) :=
        Real.log_nonneg (by linarith [abs_nonneg (2 * t)])
      positivity
    have hSH : S ≤ H := by
      simpa only [S] using one_add_log_twoHeight_add_inv_le_quadraticH q ht
    have hmajor :
        8 * (1 + Real.log q) * (Z * S) * ((128 * H ^ 2) * x) ^ 4 ≤
          8 * H * (Z * H) * ((128 * H ^ 2) * x) ^ 4 := by
      gcongr
    have hAhigh : A ≤ 1 / (16 * Z * 128 ^ 4) :=
      (min_le_right (1 / 2) _).trans (min_le_right _ _)
    have hdenpos : 0 < 16 * Z * 128 ^ 4 := by positivity
    have hZA : 16 * Z * 128 ^ 4 * A ≤ 1 := by
      simpa only [mul_comm, mul_left_comm, mul_assoc] using
        (le_div_iff₀ hdenpos).mp hAhigh
    have hZAp : 16 * Z * 128 ^ 4 * A * p ≤ 1 :=
      (mul_le_of_le_one_right (by positivity) hp1).trans hZA
    have hfactor : 8 * Z * 128 ^ 4 * A * p / H ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (pow_pos hH 2)]
      have hHsq : 1 ≤ H ^ 2 := one_le_pow₀ hH1
      nlinarith
    have hid :
        8 * H * (Z * H) * ((128 * H ^ 2) * x) ^ 4 =
          (8 * Z * 128 ^ 4 * A * p / H ^ 2) * x ^ 3 := by
      dsimp only [x]
      field_simp [ne_of_gt hH]
    have hpay :
        8 * (1 + Real.log q) * (Z * S) * ((128 * H ^ 2) * x) ^ 4 < x ^ 3 := by
      calc
        _ ≤ 8 * H * (Z * H) * ((128 * H ^ 2) * x) ^ 4 := hmajor
        _ = (8 * Z * 128 ^ 4 * A * p / H ^ 2) * x ^ 3 := hid
        _ ≤ (1 / 2) * x ^ 3 := mul_le_mul_of_nonneg_right hfactor (pow_nonneg hx.le 3)
        _ < x ^ 3 := by nlinarith [pow_pos hx 3]
    have hne := LFunction_ne_zero_highHeight_of_valueProduct Z hZ hzeta χ hquad hχ
      (β := β) (t := t) (x := x) (D := 128 * H ^ 2)
      hx hx1 ht htriv hright (by simpa only [S] using hpay)
    exact hne hz

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLQuadraticConditionalPowerRectangle

open Complex Set

namespace AnalyticNumberTheory.LargeSieve

open DirichletLGlobalConductorLogValueBound

open DirichletLGlobalConductorLogDerivativeBound

noncomputable def dirichletLQuadraticConditionalFixedH
    (q : ℕ) (τ T : ℝ) : ℝ :=
  1 + Real.log (dirichletLNonquadraticConductorLogCutoff q T) +
    (1 + Real.log (2 * T + 2) + 1 / (2 * τ))

noncomputable def dirichletLQuadraticConditionalFixedLeft
    (A η : ℝ) (q : ℕ) (τ T : ℝ) : ℝ :=
  1 - A * (q : ℝ) ^ (-2 * η) /
    (dirichletLQuadraticConditionalFixedH q τ T) ^ 12

noncomputable def dirichletLQuadraticConditionalUpperRectangle
    (A η : ℝ) (q : ℕ) (τ T : ℝ) : Set ℂ :=
  ((dirichletLQuadraticConditionalFixedLeft A η q τ T : ℂ) + I * τ).Rectangle
    (2 + I * T)

noncomputable def dirichletLQuadraticConditionalLowerRectangle
    (A η : ℝ) (q : ℕ) (τ T : ℝ) : Set ℂ :=
  ((dirichletLQuadraticConditionalFixedLeft A η q τ T : ℂ) - I * T).Rectangle
    (2 - I * τ)

theorem dirichletLQuadraticConditionalPowerZeroFreeH_le_fixedH
    {q : ℕ} [NeZero q] {τ T t : ℝ}
    (hτ : 0 < τ) (_hT : τ ≤ T) (htlow : τ ≤ |t|) (hthigh : |t| ≤ T) :
    dirichletLQuadraticConditionalPowerZeroFreeH q t ≤
      dirichletLQuadraticConditionalFixedH q τ T := by
  have ht : t ≠ 0 := by
    intro ht
    subst t
    simp only [abs_zero] at htlow
    linarith
  have hcut := dirichletLConductorHeightCutoff_le_fixedHeightCutoff (q := q) hthigh
  have hcutpos : (0 : ℝ) < dirichletLConductorHeightCutoff q t := by
    exact_mod_cast Nat.mul_pos (NeZero.pos q) (by simp [dirichletLHeightBlock])
  have hcutR : (dirichletLConductorHeightCutoff q t : ℝ) ≤
      dirichletLNonquadraticConductorLogCutoff q T := by exact_mod_cast hcut
  have hlogcut := Real.log_le_log hcutpos hcutR
  have habs : |2 * t| = 2 * |t| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have harg : |2 * t| + 2 ≤ 2 * T + 2 := by rw [habs]; linarith
  have hargpos : 0 < |2 * t| + 2 := by linarith [abs_nonneg (2 * t)]
  have hlogarg := Real.log_le_log hargpos harg
  have hden : 0 < 2 * τ := by positivity
  have habsden : 2 * τ ≤ |2 * t| := by rw [habs]; linarith
  have hinv : 1 / |2 * t| ≤ 1 / (2 * τ) :=
    one_div_le_one_div_of_le hden habsden
  simp only [dirichletLQuadraticConditionalPowerZeroFreeH, dite_eq_right ht,
    dirichletLQuadraticConditionalFixedH]
  linarith

private theorem wu53_quadratic_fixed_parameters
    {q : ℕ} [NeZero q] {A η τ T : ℝ}
    (hA : 0 < A) (hτ : 0 < τ) (hT : τ ≤ T) :
    0 < dirichletLQuadraticConditionalFixedH q τ T ∧
      dirichletLQuadraticConditionalFixedLeft A η q τ T < 1 ∧
      dirichletLQuadraticConditionalFixedLeft A η q τ T ≤ 2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hcut : (1 : ℝ) ≤ dirichletLNonquadraticConductorLogCutoff q T := by
    exact_mod_cast (show 1 ≤ dirichletLNonquadraticConductorLogCutoff q T by
      unfold dirichletLNonquadraticConductorLogCutoff
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne q) (by
        unfold dirichletLNonquadraticConductorLogHeightBlock
        omega)))
  have hlogcut : 0 ≤ Real.log (dirichletLNonquadraticConductorLogCutoff q T : ℝ) :=
    Real.log_nonneg hcut
  have hT0 : 0 < T := lt_of_lt_of_le hτ hT
  have hlogarg : 0 ≤ Real.log (2 * T + 2) := Real.log_nonneg (by linarith)
  have hH : 0 < dirichletLQuadraticConditionalFixedH q τ T := by
    dsimp only [dirichletLQuadraticConditionalFixedH]
    positivity
  have hp : 0 < (q : ℝ) ^ (-2 * η) := Real.rpow_pos_of_pos hq _
  have hw : 0 < A * (q : ℝ) ^ (-2 * η) /
      (dirichletLQuadraticConditionalFixedH q τ T) ^ 12 := by positivity
  have hleft : dirichletLQuadraticConditionalFixedLeft A η q τ T < 1 := by
    dsimp only [dirichletLQuadraticConditionalFixedLeft]
    linarith only [hw]
  exact ⟨hH, hleft, hleft.le.trans (by norm_num)⟩

private theorem wu53_LFunction_ne_zero_on_quadraticConditionalRectangle_aux
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {A η τ T : ℝ} (hA : 0 < A) (hτ : 0 < τ) (hT : τ ≤ T)
    (hzero : ∀ (β t : ℝ),
      β ∈ Ico
        (1 - A * (q : ℝ) ^ (-2 * η) /
          (dirichletLQuadraticConditionalPowerZeroFreeH q t) ^ 12) 1 →
      χ.LFunction (β + I * t) ≠ 0)
    {s : ℂ} (hre : dirichletLQuadraticConditionalFixedLeft A η q τ T ≤ s.re)
    (_hre2 : s.re ≤ 2) (htlow : τ ≤ |s.im|) (hthigh : |s.im| ≤ T) :
    χ.LFunction s ≠ 0 := by
  by_cases hsre : 1 ≤ s.re
  · exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hsre
  · have hsrelt : s.re < 1 := lt_of_not_ge hsre
    have hHF := dirichletLQuadraticConditionalPowerZeroFreeH_le_fixedH (q := q)
      hτ hT htlow hthigh
    have hHlocal := one_le_dirichletLQuadraticConditionalPowerZeroFreeH q s.im
    have hHfixed : 0 < dirichletLQuadraticConditionalFixedH q τ T :=
      (wu53_quadratic_fixed_parameters (q := q) (η := η) hA hτ hT).1
    have hp : 0 ≤ A * (q : ℝ) ^ (-2 * η) := by positivity
    have hpow : (dirichletLQuadraticConditionalPowerZeroFreeH q s.im) ^ 12 ≤
        (dirichletLQuadraticConditionalFixedH q τ T) ^ 12 := by
      exact pow_le_pow_left₀ (zero_le_one.trans hHlocal) hHF 12
    have hwidth : A * (q : ℝ) ^ (-2 * η) /
          (dirichletLQuadraticConditionalFixedH q τ T) ^ 12 ≤
        A * (q : ℝ) ^ (-2 * η) /
          (dirichletLQuadraticConditionalPowerZeroFreeH q s.im) ^ 12 := by
      exact div_le_div_of_nonneg_left hp (pow_pos (by linarith) 12) hpow
    have hβ : s.re ∈ Ico
        (1 - A * (q : ℝ) ^ (-2 * η) /
          (dirichletLQuadraticConditionalPowerZeroFreeH q s.im) ^ 12) 1 := by
      refine ⟨?_, hsrelt⟩
      dsimp only [dirichletLQuadraticConditionalFixedLeft] at hre
      linarith
    have hz := hzero s.re s.im hβ
    have hsrepr : ((s.re : ℂ) + I * s.im) = s := by
      apply Complex.ext <;> simp
    simpa only [hsrepr] using hz

theorem LFunction_ne_zero_on_quadraticConditionalUpperRectangle
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {A η τ T : ℝ} (hA : 0 < A) (hτ : 0 < τ) (hT : τ ≤ T)
    (hzero : ∀ (β t : ℝ),
      β ∈ Ico
        (1 - A * (q : ℝ) ^ (-2 * η) /
          (dirichletLQuadraticConditionalPowerZeroFreeH q t) ^ 12) 1 →
      χ.LFunction (β + I * t) ≠ 0) :
    ∀ s ∈ dirichletLQuadraticConditionalUpperRectangle A η q τ T,
      χ.LFunction s ≠ 0 := by
  intro s hs
  rw [dirichletLQuadraticConditionalUpperRectangle, Complex.Rectangle,
    Complex.mem_reProdIm] at hs
  norm_num at hs
  have hp := wu53_quadratic_fixed_parameters (q := q) (η := η) hA hτ hT
  rw [Set.uIcc_of_le hp.2.2, Set.uIcc_of_le hT] at hs
  rcases hs with ⟨⟨hreL, hreR⟩, ⟨himL, himR⟩⟩
  have habsim : |s.im| = s.im := abs_of_nonneg (hτ.le.trans himL)
  exact wu53_LFunction_ne_zero_on_quadraticConditionalRectangle_aux (q := q) χ hχ hA hτ hT hzero
    hreL hreR (by simpa only [habsim] using himL) (by simpa only [habsim] using himR)

theorem LFunction_ne_zero_on_quadraticConditionalLowerRectangle
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {A η τ T : ℝ} (hA : 0 < A) (hτ : 0 < τ) (hT : τ ≤ T)
    (hzero : ∀ (β t : ℝ),
      β ∈ Ico
        (1 - A * (q : ℝ) ^ (-2 * η) /
          (dirichletLQuadraticConditionalPowerZeroFreeH q t) ^ 12) 1 →
      χ.LFunction (β + I * t) ≠ 0) :
    ∀ s ∈ dirichletLQuadraticConditionalLowerRectangle A η q τ T,
      χ.LFunction s ≠ 0 := by
  intro s hs
  rw [dirichletLQuadraticConditionalLowerRectangle, Complex.Rectangle,
    Complex.mem_reProdIm] at hs
  norm_num at hs
  have hp := wu53_quadratic_fixed_parameters (q := q) (η := η) hA hτ hT
  rw [Set.uIcc_of_le hp.2.2, Set.uIcc_of_le (by linarith : -T ≤ -τ)] at hs
  rcases hs with ⟨⟨hreL, hreR⟩, ⟨himL, himR⟩⟩
  have him_nonpos : s.im ≤ 0 := by linarith
  have habsim : |s.im| = -s.im := abs_of_nonpos him_nonpos
  apply wu53_LFunction_ne_zero_on_quadraticConditionalRectangle_aux (q := q) χ hχ hA hτ hT hzero
    hreL hreR
  · rw [habsim]
    linarith
  · rw [habsim]
    linarith

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLQuadraticConditionalCrossZeroRectangle

open Complex Set

namespace AnalyticNumberTheory.LargeSieve

open DirichletLGlobalConductorLogValueBound

open DirichletLGlobalConductorLogDerivativeBound

noncomputable def dirichletLQuadraticConditionalCentralH (q : ℕ) (T : ℝ) : ℝ :=
  1 + Real.log (dirichletLNonquadraticConductorLogCutoff q T)

noncomputable def dirichletLQuadraticConditionalCentralHeight
    (c η : ℝ) (q : ℕ) (T : ℝ) : ℝ :=
  min T (c * (q : ℝ) ^ (-η) /
    (256 * (dirichletLQuadraticConditionalCentralH q T) ^ 2))

noncomputable def dirichletLQuadraticConditionalCrossZeroWidth
    (A c η : ℝ) (q : ℕ) (T : ℝ) : ℝ :=
  A * (q : ℝ) ^ (-2 * η) /
    (dirichletLQuadraticConditionalFixedH q
      (dirichletLQuadraticConditionalCentralHeight c η q T) T) ^ 12

noncomputable def dirichletLQuadraticConditionalCrossZeroRectangle
    (A c η : ℝ) (q : ℕ) (T : ℝ) : Set ℂ :=
  (((1 - dirichletLQuadraticConditionalCrossZeroWidth A c η q T : ℝ) : ℂ) - I * T).Rectangle
    (2 + I * T)

private theorem wu54_central_parameters
    {q : ℕ} [NeZero q] {A c η T : ℝ}
    (hA : 0 < A) (hAc : A ≤ c / 256) (hAhalf : A ≤ 1 / 2)
    (hc : 0 < c) (hη : 0 < η) (hT : 0 < T) :
    let H₀ := dirichletLQuadraticConditionalCentralH q T
    let τ := dirichletLQuadraticConditionalCentralHeight c η q T
    let H := dirichletLQuadraticConditionalFixedH q τ T
    let w := dirichletLQuadraticConditionalCrossZeroWidth A c η q T
    1 ≤ H₀ ∧ 0 < τ ∧ τ ≤ T ∧ H₀ ≤ H ∧ 1 ≤ H ∧ 0 < w ∧
      w ≤ c * (q : ℝ) ^ (-η) / (256 * H₀ ^ 2) ∧ w ≤ 1 / H₀ := by
  dsimp only
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hcut : (1 : ℝ) ≤ dirichletLNonquadraticConductorLogCutoff q T := by
    exact_mod_cast (show 1 ≤ dirichletLNonquadraticConductorLogCutoff q T by
      unfold dirichletLNonquadraticConductorLogCutoff
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne q) (by
        unfold dirichletLNonquadraticConductorLogHeightBlock
        omega)))
  have hH₀ : 1 ≤ 1 + Real.log (dirichletLNonquadraticConductorLogCutoff q T) := by
    linarith [Real.log_nonneg hcut]
  have hr : 0 < (q : ℝ) ^ (-η) := Real.rpow_pos_of_pos hq _
  have hp : 0 < (q : ℝ) ^ (-2 * η) := Real.rpow_pos_of_pos hq _
  have hpr : (q : ℝ) ^ (-2 * η) ≤ (q : ℝ) ^ (-η) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  let τ : ℝ := min T (c * (q : ℝ) ^ (-η) /
    (256 * (1 + Real.log (dirichletLNonquadraticConductorLogCutoff q T)) ^ 2))
  have hτ : 0 < τ := lt_min hT (by positivity)
  have hτT : τ ≤ T := min_le_left _ _
  have hlogarg : 0 ≤ Real.log (2 * T + 2) := Real.log_nonneg (by linarith)
  let H : ℝ := dirichletLQuadraticConditionalFixedH q τ T
  have hH₀H : 1 + Real.log (dirichletLNonquadraticConductorLogCutoff q T) ≤ H := by
    dsimp only [H, dirichletLQuadraticConditionalFixedH]
    have hinv : 0 < 1 / (2 * τ) := by positivity
    linarith
  have hH : 1 ≤ H := hH₀.trans hH₀H
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one hH
  let w : ℝ := A * (q : ℝ) ^ (-2 * η) / H ^ 12
  have hw : 0 < w := by dsimp only [w]; positivity
  have hHpow2 :
      (1 + Real.log (dirichletLNonquadraticConductorLogCutoff q T)) ^ 2 ≤ H ^ 12 := by
    calc
      _ ≤ H ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hH₀) hH₀H 2
      _ ≤ H ^ 12 := by exact pow_le_pow_right₀ hH (by omega)
  have hwbudget : w ≤ c * (q : ℝ) ^ (-η) /
      (256 * (1 + Real.log (dirichletLNonquadraticConductorLogCutoff q T)) ^ 2) := by
    rw [div_le_div_iff₀ (pow_pos hHpos 12) (by positivity)]
    have hAp : A * (q : ℝ) ^ (-2 * η) ≤ (c / 256) * (q : ℝ) ^ (-η) :=
      mul_le_mul hAc hpr hp.le (by positivity)
    calc
      A * (q : ℝ) ^ (-2 * η) *
          (256 * (1 + Real.log (dirichletLNonquadraticConductorLogCutoff q T)) ^ 2) ≤
          ((c / 256) * (q : ℝ) ^ (-η)) *
            (256 * (1 + Real.log (dirichletLNonquadraticConductorLogCutoff q T)) ^ 2) := by
              gcongr
      _ = c * (q : ℝ) ^ (-η) *
          (1 + Real.log (dirichletLNonquadraticConductorLogCutoff q T)) ^ 2 := by ring
      _ ≤ c * (q : ℝ) ^ (-η) * H ^ 12 := by gcongr
  have hwlog : w ≤ 1 / (1 + Real.log (dirichletLNonquadraticConductorLogCutoff q T)) := by
    apply (le_div_iff₀ (lt_of_lt_of_le zero_lt_one hH₀)).2
    dsimp only [w]
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hHpos 12)]
    have hAp1 : A * (q : ℝ) ^ (-2 * η) ≤ 1 := by
      have hp1 : (q : ℝ) ^ (-2 * η) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le hq1 (by linarith : -2 * η ≤ 0)
      calc
        A * (q : ℝ) ^ (-2 * η) ≤ (1 / 2 : ℝ) * 1 :=
          mul_le_mul hAhalf hp1 hp.le (by norm_num)
        _ ≤ 1 := by norm_num
    calc
      A * (q : ℝ) ^ (-2 * η) *
          (1 + Real.log (dirichletLNonquadraticConductorLogCutoff q T)) ≤
          1 * (1 + Real.log (dirichletLNonquadraticConductorLogCutoff q T)) :=
            mul_le_mul_of_nonneg_right hAp1 (zero_le_one.trans hH₀)
      _ ≤ H ^ 12 := by
        have hHpow : H ≤ H ^ 12 := by
          simpa only [pow_one] using (pow_le_pow_right₀ hH (by norm_num : 1 ≤ 12))
        simpa only [one_mul] using hH₀H.trans hHpow
      _ = 1 * H ^ 12 := by ring
  simpa only [dirichletLQuadraticConditionalCentralH,
    dirichletLQuadraticConditionalCentralHeight,
    dirichletLQuadraticConditionalCrossZeroWidth, τ, H, w] using
    And.intro hH₀ (And.intro hτ (And.intro hτT (And.intro hH₀H
      (And.intro hH (And.intro hw (And.intro hwbudget hwlog))))))

private theorem wu54_LFunction_ne_zero_centralBand
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hquad : χ ^ 2 = 1) (hχ : χ ≠ 1)
    {A c η T β t : ℝ}
    (hA : 0 < A) (hAc : A ≤ c / 256) (hAhalf : A ≤ 1 / 2)
    (hc : 0 < c) (hη : 0 < η) (hT : 0 < T)
    (hSiegel : c * (q : ℝ) ^ (-η) ≤ (χ.LFunction 1).re)
    (hβ : 1 - dirichletLQuadraticConditionalCrossZeroWidth A c η q T ≤ β)
    (hβone : β < 1)
    (ht : |t| ≤ dirichletLQuadraticConditionalCentralHeight c η q T) :
    χ.LFunction (β + I * t) ≠ 0 := by
  let H₀ := dirichletLQuadraticConditionalCentralH q T
  let τ := dirichletLQuadraticConditionalCentralHeight c η q T
  let w := dirichletLQuadraticConditionalCrossZeroWidth A c η q T
  have hp := wu54_central_parameters (q := q) hA hAc hAhalf hc hη hT
  dsimp only at hp
  have htT : |t| ≤ T := ht.trans hp.2.2.1
  have hcut := dirichletLConductorHeightCutoff_le_fixedHeightCutoff (q := q) htT
  have hcutpos : (0 : ℝ) < dirichletLConductorHeightCutoff q t := by
    exact_mod_cast Nat.mul_pos (NeZero.pos q) (by simp [dirichletLHeightBlock])
  have hcutR : (dirichletLConductorHeightCutoff q t : ℝ) ≤
      dirichletLNonquadraticConductorLogCutoff q T := by exact_mod_cast hcut
  have hlog : 1 + Real.log (dirichletLConductorHeightCutoff q t) ≤ H₀ := by
    dsimp only [H₀, dirichletLQuadraticConditionalCentralH]
    linarith [Real.log_le_log hcutpos hcutR]
  have hβhalf : 1 / 2 ≤ β := by
    have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    have hpq : 0 < (q : ℝ) ^ (-2 * η) := Real.rpow_pos_of_pos hq _
    have hpq1 : (q : ℝ) ^ (-2 * η) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hq1 (by linarith : -2 * η ≤ 0)
    have hH : 1 ≤ dirichletLQuadraticConditionalFixedH q τ T := hp.2.2.2.2.1
    have hHpow : 1 ≤ (dirichletLQuadraticConditionalFixedH q τ T) ^ 12 :=
      one_le_pow₀ hH
    have hw_half : w ≤ 1 / 2 := by
      dsimp only [w, dirichletLQuadraticConditionalCrossZeroWidth]
      exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hHpow)).2
        ((mul_le_mul_of_nonneg_left hpq1 hA.le).trans (by nlinarith))
    dsimp only [w] at hw_half ⊢
    linarith
  have hnear : 1 - 1 / Real.log (dirichletLConductorHeightCutoff q t) ≤ β := by
    have hlogpos := log_conductorHeightCutoff_pos χ hχ t
    have hw_invlog : w ≤ 1 / Real.log (dirichletLConductorHeightCutoff q t) := by
      apply (le_div_iff₀ hlogpos).2
      have hwH₀ : w * H₀ ≤ 1 := by
        apply (le_div_iff₀ (lt_of_lt_of_le zero_lt_one hp.1)).mp
        exact hp.2.2.2.2.2.2.2
      calc
        w * Real.log (dirichletLConductorHeightCutoff q t) ≤ w * H₀ := by
          have hlog' : Real.log (dirichletLConductorHeightCutoff q t) ≤ H₀ := by linarith [hlog]
          exact mul_le_mul_of_nonneg_left hlog' hp.2.2.2.2.2.1.le
        _ ≤ 1 := hwH₀
    linarith
  have hhorizontal := norm_LFunction_sub_le_sixtyfour_mul_conductorHeightLogSq
    χ hχ hβhalf hnear hβone.le (by norm_num : (1 : ℝ) ≤ 2)
  have hvertical := norm_LFunction_vertical_sub_le_sixtyfour_mul_conductorHeightLogSq χ hχ t
  have hBh : ‖χ.LFunction (1 + t * I) - χ.LFunction (β + t * I)‖ ≤ 64 * H₀ ^ 2 * w := by
    calc
      _ ≤ 64 * (1 + Real.log (dirichletLConductorHeightCutoff q t)) ^ 2 * (1 - β) := by
        simpa using hhorizontal
      _ ≤ 64 * H₀ ^ 2 * w := by
        have hwidth : 1 - β ≤ w := by dsimp only [w] at hβ ⊢; linarith
        have hnonneg : 0 ≤ 1 - β := sub_nonneg.mpr hβone.le
        gcongr
  have hBv : ‖χ.LFunction (1 + t * I) - χ.LFunction 1‖ ≤ 64 * H₀ ^ 2 * τ := by
    calc
      _ ≤ 64 * (1 + Real.log (dirichletLConductorHeightCutoff q t)) ^ 2 * |t| := hvertical
      _ ≤ 64 * H₀ ^ 2 * τ := by gcongr
  have hwpay : 64 * H₀ ^ 2 * w ≤ c * (q : ℝ) ^ (-η) / 4 := by
    have hwraw := hp.2.2.2.2.2.2.1
    have hden : 0 < 256 * H₀ ^ 2 := by
      have : 0 < H₀ := lt_of_lt_of_le zero_lt_one hp.1
      positivity
    have hmul : 256 * H₀ ^ 2 * w ≤ c * (q : ℝ) ^ (-η) := by
      have hx := (le_div_iff₀ hden).mp (by simpa only [H₀, w] using hwraw)
      simpa only [mul_comm] using hx
    calc
      64 * H₀ ^ 2 * w = (1 / 4 : ℝ) * (256 * H₀ ^ 2 * w) := by ring
      _ ≤ (1 / 4 : ℝ) * (c * (q : ℝ) ^ (-η)) := by gcongr
      _ = c * (q : ℝ) ^ (-η) / 4 := by ring
  have hτpay : 64 * H₀ ^ 2 * τ ≤ c * (q : ℝ) ^ (-η) / 4 := by
    have hτbound : τ ≤ c * (q : ℝ) ^ (-η) / (256 * H₀ ^ 2) := by
      dsimp only [τ, dirichletLQuadraticConditionalCentralHeight]
      exact min_le_right _ _
    have hH₀pos : 0 < H₀ := lt_of_lt_of_le zero_lt_one hp.1
    have hden : 0 < 256 * H₀ ^ 2 := by positivity
    have hmul : 256 * H₀ ^ 2 * τ ≤ c * (q : ℝ) ^ (-η) := by
      have hx := (le_div_iff₀ hden).mp hτbound
      simpa only [mul_comm] using hx
    calc
      64 * H₀ ^ 2 * τ = (1 / 4 : ℝ) * (256 * H₀ ^ 2 * τ) := by ring
      _ ≤ (1 / 4 : ℝ) * (c * (q : ℝ) ^ (-η)) := by gcongr
      _ = c * (q : ℝ) ^ (-η) / 4 := by ring
  have hbudget : 64 * H₀ ^ 2 * w + 64 * H₀ ^ 2 * τ < (χ.LFunction 1).re := by
    have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have hr : 0 < (q : ℝ) ^ (-η) := Real.rpow_pos_of_pos hq _
    have hhalf : 64 * H₀ ^ 2 * w + 64 * H₀ ^ 2 * τ ≤
        c * (q : ℝ) ^ (-η) / 2 := by linarith
    have hcr : 0 < c * (q : ℝ) ^ (-η) := mul_pos hc hr
    have hstrict : c * (q : ℝ) ^ (-η) / 2 < c * (q : ℝ) ^ (-η) := by linarith
    exact hhalf.trans_lt (hstrict.trans_le hSiegel)
  exact LFunction_ne_zero_lowHeight_of_twoSegmentBudgets χ hquad hχ hBh hBv hbudget

theorem exists_LFunction_ne_zero_on_quadraticConditionalCrossZeroRectangle
    (c η : ℝ) (hc : 0 < c) (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ),
        χ ^ 2 = 1 → χ ≠ 1 → 0 < T →
        c * (q : ℝ) ^ (-η) ≤ (χ.LFunction 1).re →
        ∀ s ∈ dirichletLQuadraticConditionalCrossZeroRectangle A c η q T,
          χ.LFunction s ≠ 0 := by
  obtain ⟨A₀, hA₀, hzero₀⟩ :=
    exists_dirichletL_quadratic_conditional_powerZeroFree c η hc hη
  let A : ℝ := min A₀ (min (c / 256) (1 / 2))
  have hA : 0 < A := lt_min hA₀ (lt_min (div_pos hc (by norm_num)) (by norm_num))
  have hAA₀ : A ≤ A₀ := min_le_left _ _
  have hAc : A ≤ c / 256 := (min_le_right _ _).trans (min_le_left _ _)
  have hAhalf : A ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨A, hA, ?_⟩
  intro q _ χ T hquad hχ hT hSiegel s hs
  let τ := dirichletLQuadraticConditionalCentralHeight c η q T
  let w := dirichletLQuadraticConditionalCrossZeroWidth A c η q T
  have hp := wu54_central_parameters (q := q) hA hAc hAhalf hc hη hT
  dsimp only at hp
  have hrect : (1 - w ≤ s.re ∧ s.re ≤ 2) ∧ (-T ≤ s.im ∧ s.im ≤ T) := by
    rw [dirichletLQuadraticConditionalCrossZeroRectangle, Complex.Rectangle,
      Complex.mem_reProdIm] at hs
    norm_num at hs
    rw [Set.uIcc_of_le (by
      have hw : 0 < w := hp.2.2.2.2.2.1
      linarith), Set.uIcc_of_le (by linarith : -T ≤ T)] at hs
    exact ⟨⟨hs.1.1, hs.1.2⟩, ⟨hs.2.1, hs.2.2⟩⟩
  by_cases hre : 1 ≤ s.re
  · exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hre
  have hrelt : s.re < 1 := lt_of_not_ge hre
  by_cases hcentral : |s.im| ≤ τ
  · have hz := wu54_LFunction_ne_zero_centralBand χ hquad hχ hA hAc hAhalf hc hη hT hSiegel
      hrect.1.1 hrelt (by simpa only [τ] using hcentral)
    simpa only [mul_comm I, Complex.re_add_im] using hz
  · have hτabs : τ ≤ |s.im| := le_of_not_ge hcentral
    have hzero : ∀ (β t : ℝ),
        β ∈ Ico
          (1 - A * (q : ℝ) ^ (-2 * η) /
            (dirichletLQuadraticConditionalPowerZeroFreeH q t) ^ 12) 1 →
        χ.LFunction (β + I * t) ≠ 0 := by
      intro β t hβ
      apply hzero₀ q χ β t hquad hχ hSiegel
      refine ⟨?_, hβ.2⟩
      have hHpos : 0 < dirichletLQuadraticConditionalPowerZeroFreeH q t :=
        lt_of_lt_of_le zero_lt_one (one_le_dirichletLQuadraticConditionalPowerZeroFreeH q t)
      have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
      have hpq : 0 < (q : ℝ) ^ (-2 * η) := Real.rpow_pos_of_pos hq _
      have hwidth : A * (q : ℝ) ^ (-2 * η) /
          (dirichletLQuadraticConditionalPowerZeroFreeH q t) ^ 12 ≤
          A₀ * (q : ℝ) ^ (-2 * η) /
          (dirichletLQuadraticConditionalPowerZeroFreeH q t) ^ 12 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAA₀ hpq.le)
          (pow_nonneg hHpos.le 12)
      exact (sub_le_sub_left hwidth 1).trans hβ.1
    by_cases him : 0 ≤ s.im
    · apply LFunction_ne_zero_on_quadraticConditionalUpperRectangle χ hχ hA hp.2.1 hp.2.2.1 hzero
      rw [dirichletLQuadraticConditionalUpperRectangle, Complex.Rectangle,
        Complex.mem_reProdIm]
      norm_num
      rw [Set.uIcc_of_le (by
        change 1 - w ≤ 2
        linarith [hp.2.2.2.2.2.1]), Set.uIcc_of_le hp.2.2.1]
      refine ⟨⟨?_, hrect.1.2⟩, ?_, hrect.2.2⟩
      · simpa only [dirichletLQuadraticConditionalFixedLeft, w,
          dirichletLQuadraticConditionalCrossZeroWidth] using hrect.1.1
      · rw [abs_of_nonneg him] at hτabs
        exact hτabs
    · have him' : s.im ≤ 0 := le_of_not_ge him
      apply LFunction_ne_zero_on_quadraticConditionalLowerRectangle χ hχ hA hp.2.1 hp.2.2.1 hzero
      rw [dirichletLQuadraticConditionalLowerRectangle, Complex.Rectangle,
        Complex.mem_reProdIm]
      norm_num
      rw [Set.uIcc_of_le (by
        change 1 - w ≤ 2
        linarith [hp.2.2.2.2.2.1]), Set.uIcc_of_le (by linarith : -T ≤ -τ)]
      refine ⟨⟨?_, hrect.1.2⟩, hrect.2.1, ?_⟩
      · simpa only [dirichletLQuadraticConditionalFixedLeft, w,
          dirichletLQuadraticConditionalCrossZeroWidth] using hrect.1.1
      · rw [abs_of_nonpos him'] at hτabs
        linarith

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLQuadraticConditionalCentralLogDerivative

open Complex Set

namespace AnalyticNumberTheory.LargeSieve

open DirichletLGlobalConductorLogValueBound

open DirichletLGlobalConductorLogDerivativeBound

private theorem wu55_central_band_parameter_bounds
    {q : ℕ} [NeZero q] {A c η T : ℝ}
    (hA : 0 < A) (hAc : A ≤ c / 256) (hAhalf : A ≤ 1 / 2)
    (hc : 0 < c) (hη : 0 < η) (hT : 0 < T) :
    let H₀ := dirichletLQuadraticConditionalCentralH q T
    let H := dirichletLQuadraticConditionalFixedH q
      (dirichletLQuadraticConditionalCentralHeight c η q T) T
    let w := dirichletLQuadraticConditionalCrossZeroWidth A c η q T
    1 ≤ H₀ ∧ H₀ ≤ H ∧ 0 < w ∧
      64 * H₀ ^ 2 * w ≤ c * (q : ℝ) ^ (-η) / 4 ∧
      w ≤ 1 / H₀ := by
  dsimp only
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hcut : (1 : ℝ) ≤ dirichletLNonquadraticConductorLogCutoff q T := by
    exact_mod_cast (show 1 ≤ dirichletLNonquadraticConductorLogCutoff q T by
      unfold dirichletLNonquadraticConductorLogCutoff
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne q) (by
        unfold dirichletLNonquadraticConductorLogHeightBlock
        omega)))
  let H₀ : ℝ := dirichletLQuadraticConditionalCentralH q T
  let τ : ℝ := dirichletLQuadraticConditionalCentralHeight c η q T
  let H : ℝ := dirichletLQuadraticConditionalFixedH q τ T
  let w : ℝ := dirichletLQuadraticConditionalCrossZeroWidth A c η q T
  have hH₀ : 1 ≤ H₀ := by
    dsimp only [H₀, dirichletLQuadraticConditionalCentralH]
    linarith [Real.log_nonneg hcut]
  have hτ : 0 < τ := by
    dsimp only [τ, dirichletLQuadraticConditionalCentralHeight]
    exact lt_min hT (by positivity)
  have hH₀H : H₀ ≤ H := by
    dsimp only [H₀, H, dirichletLQuadraticConditionalCentralH,
      dirichletLQuadraticConditionalFixedH]
    have hlogarg : 0 ≤ Real.log (2 * T + 2) := Real.log_nonneg (by linarith)
    have hinv : 0 < 1 / (2 * τ) := by positivity
    linarith
  have hH : 1 ≤ H := hH₀.trans hH₀H
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hp : 0 < (q : ℝ) ^ (-2 * η) := Real.rpow_pos_of_pos hq _
  have hpr : (q : ℝ) ^ (-2 * η) ≤ (q : ℝ) ^ (-η) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have hw : 0 < w := by
    dsimp only [w, dirichletLQuadraticConditionalCrossZeroWidth]
    positivity
  have hHpow2 : H₀ ^ 2 ≤ H ^ 12 := by
    calc
      H₀ ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hH₀) hH₀H 2
      _ ≤ H ^ 12 := pow_le_pow_right₀ hH (by omega)
  have hwpay : 64 * H₀ ^ 2 * w ≤ c * (q : ℝ) ^ (-η) / 4 := by
    have hwbudget : w ≤ c * (q : ℝ) ^ (-η) / (256 * H₀ ^ 2) := by
      dsimp only [w, dirichletLQuadraticConditionalCrossZeroWidth]
      rw [div_le_div_iff₀ (pow_pos hHpos 12) (by positivity)]
      have hAp : A * (q : ℝ) ^ (-2 * η) ≤ (c / 256) * (q : ℝ) ^ (-η) :=
        mul_le_mul hAc hpr hp.le (by positivity)
      calc
        A * (q : ℝ) ^ (-2 * η) * (256 * H₀ ^ 2) ≤
            ((c / 256) * (q : ℝ) ^ (-η)) * (256 * H₀ ^ 2) := by gcongr
        _ = c * (q : ℝ) ^ (-η) * H₀ ^ 2 := by ring
        _ ≤ c * (q : ℝ) ^ (-η) * H ^ 12 := by gcongr
    have hmul : 256 * H₀ ^ 2 * w ≤ c * (q : ℝ) ^ (-η) := by
      have hx := (le_div_iff₀ (by positivity : 0 < 256 * H₀ ^ 2)).mp hwbudget
      simpa only [mul_comm] using hx
    calc
      64 * H₀ ^ 2 * w = (1 / 4 : ℝ) * (256 * H₀ ^ 2 * w) := by ring
      _ ≤ (1 / 4 : ℝ) * (c * (q : ℝ) ^ (-η)) := by gcongr
      _ = c * (q : ℝ) ^ (-η) / 4 := by ring
  have hp1 : (q : ℝ) ^ (-2 * η) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hq1 (by linarith : -2 * η ≤ 0)
  have hwH₀ : w * H₀ ≤ 1 := by
    dsimp only [w, dirichletLQuadraticConditionalCrossZeroWidth]
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hHpos 12)]
    calc
      A * (q : ℝ) ^ (-2 * η) * H₀ ≤ H₀ := by
        have hprod : A * (q : ℝ) ^ (-2 * η) ≤ 1 := by
          calc
            A * (q : ℝ) ^ (-2 * η) ≤ (1 / 2 : ℝ) * 1 :=
              mul_le_mul hAhalf hp1 hp.le (by norm_num)
            _ ≤ 1 := by norm_num
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hprod (zero_le_one.trans hH₀)
      _ ≤ H ^ 12 := hH₀H.trans (by
        simpa only [pow_one] using (pow_le_pow_right₀ hH (by norm_num : 1 ≤ 12)))
      _ = 1 * H ^ 12 := by ring
  have hwInv : w ≤ 1 / H₀ := (le_div_iff₀ (lt_of_lt_of_le zero_lt_one hH₀)).2
    (by simpa [mul_comm] using hwH₀)
  simpa only [H₀, H, w, τ] using ⟨hH₀, hH₀H, hw, hwpay, hwInv⟩

private theorem wu55_central_band_point_bounds
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {A c η T β t : ℝ}
    (hA : 0 < A) (hAc : A ≤ c / 256) (hAhalf : A ≤ 1 / 2)
    (hc : 0 < c) (hη : 0 < η) (hT : 0 < T)
    (hβ : 1 - dirichletLQuadraticConditionalCrossZeroWidth A c η q T ≤ β)
    (ht : |t| ≤ dirichletLQuadraticConditionalCentralHeight c η q T) :
    1 / 2 ≤ β ∧
      1 + Real.log (dirichletLConductorHeightCutoff q t) ≤
        dirichletLQuadraticConditionalCentralH q T ∧
      1 - 1 / Real.log (dirichletLConductorHeightCutoff q t) ≤ β := by
  let H₀ := dirichletLQuadraticConditionalCentralH q T
  let τ := dirichletLQuadraticConditionalCentralHeight c η q T
  let w := dirichletLQuadraticConditionalCrossZeroWidth A c η q T
  have hp := wu55_central_band_parameter_bounds (q := q) hA hAc hAhalf hc hη hT
  dsimp only at hp
  have htT : |t| ≤ T := ht.trans (by
    dsimp only [τ, dirichletLQuadraticConditionalCentralHeight]
    exact min_le_left _ _)
  have hcut := dirichletLConductorHeightCutoff_le_fixedHeightCutoff (q := q) htT
  have hcutpos : (0 : ℝ) < dirichletLConductorHeightCutoff q t := by
    exact_mod_cast Nat.mul_pos (NeZero.pos q) (by simp [dirichletLHeightBlock])
  have hcutR : (dirichletLConductorHeightCutoff q t : ℝ) ≤
      dirichletLNonquadraticConductorLogCutoff q T := by exact_mod_cast hcut
  have hlog : 1 + Real.log (dirichletLConductorHeightCutoff q t) ≤ H₀ := by
    dsimp only [H₀, dirichletLQuadraticConditionalCentralH]
    linarith [Real.log_le_log hcutpos hcutR]
  have hβhalf : 1 / 2 ≤ β := by
    have hq1 : (1 : ℝ) ≤ q := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    have hpq1 : (q : ℝ) ^ (-2 * η) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hq1 (by linarith : -2 * η ≤ 0)
    have Hge : 1 ≤ dirichletLQuadraticConditionalFixedH q τ T := hp.1.trans hp.2.1
    have hw_half : w ≤ 1 / 2 := by
      dsimp only [w, dirichletLQuadraticConditionalCrossZeroWidth]
      rw [div_le_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one Hge) 12)]
      calc
        A * (q : ℝ) ^ (-2 * η) ≤ 1 / 2 := by
          calc
            A * (q : ℝ) ^ (-2 * η) ≤ (1 / 2 : ℝ) * 1 :=
              mul_le_mul hAhalf hpq1 (Real.rpow_nonneg (by positivity) _) (by norm_num)
            _ = 1 / 2 := by ring
        _ ≤ (1 / 2) * (dirichletLQuadraticConditionalFixedH q τ T) ^ 12 := by
          simpa only [mul_one] using
            (mul_le_mul_of_nonneg_left (one_le_pow₀ Hge) (by norm_num : (0 : ℝ) ≤ 1 / 2))
    dsimp only [w] at hw_half hβ
    linarith
  have hnear : 1 - 1 / Real.log (dirichletLConductorHeightCutoff q t) ≤ β := by
    have hlogpos := log_conductorHeightCutoff_pos χ hχ t
    have hwlog : w ≤ 1 / Real.log (dirichletLConductorHeightCutoff q t) := by
      apply (le_div_iff₀ hlogpos).2
      calc
        w * Real.log (dirichletLConductorHeightCutoff q t) ≤ w * H₀ := by
          exact mul_le_mul_of_nonneg_left (by linarith [hlog]) hp.2.2.1.le
        _ ≤ 1 := by
          exact (le_div_iff₀ (lt_of_lt_of_le zero_lt_one hp.1)).mp hp.2.2.2.2
    dsimp only [w] at hwlog hβ
    linarith
  exact ⟨hβhalf, hlog, hnear⟩

theorem norm_LFunction_ge_half_siegel_on_quadraticConditionalCentralBand
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {A c η T β t : ℝ}
    (hA : 0 < A) (hAc : A ≤ c / 256) (hAhalf : A ≤ 1 / 2)
    (hc : 0 < c) (hη : 0 < η) (hT : 0 < T)
    (hSiegel : c * (q : ℝ) ^ (-η) ≤ (χ.LFunction 1).re)
    (hβ : 1 - dirichletLQuadraticConditionalCrossZeroWidth A c η q T ≤ β)
    (hβone : β ≤ 1)
    (ht : |t| ≤ dirichletLQuadraticConditionalCentralHeight c η q T) :
    c * (q : ℝ) ^ (-η) / 2 ≤ ‖χ.LFunction (β + I * t)‖ := by
  let H₀ := dirichletLQuadraticConditionalCentralH q T
  let τ := dirichletLQuadraticConditionalCentralHeight c η q T
  let w := dirichletLQuadraticConditionalCrossZeroWidth A c η q T
  have hp := wu55_central_band_parameter_bounds (q := q) hA hAc hAhalf hc hη hT
  dsimp only at hp
  obtain ⟨hβhalf, hlog, hnear⟩ :=
    wu55_central_band_point_bounds χ hχ hA hAc hAhalf hc hη hT hβ ht
  have hhorizontal := norm_LFunction_sub_le_sixtyfour_mul_conductorHeightLogSq
    χ hχ hβhalf hnear hβone (by norm_num : (1 : ℝ) ≤ 2)
  have hvertical := norm_LFunction_vertical_sub_le_sixtyfour_mul_conductorHeightLogSq χ hχ t
  have hBh : ‖χ.LFunction (1 + t * I) - χ.LFunction (β + t * I)‖ ≤
      64 * H₀ ^ 2 * w := by
    calc
      _ ≤ 64 * (1 + Real.log (dirichletLConductorHeightCutoff q t)) ^ 2 * (1 - β) := by
        simpa using hhorizontal
      _ ≤ 64 * H₀ ^ 2 * w := by
        have hwidth : 1 - β ≤ w := by dsimp only [w] at hβ ⊢; linarith
        gcongr
  have hτpay : 64 * H₀ ^ 2 * τ ≤ c * (q : ℝ) ^ (-η) / 4 := by
    have hτbound : τ ≤ c * (q : ℝ) ^ (-η) / (256 * H₀ ^ 2) := by
      dsimp only [τ, H₀, dirichletLQuadraticConditionalCentralHeight]
      exact min_le_right _ _
    have hH₀pos : 0 < H₀ := lt_of_lt_of_le zero_lt_one hp.1
    have hmul : 256 * H₀ ^ 2 * τ ≤ c * (q : ℝ) ^ (-η) := by
      have hx := (le_div_iff₀ (by positivity : 0 < 256 * H₀ ^ 2)).mp hτbound
      simpa only [mul_comm] using hx
    calc
      64 * H₀ ^ 2 * τ = (1 / 4 : ℝ) * (256 * H₀ ^ 2 * τ) := by ring
      _ ≤ (1 / 4 : ℝ) * (c * (q : ℝ) ^ (-η)) := by gcongr
      _ = c * (q : ℝ) ^ (-η) / 4 := by ring
  have hBv : ‖χ.LFunction (1 + t * I) - χ.LFunction 1‖ ≤
      c * (q : ℝ) ^ (-η) / 4 := by
    calc
      _ ≤ 64 * (1 + Real.log (dirichletLConductorHeightCutoff q t)) ^ 2 * |t| := hvertical
      _ ≤ 64 * H₀ ^ 2 * τ := by gcongr
      _ ≤ _ := hτpay
  have hclose : ‖χ.LFunction (β + I * t) - χ.LFunction 1‖ ≤
      c * (q : ℝ) ^ (-η) / 2 := by
    calc
      _ ≤ ‖χ.LFunction (β + I * t) - χ.LFunction (1 + I * t)‖ +
          ‖χ.LFunction (1 + I * t) - χ.LFunction 1‖ := by
            simpa only [sub_add_sub_cancel] using norm_add_le
              (χ.LFunction (β + I * t) - χ.LFunction (1 + I * t))
              (χ.LFunction (1 + I * t) - χ.LFunction 1)
      _ ≤ 64 * H₀ ^ 2 * w + c * (q : ℝ) ^ (-η) / 4 := by
        gcongr
        · rw [norm_sub_rev]
          simpa [mul_comm] using hBh
        · simpa [mul_comm] using hBv
      _ ≤ c * (q : ℝ) ^ (-η) / 2 := by linarith [hp.2.2.2.1]
  have hLone : c * (q : ℝ) ^ (-η) ≤ ‖χ.LFunction 1‖ :=
    hSiegel.trans (Complex.re_le_norm _)
  calc
    c * (q : ℝ) ^ (-η) / 2
        ≤ ‖χ.LFunction 1‖ - ‖χ.LFunction (β + I * t) - χ.LFunction 1‖ := by linarith
    _ ≤ ‖χ.LFunction (β + I * t)‖ := by
      have htri := norm_add_le
        (χ.LFunction 1 - χ.LFunction (β + I * t)) (χ.LFunction (β + I * t))
      rw [sub_add_cancel] at htri
      have hrev : ‖χ.LFunction 1 - χ.LFunction (β + I * t)‖ =
          ‖χ.LFunction (β + I * t) - χ.LFunction 1‖ := norm_sub_rev _ _
      rw [hrev] at htri
      linarith

theorem norm_logDerivative_le_on_quadraticConditionalCentralBand
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {A c η T β t : ℝ}
    (hA : 0 < A) (hAc : A ≤ c / 256) (hAhalf : A ≤ 1 / 2)
    (hc : 0 < c) (hη : 0 < η) (hT : 0 < T)
    (hSiegel : c * (q : ℝ) ^ (-η) ≤ (χ.LFunction 1).re)
    (hβ : 1 - dirichletLQuadraticConditionalCrossZeroWidth A c η q T ≤ β)
    (hβone : β ≤ 1)
    (ht : |t| ≤ dirichletLQuadraticConditionalCentralHeight c η q T) :
    ‖deriv χ.LFunction (β + I * t) / χ.LFunction (β + I * t)‖ ≤
      (128 * (dirichletLQuadraticConditionalCentralH q T) ^ 2) /
        (c * (q : ℝ) ^ (-η)) := by
  have hlower := norm_LFunction_ge_half_siegel_on_quadraticConditionalCentralBand
    χ hχ hA hAc hAhalf hc hη hT hSiegel hβ hβone ht
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hden : 0 < c * (q : ℝ) ^ (-η) := mul_pos hc (Real.rpow_pos_of_pos hq _)
  obtain ⟨hβhalf, hlog, hnear⟩ :=
    wu55_central_band_point_bounds χ hχ hA hAc hAhalf hc hη hT hβ ht
  have hderiv := norm_deriv_LFunction_le_sixtyfour_mul_one_add_log_sq_conductorHeightCutoff
    χ hχ hβhalf (by linarith) hnear
  rw [norm_div]
  calc
    ‖deriv χ.LFunction (β + I * t)‖ / ‖χ.LFunction (β + I * t)‖
        ≤ ‖deriv χ.LFunction (β + I * t)‖ /
            (c * (q : ℝ) ^ (-η) / 2) := by
          exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hlower
    _ ≤ (64 * (1 + Real.log (dirichletLConductorHeightCutoff q t)) ^ 2) /
            (c * (q : ℝ) ^ (-η) / 2) := by
          exact div_le_div_of_nonneg_right hderiv (by positivity)
    _ ≤ (64 * (dirichletLQuadraticConditionalCentralH q T) ^ 2) /
            (c * (q : ℝ) ^ (-η) / 2) := by
          gcongr
    _ = (128 * (dirichletLQuadraticConditionalCentralH q T) ^ 2) /
            (c * (q : ℝ) ^ (-η)) := by field_simp; ring

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLQuadraticConditionalAnnularLogDerivative

open Complex Set

namespace AnalyticNumberTheory.LargeSieve

open DirichletLGlobalConductorLogValueBound

open DirichletLGlobalConductorLogDerivativeBound

set_option maxHeartbeats 800000 in

private theorem wu56_fixedH_annular_bounds
    {q : ℕ} [NeZero q] {τ T t : ℝ}
    (hτ : 0 < τ) (hτT : τ ≤ T) (htlow : τ ≤ |t|) (htT : |t| ≤ T) :
    let H := dirichletLQuadraticConditionalFixedH q τ T
    1 ≤ H ∧
      1 + Real.log q ≤ H ∧
      1 + Real.log (|2 * t| + 2) + 1 / |2 * t| ≤ H ∧
      1 + Real.log (dirichletLConductorHeightCutoff q t) ≤ H := by
  dsimp only
  have hHt := dirichletLQuadraticConditionalPowerZeroFreeH_le_fixedH
    (q := q) hτ hτT htlow htT
  have hHone := one_le_dirichletLQuadraticConditionalPowerZeroFreeH q t
  have hcond := one_add_log_conductorHeightCutoff_le_quadraticH q t
  have ht : t ≠ 0 := by
    intro ht
    subst t
    simp only [abs_zero] at htlow
    linarith
  have hpole := one_add_log_twoHeight_add_inv_le_quadraticH q ht
  have hqcut : q ≤ dirichletLConductorHeightCutoff q t := by
    unfold dirichletLConductorHeightCutoff
    exact Nat.le_mul_of_pos_right q (by simp [dirichletLHeightBlock])
  have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hcast : (q : ℝ) ≤ dirichletLConductorHeightCutoff q t := by exact_mod_cast hqcut
  have hlogq := Real.log_le_log hqpos hcast
  exact ⟨hHone.trans hHt, (by linarith [hcond.trans hHt]),
    hpole.trans hHt, hcond.trans hHt⟩

set_option maxHeartbeats 800000 in

private theorem wu56_powerWidth_le_half_and_inv_log
    {A p H L : ℝ} (hA : 0 < A) (hAhalf : A ≤ 1 / 2)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hH1 : 1 ≤ H)
    (hL : 0 < L) (hLH : L ≤ H) :
    let x := A * p / H ^ 12
    x ≤ 1 / 2 ∧ x ≤ 1 / L := by
  dsimp only
  have hH : 0 < H := zero_lt_one.trans_le hH1
  have hAp : A * p ≤ A := mul_le_of_le_one_right hA.le hp1
  have hHpow : 1 ≤ H ^ 12 := one_le_pow₀ hH1
  have hhalf : A * p / H ^ 12 ≤ 1 / 2 := by
    calc
      A * p / H ^ 12 ≤ A := by
        rw [div_le_iff₀ (pow_pos hH 12)]
        exact hAp.trans (le_mul_of_one_le_right hA.le hHpow)
      _ ≤ 1 / 2 := hAhalf
  refine ⟨hhalf, (le_div_iff₀ hL).2 ?_⟩
  calc
    A * p / H ^ 12 * L ≤ A * p / H ^ 12 * H :=
      mul_le_mul_of_nonneg_left hLH (by positivity)
    _ ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hH 12), one_mul]
      have hAp1 : A * p ≤ 1 := hAp.trans (hAhalf.trans (by norm_num))
      have hHle : H ≤ H ^ 12 := by
        calc
          H = H * 1 := (mul_one H).symm
          _ ≤ H * H ^ 11 := mul_le_mul_of_nonneg_left (one_le_pow₀ hH1) hH.le
          _ = H ^ 12 := by ring
      exact (mul_le_of_le_one_left hH.le hAp1).trans hHle

set_option maxHeartbeats 800000 in

theorem norm_LFunction_ge_on_quadraticConditionalAnnulus
    (Z : ℝ) (hZ : 0 < Z)
    (hzeta : ∀ (x u : ℝ), 0 < x → x ≤ 1 → u ≠ 0 →
      ‖riemannZeta (1 + x + I * u)‖ ≤
        Z * (1 + Real.log (|u| + 2) + 1 / |u|))
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hquad : χ ^ 2 = 1) (hχ : χ ≠ 1)
    {A η τ T β t : ℝ}
    (hA : 0 < A) (hAhalf : A ≤ 1 / 2)
    (hAsmall : A ≤ 1 / (16 * Z * 192 ^ 4))
    (hη : 0 < η) (hτ : 0 < τ) (hτT : τ ≤ T)
    (hβ : dirichletLQuadraticConditionalFixedLeft A η q τ T ≤ β)
    (hβone : β ≤ 1) (htlow : τ ≤ |t|) (htT : |t| ≤ T) :
    let H := dirichletLQuadraticConditionalFixedH q τ T
    let x := A * (q : ℝ) ^ (-2 * η) / H ^ 12
    64 * H ^ 2 * x ≤ ‖χ.LFunction (β + I * t)‖ := by
  dsimp only
  let H : ℝ := dirichletLQuadraticConditionalFixedH q τ T
  let p : ℝ := (q : ℝ) ^ (-2 * η)
  let x : ℝ := A * p / H ^ 12
  change 64 * H ^ 2 * x ≤ ‖χ.LFunction (β + I * t)‖
  have hb := wu56_fixedH_annular_bounds (q := q) hτ hτT htlow htT
  dsimp only at hb
  have hH1 : 1 ≤ H := by simpa only [H] using hb.1
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one hH1
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hp : 0 < p := by
    dsimp only [p]
    exact Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hq1) _
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    simpa using Real.rpow_le_rpow_of_exponent_le hq1 (by linarith : -2 * η ≤ 0)
  have hx : 0 < x := by dsimp only [x]; positivity
  have hlogH : 1 + Real.log (dirichletLConductorHeightCutoff q t) ≤ H := by
    simpa only [H] using hb.2.2.2
  obtain ⟨hxhalf, hxlog⟩ := wu56_powerWidth_le_half_and_inv_log
    hA hAhalf hp.le hp1 hH1 (log_conductorHeightCutoff_pos χ hχ t)
      (by linarith only [hlogH])
  have hx1 : x ≤ 1 := hxhalf.trans (by norm_num)
  have hβleft : 1 - x ≤ β := by
    simpa only [dirichletLQuadraticConditionalFixedLeft, x, p, H] using hβ
  have hβhalf : 1 / 2 ≤ β := by linarith only [hβleft, hxhalf]
  have hnear : 1 - 1 / Real.log (dirichletLConductorHeightCutoff q t) ≤ β := by
    linarith only [hβleft, hxlog]
  have hdiff0 := norm_LFunction_sub_le_sixtyfour_mul_conductorHeightLogSq
    χ hχ (σ₁ := β) (σ₂ := 1 + x) (t := t) hβhalf hnear
      (by linarith) (by linarith [hx1] : 1 + x ≤ 2)
  have hdiff :
      ‖χ.LFunction (1 + x + I * t) - χ.LFunction (β + I * t)‖ ≤
        128 * H ^ 2 * x := by
    calc
      _ ≤ 64 * (1 + Real.log (dirichletLConductorHeightCutoff q t)) ^ 2 *
          ((1 + x) - β) := by
            convert hdiff0 using 1; push_cast; ring
      _ ≤ 64 * H ^ 2 * (2 * x) := by
        have hwidth : 1 - β ≤ x := by linarith
        have hinterval : 0 ≤ (1 + x) - β := by linarith
        have htwo : (1 + x) - β ≤ 2 * x := by linarith
        gcongr
      _ = 128 * H ^ 2 * x := by ring
  have ht : t ≠ 0 := by
    intro ht
    subst t
    simp only [abs_zero] at htlow
    linarith
  have htriv : ‖DirichletCharacter.LFunctionTrivChar q (1 + x)‖ ≤ 2 / x := by
    rw [DirichletCharacter.LFunctionTrivChar]
    calc
      ‖(1 : DirichletCharacter ℂ q).LFunction (1 + x)‖ ≤ 1 + 1 / x := by
        convert norm_dirichletLFunction_le
          (1 : DirichletCharacter ℂ q) (1 + x) 0 (by linarith) using 1 <;> norm_num
      _ ≤ 2 / x := by
        rw [le_div_iff₀ hx]
        field_simp [ne_of_gt hx]
        linarith
  have hsquare := norm_quadraticSquare_LFunction_le_principalPolePlusLog
    Z hzeta χ hquad hx hx1 ht
  have hprod : 1 ≤
      ‖DirichletCharacter.LFunctionTrivChar q (1 + x)‖ ^ 3 *
        ‖χ.LFunction (1 + x + I * t)‖ ^ 4 *
        ‖(χ ^ 2).LFunction (1 + x + I * (2 * t))‖ := by
    have hpv := χ.norm_LFunction_product_ge_one hx t
    convert (show 1 ≤
        ‖DirichletCharacter.LFunctionTrivChar q (1 + x)‖ ^ 3 *
          ‖χ.LFunction (1 + x + I * t)‖ ^ 4 *
          ‖(χ ^ 2).LFunction (1 + x + 2 * I * t)‖ by
      simpa only [norm_mul, norm_pow] using hpv) using 1; ring
  by_contra! hlow
  have hright : ‖χ.LFunction (1 + x + I * t)‖ < 192 * H ^ 2 * x := by
    have htri := norm_add_le
      (χ.LFunction (1 + x + I * t) - χ.LFunction (β + I * t))
      (χ.LFunction (β + I * t))
    rw [sub_add_cancel] at htri
    nlinarith
  have hSpos : 0 < 1 + Real.log (|2 * t| + 2) + 1 / |2 * t| := by
    have habs : 0 < |2 * t| := abs_pos.mpr (mul_ne_zero (by norm_num) ht)
    have hlogtwo : 0 ≤ Real.log (|2 * t| + 2) :=
      Real.log_nonneg (by linarith [abs_nonneg (2 * t)])
    positivity
  have hmajor : 1 < (2 / x) ^ 3 * (192 * H ^ 2 * x) ^ 4 *
      ((1 + Real.log q) *
        (Z * (1 + Real.log (|2 * t| + 2) + 1 / |2 * t|))) := by
    calc
      1 ≤ ‖DirichletCharacter.LFunctionTrivChar q (1 + x)‖ ^ 3 *
          ‖χ.LFunction (1 + x + I * t)‖ ^ 4 *
          ‖(χ ^ 2).LFunction (1 + x + I * (2 * t))‖ := hprod
      _ ≤ (2 / x) ^ 3 * ‖χ.LFunction (1 + x + I * t)‖ ^ 4 *
          ‖(χ ^ 2).LFunction (1 + x + I * (2 * t))‖ := by gcongr
      _ ≤ (2 / x) ^ 3 * ‖χ.LFunction (1 + x + I * t)‖ ^ 4 *
          ((1 + Real.log q) *
            (Z * (1 + Real.log (|2 * t| + 2) + 1 / |2 * t|))) := by gcongr
      _ < _ := by gcongr
  have hmajorH : 1 < (2 / x) ^ 3 * (192 * H ^ 2 * x) ^ 4 *
      (H * (Z * H)) := by
    have hqH : 1 + Real.log q ≤ H := by simpa only [H] using hb.2.1
    have hSH : 1 + Real.log (|2 * t| + 2) + 1 / |2 * t| ≤ H := by
      simpa only [H] using hb.2.2.1
    have hfactorUpper :
        (1 + Real.log q) *
            (Z * (1 + Real.log (|2 * t| + 2) + 1 / |2 * t|)) ≤ H * (Z * H) := by
      gcongr
    exact hmajor.trans_le
      (mul_le_mul_of_nonneg_left hfactorUpper (by positivity))
  have hmul := mul_lt_mul_of_pos_left hmajorH (pow_pos hx 3)
  have hcontr : x ^ 3 < 8 * Z * 192 ^ 4 * H ^ 10 * x ^ 4 := by
    calc
      x ^ 3 = x ^ 3 * 1 := by ring
      _ < x ^ 3 * ((2 / x) ^ 3 * (192 * H ^ 2 * x) ^ 4 *
          (H * (Z * H))) := hmul
      _ = 8 * Z * 192 ^ 4 * H ^ 10 * x ^ 4 := by
        field_simp [ne_of_gt hx]
        ring
  have hdenpos : 0 < 16 * Z * 192 ^ 4 := by positivity
  have hZA : 16 * Z * 192 ^ 4 * A ≤ 1 := by
    simpa only [mul_comm, mul_left_comm, mul_assoc] using
      (le_div_iff₀ hdenpos).mp hAsmall
  have hZAp : 16 * Z * 192 ^ 4 * A * p ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) hp1).trans hZA
  have hfactor : 8 * Z * 192 ^ 4 * A * p / H ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (pow_pos hH 2)]
    nlinarith [one_le_pow₀ hH1 (n := 2)]
  have hid : 8 * Z * 192 ^ 4 * H ^ 10 * x ^ 4 =
      (8 * Z * 192 ^ 4 * A * p / H ^ 2) * x ^ 3 := by
    dsimp only [x]
    field_simp [ne_of_gt hH]
  rw [hid] at hcontr
  have hhalf :
      (8 * Z * 192 ^ 4 * A * p / H ^ 2) * x ^ 3 ≤ (1 / 2) * x ^ 3 :=
    mul_le_mul_of_nonneg_right hfactor (pow_nonneg hx.le 3)
  nlinarith [pow_pos hx 3]

set_option maxHeartbeats 800000 in

theorem norm_logDerivative_le_on_quadraticConditionalAnnulus
    (Z : ℝ) (hZ : 0 < Z)
    (hzeta : ∀ (x u : ℝ), 0 < x → x ≤ 1 → u ≠ 0 →
      ‖riemannZeta (1 + x + I * u)‖ ≤
        Z * (1 + Real.log (|u| + 2) + 1 / |u|))
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hquad : χ ^ 2 = 1) (hχ : χ ≠ 1)
    {A η τ T β t : ℝ}
    (hA : 0 < A) (hAhalf : A ≤ 1 / 2)
    (hAsmall : A ≤ 1 / (16 * Z * 192 ^ 4))
    (hη : 0 < η) (hτ : 0 < τ) (hτT : τ ≤ T)
    (hβ : dirichletLQuadraticConditionalFixedLeft A η q τ T ≤ β)
    (hβone : β ≤ 1) (htlow : τ ≤ |t|) (htT : |t| ≤ T) :
    ‖deriv χ.LFunction (β + I * t) / χ.LFunction (β + I * t)‖ ≤
      (dirichletLQuadraticConditionalFixedH q τ T) ^ 12 /
        (A * (q : ℝ) ^ (-2 * η)) := by
  let H : ℝ := dirichletLQuadraticConditionalFixedH q τ T
  let p : ℝ := (q : ℝ) ^ (-2 * η)
  let x : ℝ := A * p / H ^ 12
  change ‖deriv χ.LFunction (β + I * t) / χ.LFunction (β + I * t)‖ ≤
    H ^ 12 / (A * p)
  have hb := wu56_fixedH_annular_bounds (q := q) hτ hτT htlow htT
  dsimp only at hb
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one (by simpa only [H] using hb.1)
  have hp : 0 < p := by
    dsimp only [p]
    exact Real.rpow_pos_of_pos (by exact_mod_cast NeZero.pos q) _
  have hx : 0 < x := by dsimp only [x]; positivity
  have hlower := norm_LFunction_ge_on_quadraticConditionalAnnulus
    Z hZ hzeta χ hquad hχ hA hAhalf hAsmall hη hτ hτT hβ hβone htlow htT
  dsimp only at hlower
  have hH1 : 1 ≤ H := by simpa only [H] using hb.1
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    simpa using Real.rpow_le_rpow_of_exponent_le hq1 (by linarith : -2 * η ≤ 0)
  have hlogH : 1 + Real.log (dirichletLConductorHeightCutoff q t) ≤ H := by
    simpa only [H] using hb.2.2.2
  obtain ⟨hxhalf, hxlog⟩ := wu56_powerWidth_le_half_and_inv_log
    hA hAhalf hp.le hp1 hH1 (log_conductorHeightCutoff_pos χ hχ t)
      (by linarith only [hlogH])
  have hβleft : 1 - x ≤ β := by
    simpa only [dirichletLQuadraticConditionalFixedLeft, x, p, H] using hβ
  have hβhalf : 1 / 2 ≤ β := by linarith only [hβleft, hxhalf]
  have hnear : 1 - 1 / Real.log (dirichletLConductorHeightCutoff q t) ≤ β := by
    linarith only [hβleft, hxlog]
  have hderiv := norm_deriv_LFunction_le_sixtyfour_mul_one_add_log_sq_conductorHeightCutoff
    χ hχ hβhalf (hβone.trans (by norm_num)) hnear
  rw [norm_div]
  calc
    ‖deriv χ.LFunction (β + I * t)‖ / ‖χ.LFunction (β + I * t)‖
        ≤ (64 * H ^ 2) / ‖χ.LFunction (β + I * t)‖ := by
          exact div_le_div_of_nonneg_right (hderiv.trans (by gcongr)) (norm_nonneg _)
    _ ≤ (64 * H ^ 2) / (64 * H ^ 2 * x) := by
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlower
    _ = H ^ 12 / (A * p) := by
      dsimp only [x, p]
      field_simp [ne_of_gt hH, ne_of_gt hA, ne_of_gt hp]

set_option maxHeartbeats 800000 in

theorem norm_logDerivative_le_on_quadraticConditionalWholeBand
    (Z : ℝ) (hZ : 0 < Z)
    (hzeta : ∀ (x u : ℝ), 0 < x → x ≤ 1 → u ≠ 0 →
      ‖riemannZeta (1 + x + I * u)‖ ≤
        Z * (1 + Real.log (|u| + 2) + 1 / |u|))
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hquad : χ ^ 2 = 1) (hχ : χ ≠ 1)
    {A c η T β t : ℝ}
    (hA : 0 < A) (hAc : A ≤ c / 256) (hAhalf : A ≤ 1 / 2)
    (hAsmall : A ≤ 1 / (16 * Z * 192 ^ 4))
    (hc : 0 < c) (hη : 0 < η) (hT : 0 < T)
    (hSiegel : c * (q : ℝ) ^ (-η) ≤ (χ.LFunction 1).re)
    (hβ : 1 - dirichletLQuadraticConditionalCrossZeroWidth A c η q T ≤ β)
    (hβone : β ≤ 1) (htT : |t| ≤ T) :
    ‖deriv χ.LFunction (β + I * t) / χ.LFunction (β + I * t)‖ ≤
      (128 * (dirichletLQuadraticConditionalCentralH q T) ^ 2) /
          (c * (q : ℝ) ^ (-η)) +
        (dirichletLQuadraticConditionalFixedH q
          (dirichletLQuadraticConditionalCentralHeight c η q T) T) ^ 12 /
          (A * (q : ℝ) ^ (-2 * η)) := by
  let τ := dirichletLQuadraticConditionalCentralHeight c η q T
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hcut : (1 : ℝ) ≤ dirichletLNonquadraticConductorLogCutoff q T := by
    exact_mod_cast (show 1 ≤ dirichletLNonquadraticConductorLogCutoff q T by
      unfold dirichletLNonquadraticConductorLogCutoff
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne q) (by
        unfold dirichletLNonquadraticConductorLogHeightBlock
        omega)))
  have hH₀ : 0 < dirichletLQuadraticConditionalCentralH q T := by
    dsimp only [dirichletLQuadraticConditionalCentralH]
    linarith [Real.log_nonneg hcut]
  have hτ : 0 < τ := by
    dsimp only [τ, dirichletLQuadraticConditionalCentralHeight]
    exact lt_min hT (by positivity)
  have hτT : τ ≤ T := by
    dsimp only [τ, dirichletLQuadraticConditionalCentralHeight]
    exact min_le_left _ _
  have hcentralNonneg : 0 ≤
      (128 * (dirichletLQuadraticConditionalCentralH q T) ^ 2) /
        (c * (q : ℝ) ^ (-η)) := by positivity
  have hannularNonneg : 0 ≤
      (dirichletLQuadraticConditionalFixedH q τ T) ^ 12 /
        (A * (q : ℝ) ^ (-2 * η)) := by positivity
  by_cases htcentral : |t| ≤ τ
  · have hcbd := norm_logDerivative_le_on_quadraticConditionalCentralBand
      χ hχ hA hAc hAhalf hc hη hT hSiegel hβ hβone
        (by simpa only [τ] using htcentral)
    exact hcbd.trans (le_add_of_nonneg_right (by simpa only [τ] using hannularNonneg))
  · have htlow : τ ≤ |t| := le_of_not_ge htcentral
    have habd := norm_logDerivative_le_on_quadraticConditionalAnnulus
      Z hZ hzeta χ hquad hχ hA hAhalf hAsmall hη hτ hτT
        (by simpa only [dirichletLQuadraticConditionalFixedLeft,
          dirichletLQuadraticConditionalCrossZeroWidth, τ] using hβ)
        hβone htlow htT
    exact habd.trans (by
      simpa only [τ] using le_add_of_nonneg_left hcentralNonneg)

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma132ExactParityTail

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers

set_option maxHeartbeats 800000 in

private def wu356_finiteSourceRecursionIndices (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun n => n % 2 = N % 2)

set_option maxHeartbeats 800000 in

private lemma wu356_finiteSourceRecursionIntegrand_eq
    (β : ℝ) (N : ℕ) (t : ℝ) :
    (∑ n ∈ wu356_finiteSourceRecursionIndices N,
      suzukiLayer 1 β (n - 1) (t - 1)) =
      finiteSourceLayer 1 β (N - 1) (t - 1) := by
  classical
  unfold wu356_finiteSourceRecursionIndices finiteSourceLayer
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun m _ => m + 1)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    constructor <;> omega
  · intro a ha b hb hab
    omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨n - 1, by omega, by omega⟩
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    congr 1

set_option maxHeartbeats 800000 in

private lemma wu356_shifted_predecessor_continuousOn
    {n : ℕ} (hn : 2 ≤ n) {x B : ℝ}
    (hx : 2 + ((n % 2 : ℕ) : ℝ) ≤ x) :
    ContinuousOn (fun t => suzukiLayer 1 2 (n - 1) (t - 1)) (Icc x B) := by
  have hc : ContinuousOn (suzukiLayer 1 2 (n - 1))
      (KappaOneModel.closedDomain 2 (n - 1)) := by
    apply (KappaOneModel.regular (by norm_num : (1 : ℝ) < 2) (n - 1)).continuous.congr
    intro s hs
    exact (KappaOneModel.layer_eq_suzukiLayer 2 (n - 1) s).symm
  apply hc.comp (continuous_id.sub continuous_const).continuousOn
  intro t ht
  rcases ht with ⟨hxt, htB⟩
  unfold KappaOneModel.closedDomain KappaOneModel.eps
  simp only [Set.mem_Ici]
  have hmod : (n - 1) % 2 = 1 - n % 2 := by omega
  rw [hmod]
  have hnmod : n % 2 ≤ 1 := by omega
  have hsumNat : n % 2 + (1 - n % 2) = 1 := by omega
  have hsum : ((n % 2 : ℕ) : ℝ) + ((1 - n % 2 : ℕ) : ℝ) = 1 := by
    exact_mod_cast hsumNat
  change 2 - ((1 - n % 2 : ℕ) : ℝ) ≤ t - 1
  linarith

set_option maxHeartbeats 800000 in

private lemma wu356_shifted_predecessor_zero
    {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 2 + (n : ℝ) ≤ t) :
    suzukiLayer 1 2 (n - 1) (t - 1) = 0 := by
  apply suzukiLayer_eq_zero_of_le
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  rw [hcast]
  linarith

set_option maxHeartbeats 800000 in

private lemma wu356_suzukiLayerNumerator_eq_sourceRecursion_of_two_le
    (β s : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    suzukiLayerNumerator 1 β n s =
      ∫ t in recursionLower β s n..(β + n),
        suzukiLayer 1 β (n - 1) (t - 1) := by
  exact SuzukiFiniteContinuousLayers.suzukiLayerNumerator_eq_sourceRecursion_of_two_le
    β s hn

set_option maxHeartbeats 800000 in

lemma compact_tail_integral
    {f : ℝ → ℝ} {x B : ℝ}
    (hcont : ContinuousOn f (Icc x B))
    (hzero : ∀ t, B ≤ t → f t = 0) :
    IntegrableOn f (Ioi x) ∧
      (∫ t in Ioi x, f t) = ∫ t in min x B..B, f t := by
  by_cases hxb : x ≤ B
  · have hIcc : IntegrableOn f (Icc x B) := hcont.integrableOn_Icc
    have hIoc : IntegrableOn f (Ioc x B) :=
      hIcc.mono_set Ioc_subset_Icc_self
    have heq : (Ioi x).indicator f = (Ioc x B).indicator f := by
      funext t
      by_cases hxt : x < t
      · by_cases htB : t ≤ B
        · simp [Set.indicator, hxt, htB]
        · have hz : f t = 0 := hzero t (le_of_not_ge htB)
          simp [Set.indicator, hxt, htB, hz]
      · simp [Set.indicator, hxt]
    have hInd : Integrable ((Ioi x).indicator f) :=
      (hIoc.integrable_indicator measurableSet_Ioc).congr
        (Filter.Eventually.of_forall fun t => congrFun heq.symm t)
    refine ⟨(integrable_indicator_iff measurableSet_Ioi).mp hInd, ?_⟩
    rw [min_eq_left hxb, intervalIntegral.integral_of_le hxb,
      ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc, heq]
  · have hBx : B ≤ x := le_of_not_ge hxb
    have hzIoi : EqOn f 0 (Ioi x) := by
      intro t ht
      exact hzero t (hBx.trans ht.le)
    have hInt : IntegrableOn f (Ioi x) :=
      (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi x)).congr_fun
        (fun t ht => (hzIoi ht).symm) measurableSet_Ioi
    refine ⟨hInt, ?_⟩
    rw [min_eq_right hBx, intervalIntegral.integral_same]
    exact integral_eq_zero_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hzIoi ht)

set_option maxHeartbeats 800000 in

private lemma wu356_suzukiLayer_finite_tail
    {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : 2 + ((n % 2 : ℕ) : ℝ) ≤ x) :
    IntegrableOn (fun t => suzukiLayer 1 2 (n - 1) (t - 1)) (Ioi x) ∧
      x * suzukiLayer 1 2 n x =
        ∫ t in Ioi x, suzukiLayer 1 2 (n - 1) (t - 1) := by
  let B : ℝ := 2 + (n : ℝ)
  have hcompact := compact_tail_integral
    (wu356_shifted_predecessor_continuousOn hn (B := B) hx)
    (fun t ht => wu356_shifted_predecessor_zero hn ht)
  refine ⟨hcompact.1, ?_⟩
  have hxpos : 0 < x := by
    have : (0 : ℝ) ≤ ((n % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hlower : recursionLower 2 x n = min x B := by
    unfold recursionLower B sourceEpsilon
    have hepsNat : n % 2 ≤ 1 :=
      Nat.le_of_lt_succ (Nat.mod_lt n (by norm_num : 0 < 2))
    have heps : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hepsNat
    have hmax : max x (2 + (n % 2 : ℕ)) = x := by
      apply max_eq_left
      linarith
    rw [hmax]
  rw [suzukiLayer_eq_inv_rpow_mul_numerator,
    show x ^ (1 : ℝ) = x by norm_num,
    ← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul]
  rw [wu356_suzukiLayerNumerator_eq_sourceRecursion_of_two_le 2 x hn, hlower]
  exact hcompact.2.symm

set_option maxHeartbeats 800000 in

private lemma wu356_finiteSourceLayer_eq_recursion_sum
    {N : ℕ} {x : ℝ}
    (hx : 2 + ((N % 2 : ℕ) : ℝ) ≤ x) :
    finiteSourceLayer 1 2 N x =
      ∑ n ∈ wu356_finiteSourceRecursionIndices N, suzukiLayer 1 2 n x := by
  classical
  unfold finiteSourceLayer wu356_finiteSourceRecursionIndices
  symm
  conv_rhs => rw [← Finset.sum_filter]
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
  · intro n hn hnsmall
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    have hn1 : n = 1 := by
      have : ¬ 2 ≤ n := by
        intro h2
        apply hnsmall
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨h2, hn.1.2⟩, hn.2⟩
      omega
    subst n
    apply suzukiLayer_eq_zero_of_le
    have hNodd : N % 2 = 1 := by omega
    rw [hNodd] at hx
    norm_num at hx
    norm_num
    linarith

set_option maxHeartbeats 800000 in

theorem Lemma132FiniteTailIdentity_exactRecursionThreshold :
    ∀ (N : ℕ) (x : ℝ), 2 ≤ N →
      2 + ((N % 2 : ℕ) : ℝ) ≤ x →
      IntegrableOn (fun t => finiteSourceLayer 1 2 (N - 1) (t - 1)) (Ioi x) ∧
      x * finiteSourceLayer 1 2 N x =
        ∫ t in Ioi x, finiteSourceLayer 1 2 (N - 1) (t - 1) := by
  intro N x _hN hx
  let S := wu356_finiteSourceRecursionIndices N
  have hterm : ∀ n ∈ S,
      IntegrableOn (fun t => suzukiLayer 1 2 (n - 1) (t - 1)) (Ioi x) ∧
        x * suzukiLayer 1 2 n x =
          ∫ t in Ioi x, suzukiLayer 1 2 (n - 1) (t - 1) := by
    intro n hn
    have hmem := Finset.mem_filter.mp hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hmem.1).1
    have hnpar : n % 2 = N % 2 := hmem.2
    apply wu356_suzukiLayer_finite_tail hn2
    rw [hnpar]
    exact hx
  have hsumInt : IntegrableOn
      (fun t => ∑ n ∈ S, suzukiLayer 1 2 (n - 1) (t - 1)) (Ioi x) :=
    integrable_finsetSum S (fun n hn => (hterm n hn).1)
  have hfun : (fun t => ∑ n ∈ S, suzukiLayer 1 2 (n - 1) (t - 1)) =
      (fun t => finiteSourceLayer 1 2 (N - 1) (t - 1)) := by
    funext t
    exact wu356_finiteSourceRecursionIntegrand_eq 2 N t
  have htargetInt : IntegrableOn
      (fun t => finiteSourceLayer 1 2 (N - 1) (t - 1)) (Ioi x) := by
    rwa [← hfun]
  refine ⟨htargetInt, ?_⟩
  rw [wu356_finiteSourceLayer_eq_recursion_sum hx, Finset.mul_sum]
  calc
    (∑ n ∈ S, x * suzukiLayer 1 2 n x) =
        ∑ n ∈ S, ∫ t in Ioi x, suzukiLayer 1 2 (n - 1) (t - 1) := by
          apply Finset.sum_congr rfl
          intro n hn
          exact (hterm n hn).2
    _ = ∫ t in Ioi x, ∑ n ∈ S, suzukiLayer 1 2 (n - 1) (t - 1) := by
          symm
          exact integral_finsetSum S (fun n hn => (hterm n hn).1)
    _ = ∫ t in Ioi x, finiteSourceLayer 1 2 (N - 1) (t - 1) := by
          apply integral_congr_ae
          filter_upwards [] with t
          exact wu356_finiteSourceRecursionIntegrand_eq 2 N t

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLTwistedSmoothedPerron

open Set Function Filter Complex Real MeasureTheory

open ArithmeticFunction (vonMangoldt)



namespace DirichletCharacter

variable {q : ℕ} [NeZero q]

noncomputable def twistedVonMangoldtCoeff (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * χ n

noncomputable def twistedSmoothedPsi (χ : DirichletCharacter ℂ q)
    (ν : ℝ → ℝ) (ε X : ℝ) : ℂ :=
  ∑' n : ℕ, twistedVonMangoldtCoeff χ n * Smooth1 ν ε (n / X)

noncomputable def twistedSmoothedPerronIntegrand (χ : DirichletCharacter ℂ q)
    (ν : ℝ → ℝ) (ε X : ℝ) (s : ℂ) : ℂ :=
  (-deriv (LFunction χ) s / LFunction χ s) *
    mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) s * (X : ℂ) ^ s

lemma neg_logDeriv_LFunction_eq_tsum_twistedVonMangoldtCoeff
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    -deriv (LFunction χ) s / LFunction χ s =
      ∑' n : ℕ, twistedVonMangoldtCoeff χ n / (n : ℂ) ^ s := by
  rw [← LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction χ hs]
  dsimp [LSeries, LSeries.term]
  nth_rewrite 2 [Summable.tsum_eq_add_tsum_ite (b := 0) ?_]
  · simp [twistedVonMangoldtCoeff, mul_comm]
  · have h := LSeriesSummable_twist_vonMangoldt χ hs
    dsimp [LSeriesSummable] at h
    convert! h
    rename ℕ => n
    by_cases hn : n = 0 <;> simp [LSeries.term, twistedVonMangoldtCoeff, hn, mul_comm]

omit [NeZero q] in

lemma twistedSmoothedPerron_aux_tsum_integral
    (χ : DirichletCharacter ℂ q) {ν : ℝ → ℝ}
    (diffν : ContDiff ℝ 1 ν)
    (νpos : ∀ x > 0, 0 ≤ ν x)
    (suppν : support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1)
    {X : ℝ} (X_pos : 0 < X) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1)
    {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) :
    ∫ t : ℝ, ∑' n : ℕ,
      twistedVonMangoldtCoeff χ n / (n : ℂ) ^ (σ + t * I) *
        mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + t * I) *
          (X : ℂ) ^ (σ + t * I) =
    ∑' n : ℕ, ∫ t : ℝ,
      twistedVonMangoldtCoeff χ n / (n : ℂ) ^ (σ + t * I) *
        mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + t * I) *
          (X : ℂ) ^ (σ + t * I) := by
  have cont_mellin_smooth : Continuous fun a : ℝ ↦
      mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + a * I) := by
    rw [← continuousOn_univ]
    refine ContinuousOn.comp' ?_ ?_ ?_ (t := {z : ℂ | 0 < z.re})
    · refine continuousOn_of_forall_continuousAt ?_
      intro z hz
      exact (Smooth1MellinDifferentiable diffν suppν ⟨εpos, ε_lt_one⟩
        νpos mass_one hz).continuousAt
    · fun_prop
    · simp only [mapsTo_univ_iff, mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re,
        mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, forall_const]
      linarith
  have norm_nat_cpow_vertical : ∀ a : ℝ, ∀ n : ℕ,
      ‖(n : ℂ) ^ ((σ : ℂ) + a * I)‖₊ = n ^ σ := by
    intro a n
    simp_rw [← norm_toNNReal]
    rw [norm_natCast_cpow_of_re_ne_zero _ (by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, ne_eq]
      linarith)]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero,
      Real.toNNReal_of_nonneg <| rpow_nonneg (y := σ) (x := n) (by linarith)]
    norm_cast

  rw [MeasureTheory.integral_tsum]
  · have X_ne : X ≠ 0 := ne_of_gt X_pos
    intro n
    by_cases hn : n = 0
    · simpa [hn, twistedVonMangoldtCoeff] using aestronglyMeasurable_const
    · apply Continuous.aestronglyMeasurable
      fun_prop (disch := simp [hn, X_ne])
  · rw [← lt_top_iff_ne_top]
    simp_rw [eNorm_mul, eNorm_eq_nnNorm, nnNorm_div, ← norm_toNNReal,
      Complex.norm_cpow_eq_rpow_re_of_pos X_pos, norm_toNNReal, norm_nat_cpow_vertical]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
      I_im, mul_one, sub_self, add_zero]
    simp_rw [MeasureTheory.lintegral_mul_const' (r := ↑(X ^ σ).toNNReal) (hr := by simp),
      ENNReal.tsum_mul_right]
    apply ENNReal.mul_lt_top ?_ ENNReal.coe_lt_top
    conv =>
      arg 1
      arg 1
      intro n
      rw [MeasureTheory.lintegral_const_mul' (hr := by simp)]
    rw [ENNReal.tsum_mul_right]
    apply ENNReal.mul_lt_top
    · rw [lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable_coe]
      push_cast
      refine Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (norm_nonneg _) (by positivity))
        (fun n ↦ ?_)
        (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := σ)
          (by simp only [ofReal_re]; linarith)).norm
      rw [LSeries.term_def]
      split_ifs with hn
      · simp [hn, twistedVonMangoldtCoeff]
      · dsimp [twistedVonMangoldtCoeff]
        rw [norm_div, norm_mul]
        calc
          ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ * ‖χ n‖ / (n : ℝ) ^ σ ≤
              ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ / (n : ℝ) ^ σ :=
            div_le_div_of_nonneg_right
              (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one χ n)) (by positivity)
          _ = ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ / ‖(n : ℂ) ^ (σ : ℂ)‖ := by
            rw [Complex.norm_natCast_cpow_of_re_ne_zero n]
            · simp
            · simp only [ofReal_re]
              linarith
    · simp_rw [← eNorm_eq_nnNorm]
      rw [← MeasureTheory.hasFiniteIntegral_iff_eNorm]
      exact SmoothedChebyshevDirichlet_aux_integrable diffν νpos suppν mass_one
        εpos ε_lt_one σ_gt σ_le |>.hasFiniteIntegral

theorem twistedSmoothedPerron
    (χ : DirichletCharacter ℂ q) {ν : ℝ → ℝ}
    (diffν : ContDiff ℝ 1 ν)
    (νpos : ∀ x > 0, 0 ≤ ν x)
    (suppν : support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1)
    {X : ℝ} (X_pos : 0 < X) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1)
    {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) :
    twistedSmoothedPsi χ ν ε X =
      VerticalIntegral' (twistedSmoothedPerronIntegrand χ ν ε X) σ := by
  symm
  dsimp [twistedSmoothedPsi, twistedSmoothedPerronIntegrand,
    VerticalIntegral', VerticalIntegral]
  calc
    _ = 1 / (2 * π * I) * (I * ∫ t : ℝ, ∑' n : ℕ,
        twistedVonMangoldtCoeff χ n / (n : ℂ) ^ (σ + t * I) *
          mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + t * I) *
            (X : ℂ) ^ (σ + t * I)) := by
      congr
      ext t
      rw [neg_logDeriv_LFunction_eq_tsum_twistedVonMangoldtCoeff χ]
      · rw [← tsum_mul_right, ← tsum_mul_right]
      · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero]
        exact σ_gt
    _ = 1 / (2 * π * I) * (I * ∑' n : ℕ, ∫ t : ℝ,
        twistedVonMangoldtCoeff χ n / (n : ℂ) ^ (σ + t * I) *
          mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + t * I) *
            (X : ℂ) ^ (σ + t * I)) := by
      congr 2
      exact twistedSmoothedPerron_aux_tsum_integral χ diffν νpos suppν mass_one
        X_pos εpos ε_lt_one σ_gt σ_le
    _ = 1 / (2 * π * I) * (I * ∑' n : ℕ, twistedVonMangoldtCoeff χ n *
        ∫ t : ℝ, mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + t * I) *
          (X / (n : ℂ)) ^ (σ + t * I)) := by
      field_simp
      congr 1
      ext n
      rw [← MeasureTheory.integral_const_mul]
      congr 1
      ext t
      by_cases hn : n = 0
      · simp [hn, twistedVonMangoldtCoeff]
      rw [mul_div_assoc, mul_assoc]
      congr 1
      rw [(div_eq_iff (by simp [hn])).mpr]
      · have hmul := @mul_cpow_ofReal_nonneg (a := X / (n : ℝ)) (b := (n : ℝ))
          (r := σ + I * t) (div_nonneg X_pos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        push_cast at hmul ⊢
        rw [← hmul, div_mul_cancel₀]
        simp [hn]
    _ = 1 / (2 * π) * (∑' n : ℕ, twistedVonMangoldtCoeff χ n *
        ∫ t : ℝ, mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + t * I) *
          (X / (n : ℂ)) ^ (σ + t * I)) := by
      rw [← mul_assoc]
      congr 1
      field_simp
    _ = ∑' n : ℕ, twistedVonMangoldtCoeff χ n *
        (1 / (2 * π) * ∫ t : ℝ,
          mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + t * I) *
            (X / (n : ℂ)) ^ (σ + t * I)) := by
      simp_rw [← tsum_mul_left, ← mul_assoc, mul_comm]
    _ = ∑' n : ℕ, twistedVonMangoldtCoeff χ n *
        (1 / (2 * π) * ∫ t : ℝ,
          mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + t * I) *
            ((n : ℂ) / X) ^ (-(σ + t * I))) := by
      have ht (t : ℝ) : -(σ + t * I) = (-1) * (σ + t * I) := by simp
      have hninv (n : ℂ) : (n / X) ^ (-1 : ℂ) = X / n := by simp [cpow_neg_one]
      have him (n : ℕ) : (log ((n : ℂ) / (X : ℂ)) * -1).im = 0 := by
        simp [Complex.log_im, arg_eq_zero_iff,
          div_nonneg (Nat.cast_nonneg _) X_pos.le]
      have hpow (n : ℕ) (t : ℝ) :
          ((n : ℂ) / X) ^ ((-1 : ℂ) * (σ + t * I)) =
            (((n : ℂ) / X) ^ (-1 : ℂ)) ^ (σ + t * I) := by
        rw [cpow_mul] <;> rw [him n] <;> simp [Real.pi_pos, Real.pi_nonneg]
      simp_rw [ht, hpow, hninv]
    _ = _ := by
      congr 1
      ext n
      by_cases hn : n = 0
      · simp [hn, twistedVonMangoldtCoeff]
      have n_pos : 0 < n := Nat.pos_of_ne_zero hn
      congr 1
      have h := mellinInv_mellin_eq σ
        (f := fun x ↦ (Smooth1 ν ε x : ℂ)) (x := n / X) ?_ ?_ ?_ ?_
      · beta_reduce at h
        dsimp [mellinInv, VerticalIntegral] at h
        convert! h using 4
        · norm_cast
        · rw [mul_comm]
          norm_cast
      · exact div_pos (by exact_mod_cast n_pos) X_pos
      · apply Smooth1MellinConvergent diffν suppν ⟨εpos, ε_lt_one⟩ νpos mass_one
        simp only [ofReal_re]
        linarith
      · dsimp [VerticalIntegrable]
        exact SmoothedChebyshevDirichlet_aux_integrable diffν νpos suppν mass_one
          εpos ε_lt_one σ_gt σ_le
      · refine ContinuousAt.comp (g := ofReal) RCLike.continuous_ofReal.continuousAt ?_
        exact Smooth1ContinuousAt diffν νpos suppν εpos (by positivity)

end DirichletCharacter

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.DirichLTwistedSmoothedConductorLogContour

open Set Function Filter Complex Real MeasureTheory

namespace AnalyticNumberTheory.LargeSieve

open DirichletLGlobalConductorLogValueBound

noncomputable def dirichletLTwistedSmoothedConductorLogCutoff (q : ℕ) (T : ℝ) : ℕ :=
  dirichletLNonquadraticConductorLogCutoff q T

noncomputable def dirichletLTwistedSmoothedConductorLogLM (q : ℕ) (T : ℝ) : ℝ :=
  1 + Real.log (dirichletLTwistedSmoothedConductorLogCutoff q T)

noncomputable def dirichletLTwistedSmoothedConductorLogLeftEdge
    (q : ℕ) (T : ℝ) : ℝ :=
  1 - 1 / (4398046511104 *
    (dirichletLTwistedSmoothedConductorLogLM q T) ^ 9)

noncomputable def dirichletLTwistedSmoothedConductorLogRectangle (q : ℕ) (T : ℝ) : Set ℂ :=
  ((dirichletLTwistedSmoothedConductorLogLeftEdge q T : ℂ) - I * T).Rectangle
    (2 + I * T)

private theorem wu122_one_lt_conductorLogLM
    {q : ℕ} [NeZero q] {T : ℝ} (hT : 3 ≤ T) :
    1 < dirichletLTwistedSmoothedConductorLogLM q T := by
  have hM : 4 ≤ dirichletLTwistedSmoothedConductorLogCutoff q T := by
    simpa only [dirichletLTwistedSmoothedConductorLogCutoff] using
      four_le_dirichletLNonquadraticConductorLogCutoff hT
  have hlogM : 0 < Real.log (dirichletLTwistedSmoothedConductorLogCutoff q T : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < dirichletLTwistedSmoothedConductorLogCutoff q T by omega))
  dsimp only [dirichletLTwistedSmoothedConductorLogLM]
  linarith only [hlogM]

theorem one_half_lt_dirichletLTwistedSmoothedConductorLogLeftEdge
    {q : ℕ} [NeZero q] {T : ℝ} (hT : 3 ≤ T) :
    (1 / 2 : ℝ) < dirichletLTwistedSmoothedConductorLogLeftEdge q T := by
  let M := dirichletLTwistedSmoothedConductorLogCutoff q T
  let LM : ℝ := 1 + Real.log M
  have hLM : 1 < LM := wu122_one_lt_conductorLogLM hT
  have hLMpow : 1 ≤ LM ^ 9 := one_le_pow₀ hLM.le
  have hden : (2 : ℝ) < 4398046511104 * LM ^ 9 := by nlinarith
  have hwidth : 1 / (4398046511104 * LM ^ 9) < (1 / 2 : ℝ) :=
    one_div_lt_one_div_of_lt (by norm_num) hden
  dsimp only [dirichletLTwistedSmoothedConductorLogLeftEdge,
    dirichletLTwistedSmoothedConductorLogLM, LM, M] at hwidth ⊢
  linarith

theorem dirichletLTwistedSmoothedConductorLogLeftEdge_lt_one
    {q : ℕ} [NeZero q] {T : ℝ} (hT : 3 ≤ T) :
    dirichletLTwistedSmoothedConductorLogLeftEdge q T < 1 := by
  let M := dirichletLTwistedSmoothedConductorLogCutoff q T
  let LM : ℝ := 1 + Real.log M
  have hLM : 0 < LM := zero_lt_one.trans (wu122_one_lt_conductorLogLM hT)
  have hwidth : 0 < 1 / (4398046511104 * LM ^ 9) := by positivity
  dsimp only [dirichletLTwistedSmoothedConductorLogLeftEdge,
    dirichletLTwistedSmoothedConductorLogLM, LM, M]
  linarith

theorem dirichletLTwistedSmoothedConductorLogRectangle_subset
    (q : ℕ) [NeZero q] (T : ℝ) (hT : 3 ≤ T) :
    dirichletLTwistedSmoothedConductorLogRectangle q T ⊆
      dirichletLNonquadraticConductorLogRectangle q T := by
  let M := dirichletLTwistedSmoothedConductorLogCutoff q T
  let LM : ℝ := 1 + Real.log M
  have hLM : 0 < LM := zero_lt_one.trans (wu122_one_lt_conductorLogLM hT)
  have hnewDen : 0 < (4398046511104 : ℝ) * LM ^ 9 := by positivity
  have holdDen : 0 < (274877906944 : ℝ) * LM ^ 9 := by positivity
  have hdenle : (274877906944 : ℝ) * LM ^ 9 ≤ 4398046511104 * LM ^ 9 := by
    nlinarith [pow_pos hLM 9]
  have hwidth : 1 / (4398046511104 * LM ^ 9) ≤
      1 / (274877906944 * LM ^ 9) :=
    one_div_le_one_div_of_le holdDen hdenle
  have hedges : dirichletLNonquadraticConductorLogLeftEdge q T ≤
      dirichletLTwistedSmoothedConductorLogLeftEdge q T := by
    dsimp only [dirichletLNonquadraticConductorLogLeftEdge,
      dirichletLTwistedSmoothedConductorLogLeftEdge,
      dirichletLTwistedSmoothedConductorLogLM, LM, M,
      dirichletLTwistedSmoothedConductorLogCutoff] at hwidth ⊢
    linarith
  have hnewTwo : dirichletLTwistedSmoothedConductorLogLeftEdge q T ≤ 2 := by
    linarith [dirichletLTwistedSmoothedConductorLogLeftEdge_lt_one
      (q := q) (T := T) hT]
  have holdTwo : dirichletLNonquadraticConductorLogLeftEdge q T ≤ 2 :=
    hedges.trans hnewTwo
  intro s hs
  rw [dirichletLTwistedSmoothedConductorLogRectangle, Complex.Rectangle,
    Complex.mem_reProdIm] at hs
  norm_num at hs
  rw [Set.uIcc_of_le hnewTwo] at hs
  rw [dirichletLNonquadraticConductorLogRectangle, Complex.Rectangle,
    Complex.mem_reProdIm]
  norm_num
  rw [Set.uIcc_of_le holdTwo]
  exact ⟨⟨hedges.trans hs.1.1, hs.1.2⟩, hs.2⟩

theorem logDerivative_holomorphicOn_dirichletLTwistedSmoothedConductorLogRectangle
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ}
    (hχsq : χ ^ 2 ≠ 1) (hT : 3 ≤ T) :
    HolomorphicOn (fun s => deriv χ.LFunction s / χ.LFunction s)
      (dirichletLTwistedSmoothedConductorLogRectangle q T) :=
  (logDerivative_holomorphicOn_nonquadratic_conductorLogRectangle χ hχsq hT).mono
    (dirichletLTwistedSmoothedConductorLogRectangle_subset q T hT)

theorem twistedSmoothedPerronIntegrand_holomorphicOn_conductorLogRectangle
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ}
    (hχsq : χ ^ 2 ≠ 1) (hT : 3 ≤ T)
    {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νpos : ∀ x > 0, 0 ≤ ν x)
    (suppν : support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1)
    {X : ℝ} (X_pos : 0 < X) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1) :
    HolomorphicOn (DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X)
      (dirichletLTwistedSmoothedConductorLogRectangle q T) := by
  have hlog : HolomorphicOn
      (fun s => -deriv χ.LFunction s / χ.LFunction s)
      (dirichletLTwistedSmoothedConductorLogRectangle q T) := by
    rw [(by
      ext s
      simp only [Pi.neg_apply, neg_div] :
      (fun s => -deriv χ.LFunction s / χ.LFunction s) =
        -(fun s => deriv χ.LFunction s / χ.LFunction s))]
    exact (logDerivative_holomorphicOn_dirichletLTwistedSmoothedConductorLogRectangle
      χ hχsq hT).neg
  apply DifferentiableOn.mul
  · apply DifferentiableOn.mul hlog
    intro s hs
    apply DifferentiableAt.differentiableWithinAt
    apply Smooth1MellinDifferentiable diffν suppν ⟨εpos, ε_lt_one⟩ νpos mass_one
    rw [dirichletLTwistedSmoothedConductorLogRectangle, Complex.Rectangle,
      Complex.mem_reProdIm] at hs
    norm_num at hs
    rw [Set.uIcc_of_le (by
      linarith [dirichletLTwistedSmoothedConductorLogLeftEdge_lt_one
        (q := q) (T := T) hT])] at hs
    have hedge : (1 / 2 : ℝ) <
        dirichletLTwistedSmoothedConductorLogLeftEdge q T :=
      one_half_lt_dirichletLTwistedSmoothedConductorLogLeftEdge
        (q := q) (T := T) hT
    exact lt_of_lt_of_le (by linarith : (0 : ℝ) <
      dirichletLTwistedSmoothedConductorLogLeftEdge q T) hs.1.1
  · intro s _
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.const_cpow (by fun_prop)
    left
    norm_cast
    exact ne_of_gt X_pos

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.DirichLTwistedPerronRightVerticalIntegrable

open Set Function Filter Complex Real MeasureTheory

open ArithmeticFunction (vonMangoldt)

namespace DirichletCharacter

variable {q : ℕ} [NeZero q]

theorem twistedSmoothedPerronIntegrand_integrable_right
    (χ : DirichletCharacter ℂ q) {ν : ℝ → ℝ}
    (diffν : ContDiff ℝ 1 ν)
    (νpos : ∀ x > 0, 0 ≤ ν x)
    (suppν : support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1)
    {X : ℝ} (X_pos : 0 < X) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1)
    {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) :
    Integrable (fun t : ℝ =>
      twistedSmoothedPerronIntegrand χ ν ε X (σ + t * I)) := by
  have right_re (t : ℝ) : ((σ : ℂ) + t * I).re = σ := by simp
  have σ_pos : 0 < σ := zero_lt_one.trans σ_gt
  let term : ℕ → ℝ → ℂ := fun n t =>
    twistedVonMangoldtCoeff χ n / (n : ℂ) ^ (σ + t * I) *
      mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + t * I) *
        (X : ℂ) ^ (σ + t * I)
  have nnnorm_natCast_cpow_right : ∀ t : ℝ, ∀ n : ℕ,
      ‖(n : ℂ) ^ ((σ : ℂ) + t * I)‖₊ = n ^ σ := by
    intro t n
    simp_rw [← norm_toNNReal]
    rw [norm_natCast_cpow_of_re_ne_zero _ (by
      rw [right_re]
      exact σ_pos.ne'), right_re,
      Real.toNNReal_of_nonneg (rpow_nonneg (Nat.cast_nonneg n) σ)]
    norm_cast
  have cont_mellin_smooth : Continuous fun a : ℝ ↦
      mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + a * I) := by
    rw [← continuousOn_univ]
    refine ContinuousOn.comp' ?_ ?_ ?_ (t := {z : ℂ | 0 < z.re})
    · refine continuousOn_of_forall_continuousAt ?_
      intro z hz
      exact (Smooth1MellinDifferentiable diffν suppν ⟨εpos, ε_lt_one⟩
        νpos mass_one hz).continuousAt
    · fun_prop
    · intro t _
      change 0 < ((σ : ℂ) + t * I).re
      rw [right_re]
      exact σ_pos
  have X_ne : X ≠ 0 := ne_of_gt X_pos
  have hmeas : AEStronglyMeasurable (fun t : ℝ => ∑' n : ℕ, term n t) := by
    apply AEStronglyMeasurable.tsum
    intro n
    by_cases hn : n = 0
    · simpa [term, hn, twistedVonMangoldtCoeff] using aestronglyMeasurable_const
    · apply Continuous.aestronglyMeasurable
      dsimp [term]
      fun_prop (disch := simp [hn, X_ne])
  have hmajor :
      ∫⁻ t : ℝ, ∑' n : ℕ, ‖term n t‖ₑ < ⊤ := by
    simp_rw [term, eNorm_mul, eNorm_eq_nnNorm, nnNorm_div, ← norm_toNNReal,
      Complex.norm_cpow_eq_rpow_re_of_pos X_pos, norm_toNNReal, nnnorm_natCast_cpow_right]
    simp only [right_re]
    simp_rw [ENNReal.tsum_mul_right]
    rw [MeasureTheory.lintegral_mul_const'
      (r := ↑(X ^ σ).toNNReal) (hr := ENNReal.coe_ne_top)]
    apply ENNReal.mul_lt_top ?_ ENNReal.coe_lt_top
    have hCne :
        (∑' n : ℕ, (↑(‖twistedVonMangoldtCoeff χ n‖₊ /
          (n : NNReal) ^ σ) : ENNReal)) ≠ ⊤ := by
      rw [ENNReal.tsum_coe_ne_top_iff_summable_coe]
      push_cast
      refine Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (norm_nonneg _) (by positivity))
        (fun n ↦ ?_)
        (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := σ)
          (by simp only [ofReal_re]; linarith)).norm
      rw [LSeries.term_def]
      split_ifs with hn
      · simp [hn, twistedVonMangoldtCoeff]
      · dsimp [twistedVonMangoldtCoeff]
        rw [norm_div, norm_mul]
        calc
          ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ * ‖χ n‖ / (n : ℝ) ^ σ ≤
              ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ / (n : ℝ) ^ σ :=
            div_le_div_of_nonneg_right
              (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one χ n)) (by positivity)
          _ = ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ / ‖(n : ℂ) ^ (σ : ℂ)‖ := by
            rw [Complex.norm_natCast_cpow_of_re_ne_zero n]
            · simp
            · simp only [ofReal_re]
              linarith
    rw [MeasureTheory.lintegral_const_mul' (hr := hCne)]
    apply ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hCne)
    simp_rw [← eNorm_eq_nnNorm]
    rw [← MeasureTheory.hasFiniteIntegral_iff_eNorm]
    exact SmoothedChebyshevDirichlet_aux_integrable diffν νpos suppν mass_one
      εpos ε_lt_one σ_gt σ_le |>.hasFiniteIntegral
  have hseries : Integrable (fun t : ℝ => ∑' n : ℕ, term n t) := by
    refine ⟨hmeas, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_eNorm]
    exact lt_of_le_of_lt
      (MeasureTheory.lintegral_mono fun t => eNorm_tsum_le_tsum_eNorm) hmajor
  convert hseries using 1
  funext t
  dsimp [twistedSmoothedPerronIntegrand, term]
  rw [neg_logDeriv_LFunction_eq_tsum_twistedVonMangoldtCoeff χ]
  · rw [← tsum_mul_right, ← tsum_mul_right]
  · simpa only [right_re] using σ_gt

end DirichletCharacter

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Siegel.Bombieri1965Theorem4TwoCharacterInduction

open Complex Finset

namespace DirichletCharacter

variable {q r Q : ℕ}

noncomputable def inductionEulerProduct
    (χ : DirichletCharacter ℂ q) (Q : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ Q.primeFactors, (1 - χ p * (p : ℂ) ^ (-s))

theorem sq_changeLevel_eq_one {q Q : ℕ} (h : q ∣ Q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ^ 2 = 1) :
    (changeLevel h χ) ^ 2 = 1 := by
  rw [← map_pow, hχ, map_one]

theorem sq_mul_eq_one {χ ψ : DirichletCharacter ℂ Q}
    (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) :
    (χ * ψ) ^ 2 = 1 := by
  rw [mul_pow, hχ, hψ, one_mul]

theorem mul_ne_one_of_quadratic_ne {χ ψ : DirichletCharacter ℂ Q}
    (hψ : ψ ^ 2 = 1) (hne : χ ≠ ψ) : χ * ψ ≠ 1 := by
  intro h
  apply hne
  calc
    χ = χ * (ψ * ψ) := by rw [← pow_two, hψ, mul_one]
    _ = ψ := by rw [← mul_assoc, h, one_mul]

theorem changeLevel_ne_of_primitive_values [NeZero Q]
    (hq : q ∣ Q) (hr : r ∣ Q) (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive)
    (hne : ∃ n : ℕ, χ n ≠ ψ n) :
    changeLevel hq χ ≠ changeLevel hr ψ := by
  intro heq
  have hqr : q = r := by
    have hc := congrArg conductor heq
    change χ.conductor = q at hχ
    change ψ.conductor = r at hψ
    simpa only [conductor_changeLevel, hχ, hψ] using hc
  subst r
  have hchars : χ = ψ := changeLevel_injective hq heq
  obtain ⟨n, hn⟩ := hne
  exact hn (congrArg (fun η : DirichletCharacter ℂ q => η n) hchars)

private theorem wu29_norm_character_prime_cpow_le
    (χ : DirichletCharacter ℂ q) (p : ℕ) (β : ℝ) :
    ‖χ p * (p : ℂ) ^ (-(β : ℂ))‖ ≤ (p : ℝ) ^ (-β) := by
  rw [norm_mul, ← ofReal_neg, norm_cpow_real, Complex.norm_natCast]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    (norm_le_one χ p)

theorem norm_inductionEulerProduct_le
    (χ : DirichletCharacter ℂ q) (Q : ℕ) (β : ℝ) :
    ‖inductionEulerProduct χ Q (β : ℂ)‖ ≤
      ∏ p ∈ Q.primeFactors, (1 + (p : ℝ) ^ (-β)) := by
  rw [inductionEulerProduct, norm_prod]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro p _
  exact (norm_sub_le _ _).trans (by
    simpa using add_le_add_left (wu29_norm_character_prime_cpow_le χ p β) 1)

private theorem wu29_prime_rpow_neg_lt_one {p : ℕ} (hp : p.Prime)
    {β : ℝ} (hβ : 0 < β) : (p : ℝ) ^ (-β) < 1 :=
  (Real.rpow_lt_one_iff_of_pos (by exact_mod_cast hp.pos)).mpr
    (Or.inl ⟨by exact_mod_cast hp.one_lt, neg_neg_of_pos hβ⟩)

theorem prod_one_sub_rpow_le_norm_inductionEulerProduct
    (χ : DirichletCharacter ℂ q) (Q : ℕ) {β : ℝ} (hβ : 0 < β) :
    (∏ p ∈ Q.primeFactors, (1 - (p : ℝ) ^ (-β))) ≤
      ‖inductionEulerProduct χ Q (β : ℂ)‖ := by
  rw [inductionEulerProduct, norm_prod]
  apply prod_le_prod₀
    (fun p hp => sub_nonneg.mpr
      (wu29_prime_rpow_neg_lt_one (Nat.prime_of_mem_primeFactors hp) hβ).le)
  intro p _
  have h := norm_add_le (1 - χ p * (p : ℂ) ^ (-(β : ℂ)))
    (χ p * (p : ℂ) ^ (-(β : ℂ)))
  rw [sub_add_cancel, norm_one] at h
  linarith [wu29_norm_character_prime_cpow_le χ p β]

theorem inductionEulerProduct_ne_zero
    (χ : DirichletCharacter ℂ q) (Q : ℕ) {β : ℝ} (hβ : 0 < β) :
    inductionEulerProduct χ Q (β : ℂ) ≠ 0 := by
  apply norm_pos_iff.mp
  refine lt_of_lt_of_le ?_
    (prod_one_sub_rpow_le_norm_inductionEulerProduct χ Q hβ)
  exact prod_pos fun p hp => sub_pos.mpr
    (wu29_prime_rpow_neg_lt_one (Nat.prime_of_mem_primeFactors hp) hβ)

theorem LFunction_changeLevel_real_eq_zero_iff
    [NeZero q] [NeZero Q] (hq : q ∣ Q) (χ : DirichletCharacter ℂ q)
    {β : ℝ} (hβ : 0 < β) (hχ : χ ≠ 1 ∨ β ≠ 1) :
    (changeLevel hq χ).LFunction (β : ℂ) = 0 ↔ χ.LFunction (β : ℂ) = 0 := by
  rw [LFunction_changeLevel hq χ
    (hχ.imp id (fun h => by exact_mod_cast h))]
  exact mul_eq_zero_iff_right (inductionEulerProduct_ne_zero χ Q hβ)

noncomputable def twoCharacterResidue [NeZero Q]
    (χ ψ : DirichletCharacter ℂ Q) : ℂ :=
  χ.LFunction 1 * ψ.LFunction 1 * (χ * ψ).LFunction 1

open Filter

open scoped Topology ComplexOrder

theorem twoCharacterResidue_pos [NeZero Q]
    {χ ψ : DirichletCharacter ℂ Q}
    (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1)
    (hχ1 : χ ≠ 1) (hψ1 : ψ ≠ 1) (hne : χ ≠ ψ) :
    0 < twoCharacterResidue χ ψ := by
  have hp (η : DirichletCharacter ℂ Q) (hη : η ^ 2 = 1) (hη1 : η ≠ 1) :
      0 < η.LFunction 1 := by
    exact Complex.pos_iff.mpr
      ⟨LFunction_apply_one_re_pos_of_sq_eq_one hη hη1,
        (LFunction_apply_one_im_eq_zero_of_sq_eq_one hη hη1).symm⟩
  exact mul_pos (mul_pos (hp χ hχ hχ1) (hp ψ hψ hψ1))
    (hp (χ * ψ) (sq_mul_eq_one hχ hψ) (mul_ne_one_of_quadratic_ne hψ hne))

end DirichletCharacter

end

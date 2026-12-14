import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorMainTermBasis

namespace HeathBrown1979

open Complex Real MeasureTheory Set Filter Finset
open scoped BigOperators Topology

noncomputable section

/-- Exact `n = 0` Estermann main-term integral for shift `h` using the exact kernel
`((m+h)/m)^{it} / √(m(m+h)) * V0 1 t (m(m+h))`. -/
def offDiagMainTerm (c2 c1 c0 : ℕ → ℝ) (t : ℝ) (h : ℕ) : ℂ :=
  ∫ m in Set.Ici (1 : ℝ),
    (((c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h : ℝ) : ℂ) /
      (Real.sqrt (m * (m + (h : ℝ))) : ℂ)) *
      (((((m + (h : ℝ)) / m : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) *
      V0 1 t (m * (m + (h : ℝ))))

/-- Simplified `n = 0` main-term integral using `exp(i t h / m) / m * V0 1 t (m^2)`. -/
def offDiagMainSimpTerm (c2 c1 c0 : ℕ → ℝ) (t : ℝ) (h : ℕ) : ℂ :=
  ∫ m in Set.Ici (1 : ℝ),
    (((c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h : ℝ) : ℂ) / (m : ℂ)) *
      (Complex.exp (((t * (h : ℝ) / m : ℝ) : ℂ) * Complex.I) *
      V0 1 t (m * m))

/-- Per-shift `t`-independent complex coefficients `a_2(h), a_1(h), a_0(h)`. -/
def mainTermCoeff2 (c2 : ℕ → ℝ) (h : ℕ) : ℂ :=
  (c2 h : ℂ) * basisOscIntegral 0 h

def mainTermCoeff1 (c2 c1 : ℕ → ℝ) (h : ℕ) : ℂ :=
  ((-2 * Real.log (2 * Real.pi) * c2 h + c1 h : ℝ) : ℂ) * basisOscIntegral 0 h +
    ((-2 * c2 h : ℝ) : ℂ) * basisOscIntegral 1 h

def mainTermCoeff0 (c2 c1 c0 : ℕ → ℝ) (h : ℕ) : ℂ :=
  (((Real.log (2 * Real.pi)) ^ 2 * c2 h - Real.log (2 * Real.pi) * c1 h + c0 h : ℝ) : ℂ) *
      basisOscIntegral 0 h +
    ((2 * Real.log (2 * Real.pi) * c2 h - c1 h : ℝ) : ℂ) * basisOscIntegral 1 h +
    (c2 h : ℂ) * basisOscIntegral 2 h

lemma integrableOn_mainSimp_Ici {c2 c1 c0 : ℕ → ℝ} {t : ℝ} (ht : 0 < t) {h : ℕ} :
    IntegrableOn (fun m : ℝ =>
      (((c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h : ℝ) : ℂ) / (m : ℂ)) *
        (Complex.exp (((t * (h : ℝ) / m : ℝ) : ℂ) * Complex.I) * V0 1 t (m * m)))
      (Set.Ici (1 : ℝ)) volume := by
  let B : ℝ := (|c2 h| + |c1 h| + |c0 h|) * (2 * Real.exp (1 / 2) * (t / (2 * Real.pi)))
  obtain ⟨hint_sq, _⟩ := integrableOn_log_div_sq (r := 2) (by norm_num) (a := 1) le_rfl
  have hint_Ici : IntegrableOn (fun m : ℝ => B * ((1 + Real.log m) ^ 2 / m ^ 2)) (Set.Ici (1 : ℝ)) volume :=
    IntegrableOn.congr_set_ae (hint_sq.const_mul B) MeasureTheory.Ioi_ae_eq_Ici.symm
  have h4pi : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  have hcont : ContinuousOn (fun m : ℝ =>
      (((c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h : ℝ) : ℂ) / (m : ℂ)) *
        (Complex.exp (((t * (h : ℝ) / m : ℝ) : ℂ) * Complex.I) *
          (hbGaussCDF (Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * m)))) : ℂ))) (Set.Ici (1 : ℝ)) := by
    have hlog : ContinuousOn Real.log (Set.Ici (1 : ℝ)) :=
      Real.continuousOn_log.mono fun m hm => (lt_of_lt_of_le zero_lt_one hm).ne'
    have hcdf : Continuous hbGaussCDF := continuous_iff_continuousAt.mpr fun L => (hasDerivAt_hbGaussCDF L).continuousAt
    have harg : ContinuousOn (fun m : ℝ => t ^ 2 / (4 * Real.pi ^ 2 * (m * m))) (Set.Ici (1 : ℝ)) :=
      continuousOn_const.div (continuousOn_const.mul (continuousOn_id.mul continuousOn_id))
        fun m hm => mul_ne_zero h4pi.ne' (mul_ne_zero (lt_of_lt_of_le zero_lt_one hm).ne' (lt_of_lt_of_le zero_lt_one hm).ne')
    have hlog_arg : ContinuousOn (fun m : ℝ => Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * m)))) (Set.Ici (1 : ℝ)) :=
      Real.continuousOn_log.comp harg fun m hm => by
        have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
        exact (div_pos (sq_pos_of_pos ht) (mul_pos h4pi (mul_pos hm0 hm0))).ne'
    have hpoly : ContinuousOn (fun m : ℝ => c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h) (Set.Ici (1 : ℝ)) :=
      (((continuousOn_const.mul (hlog.pow 2)).add (continuousOn_const.mul hlog)).add continuousOn_const)
    have hexp : ContinuousOn (fun m : ℝ => Complex.exp (((t * (h : ℝ) / m : ℝ) : ℂ) * Complex.I)) (Set.Ici (1 : ℝ)) :=
      Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.div continuousOn_id fun m hm => (lt_of_lt_of_le zero_lt_one hm).ne')).mul continuousOn_const)
    exact ((Complex.continuous_ofReal.comp_continuousOn hpoly).div Complex.continuous_ofReal.continuousOn
      fun m hm => Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one hm).ne').mul
      (hexp.mul (Complex.continuous_ofReal.comp_continuousOn (hcdf.comp_continuousOn hlog_arg)))
  have hcongr : Set.EqOn (fun m : ℝ =>
      (((c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h : ℝ) : ℂ) / (m : ℂ)) *
        (Complex.exp (((t * (h : ℝ) / m : ℝ) : ℂ) * Complex.I) * V0 1 t (m * m)))
      (fun m : ℝ =>
      (((c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h : ℝ) : ℂ) / (m : ℂ)) *
        (Complex.exp (((t * (h : ℝ) / m : ℝ) : ℂ) * Complex.I) *
          (hbGaussCDF (Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * m)))) : ℂ))) (Set.Ici (1 : ℝ)) := by
    intro m hm
    have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
    dsimp only
    rw [V0_one_eq_hbGaussCDF ht (mul_pos hm0 hm0)]
  refine hint_Ici.mono' ((hcont.congr hcongr).aestronglyMeasurable measurableSet_Ici) ?_
  refine (ae_restrict_mem measurableSet_Ici).mono fun m hm => ?_
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hlm : 0 ≤ Real.log m := Real.log_nonneg hm
  rw [V0_one_eq_hbGaussCDF ht (mul_pos hm0 hm0), norm_mul, norm_mul, norm_div, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hm0, Complex.norm_exp_ofReal_mul_I, one_mul, abs_of_nonneg (hbGaussCDF_bounds _).1]
  have hpoly_le : |c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h| ≤
      (|c2 h| + |c1 h| + |c0 h|) * (1 + Real.log m) ^ 2 := by
    have ht1 := abs_add_le (c2 h * (Real.log m) ^ 2 + c1 h * Real.log m) (c0 h)
    have ht2 := abs_add_le (c2 h * (Real.log m) ^ 2) (c1 h * Real.log m)
    have h1 : (Real.log m) ^ 2 ≤ (1 + Real.log m) ^ 2 := by nlinarith
    have h2 : Real.log m ≤ (1 + Real.log m) ^ 2 := by nlinarith
    have h3 : 1 ≤ (1 + Real.log m) ^ 2 := by nlinarith
    have ha : |c2 h * (Real.log m) ^ 2| ≤ |c2 h| * (1 + Real.log m) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.log m))]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have hb : |c1 h * Real.log m| ≤ |c1 h| * (1 + Real.log m) ^ 2 := by
      rw [abs_mul, abs_of_nonneg hlm]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have hc : |c0 h| ≤ |c0 h| * (1 + Real.log m) ^ 2 := le_mul_of_one_le_right (abs_nonneg _) h3
    linarith only [ht1, ht2, ha, hb, hc]
  have hlog2 : Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * m))) = 2 * Real.log (t / (2 * Real.pi) / m) := by
    have hrew : t ^ 2 / (4 * Real.pi ^ 2 * (m * m)) = (t / (2 * Real.pi) / m) ^ 2 := by
      field_simp [Real.pi_ne_zero, hm0.ne']; ring
    rw [hrew, Real.log_pow]; push_cast; ring
  have hcdf_le : hbGaussCDF (Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * m)))) ≤
      2 * Real.exp (1 / 2) * (t / (2 * Real.pi) / m) := by
    rw [hlog2]; exact hbGaussCDF_two_log_div_le (by positivity) hm0
  calc |c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h| / m * hbGaussCDF _
      ≤ ((|c2 h| + |c1 h| + |c0 h|) * (1 + Real.log m) ^ 2 / m) * (2 * Real.exp (1 / 2) * (t / (2 * Real.pi) / m)) :=
        mul_le_mul (div_le_div_of_nonneg_right hpoly_le hm0.le) hcdf_le (hbGaussCDF_bounds _).1 (by positivity)
    _ = B * ((1 + Real.log m) ^ 2 / m ^ 2) := by dsimp [B]; ring

lemma integrableOn_mainExact_Ici {c2 c1 c0 : ℕ → ℝ} {t : ℝ} (ht : 0 < t) {h : ℕ} :
    IntegrableOn (fun m : ℝ =>
      (((c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h : ℝ) : ℂ) /
        (Real.sqrt (m * (m + (h : ℝ))) : ℂ)) *
        (((((m + (h : ℝ)) / m : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) * V0 1 t (m * (m + (h : ℝ)))))
      (Set.Ici (1 : ℝ)) volume := by
  let B : ℝ := (|c2 h| + |c1 h| + |c0 h|) * (2 * Real.exp (1 / 2) * (t / (2 * Real.pi)))
  obtain ⟨hint_sq, _⟩ := integrableOn_log_div_sq (r := 2) (by norm_num) (a := 1) le_rfl
  have hint_Ici : IntegrableOn (fun m : ℝ => B * ((1 + Real.log m) ^ 2 / m ^ 2)) (Set.Ici (1 : ℝ)) volume :=
    IntegrableOn.congr_set_ae (hint_sq.const_mul B) MeasureTheory.Ioi_ae_eq_Ici.symm
  have h4pi : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  have hcont : ContinuousOn (fun m : ℝ =>
      (((c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h : ℝ) : ℂ) /
        (Real.sqrt (m * (m + (h : ℝ))) : ℂ)) *
        (Complex.exp (((t * Real.log ((m + (h : ℝ)) / m) : ℝ) : ℂ) * Complex.I) *
          (hbGaussCDF (Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * (m + (h : ℝ)))))) : ℂ))) (Set.Ici (1 : ℝ)) := by
    have hlog : ContinuousOn Real.log (Set.Ici (1 : ℝ)) :=
      Real.continuousOn_log.mono fun m hm => (lt_of_lt_of_le zero_lt_one hm).ne'
    have hcdf : Continuous hbGaussCDF := continuous_iff_continuousAt.mpr fun L => (hasDerivAt_hbGaussCDF L).continuousAt
    have hprod_pos : ∀ m ∈ Set.Ici (1 : ℝ), 0 < m * (m + (h : ℝ)) := fun m hm => by
      have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
      have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
      positivity
    have hsqrt : ContinuousOn (fun m : ℝ => Real.sqrt (m * (m + (h : ℝ)))) (Set.Ici (1 : ℝ)) :=
      Real.continuous_sqrt.comp_continuousOn (continuousOn_id.mul (continuousOn_id.add continuousOn_const))
    have hratio : ContinuousOn (fun m : ℝ => Real.log ((m + (h : ℝ)) / m)) (Set.Ici (1 : ℝ)) :=
      Real.continuousOn_log.comp
        ((continuousOn_id.add continuousOn_const).div continuousOn_id fun m hm => (lt_of_lt_of_le zero_lt_one hm).ne')
        fun m hm => by
          have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
          have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
          exact (div_pos (by linarith) hm0).ne'
    have harg : ContinuousOn (fun m : ℝ => Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * (m + (h : ℝ)))))) (Set.Ici (1 : ℝ)) :=
      Real.continuousOn_log.comp
        (continuousOn_const.div (continuousOn_const.mul (continuousOn_id.mul (continuousOn_id.add continuousOn_const)))
          fun m hm => mul_ne_zero h4pi.ne' (hprod_pos m hm).ne')
        fun m hm => (div_pos (sq_pos_of_pos ht) (mul_pos h4pi (hprod_pos m hm))).ne'
    have hpoly : ContinuousOn (fun m : ℝ => c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h) (Set.Ici (1 : ℝ)) :=
      (((continuousOn_const.mul (hlog.pow 2)).add (continuousOn_const.mul hlog)).add continuousOn_const)
    exact ((Complex.continuous_ofReal.comp_continuousOn hpoly).div
      (Complex.continuous_ofReal.comp_continuousOn hsqrt)
      fun m hm => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hprod_pos m hm)).ne').mul
      ((Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hratio)).mul continuousOn_const)).mul
        (Complex.continuous_ofReal.comp_continuousOn (hcdf.comp_continuousOn harg)))
  have hcongr : Set.EqOn (fun m : ℝ =>
      (((c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h : ℝ) : ℂ) /
        (Real.sqrt (m * (m + (h : ℝ))) : ℂ)) *
        (((((m + (h : ℝ)) / m : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) * V0 1 t (m * (m + (h : ℝ)))))
      (fun m : ℝ =>
      (((c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h : ℝ) : ℂ) /
        (Real.sqrt (m * (m + (h : ℝ))) : ℂ)) *
        (Complex.exp (((t * Real.log ((m + (h : ℝ)) / m) : ℝ) : ℂ) * Complex.I) *
          (hbGaussCDF (Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * (m + (h : ℝ)))))) : ℂ))) (Set.Ici (1 : ℝ)) := by
    intro m hm
    have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
    have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
    have hpos_r : 0 < (m + (h : ℝ)) / m := div_pos (by linarith) hm0
    have hcpow : ((((m + (h : ℝ)) / m : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) =
        Complex.exp (((t * Real.log ((m + (h : ℝ)) / m) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos_r.ne'), ← Complex.ofReal_log hpos_r.le]
      congr 1; push_cast; ring
    dsimp only
    rw [hcpow, V0_one_eq_hbGaussCDF ht (by positivity)]
  refine hint_Ici.mono' ((hcont.congr hcongr).aestronglyMeasurable measurableSet_Ici) ?_
  refine (ae_restrict_mem measurableSet_Ici).mono fun m hm => ?_
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  have hlm : 0 ≤ Real.log m := Real.log_nonneg hm
  have hc_m := hcongr hm
  dsimp only at hc_m
  rw [hc_m, norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
    Complex.norm_exp_ofReal_mul_I, one_mul, abs_of_nonneg (hbGaussCDF_bounds _).1]
  have hpoly_le : |c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h| ≤
      (|c2 h| + |c1 h| + |c0 h|) * (1 + Real.log m) ^ 2 := by
    have ht1 := abs_add_le (c2 h * (Real.log m) ^ 2 + c1 h * Real.log m) (c0 h)
    have ht2 := abs_add_le (c2 h * (Real.log m) ^ 2) (c1 h * Real.log m)
    have h1 : (Real.log m) ^ 2 ≤ (1 + Real.log m) ^ 2 := by nlinarith
    have h2 : Real.log m ≤ (1 + Real.log m) ^ 2 := by nlinarith
    have h3 : 1 ≤ (1 + Real.log m) ^ 2 := by nlinarith
    have ha : |c2 h * (Real.log m) ^ 2| ≤ |c2 h| * (1 + Real.log m) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.log m))]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have hb : |c1 h * Real.log m| ≤ |c1 h| * (1 + Real.log m) ^ 2 := by
      rw [abs_mul, abs_of_nonneg hlm]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have hc : |c0 h| ≤ |c0 h| * (1 + Real.log m) ^ 2 := le_mul_of_one_le_right (abs_nonneg _) h3
    linarith only [ht1, ht2, ha, hb, hc]
  have hsqrt_ge : m ≤ Real.sqrt (m * (m + (h : ℝ))) := by
    rw [Real.le_sqrt hm0.le (by positivity)]; nlinarith
  have hcdf_mono : hbGaussCDF (Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * (m + (h : ℝ)))))) ≤
      hbGaussCDF (2 * Real.log (t / (2 * Real.pi) / m)) := by
    apply hbGaussCDF_mono
    have hlog2 : Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * m))) = 2 * Real.log (t / (2 * Real.pi) / m) := by
      have hrew : t ^ 2 / (4 * Real.pi ^ 2 * (m * m)) = (t / (2 * Real.pi) / m) ^ 2 := by
        field_simp [Real.pi_ne_zero, hm0.ne']; ring
      rw [hrew, Real.log_pow]; push_cast; ring
    rw [← hlog2]
    exact Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
        (mul_le_mul_of_nonneg_left (by nlinarith only [hm0, hh0]) h4pi.le))
  have hcdf_le : hbGaussCDF (Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * (m + (h : ℝ)))))) ≤
      2 * Real.exp (1 / 2) * (t / (2 * Real.pi) / m) :=
    hcdf_mono.trans (hbGaussCDF_two_log_div_le (by positivity) hm0)
  calc |c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h| / Real.sqrt (m * (m + (h : ℝ))) * hbGaussCDF _
      ≤ ((|c2 h| + |c1 h| + |c0 h|) * (1 + Real.log m) ^ 2 / m) * (2 * Real.exp (1 / 2) * (t / (2 * Real.pi) / m)) :=
        mul_le_mul (div_le_div₀ (by positivity) hpoly_le hm0 hsqrt_ge) hcdf_le (hbGaussCDF_bounds _).1 (by positivity)
    _ = B * ((1 + Real.log m) ^ 2 / m ^ 2) := by dsimp [B]; ring

lemma norm_ibp_simp_Icc_le {r : ℕ} (hr : r ≤ 2) {t : ℝ} (ht : 4 ≤ t) {h : ℕ} (hh : 1 ≤ h) :
    let M₀ : ℝ := t ^ ((2 : ℝ) / 3) * (h : ℝ)
    ‖∫ m in (1 : ℝ)..M₀,
      (((Real.log m) ^ r / m : ℝ) : ℂ) *
        (Complex.exp (((t * (h : ℝ) / m : ℝ) : ℂ) * Complex.I) * V0 1 t (m * m))‖ ≤
      7 * (1 + Real.log M₀) ^ 2 * t ^ (-(1 / 3 : ℝ)) := by
  intro M₀
  have ht0 : 0 < t := by linarith
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < (h : ℝ) := by linarith
  have hM₀1 : 1 ≤ M₀ := by
    dsimp [M₀]
    have ht23 : 1 ≤ t ^ ((2 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith
  have hM₀_rat : M₀ / (t * (h : ℝ)) = t ^ (-(1 / 3 : ℝ)) := by
    dsimp [M₀]
    have hpow : t ^ ((2 : ℝ) / 3) / t = t ^ (-(1 / 3 : ℝ)) := by
      rw [show t ^ ((2 : ℝ) / 3) / t = t ^ ((2 : ℝ) / 3) / t ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub ht0]; congr 1; norm_num
    rw [← hpow]; field_simp [hh0.ne', ht0.ne']
  have hcongr : ∫ m in (1 : ℝ)..M₀,
      (((Real.log m) ^ r / m : ℝ) : ℂ) *
        (Complex.exp (((t * (h : ℝ) / m : ℝ) : ℂ) * Complex.I) * V0 1 t (m * m)) =
      ∫ m in (1 : ℝ)..M₀,
        (((Real.log m) ^ r / m * hbGaussCDF (Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * m)))) : ℝ) : ℂ) *
          Complex.exp (((t * (h : ℝ) / m : ℝ) : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun m hm => ?_
    rw [Set.uIcc_of_le hM₀1] at hm
    have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm.1
    rw [V0_one_eq_hbGaussCDF ht0 (mul_pos hm0 hm0)]; push_cast; ring
  rw [hcongr]
  let F : ℝ → ℝ := fun m => t * (h : ℝ) / m
  let F' : ℝ → ℝ := fun m => -(t * (h : ℝ)) / m ^ 2
  let q : ℝ → ℝ := fun m => -m ^ 2 / (t * (h : ℝ))
  let L : ℝ → ℝ := fun m => Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * m)))
  let u : ℝ → ℂ := fun m => (((Real.log m) ^ r / m * hbGaussCDF (L m) : ℝ) : ℂ)
  let wR : ℝ → ℝ := fun m => -(1 / (t * (h : ℝ))) * ((Real.log m) ^ r * m * hbGaussCDF (L m))
  let wR' : ℝ → ℝ := fun m =>
    -(1 / (t * (h : ℝ))) *
      (((r : ℝ) * (Real.log m) ^ (r - 1) + (Real.log m) ^ r) * hbGaussCDF (L m) -
        2 * (Real.log m) ^ r * ((1 / (2 * Real.sqrt Real.pi)) * Real.exp (-(L m) ^ 2 / 4)))
  have hF : ∀ m ∈ Set.Icc (1 : ℝ) M₀, HasDerivAt F (F' m) m := fun m hm => by
    have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm.1
    have h := (hasDerivAt_inv hm0.ne').const_mul (t * (h : ℝ))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [F, div_eq_mul_inv])).congr_deriv ?_
    dsimp [F']; ring
  have hF'c : ContinuousOn F' (Set.Icc (1 : ℝ) M₀) :=
    continuousOn_const.div (continuousOn_id.pow 2) fun m hm => pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one hm.1).ne'
  have hFq : ∀ m ∈ Set.Icc (1 : ℝ) M₀, F' m * q m = 1 := fun m hm => by
    have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm.1
    dsimp [F', q]; field_simp [hm0.ne', ht0.ne', hh0.ne']
  have hwu : ∀ m ∈ Set.Icc (1 : ℝ) M₀, HasDerivAt (fun s => u s * (q s : ℂ)) (wR' m : ℂ) m := by
    intro m hm
    have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm.1
    have hev : (fun s => u s * (q s : ℂ)) =ᶠ[𝓝 m] (fun s => (wR s : ℂ)) := by
      filter_upwards [lt_mem_nhds hm0] with s hs
      dsimp [u, q, wR]; push_cast; field_simp [hs.ne', ht0.ne', hh0.ne']
    have hL_deriv : HasDerivAt L (-2 / m) m := by
      have hevL : L =ᶠ[𝓝 m] fun s => Real.log (t ^ 2 / (4 * Real.pi ^ 2)) - 2 * Real.log s := by
        filter_upwards [lt_mem_nhds hm0] with s hs
        dsimp [L]
        have hrew : t ^ 2 / (4 * Real.pi ^ 2 * (s * s)) = (t ^ 2 / (4 * Real.pi ^ 2)) / s ^ 2 := by
          field_simp [Real.pi_ne_zero, hs.ne']
        rw [hrew, Real.log_div (by positivity) (pow_ne_zero 2 hs.ne'), Real.log_pow]; push_cast; ring
      have h1 := (hasDerivAt_const m (Real.log (t ^ 2 / (4 * Real.pi ^ 2)))).sub ((Real.hasDerivAt_log hm0.ne').const_mul 2)
      exact (h1.congr_of_eventuallyEq hevL).congr_deriv (by field_simp [hm0.ne']; ring)
    have hcdf_d : HasDerivAt (fun s => hbGaussCDF (L s))
        (((1 / (2 * Real.sqrt Real.pi)) * Real.exp (-(L m) ^ 2 / 4)) * (-2 / m)) m :=
      (hasDerivAt_hbGaussCDF (L m)).comp m hL_deriv
    have hlog_pow : HasDerivAt (fun s => (Real.log s) ^ r) ((r : ℝ) * (Real.log m) ^ (r - 1) * m⁻¹) m :=
      (Real.hasDerivAt_log hm0.ne').pow r
    have hprod1 : HasDerivAt (fun s => (Real.log s) ^ r * s)
        (((r : ℝ) * (Real.log m) ^ (r - 1) * m⁻¹) * m + (Real.log m) ^ r * 1) m :=
      hlog_pow.mul (hasDerivAt_id m)
    have hprod2 := (hprod1.mul hcdf_d).const_mul (-(1 / (t * (h : ℝ))))
    have hwR_d : HasDerivAt wR (wR' m) m := by
      refine hprod2.congr_deriv ?_
      dsimp [wR']; field_simp [hm0.ne', ht0.ne', hh0.ne']; ring
    exact hwR_d.ofReal_comp.congr_of_eventuallyEq hev
  have hw'c : ContinuousOn (fun m => (wR' m : ℂ)) (Set.Icc (1 : ℝ) M₀) := by
    have hlog : ContinuousOn Real.log (Set.Icc (1 : ℝ) M₀) :=
      Real.continuousOn_log.mono fun m hm => (lt_of_lt_of_le zero_lt_one hm.1).ne'
    have hcdf : Continuous hbGaussCDF := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_hbGaussCDF x).continuousAt
    have h4pi : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
    have hLc : ContinuousOn L (Set.Icc (1 : ℝ) M₀) :=
      Real.continuousOn_log.comp
        (continuousOn_const.div (continuousOn_const.mul (continuousOn_id.mul continuousOn_id))
          fun m hm => mul_ne_zero h4pi.ne' (mul_ne_zero (lt_of_lt_of_le zero_lt_one hm.1).ne' (lt_of_lt_of_le zero_lt_one hm.1).ne'))
        fun m hm => by
          have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm.1
          exact (div_pos (sq_pos_of_pos ht0) (mul_pos h4pi (mul_pos hm0 hm0))).ne'
    have hR : ContinuousOn wR' (Set.Icc (1 : ℝ) M₀) := by
      dsimp [wR']
      exact continuousOn_const.mul
        ((((continuousOn_const.mul (hlog.pow (r - 1))).add (hlog.pow r)).mul (hcdf.comp_continuousOn hLc)).sub
          ((continuousOn_const.mul (hlog.pow r)).mul (continuousOn_const.mul
            (Real.continuous_exp.comp_continuousOn (((hLc.pow 2).neg).div_const 4)))))
    exact Complex.continuous_ofReal.comp_continuousOn hR
  rw [ibp_osc_gen_one hM₀1 hF hF'c hFq hwu hw'c, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hLM0_nn : 0 ≤ Real.log M₀ := Real.log_nonneg hM₀1
  have h1L_ge1 : 1 ≤ 1 + Real.log M₀ := by linarith
  have hbd_M0 : ‖u M₀ * (q M₀ : ℂ) * Complex.exp ((F M₀ : ℂ) * Complex.I)‖ ≤ (1 + Real.log M₀) ^ 2 * t ^ (-(1 / 3 : ℝ)) := by
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    dsimp only [u, q]
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_div, abs_neg, abs_of_nonneg (sq_nonneg M₀), abs_of_pos (mul_pos ht0 hh0)]
    have h1 : |(Real.log M₀) ^ r / M₀ * hbGaussCDF (L M₀)| ≤ (1 + Real.log M₀) ^ 2 / M₀ := by
      rw [abs_of_nonneg (mul_nonneg (div_nonneg (pow_nonneg hLM0_nn r) (by linarith)) (hbGaussCDF_bounds _).1)]
      have hp : (Real.log M₀) ^ r ≤ (1 + Real.log M₀) ^ 2 :=
        (pow_le_pow_left₀ hLM0_nn (by linarith) r).trans (pow_le_pow_right₀ h1L_ge1 hr)
      calc (Real.log M₀) ^ r / M₀ * hbGaussCDF (L M₀)
          ≤ (1 + Real.log M₀) ^ 2 / M₀ * 1 := mul_le_mul (div_le_div_of_nonneg_right hp (by linarith)) (hbGaussCDF_bounds _).2 (hbGaussCDF_bounds _).1 (by positivity)
        _ = (1 + Real.log M₀) ^ 2 / M₀ := mul_one _
    calc |(Real.log M₀) ^ r / M₀ * hbGaussCDF (L M₀)| * (M₀ ^ 2 / (t * (h : ℝ)))
        ≤ ((1 + Real.log M₀) ^ 2 / M₀) * (M₀ ^ 2 / (t * (h : ℝ))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 + Real.log M₀) ^ 2 * (M₀ / (t * (h : ℝ))) := by field_simp [(by linarith : M₀ ≠ 0), ht0.ne', hh0.ne']
      _ = (1 + Real.log M₀) ^ 2 * t ^ (-(1 / 3 : ℝ)) := by rw [hM₀_rat]
  have hbd_1 : ‖u 1 * (q 1 : ℂ) * Complex.exp ((F 1 : ℂ) * Complex.I)‖ ≤ (1 + Real.log M₀) ^ 2 * t ^ (-(1 / 3 : ℝ)) := by
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    dsimp only [u, q]
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.log_one,
      div_one, one_pow, abs_div, abs_neg, abs_one, abs_of_pos (mul_pos ht0 hh0)]
    have h0r : (0 : ℝ) ^ r ≤ 1 := by cases r <;> simp
    have h1 : |(0 : ℝ) ^ r * hbGaussCDF (L 1)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg le_rfl r) (hbGaussCDF_bounds _).1)]
      nlinarith [(hbGaussCDF_bounds (L 1)).1, (hbGaussCDF_bounds (L 1)).2]
    have h1_le_M0 : 1 / (t * (h : ℝ)) ≤ t ^ (-(1 / 3 : ℝ)) := by
      rw [← hM₀_rat]; exact div_le_div_of_nonneg_right hM₀1 (by positivity)
    have hsq1 : 1 ≤ (1 + Real.log M₀) ^ 2 := by nlinarith
    calc |(0 : ℝ) ^ r * hbGaussCDF (L 1)| * (1 / (t * (h : ℝ)))
        ≤ 1 * t ^ (-(1 / 3 : ℝ)) := mul_le_mul h1 h1_le_M0 (by positivity) (by norm_num)
      _ ≤ (1 + Real.log M₀) ^ 2 * t ^ (-(1 / 3 : ℝ)) := by
          rw [one_mul]; exact le_mul_of_one_le_left (by positivity) hsq1
  have hbd_int : ‖∫ m in (1 : ℝ)..M₀, (wR' m : ℂ) * Complex.exp ((F m : ℂ) * Complex.I)‖ ≤
      5 * (1 + Real.log M₀) ^ 2 * t ^ (-(1 / 3 : ℝ)) := by
    have hFc : ContinuousOn F (Set.Icc (1 : ℝ) M₀) := fun m hm => (hF m hm).continuousAt.continuousWithinAt
    have hint_c : ContinuousOn (fun m => ‖(wR' m : ℂ) * Complex.exp ((F m : ℂ) * Complex.I)‖) (Set.Icc (1 : ℝ) M₀) :=
      (hw'c.mul (Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn hFc).mul continuousOn_const))).norm
    calc ‖∫ m in (1 : ℝ)..M₀, (wR' m : ℂ) * Complex.exp ((F m : ℂ) * Complex.I)‖
        ≤ ∫ m in (1 : ℝ)..M₀, ‖(wR' m : ℂ) * Complex.exp ((F m : ℂ) * Complex.I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hM₀1
      _ ≤ ∫ _m in (1 : ℝ)..M₀, 5 * (1 + Real.log M₀) ^ 2 / (t * (h : ℝ)) := by
          refine intervalIntegral.integral_mono_on hM₀1
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hM₀1).mpr hint_c.integrableOn_Icc)
            intervalIntegrable_const fun m hm => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
          dsimp only [wR']
          rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (t * (h : ℝ)))]
          have hlm_nn : 0 ≤ Real.log m := Real.log_nonneg hm.1
          have hlm_le : Real.log m ≤ Real.log M₀ := Real.log_le_log (by linarith [hm.1]) hm.2
          have h1lm : 1 + Real.log m ≤ 1 + Real.log M₀ := by linarith
          have hp_r : (Real.log m) ^ r ≤ (1 + Real.log M₀) ^ 2 :=
            (pow_le_pow_left₀ hlm_nn (by linarith) r).trans (pow_le_pow_right₀ h1L_ge1 hr)
          have hp_r1 : (Real.log m) ^ (r - 1) ≤ (1 + Real.log M₀) ^ 2 :=
            (pow_le_pow_left₀ hlm_nn (by linarith) (r - 1)).trans (pow_le_pow_right₀ h1L_ge1 ((Nat.sub_le r 1).trans hr))
          have hr2 : (r : ℝ) ≤ 2 := by exact_mod_cast hr
          have hgauss1 : (1 / (2 * Real.sqrt Real.pi)) * Real.exp (-(L m) ^ 2 / 4) ≤ 1 := by
            have hpi : 1 ≤ Real.sqrt Real.pi := by rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.two_le_pi]
            have hexp : Real.exp (-(L m) ^ 2 / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (L m)])
            have h1 : 1 / (2 * Real.sqrt Real.pi) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
            nlinarith [Real.exp_pos (-(L m) ^ 2 / 4)]
          have hpart1 : |((r : ℝ) * (Real.log m) ^ (r - 1) + (Real.log m) ^ r) * hbGaussCDF (L m)| ≤
              3 * (1 + Real.log M₀) ^ 2 := by
            rw [abs_of_nonneg (mul_nonneg (by positivity) (hbGaussCDF_bounds _).1)]
            have hsum : (r : ℝ) * (Real.log m) ^ (r - 1) + (Real.log m) ^ r ≤ 3 * (1 + Real.log M₀) ^ 2 := by
              have ha := mul_le_mul hr2 hp_r1 (by positivity) (by norm_num)
              linarith
            exact (mul_le_mul hsum (hbGaussCDF_bounds _).2 (hbGaussCDF_bounds _).1 (by positivity)).trans_eq (mul_one _)
          have hpart2 : |2 * (Real.log m) ^ r * ((1 / (2 * Real.sqrt Real.pi)) * Real.exp (-(L m) ^ 2 / 4))| ≤
              2 * (1 + Real.log M₀) ^ 2 := by
            rw [abs_of_nonneg (by positivity)]
            exact (mul_le_mul (by linarith) hgauss1 (by positivity) (by positivity)).trans_eq (mul_one _)
          have hsub := abs_sub (((r : ℝ) * (Real.log m) ^ (r - 1) + (Real.log m) ^ r) * hbGaussCDF (L m))
            (2 * (Real.log m) ^ r * ((1 / (2 * Real.sqrt Real.pi)) * Real.exp (-(L m) ^ 2 / 4)))
          calc (1 / (t * (h : ℝ))) * |_ - _| ≤ (1 / (t * (h : ℝ))) * (5 * (1 + Real.log M₀) ^ 2) :=
                mul_le_mul_of_nonneg_left (by linarith only [hsub, hpart1, hpart2]) (by positivity)
            _ = 5 * (1 + Real.log M₀) ^ 2 / (t * (h : ℝ)) := by ring
      _ = (M₀ - 1) * (5 * (1 + Real.log M₀) ^ 2 / (t * (h : ℝ))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ M₀ * (5 * (1 + Real.log M₀) ^ 2 / (t * (h : ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 5 * (1 + Real.log M₀) ^ 2 * (M₀ / (t * (h : ℝ))) := by ring
      _ = 5 * (1 + Real.log M₀) ^ 2 * t ^ (-(1 / 3 : ℝ)) := by rw [hM₀_rat]
  have htri1 := norm_sub_le (u M₀ * (q M₀ : ℂ) * Complex.exp ((F M₀ : ℂ) * Complex.I) -
      u 1 * (q 1 : ℂ) * Complex.exp ((F 1 : ℂ) * Complex.I))
      (∫ m in (1 : ℝ)..M₀, (wR' m : ℂ) * Complex.exp ((F m : ℂ) * Complex.I))
  have htri2 := norm_sub_le (u M₀ * (q M₀ : ℂ) * Complex.exp ((F M₀ : ℂ) * Complex.I))
      (u 1 * (q 1 : ℂ) * Complex.exp ((F 1 : ℂ) * Complex.I))
  linarith only [htri1, htri2, hbd_M0, hbd_1, hbd_int]

lemma norm_ibp_exact_Icc_le {r : ℕ} (hr : r ≤ 2) {t : ℝ} (ht : 4 ≤ t) {h : ℕ} (hh : 1 ≤ h) :
    let M₀ : ℝ := t ^ ((2 : ℝ) / 3) * (h : ℝ)
    ‖∫ m in (1 : ℝ)..M₀,
      (((Real.log m) ^ r / Real.sqrt (m * (m + (h : ℝ))) : ℝ) : ℂ) *
        (((((m + (h : ℝ)) / m : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) * V0 1 t (m * (m + (h : ℝ))))‖ ≤
      25 * (1 + Real.log M₀) ^ 2 * t ^ (-(1 / 3 : ℝ)) := by
  intro M₀
  have ht0 : 0 < t := by linarith
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < (h : ℝ) := by linarith
  have ht23 : 1 ≤ t ^ ((2 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
  have hM₀_ge_h : (h : ℝ) ≤ M₀ := by dsimp [M₀]; nlinarith
  have hM₀1 : 1 ≤ M₀ := le_trans hh1 hM₀_ge_h
  have hM₀_rat : M₀ / (t * (h : ℝ)) = t ^ (-(1 / 3 : ℝ)) := by
    dsimp [M₀]
    have hpow : t ^ ((2 : ℝ) / 3) / t = t ^ (-(1 / 3 : ℝ)) := by
      rw [show t ^ ((2 : ℝ) / 3) / t = t ^ ((2 : ℝ) / 3) / t ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub ht0]; congr 1; norm_num
    rw [← hpow]; field_simp [hh0.ne', ht0.ne']
  have hcongr : ∫ m in (1 : ℝ)..M₀,
      (((Real.log m) ^ r / Real.sqrt (m * (m + (h : ℝ))) : ℝ) : ℂ) *
        (((((m + (h : ℝ)) / m : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) * V0 1 t (m * (m + (h : ℝ)))) =
      ∫ m in (1 : ℝ)..M₀,
        (((Real.log m) ^ r / Real.sqrt (m * (m + (h : ℝ))) *
          hbGaussCDF (Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * (m + (h : ℝ)))))) : ℝ) : ℂ) *
          Complex.exp (((t * Real.log ((m + (h : ℝ)) / m) : ℝ) : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun m hm => ?_
    rw [Set.uIcc_of_le hM₀1] at hm
    have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm.1
    have hpos_r : 0 < (m + (h : ℝ)) / m := div_pos (by linarith) hm0
    have hcpow : ((((m + (h : ℝ)) / m : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) =
        Complex.exp (((t * Real.log ((m + (h : ℝ)) / m) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos_r.ne'), ← Complex.ofReal_log hpos_r.le]
      congr 1; push_cast; ring
    rw [hcpow, V0_one_eq_hbGaussCDF ht0 (by positivity)]; push_cast; ring
  rw [hcongr]
  let F : ℝ → ℝ := fun m => t * Real.log ((m + (h : ℝ)) / m)
  let F' : ℝ → ℝ := fun m => -(t * (h : ℝ)) / (m * (m + (h : ℝ)))
  let q : ℝ → ℝ := fun m => -(m * (m + (h : ℝ))) / (t * (h : ℝ))
  let L : ℝ → ℝ := fun m => Real.log (t ^ 2 / (4 * Real.pi ^ 2 * (m * (m + (h : ℝ)))))
  let u : ℝ → ℂ := fun m => (((Real.log m) ^ r / Real.sqrt (m * (m + (h : ℝ))) * hbGaussCDF (L m) : ℝ) : ℂ)
  let wR : ℝ → ℝ := fun m => -(1 / (t * (h : ℝ))) * ((Real.log m) ^ r * Real.sqrt (m * (m + (h : ℝ))) * hbGaussCDF (L m))
  let wR' : ℝ → ℝ := fun m =>
    -(1 / (t * (h : ℝ))) *
      (((r : ℝ) * (Real.log m) ^ (r - 1) * m⁻¹ * Real.sqrt (m * (m + (h : ℝ))) +
        (Real.log m) ^ r * ((2 * m + (h : ℝ)) / (2 * Real.sqrt (m * (m + (h : ℝ)))))) * hbGaussCDF (L m) -
        (Real.log m) ^ r * Real.sqrt (m * (m + (h : ℝ))) *
          ((1 / (2 * Real.sqrt Real.pi)) * Real.exp (-(L m) ^ 2 / 4)) * (m⁻¹ + (m + (h : ℝ))⁻¹))
  have hF : ∀ m ∈ Set.Icc (1 : ℝ) M₀, HasDerivAt F (F' m) m := fun m hm => by
    have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm.1
    have hmh0 : 0 < m + (h : ℝ) := by linarith
    have hev : F =ᶠ[𝓝 m] fun s => t * (Real.log (s + (h : ℝ)) - Real.log s) := by
      filter_upwards [lt_mem_nhds hm0] with s hs
      dsimp [F]; rw [Real.log_div (by linarith : (0 : ℝ) < s + (h : ℝ)).ne' hs.ne']
    have h1 : HasDerivAt (fun s => Real.log (s + (h : ℝ))) ((m + (h : ℝ))⁻¹ * 1) m := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_log hmh0.ne').comp m ((hasDerivAt_id' m).add_const (h : ℝ))
    have hd := (h1.sub (Real.hasDerivAt_log hm0.ne')).const_mul t
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp [F']; field_simp [hm0.ne', hmh0.ne']; ring
  have hF'c : ContinuousOn F' (Set.Icc (1 : ℝ) M₀) :=
    continuousOn_const.div (continuousOn_id.mul (continuousOn_id.add continuousOn_const))
      fun m hm => mul_ne_zero (lt_of_lt_of_le zero_lt_one hm.1).ne' (by linarith [hm.1, hh0] : (0 : ℝ) < m + (h : ℝ)).ne'
  have hFq : ∀ m ∈ Set.Icc (1 : ℝ) M₀, F' m * q m = 1 := fun m hm => by
    have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm.1
    have hmh0 : 0 < m + (h : ℝ) := by linarith
    dsimp [F', q]; field_simp [hm0.ne', hmh0.ne', ht0.ne', hh0.ne']
  have hwu : ∀ m ∈ Set.Icc (1 : ℝ) M₀, HasDerivAt (fun s => u s * (q s : ℂ)) (wR' m : ℂ) m := by
    intro m hm
    have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm.1
    have hmh0 : 0 < m + (h : ℝ) := by linarith
    have hev : (fun s => u s * (q s : ℂ)) =ᶠ[𝓝 m] (fun s => (wR s : ℂ)) := by
      filter_upwards [lt_mem_nhds hm0] with s hs
      have hsh0 : 0 < s + (h : ℝ) := by linarith
      have hsq : Real.sqrt (s * (s + (h : ℝ))) * Real.sqrt (s * (s + (h : ℝ))) = s * (s + (h : ℝ)) :=
        Real.mul_self_sqrt (by positivity)
      have hsq_ne : (Real.sqrt (s * (s + (h : ℝ))) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
      dsimp [u, q, wR]; push_cast
      have hsqC : (Real.sqrt (s * (s + (h : ℝ))) : ℂ) ^ 2 = (s : ℂ) * ((s : ℂ) + (h : ℂ)) := by
        rw [sq, ← Complex.ofReal_mul, hsq]; push_cast; rfl
      field_simp [hsq_ne, Complex.ofReal_ne_zero.mpr ht0.ne', Complex.ofReal_ne_zero.mpr hh0.ne']
      rw [hsqC]; ring
    have hL_deriv : HasDerivAt L (-(m⁻¹ + (m + (h : ℝ))⁻¹)) m := by
      have hevL : L =ᶠ[𝓝 m] fun s => Real.log (t ^ 2 / (4 * Real.pi ^ 2)) - Real.log s - Real.log (s + (h : ℝ)) := by
        filter_upwards [lt_mem_nhds hm0] with s hs
        have hsh0 : 0 < s + (h : ℝ) := by linarith
        dsimp [L]
        have hrew : t ^ 2 / (4 * Real.pi ^ 2 * (s * (s + (h : ℝ)))) =
            (t ^ 2 / (4 * Real.pi ^ 2)) / (s * (s + (h : ℝ))) := by
          field_simp [Real.pi_ne_zero, hs.ne', hsh0.ne']
        rw [hrew, Real.log_div (by positivity) (mul_ne_zero hs.ne' hsh0.ne'),
          Real.log_mul hs.ne' hsh0.ne']; ring
      have h1 : HasDerivAt (fun s => Real.log (s + (h : ℝ))) ((m + (h : ℝ))⁻¹ * 1) m := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_log hmh0.ne').comp m ((hasDerivAt_id' m).add_const (h : ℝ))
      have hd := ((hasDerivAt_const m (Real.log (t ^ 2 / (4 * Real.pi ^ 2)))).sub (Real.hasDerivAt_log hm0.ne')).sub h1
      exact (hd.congr_of_eventuallyEq hevL).congr_deriv (by ring)
    have hcdf_d : HasDerivAt (fun s => hbGaussCDF (L s))
        (((1 / (2 * Real.sqrt Real.pi)) * Real.exp (-(L m) ^ 2 / 4)) * (-(m⁻¹ + (m + (h : ℝ))⁻¹))) m :=
      (hasDerivAt_hbGaussCDF (L m)).comp m hL_deriv
    have hsqrt_d : HasDerivAt (fun s => Real.sqrt (s * (s + (h : ℝ))))
        ((2 * m + (h : ℝ)) / (2 * Real.sqrt (m * (m + (h : ℝ))))) m := by
      have hinner : HasDerivAt (fun s => s * (s + (h : ℝ))) (1 * (m + (h : ℝ)) + m * 1) m :=
        (hasDerivAt_id m).mul ((hasDerivAt_id m).add_const (h : ℝ))
      refine (hinner.sqrt (mul_pos hm0 hmh0).ne').congr_deriv ?_
      ring
    have hlog_pow : HasDerivAt (fun s => (Real.log s) ^ r) ((r : ℝ) * (Real.log m) ^ (r - 1) * m⁻¹) m :=
      (Real.hasDerivAt_log hm0.ne').pow r
    have hprod2 := ((hlog_pow.mul hsqrt_d).mul hcdf_d).const_mul (-(1 / (t * (h : ℝ))))
    have hwR_d : HasDerivAt wR (wR' m) m := by
      refine hprod2.congr_deriv ?_
      dsimp [wR']; ring
    exact hwR_d.ofReal_comp.congr_of_eventuallyEq hev
  have hw'c : ContinuousOn (fun m => (wR' m : ℂ)) (Set.Icc (1 : ℝ) M₀) := by
    have h4pi : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
    have hlog : ContinuousOn Real.log (Set.Icc (1 : ℝ) M₀) :=
      Real.continuousOn_log.mono fun m hm => (lt_of_lt_of_le zero_lt_one hm.1).ne'
    have hcdf : Continuous hbGaussCDF := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_hbGaussCDF x).continuousAt
    have hsqrt : ContinuousOn (fun m : ℝ => Real.sqrt (m * (m + (h : ℝ)))) (Set.Icc (1 : ℝ) M₀) :=
      Real.continuous_sqrt.comp_continuousOn (continuousOn_id.mul (continuousOn_id.add continuousOn_const))
    have hLc : ContinuousOn L (Set.Icc (1 : ℝ) M₀) :=
      Real.continuousOn_log.comp
        (continuousOn_const.div (continuousOn_const.mul (continuousOn_id.mul (continuousOn_id.add continuousOn_const)))
          fun m hm => mul_ne_zero h4pi.ne' (mul_ne_zero (lt_of_lt_of_le zero_lt_one hm.1).ne'
            (by linarith [hm.1, hh0] : (0 : ℝ) < m + (h : ℝ)).ne'))
        fun m hm => by
          have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm.1
          have hmh0 : 0 < m + (h : ℝ) := by linarith
          exact (div_pos (sq_pos_of_pos ht0) (mul_pos h4pi (mul_pos hm0 hmh0))).ne'
    have hR : ContinuousOn wR' (Set.Icc (1 : ℝ) M₀) := by
      dsimp [wR']
      have hterm1 : ContinuousOn (fun m : ℝ => (r : ℝ) * (Real.log m) ^ (r - 1) * m⁻¹ * Real.sqrt (m * (m + (h : ℝ)))) (Set.Icc (1 : ℝ) M₀) :=
        (((continuousOn_const.mul (hlog.pow (r - 1))).mul (continuousOn_id.inv₀ fun m hm => (lt_of_lt_of_le zero_lt_one hm.1).ne')).mul hsqrt)
      have hterm2 : ContinuousOn (fun m : ℝ => (Real.log m) ^ r * ((2 * m + (h : ℝ)) / (2 * Real.sqrt (m * (m + (h : ℝ)))))) (Set.Icc (1 : ℝ) M₀) :=
        (hlog.pow r).mul (((continuousOn_const.mul continuousOn_id).add continuousOn_const).div
          (continuousOn_const.mul hsqrt) fun m hm => by
            have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm.1
            have hmh0 : 0 < m + (h : ℝ) := by linarith
            exact mul_ne_zero (two_ne_zero (α := ℝ)) (Real.sqrt_pos.mpr (mul_pos hm0 hmh0)).ne')
      have hinv_add : ContinuousOn (fun m : ℝ => m⁻¹ + (m + (h : ℝ))⁻¹) (Set.Icc (1 : ℝ) M₀) :=
        (continuousOn_id.inv₀ fun m (hm : m ∈ Set.Icc (1 : ℝ) M₀) => (lt_of_lt_of_le zero_lt_one hm.1).ne').add
          ((continuousOn_id.add continuousOn_const).inv₀ fun m (hm : m ∈ Set.Icc (1 : ℝ) M₀) => (by linarith [hm.1, hh0] : (0 : ℝ) < m + (h : ℝ)).ne')
      have hterm3 : ContinuousOn (fun m : ℝ => (Real.log m) ^ r * Real.sqrt (m * (m + (h : ℝ))) *
          ((1 / (2 * Real.sqrt Real.pi)) * Real.exp (-(L m) ^ 2 / 4)) * (m⁻¹ + (m + (h : ℝ))⁻¹)) (Set.Icc (1 : ℝ) M₀) :=
        (((hlog.pow r).mul hsqrt).mul (continuousOn_const.mul
          (Real.continuous_exp.comp_continuousOn (((hLc.pow 2).neg).div_const 4)))).mul hinv_add
      exact continuousOn_const.mul (((hterm1.add hterm2).mul (hcdf.comp_continuousOn hLc)).sub hterm3)
    exact Complex.continuous_ofReal.comp_continuousOn hR
  rw [ibp_osc_gen_one hM₀1 hF hF'c hFq hwu hw'c, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hLM0_nn : 0 ≤ Real.log M₀ := Real.log_nonneg hM₀1
  have h1L_ge1 : 1 ≤ 1 + Real.log M₀ := by linarith
  have hbd_M0 : ‖u M₀ * (q M₀ : ℂ) * Complex.exp ((F M₀ : ℂ) * Complex.I)‖ ≤ 2 * (1 + Real.log M₀) ^ 2 * t ^ (-(1 / 3 : ℝ)) := by
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    dsimp only [u, q]
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_div, abs_neg, abs_of_pos (mul_pos (by linarith : 0 < M₀) (by linarith : 0 < M₀ + (h : ℝ))),
      abs_of_pos (mul_pos ht0 hh0)]
    have hsq_pos : 0 < Real.sqrt (M₀ * (M₀ + (h : ℝ))) := Real.sqrt_pos.mpr (by positivity)
    have hsq_le : Real.sqrt (M₀ * (M₀ + (h : ℝ))) ≤ 2 * M₀ := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith [hM₀_ge_h]
    have hsimp : |(Real.log M₀) ^ r / Real.sqrt (M₀ * (M₀ + (h : ℝ))) * hbGaussCDF (L M₀)| * (M₀ * (M₀ + (h : ℝ)) / (t * (h : ℝ))) =
        (Real.log M₀) ^ r * hbGaussCDF (L M₀) * Real.sqrt (M₀ * (M₀ + (h : ℝ))) / (t * (h : ℝ)) := by
      rw [abs_of_nonneg (mul_nonneg (div_nonneg (pow_nonneg hLM0_nn r) hsq_pos.le) (hbGaussCDF_bounds _).1)]
      set sqM : ℝ := Real.sqrt (M₀ * (M₀ + (h : ℝ)))
      have hsq_sq : sqM * sqM = M₀ * (M₀ + (h : ℝ)) := Real.mul_self_sqrt (by positivity)
      rw [← hsq_sq]; field_simp [hsq_pos.ne', ht0.ne', hh0.ne']
    rw [hsimp]
    have hp : (Real.log M₀) ^ r ≤ (1 + Real.log M₀) ^ 2 :=
      (pow_le_pow_left₀ hLM0_nn (by linarith) r).trans (pow_le_pow_right₀ h1L_ge1 hr)
    calc (Real.log M₀) ^ r * hbGaussCDF (L M₀) * Real.sqrt (M₀ * (M₀ + (h : ℝ))) / (t * (h : ℝ))
        ≤ (1 + Real.log M₀) ^ 2 * 1 * (2 * M₀) / (t * (h : ℝ)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul (mul_le_mul hp (hbGaussCDF_bounds _).2 (hbGaussCDF_bounds _).1 (by positivity)) hsq_le hsq_pos.le (by positivity))
            (by positivity)
      _ = 2 * (1 + Real.log M₀) ^ 2 * (M₀ / (t * (h : ℝ))) := by ring
      _ = 2 * (1 + Real.log M₀) ^ 2 * t ^ (-(1 / 3 : ℝ)) := by rw [hM₀_rat]
  have hbd_1 : ‖u 1 * (q 1 : ℂ) * Complex.exp ((F 1 : ℂ) * Complex.I)‖ ≤ 2 * (1 + Real.log M₀) ^ 2 * t ^ (-(1 / 3 : ℝ)) := by
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    dsimp only [u, q]
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.log_one,
      abs_div, abs_neg, abs_of_pos (by positivity : 0 < 1 * (1 + (h : ℝ))), abs_of_pos (mul_pos ht0 hh0)]
    have hsq_pos : 0 < Real.sqrt (1 * (1 + (h : ℝ))) := Real.sqrt_pos.mpr (by positivity)
    have hsq_le : Real.sqrt (1 * (1 + (h : ℝ))) ≤ 2 * M₀ := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith [hM₀_ge_h, hM₀1]
    have h0r : (0 : ℝ) ^ r ≤ 1 := by cases r <;> simp
    have hsimp : |(0 : ℝ) ^ r / Real.sqrt (1 * (1 + (h : ℝ))) * hbGaussCDF (L 1)| * (1 * (1 + (h : ℝ)) / (t * (h : ℝ))) =
        (0 : ℝ) ^ r * hbGaussCDF (L 1) * Real.sqrt (1 * (1 + (h : ℝ))) / (t * (h : ℝ)) := by
      rw [abs_of_nonneg (mul_nonneg (div_nonneg (pow_nonneg le_rfl r) hsq_pos.le) (hbGaussCDF_bounds _).1)]
      set sq1 : ℝ := Real.sqrt (1 * (1 + (h : ℝ)))
      have hsq_sq : sq1 * sq1 = 1 * (1 + (h : ℝ)) := Real.mul_self_sqrt (by positivity)
      rw [← hsq_sq]; field_simp [hsq_pos.ne', ht0.ne', hh0.ne']
    rw [hsimp]
    have hsq1 : 1 ≤ (1 + Real.log M₀) ^ 2 := by nlinarith
    calc (0 : ℝ) ^ r * hbGaussCDF (L 1) * Real.sqrt (1 * (1 + (h : ℝ))) / (t * (h : ℝ))
        ≤ 1 * 1 * (2 * M₀) / (t * (h : ℝ)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul (mul_le_mul h0r (hbGaussCDF_bounds _).2 (hbGaussCDF_bounds _).1 (by norm_num)) hsq_le hsq_pos.le (by norm_num))
            (by positivity)
      _ = 2 * (M₀ / (t * (h : ℝ))) := by ring
      _ ≤ 2 * (1 + Real.log M₀) ^ 2 * t ^ (-(1 / 3 : ℝ)) := by
          rw [hM₀_rat]; nlinarith [Real.rpow_pos_of_pos ht0 (-(1 / 3 : ℝ))]
  have hbd_int : ‖∫ m in (1 : ℝ)..M₀, (wR' m : ℂ) * Complex.exp ((F m : ℂ) * Complex.I)‖ ≤
      21 * (1 + Real.log M₀) ^ 2 * t ^ (-(1 / 3 : ℝ)) := by
    have hFc : ContinuousOn F (Set.Icc (1 : ℝ) M₀) := fun m hm => (hF m hm).continuousAt.continuousWithinAt
    have hint_c : ContinuousOn (fun m => ‖(wR' m : ℂ) * Complex.exp ((F m : ℂ) * Complex.I)‖) (Set.Icc (1 : ℝ) M₀) :=
      (hw'c.mul (Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn hFc).mul continuousOn_const))).norm
    let maj : ℝ → ℝ := fun m => (5 * (1 + Real.log M₀) ^ 2 / (t * (h : ℝ))) * (1 + Real.sqrt (h : ℝ) / Real.sqrt m)
    have hmaj_c : ContinuousOn maj (Set.Icc (1 : ℝ) M₀) :=
      continuousOn_const.mul (continuousOn_const.add
        (continuousOn_const.div (Real.continuous_sqrt.continuousOn) fun m hm =>
          (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hm.1)).ne'))
    have hmaj_int : (∫ m in (1 : ℝ)..M₀, (1 + Real.sqrt (h : ℝ) / Real.sqrt m)) ≤ 3 * M₀ := by
      have hd : ∀ m ∈ Set.uIcc (1 : ℝ) M₀,
          HasDerivAt (fun s => s + 2 * Real.sqrt (h : ℝ) * Real.sqrt s) (1 + Real.sqrt (h : ℝ) / Real.sqrt m) m := by
        intro m hm
        rw [Set.uIcc_of_le hM₀1] at hm
        have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm.1
        have hs := (hasDerivAt_id m).sqrt hm0.ne'
        refine ((hasDerivAt_id m).add (hs.const_mul (2 * Real.sqrt (h : ℝ)))).congr_deriv ?_
        have hsq0 : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm0).ne'
        simp only [id_eq]; field_simp [hsq0]
      have hcont_1 : ContinuousOn (fun m : ℝ => 1 + Real.sqrt (h : ℝ) / Real.sqrt m) (Set.uIcc (1 : ℝ) M₀) := by
        rw [Set.uIcc_of_le hM₀1]
        exact continuousOn_const.add (continuousOn_const.div Real.continuous_sqrt.continuousOn
          fun m hm => (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hm.1)).ne')
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_1.intervalIntegrable]
      have hsq_le : Real.sqrt (h : ℝ) * Real.sqrt M₀ ≤ M₀ := by
        rw [← Real.sqrt_mul hh0.le, Real.sqrt_le_left (by positivity)]; nlinarith [hM₀_ge_h]
      have hpos1 : 0 ≤ 1 + 2 * Real.sqrt (h : ℝ) * Real.sqrt 1 := by positivity
      linarith
    calc ‖∫ m in (1 : ℝ)..M₀, (wR' m : ℂ) * Complex.exp ((F m : ℂ) * Complex.I)‖
        ≤ ∫ m in (1 : ℝ)..M₀, ‖(wR' m : ℂ) * Complex.exp ((F m : ℂ) * Complex.I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hM₀1
      _ ≤ ∫ m in (1 : ℝ)..M₀, maj m := by
          refine intervalIntegral.integral_mono_on hM₀1
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hM₀1).mpr hint_c.integrableOn_Icc)
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hM₀1).mpr hmaj_c.integrableOn_Icc) fun m hm => ?_
          have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm.1
          have hmh0 : 0 < m + (h : ℝ) := by linarith
          have hsq_pos : 0 < Real.sqrt (m * (m + (h : ℝ))) := Real.sqrt_pos.mpr (by positivity)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
          dsimp only [wR', maj]
          rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (t * (h : ℝ)))]
          have hlm_nn : 0 ≤ Real.log m := Real.log_nonneg hm.1
          have hlm_le : Real.log m ≤ Real.log M₀ := Real.log_le_log hm0 hm.2
          have hp_r : (Real.log m) ^ r ≤ (1 + Real.log M₀) ^ 2 :=
            (pow_le_pow_left₀ hlm_nn (by linarith) r).trans (pow_le_pow_right₀ h1L_ge1 hr)
          have hp_r1 : (Real.log m) ^ (r - 1) ≤ (1 + Real.log M₀) ^ 2 :=
            (pow_le_pow_left₀ hlm_nn (by linarith) (r - 1)).trans (pow_le_pow_right₀ h1L_ge1 ((Nat.sub_le r 1).trans hr))
          have hr2 : (r : ℝ) ≤ 2 := by exact_mod_cast hr
          have hratio_sq : Real.sqrt (m * (m + (h : ℝ))) / m ≤ 1 + Real.sqrt (h : ℝ) / Real.sqrt m := by
            have h1 : Real.sqrt (m * (m + (h : ℝ))) / m = Real.sqrt ((m + (h : ℝ)) / m) := by
              rw [Real.sqrt_mul hm0.le, Real.sqrt_div hmh0.le]
              have hsq_m : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm0.le
              have hsqm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm0).ne'
              calc Real.sqrt m * Real.sqrt (m + (h : ℝ)) / m
                  = Real.sqrt m * Real.sqrt (m + (h : ℝ)) / (Real.sqrt m * Real.sqrt m) := by rw [hsq_m]
                _ = Real.sqrt (m + (h : ℝ)) / Real.sqrt m := by field_simp [hsqm_ne]
            rw [h1]
            have h2 : Real.sqrt ((m + (h : ℝ)) / m) ≤ 1 + Real.sqrt ((h : ℝ) / m) := by
              rw [add_div, div_self hm0.ne', Real.sqrt_le_left (by positivity)]
              nlinarith [Real.sq_sqrt (show 0 ≤ (h : ℝ) / m by positivity), Real.sqrt_nonneg ((h : ℝ) / m)]
            simpa [Real.sqrt_div hh0.le] using h2
          have h2mh_le : (2 * m + (h : ℝ)) / (2 * Real.sqrt (m * (m + (h : ℝ)))) ≤ 1 + Real.sqrt (h : ℝ) / Real.sqrt m := by
            have h1 : (2 * m + (h : ℝ)) / (2 * Real.sqrt (m * (m + (h : ℝ)))) ≤ Real.sqrt (m * (m + (h : ℝ))) / m := by
              rw [div_le_div_iff₀ (by positivity) hm0]
              have hsq_sq : Real.sqrt (m * (m + (h : ℝ))) * Real.sqrt (m * (m + (h : ℝ))) = m * (m + (h : ℝ)) :=
                Real.mul_self_sqrt (by positivity)
              nlinarith only [hsq_sq, hm0, hh0]
            exact h1.trans hratio_sq
          have hgauss1 : (1 / (2 * Real.sqrt Real.pi)) * Real.exp (-(L m) ^ 2 / 4) ≤ 1 := by
            have hpi : 1 ≤ Real.sqrt Real.pi := by rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.two_le_pi]
            have hLsq : -(L m) ^ 2 / 4 ≤ 0 := by have hnn := sq_nonneg (L m); linarith only [hnn]
            have hexp : Real.exp (-(L m) ^ 2 / 4) ≤ 1 := Real.exp_le_one_iff.mpr hLsq
            have h1 : 1 / (2 * Real.sqrt Real.pi) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hpi]
            exact (mul_le_mul h1 hexp (Real.exp_pos _).le (by norm_num)).trans_eq (mul_one 1)
          have hinv_sum : m⁻¹ + (m + (h : ℝ))⁻¹ ≤ 2 / m := by
            have h1 : (m + (h : ℝ))⁻¹ ≤ m⁻¹ := inv_anti₀ hm0 (by linarith only [hh0])
            have h2 : 2 / m = m⁻¹ + m⁻¹ := by ring
            linarith only [h1, h2]
          set R : ℝ := 1 + Real.sqrt (h : ℝ) / Real.sqrt m
          have hR_nn : 0 ≤ R := by dsimp [R]; positivity
          have ha : (r : ℝ) * (Real.log m) ^ (r - 1) * m⁻¹ * Real.sqrt (m * (m + (h : ℝ))) ≤
              2 * (1 + Real.log M₀) ^ 2 * R := by
            have heq : (r : ℝ) * (Real.log m) ^ (r - 1) * m⁻¹ * Real.sqrt (m * (m + (h : ℝ))) =
                ((r : ℝ) * (Real.log m) ^ (r - 1)) * (Real.sqrt (m * (m + (h : ℝ))) / m) := by ring
            rw [heq]
            exact mul_le_mul (mul_le_mul hr2 hp_r1 (pow_nonneg hlm_nn _) (by norm_num)) hratio_sq (div_nonneg hsq_pos.le hm0.le) (by positivity)
          have hb : (Real.log m) ^ r * ((2 * m + (h : ℝ)) / (2 * Real.sqrt (m * (m + (h : ℝ))))) ≤
              (1 + Real.log M₀) ^ 2 * R :=
            mul_le_mul hp_r h2mh_le (div_nonneg (by linarith only [hm0, hh0]) (by linarith only [hsq_pos])) (sq_nonneg _)
          set P1 : ℝ := ((r : ℝ) * (Real.log m) ^ (r - 1) * m⁻¹ * Real.sqrt (m * (m + (h : ℝ))) +
              (Real.log m) ^ r * ((2 * m + (h : ℝ)) / (2 * Real.sqrt (m * (m + (h : ℝ)))))) * hbGaussCDF (L m)
          set P2 : ℝ := (Real.log m) ^ r * Real.sqrt (m * (m + (h : ℝ))) *
              ((1 / (2 * Real.sqrt Real.pi)) * Real.exp (-(L m) ^ 2 / 4)) * (m⁻¹ + (m + (h : ℝ))⁻¹)
          have hpart1 : |P1| ≤ 3 * (1 + Real.log M₀) ^ 2 * R := by
            have hP1a_nn : 0 ≤ (r : ℝ) * (Real.log m) ^ (r - 1) * m⁻¹ * Real.sqrt (m * (m + (h : ℝ))) +
                (Real.log m) ^ r * ((2 * m + (h : ℝ)) / (2 * Real.sqrt (m * (m + (h : ℝ))))) := add_nonneg
              (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (pow_nonneg hlm_nn _)) (inv_nonneg.mpr hm0.le)) hsq_pos.le)
              (mul_nonneg (pow_nonneg hlm_nn _) (div_nonneg (by linarith only [hm0, hh0]) (by linarith only [hsq_pos])))
            have hsum_ab : (r : ℝ) * (Real.log m) ^ (r - 1) * m⁻¹ * Real.sqrt (m * (m + (h : ℝ))) +
                (Real.log m) ^ r * ((2 * m + (h : ℝ)) / (2 * Real.sqrt (m * (m + (h : ℝ))))) ≤
                3 * (1 + Real.log M₀) ^ 2 * R := by linarith only [ha, hb]
            dsimp only [P1]
            rw [abs_of_nonneg (mul_nonneg hP1a_nn (hbGaussCDF_bounds _).1)]
            exact (mul_le_mul hsum_ab (hbGaussCDF_bounds _).2 (hbGaussCDF_bounds _).1 (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hR_nn)).trans_eq (mul_one _)
          have hpart2 : |P2| ≤ 2 * (1 + Real.log M₀) ^ 2 * R := by
            have hP2_nn : 0 ≤ P2 := by
              dsimp only [P2]
              exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hlm_nn _) hsq_pos.le) (by positivity))
                (add_nonneg (inv_nonneg.mpr hm0.le) (inv_nonneg.mpr hmh0.le))
            rw [abs_of_nonneg hP2_nn]
            dsimp only [P2]
            have h1 : (Real.log m) ^ r * Real.sqrt (m * (m + (h : ℝ))) *
                ((1 / (2 * Real.sqrt Real.pi)) * Real.exp (-(L m) ^ 2 / 4)) * (m⁻¹ + (m + (h : ℝ))⁻¹) ≤
                (Real.log m) ^ r * Real.sqrt (m * (m + (h : ℝ))) * 1 * (2 / m) := by
              have hA : (Real.log m) ^ r * Real.sqrt (m * (m + (h : ℝ))) *
                  ((1 / (2 * Real.sqrt Real.pi)) * Real.exp (-(L m) ^ 2 / 4)) ≤
                  (Real.log m) ^ r * Real.sqrt (m * (m + (h : ℝ))) * 1 :=
                mul_le_mul_of_nonneg_left hgauss1 (mul_nonneg (pow_nonneg hlm_nn _) hsq_pos.le)
              exact mul_le_mul hA hinv_sum (add_nonneg (inv_nonneg.mpr hm0.le) (inv_nonneg.mpr hmh0.le))
                (mul_nonneg (mul_nonneg (pow_nonneg hlm_nn _) hsq_pos.le) (by norm_num))
            have h2 : (Real.log m) ^ r * Real.sqrt (m * (m + (h : ℝ))) * 1 * (2 / m) =
                (2 * (Real.log m) ^ r) * (Real.sqrt (m * (m + (h : ℝ))) / m) := by ring
            rw [h2] at h1
            exact h1.trans (mul_le_mul (by linarith only [hp_r]) hratio_sq (div_nonneg hsq_pos.le hm0.le) (mul_nonneg (by norm_num) (sq_nonneg _)))
          have hsub : |P1 - P2| ≤ |P1| + |P2| := abs_sub P1 P2
          calc (1 / (t * (h : ℝ))) * |P1 - P2| ≤ (1 / (t * (h : ℝ))) * (5 * (1 + Real.log M₀) ^ 2 * R) :=
                mul_le_mul_of_nonneg_left (by linarith only [hsub, hpart1, hpart2]) (by positivity)
            _ = (5 * (1 + Real.log M₀) ^ 2 / (t * (h : ℝ))) * R := by ring
      _ = (5 * (1 + Real.log M₀) ^ 2 / (t * (h : ℝ))) * ∫ m in (1 : ℝ)..M₀, (1 + Real.sqrt (h : ℝ) / Real.sqrt m) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (5 * (1 + Real.log M₀) ^ 2 / (t * (h : ℝ))) * (3 * M₀) :=
          mul_le_mul_of_nonneg_left hmaj_int (by positivity)
      _ = 15 * (1 + Real.log M₀) ^ 2 * (M₀ / (t * (h : ℝ))) := by ring
      _ ≤ 21 * (1 + Real.log M₀) ^ 2 * t ^ (-(1 / 3 : ℝ)) := by
          rw [hM₀_rat]; nlinarith [Real.rpow_pos_of_pos ht0 (-(1 / 3 : ℝ)), sq_nonneg (1 + Real.log M₀)]
  have htri1 := norm_sub_le (u M₀ * (q M₀ : ℂ) * Complex.exp ((F M₀ : ℂ) * Complex.I) -
      u 1 * (q 1 : ℂ) * Complex.exp ((F 1 : ℂ) * Complex.I))
      (∫ m in (1 : ℝ)..M₀, (wR' m : ℂ) * Complex.exp ((F m : ℂ) * Complex.I))
  have htri2 := norm_sub_le (u M₀ * (q M₀ : ℂ) * Complex.exp ((F M₀ : ℂ) * Complex.I))
      (u 1 * (q 1 : ℂ) * Complex.exp ((F 1 : ℂ) * Complex.I))
  linarith only [htri1, htri2, hbd_M0, hbd_1, hbd_int]

/-- Exact change of variables `m = (t / (2 π)) / z` on `(M₀, ∞) ↔ (0, Z₀)` for the simplified main term. -/
lemma mainSimp_Ioi_eq_basis_combo (c2 c1 c0 : ℕ → ℝ) {t M₀ : ℝ} (ht : 0 < t) (hM₀ : 1 ≤ M₀)
    {h : ℕ} (hh : 1 ≤ h) :
    let Z₀ : ℝ := t / (2 * Real.pi * M₀)
    let ℓ : ℝ := Real.log (2 * Real.pi)
    let I0 : ℂ := ∫ z in Set.Ioo (0 : ℝ) Z₀, (phiBasis 0 z : ℂ) * Complex.exp (((2 * Real.pi * (h : ℝ) * z : ℝ) : ℂ) * Complex.I)
    let I1 : ℂ := ∫ z in Set.Ioo (0 : ℝ) Z₀, (phiBasis 1 z : ℂ) * Complex.exp (((2 * Real.pi * (h : ℝ) * z : ℝ) : ℂ) * Complex.I)
    let I2 : ℂ := ∫ z in Set.Ioo (0 : ℝ) Z₀, (phiBasis 2 z : ℂ) * Complex.exp (((2 * Real.pi * (h : ℝ) * z : ℝ) : ℂ) * Complex.I)
    (∫ m in Set.Ioi M₀,
      (((c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h : ℝ) : ℂ) / (m : ℂ)) *
        (Complex.exp (((t * (h : ℝ) / m : ℝ) : ℂ) * Complex.I) * V0 1 t (m * m))) =
      ((c2 h : ℂ) * I0) * ((Real.log t : ℂ) ^ 2) +
      (((-2 * ℓ * c2 h + c1 h : ℝ) : ℂ) * I0 + ((-2 * c2 h : ℝ) : ℂ) * I1) * (Real.log t : ℂ) +
      (((ℓ ^ 2 * c2 h - ℓ * c1 h + c0 h : ℝ) : ℂ) * I0 +
        ((2 * ℓ * c2 h - c1 h : ℝ) : ℂ) * I1 + (c2 h : ℂ) * I2) := by
  intro Z₀ ℓ I0 I1 I2
  have hM₀0 : 0 < M₀ := by linarith
  have hC0 : 0 < t / (2 * Real.pi) := by positivity
  set C : ℝ := t / (2 * Real.pi)
  have hZ₀0 : 0 < Z₀ := by dsimp [Z₀]; positivity
  let f : ℝ → ℝ := fun z => C / z
  let f' : ℝ → ℝ := fun z => -C / z ^ 2
  have himg : f '' Set.Ioo (0 : ℝ) Z₀ = Set.Ioi M₀ := by
    ext m
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi, f]
    constructor
    · rintro ⟨z, ⟨hz0, hzZ⟩, rfl⟩
      have h1 : C / Z₀ < C / z := div_lt_div_of_pos_left hC0 hz0 hzZ
      have hCZ : C / Z₀ = M₀ := by dsimp [C, Z₀]; field_simp [Real.pi_ne_zero, ht.ne', hM₀0.ne']
      linarith
    · intro hm
      have hm0 : 0 < m := lt_trans hM₀0 hm
      refine ⟨C / m, ⟨div_pos hC0 hm0, ?_⟩, ?_⟩
      · have hCZ : C / M₀ = Z₀ := by dsimp [C, Z₀]; field_simp [Real.pi_ne_zero, hM₀0.ne']
        rw [← hCZ]; exact div_lt_div_of_pos_left hC0 hM₀0 hm
      · field_simp [hC0.ne', hm0.ne']
  have hf' : ∀ z ∈ Set.Ioo (0 : ℝ) Z₀, HasDerivWithinAt f (f' z) (Set.Ioo (0 : ℝ) Z₀) z := fun z hz => by
    have h1 := ((hasDerivAt_inv hz.1.ne').const_mul C).congr_of_eventuallyEq
      (Eventually.of_forall fun x => div_eq_mul_inv C x)
    exact (h1.congr_deriv (by dsimp [f']; ring)).hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioo (0 : ℝ) Z₀) := fun z1 hz1 z2 hz2 heq => by
    have heq' : C / z1 = C / z2 := heq
    have h1 : C * z2 = C * z1 := by
      have := (div_eq_div_iff hz1.1.ne' hz2.1.ne').mp heq'
      linarith
    exact (mul_left_cancel₀ hC0.ne' h1).symm
  let g : ℝ → ℂ := fun m =>
    (((c2 h * (Real.log m) ^ 2 + c1 h * Real.log m + c0 h : ℝ) : ℂ) / (m : ℂ)) *
      (Complex.exp (((t * (h : ℝ) / m : ℝ) : ℂ) * Complex.I) * V0 1 t (m * m))
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hf' hinj g
  rw [himg] at hchg
  change ∫ m in Set.Ioi M₀, g m = _
  rw [hchg]
  have hint_phi : ∀ r : ℕ, r ≤ 2 →
      IntegrableOn (fun z : ℝ => (phiBasis r z : ℂ) * Complex.exp (((2 * Real.pi * (h : ℝ) * z : ℝ) : ℂ) * Complex.I))
        (Set.Ioo (0 : ℝ) Z₀) volume := by
    intro r hr
    have hcont : ContinuousOn (fun z : ℝ => (phiBasis r z : ℂ) * Complex.exp (((2 * Real.pi * (h : ℝ) * z : ℝ) : ℂ) * Complex.I))
        (Set.Ioo (0 : ℝ) Z₀) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (fun z (hz : z ∈ Set.Ioo (0 : ℝ) Z₀) => (hasDerivAt_phiBasis hz.1).continuousAt.continuousWithinAt)).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const)).continuousOn
    refine (integrableOn_const (C := max (32 * Real.exp 16) ((1 + Real.log (max 1 Z₀)) ^ r))
      (hs := measure_Ioo_lt_top.ne)).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    refine (ae_restrict_mem measurableSet_Ioo).mono fun z hz => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
    by_cases hz1 : z ≤ 1
    · exact ((phiBasis_bounds_le_one hr hz.1 hz1).1.trans (by nlinarith [Real.exp_pos 16, hz1])).trans (le_max_left _ _)
    · have hz1' : 1 ≤ z := le_of_not_ge hz1
      have hL : 1 + Real.log z ≤ 1 + Real.log (max 1 Z₀) := by
        linarith [Real.log_le_log hz.1 (le_trans (le_of_lt hz.2) (le_max_right (1 : ℝ) Z₀))]
      have hLz : 0 ≤ 1 + Real.log z := by linarith [Real.log_nonneg hz1']
      have h1 : |phiBasis r z| ≤ (1 + Real.log (max 1 Z₀)) ^ r :=
        ((phiBasis_bounds_ge_one hr hz1').1.trans (div_le_self (by positivity) hz1')).trans
          (pow_le_pow_left₀ hLz hL r)
      exact h1.trans (le_max_right _ _)
  let K0 : ℂ := (c2 h : ℂ) * (Real.log t : ℂ) ^ 2 +
    ((-2 * ℓ * c2 h + c1 h : ℝ) : ℂ) * (Real.log t : ℂ) +
    ((ℓ ^ 2 * c2 h - ℓ * c1 h + c0 h : ℝ) : ℂ)
  let K1 : ℂ := ((-2 * c2 h : ℝ) : ℂ) * (Real.log t : ℂ) + ((2 * ℓ * c2 h - c1 h : ℝ) : ℂ)
  let K2 : ℂ := (c2 h : ℂ)
  have hpt : ∀ z ∈ Set.Ioo (0 : ℝ) Z₀,
      |f' z| • g (f z) =
        K0 * ((phiBasis 0 z : ℂ) * Complex.exp (((2 * Real.pi * (h : ℝ) * z : ℝ) : ℂ) * Complex.I)) +
        K1 * ((phiBasis 1 z : ℂ) * Complex.exp (((2 * Real.pi * (h : ℝ) * z : ℝ) : ℂ) * Complex.I)) +
        K2 * ((phiBasis 2 z : ℂ) * Complex.exp (((2 * Real.pi * (h : ℝ) * z : ℝ) : ℂ) * Complex.I)) := by
    intro z hz
    have hz0 : 0 < z := hz.1
    have hfz0 : 0 < C / z := div_pos hC0 hz0
    have habs : |f' z| = C / z ^ 2 := by
      dsimp [f']; rw [abs_div, abs_neg, abs_of_pos hC0, abs_of_pos (pow_pos hz0 2)]
    rw [habs, Complex.real_smul]
    dsimp only [g, f]
    have hV0 : V0 1 t ((C / z) * (C / z)) = (hbGaussCDF (2 * Real.log z) : ℂ) := by
      rw [V0_one_eq_hbGaussCDF ht (mul_pos hfz0 hfz0)]
      congr 2
      have hrew : t ^ 2 / (4 * Real.pi ^ 2 * (C / z * (C / z))) = z ^ 2 := by
        dsimp [C]; field_simp [Real.pi_ne_zero, ht.ne', hz0.ne']; ring
      rw [hrew, Real.log_pow]; push_cast; ring
    have hexp_arg : t * (h : ℝ) / (C / z) = 2 * Real.pi * (h : ℝ) * z := by
      dsimp [C]; field_simp [Real.pi_ne_zero, ht.ne', hz0.ne']
    have hlog_fz : Real.log (C / z) = Real.log t - ℓ - Real.log z := by
      dsimp [C, ℓ]
      rw [Real.log_div hC0.ne' hz0.ne', Real.log_div ht.ne' (by positivity)]
    rw [hV0, hexp_arg, hlog_fz, phiBasis_eq_of_pos hz0, phiBasis_eq_of_pos hz0, phiBasis_eq_of_pos hz0]
    simp only [pow_zero, pow_one, one_mul]
    have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC0.ne'
    have hz_ne : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz0.ne'
    dsimp only [K0, K1, K2]
    push_cast
    field_simp [hC_ne, hz_ne]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hpt]
  have hi0 := (hint_phi 0 (by norm_num)).const_mul K0
  have hi1 := (hint_phi 1 (by norm_num)).const_mul K1
  have hi2 := (hint_phi 2 (by norm_num)).const_mul K2
  have hi01 : IntegrableOn (fun z : ℝ =>
      K0 * ((phiBasis 0 z : ℂ) * Complex.exp (((2 * Real.pi * (h : ℝ) * z : ℝ) : ℂ) * Complex.I)) +
      K1 * ((phiBasis 1 z : ℂ) * Complex.exp (((2 * Real.pi * (h : ℝ) * z : ℝ) : ℂ) * Complex.I)))
      (Set.Ioo (0 : ℝ) Z₀) volume := hi0.add hi1
  rw [MeasureTheory.integral_add hi01 hi2, MeasureTheory.integral_add hi0 hi1,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  change K0 * I0 + K1 * I1 + K2 * I2 = _
  dsimp only [K0, K1, K2]
  ring

end

end HeathBrown1979

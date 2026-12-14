import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Smooth1
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Smooth2

/-!
# Smooth Periodic Bumps, Twisted 1D/3D Fourier Expansions, and Riesz-Mellin Kernels

Top-level umbrella module for Pillar 3 of Mitsui's ternary Goldbach theorem in `Z[zeta_5]`.
Re-exports:
* `Cyc5Smooth1`: 1D `C^2` smooth step `sm_step`, compact bump `sm_bump0`, `1`-periodic bump
  `sm_bump`, and inner minorant `sm_bump_inner`.
* `Cyc5Smooth2`: 1D twisted Fourier expansion `sm_fourierCoeff` and 3D product bump theorem
  `sm_prod3_fourier_approx`.

And provides Section 5:
* `k = 2` logarithmic Riesz kernel `sm_logRieszKernel` (`((log t)^2 / 2) 1_{(0, 1]}`) with Mellin
  transform `1 / s^3`, full Dirichlet-series Mellin inversion `sm_mellin_riesz_identity`, and
  pole-subtraction kernel `sm_logRieszPoleKernel` with Mellin transform `1 / ((s - 1) s^3)`.
* `k = 1` Riesz-Mellin wrappers (`sm_logRiesz`, `sm_riesz1_mellinInv`, `sm_poleRiesz1_mellinInv`,
  `sm_logRiesz_iteratedDeriv_bound`) and general vertical-line decay `sm_mellinInv_vertical_decay`
  building on `OAI.LargePrimeGaps`.
-/

namespace Cyc5Mitsui

open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform

/-! ## Section 5: 1D `logRiesz` Mellin Inversion Kernel and `OAI.LargePrimeGaps` Wrappers -/

/-- `k = 2` logarithmic Riesz kernel `((log t)^2 / 2) * 1_{(0, 1]}(t)` with Mellin transform
`1 / s^3` for `Re(s) > 0`. -/
noncomputable def sm_logRieszKernel (t : ℝ) : ℂ :=
  (Ioc 0 1).indicator (fun t : ℝ => (((Real.log t) ^ 2 / 2 : ℝ) : ℂ)) t

/-- `k = 1` logarithmic kernel `(-log t) * 1_{(0, 1]}(t)` with Mellin transform `1 / s^2`. -/
noncomputable def sm_log1Kernel (t : ℝ) : ℂ :=
  (Ioc 0 1).indicator (fun t : ℝ => ((-Real.log t : ℝ) : ℂ)) t

/-- Pole-subtraction kernel `(t^{-1} - 1 + log t - (log t)^2 / 2) * 1_{(0, 1]}(t)` with Mellin
transform `1 / ((s - 1) s^3)` for `Re(s) > 1`. -/
noncomputable def sm_logRieszPoleKernel (t : ℝ) : ℂ :=
  (Ioc 0 1).indicator
    (fun t : ℝ => ((t⁻¹ - 1 + Real.log t - (Real.log t) ^ 2 / 2 : ℝ) : ℂ)) t

lemma sm_logRieszKernel_eq_of_mem {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    sm_logRieszKernel t = (((Real.log t) ^ 2 / 2 : ℝ) : ℂ) :=
  Set.indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨h0, h1⟩) _

lemma sm_logRieszKernel_eq_zero_of_gt {t : ℝ} (h1 : 1 < t) :
    sm_logRieszKernel t = 0 :=
  Set.indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun h => not_le.mpr h1 h.2) _

lemma sm_logRieszKernel_continuousAt {x : ℝ} (hx : 0 < x) :
    ContinuousAt sm_logRieszKernel x := by
  have he : sm_logRieszKernel =ᶠ[𝓝 x]
      (fun t : ℝ => (((Real.log (min t 1)) ^ 2 / 2 : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    by_cases ht1 : t ≤ 1
    · rw [sm_logRieszKernel_eq_of_mem ht ht1, min_eq_left ht1]
    · have ht1' : 1 < t := not_le.mp ht1
      rw [sm_logRieszKernel_eq_zero_of_gt ht1', min_eq_right ht1'.le, Real.log_one]
      simp
  have hmin : ContinuousAt (fun t : ℝ => min t (1 : ℝ)) x :=
    continuousAt_id.min continuousAt_const
  have hpos : (0 : ℝ) < min x 1 := lt_min hx zero_lt_one
  have hlog : ContinuousAt (fun t : ℝ => Real.log (min t 1)) x :=
    (Real.continuousAt_log hpos.ne').comp (f := fun t : ℝ => min t 1) hmin
  have hcont : ContinuousAt (fun t : ℝ => (((Real.log (min t 1)) ^ 2 / 2 : ℝ) : ℂ)) x :=
    Complex.continuous_ofReal.continuousAt.comp
      (f := fun t : ℝ => (Real.log (min t 1)) ^ 2 / 2) ((hlog.pow 2).div_const 2)
  exact hcont.congr he.symm

/-- Elementary bound `|log t| ≤ (1 / ε) * t^(-ε)` for `0 < t ≤ 1` and `ε > 0`. -/
lemma sm_abs_log_le_rpow {t ε : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hε : 0 < ε) :
    |Real.log t| ≤ (1 / ε) * t ^ (-ε) := by
  have hlog_nonpos : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
  rw [abs_of_nonpos hlog_nonpos]
  have hpos : 0 < t ^ (-ε) := Real.rpow_pos_of_pos ht0 (-ε)
  have hle : Real.log (t ^ (-ε)) ≤ t ^ (-ε) := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  rw [Real.log_rpow ht0] at hle
  have : -Real.log t = (1 / ε) * (-ε * Real.log t) := by field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- `t^s * (log t)^k → 0` as `t → 0+` for `Re(s) > 0` and any `k : ℕ`. -/
lemma sm_tendsto_cpow_log_zero {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ s * ((Real.log t : ℂ) ^ k)) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hε : 0 < s.re / (2 * (k + 1 : ℕ)) := by positivity
  have htend : Tendsto (fun t : ℝ => ((1 / (s.re / (2 * (k + 1 : ℕ)))) ^ k) * t ^ (s.re / 2))
      (𝓝[>] 0) (𝓝 0) := by
    have hr : Tendsto (fun t : ℝ => t ^ (s.re / 2)) (𝓝[>] 0) (𝓝 0) := by
      have := Real.continuousAt_rpow_const (0 : ℝ) (s.re / 2) (Or.inr (by positivity))
      simpa [Real.zero_rpow (by positivity : s.re / 2 ≠ 0)] using
        this.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hr.const_mul _
  refine squeeze_zero_norm' ?_ htend
  filter_upwards [inter_mem_nhdsWithin (Ioi (0 : ℝ)) (Iio_mem_nhds zero_lt_one)] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 := le_of_lt ht.2
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
    Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real, Real.norm_eq_abs]
  set ε := s.re / (2 * (k + 1 : ℕ))
  have hlog := sm_abs_log_le_rpow ht0 ht1 hε
  have hpow : |Real.log t| ^ k ≤ ((1 / ε) * t ^ (-ε)) ^ k :=
    pow_le_pow_left₀ (abs_nonneg _) hlog k
  rw [mul_pow, ← Real.rpow_natCast (t ^ (-ε)) k, ← Real.rpow_mul ht0.le] at hpow
  calc t ^ s.re * |Real.log t| ^ k
      ≤ t ^ s.re * ((1 / ε) ^ k * t ^ (-ε * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_pos_of_pos ht0 _).le
    _ = (1 / ε) ^ k * (t ^ s.re * t ^ (-ε * (k : ℝ))) := by ring
    _ = (1 / ε) ^ k * t ^ (s.re + -ε * (k : ℝ)) := by rw [← Real.rpow_add ht0]
    _ ≤ (1 / ε) ^ k * t ^ (s.re / 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_ge ht0 ht1
        have hle : ε * (k : ℝ) ≤ s.re / 2 := by
          dsimp [ε]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          have hk : (k : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
          nlinarith
        linarith

/-- Integrability of `t^(s - 1) * (log t)^k` on `Ioc 0 1` for `0 < s.re`. -/
lemma sm_integrableOn_cpow_log {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * ((Real.log t : ℂ) ^ k)) (Ioc 0 1) := by
  set ε := s.re / (2 * (k + 1 : ℕ))
  have hε : 0 < ε := by positivity
  have hdom : IntegrableOn (fun t : ℝ => (1 / ε) ^ k * t ^ (s.re / 2 - 1)) (Ioc 0 1) := by
    have hrpow : IntervalIntegrable (fun t : ℝ => t ^ (s.re / 2 - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hrpow).const_mul _
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (s - 1) * ((Real.log t : ℂ) ^ k))
      (volume.restrict (Ioc 0 1)) := by
    have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * ((Real.log t : ℂ) ^ k)) (Ioc 0 1) := by
      intro t ht
      have h1 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (s - 1)) t :=
        Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr ht.1.ne')
      have h2 : ContinuousAt (fun x : ℝ => (Real.log x : ℂ) ^ k) t :=
        (Complex.continuous_ofReal.continuousAt.comp
          (f := Real.log) (Real.continuousAt_log ht.1.ne')).pow k
      exact (h1.mul h2).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 := ht.2
  rw [norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re,
    Complex.one_re, Complex.norm_real, Real.norm_eq_abs]
  have hlog := sm_abs_log_le_rpow ht0 ht1 hε
  have hpow : |Real.log t| ^ k ≤ ((1 / ε) * t ^ (-ε)) ^ k :=
    pow_le_pow_left₀ (abs_nonneg _) hlog k
  rw [mul_pow, ← Real.rpow_natCast (t ^ (-ε)) k, ← Real.rpow_mul ht0.le] at hpow
  calc t ^ (s.re - 1) * |Real.log t| ^ k
      ≤ t ^ (s.re - 1) * ((1 / ε) ^ k * t ^ (-ε * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_pos_of_pos ht0 _).le
    _ = (1 / ε) ^ k * (t ^ (s.re - 1) * t ^ (-ε * (k : ℝ))) := by ring
    _ = (1 / ε) ^ k * t ^ (s.re - 1 + -ε * (k : ℝ)) := by rw [← Real.rpow_add ht0]
    _ ≤ (1 / ε) ^ k * t ^ (s.re / 2 - 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_ge ht0 ht1
        have hle : ε * (k : ℝ) ≤ s.re / 2 := by
          dsimp [ε]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          have hk : (k : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
          nlinarith
        linarith

/-- Helper: `HasDerivAt` of `(t : ℂ)^s` for `t > 0`. -/
lemma sm_hasDerivAt_ofReal_cpow {s : ℂ} {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ s) (s * (t : ℂ) ^ (s - 1)) t := by
  have h : HasDerivAt (fun z : ℂ => z ^ s) (s * (t : ℂ) ^ (s - 1)) (t : ℂ) := by
    have h0 := (hasDerivAt_id (t : ℂ)).cpow_const (c := s) (Or.inl (by simpa using ht))
    simpa [mul_one] using h0
  exact h.comp_ofReal

/-- Mellin transform of `sm_log1Kernel` is `1 / s^2` for `Re(s) > 0`. -/
lemma sm_hasMellin_log1Kernel {s : ℂ} (hs : 0 < s.re) :
    HasMellin sm_log1Kernel s (1 / s ^ 2) := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hconv : MellinConvergent sm_log1Kernel s := by
    unfold MellinConvergent sm_log1Kernel
    have heq : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) •
        (Ioc 0 1).indicator (fun t : ℝ => ((-Real.log t : ℝ) : ℂ)) t)
        ((Ioc 0 1).indicator (fun t : ℝ => -((t : ℂ) ^ (s - 1) * ((Real.log t : ℂ) ^ 1))))
        (Ioi 0) := by
      intro t _
      by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [ht]
    rw [integrableOn_congr_fun heq measurableSet_Ioi,
      integrableOn_indicator_iff (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1)).nullMeasurableSet,
      show Ioc (0 : ℝ) 1 ∩ Ioi (0 : ℝ) = Ioc 0 1 from inter_eq_left.mpr Ioc_subset_Ioi_self]
    exact (sm_integrableOn_cpow_log hs 1).neg
  refine ⟨hconv, ?_⟩
  unfold mellin sm_log1Kernel
  have heq : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) •
      (Ioc 0 1).indicator (fun t : ℝ => ((-Real.log t : ℝ) : ℂ)) t)
      ((Ioc 0 1).indicator (fun t : ℝ => -((t : ℂ) ^ (s - 1) * (Real.log t : ℂ))))
      (Ioi 0) := by
    intro t _
    by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [ht]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    setIntegral_indicator measurableSet_Ioc,
    show Ioi (0 : ℝ) ∩ Ioc (0 : ℝ) 1 = Ioc 0 1 from inter_eq_right.mpr Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le zero_le_one]
  let F : ℝ → ℂ := fun t => (t : ℂ) ^ s * (-(Real.log t : ℂ) / s + 1 / s ^ 2)
  have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt F (-((t : ℂ) ^ (s - 1) * (Real.log t : ℂ))) t := by
    intro t ht
    have hpow := sm_hasDerivAt_ofReal_cpow (s := s) ht.1
    have hlog : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((t : ℂ)⁻¹) t := by
      simpa [Complex.ofReal_inv] using (Real.hasDerivAt_log ht.1.ne').ofReal_comp
    have hsec : HasDerivAt (fun x : ℝ => -(Real.log x : ℂ) / s + 1 / s ^ 2)
        (-(t : ℂ)⁻¹ / s) t := by
      simpa using (hlog.neg.div_const s).add_const (1 / s ^ 2)
    have hmul := hpow.mul hsec
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hcp : (t : ℂ) ^ s * (t : ℂ)⁻¹ = (t : ℂ) ^ (s - 1) := by
      rw [Complex.cpow_sub _ _ ht0, Complex.cpow_one, div_eq_mul_inv]
    have hval : s * (t : ℂ) ^ (s - 1) * (-(Real.log t : ℂ) / s + 1 / s ^ 2) +
        (t : ℂ) ^ s * (-(t : ℂ)⁻¹ / s) = -((t : ℂ) ^ (s - 1) * (Real.log t : ℂ)) := by
      calc s * (t : ℂ) ^ (s - 1) * (-(Real.log t : ℂ) / s + 1 / s ^ 2) +
            (t : ℂ) ^ s * (-(t : ℂ)⁻¹ / s)
          = s * (t : ℂ) ^ (s - 1) * (-(Real.log t : ℂ) / s + 1 / s ^ 2) +
              ((t : ℂ) ^ s * (t : ℂ)⁻¹) * (-1 / s) := by ring
        _ = -((t : ℂ) ^ (s - 1) * (Real.log t : ℂ)) := by rw [hcp]; field_simp [hs0]; ring
    rw [hval] at hmul
    exact hmul
  have hF_bot : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h1 := (sm_tendsto_cpow_log_zero hs 1).const_mul (-1 / s)
    have h2 := (sm_tendsto_cpow_log_zero hs 0).const_mul (1 / s ^ 2)
    have hadd := h1.add h2
    simp only [mul_zero, add_zero] at hadd
    refine hadd.congr fun t => ?_
    dsimp [F]; simp only [pow_one, pow_zero, mul_one]; ring
  have hF_top : Tendsto F (𝓝[<] 1) (𝓝 (1 / s ^ 2)) := by
    have hcont : ContinuousAt F 1 := by
      have h1 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ s) 1 :=
        Complex.continuousAt_ofReal_cpow_const 1 s (Or.inr one_ne_zero)
      have h2 : ContinuousAt (fun x : ℝ => -(Real.log x : ℂ) / s + 1 / s ^ 2) 1 :=
        ((Complex.continuous_ofReal.continuousAt.comp
          (f := Real.log) (Real.continuousAt_log one_ne_zero)).neg.div_const s).add
          continuousAt_const
      exact h1.mul h2
    have hval : F 1 = 1 / s ^ 2 := by simp [F]
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hint : IntervalIntegrable (fun t : ℝ => -((t : ℂ) ^ (s - 1) * (Real.log t : ℂ))) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have h := (sm_integrableOn_cpow_log hs 1).neg
    simpa [pow_one] using h
  have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hF_deriv hint
    hF_bot hF_top
  simpa using hres

/-- Mellin transform of `sm_logRieszKernel` (`((log t)^2 / 2) 1_{(0, 1]}`) is `1 / s^3` for
`Re(s) > 0`. -/
lemma sm_hasMellin_logRieszKernel {s : ℂ} (hs : 0 < s.re) :
    HasMellin sm_logRieszKernel s (1 / s ^ 3) := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hconv : MellinConvergent sm_logRieszKernel s := by
    unfold MellinConvergent sm_logRieszKernel
    have heq : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) •
        (Ioc 0 1).indicator (fun t : ℝ => (((Real.log t) ^ 2 / 2 : ℝ) : ℂ)) t)
        ((Ioc 0 1).indicator (fun t : ℝ => (1 / 2 : ℂ) * ((t : ℂ) ^ (s - 1) * ((Real.log t : ℂ) ^ 2))))
        (Ioi 0) := by
      intro t _
      by_cases ht : t ∈ Ioc (0 : ℝ) 1
      · simp only [Set.indicator_of_mem ht, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_pow,
          Complex.ofReal_ofNat]
        ring
      · simp [ht]
    rw [integrableOn_congr_fun heq measurableSet_Ioi,
      integrableOn_indicator_iff (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1)).nullMeasurableSet,
      show Ioc (0 : ℝ) 1 ∩ Ioi (0 : ℝ) = Ioc 0 1 from inter_eq_left.mpr Ioc_subset_Ioi_self]
    exact (sm_integrableOn_cpow_log hs 2).const_mul (1 / 2 : ℂ)
  refine ⟨hconv, ?_⟩
  unfold mellin sm_logRieszKernel
  have heq : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) •
      (Ioc 0 1).indicator (fun t : ℝ => (((Real.log t) ^ 2 / 2 : ℝ) : ℂ)) t)
      ((Ioc 0 1).indicator (fun t : ℝ => (1 / 2 : ℂ) * ((t : ℂ) ^ (s - 1) * ((Real.log t : ℂ) ^ 2))))
      (Ioi 0) := by
    intro t _
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · simp only [Set.indicator_of_mem ht, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_ofNat]
      ring
    · simp [ht]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    setIntegral_indicator measurableSet_Ioc,
    show Ioi (0 : ℝ) ∩ Ioc (0 : ℝ) 1 = Ioc 0 1 from inter_eq_right.mpr Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le zero_le_one]
  let F : ℝ → ℂ := fun t =>
    (t : ℂ) ^ s * ((Real.log t : ℂ) ^ 2 / (2 * s) - (Real.log t : ℂ) / s ^ 2 + 1 / s ^ 3)
  have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt F ((1 / 2 : ℂ) * ((t : ℂ) ^ (s - 1) * ((Real.log t : ℂ) ^ 2))) t := by
    intro t ht
    have hpow := sm_hasDerivAt_ofReal_cpow (s := s) ht.1
    have hlog : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((t : ℂ)⁻¹) t := by
      simpa [Complex.ofReal_inv] using (Real.hasDerivAt_log ht.1.ne').ofReal_comp
    have hlog2 : HasDerivAt (fun x : ℝ => (Real.log x : ℂ) ^ 2)
        (2 * (Real.log t : ℂ) * (t : ℂ)⁻¹) t := by
      have h := hlog.pow 2
      have hval : (2 : ℕ) * (Real.log t : ℂ) ^ (2 - 1) * (t : ℂ)⁻¹ =
          2 * (Real.log t : ℂ) * (t : ℂ)⁻¹ := by push_cast; ring
      rwa [hval] at h
    have hsec : HasDerivAt
        (fun x : ℝ => (Real.log x : ℂ) ^ 2 / (2 * s) - (Real.log x : ℂ) / s ^ 2 + 1 / s ^ 3)
        (2 * (Real.log t : ℂ) * (t : ℂ)⁻¹ / (2 * s) - (t : ℂ)⁻¹ / s ^ 2) t := by
      simpa using ((hlog2.div_const (2 * s)).sub (hlog.div_const (s ^ 2))).add_const (1 / s ^ 3)
    have hmul := hpow.mul hsec
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hcp : (t : ℂ) ^ s * (t : ℂ)⁻¹ = (t : ℂ) ^ (s - 1) := by
      rw [Complex.cpow_sub _ _ ht0, Complex.cpow_one, div_eq_mul_inv]
    have hval : s * (t : ℂ) ^ (s - 1) *
          ((Real.log t : ℂ) ^ 2 / (2 * s) - (Real.log t : ℂ) / s ^ 2 + 1 / s ^ 3) +
        (t : ℂ) ^ s * (2 * (Real.log t : ℂ) * (t : ℂ)⁻¹ / (2 * s) - (t : ℂ)⁻¹ / s ^ 2) =
        (1 / 2 : ℂ) * ((t : ℂ) ^ (s - 1) * (Real.log t : ℂ) ^ 2) := by
      calc s * (t : ℂ) ^ (s - 1) *
            ((Real.log t : ℂ) ^ 2 / (2 * s) - (Real.log t : ℂ) / s ^ 2 + 1 / s ^ 3) +
          (t : ℂ) ^ s * (2 * (Real.log t : ℂ) * (t : ℂ)⁻¹ / (2 * s) - (t : ℂ)⁻¹ / s ^ 2)
          = s * (t : ℂ) ^ (s - 1) *
              ((Real.log t : ℂ) ^ 2 / (2 * s) - (Real.log t : ℂ) / s ^ 2 + 1 / s ^ 3) +
            ((t : ℂ) ^ s * (t : ℂ)⁻¹) * ((Real.log t : ℂ) / s - 1 / s ^ 2) := by
              field_simp [hs0]
        _ = (1 / 2 : ℂ) * ((t : ℂ) ^ (s - 1) * (Real.log t : ℂ) ^ 2) := by
              rw [hcp]; field_simp [hs0]; ring
    rw [hval] at hmul
    exact hmul
  have hF_bot : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h2 := (sm_tendsto_cpow_log_zero hs 2).const_mul (1 / (2 * s))
    have h1 := (sm_tendsto_cpow_log_zero hs 1).const_mul (-1 / s ^ 2)
    have h0 := (sm_tendsto_cpow_log_zero hs 0).const_mul (1 / s ^ 3)
    have hadd := (h2.add h1).add h0
    simp only [mul_zero, add_zero] at hadd
    refine hadd.congr fun t => ?_
    dsimp [F]; simp only [pow_one, pow_zero, mul_one]; ring
  have hF_top : Tendsto F (𝓝[<] 1) (𝓝 (1 / s ^ 3)) := by
    have hcont : ContinuousAt F 1 := by
      have h1 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ s) 1 :=
        Complex.continuousAt_ofReal_cpow_const 1 s (Or.inr one_ne_zero)
      have hl : ContinuousAt (fun x : ℝ => (Real.log x : ℂ)) 1 :=
        Complex.continuous_ofReal.continuousAt.comp
          (f := Real.log) (Real.continuousAt_log one_ne_zero)
      have h2 : ContinuousAt
          (fun x : ℝ => (Real.log x : ℂ) ^ 2 / (2 * s) - (Real.log x : ℂ) / s ^ 2 + 1 / s ^ 3) 1 :=
        (((hl.pow 2).div_const (2 * s)).sub (hl.div_const (s ^ 2))).add continuousAt_const
      exact h1.mul h2
    have hval : F 1 = 1 / s ^ 3 := by simp [F]
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hint : IntervalIntegrable
      (fun t : ℝ => (1 / 2 : ℂ) * ((t : ℂ) ^ (s - 1) * ((Real.log t : ℂ) ^ 2))) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (sm_integrableOn_cpow_log hs 2).const_mul (1 / 2 : ℂ)
  have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hF_deriv hint
    hF_bot hF_top
  simpa using hres

/-- Pointwise norm bound on `1 / (σ + t * I)^3` for `σ > 0`. -/
lemma sm_cube_inv_norm_le {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ‖1 / ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 3‖ ≤ (max (1 / σ ^ 2) 1 / σ) * (1 + t ^ 2)⁻¹ := by
  rw [norm_div, norm_one, norm_pow]
  have hnorm_sq : ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = σ ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  have hnorm_ge : σ ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
    simpa using Complex.re_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I)
  have hcube : σ * (σ ^ 2 + t ^ 2) ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 3 := by
    calc σ * (σ ^ 2 + t ^ 2) = σ * ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by rw [hnorm_sq]
      _ ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ * ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hnorm_ge (sq_nonneg _)
      _ = ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 3 := by ring
  have hpos : 0 < σ * (σ ^ 2 + t ^ 2) := by positivity
  have h1 : 1 ≤ max (1 / σ ^ 2) 1 * σ ^ 2 := by
    have hle : 1 / σ ^ 2 ≤ max (1 / σ ^ 2) 1 := le_max_left _ _
    have hm := mul_le_mul_of_nonneg_right hle (sq_nonneg σ)
    rwa [one_div_mul_cancel (by positivity : σ ^ 2 ≠ 0)] at hm
  have h2 : t ^ 2 ≤ max (1 / σ ^ 2) 1 * t ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg t) (le_max_right _ _)
  have hlin : 1 + t ^ 2 ≤ max (1 / σ ^ 2) 1 * (σ ^ 2 + t ^ 2) := by linarith
  calc 1 / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 3
      ≤ 1 / (σ * (σ ^ 2 + t ^ 2)) := one_div_le_one_div_of_le hpos hcube
    _ ≤ (max (1 / σ ^ 2) 1 / σ) * (1 + t ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ hpos (by positivity)]
        nlinarith

/-- Vertical integrability of `1 / s^3` on `Re(s) = σ > 0`. -/
lemma sm_cube_inv_verticalIntegrable {σ : ℝ} (hσ : 0 < σ) :
    VerticalIntegrable (fun s : ℂ => 1 / s ^ 3) σ := by
  unfold VerticalIntegrable
  have hne : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 3 ≠ 0 := by
    intro t
    refine pow_ne_zero 3 ?_
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre; linarith
  have hc : Continuous (fun t : ℝ => (1 : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 3) := by
    fun_prop (disch := assumption)
  have hdom : Integrable (fun t : ℝ => (max (1 / σ ^ 2) 1 / σ) * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (max (1 / σ ^ 2) 1 / σ)
  exact hdom.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall (sm_cube_inv_norm_le hσ))

/-- Mellin inversion for `1 / s^3`: `mellinInv σ (fun s => 1 / s^3) x = sm_logRieszKernel x`. -/
lemma sm_logRieszKernel_mellinInv {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) :
    mellinInv σ (fun s : ℂ => 1 / s ^ 3) x = sm_logRieszKernel x := by
  have hm : ∀ t : ℝ, mellin sm_logRieszKernel ((σ : ℂ) + (t : ℂ) * Complex.I) =
      1 / ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 3 := fun t =>
    (sm_hasMellin_logRieszKernel (by simpa using hσ)).2
  have hF : VerticalIntegrable (mellin sm_logRieszKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact sm_cube_inv_verticalIntegrable hσ
  rw [← mellinInv_mellin_eq σ sm_logRieszKernel hx
      (sm_hasMellin_logRieszKernel (by simpa using hσ)).1 hF (sm_logRieszKernel_continuousAt hx)]
  simp only [mellinInv, hm]

/-- `k = 2` logarithmic Riesz sum `∑_{1 ≤ n ≤ X} a_n * (log (X / n))^2 / 2`. -/
noncomputable def sm_logRieszSum (a : ℕ → ℂ) (X : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, a n * (((Real.log (X / (n : ℝ))) ^ 2 / 2 : ℝ) : ℂ)

lemma sm_mellinInv_term_logRiesz {σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y)
    (a : ℕ → ℂ) (n : ℕ) :
    mellinInv σ (fun s => LSeries.term a s n / s ^ 3) y =
      if n = 0 then 0 else a n * sm_logRieszKernel ((n : ℝ) * y) := by
  by_cases hn : n = 0
  · simp [hn, mellinInv]
  rw [ite_eq_right hn]
  have hi := sm_logRieszKernel_mellinInv hσ
    (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hy)
  rw [← hi]
  simp only [mellinInv, LSeries.term_of_ne_zero hn, smul_eq_mul, Complex.real_smul]
  rw [mul_left_comm (a n) (((1 / (2 * Real.pi) : ℝ) : ℂ))]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) hy.le]
  simp only [Complex.ofReal_natCast, Complex.cpow_neg]
  ring

/-- `k = 2` logarithmic Riesz Mellin inversion identity for any Dirichlet series:
`mellinInv σ (fun s => LSeries a s / s^3) (1 / X) = ∑_{1 ≤ n ≤ X} a_n * (log (X / n))^2 / 2`. -/
lemma sm_mellin_riesz_identity {σ X : ℝ} (hσ : 0 < σ) (hX : 0 < X)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ : ℂ)) :
    mellinInv σ (fun s => LSeries a s / s ^ 3) (1 / X) = sm_logRieszSum a X := by
  have hy : 0 < 1 / X := one_div_pos.mpr hX
  set y : ℝ := 1 / X
  have hnorm_eq : ∀ (n : ℕ) (t : ℝ),
      ‖(y : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        (LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n /
          ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 3)‖ =
      (y ^ (-σ) * ‖LSeries.term a (σ : ℂ) n‖) *
        ‖1 / ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 3‖ := by
    intro n t
    simp only [norm_mul, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hy,
      Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero, LSeries.norm_term_eq]
    ring
  have hc : ∀ n : ℕ, Continuous (fun t : ℝ => (y : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
      (LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n /
        ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 3)) := by
    intro n
    have hz : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 3 ≠ 0 := by
      intro t
      refine pow_ne_zero 3 ?_
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre; linarith
    have he : Continuous (fun t : ℝ => -((σ : ℂ) + (t : ℂ) * Complex.I)) := by fun_prop
    apply (he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).mul
    apply Continuous.div _ (by fun_prop) hz
    by_cases hn : n = 0
    · simpa [hn] using (continuous_const : Continuous (fun _t : ℝ => (0 : ℂ)))
    · simp only [LSeries.term_of_ne_zero hn]
      apply continuous_const.div
      · exact (show Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) by fun_prop).const_cpow
          (.inl (Nat.cast_ne_zero.mpr hn))
      · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hn))
  have hnorm_int : ∀ n : ℕ, Integrable (fun t : ℝ =>
      ‖(y : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        (LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n /
          ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 3)‖) := by
    intro n
    simp_rw [hnorm_eq]
    exact (sm_cube_inv_verticalIntegrable hσ).norm.const_mul _
  have hi : ∀ n : ℕ, Integrable (fun t : ℝ =>
      (y : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        (LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n /
          ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 3)) :=
    fun n => (integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm_int n)
  have hs : Summable (fun n : ℕ => ∫ t : ℝ,
      ‖(y : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        (LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n /
          ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 3)‖) := by
    simp_rw [hnorm_eq, integral_const_mul]
    exact (ha.norm.mul_left (y ^ (-σ))).mul_right _
  have hswap : mellinInv σ (fun s => LSeries a s / s ^ 3) y =
      ∑' n : ℕ, if n = 0 then 0 else a n * sm_logRieszKernel ((n : ℝ) * y) := by
    have he := integral_tsum_of_summable_integral_norm hi hs
    simp only [mellinInv, smul_eq_mul, Complex.real_smul, LSeries, ← tsum_div_const, ← tsum_mul_left]
    rw [← he, ← tsum_mul_left]
    apply tsum_congr
    intro n
    exact sm_mellinInv_term_logRiesz hσ hy a n
  rw [hswap]
  classical
  rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊X⌋₊)]
  · unfold sm_logRieszSum
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn0, hnx⟩ := Finset.mem_Ioc.mp hn
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hnx' : (n : ℝ) ≤ X := (Nat.le_floor_iff hX.le).mp hnx
    have hm0 : 0 < (n : ℝ) * y := mul_pos hn0' hy
    have hm1 : (n : ℝ) * y ≤ 1 := by dsimp [y]; rw [mul_one_div]; exact (div_le_one hX).mpr hnx'
    rw [ite_eq_right (by omega : n ≠ 0), sm_logRieszKernel_eq_of_mem hm0 hm1]
    have hlog_eq : (Real.log ((n : ℝ) * y)) ^ 2 = (Real.log (X / (n : ℝ))) ^ 2 := by
      have hinv : (n : ℝ) * y = (X / (n : ℝ))⁻¹ := by dsimp [y]; field_simp [hn0'.ne', hX.ne']
      rw [hinv, Real.log_inv, neg_sq]
    rw [hlog_eq]
  · intro n hn
    by_cases hn0 : n = 0
    · simp [hn0]
    have hnx : X < (n : ℝ) := by
      have hnot : ¬n ≤ ⌊X⌋₊ := fun h =>
        hn (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn0, h⟩)
      exact lt_of_not_ge fun h => hnot ((Nat.le_floor_iff hX.le).mpr h)
    have hm1 : 1 < (n : ℝ) * y := by
      dsimp [y]; rw [mul_one_div]; exact (one_lt_div hX).mpr hnx
    rw [ite_eq_right hn0, sm_logRieszKernel_eq_zero_of_gt hm1, mul_zero]

/-- Mellin transform of `sm_logRieszPoleKernel` is `1 / ((s - 1) * s^3)` for `Re(s) > 1`. -/
lemma sm_hasMellin_logRieszPoleKernel {s : ℂ} (hs : 1 < s.re) :
    HasMellin sm_logRieszPoleKernel s (1 / ((s - 1) * s ^ 3)) := by
  have h1 := hasMellin_cpow_Ioc (-1 : ℂ) (s := s) (by simp; linarith)
  have h0 := hasMellin_one_Ioc (s := s) (by linarith)
  have hl1 := sm_hasMellin_log1Kernel (s := s) (by linarith)
  have hl2 := sm_hasMellin_logRieszKernel (s := s) (by linarith)
  have hsub1 := hasMellin_sub h1.1 h0.1
  rw [h1.2, h0.2] at hsub1
  have hsub2 := hasMellin_sub hsub1.1 hl1.1
  rw [hsub1.2, hl1.2] at hsub2
  have hsub3 := hasMellin_sub hsub2.1 hl2.1
  rw [hsub2.2, hl2.2] at hsub3
  have heq : (fun t : ℝ =>
      (Ioc 0 1).indicator (fun t : ℝ => (t : ℂ) ^ (-1 : ℂ)) t -
      (Ioc 0 1).indicator (fun _ : ℝ => (1 : ℂ)) t -
      sm_log1Kernel t - sm_logRieszKernel t) = sm_logRieszPoleKernel := by
    ext t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · simp only [sm_log1Kernel, sm_logRieszKernel, sm_logRieszPoleKernel,
        Set.indicator_of_mem ht, Complex.cpow_neg_one]
      push_cast; ring
    · simp [sm_log1Kernel, sm_logRieszKernel, sm_logRieszPoleKernel, ht]
  rw [heq] at hsub3
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs; norm_num at hs
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hval : 1 / (s + -1) - 1 / s - 1 / s ^ 2 - 1 / s ^ 3 = 1 / ((s - 1) * s ^ 3) := by
    rw [← sub_eq_add_neg]
    field_simp [hs0, hs1]
    ring
  rwa [hval] at hsub3

lemma sm_logRieszPoleKernel_continuousAt {x : ℝ} (hx : 0 < x) :
    ContinuousAt sm_logRieszPoleKernel x := by
  have he : sm_logRieszPoleKernel =ᶠ[𝓝 x]
      (fun t : ℝ => (((min t 1)⁻¹ - 1 + Real.log (min t 1) -
        (Real.log (min t 1)) ^ 2 / 2 : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    by_cases ht1 : t ≤ 1
    · rw [sm_logRieszPoleKernel, Set.indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, ht1⟩),
        min_eq_left ht1]
    · have ht1' : 1 < t := not_le.mp ht1
      rw [sm_logRieszPoleKernel,
        Set.indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun h => ht1 h.2),
        min_eq_right ht1'.le]
      simp
  have hmin : ContinuousAt (fun t : ℝ => min t (1 : ℝ)) x :=
    continuousAt_id.min continuousAt_const
  have hpos : (0 : ℝ) < min x 1 := lt_min hx zero_lt_one
  have hinv : ContinuousAt (fun t : ℝ => (min t (1 : ℝ))⁻¹) x := hmin.inv₀ hpos.ne'
  have hlog : ContinuousAt (fun t : ℝ => Real.log (min t 1)) x :=
    (Real.continuousAt_log hpos.ne').comp (f := fun t : ℝ => min t 1) hmin
  have hcont : ContinuousAt
      (fun t : ℝ => (((min t 1)⁻¹ - 1 + Real.log (min t 1) -
        (Real.log (min t 1)) ^ 2 / 2 : ℝ) : ℂ)) x :=
    Complex.continuous_ofReal.continuousAt.comp
      (f := fun t : ℝ => (min t 1)⁻¹ - 1 + Real.log (min t 1) - (Real.log (min t 1)) ^ 2 / 2)
      (((hinv.sub continuousAt_const).add hlog).sub ((hlog.pow 2).div_const 2))
  exact hcont.congr he.symm

lemma sm_logRieszPole_verticalIntegrable {σ : ℝ} (hσ : 1 < σ) :
    VerticalIntegrable (fun s : ℂ => 1 / ((s - 1) * s ^ 3)) σ := by
  have hne : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * Complex.I - 1) *
      ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 3 ≠ 0 := by
    intro t
    apply mul_ne_zero
    · intro h; have := congrArg Complex.re h; simp at this; linarith
    · refine pow_ne_zero 3 ?_
      intro h; have := congrArg Complex.re h; simp at this; linarith
  have hc : Continuous (fun t : ℝ => (1 : ℂ) / (((σ : ℂ) + (t : ℂ) * Complex.I - 1) *
      ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 3)) := by
    fun_prop (disch := assumption)
  have hbase := (sm_cube_inv_verticalIntegrable (by linarith : 0 < σ)).norm
  refine (hbase.const_mul (1 / (σ - 1))).mono' hc.aestronglyMeasurable ?_
  filter_upwards [] with t
  have hl : σ - 1 ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I - 1‖ := by
    simpa using Complex.re_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I - 1)
  have hh : 1 / ‖(σ : ℂ) + (t : ℂ) * Complex.I - 1‖ ≤ 1 / (σ - 1) :=
    one_div_le_one_div_of_le (by linarith) hl
  calc ‖1 / (((σ : ℂ) + (t : ℂ) * Complex.I - 1) * ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 3)‖
      = (1 / ‖(σ : ℂ) + (t : ℂ) * Complex.I - 1‖) *
          ‖1 / ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 3‖ := by
        rw [norm_div, norm_one, norm_mul, norm_div, norm_one]; ring
    _ ≤ (1 / (σ - 1)) * ‖1 / ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 3‖ :=
        mul_le_mul_of_nonneg_right hh (norm_nonneg _)

/-- Mellin inversion of the `k = 2` pole term `1 / ((s - 1) * s^3)`. -/
lemma sm_logRieszPoleKernel_mellinInv {σ y : ℝ} (hσ : 1 < σ) (hy : 0 < y) :
    mellinInv σ (fun s : ℂ => 1 / ((s - 1) * s ^ 3)) y = sm_logRieszPoleKernel y := by
  have hm : ∀ t : ℝ, mellin sm_logRieszPoleKernel ((σ : ℂ) + (t : ℂ) * Complex.I) =
      1 / (((σ : ℂ) + (t : ℂ) * Complex.I - 1) * ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 3) :=
    fun t => (sm_hasMellin_logRieszPoleKernel (by simpa using hσ)).2
  have hF : VerticalIntegrable (mellin sm_logRieszPoleKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact sm_logRieszPole_verticalIntegrable hσ
  rw [← mellinInv_mellin_eq σ sm_logRieszPoleKernel hy
      (sm_hasMellin_logRieszPoleKernel (by simpa using hσ)).1 hF
      (sm_logRieszPoleKernel_continuousAt hy)]
  simp only [mellinInv, hm]

/-- Explicit value of `sm_logRieszPoleKernel (1 / X)` for `X ≥ 1`:
`X - 1 - log X - (log X)^2 / 2`. -/
lemma sm_logRieszPoleKernel_inv {X : ℝ} (hX : 1 ≤ X) :
    sm_logRieszPoleKernel (1 / X) =
      ((X - 1 - Real.log X - (Real.log X) ^ 2 / 2 : ℝ) : ℂ) := by
  have hX0 : 0 < X := by linarith
  have hy0 : 0 < 1 / X := one_div_pos.mpr hX0
  have hy1 : 1 / X ≤ 1 := (div_le_one hX0).mpr hX
  rw [sm_logRieszPoleKernel, Set.indicator_of_mem (show (1 / X) ∈ Ioc (0 : ℝ) 1 from ⟨hy0, hy1⟩)]
  congr 1
  rw [one_div, inv_inv, Real.log_inv, neg_sq]
  ring

/-- Re-export `OAI.LargePrimeGaps.logRiesz` (`(-f'/f) / (s * (s + 1))`). -/
noncomputable def sm_logRiesz (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  OAI.LargePrimeGaps.logRiesz f s

/-- Re-export `k = 1` Riesz sum `∑_{1 ≤ n ≤ x} a_n * (1 - n / x)`. -/
noncomputable def sm_riesz1Sum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  OAI.LargePrimeGaps.rieszSum a x

/-- `k = 1` Riesz Mellin inversion wrapper from `OAI.LargePrimeGaps`. -/
lemma sm_riesz1_mellinInv {σ x : ℝ} (hσ : 1 ≤ σ) (hx : 0 < x)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ : ℂ)) :
    mellinInv σ (fun s => LSeries a s / (s * (s + 1))) (1 / x) = sm_riesz1Sum a x :=
  OAI.LargePrimeGaps.rieszSum_mellinInv hσ hx a ha

/-- `k = 1` pole Riesz Mellin inversion wrapper from `OAI.LargePrimeGaps`. -/
lemma sm_poleRiesz1_mellinInv {σ x : ℝ} (hσ : 1 < σ) (hx : 1 ≤ x) :
    mellinInv σ (fun s : ℂ => 1 / ((s - 1) * s * (s + 1))) (1 / x) =
      ((x / 2 - 1 + 1 / (2 * x) : ℝ) : ℂ) := by
  rw [OAI.LargePrimeGaps.poleRiesz_mellinInv hσ (one_div_pos.mpr (by linarith)),
    OAI.LargePrimeGaps.poleRieszKernel_inv hx]

/-- Local Cauchy bound on `iteratedDeriv n (sm_logRiesz f)` from `OAI.LargePrimeGaps`. -/
lemma sm_logRiesz_iteratedDeriv_bound {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ}
    (n : ℕ) (hr : 0 < r) (hr1 : r ≤ 1 / 4) (hm : 0 < m) (hM : 0 ≤ M) (hz : 1 ≤ z.re)
    (hf : ∀ w ∈ Metric.closedBall z r, AnalyticAt ℂ f w)
    (hb : ∀ w ∈ Metric.closedBall z r, ‖deriv f w‖ ≤ M)
    (hl : m ≤ ‖f z‖) (hMr : M * r ≤ m / 2) :
    ‖iteratedDeriv n (sm_logRiesz f) z‖ ≤
      (n.factorial : ℝ) * ((32 * M / m) / (|z.im| + 2) ^ 2) / r ^ n :=
  OAI.LargePrimeGaps.logRiesz_iteratedDeriv_bound n hr hr1 hm hM hz hf hb hl hMr

/-- General vertical-line Mellin decay via Fourier integration by parts: if `F` is analytic on
the vertical line `Re(s) = σ` and every derivative `iteratedDeriv k F (σ + I * t)` satisfies a
decay bound `M_k * (|t| + 2)^(-(3/2))`, then `‖mellinInv σ F (1 / X)‖` decays like
`(Real.log X)^(-n)` for any `n : ℕ`. -/
lemma sm_mellinInv_vertical_decay {F : ℂ → ℂ} {σ X : ℝ} (hX : 1 < X) (n : ℕ)
    (hA : ∀ t : ℝ, AnalyticAt ℂ F ((σ : ℂ) + Complex.I * (t : ℂ)))
    (M : ℕ → ℝ) (hM : ∀ k, 0 ≤ M k)
    (hbd : ∀ k (t : ℝ),
      ‖iteratedDeriv k F ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ M k * (|t| + 2) ^ (-(3 / 2 : ℝ))) :
    ‖mellinInv σ F (1 / X)‖ ≤
      ((2 * Real.pi) ^ n * M n * (∫ t : ℝ, OAI.LargePrimeGaps.decayMajorant t)) *
        X ^ σ / (Real.log X) ^ n := by
  have hX0 : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos hX
  let g : ℝ → ℂ := fun t => F ((σ : ℂ) + (2 * Real.pi * Complex.I) * (t : ℂ))
  have hAg : ∀ t : ℝ, AnalyticAt ℂ F ((σ : ℂ) + (2 * Real.pi * Complex.I) * (t : ℂ)) := by
    intro t
    have heq : (σ : ℂ) + (2 * Real.pi * Complex.I) * (t : ℂ) =
        (σ : ℂ) + Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) := by push_cast; ring
    rw [heq]
    exact hA (2 * Real.pi * t)
  have hg_smooth : ContDiff ℝ ⊤ g := OAI.LargePrimeGaps.vertical_contDiff hAg
  have hg_deriv : ∀ k (t : ℝ),
      ‖iteratedDeriv k g t‖ ≤ ((2 * Real.pi) ^ k * M k) * OAI.LargePrimeGaps.decayMajorant t := by
    intro k t
    have hd := congrFun (OAI.LargePrimeGaps.vertical_iteratedDeriv hAg k) t
    dsimp [g] at hd ⊢
    rw [hd, norm_mul, norm_pow]
    have h2pi : ‖(2 : ℂ) * Real.pi * Complex.I‖ = 2 * Real.pi := by
      simp [abs_of_pos Real.pi_pos]
    rw [h2pi]
    have heq : (σ : ℂ) + (2 * Real.pi * Complex.I) * (t : ℂ) =
        (σ : ℂ) + Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) := by push_cast; ring
    rw [heq]
    have ht : (|2 * Real.pi * t| + 2) ^ (-(3 / 2 : ℝ)) ≤ OAI.LargePrimeGaps.decayMajorant t := by
      dsimp [OAI.LargePrimeGaps.decayMajorant]
      apply Real.rpow_le_rpow_of_nonpos (by positivity)
      · rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
        norm_num
        nlinarith [abs_nonneg t, Real.pi_gt_three]
      · norm_num
    calc (2 * Real.pi) ^ k * ‖iteratedDeriv k F ((σ : ℂ) + Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))‖
        ≤ (2 * Real.pi) ^ k * (M k * (|2 * Real.pi * t| + 2) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hbd k (2 * Real.pi * t)) (by positivity)
      _ ≤ (2 * Real.pi) ^ k * (M k * OAI.LargePrimeGaps.decayMajorant t) := by
          have := hM k; gcongr
      _ = ((2 * Real.pi) ^ k * M k) * OAI.LargePrimeGaps.decayMajorant t := by ring
  have hg_int : ∀ k : ℕ, Integrable (iteratedDeriv k g) := fun k =>
    OAI.LargePrimeGaps.integrable_of_decay_bound
      (hg_smooth.continuous_iteratedDeriv k (by simp)) (hg_deriv k)
  have hnorm_int : ∫ t : ℝ, ‖iteratedDeriv n g t‖ ≤
      ((2 * Real.pi) ^ n * M n) * (∫ t : ℝ, OAI.LargePrimeGaps.decayMajorant t) :=
    OAI.LargePrimeGaps.integral_norm_le_of_decay_bound
      (hg_smooth.continuous_iteratedDeriv n (by simp)) (hg_deriv n)
  have hf := OAI.LargePrimeGaps.fourierInv_decay hg_smooth hg_int n hnorm_int
    (u := Real.log X) (by rwa [abs_of_pos hlog])
  rw [mellinInv_eq_fourierInv σ F (one_div_pos.mpr hX0), norm_smul,
    Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hX0)]
  have he : -(Real.log (1 / X)) = Real.log X := by simp
  rw [he]
  have hfun : (fun t : ℝ => F ((σ : ℂ) + 2 * Real.pi * (t : ℂ) * Complex.I)) = g := by
    ext t; dsimp [g]; congr 1; ring
  change (1 / X) ^ (-σ) * ‖𝓕⁻ (fun t : ℝ => F ((σ : ℂ) + 2 * Real.pi * (t : ℂ) * Complex.I))
    (Real.log X)‖ ≤ _
  rw [hfun, one_div, Real.inv_rpow hX0.le, ← Real.rpow_neg hX0.le, neg_neg]
  calc X ^ σ * ‖𝓕⁻ g (Real.log X)‖
      ≤ X ^ σ * (((2 * Real.pi) ^ n * M n *
          (∫ t : ℝ, OAI.LargePrimeGaps.decayMajorant t)) / |Real.log X| ^ n) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
    _ = ((2 * Real.pi) ^ n * M n * (∫ t : ℝ, OAI.LargePrimeGaps.decayMajorant t)) *
          X ^ σ / (Real.log X) ^ n := by
        rw [abs_of_pos hlog]; ring

end Cyc5Mitsui

import Mathlib
import Conjectures.Goldbach.FixedEvenBesselWindowNegativeMultipleMargin.BesselWindow

/-!
# Exact Bessel Connection Formula (`BesselIdentity`)

Establishes DLMF 10.27.4 from first principles: for all `ν > 0` and `z > 0`,
`KFun ν z = ((Real.pi / Real.sinh (Real.pi * ν) * (IMinus ν z).im : ℝ) : ℂ)`,
where `KFun ν (Real.exp (-B)) = 2 * π * gWin B (2 * ν)` and
`IMinus ν z = exp (-i ν log (z / 2)) * ∑' k, (z / 2)^(2k) / (k! * Γ(k + 1 - i ν))`.
-/

noncomputable section

namespace FixedEvenBesselMargin

open MeasureTheory Filter Topology Real Complex
open scoped BigOperators

def KFun (ν z : ℝ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * ∫ u : ℝ, (Real.exp (-z * Real.cosh u) : ℂ) *
    Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)

def besselCoeff (ν : ℝ) (k : ℕ) : ℂ :=
  1 / ((k.factorial : ℂ) * Complex.Gamma ((k : ℂ) + 1 - (ν : ℂ) * Complex.I))

def SMinus (ν z : ℝ) : ℂ :=
  ∑' k : ℕ, besselCoeff ν k * (((z / 2) ^ (2 * k) : ℝ) : ℂ)

def SMinusDeriv (ν z : ℝ) : ℂ :=
  ∑' k : ℕ, besselCoeff ν k * ((k : ℂ) * (((z / 2) ^ (2 * k - 1) : ℝ) : ℂ))

def SMinusDeriv2 (ν z : ℝ) : ℂ :=
  ∑' k : ℕ, besselCoeff ν k *
    (((k * (2 * k - 1) : ℕ) : ℂ) / 2 * (((z / 2) ^ (2 * k - 2) : ℝ) : ℂ))

def IMinus (ν z : ℝ) : ℂ :=
  Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) * SMinus ν z

def IPlus (ν z : ℝ) : ℂ := star (IMinus ν z)

/-! ### Basic integrability and relation to `gWin` -/

lemma abs_half_le_cosh (u : ℝ) : |u| / 2 ≤ Real.cosh u := by
  have h := abs_le_cosh_two (u / 2)
  rw [show 2 * (u / 2) = u by ring, abs_div, show |(2 : ℝ)| = 2 by norm_num] at h
  exact h

lemma integrable_exp_neg_cosh_mul_pow {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Integrable (fun u : ℝ => Real.cosh u ^ m * Real.exp (-c * Real.cosh u)) := by
  have hbound : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → t ^ m * Real.exp (-(c / 2) * t) ≤ C := by
    have htend : Tendsto (fun t : ℝ => t ^ m * Real.exp (-(c / 2) * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => s ^ m * Real.exp (-s)) atTop (𝓝 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using
          Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
      have h2 : Tendsto (fun t : ℝ => (c / 2 * t) ^ m * Real.exp (-(c / 2 * t))) atTop (𝓝 0) :=
        h1.comp (Tendsto.const_mul_atTop (by positivity) tendsto_id)
      have h3 := h2.const_mul ((c / 2) ^ m)⁻¹
      rw [mul_zero] at h3
      refine h3.congr fun t => ?_
      have hne : (c / 2) ^ m ≠ 0 := pow_ne_zero m (by positivity)
      rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul, neg_mul]
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend 1 zero_lt_one)
    have hcont : ContinuousOn (fun t : ℝ => t ^ m * Real.exp (-(c / 2) * t)) (Set.Icc 0 (max 0 M)) :=
      (by fun_prop : Continuous (fun t : ℝ => t ^ m * Real.exp (-(c / 2) * t))).continuousOn
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max (max B 1) 1, by positivity, fun t ht => ?_⟩
    rcases le_or_gt t (max 0 M) with hle | hgt
    · have h1 := hB t ⟨ht, hle⟩
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht m) (Real.exp_pos _).le)] at h1
      exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
    · have h1 := hM t (le_trans (le_max_right 0 M) hgt.le)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg ht m) (Real.exp_pos _).le)] at h1
      exact h1.le.trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨C, hC, hbd⟩ := hbound
  refine ((integrable_exp_neg_mul_abs (show 0 < c / 4 by positivity)).const_mul C).mono' ?_ ?_
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards with u
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Real.cosh_pos u).le m) (Real.exp_pos _).le)]
    have hsplit : Real.exp (-c * Real.cosh u) =
        Real.exp (-(c / 2) * Real.cosh u) * Real.exp (-(c / 2) * Real.cosh u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    have h1 := hbd (Real.cosh u) (Real.cosh_pos u).le
    have h2 : Real.exp (-(c / 2) * Real.cosh u) ≤ Real.exp (-(c / 4) * |u|) := by
      apply Real.exp_le_exp.mpr
      nlinarith [abs_half_le_cosh u]
    exact mul_le_mul h1 h2 (Real.exp_pos _).le hC.le

lemma integrable_KFun_integrand (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    Integrable (fun u : ℝ => (Real.exp (-z * Real.cosh u) : ℂ) *
      Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)) := by
  have hint := integrable_exp_neg_cosh_mul_pow hz 0
  refine hint.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with u
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, pow_zero, one_mul]
  have h1 : ‖Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    have : -((ν * u : ℝ) : ℂ) * Complex.I = ((-(ν * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [h1, mul_one]

lemma KFun_im_eq_zero (ν : ℝ) {z : ℝ} (hz : 0 < z) : (KFun ν z).im = 0 := by
  unfold KFun
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have him : (∫ u : ℝ, (Real.exp (-z * Real.cosh u) : ℂ) *
      Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)).im =
      ∫ u : ℝ, -Real.exp (-z * Real.cosh u) * Real.sin (ν * u) := by
    have him0 : (∫ u : ℝ, (Real.exp (-z * Real.cosh u) : ℂ) *
        Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)).im =
        ∫ u : ℝ, ((Real.exp (-z * Real.cosh u) : ℂ) *
          Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)).im :=
      (Complex.imCLM.integral_comp_comm (integrable_KFun_integrand ν hz)).symm
    rw [him0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hce : -((ν * u : ℝ) : ℂ) * Complex.I = ((-(ν * u) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hce, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring
  rw [him]
  have hodd : (∫ u : ℝ, -Real.exp (-z * Real.cosh u) * Real.sin (ν * u)) =
      -(∫ u : ℝ, -Real.exp (-z * Real.cosh u) * Real.sin (ν * u)) := by
    rw [← integral_neg]
    rw [← integral_neg_eq_self (fun u : ℝ => -Real.exp (-z * Real.cosh u) * Real.sin (ν * u))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [Real.cosh_neg, mul_neg, Real.sin_neg]; ring
  linarith

lemma KFun_conj (ν : ℝ) {z : ℝ} (hz : 0 < z) : star (KFun ν z) = KFun ν z := by
  apply Complex.ext
  · simp
  · simp [KFun_im_eq_zero ν hz]

lemma KFun_eq_gWin (B ν : ℝ) :
    KFun ν (Real.exp (-B)) = ((2 * Real.pi * gWin B (2 * ν) : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    unfold gWin
    rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
    unfold KFun
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hsub := MeasureTheory.Measure.integral_comp_mul_left
      (fun u : ℝ => (Real.exp (-Real.exp (-B) * Real.cosh u) : ℂ) *
        Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)) (2 : ℝ)
    have habs2 : |(2 : ℝ)⁻¹| = (2 : ℝ)⁻¹ := abs_of_pos (by positivity)
    simp only [habs2, real_smul] at hsub
    have hrew : (∫ t : ℝ, (Real.exp (-Real.exp (-B) * Real.cosh (2 * t)) : ℂ) *
        Complex.exp (-((t * (2 * ν) : ℝ) : ℂ) * Complex.I)) =
        (((2 : ℝ)⁻¹ : ℝ) : ℂ) * ∫ u : ℝ, (Real.exp (-Real.exp (-B) * Real.cosh u) : ℂ) *
          Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I) := by
      rw [← hsub]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      rw [show t * (2 * ν) = ν * (2 * t) by ring]
    rw [hrew, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  · rw [Complex.ofReal_im, KFun_im_eq_zero ν (Real.exp_pos (-B))]

/-! ### Gamma identities and coefficient bounds for `SMinus` -/

lemma Gamma_shift_ne_zero {ν : ℝ} (k : ℕ) :
    Complex.Gamma ((k : ℂ) + 1 - (ν : ℂ) * Complex.I) ≠ 0 := by
  apply Complex.Gamma_ne_zero_of_re_pos
  simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re,
    Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
    mul_zero, zero_mul, sub_zero]
  positivity

lemma norm_Gamma_one_sub_I_sq {ν : ℝ} (hν : 0 < ν) :
    ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖ ^ 2 = Real.pi * ν / Real.sinh (Real.pi * ν) := by
  have hne : (ν : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hν.ne') Complex.I_ne_zero
  have hadd : Complex.Gamma (1 + (ν : ℂ) * Complex.I) =
      ((ν : ℂ) * Complex.I) * Complex.Gamma ((ν : ℂ) * Complex.I) := by
    rw [add_comm, Complex.Gamma_add_one _ hne]
  have hconj : starRingEnd ℂ (Complex.Gamma (1 - (ν : ℂ) * Complex.I)) =
      Complex.Gamma (1 + (ν : ℂ) * Complex.I) := by
    rw [← Complex.Gamma_conj]
    congr 1
    simp [map_sub, Complex.conj_ofReal, Complex.conj_I]
  have hrefl := Complex.Gamma_mul_Gamma_one_sub ((ν : ℂ) * Complex.I)
  have hsin : Complex.sin ((Real.pi : ℂ) * ((ν : ℂ) * Complex.I)) =
      ((Real.sinh (Real.pi * ν) : ℝ) : ℂ) * Complex.I := by
    have : (Real.pi : ℂ) * ((ν : ℂ) * Complex.I) = ((Real.pi * ν : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.sin_mul_I, Complex.ofReal_sinh]
  have hprod : Complex.Gamma (1 - (ν : ℂ) * Complex.I) *
      starRingEnd ℂ (Complex.Gamma (1 - (ν : ℂ) * Complex.I)) =
      ((Real.pi * ν / Real.sinh (Real.pi * ν) : ℝ) : ℂ) := by
    rw [hconj, hadd]
    calc Complex.Gamma (1 - (ν : ℂ) * Complex.I) *
          (((ν : ℂ) * Complex.I) * Complex.Gamma ((ν : ℂ) * Complex.I))
        = ((ν : ℂ) * Complex.I) *
            (Complex.Gamma ((ν : ℂ) * Complex.I) * Complex.Gamma (1 - (ν : ℂ) * Complex.I)) := by ring
      _ = ((ν : ℂ) * Complex.I) * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * ((ν : ℂ) * Complex.I))) := by
            rw [hrefl]
      _ = ((ν : ℂ) * Complex.I) * ((Real.pi : ℂ) / (((Real.sinh (Real.pi * ν) : ℝ) : ℂ) * Complex.I)) := by
            rw [hsin]
      _ = ((Real.pi * ν / Real.sinh (Real.pi * ν) : ℝ) : ℂ) := by
            have hsh : ((Real.sinh (Real.pi * ν) : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr (by positivity)).ne'
            push_cast
            field_simp [Complex.I_ne_zero, hsh]
  have hnorm : (‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖ ^ 2 : ℂ) =
      ((Real.pi * ν / Real.sinh (Real.pi * ν) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hprod]
  exact_mod_cast hnorm

lemma Gamma_shift_eq_prod (ν : ℝ) (k : ℕ) :
    Complex.Gamma ((k : ℂ) + 1 - (ν : ℂ) * Complex.I) =
      (∏ j ∈ Finset.range k, ((j : ℂ) + 1 - (ν : ℂ) * Complex.I)) *
        Complex.Gamma (1 - (ν : ℂ) * Complex.I) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hne : (k : ℂ) + 1 - (ν : ℂ) * Complex.I ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
        mul_zero, zero_mul, sub_zero, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hstep : ((k + 1 : ℕ) : ℂ) + 1 - (ν : ℂ) * Complex.I =
        ((k : ℂ) + 1 - (ν : ℂ) * Complex.I) + 1 := by push_cast; ring
    rw [hstep, Complex.Gamma_add_one _ hne, ih, Finset.prod_range_succ]
    ring

lemma besselCoeff_norm_le_one (ν : ℝ) (k : ℕ) :
    ‖besselCoeff ν k‖ ≤ 1 / ((k.factorial : ℝ) * ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖) := by
  unfold besselCoeff
  rw [norm_div, norm_one, norm_mul, Complex.norm_natCast, Gamma_shift_eq_prod, norm_mul, norm_prod]
  have hprod_ge1 : (1 : ℝ) ≤ ∏ j ∈ Finset.range k, ‖(j : ℂ) + 1 - (ν : ℂ) * Complex.I‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ]
      have hre : ((k : ℂ) + 1 - (ν : ℂ) * Complex.I).re = (k : ℝ) + 1 := by simp
      have hterm : (1 : ℝ) ≤ ‖(k : ℂ) + 1 - (ν : ℂ) * Complex.I‖ := by
        calc (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          _ = |((k : ℂ) + 1 - (ν : ℂ) * Complex.I).re| := by rw [hre, abs_of_pos (by positivity)]
          _ ≤ ‖(k : ℂ) + 1 - (ν : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
      nlinarith
  have hGpos : 0 < ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr (by simpa using Gamma_shift_ne_zero (ν := ν) 0)
  have hfpos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
  nlinarith [mul_pos hfpos hGpos]

lemma besselCoeff_norm_le_pow {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    ‖besselCoeff ν k‖ ≤ 1 / ((k.factorial : ℝ) * ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖ * ν ^ k) := by
  unfold besselCoeff
  rw [norm_div, norm_one, norm_mul, Complex.norm_natCast, Gamma_shift_eq_prod, norm_mul, norm_prod]
  have hprod_ge : ν ^ k ≤ ∏ j ∈ Finset.range k, ‖(j : ℂ) + 1 - (ν : ℂ) * Complex.I‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Finset.prod_range_succ]
      have him : ((k : ℂ) + 1 - (ν : ℂ) * Complex.I).im = -ν := by simp
      have hterm : ν ≤ ‖(k : ℂ) + 1 - (ν : ℂ) * Complex.I‖ := by
        calc ν = |((k : ℂ) + 1 - (ν : ℂ) * Complex.I).im| := by rw [him, abs_neg, abs_of_pos hν]
          _ ≤ ‖(k : ℂ) + 1 - (ν : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
      exact mul_le_mul ih hterm hν.le (le_trans (pow_nonneg hν.le k) ih)
  have hprod_pos : 0 < ∏ j ∈ Finset.range k, ‖(j : ℂ) + 1 - (ν : ℂ) * Complex.I‖ :=
    lt_of_lt_of_le (pow_pos hν k) hprod_ge
  have hGpos : 0 < ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr (by simpa using Gamma_shift_ne_zero (ν := ν) 0)
  have hfpos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
  have h1 : (k.factorial : ℝ) * (ν ^ k * ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖) ≤
      (k.factorial : ℝ) * ((∏ j ∈ Finset.range k, ‖(j : ℂ) + 1 - (ν : ℂ) * Complex.I‖) *
        ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖) := by gcongr
  linarith

lemma besselCoeff_recurrence (ν : ℝ) (m : ℕ) :
    4 * ((m + 1 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) - (ν : ℂ) * Complex.I) * besselCoeff ν (m + 1) =
      4 * besselCoeff ν m := by
  unfold besselCoeff
  have hne : (m : ℂ) + 1 - (ν : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, zero_mul, sub_zero, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hstep : ((m + 1 : ℕ) : ℂ) + 1 - (ν : ℂ) * Complex.I =
      ((m : ℂ) + 1 - (ν : ℂ) * Complex.I) + 1 := by push_cast; ring
  have hfac : ((m + 1).factorial : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hmf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hG : Complex.Gamma ((m : ℂ) + 1 - (ν : ℂ) * Complex.I) ≠ 0 := Gamma_shift_ne_zero m
  rw [hstep, Complex.Gamma_add_one _ hne, hfac]
  have hsub : (((m + 1 : ℕ) : ℂ) - (ν : ℂ) * Complex.I) = ((m : ℂ) + 1 - (ν : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hsub]
  field_simp [hm1, hmf, hne, hG]

/-! ### Derivatives and Bessel ODE for `SMinus`, `IMinus`, `IPlus` -/

lemma summable_SMinus_terms (ν z : ℝ) :
    Summable (fun k : ℕ => besselCoeff ν k * (((z / 2) ^ (2 * k) : ℝ) : ℂ)) := by
  set C0 : ℝ := 1 / ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖
  have hbase : Summable (fun k : ℕ => C0 * (((z / 2) ^ 2) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ((z / 2) ^ 2)).mul_left C0
  refine Summable.of_norm_bounded hbase fun k => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow,
    show |z / 2| ^ (2 * k) = ((z / 2) ^ 2) ^ k by rw [pow_mul, sq_abs]]
  calc ‖besselCoeff ν k‖ * ((z / 2) ^ 2) ^ k
      ≤ (1 / ((k.factorial : ℝ) * ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖)) * ((z / 2) ^ 2) ^ k :=
        mul_le_mul_of_nonneg_right (besselCoeff_norm_le_one ν k) (by positivity)
    _ = C0 * (((z / 2) ^ 2) ^ k / (k.factorial : ℝ)) := by dsimp [C0]; ring

lemma summable_SMinus_tail_bound {ν z : ℝ} (hν : 0 < ν) (hz : 0 ≤ z) :
    ‖SMinus ν z - besselCoeff ν 0‖ ≤
      (1 / ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖) * (Real.exp (z ^ 2 / (4 * ν)) - 1) := by
  have hs := summable_SMinus_terms ν z
  have hsplit := hs.tsum_eq_zero_add
  have h0 : besselCoeff ν 0 * (((z / 2) ^ (2 * 0) : ℝ) : ℂ) = besselCoeff ν 0 := by simp
  have hdiff : SMinus ν z - besselCoeff ν 0 =
      ∑' m : ℕ, besselCoeff ν (m + 1) * (((z / 2) ^ (2 * (m + 1)) : ℝ) : ℂ) := by
    unfold SMinus
    rw [hsplit, h0, add_sub_cancel_left]
  rw [hdiff]
  set C0 : ℝ := 1 / ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖
  have hexp_sum : Summable (fun m : ℕ => (z ^ 2 / (4 * ν)) ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (z ^ 2 / (4 * ν)))
  have hexp_eq : (∑' m : ℕ, (z ^ 2 / (4 * ν)) ^ (m + 1) / ((m + 1).factorial : ℝ)) =
      Real.exp (z ^ 2 / (4 * ν)) - 1 := by
    have hfull : Real.exp (z ^ 2 / (4 * ν)) =
        ∑' n : ℕ, (z ^ 2 / (4 * ν)) ^ n / (n.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hsp := (Real.summable_pow_div_factorial (z ^ 2 / (4 * ν))).tsum_eq_zero_add
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsp
    linarith
  calc ‖∑' m : ℕ, besselCoeff ν (m + 1) * (((z / 2) ^ (2 * (m + 1)) : ℝ) : ℂ)‖
      ≤ ∑' m : ℕ, ‖besselCoeff ν (m + 1) * (((z / 2) ^ (2 * (m + 1)) : ℝ) : ℂ)‖ :=
        norm_tsum_le_tsum_norm (((summable_nat_add_iff 1).mpr hs).norm)
    _ ≤ ∑' m : ℕ, C0 * ((z ^ 2 / (4 * ν)) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
        apply Summable.tsum_le_tsum _ (((summable_nat_add_iff 1).mpr hs).norm) (hexp_sum.mul_left C0)
        intro m
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by positivity) _)]
        have hb := besselCoeff_norm_le_pow hν (m + 1)
        calc ‖besselCoeff ν (m + 1)‖ * (z / 2) ^ (2 * (m + 1))
            ≤ (1 / (((m + 1).factorial : ℝ) * ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖ * ν ^ (m + 1))) *
                (z / 2) ^ (2 * (m + 1)) :=
              mul_le_mul_of_nonneg_right hb (pow_nonneg (by positivity) _)
          _ = C0 * ((z ^ 2 / (4 * ν)) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
              rw [pow_mul, show (z / 2) ^ 2 = z ^ 2 / 4 by ring, div_pow, div_pow, mul_pow]
              dsimp [C0]; ring
    _ = C0 * (Real.exp (z ^ 2 / (4 * ν)) - 1) := by rw [tsum_mul_left, hexp_eq]

private lemma hasDerivAt_SMinus_term (ν : ℝ) (k : ℕ) (z : ℝ) :
    HasDerivAt (fun x : ℝ => besselCoeff ν k * (((x / 2) ^ (2 * k) : ℝ) : ℂ))
      (besselCoeff ν k * ((k : ℂ) * (((z / 2) ^ (2 * k - 1) : ℝ) : ℂ))) z := by
  have hreal : HasDerivAt (fun x : ℝ => (x / 2) ^ (2 * k)) ((k : ℝ) * (z / 2) ^ (2 * k - 1)) z := by
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) z := (hasDerivAt_id z).div_const 2
    have h2 := h1.pow (2 * k)
    convert h2 using 1
    push_cast; ring
  have hcomp : HasDerivAt (fun x : ℝ => (((x / 2) ^ (2 * k) : ℝ) : ℂ))
      (((k : ℝ) * (z / 2) ^ (2 * k - 1) : ℝ) : ℂ) z := hreal.ofReal_comp
  simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using hcomp.const_mul (besselCoeff ν k)

private lemma hasDerivAt_SMinusDeriv_term (ν : ℝ) (k : ℕ) (z : ℝ) :
    HasDerivAt (fun x : ℝ => besselCoeff ν k * ((k : ℂ) * (((x / 2) ^ (2 * k - 1) : ℝ) : ℂ)))
      (besselCoeff ν k * (((k * (2 * k - 1) : ℕ) : ℂ) / 2 * (((z / 2) ^ (2 * k - 2) : ℝ) : ℂ))) z := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div]
    exact hasDerivAt_const z 0
  | succ m =>
    have hreal : HasDerivAt (fun x : ℝ => (x / 2) ^ (2 * (m + 1) - 1))
        (((2 * (m + 1) - 1 : ℕ) : ℝ) / 2 * (z / 2) ^ (2 * (m + 1) - 2)) z := by
      have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) z := (hasDerivAt_id z).div_const 2
      have h2 := h1.pow (2 * (m + 1) - 1)
      have heq : 2 * (m + 1) - 1 - 1 = 2 * (m + 1) - 2 := by omega
      rw [heq] at h2
      convert h2 using 1
      ring
    have hcomp : HasDerivAt (fun x : ℝ => (((x / 2) ^ (2 * (m + 1) - 1) : ℝ) : ℂ))
        ((((2 * (m + 1) - 1 : ℕ) : ℝ) / 2 * (z / 2) ^ (2 * (m + 1) - 2) : ℝ) : ℂ) z :=
      hreal.ofReal_comp
    have hmul := (hcomp.const_mul ((m + 1 : ℕ) : ℂ)).const_mul (besselCoeff ν (m + 1))
    convert hmul using 1
    push_cast; ring

lemma SMinus_hasDerivAt (ν z : ℝ) : HasDerivAt (SMinus ν) (SMinusDeriv ν z) z := by
  set R : ℝ := |z| + 1
  have hR : 0 < R := by positivity
  have hz_mem : z ∈ Set.Ioo (-R) R := by
    rw [Set.mem_Ioo]; constructor <;> linarith [neg_abs_le z, le_abs_self z]
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := by rw [Set.mem_Ioo]; constructor <;> linarith
  set C0 : ℝ := 1 / ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖
  let u : ℕ → ℝ := fun k => C0 * (k : ℝ) * (R / 2) ^ (2 * k - 1) / (k.factorial : ℝ)
  have hu : Summable u := by
    have h1 : Summable (fun m : ℕ => (C0 * (R / 2)) * (((R / 2) ^ 2) ^ m / (m.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial ((R / 2) ^ 2)).mul_left (C0 * (R / 2))
    rw [← summable_nat_add_iff 1]
    refine h1.congr fun m => ?_
    dsimp only [u]
    rw [Nat.factorial_succ,
      show (R / 2) ^ (2 * (m + 1) - 1) = ((R / 2) ^ 2) ^ m * (R / 2) by
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, pow_succ, pow_mul]]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hm1]
  have hd := hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-R) R)
    (g := fun k x => besselCoeff ν k * (((x / 2) ^ (2 * k) : ℝ) : ℂ))
    (g' := fun k x => besselCoeff ν k * ((k : ℂ) * (((x / 2) ^ (2 * k - 1) : ℝ) : ℂ)))
    hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => hasDerivAt_SMinus_term ν k y) ?_ h0_mem (summable_SMinus_terms ν 0) hz_mem
  · exact hd
  · intro k y hy
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_pow]
    have hyR : |y / 2| ≤ R / 2 := by
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) two_pos.le
    calc ‖besselCoeff ν k‖ * ((k : ℝ) * |y / 2| ^ (2 * k - 1))
        ≤ (1 / ((k.factorial : ℝ) * ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖)) *
            ((k : ℝ) * (R / 2) ^ (2 * k - 1)) := by
          apply mul_le_mul (besselCoeff_norm_le_one ν k)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hyR _) (Nat.cast_nonneg k))
            (by positivity) (by positivity)
      _ = u k := by dsimp [u, C0]; ring

lemma SMinusDeriv_hasDerivAt (ν z : ℝ) : HasDerivAt (SMinusDeriv ν) (SMinusDeriv2 ν z) z := by
  set R : ℝ := |z| + 1
  have hR : 0 < R := by positivity
  have hz_mem : z ∈ Set.Ioo (-R) R := by
    rw [Set.mem_Ioo]; constructor <;> linarith [neg_abs_le z, le_abs_self z]
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := by rw [Set.mem_Ioo]; constructor <;> linarith
  set C0 : ℝ := 1 / ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖
  let u : ℕ → ℝ := fun k => C0 * ((k * (2 * k - 1) : ℕ) : ℝ) / 2 * (R / 2) ^ (2 * k - 2) / (k.factorial : ℝ)
  have hu : Summable u := by
    -- Split off k = 0 and k = 1, and for k = m + 2 compare against (R/2)^2 / m!
    rw [← summable_nat_add_iff 2]
    have h1 : Summable (fun m : ℕ =>
        (C0 * 4 * (R / 2) ^ 2) * (((R / 2) ^ 2) ^ m / (m.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial ((R / 2) ^ 2)).mul_left (C0 * 4 * (R / 2) ^ 2)
    have hu_nn : ∀ m : ℕ, 0 ≤ u (m + 2) := fun m => by dsimp [u, C0]; positivity
    refine Summable.of_nonneg_of_le hu_nn (fun m => ?_) h1
    dsimp only [u]
    have hpow : (R / 2) ^ (2 * (m + 2) - 2) = (R / 2) ^ 2 * ((R / 2) ^ 2) ^ m := by
      rw [show 2 * (m + 2) - 2 = 2 + 2 * m by omega, pow_add, pow_mul]
    rw [hpow]
    have hfac : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [hfac]
    have hratio : (((m + 2) * (2 * (m + 2) - 1) : ℕ) : ℝ) / 2 ≤
        4 * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
      have h1' : (2 * (m + 2) - 1 : ℕ) = 2 * m + 3 := by omega
      rw [Nat.cast_mul, h1']
      push_cast; nlinarith
    have hfpos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hm12 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ (mul_pos hm12 hfpos)]
    have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
    have hRpow : 0 ≤ (R / 2) ^ 2 * ((R / 2) ^ 2) ^ m := by positivity
    calc C0 * (((m + 2) * (2 * (m + 2) - 1) : ℕ) : ℝ) / 2 * ((R / 2) ^ 2 * ((R / 2) ^ 2) ^ m)
        = C0 * ((((m + 2) * (2 * (m + 2) - 1) : ℕ) : ℝ) / 2) * ((R / 2) ^ 2 * ((R / 2) ^ 2) ^ m) := by ring
      _ ≤ C0 * (4 * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))) * ((R / 2) ^ 2 * ((R / 2) ^ 2) ^ m) := by
          gcongr
      _ = C0 * 4 * (R / 2) ^ 2 * (((R / 2) ^ 2) ^ m / (m.factorial : ℝ)) *
            (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) := by
          field_simp [hfpos.ne']
  have hsum0 : Summable (fun k : ℕ => besselCoeff ν k * ((k : ℂ) * (((0 / 2 : ℝ) ^ (2 * k - 1) : ℝ) : ℂ))) := by
    have hzero : ∀ k : ℕ, besselCoeff ν k * ((k : ℂ) * (((0 / 2 : ℝ) ^ (2 * k - 1) : ℝ) : ℂ)) = 0 := by
      intro k
      cases k with
      | zero => simp
      | succ m =>
        rw [zero_div, zero_pow (by omega : 2 * (m + 1) - 1 ≠ 0)]; simp
    simp_rw [hzero]
    exact summable_zero
  have hd := hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-R) R)
    (g := fun k x => besselCoeff ν k * ((k : ℂ) * (((x / 2) ^ (2 * k - 1) : ℝ) : ℂ)))
    (g' := fun k x => besselCoeff ν k *
      (((k * (2 * k - 1) : ℕ) : ℂ) / 2 * (((x / 2) ^ (2 * k - 2) : ℝ) : ℂ)))
    hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => hasDerivAt_SMinusDeriv_term ν k y) ?_ h0_mem hsum0 hz_mem
  · exact hd
  · intro k y hy
    rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_pow]
    have hyR : |y / 2| ≤ R / 2 := by
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) two_pos.le
    calc ‖besselCoeff ν k‖ * ((((k * (2 * k - 1) : ℕ) : ℝ) / 2) * |y / 2| ^ (2 * k - 2))
        ≤ (1 / ((k.factorial : ℝ) * ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖)) *
            ((((k * (2 * k - 1) : ℕ) : ℝ) / 2) * (R / 2) ^ (2 * k - 2)) := by
          apply mul_le_mul (besselCoeff_norm_le_one ν k)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hyR _) (by positivity))
            (by positivity) (by positivity)
      _ = u k := by dsimp [u, C0]; ring

lemma SMinus_ode (ν z : ℝ) :
    ((z ^ 2 : ℝ) : ℂ) * SMinusDeriv2 ν z +
      (1 - 2 * (ν : ℂ) * Complex.I) * (z : ℂ) * SMinusDeriv ν z =
      ((z ^ 2 : ℝ) : ℂ) * SMinus ν z := by
  have hs0 := summable_SMinus_terms ν z
  have hs1 : Summable (fun k : ℕ => besselCoeff ν k * ((k : ℂ) * (((z / 2) ^ (2 * k - 1) : ℝ) : ℂ))) := by
    set R : ℝ := |z| + 1
    have hR : 0 < R := by positivity
    set C0 : ℝ := 1 / ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖
    let u : ℕ → ℝ := fun k => C0 * (k : ℝ) * (R / 2) ^ (2 * k - 1) / (k.factorial : ℝ)
    have hu : Summable u := by
      have h1 : Summable (fun m : ℕ => (C0 * (R / 2)) * (((R / 2) ^ 2) ^ m / (m.factorial : ℝ))) :=
        (Real.summable_pow_div_factorial ((R / 2) ^ 2)).mul_left (C0 * (R / 2))
      rw [← summable_nat_add_iff 1]
      refine h1.congr fun m => ?_
      dsimp only [u]
      rw [Nat.factorial_succ,
        show (R / 2) ^ (2 * (m + 1) - 1) = ((R / 2) ^ 2) ^ m * (R / 2) by
          rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, pow_succ, pow_mul]]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hm1]
    refine Summable.of_norm_bounded hu fun k => ?_
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_pow]
    have hyR : |z / 2| ≤ R / 2 := by
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      exact div_le_div_of_nonneg_right (by linarith) two_pos.le
    calc ‖besselCoeff ν k‖ * ((k : ℝ) * |z / 2| ^ (2 * k - 1))
        ≤ (1 / ((k.factorial : ℝ) * ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖)) *
            ((k : ℝ) * (R / 2) ^ (2 * k - 1)) :=
          mul_le_mul (besselCoeff_norm_le_one ν k)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hyR _) (Nat.cast_nonneg k))
            (by positivity) (by positivity)
      _ = u k := by dsimp [u, C0]; ring
  have hs2 : Summable (fun k : ℕ => besselCoeff ν k *
      (((k * (2 * k - 1) : ℕ) : ℂ) / 2 * (((z / 2) ^ (2 * k - 2) : ℝ) : ℂ))) := by
    set R : ℝ := |z| + 1
    have hR : 0 < R := by positivity
    set C0 : ℝ := 1 / ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖
    let u : ℕ → ℝ := fun k => C0 * ((k * (2 * k - 1) : ℕ) : ℝ) / 2 * (R / 2) ^ (2 * k - 2) / (k.factorial : ℝ)
    have hu : Summable u := by
      rw [← summable_nat_add_iff 2]
      have h1 : Summable (fun m : ℕ =>
          (C0 * 4 * (R / 2) ^ 2) * (((R / 2) ^ 2) ^ m / (m.factorial : ℝ))) :=
        (Real.summable_pow_div_factorial ((R / 2) ^ 2)).mul_left (C0 * 4 * (R / 2) ^ 2)
      refine Summable.of_nonneg_of_le (fun m => by dsimp [u, C0]; positivity) (fun m => ?_) h1
      dsimp only [u]
      have hpow : (R / 2) ^ (2 * (m + 2) - 2) = (R / 2) ^ 2 * ((R / 2) ^ 2) ^ m := by
        rw [show 2 * (m + 2) - 2 = 2 + 2 * m by omega, pow_add, pow_mul]
      rw [hpow]
      have hfac : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      rw [hfac]
      have hratio : (((m + 2) * (2 * (m + 2) - 1) : ℕ) : ℝ) / 2 ≤
          4 * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
        have h1' : (2 * (m + 2) - 1 : ℕ) = 2 * m + 3 := by omega
        rw [Nat.cast_mul, h1']; push_cast; nlinarith
      have hfpos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      have hm12 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ (mul_pos hm12 hfpos)]
      have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
      have hRpow : 0 ≤ (R / 2) ^ 2 * ((R / 2) ^ 2) ^ m := by positivity
      calc C0 * (((m + 2) * (2 * (m + 2) - 1) : ℕ) : ℝ) / 2 * ((R / 2) ^ 2 * ((R / 2) ^ 2) ^ m)
          = C0 * ((((m + 2) * (2 * (m + 2) - 1) : ℕ) : ℝ) / 2) * ((R / 2) ^ 2 * ((R / 2) ^ 2) ^ m) := by ring
        _ ≤ C0 * (4 * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))) * ((R / 2) ^ 2 * ((R / 2) ^ 2) ^ m) := by gcongr
        _ = C0 * 4 * (R / 2) ^ 2 * (((R / 2) ^ 2) ^ m / (m.factorial : ℝ)) *
              (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) := by field_simp [hfpos.ne']
    refine Summable.of_norm_bounded hu fun k => ?_
    rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_pow]
    have hyR : |z / 2| ≤ R / 2 := by
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      exact div_le_div_of_nonneg_right (by linarith) two_pos.le
    calc ‖besselCoeff ν k‖ * ((((k * (2 * k - 1) : ℕ) : ℝ) / 2) * |z / 2| ^ (2 * k - 2))
        ≤ (1 / ((k.factorial : ℝ) * ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖)) *
            ((((k * (2 * k - 1) : ℕ) : ℝ) / 2) * (R / 2) ^ (2 * k - 2)) :=
          mul_le_mul (besselCoeff_norm_le_one ν k)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hyR _) (by positivity))
            (by positivity) (by positivity)
      _ = u k := by dsimp [u, C0]; ring
  unfold SMinusDeriv2 SMinusDeriv SMinus
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add (hs2.mul_left _) (hs1.mul_left _)]
  have hcomb := (hs2.mul_left ((z ^ 2 : ℝ) : ℂ)).add (hs1.mul_left ((1 - 2 * (ν : ℂ) * Complex.I) * (z : ℂ)))
  rw [hcomb.tsum_eq_zero_add]
  have h0 : ((z ^ 2 : ℝ) : ℂ) * (besselCoeff ν 0 * (((0 * (2 * 0 - 1) : ℕ) : ℂ) / 2 *
        (((z / 2) ^ (2 * 0 - 2) : ℝ) : ℂ))) +
      (1 - 2 * (ν : ℂ) * Complex.I) * (z : ℂ) *
        (besselCoeff ν 0 * (((0 : ℕ) : ℂ) * (((z / 2) ^ (2 * 0 - 1) : ℝ) : ℂ))) = 0 := by simp
  rw [h0, zero_add]
  refine tsum_congr fun m => ?_
  have hp1 : (z : ℂ) * (((z / 2) ^ (2 * (m + 1) - 1) : ℝ) : ℂ) =
      2 * (((z / 2) ^ (2 * (m + 1)) : ℝ) : ℂ) := by
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      pow_succ]
    push_cast; ring
  have hp2 : ((z ^ 2 : ℝ) : ℂ) * (((z / 2) ^ (2 * (m + 1) - 2) : ℝ) : ℂ) =
      4 * (((z / 2) ^ (2 * (m + 1)) : ℝ) : ℂ) := by
    rw [show 2 * (m + 1) - 2 = 2 * m by omega, show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
    push_cast; ring
  have hp3 : (((z / 2) ^ (2 * (m + 1)) : ℝ) : ℂ) =
      (((z / 2) ^ 2 : ℝ) : ℂ) * (((z / 2) ^ (2 * m) : ℝ) : ℂ) := by
    rw [show 2 * (m + 1) = 2 + 2 * m by omega, pow_add]; push_cast; ring
  have hnat : ((2 * (m + 1) - 1 : ℕ) : ℂ) = 2 * ((m + 1 : ℕ) : ℂ) - 1 := by
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; push_cast; ring
  have hrec := besselCoeff_recurrence ν m
  calc ((z ^ 2 : ℝ) : ℂ) * (besselCoeff ν (m + 1) *
          ((((m + 1) * (2 * (m + 1) - 1) : ℕ) : ℂ) / 2 * (((z / 2) ^ (2 * (m + 1) - 2) : ℝ) : ℂ))) +
        (1 - 2 * (ν : ℂ) * Complex.I) * (z : ℂ) *
          (besselCoeff ν (m + 1) * (((m + 1 : ℕ) : ℂ) * (((z / 2) ^ (2 * (m + 1) - 1) : ℝ) : ℂ)))
      = besselCoeff ν (m + 1) * ((((m + 1) * (2 * (m + 1) - 1) : ℕ) : ℂ) / 2) *
          (((z ^ 2 : ℝ) : ℂ) * (((z / 2) ^ (2 * (m + 1) - 2) : ℝ) : ℂ)) +
        (1 - 2 * (ν : ℂ) * Complex.I) * besselCoeff ν (m + 1) * ((m + 1 : ℕ) : ℂ) *
          ((z : ℂ) * (((z / 2) ^ (2 * (m + 1) - 1) : ℝ) : ℂ)) := by ring
    _ = besselCoeff ν (m + 1) * ((((m + 1) * (2 * (m + 1) - 1) : ℕ) : ℂ) / 2) *
          (4 * (((z / 2) ^ (2 * (m + 1)) : ℝ) : ℂ)) +
        (1 - 2 * (ν : ℂ) * Complex.I) * besselCoeff ν (m + 1) * ((m + 1 : ℕ) : ℂ) *
          (2 * (((z / 2) ^ (2 * (m + 1)) : ℝ) : ℂ)) := by rw [hp1, hp2]
    _ = (4 * ((m + 1 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) - (ν : ℂ) * Complex.I) * besselCoeff ν (m + 1)) *
          (((z / 2) ^ (2 * (m + 1)) : ℝ) : ℂ) := by
        rw [Nat.cast_mul, hnat]; ring
    _ = (4 * besselCoeff ν m) * ((((z / 2) ^ 2 : ℝ) : ℂ) * (((z / 2) ^ (2 * m) : ℝ) : ℂ)) := by
        rw [hrec, hp3]
    _ = ((z ^ 2 : ℝ) : ℂ) * (besselCoeff ν m * (((z / 2) ^ (2 * m) : ℝ) : ℂ)) := by
        push_cast; ring

/-- General Bessel ODE predicate on `(0, ∞)`. -/
def SatisfiesBesselODE (ν : ℝ) (F : ℝ → ℂ) : Prop :=
  ∀ z : ℝ, 0 < z →
    DifferentiableAt ℝ F z ∧ DifferentiableAt ℝ (deriv F) z ∧
    ((z ^ 2 : ℝ) : ℂ) * deriv (deriv F) z + (z : ℂ) * deriv F z -
      (((z ^ 2 - ν ^ 2 : ℝ) : ℂ)) * F z = 0

lemma IMinus_hasDerivAt (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (IMinus ν)
      (Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) *
        (SMinusDeriv ν z - (ν : ℂ) * Complex.I / (z : ℂ) * SMinus ν z)) z := by
  have hz2 : z / 2 ≠ 0 := by positivity
  have hlog : HasDerivAt (fun x : ℝ => Real.log (x / 2)) (1 / z) z := by
    have hdiv : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) z := by
      simpa using (hasDerivAt_id z).div_const (2 : ℝ)
    have h1 := hdiv.log hz2
    convert h1 using 1; field_simp
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (x / 2) : ℂ)))
      (Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) *
        (-(ν : ℂ) * Complex.I * ((1 / z : ℝ) : ℂ))) z := by
    have h1 : HasDerivAt (fun x : ℝ => -(ν : ℂ) * Complex.I * (Real.log (x / 2) : ℂ))
        (-(ν : ℂ) * Complex.I * ((1 / z : ℝ) : ℂ)) z :=
      hlog.ofReal_comp.const_mul (-(ν : ℂ) * Complex.I)
    simpa [mul_comm] using h1.cexp
  have hmul : HasDerivAt (fun x : ℝ => Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (x / 2) : ℂ)) * SMinus ν x)
      (Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) *
          (-(ν : ℂ) * Complex.I * ((1 / z : ℝ) : ℂ)) * SMinus ν z +
        Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) * SMinusDeriv ν z) z :=
    hexp.mul (SMinus_hasDerivAt ν z)
  change HasDerivAt (fun x : ℝ => Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (x / 2) : ℂ)) * SMinus ν x) _ z
  convert hmul using 1
  simp only [Complex.ofReal_div, Complex.ofReal_one]
  ring

lemma IMinus_ode (ν : ℝ) : SatisfiesBesselODE ν (IMinus ν) := by
  intro z hz
  have hd1 := IMinus_hasDerivAt ν hz
  have hz_ne : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have hderiv_eq : ∀ᶠ x in 𝓝 z, deriv (IMinus ν) x =
      Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (x / 2) : ℂ)) *
        (SMinusDeriv ν x - (ν : ℂ) * Complex.I / (x : ℂ) * SMinus ν x) := by
    filter_upwards [eventually_gt_nhds hz] with x hx
    exact (IMinus_hasDerivAt ν hx).deriv
  have hlog : HasDerivAt (fun x : ℝ => Real.log (x / 2)) (1 / z) z := by
    have hdiv : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) z := by
      simpa using (hasDerivAt_id z).div_const (2 : ℝ)
    have h1 := hdiv.log (by positivity : z / 2 ≠ 0)
    convert h1 using 1; field_simp
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (x / 2) : ℂ)))
      (Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) *
        (-(ν : ℂ) * Complex.I / (z : ℂ))) z := by
    have h1 : HasDerivAt (fun x : ℝ => -(ν : ℂ) * Complex.I * (Real.log (x / 2) : ℂ))
        (-(ν : ℂ) * Complex.I * ((1 / z : ℝ) : ℂ)) z :=
      hlog.ofReal_comp.const_mul (-(ν : ℂ) * Complex.I)
    convert h1.cexp using 1
    simp only [Complex.ofReal_div, Complex.ofReal_one]; ring
  have hinv : HasDerivAt (fun x : ℝ => (ν : ℂ) * Complex.I / (x : ℂ))
      (-((ν : ℂ) * Complex.I) / (z : ℂ) ^ 2) z := by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 z := (hasDerivAt_id z).ofReal_comp
    have h2 : HasDerivAt (fun x : ℝ => ((x : ℂ))⁻¹) (-1 / (z : ℂ) ^ 2) z := h1.inv hz_ne
    have h3 : HasDerivAt (fun x : ℝ => (ν : ℂ) * Complex.I * ((x : ℂ))⁻¹)
        ((ν : ℂ) * Complex.I * (-1 / (z : ℂ) ^ 2)) z := h2.const_mul ((ν : ℂ) * Complex.I)
    convert h3 using 1
    · funext x; rw [div_eq_mul_inv]
    · ring
  have hinner : HasDerivAt
      (fun x : ℝ => SMinusDeriv ν x - (ν : ℂ) * Complex.I / (x : ℂ) * SMinus ν x)
      (SMinusDeriv2 ν z - (-((ν : ℂ) * Complex.I) / (z : ℂ) ^ 2 * SMinus ν z +
        (ν : ℂ) * Complex.I / (z : ℂ) * SMinusDeriv ν z)) z :=
    (SMinusDeriv_hasDerivAt ν z).sub (hinv.mul (SMinus_hasDerivAt ν z))
  have hd2_aux := hexp.mul hinner
  have hd2 : HasDerivAt (deriv (IMinus ν))
      (Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) *
          (-(ν : ℂ) * Complex.I / (z : ℂ)) *
          (SMinusDeriv ν z - (ν : ℂ) * Complex.I / (z : ℂ) * SMinus ν z) +
        Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) *
          (SMinusDeriv2 ν z - (-((ν : ℂ) * Complex.I) / (z : ℂ) ^ 2 * SMinus ν z +
            (ν : ℂ) * Complex.I / (z : ℂ) * SMinusDeriv ν z))) z :=
    hd2_aux.congr_of_eventuallyEq hderiv_eq
  refine ⟨hd1.differentiableAt, hd2.differentiableAt, ?_⟩
  rw [hd2.deriv, hd1.deriv]
  unfold IMinus
  have hode := SMinus_ode ν z
  have hstep :
      ((z ^ 2 : ℝ) : ℂ) * (Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) *
          (-(ν : ℂ) * Complex.I / (z : ℂ)) *
          (SMinusDeriv ν z - (ν : ℂ) * Complex.I / (z : ℂ) * SMinus ν z) +
        Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) *
          (SMinusDeriv2 ν z - (-((ν : ℂ) * Complex.I) / (z : ℂ) ^ 2 * SMinus ν z +
            (ν : ℂ) * Complex.I / (z : ℂ) * SMinusDeriv ν z))) +
      (z : ℂ) * (Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) *
        (SMinusDeriv ν z - (ν : ℂ) * Complex.I / (z : ℂ) * SMinus ν z)) -
      (((z ^ 2 - ν ^ 2 : ℝ) : ℂ)) *
        (Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) * SMinus ν z) =
      Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) *
        (((z ^ 2 : ℝ) : ℂ) * SMinusDeriv2 ν z +
          (1 - 2 * (ν : ℂ) * Complex.I) * (z : ℂ) * SMinusDeriv ν z -
          ((z ^ 2 : ℝ) : ℂ) * SMinus ν z) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_pow]
    field_simp [hz_ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hstep, hode, sub_self, mul_zero]

lemma hasDerivAt_star_real {F : ℝ → ℂ} {F' : ℂ} {z : ℝ} (h : HasDerivAt F F' z) :
    HasDerivAt (fun x : ℝ => star (F x)) (star F') z := by
  exact Complex.conjCLE.hasFDerivAt.comp_hasDerivAt z h

lemma IPlus_ode (ν : ℝ) : SatisfiesBesselODE ν (IPlus ν) := by
  intro z hz
  obtain ⟨hd1, hd2, hode⟩ := IMinus_ode ν z hz
  have h1 : HasDerivAt (IPlus ν) (star (deriv (IMinus ν) z)) z :=
    hasDerivAt_star_real hd1.hasDerivAt
  have heq : ∀ᶠ x in 𝓝 z, deriv (IPlus ν) x = star (deriv (IMinus ν) x) := by
    filter_upwards [eventually_gt_nhds hz] with x hx
    exact (hasDerivAt_star_real (IMinus_ode ν x hx).1.hasDerivAt).deriv
  have h2 : HasDerivAt (deriv (IPlus ν)) (star (deriv (deriv (IMinus ν)) z)) z :=
    (hasDerivAt_star_real hd2.hasDerivAt).congr_of_eventuallyEq heq
  refine ⟨h1.differentiableAt, h2.differentiableAt, ?_⟩
  rw [h2.deriv, h1.deriv]
  have hconj := congrArg (star : ℂ → ℂ) hode
  simp only [map_zero, map_sub, map_add, map_mul, Complex.star_def, Complex.conj_ofReal] at hconj
  simpa only [IPlus, Complex.star_def] using hconj

/-! ### Bessel ODE for `KFun` -/

lemma KFun_derivs (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (KFun ν)
      (((1 / 2 : ℝ) : ℂ) * ∫ u : ℝ, (-(Real.cosh u : ℝ) * Real.exp (-z * Real.cosh u) : ℂ) *
        Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)) z ∧
    HasDerivAt (deriv (KFun ν))
      (((1 / 2 : ℝ) : ℂ) * ∫ u : ℝ, (((Real.cosh u) ^ 2 * Real.exp (-z * Real.cosh u) : ℝ) : ℂ) *
        Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)) z := by
  have hderiv1 : ∀ z0 : ℝ, 0 < z0 →
      HasDerivAt (KFun ν)
        (((1 / 2 : ℝ) : ℂ) * ∫ u : ℝ, (-(Real.cosh u : ℝ) * Real.exp (-z0 * Real.cosh u) : ℂ) *
          Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)) z0 := by
    intro z0 hz0
    let s : Set ℝ := Set.Ioo (z0 / 2) (2 * z0)
    have hs : s ∈ 𝓝 z0 := Ioo_mem_nhds (by linarith) (by linarith)
    let F : ℝ → ℝ → ℂ := fun x u =>
      (Real.exp (-x * Real.cosh u) : ℂ) * Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)
    let F' : ℝ → ℝ → ℂ := fun x u =>
      (-(Real.cosh u : ℝ) * Real.exp (-x * Real.cosh u) : ℂ) *
        Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)
    have hint_bound : Integrable (fun u : ℝ => Real.cosh u ^ 1 * Real.exp (-(z0 / 2) * Real.cosh u)) :=
      integrable_exp_neg_cosh_mul_pow (by positivity) 1
    have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := fun u : ℝ => Real.cosh u ^ 1 * Real.exp (-(z0 / 2) * Real.cosh u)) hs
      (Filter.Eventually.of_forall fun x => Continuous.aestronglyMeasurable (by dsimp [F]; fun_prop))
      (integrable_KFun_integrand ν hz0)
      (Continuous.aestronglyMeasurable (by dsimp [F']; fun_prop))
      (Filter.Eventually.of_forall fun u x hx => by
        dsimp only [F']
        rw [norm_mul, show ‖Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)‖ = 1 by
          have : -((ν * u : ℝ) : ℂ) * Complex.I = ((-(ν * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I], mul_one, pow_one,
          norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.cosh_pos u).le, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [hx.1, Real.cosh_pos u])) (Real.cosh_pos u).le)
      hint_bound
      (Filter.Eventually.of_forall fun u x _ => by
        have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t * Real.cosh u))
            (-(Real.cosh u) * Real.exp (-x * Real.cosh u)) x := by
          have hlin : HasDerivAt (fun t : ℝ => -t * Real.cosh u) (-Real.cosh u) x := by
            simpa using ((hasDerivAt_id x).neg).mul_const (Real.cosh u)
          simpa [mul_comm] using hlin.exp
        have h2 : HasDerivAt (fun t : ℝ => (Real.exp (-t * Real.cosh u) : ℂ))
            ((-(Real.cosh u) * Real.exp (-x * Real.cosh u) : ℝ) : ℂ) x := h1.ofReal_comp
        simpa [F, F', Complex.ofReal_mul, Complex.ofReal_neg] using
          h2.mul_const (Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)))
    exact hparam.2.const_mul ((1 / 2 : ℝ) : ℂ)
  refine ⟨hderiv1 z hz, ?_⟩
  have heq : ∀ᶠ x in 𝓝 z, deriv (KFun ν) x =
      ((1 / 2 : ℝ) : ℂ) * ∫ u : ℝ, (-(Real.cosh u : ℝ) * Real.exp (-x * Real.cosh u) : ℂ) *
        Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I) := by
    filter_upwards [eventually_gt_nhds hz] with x hx
    exact (hderiv1 x hx).deriv
  let s : Set ℝ := Set.Ioo (z / 2) (2 * z)
  have hs : s ∈ 𝓝 z := Ioo_mem_nhds (by linarith) (by linarith)
  let G : ℝ → ℝ → ℂ := fun x u =>
    (-(Real.cosh u : ℝ) * Real.exp (-x * Real.cosh u) : ℂ) *
      Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)
  let G' : ℝ → ℝ → ℂ := fun x u =>
    (((Real.cosh u) ^ 2 * Real.exp (-x * Real.cosh u) : ℝ) : ℂ) *
      Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)
  have hG_int : Integrable (G z) := by
    refine (integrable_exp_neg_cosh_mul_pow hz 1).mono'
      (Continuous.aestronglyMeasurable (by dsimp [G]; fun_prop)) ?_
    filter_upwards with u
    dsimp only [G]
    rw [norm_mul, show ‖Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)‖ = 1 by
      have : -((ν * u : ℝ) : ℂ) * Complex.I = ((-(ν * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I], mul_one, pow_one, norm_mul, norm_neg,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos u).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hparam2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G')
    (bound := fun u : ℝ => Real.cosh u ^ 2 * Real.exp (-(z / 2) * Real.cosh u)) hs
    (Filter.Eventually.of_forall fun x => Continuous.aestronglyMeasurable (by dsimp [G]; fun_prop))
    hG_int
    (Continuous.aestronglyMeasurable (by dsimp [G']; fun_prop))
    (Filter.Eventually.of_forall fun u x hx => by
      dsimp only [G']
      rw [norm_mul, show ‖Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)‖ = 1 by
        have : -((ν * u : ℝ) : ℂ) * Complex.I = ((-(ν * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I], mul_one, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [hx.1, Real.cosh_pos u])) (sq_nonneg _))
    (integrable_exp_neg_cosh_mul_pow (by positivity) 2)
    (Filter.Eventually.of_forall fun u x _ => by
      have h1 : HasDerivAt (fun t : ℝ => -(Real.cosh u) * Real.exp (-t * Real.cosh u))
          ((Real.cosh u) ^ 2 * Real.exp (-x * Real.cosh u)) x := by
        have hlin : HasDerivAt (fun t : ℝ => -t * Real.cosh u) (-Real.cosh u) x := by
          simpa using ((hasDerivAt_id x).neg).mul_const (Real.cosh u)
        have hex := hlin.exp.const_mul (-Real.cosh u)
        convert hex using 1; ring
      have h2 := h1.ofReal_comp.mul_const (Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I))
      simpa [G, G', Complex.ofReal_mul, Complex.ofReal_neg] using h2)
  exact (hparam2.2.const_mul ((1 / 2 : ℝ) : ℂ)).congr_of_eventuallyEq heq

lemma KFun_ode (ν : ℝ) : SatisfiesBesselODE ν (KFun ν) := by
  intro z hz
  obtain ⟨hd1, hd2⟩ := KFun_derivs ν hz
  refine ⟨hd1.differentiableAt, hd2.differentiableAt, ?_⟩
  rw [hd2.deriv, hd1.deriv]
  unfold KFun
  -- Combine into one integral over ℝ of ((z^2 * sinh^2 u - z * cosh u + ν^2) * exp(-z cosh u)) * exp(-iνu)
  let I0 : ℝ → ℂ := fun u => (Real.exp (-z * Real.cosh u) : ℂ) * Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)
  let I1 : ℝ → ℂ := fun u => (-(Real.cosh u : ℝ) * Real.exp (-z * Real.cosh u) : ℂ) *
    Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)
  let I2 : ℝ → ℂ := fun u => (((Real.cosh u) ^ 2 * Real.exp (-z * Real.cosh u) : ℝ) : ℂ) *
    Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)
  have hI0 : Integrable I0 := integrable_KFun_integrand ν hz
  have hI1 : Integrable I1 := by
    refine (integrable_exp_neg_cosh_mul_pow hz 1).mono'
      (Continuous.aestronglyMeasurable (by dsimp [I1]; fun_prop)) ?_
    filter_upwards with u
    dsimp only [I1]
    rw [norm_mul, show ‖Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)‖ = 1 by
      have : -((ν * u : ℝ) : ℂ) * Complex.I = ((-(ν * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I], mul_one, pow_one, norm_mul, norm_neg,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos u).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hI2 : Integrable I2 := by
    refine (integrable_exp_neg_cosh_mul_pow hz 2).mono'
      (Continuous.aestronglyMeasurable (by dsimp [I2]; fun_prop)) ?_
    filter_upwards with u
    dsimp only [I2]
    rw [norm_mul, show ‖Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)‖ = 1 by
      have : -((ν * u : ℝ) : ℂ) * Complex.I = ((-(ν * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I], mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  let J : ℝ → ℂ := fun u =>
    ((z ^ 2 : ℝ) : ℂ) * I2 u + (z : ℂ) * I1 u - (((z ^ 2 - ν ^ 2 : ℝ) : ℂ)) * I0 u
  have hJ_int : Integrable J := ((hI2.const_mul _).add (hI1.const_mul _)).sub (hI0.const_mul _)
  have hJ_eq : ((z ^ 2 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * ∫ u : ℝ, I2 u) +
      (z : ℂ) * (((1 / 2 : ℝ) : ℂ) * ∫ u : ℝ, I1 u) -
      (((z ^ 2 - ν ^ 2 : ℝ) : ℂ)) * (((1 / 2 : ℝ) : ℂ) * ∫ u : ℝ, I0 u) =
      ((1 / 2 : ℝ) : ℂ) * ∫ u : ℝ, J u := by
    have h1 : (∫ u : ℝ, J u) =
        ((z ^ 2 : ℝ) : ℂ) * (∫ u : ℝ, I2 u) + (z : ℂ) * (∫ u : ℝ, I1 u) -
        (((z ^ 2 - ν ^ 2 : ℝ) : ℂ)) * (∫ u : ℝ, I0 u) := by
      have ha : Integrable (fun u => ((z ^ 2 : ℝ) : ℂ) * I2 u) := hI2.const_mul _
      have hb : Integrable (fun u => (z : ℂ) * I1 u) := hI1.const_mul _
      have hc : Integrable (fun u => (((z ^ 2 - ν ^ 2 : ℝ) : ℂ)) * I0 u) := hI0.const_mul _
      have hab : Integrable (fun u => ((z ^ 2 : ℝ) : ℂ) * I2 u + (z : ℂ) * I1 u) := ha.add hb
      change (∫ u : ℝ, (((z ^ 2 : ℝ) : ℂ) * I2 u + (z : ℂ) * I1 u) -
        (((z ^ 2 - ν ^ 2 : ℝ) : ℂ)) * I0 u) = _
      rw [integral_sub hab hc, integral_add ha hb,
        integral_const_mul, integral_const_mul, integral_const_mul]
    rw [h1]; ring
  rw [hJ_eq]
  suffices hzero : (∫ u : ℝ, J u) = 0 by rw [hzero, mul_zero]
  -- Exact antiderivative: F(u) = (-z * sinh u + i * ν) * exp(-z * cosh u) * exp(-i * ν * u)
  let F : ℝ → ℂ := fun u =>
    ((-(z * Real.sinh u) : ℝ) + (ν : ℂ) * Complex.I) *
      (Real.exp (-z * Real.cosh u) : ℂ) * Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (J u) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => (-(z * Real.sinh t) : ℝ) + (ν : ℂ) * Complex.I)
        ((-(z * Real.cosh u) : ℝ) : ℂ) u := by
      have ha : HasDerivAt (fun t : ℝ => -(z * Real.sinh t)) (-(z * Real.cosh u)) u :=
        ((Real.hasDerivAt_sinh u).const_mul z).neg
      simpa using ha.ofReal_comp.add_const ((ν : ℂ) * Complex.I)
    have h2 : HasDerivAt (fun t : ℝ => (Real.exp (-z * Real.cosh t) : ℂ))
        ((-(z * Real.sinh u) * Real.exp (-z * Real.cosh u) : ℝ) : ℂ) u := by
      have ha : HasDerivAt (fun t : ℝ => -z * Real.cosh t) (-z * Real.sinh u) u :=
        (Real.hasDerivAt_cosh u).const_mul (-z)
      have hb : HasDerivAt (fun t : ℝ => Real.exp (-z * Real.cosh t))
          (-(z * Real.sinh u) * Real.exp (-z * Real.cosh u)) u := by
        simpa [neg_mul, mul_comm] using ha.exp
      exact hb.ofReal_comp
    have h3 : HasDerivAt (fun t : ℝ => Complex.exp (-((ν * t : ℝ) : ℂ) * Complex.I))
        ((-(ν : ℂ) * Complex.I) * Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)) u := by
      have ha : HasDerivAt (fun t : ℝ => -((ν * t : ℝ) : ℂ) * Complex.I) (-(ν : ℂ) * Complex.I) u := by
        have hlin : HasDerivAt (fun t : ℝ => ν * t) ν u := by
          simpa using (hasDerivAt_id u).const_mul ν
        simpa [mul_comm] using (hlin.ofReal_comp.neg).mul_const Complex.I
      simpa [mul_comm] using ha.cexp
    have h123 : HasDerivAt F
        (((-(z * Real.cosh u) : ℝ) * (Real.exp (-z * Real.cosh u) : ℂ) +
            ((-(z * Real.sinh u) : ℝ) + (ν : ℂ) * Complex.I) *
              ((-(z * Real.sinh u) * Real.exp (-z * Real.cosh u) : ℝ) : ℂ)) *
            Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I) +
          ((-(z * Real.sinh u) : ℝ) + (ν : ℂ) * Complex.I) * (Real.exp (-z * Real.cosh u) : ℂ) *
            ((-(ν : ℂ) * Complex.I) * Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I))) u :=
      (h1.mul h2).mul h3
    convert h123 using 1
    dsimp only [J, I0, I1, I2]
    have hcs : ((Real.cosh u : ℂ) ^ 2 - 1) = (Real.sinh u : ℂ) ^ 2 := by
      exact_mod_cast (show Real.cosh u ^ 2 - 1 = Real.sinh u ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq u])
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_neg,
      neg_mul]
    ring_nf
    rw [Complex.I_sq]
    linear_combination (Complex.exp (-((ν : ℂ) * (u : ℂ) * Complex.I)) *
      (Real.exp (-(z * Real.cosh u)) : ℂ) * (z : ℂ) ^ 2) * hcs
  have hF_lim (s : ℝ) (hs : |s| = 1) : Tendsto (fun R : ℝ => F (s * R)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ => (z * Real.cosh (s * R) + |ν|) *
        Real.exp (-z * Real.cosh (s * R))) ?_ ?_
    · filter_upwards with R
      dsimp only [F]
      rw [norm_mul, norm_mul, show ‖Complex.exp (-((ν * (s * R) : ℝ) : ℂ) * Complex.I)‖ = 1 by
        have : -((ν * (s * R) : ℝ) : ℂ) * Complex.I = ((-(ν * (s * R)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I], mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      calc ‖((-(z * Real.sinh (s * R)) : ℝ) : ℂ) + (ν : ℂ) * Complex.I‖
          ≤ ‖((-(z * Real.sinh (s * R)) : ℝ) : ℂ)‖ + ‖(ν : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = z * |Real.sinh (s * R)| + |ν| := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hz,
              norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        _ ≤ z * Real.cosh (s * R) + |ν| := by
            gcongr
            have hsq := Real.cosh_sq_sub_sinh_sq (s * R)
            have h1 : |Real.sinh (s * R)| ^ 2 ≤ (Real.cosh (s * R)) ^ 2 := by
              rw [sq_abs]; linarith
            exact (sq_le_sq₀ (abs_nonneg _) (Real.cosh_pos _).le).mp h1
    · have hcosh_top : Tendsto (fun R : ℝ => Real.cosh (s * R)) atTop atTop := by
        refine tendsto_atTop_mono (fun R => ?_) (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) tendsto_id)
        -- |s * R| / 2 ≤ cosh(s * R)
        have h1 := abs_half_le_cosh (s * R)
        rw [abs_mul, hs, one_mul] at h1
        calc (1 / 2 : ℝ) * R ≤ |R| / 2 := by linarith [le_abs_self R]
          _ ≤ Real.cosh (s * R) := h1
      have hterm1 : Tendsto (fun t : ℝ => z * t * Real.exp (-z * t)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
          simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        exact (h1.comp (Tendsto.const_mul_atTop hz tendsto_id)).congr fun t => by
          dsimp only [Function.comp_apply, id_eq]; rw [neg_mul]
      have hterm2 : Tendsto (fun t : ℝ => |ν| * Real.exp (-z * t)) atTop (𝓝 0) := by
        have h1 := Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith : -z < 0) tendsto_id)
        simpa using h1.const_mul |ν|
      have hsum := (hterm1.add hterm2).comp hcosh_top
      rw [add_zero] at hsum
      exact hsum.congr fun R => by dsimp only [Function.comp_apply]; ring
  have hint_lim := intervalIntegral_tendsto_integral hJ_int tendsto_neg_atTop_atBot tendsto_id
  have hftc (R : ℝ) : (∫ u : ℝ in (-R)..R, J u) = F R - F (-R) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF_deriv u)
      (hJ_int.intervalIntegrable)
  have hrhs_lim : Tendsto (fun R : ℝ => F R - F (-R)) atTop (𝓝 0) := by
    have h1 := hF_lim 1 (by norm_num)
    have h2 := hF_lim (-1) (by norm_num)
    simpa [one_mul, neg_one_mul, sub_zero] using h1.sub h2
  exact tendsto_nhds_unique hint_lim (hrhs_lim.congr fun R => (hftc R).symm)

/-! ### Wronskian constancy and linear combination identity -/

def wron (F G : ℝ → ℂ) (z : ℝ) : ℂ :=
  (z : ℂ) * (F z * deriv G z - deriv F z * G z)

lemma wron_const {ν : ℝ} {F G : ℝ → ℂ} (hF : SatisfiesBesselODE ν F) (hG : SatisfiesBesselODE ν G)
    {z1 z2 : ℝ} (hz1 : 0 < z1) (hz2 : 0 < z2) :
    wron F G z1 = wron F G z2 := by
  have hderiv : ∀ z ∈ Set.Ioi (0 : ℝ), HasDerivAt (wron F G) 0 z := by
    intro z hz
    obtain ⟨hF1, hF2, hFode⟩ := hF z hz
    obtain ⟨hG1, hG2, hGode⟩ := hG z hz
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 z := (hasDerivAt_id z).ofReal_comp
    have h2 : HasDerivAt (fun x : ℝ => F x * deriv G x - deriv F x * G x)
        ((deriv F z * deriv G z + F z * deriv (deriv G) z) -
          (deriv (deriv F) z * G z + deriv F z * deriv G z)) z :=
      (hF1.hasDerivAt.mul hG2.hasDerivAt).sub (hF2.hasDerivAt.mul hG1.hasDerivAt)
    have h3 : HasDerivAt (wron F G)
        (1 * (F z * deriv G z - deriv F z * G z) +
          (z : ℂ) * ((deriv F z * deriv G z + F z * deriv (deriv G) z) -
            (deriv (deriv F) z * G z + deriv F z * deriv G z))) z :=
      h1.mul h2
    convert h3 using 1
    have hz_ne : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
    apply mul_left_cancel₀ hz_ne
    simp only [Complex.ofReal_sub, Complex.ofReal_pow] at hFode hGode
    linear_combination (G z) * hFode - (F z) * hGode
  exact (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun z hz => (hderiv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => by
      have hd := (hderiv z hz).hasDerivWithinAt (s := Set.Ioi (0 : ℝ))
      rw [hasDerivWithinAt_iff_hasFDerivWithinAt] at hd
      rw [hd.fderivWithin (uniqueDiffOn_Ioi 0 z hz)]
      ext; simp)
    hz1 hz2

lemma wron_IMinus_IPlus {ν : ℝ} (hν : 0 < ν) {z : ℝ} (hz : 0 < z) :
    wron (IMinus ν) (IPlus ν) z =
      (2 * Complex.I * (Real.sinh (Real.pi * ν) : ℂ)) / (Real.pi : ℂ) := by
  -- Express wron (IMinus ν) (IPlus ν) x cleanly for every x > 0
  have hform : ∀ x : ℝ, 0 < x →
      wron (IMinus ν) (IPlus ν) x =
        SMinus ν x * ((x : ℂ) * star (SMinusDeriv ν x) + (ν : ℂ) * Complex.I * star (SMinus ν x)) -
        ((x : ℂ) * SMinusDeriv ν x - (ν : ℂ) * Complex.I * SMinus ν x) * star (SMinus ν x) := by
    intro x hx
    have h1 := IMinus_hasDerivAt ν hx
    have h2 := hasDerivAt_star_real h1
    unfold wron IPlus
    rw [h1.deriv, h2.deriv]
    unfold IMinus
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hstar_exp : star (Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (x / 2) : ℂ))) =
        Complex.exp ((ν : ℂ) * Complex.I * (Real.log (x / 2) : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1; simp [Complex.conj_ofReal, Complex.conj_I]
    have hexp_mul : Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (x / 2) : ℂ)) *
        Complex.exp ((ν : ℂ) * Complex.I * (Real.log (x / 2) : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -(ν : ℂ) * Complex.I * (Real.log (x / 2) : ℂ) +
        (ν : ℂ) * Complex.I * (Real.log (x / 2) : ℂ) = 0 by ring, Complex.exp_zero]
    simp only [star_mul', star_sub, star_div₀, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, hstar_exp]
    have hstep :
        (x : ℂ) * (Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (x / 2) : ℂ)) * SMinus ν x *
            (Complex.exp ((ν : ℂ) * Complex.I * (Real.log (x / 2) : ℂ)) *
              (starRingEnd ℂ (SMinusDeriv ν x) - (ν : ℂ) * -Complex.I / (x : ℂ) * starRingEnd ℂ (SMinus ν x))) -
          Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (x / 2) : ℂ)) *
            (SMinusDeriv ν x - (ν : ℂ) * Complex.I / (x : ℂ) * SMinus ν x) *
            (Complex.exp ((ν : ℂ) * Complex.I * (Real.log (x / 2) : ℂ)) * starRingEnd ℂ (SMinus ν x))) =
        (Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (x / 2) : ℂ)) *
          Complex.exp ((ν : ℂ) * Complex.I * (Real.log (x / 2) : ℂ))) *
        (SMinus ν x * ((x : ℂ) * starRingEnd ℂ (SMinusDeriv ν x) + (ν : ℂ) * Complex.I * starRingEnd ℂ (SMinus ν x)) -
          ((x : ℂ) * SMinusDeriv ν x - (ν : ℂ) * Complex.I * SMinus ν x) * starRingEnd ℂ (SMinus ν x)) := by
      field_simp [hx_ne]; ring
    rw [hstep, hexp_mul, one_mul]
  -- Evaluate the limit as x → 0+
  have hS0 : SMinus ν 0 = besselCoeff ν 0 := by
    unfold SMinus
    rw [(summable_SMinus_terms ν 0).tsum_eq_zero_add]
    have htail : (∑' m : ℕ, besselCoeff ν (m + 1) * (((0 / 2 : ℝ) ^ (2 * (m + 1)) : ℝ) : ℂ)) = 0 := by
      have hz0 : ∀ m : ℕ, besselCoeff ν (m + 1) * (((0 / 2 : ℝ) ^ (2 * (m + 1)) : ℝ) : ℂ) = 0 := fun m => by
        rw [zero_div, zero_pow (by omega : 2 * (m + 1) ≠ 0)]; simp
      simp_rw [hz0]; exact tsum_zero
    rw [htail, add_zero]; simp
  have hcontS : Continuous (SMinus ν) :=
    continuous_iff_continuousAt.mpr fun x => (SMinus_hasDerivAt ν x).continuousAt
  have hcontS' : Continuous (SMinusDeriv ν) :=
    continuous_iff_continuousAt.mpr fun x => (SMinusDeriv_hasDerivAt ν x).continuousAt
  have hlim_rhs : Tendsto (fun x : ℝ =>
      SMinus ν x * ((x : ℂ) * star (SMinusDeriv ν x) + (ν : ℂ) * Complex.I * star (SMinus ν x)) -
      ((x : ℂ) * SMinusDeriv ν x - (ν : ℂ) * Complex.I * SMinus ν x) * star (SMinus ν x))
      (𝓝[>] (0 : ℝ))
      (𝓝 (2 * (ν : ℂ) * Complex.I * (besselCoeff ν 0 * star (besselCoeff ν 0)))) := by
    have hcont_expr : Continuous (fun x : ℝ =>
        SMinus ν x * ((x : ℂ) * star (SMinusDeriv ν x) + (ν : ℂ) * Complex.I * star (SMinus ν x)) -
        ((x : ℂ) * SMinusDeriv ν x - (ν : ℂ) * Complex.I * SMinus ν x) * star (SMinus ν x)) := by
      fun_prop
    have h0 : Tendsto (fun x : ℝ =>
        SMinus ν x * ((x : ℂ) * star (SMinusDeriv ν x) + (ν : ℂ) * Complex.I * star (SMinus ν x)) -
        ((x : ℂ) * SMinusDeriv ν x - (ν : ℂ) * Complex.I * SMinus ν x) * star (SMinus ν x))
        (𝓝[>] (0 : ℝ))
        (𝓝 (SMinus ν 0 * (((0 : ℝ) : ℂ) * star (SMinusDeriv ν 0) + (ν : ℂ) * Complex.I * star (SMinus ν 0)) -
          (((0 : ℝ) : ℂ) * SMinusDeriv ν 0 - (ν : ℂ) * Complex.I * SMinus ν 0) * star (SMinus ν 0))) :=
      (hcont_expr.tendsto 0).mono_left nhdsWithin_le_nhds
    convert h0 using 2
    rw [hS0]; simp; ring
  have hlim_const : Tendsto (fun _ : ℝ => wron (IMinus ν) (IPlus ν) z) (𝓝[>] (0 : ℝ))
      (𝓝 (wron (IMinus ν) (IPlus ν) z)) := tendsto_const_nhds
  have hev : (fun x : ℝ => wron (IMinus ν) (IPlus ν) z) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun x : ℝ =>
        SMinus ν x * ((x : ℂ) * star (SMinusDeriv ν x) + (ν : ℂ) * Complex.I * star (SMinus ν x)) -
        ((x : ℂ) * SMinusDeriv ν x - (ν : ℂ) * Complex.I * SMinus ν x) * star (SMinus ν x)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [wron_const (IMinus_ode ν) (IPlus_ode ν) hz hx, hform x hx]
  have heq_w : wron (IMinus ν) (IPlus ν) z =
      2 * (ν : ℂ) * Complex.I * (besselCoeff ν 0 * star (besselCoeff ν 0)) :=
    tendsto_nhds_unique hlim_const (hlim_rhs.congr' hev.symm)
  rw [heq_w]
  have hb0 : besselCoeff ν 0 * star (besselCoeff ν 0) =
      ((Real.sinh (Real.pi * ν) / (Real.pi * ν) : ℝ) : ℂ) := by
    unfold besselCoeff
    simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add, one_mul, one_div]
    rw [star_inv₀, ← mul_inv, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_Gamma_one_sub_I_sq hν]
    push_cast; rw [inv_div]
  rw [hb0]
  have hν_ne : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hν_ne, hpi_ne]

lemma KFun_eq_two_re_A_IMinus {ν : ℝ} (hν : 0 < ν) :
    ∃ A : ℂ, ∀ z : ℝ, 0 < z → KFun ν z = A * IMinus ν z + star A * IPlus ν z := by
  let W0 : ℂ := (2 * Complex.I * (Real.sinh (Real.pi * ν) : ℂ)) / (Real.pi : ℂ)
  have hW0_ne : W0 ≠ 0 := by
    dsimp [W0]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr (by positivity)).ne'))
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  let A : ℂ := wron (KFun ν) (IPlus ν) 1 / W0
  have hstar_W0 : star W0 = -W0 := by
    dsimp [W0]
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hstar_wron : star (wron (KFun ν) (IPlus ν) 1) = wron (KFun ν) (IMinus ν) 1 := by
    unfold wron
    have hK1 := (KFun_ode ν 1 one_pos).1.hasDerivAt
    have hI1 := (IMinus_ode ν 1 one_pos).1.hasDerivAt
    have hIP1 : HasDerivAt (IPlus ν) (star (deriv (IMinus ν) 1)) 1 := hasDerivAt_star_real hI1
    have hKconj_deriv : HasDerivAt (fun x : ℝ => star (KFun ν x)) (star (deriv (KFun ν) 1)) 1 :=
      hasDerivAt_star_real hK1
    have hKeq : (fun x : ℝ => star (KFun ν x)) =ᶠ[𝓝 (1 : ℝ)] KFun ν := by
      filter_upwards [eventually_gt_nhds one_pos] with x hx
      exact KFun_conj ν hx
    have hKd_star : star (deriv (KFun ν) 1) = deriv (KFun ν) 1 :=
      (hKconj_deriv.congr_of_eventuallyEq hKeq.symm).unique hK1
    rw [hIP1.deriv]
    simp only [star_mul', star_sub, KFun_conj ν one_pos, hKd_star, IPlus]
    simp only [Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
  refine ⟨A, fun z hz => ?_⟩
  have hw1 : wron (KFun ν) (IPlus ν) z = A * W0 := by
    rw [wron_const (KFun_ode ν) (IPlus_ode ν) hz one_pos]
    dsimp [A]; rw [div_mul_cancel₀ _ hW0_ne]
  have hw2 : wron (KFun ν) (IMinus ν) z = -(star A * W0) := by
    rw [wron_const (KFun_ode ν) (IMinus_ode ν) hz one_pos, ← hstar_wron]
    have hsA : star A = star (wron (KFun ν) (IPlus ν) 1) / (-W0) := by
      change (starRingEnd ℂ) (wron (KFun ν) (IPlus ν) 1 / W0) =
        (starRingEnd ℂ) (wron (KFun ν) (IPlus ν) 1) / (-W0)
      rw [map_div₀]
      exact congrArg (_ / ·) hstar_W0
    rw [hsA, div_neg, neg_mul, div_mul_cancel₀ _ hW0_ne, neg_neg]
  have hw0 : wron (IMinus ν) (IPlus ν) z = W0 := wron_IMinus_IPlus hν hz
  -- Cramer identity: W0 * K = IMinus * wron(K, IPlus) - IPlus * wron(K, IMinus)
  have hcramer : W0 * KFun ν z =
      IMinus ν z * wron (KFun ν) (IPlus ν) z - IPlus ν z * wron (KFun ν) (IMinus ν) z := by
    rw [← hw0]; unfold wron; ring
  apply mul_left_cancel₀ hW0_ne
  rw [hcramer, hw1, hw2]; ring

/-! ### Small-`z` asymptotic of `KFun ν z` and exact evaluation of `A` -/

lemma KFun_asymptotic_zero {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun z : ℝ => (KFun ν z).re -
      (Complex.exp ((ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) *
        Complex.Gamma (-(ν : ℂ) * Complex.I)).re) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hν_ne : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  -- Step 1: For every z > 0, KFun ν z .re = (∫ u in Ioi 0, exp(-z cosh u) exp(-iνu)).re
  have hK_half : ∀ z : ℝ, 0 < z →
      (KFun ν z).re = (∫ u in Set.Ioi (0 : ℝ),
        (Real.exp (-z * Real.cosh u) : ℂ) * Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)).re := by
    intro z hz
    have hint := integrable_KFun_integrand ν hz
    have hre1 : (KFun ν z).re = (1 / 2 : ℝ) * ∫ u : ℝ, Real.exp (-z * Real.cosh u) * Real.cos (ν * u) := by
      unfold KFun
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hre0 : (∫ u : ℝ, (Real.exp (-z * Real.cosh u) : ℂ) *
          Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)).re =
          ∫ u : ℝ, ((Real.exp (-z * Real.cosh u) : ℂ) *
            Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)).re :=
        (Complex.reCLM.integral_comp_comm hint).symm
      rw [hre0]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hce : -((ν * u : ℝ) : ℂ) * Complex.I = ((-(ν * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hce, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hre2 : (∫ u in Set.Ioi (0 : ℝ),
        (Real.exp (-z * Real.cosh u) : ℂ) * Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)).re =
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh u) * Real.cos (ν * u) := by
      have hre0 : (∫ u in Set.Ioi (0 : ℝ), (Real.exp (-z * Real.cosh u) : ℂ) *
          Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)).re =
          ∫ u in Set.Ioi (0 : ℝ), ((Real.exp (-z * Real.cosh u) : ℂ) *
            Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)).re :=
        (Complex.reCLM.integral_comp_comm hint.integrableOn).symm
      rw [hre0]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hce : -((ν * u : ℝ) : ℂ) * Complex.I = ((-(ν * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hce, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    rw [hre1, hre2]
    have hint_real : Integrable (fun u : ℝ => Real.exp (-z * Real.cosh u) * Real.cos (ν * u)) := by
      refine (integrable_exp_neg_cosh_mul_pow hz 0).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards with u
      rw [pow_zero, one_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hsplit : (∫ u : ℝ, Real.exp (-z * Real.cosh u) * Real.cos (ν * u)) =
        (∫ u in Set.Iic (0 : ℝ), Real.exp (-z * Real.cosh u) * Real.cos (ν * u)) +
        (∫ u in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh u) * Real.cos (ν * u)) := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_real.integrableOn hint_real.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    have hneg_eq : (∫ u in Set.Iic (0 : ℝ), Real.exp (-z * Real.cosh u) * Real.cos (ν * u)) =
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh u) * Real.cos (ν * u) := by
      rw [MeasureTheory.integral_Iic_eq_integral_Iio]
      have himg : (fun u : ℝ => -u) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
        ext x; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        exact ⟨fun ⟨u, hu, h⟩ => by linarith, fun hx => ⟨-x, by linarith, neg_neg x⟩⟩
      have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        (measurableSet_Ioi (a := (0 : ℝ)))
        (fun u _ => (hasDerivAt_neg u).hasDerivWithinAt)
        (fun _ _ _ _ h => neg_injective h)
        (fun u : ℝ => Real.exp (-z * Real.cosh u) * Real.cos (ν * u))
      rw [himg] at hcov
      rw [hcov]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      simp [Real.cosh_neg, mul_neg, Real.cos_neg]
    rw [hsplit, hneg_eq]; ring
  -- Step 2: Integrate by parts once on Ioi 0
  have hibp : ∀ z : ℝ, 0 < z →
      (∫ u in Set.Ioi (0 : ℝ),
        (Real.exp (-z * Real.cosh u) : ℂ) * Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)) =
      ((Real.exp (-z) : ℂ) / ((ν : ℂ) * Complex.I)) +
      (-(1 / ((ν : ℂ) * Complex.I))) *
        ∫ u in Set.Ioi (0 : ℝ), ((z * Real.sinh u * Real.exp (-z * Real.cosh u) : ℝ) : ℂ) *
          Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I) := by
    intro z hz
    have hint1 : IntegrableOn (fun u : ℝ =>
        (Real.exp (-z * Real.cosh u) : ℂ) * Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)) (Set.Ioi 0) :=
      (integrable_KFun_integrand ν hz).integrableOn
    have hint2 : IntegrableOn (fun u : ℝ =>
        ((z * Real.sinh u * Real.exp (-z * Real.cosh u) : ℝ) : ℂ) *
          Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)) (Set.Ioi 0) := by
      refine ((integrable_exp_neg_cosh_mul_pow hz 1).const_mul z).integrableOn.mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards with u
      rw [norm_mul, show ‖Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)‖ = 1 by
        have : -((ν * u : ℝ) : ℂ) * Complex.I = ((-(ν * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I], mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_pos hz, abs_of_pos (Real.exp_pos _), pow_one, mul_assoc]
      gcongr
      have hsq := Real.cosh_sq_sub_sinh_sq u
      exact (sq_le_sq₀ (abs_nonneg _) (Real.cosh_pos _).le).mp (by rw [sq_abs]; linarith)
    let P : ℝ → ℂ := fun u =>
      (Real.exp (-z * Real.cosh u) : ℂ) * Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I) /
        (-((ν : ℂ) * Complex.I))
    have hP_deriv : ∀ u : ℝ, HasDerivAt P
        ((Real.exp (-z * Real.cosh u) : ℂ) * Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I) +
          (1 / ((ν : ℂ) * Complex.I)) *
            (((z * Real.sinh u * Real.exp (-z * Real.cosh u) : ℝ) : ℂ) *
              Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I))) u := by
      intro u
      have ha : HasDerivAt (fun t : ℝ => (Real.exp (-z * Real.cosh t) : ℂ))
          ((-(z * Real.sinh u) * Real.exp (-z * Real.cosh u) : ℝ) : ℂ) u := by
        have hlin : HasDerivAt (fun t : ℝ => -z * Real.cosh t) (-z * Real.sinh u) u :=
          (Real.hasDerivAt_cosh u).const_mul (-z)
        have hex : HasDerivAt (fun t : ℝ => Real.exp (-z * Real.cosh t))
            (-(z * Real.sinh u) * Real.exp (-z * Real.cosh u)) u := by
          simpa [neg_mul, mul_comm] using hlin.exp
        exact hex.ofReal_comp
      have hb : HasDerivAt (fun t : ℝ => Complex.exp (-((ν * t : ℝ) : ℂ) * Complex.I))
          (-((ν : ℂ) * Complex.I) * Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)) u := by
        have hlin : HasDerivAt (fun t : ℝ => -((ν * t : ℝ) : ℂ) * Complex.I) (-((ν : ℂ) * Complex.I)) u := by
          have h1 : HasDerivAt (fun t : ℝ => ν * t) ν u := by simpa using (hasDerivAt_id u).const_mul ν
          simpa [neg_mul, mul_comm] using (h1.ofReal_comp.neg).mul_const Complex.I
        simpa [mul_comm] using hlin.cexp
      have hab := (ha.mul hb).div_const (-((ν : ℂ) * Complex.I))
      convert hab using 1
      have hni : -((ν : ℂ) * Complex.I) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hν_ne Complex.I_ne_zero)
      push_cast; field_simp [hni]; ring
    have hP_lim : Tendsto P atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun u : ℝ => Real.exp (-z * Real.cosh u) / ν) ?_ ?_
      · filter_upwards with u
        dsimp only [P]
        rw [norm_div, norm_mul, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg hν.le, Complex.norm_I, mul_one,
          show ‖Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)‖ = 1 by
            have : -((ν * u : ℝ) : ℂ) * Complex.I = ((-(ν * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I], mul_one]
      · have h0 : Tendsto (fun u : ℝ => Real.exp (-(z / 2) * u)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_
          (by simpa [zero_div] using h0.div_const ν)
        filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u hu
        apply div_le_div_of_nonneg_right _ hν.le
        apply Real.exp_le_exp.mpr
        have h1 := abs_half_le_cosh u
        rw [abs_of_nonneg hu] at h1
        nlinarith
    have hftc_R : ∀ R : ℝ, 0 ≤ R →
        (∫ u in (0 : ℝ)..R,
          ((Real.exp (-z * Real.cosh u) : ℂ) * Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I) +
            (1 / ((ν : ℂ) * Complex.I)) *
              (((z * Real.sinh u * Real.exp (-z * Real.cosh u) : ℝ) : ℂ) *
                Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)))) = P R - P 0 := by
      intro R hR
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hP_deriv u) ?_
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
      exact (hint1.add (hint2.const_mul _)).mono_set Set.Ioc_subset_Ioi_self
    have hint_lim := intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
      (hint1.add (hint2.const_mul (1 / ((ν : ℂ) * Complex.I)))) tendsto_id
    have hrhs_lim : Tendsto (fun R : ℝ => P R - P 0) atTop (𝓝 (0 - P 0)) :=
      hP_lim.sub tendsto_const_nhds
    have htot : (∫ u in Set.Ioi (0 : ℝ),
        ((Real.exp (-z * Real.cosh u) : ℂ) * Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I) +
          (1 / ((ν : ℂ) * Complex.I)) *
            (((z * Real.sinh u * Real.exp (-z * Real.cosh u) : ℝ) : ℂ) *
              Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)))) = -P 0 := by
      simpa only [Pi.add_apply, zero_sub] using tendsto_nhds_unique hint_lim
        (hrhs_lim.congr' (by filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR; exact (hftc_R R hR).symm))
    rw [integral_add hint1 (hint2.const_mul _), integral_const_mul] at htot
    have hP0 : -P 0 = (Real.exp (-z) : ℂ) / ((ν : ℂ) * Complex.I) := by
      dsimp only [P]; simp [div_neg]
    rw [hP0] at htot
    linear_combination htot
  -- Step 3: Split z * sinh u = (z/2) * e^u - (z/2) * e^(-u) and substitute t = (z/2) * e^u in the first piece
  have hsub_piece : ∀ z : ℝ, 0 < z →
      (∫ u in Set.Ioi (0 : ℝ), (((z / 2) * Real.exp u * Real.exp (-z * Real.cosh u) : ℝ) : ℂ) *
        Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)) =
      Complex.exp ((ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) *
        ∫ t in Set.Ioi (z / 2), (Real.exp (-(t + z ^ 2 / (4 * t))) : ℂ) *
          Complex.exp (-(ν : ℂ) * Complex.I * (Real.log t : ℂ)) := by
    intro z hz
    let φ : ℝ → ℝ := fun u => (z / 2) * Real.exp u
    have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (z / 2) := by
      ext t; constructor
      · rintro ⟨u, hu, rfl⟩
        have : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
        rw [Set.mem_Ioi]; dsimp [φ]; nlinarith
      · intro ht
        have ht_pos : 0 < t := lt_trans (by positivity) (Set.mem_Ioi.mp ht)
        refine ⟨Real.log (2 * t / z), ?_, ?_⟩
        · apply Real.log_pos; rw [one_lt_div hz]; linarith [Set.mem_Ioi.mp ht]
        · dsimp [φ]; rw [Real.exp_log (by positivity)]; field_simp
    have hinj : Set.InjOn φ (Set.Ioi 0) := fun u1 _ u2 _ h =>
      Real.exp_injective (mul_left_cancel₀ (by positivity : z / 2 ≠ 0) h)
    have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ u) (Set.Ioi 0) u := fun u _ =>
      ((Real.hasDerivAt_exp u).const_mul (z / 2)).hasDerivWithinAt
    let g : ℝ → ℂ := fun t =>
      (Real.exp (-(t + z ^ 2 / (4 * t))) : ℂ) * Complex.exp (-(ν : ℂ) * Complex.I * (Real.log t : ℂ))
    have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
    rw [himg] at hcov
    rw [hcov, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    have hφ_pos : 0 < φ u := by dsimp [φ]; positivity
    rw [abs_of_pos hφ_pos, Complex.real_smul]
    dsimp only [g, φ]
    have hcosh_eq : -z * Real.cosh u = -((z / 2) * Real.exp u + z ^ 2 / (4 * ((z / 2) * Real.exp u))) := by
      rw [Real.cosh_eq]
      have hexp_ne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
      rw [Real.exp_neg]
      field_simp [hz.ne', hexp_ne]; ring
    have hlog_eq : Real.log ((z / 2) * Real.exp u) = Real.log (z / 2) + u := by
      rw [Real.log_mul (by positivity) (Real.exp_pos u).ne', Real.log_exp]
    rw [hcosh_eq, hlog_eq]
    have hexp_split :
        Complex.exp ((ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) *
          Complex.exp (-(ν : ℂ) * Complex.I * ((Real.log (z / 2) + u : ℝ) : ℂ)) =
        Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (((z / 2) * Real.exp u * Real.exp (-((z / 2) * Real.exp u + z ^ 2 / (4 * ((z / 2) * Real.exp u)))) : ℝ) : ℂ) *
          Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)
        = (((z / 2) * Real.exp u : ℝ) : ℂ) *
            (Real.exp (-((z / 2) * Real.exp u + z ^ 2 / (4 * ((z / 2) * Real.exp u)))) : ℂ) *
            (Complex.exp ((ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) *
              Complex.exp (-(ν : ℂ) * Complex.I * ((Real.log (z / 2) + u : ℝ) : ℂ))) := by
          rw [hexp_split]; push_cast; ring
      _ = _ := by ring
  -- Step 4: Dominated convergence for the t-integral as z → 0+
  have hGamma_int : (∫ t in Set.Ioi (0 : ℝ),
      (Real.exp (-t) : ℂ) * Complex.exp (-(ν : ℂ) * Complex.I * (Real.log t : ℂ))) =
      Complex.Gamma (1 - (ν : ℂ) * Complex.I) := by
    rw [Complex.Gamma_eq_integral (by simp : 0 < (1 - (ν : ℂ) * Complex.I).re)]
    unfold Complex.GammaIntegral
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    rw [show (1 - (ν : ℂ) * Complex.I) - 1 = -(ν : ℂ) * Complex.I by ring,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
      ← Complex.ofReal_log ht_pos.le]
    congr 1; ring
  have ht_tendsto : Tendsto (fun z : ℝ =>
      ∫ t in Set.Ioi (z / 2), (Real.exp (-(t + z ^ 2 / (4 * t))) : ℂ) *
        Complex.exp (-(ν : ℂ) * Complex.I * (Real.log t : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Complex.Gamma (1 - (ν : ℂ) * Complex.I))) := by
    rw [← hGamma_int]
    let H : ℝ → ℝ → ℂ := fun z t =>
      Set.indicator (Set.Ioi (z / 2))
        (fun t => (Real.exp (-(t + z ^ 2 / (4 * t))) : ℂ) *
          Complex.exp (-(ν : ℂ) * Complex.I * (Real.log t : ℂ))) t
    have hrew : ∀ z : ℝ, 0 < z →
        (∫ t in Set.Ioi (z / 2), (Real.exp (-(t + z ^ 2 / (4 * t))) : ℂ) *
          Complex.exp (-(ν : ℂ) * Complex.I * (Real.log t : ℂ))) =
        ∫ t in Set.Ioi (0 : ℝ), H z t := by
      intro z hz
      dsimp only [H]
      rw [setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by positivity))]
    have hdom : Tendsto (fun z : ℝ => ∫ t in Set.Ioi (0 : ℝ), H z t) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-t) : ℂ) * Complex.exp (-(ν : ℂ) * Complex.I * (Real.log t : ℂ)))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => Real.exp (-t)) ?_ ?_
        (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0 |>.congr_fun (fun t _ => by ring_nf) measurableSet_Ioi) ?_
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have hmeas : Measurable (fun t : ℝ => (Real.exp (-(t + z ^ 2 / (4 * t))) : ℂ) *
            Complex.exp (-(ν : ℂ) * Complex.I * (Real.log t : ℂ))) := by fun_prop
        exact (hmeas.indicator measurableSet_Ioi).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with z hz
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := Set.mem_Ioi.mp ht
        dsimp only [H]
        by_cases htz : z / 2 < t
        · rw [Set.indicator_of_mem htz, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le,
            show ‖Complex.exp (-(ν : ℂ) * Complex.I * (Real.log t : ℂ))‖ = 1 by
              have : -(ν : ℂ) * Complex.I * (Real.log t : ℂ) = ((-(ν * Real.log t) : ℝ) : ℂ) * Complex.I := by
                push_cast; ring
              rw [this, Complex.norm_exp_ofReal_mul_I], mul_one]
          have hnn : 0 ≤ z ^ 2 / (4 * t) := by positivity
          exact Real.exp_le_exp.mpr (by linarith)
        · rw [Set.indicator_of_notMem htz, norm_zero]
          exact (Real.exp_pos _).le
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := Set.mem_Ioi.mp ht
        have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), H z t =
            (Real.exp (-(t + z ^ 2 / (4 * t))) : ℂ) *
              Complex.exp (-(ν : ℂ) * Complex.I * (Real.log t : ℂ)) := by
          filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * t)] with z hz
          exact Set.indicator_of_mem (by linarith [hz.2] : z / 2 < t) _
        refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
        have hpoly : Continuous (fun z : ℝ => -(t + z ^ 2 / (4 * t))) :=
          ((continuous_pow 2).div_const (4 * t)).const_add t |>.neg
        have hcont : Continuous (fun z : ℝ => (Real.exp (-(t + z ^ 2 / (4 * t))) : ℂ) *
            Complex.exp (-(ν : ℂ) * Complex.I * (Real.log t : ℂ))) :=
          (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hpoly)).mul continuous_const
        have h0 : Tendsto (fun z : ℝ => (Real.exp (-(t + z ^ 2 / (4 * t))) : ℂ) *
            Complex.exp (-(ν : ℂ) * Complex.I * (Real.log t : ℂ))) (𝓝[>] (0 : ℝ))
            (𝓝 ((Real.exp (-(t + 0 ^ 2 / (4 * t))) : ℂ) *
              Complex.exp (-(ν : ℂ) * Complex.I * (Real.log t : ℂ)))) :=
          (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa only [zero_pow two_ne_zero, zero_div, add_zero] using h0
    exact hdom.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz; exact (hrew z hz).symm)
  -- Step 5: Assemble the exact expression for (KFun ν z).re and take z → 0+
  have hGamma_neg : -(1 / ((ν : ℂ) * Complex.I)) * Complex.Gamma (1 - (ν : ℂ) * Complex.I) =
      Complex.Gamma (-(ν : ℂ) * Complex.I) := by
    have hne : -(ν : ℂ) * Complex.I ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hν_ne) Complex.I_ne_zero
    have h1 := Complex.Gamma_add_one (-(ν : ℂ) * Complex.I) hne
    rw [show -(ν : ℂ) * Complex.I + 1 = 1 - (ν : ℂ) * Complex.I by ring] at h1
    rw [h1]; field_simp [hν_ne, Complex.I_ne_zero]
  let E1 : ℝ → ℂ := fun z =>
    (-(1 / ((ν : ℂ) * Complex.I))) * Complex.exp ((ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) *
      ((∫ t in Set.Ioi (z / 2), (Real.exp (-(t + z ^ 2 / (4 * t))) : ℂ) *
          Complex.exp (-(ν : ℂ) * Complex.I * (Real.log t : ℂ))) -
        Complex.Gamma (1 - (ν : ℂ) * Complex.I))
  let E2 : ℝ → ℂ := fun z =>
    (1 / ((ν : ℂ) * Complex.I)) *
      ∫ u in Set.Ioi (0 : ℝ), (((z / 2) * Real.exp (-u) * Real.exp (-z * Real.cosh u) : ℝ) : ℂ) *
        Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)
  have hdiff_eq : ∀ z : ℝ, 0 < z →
      (KFun ν z).re -
        (Complex.exp ((ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) *
          Complex.Gamma (-(ν : ℂ) * Complex.I)).re = (E1 z + E2 z).re := by
    intro z hz
    rw [hK_half z hz, hibp z hz]
    have hre_imag : ((Real.exp (-z) : ℂ) / ((ν : ℂ) * Complex.I)).re = 0 := by
      have : (Real.exp (-z) : ℂ) / ((ν : ℂ) * Complex.I) =
          ((-Real.exp (-z) / ν : ℝ) : ℂ) * Complex.I := by
        simp only [Complex.ofReal_div, Complex.ofReal_neg]
        field_simp [hν_ne, Complex.I_ne_zero]
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hint_pos : IntegrableOn (fun u : ℝ =>
        (((z / 2) * Real.exp u * Real.exp (-z * Real.cosh u) : ℝ) : ℂ) *
          Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)) (Set.Ioi 0) := by
      refine ((integrable_exp_neg_cosh_mul_pow hz 1).const_mul z).integrableOn.mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards with u
      rw [norm_mul, show ‖Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)‖ = 1 by
        have : -((ν * u : ℝ) : ℂ) * Complex.I = ((-(ν * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I], mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), pow_one]
      have h1 : Real.exp u / 2 ≤ Real.cosh u := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
      have hpos_m : 0 < z * Real.exp (-z * Real.cosh u) := by positivity
      nlinarith
    have hint_neg : IntegrableOn (fun u : ℝ =>
        (((z / 2) * Real.exp (-u) * Real.exp (-z * Real.cosh u) : ℝ) : ℂ) *
          Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)) (Set.Ioi 0) := by
      refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (z / 2)).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards with u
      rw [norm_mul, show ‖Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)‖ = 1 by
        have : -((ν * u : ℝ) : ℂ) * Complex.I = ((-(ν * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I], mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have hle1 : Real.exp (-z * Real.cosh u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.cosh_pos u])
      calc (z / 2) * Real.exp (-u) * Real.exp (-z * Real.cosh u)
          ≤ (z / 2) * Real.exp (-u) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = z / 2 * Real.exp ((-1 : ℝ) * u) := by ring_nf
    have hsplit_sinh : (∫ u in Set.Ioi (0 : ℝ),
        ((z * Real.sinh u * Real.exp (-z * Real.cosh u) : ℝ) : ℂ) *
          Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)) =
        (∫ u in Set.Ioi (0 : ℝ), (((z / 2) * Real.exp u * Real.exp (-z * Real.cosh u) : ℝ) : ℂ) *
          Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)) -
        (∫ u in Set.Ioi (0 : ℝ), (((z / 2) * Real.exp (-u) * Real.exp (-z * Real.cosh u) : ℝ) : ℂ) *
          Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)) := by
      rw [← integral_sub hint_pos hint_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [Real.sinh_eq]; push_cast; ring
    rw [Complex.add_re, hre_imag, zero_add, hsplit_sinh, hsub_piece z hz]
    rw [← Complex.sub_re]
    congr 1
    dsimp only [E1, E2]
    rw [← hGamma_neg]; ring
  have hE1_lim : Tendsto E1 (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun z : ℝ => (1 / ν) *
        ‖(∫ t in Set.Ioi (z / 2), (Real.exp (-(t + z ^ 2 / (4 * t))) : ℂ) *
            Complex.exp (-(ν : ℂ) * Complex.I * (Real.log t : ℂ))) -
          Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖) ?_ ?_
    · filter_upwards with z
      dsimp only [E1]
      rw [norm_mul, norm_mul, norm_neg, norm_div, norm_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hν.le, Complex.norm_I, mul_one,
        show ‖Complex.exp ((ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ))‖ = 1 by
          have : (ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ) = ((ν * Real.log (z / 2) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I], mul_one]
    · have h0 := (ht_tendsto.sub
        (tendsto_const_nhds (x := Complex.Gamma (1 - (ν : ℂ) * Complex.I)))).norm
      rw [sub_self, norm_zero] at h0
      simpa using h0.const_mul (1 / ν)
  have hE2_lim : Tendsto E2 (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun z : ℝ => z / (2 * ν)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz_pos : 0 < z := Set.mem_Ioi.mp hz
      dsimp only [E2]
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hν.le,
        Complex.norm_I, mul_one]
      have hexp_int : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi (0 : ℝ)) :=
        (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun
          (fun u _ => by dsimp only; rw [neg_one_mul]) measurableSet_Ioi
      have h1 : ‖∫ u in Set.Ioi (0 : ℝ), (((z / 2) * Real.exp (-u) * Real.exp (-z * Real.cosh u) : ℝ) : ℂ) *
            Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)‖ ≤ z / 2 := by
        calc _ ≤ ∫ u in Set.Ioi (0 : ℝ),
              ‖(((z / 2) * Real.exp (-u) * Real.exp (-z * Real.cosh u) : ℝ) : ℂ) *
                Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ u in Set.Ioi (0 : ℝ), (z / 2) * Real.exp (-u) := by
              refine setIntegral_mono_on ?_ (hexp_int.const_mul (z / 2)) measurableSet_Ioi fun u _ => ?_
              · refine (hexp_int.const_mul (z / 2)).mono'
                  (Continuous.aestronglyMeasurable (by fun_prop)) ?_
                filter_upwards with u
                rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul,
                  show ‖Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)‖ = 1 by
                    have : -((ν * u : ℝ) : ℂ) * Complex.I = ((-(ν * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
                    rw [this, Complex.norm_exp_ofReal_mul_I], mul_one, Complex.norm_real,
                  Real.norm_of_nonneg (by positivity)]
                have hle1 : Real.exp (-z * Real.cosh u) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (by nlinarith [Real.cosh_pos u])
                exact mul_le_of_le_one_right (by positivity) hle1
              · rw [norm_mul, show ‖Complex.exp (-((ν * u : ℝ) : ℂ) * Complex.I)‖ = 1 by
                  have : -((ν * u : ℝ) : ℂ) * Complex.I = ((-(ν * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
                  rw [this, Complex.norm_exp_ofReal_mul_I], mul_one, Complex.norm_real,
                  Real.norm_of_nonneg (by positivity)]
                have hle1 : Real.exp (-z * Real.cosh u) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (by nlinarith [Real.cosh_pos u])
                exact mul_le_of_le_one_right (by positivity) hle1
          _ = z / 2 := by
              rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
      calc (1 / ν) * ‖∫ u in Set.Ioi (0 : ℝ), _‖ ≤ (1 / ν) * (z / 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = z / (2 * ν) := by ring
    · have h0 : Tendsto (fun z : ℝ => z / (2 * ν)) (𝓝[>] (0 : ℝ)) (𝓝 (0 / (2 * ν))) :=
        (continuous_id.div_const (2 * ν)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0
  have hre_lim : Tendsto (fun z : ℝ => (E1 z + E2 z).re) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hadd : Tendsto (fun z : ℝ => E1 z + E2 z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [add_zero] using hE1_lim.add hE2_lim
    have hre := (Complex.continuous_re.tendsto 0).comp hadd
    rw [Complex.zero_re] at hre
    exact hre
  exact hre_lim.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz; exact (hdiff_eq z hz).symm)

theorem KFun_eq_im_IMinus {ν : ℝ} (hν : 0 < ν) {z : ℝ} (hz : 0 < z) :
    KFun ν z = (((Real.pi / Real.sinh (Real.pi * ν)) * (IMinus ν z).im : ℝ) : ℂ) := by
  obtain ⟨A, hA⟩ := KFun_eq_two_re_A_IMinus hν
  -- Determine A by comparing the z → 0+ asymptotics
  let D : ℂ := 2 * A * besselCoeff ν 0 - Complex.Gamma ((ν : ℂ) * Complex.I)
  have hD_lim : Tendsto (fun z : ℝ => (D * Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ))).re)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hK_as := KFun_asymptotic_zero hν
    have htail : Tendsto (fun z : ℝ =>
        (2 * A * Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) *
          (SMinus ν z - besselCoeff ν 0)).re) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun z : ℝ => SMinus ν z - besselCoeff ν 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun z : ℝ =>
            (1 / ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖) * (Real.exp (z ^ 2 / (4 * ν)) - 1)) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact summable_SMinus_tail_bound hν (Set.mem_Ioi.mp hz).le
        · have hc : Continuous (fun z : ℝ =>
              (1 / ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖) * (Real.exp (z ^ 2 / (4 * ν)) - 1)) := by
            fun_prop
          have h0 : Tendsto (fun z : ℝ =>
              (1 / ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖) * (Real.exp (z ^ 2 / (4 * ν)) - 1))
              (𝓝[>] (0 : ℝ))
              (𝓝 ((1 / ‖Complex.Gamma (1 - (ν : ℂ) * Complex.I)‖) * (Real.exp (0 ^ 2 / (4 * ν)) - 1))) :=
            (hc.tendsto 0).mono_left nhdsWithin_le_nhds
          simpa only [zero_pow two_ne_zero, zero_div, Real.exp_zero, sub_self, mul_zero] using h0
      have h1 : Tendsto (fun z : ℝ =>
          2 * A * Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) *
            (SMinus ν z - besselCoeff ν 0)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun z : ℝ => (2 * ‖A‖) * ‖SMinus ν z - besselCoeff ν 0‖) ?_ ?_
        · filter_upwards with z
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
            show ‖Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ))‖ = 1 by
              have : -(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ) =
                  ((-(ν * Real.log (z / 2)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
              rw [this, Complex.norm_exp_ofReal_mul_I], mul_one]
        · simpa using h0.norm.const_mul (2 * ‖A‖)
      have hre := (Complex.continuous_re.tendsto 0).comp h1
      rw [Complex.zero_re] at hre
      exact hre
    have hsub := hK_as.sub htail
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hKz : (KFun ν z).re = (2 * A * IMinus ν z).re := by
      rw [hA z hz, IPlus, Complex.add_re]
      have hconj_eq : (star A * star (IMinus ν z)).re = (A * IMinus ν z).re := by
        rw [← star_mul', mul_comm, Complex.star_def, Complex.conj_re]
      rw [hconj_eq, show (2 * A * IMinus ν z : ℂ) = A * IMinus ν z + A * IMinus ν z by ring,
        Complex.add_re]
    have hconj_gamma : (Complex.exp ((ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ)) *
        Complex.Gamma (-(ν : ℂ) * Complex.I)).re =
        (Complex.Gamma ((ν : ℂ) * Complex.I) *
          Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (z / 2) : ℂ))).re := by
      rw [← Complex.conj_re, map_mul, ← Complex.exp_conj, ← Complex.Gamma_conj]
      congr 1
      rw [mul_comm]
      congr 1
      · congr 1; simp [Complex.conj_ofReal, Complex.conj_I]
      · congr 1; simp [Complex.conj_ofReal, Complex.conj_I]
    rw [hKz, hconj_gamma, ← Complex.sub_re, ← Complex.sub_re]
    congr 1
    unfold IMinus; dsimp only [D]; ring
  have hν_ne : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hD_zero : D = 0 := by
    by_contra hD_ne
    -- Pick z_n = 2 * exp((Complex.arg D - 2*π*n) / ν) → 0+ so D * exp(-i ν log(z_n/2)) = ‖D‖
    let zseq : ℕ → ℝ := fun n => 2 * Real.exp ((Complex.arg D - 2 * Real.pi * (n : ℝ)) / ν)
    have hzseq_pos : ∀ n : ℕ, 0 < zseq n := fun n => by dsimp [zseq]; positivity
    have hzseq_lim : Tendsto zseq atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall hzseq_pos⟩
      have hlin : Tendsto (fun n : ℕ => (Complex.arg D - 2 * Real.pi * (n : ℝ)) / ν) atTop atBot := by
        have hneg : -(2 * Real.pi / ν) < 0 := neg_lt_zero.mpr (by positivity)
        have h1 : Tendsto (fun n : ℕ => -(2 * Real.pi / ν) * (n : ℝ) + Complex.arg D / ν) atTop atBot :=
          (Tendsto.const_mul_atTop_of_neg hneg tendsto_natCast_atTop_atTop).atBot_add tendsto_const_nhds
        exact h1.congr fun n => by ring
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul 2
    have hcomp := hD_lim.comp hzseq_lim
    have hval : ∀ n : ℕ, (D * Complex.exp (-(ν : ℂ) * Complex.I * (Real.log (zseq n / 2) : ℂ))).re = ‖D‖ := by
      intro n
      have hlog : Real.log (zseq n / 2) = (Complex.arg D - 2 * Real.pi * (n : ℝ)) / ν := by
        dsimp [zseq]; rw [mul_div_cancel_left₀ _ two_ne_zero, Real.log_exp]
      rw [hlog]
      have hphase : -(ν : ℂ) * Complex.I * (((Complex.arg D - 2 * Real.pi * (n : ℝ)) / ν : ℝ) : ℂ) =
          -(Complex.arg D : ℂ) * Complex.I + (n : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hν_ne]; ring
      rw [hphase, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
      have hpolar : D * Complex.exp (-(Complex.arg D : ℂ) * Complex.I) = (‖D‖ : ℂ) := by
        conv_lhs => lhs; rw [← Complex.norm_mul_exp_arg_mul_I D]
        rw [mul_assoc, ← Complex.exp_add, show (Complex.arg D : ℂ) * Complex.I + -(Complex.arg D : ℂ) * Complex.I = 0 by ring,
          Complex.exp_zero, mul_one]
      rw [hpolar, Complex.ofReal_re]
    have hconst : Tendsto (fun _ : ℕ => ‖D‖) atTop (𝓝 0) := hcomp.congr hval
    have hnorm0 : ‖D‖ = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
    exact hD_ne (norm_eq_zero.mp hnorm0)
  have hA_eq : A = (Real.pi : ℂ) / (2 * Complex.I * (Real.sinh (Real.pi * ν) : ℂ)) := by
    have h1 : 2 * A * besselCoeff ν 0 = Complex.Gamma ((ν : ℂ) * Complex.I) := sub_eq_zero.mp hD_zero
    have hb0 : besselCoeff ν 0 = 1 / Complex.Gamma (1 - (ν : ℂ) * Complex.I) := by
      unfold besselCoeff; simp
    rw [hb0] at h1
    have hG1 : Complex.Gamma (1 - (ν : ℂ) * Complex.I) ≠ 0 := by
      simpa using Gamma_shift_ne_zero (ν := ν) 0
    have h2 : 2 * A = Complex.Gamma ((ν : ℂ) * Complex.I) * Complex.Gamma (1 - (ν : ℂ) * Complex.I) := by
      have := congrArg (· * Complex.Gamma (1 - (ν : ℂ) * Complex.I)) h1
      simpa [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hG1] using this
    rw [Complex.Gamma_mul_Gamma_one_sub] at h2
    have hsin : Complex.sin ((Real.pi : ℂ) * ((ν : ℂ) * Complex.I)) =
        ((Real.sinh (Real.pi * ν) : ℝ) : ℂ) * Complex.I := by
      have : (Real.pi : ℂ) * ((ν : ℂ) * Complex.I) = ((Real.pi * ν : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.sin_mul_I, Complex.ofReal_sinh]
    rw [hsin] at h2
    have hsh : ((Real.sinh (Real.pi * ν) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr (by positivity)).ne'
    have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
    apply mul_left_cancel₀ h2ne
    rw [h2]; field_simp [h2ne, Complex.I_ne_zero, hsh]
  rw [hA z hz, hA_eq, IPlus]
  have hsh_ne : (Real.sinh (Real.pi * ν) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr (by positivity)).ne'
  have hstar_A : star ((Real.pi : ℂ) / (2 * Complex.I * (Real.sinh (Real.pi * ν) : ℂ))) =
      -((Real.pi : ℂ) / (2 * Complex.I * (Real.sinh (Real.pi * ν) : ℂ))) := by
    simp only [star_div₀, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    field_simp [Complex.I_ne_zero, hsh_ne]
  rw [hstar_A]
  have hsub_im : IMinus ν z - star (IMinus ν z) = 2 * ((IMinus ν z).im : ℂ) * Complex.I := by
    apply Complex.ext
    · simp
    · simp; ring
  calc (Real.pi : ℂ) / (2 * Complex.I * (Real.sinh (Real.pi * ν) : ℂ)) * IMinus ν z +
        -((Real.pi : ℂ) / (2 * Complex.I * (Real.sinh (Real.pi * ν) : ℂ))) * star (IMinus ν z)
      = (Real.pi : ℂ) / (2 * Complex.I * (Real.sinh (Real.pi * ν) : ℂ)) *
          (IMinus ν z - star (IMinus ν z)) := by ring
    _ = (Real.pi : ℂ) / (2 * Complex.I * (Real.sinh (Real.pi * ν) : ℂ)) *
          (2 * ((IMinus ν z).im : ℂ) * Complex.I) := by rw [hsub_im]
    _ = (((Real.pi / Real.sinh (Real.pi * ν)) * (IMinus ν z).im : ℝ) : ℂ) := by
          push_cast; field_simp [Complex.I_ne_zero, hsh_ne]

theorem gWin_eq_im_IMinus (B : ℝ) {ν : ℝ} (hν : 0 < ν) :
    2 * Real.pi * gWin B (2 * ν) =
      (Real.pi / Real.sinh (Real.pi * ν)) * (IMinus ν (Real.exp (-B))).im := by
  have h := KFun_eq_im_IMinus hν (Real.exp_pos (-B))
  rw [KFun_eq_gWin B ν] at h
  exact_mod_cast h

end FixedEvenBesselMargin

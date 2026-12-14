import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Smooth1

/-!
# 1D and 3D Twisted Fourier Series Expansions for Smooth Bumps

Part 2 of the smooth harmonic-analysis toolbox for Pillar 3 of Mitsui's ternary Goldbach theorem in
`Z[zeta_5]`:

1. 1D twisted Fourier coefficients `sm_fourierCoeff a b delta alpha n` of `sm_bump a b delta` with
   real phase shift `alpha` (supporting Hecke Grossencharaktere with arbitrary real twists).
2. Explicit `O((1 + |alpha|)^2 / (delta^2 * (1 + |n|)^2))` decay via two integrations by parts,
   exact pointwise convergence on `[0, 1]`, finite truncation error
   `O((1 + |alpha|)^2 / (delta^2 * (K + 1)))`, and `O((1 + |alpha|)^2 / delta)` L1 norm bound.
3. 3D product bump theorem `sm_prod3_fourier_approx` on `[0, 1]^3`, with `O((1 + A)^6 / delta^3)`
   L1 norm bound and exact `(0, 0, 0)` main term when `alpha1 = alpha2 = alpha3 = 0`.
-/

namespace Cyc5Mitsui

open Complex Real Set MeasureTheory Filter Topology Finset

/-! ## Section 3: 1D Twisted Fourier Series Expansion on `[0, 1]` -/

/-- Twisted Fourier coefficient of `sm_bump a b delta` with real phase shift `alpha`:
`c_n = integral_0^1 sm_bump a b delta u * exp(-2 pi i (n + alpha) u) du`. -/
noncomputable def sm_fourierCoeff (a b δ α : ℝ) (n : ℤ) : ℂ :=
  ∫ u in (0 : ℝ)..1, (sm_bump a b δ u : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) + α) * (u : ℂ))

/-- Twisted bump function on `ℝ` using `sm_bump0`:
`f(u) = sm_bump0 a b delta u * exp(-2 pi i alpha u)`. -/
noncomputable def sm_twisted (a b δ α u : ℝ) : ℂ :=
  (sm_bump0 a b δ u : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (u : ℂ))

/-- First derivative of `sm_twisted`. -/
noncomputable def sm_twisted_d1 (a b δ α u : ℝ) : ℂ :=
  ((sm_bump0_d1 a b δ u : ℂ) + (-2 * Real.pi * Complex.I * (α : ℂ)) * (sm_bump0 a b δ u : ℂ)) *
    Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (u : ℂ))

/-- Second derivative of `sm_twisted`. -/
noncomputable def sm_twisted_d2 (a b δ α u : ℝ) : ℂ :=
  ((sm_bump0_d2 a b δ u : ℂ) +
    2 * (-2 * Real.pi * Complex.I * (α : ℂ)) * (sm_bump0_d1 a b δ u : ℂ) +
    (-2 * Real.pi * Complex.I * (α : ℂ)) ^ 2 * (sm_bump0 a b δ u : ℂ)) *
    Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (u : ℂ))

lemma sm_norm_exp_imag (r : ℝ) : ‖Complex.exp ((r : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

lemma sm_norm_exp_two_pi_I (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  have heq : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq]
  exact sm_norm_exp_imag _

lemma sm_norm_exp_neg_two_pi_I (r : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  have heq : -2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) = ((-2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq]
  exact sm_norm_exp_imag _

lemma sm_twisted_hasDerivAt (a b δ α u : ℝ) :
    HasDerivAt (sm_twisted a b δ α) (sm_twisted_d1 a b δ α u) u := by
  have h1 : HasDerivAt (fun x : ℝ => (sm_bump0 a b δ x : ℂ)) (sm_bump0_d1 a b δ u : ℂ) u :=
    (sm_bump0_hasDerivAt a b δ u).ofReal_comp
  have hlin : HasDerivAt (fun x : ℝ => -2 * Real.pi * Complex.I * (α : ℂ) * (x : ℂ))
      (-2 * Real.pi * Complex.I * (α : ℂ)) u := by
    have h := (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul
      (-2 * Real.pi * Complex.I * (α : ℂ))
    simpa [mul_one] using h
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (x : ℂ)))
      (Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (u : ℂ)) *
        (-2 * Real.pi * Complex.I * (α : ℂ))) u :=
    hlin.cexp
  have hmul := h1.mul hexp
  have hval : (sm_bump0_d1 a b δ u : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (u : ℂ)) +
      (sm_bump0 a b δ u : ℂ) *
        (Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (u : ℂ)) *
          (-2 * Real.pi * Complex.I * (α : ℂ))) = sm_twisted_d1 a b δ α u := by
    unfold sm_twisted_d1; ring
  rw [hval] at hmul
  exact hmul

lemma sm_twisted_d1_hasDerivAt (a b δ α u : ℝ) :
    HasDerivAt (sm_twisted_d1 a b δ α) (sm_twisted_d2 a b δ α u) u := by
  have h1 : HasDerivAt (fun x : ℝ => (sm_bump0_d1 a b δ x : ℂ)) (sm_bump0_d2 a b δ u : ℂ) u :=
    (sm_bump0_d1_hasDerivAt a b δ u).ofReal_comp
  have h2 : HasDerivAt (fun x : ℝ => (sm_bump0 a b δ x : ℂ)) (sm_bump0_d1 a b δ u : ℂ) u :=
    (sm_bump0_hasDerivAt a b δ u).ofReal_comp
  have hleft : HasDerivAt
      (fun x : ℝ => (sm_bump0_d1 a b δ x : ℂ) +
        (-2 * Real.pi * Complex.I * (α : ℂ)) * (sm_bump0 a b δ x : ℂ))
      ((sm_bump0_d2 a b δ u : ℂ) +
        (-2 * Real.pi * Complex.I * (α : ℂ)) * (sm_bump0_d1 a b δ u : ℂ)) u :=
    h1.add (h2.const_mul _)
  have hlin : HasDerivAt (fun x : ℝ => -2 * Real.pi * Complex.I * (α : ℂ) * (x : ℂ))
      (-2 * Real.pi * Complex.I * (α : ℂ)) u := by
    have h := (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul
      (-2 * Real.pi * Complex.I * (α : ℂ))
    simpa [mul_one] using h
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (x : ℂ)))
      (Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (u : ℂ)) *
        (-2 * Real.pi * Complex.I * (α : ℂ))) u :=
    hlin.cexp
  have hmul := hleft.mul hexp
  have hval : ((sm_bump0_d2 a b δ u : ℂ) +
      (-2 * Real.pi * Complex.I * (α : ℂ)) * (sm_bump0_d1 a b δ u : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (u : ℂ)) +
      ((sm_bump0_d1 a b δ u : ℂ) +
        (-2 * Real.pi * Complex.I * (α : ℂ)) * (sm_bump0 a b δ u : ℂ)) *
        (Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (u : ℂ)) *
          (-2 * Real.pi * Complex.I * (α : ℂ))) = sm_twisted_d2 a b δ α u := by
    unfold sm_twisted_d2; ring
  rw [hval] at hmul
  exact hmul

lemma sm_twisted_d1_continuous (a b δ α : ℝ) : Continuous (sm_twisted_d1 a b δ α) := by
  unfold sm_twisted_d1
  have h0 : Continuous (fun x : ℝ => (sm_bump0 a b δ x : ℂ)) :=
    Complex.continuous_ofReal.comp (sm_bump0_continuous a b δ)
  have h1 : Continuous (fun x : ℝ => (sm_bump0_d1 a b δ x : ℂ)) :=
    Complex.continuous_ofReal.comp (sm_bump0_d1_continuous a b δ)
  have hexp : Continuous (fun x : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (x : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  exact (h1.add (continuous_const.mul h0)).mul hexp

lemma sm_twisted_d2_continuous (a b δ α : ℝ) : Continuous (sm_twisted_d2 a b δ α) := by
  unfold sm_twisted_d2
  have h0 : Continuous (fun x : ℝ => (sm_bump0 a b δ x : ℂ)) :=
    Complex.continuous_ofReal.comp (sm_bump0_continuous a b δ)
  have h1 : Continuous (fun x : ℝ => (sm_bump0_d1 a b δ x : ℂ)) :=
    Complex.continuous_ofReal.comp (sm_bump0_d1_continuous a b δ)
  have h2 : Continuous (fun x : ℝ => (sm_bump0_d2 a b δ x : ℂ)) :=
    Complex.continuous_ofReal.comp (sm_bump0_d2_continuous a b δ)
  have hexp : Continuous (fun x : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (x : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  exact ((h2.add (continuous_const.mul h1)).add (continuous_const.mul h0)).mul hexp

lemma sm_twisted_d2_norm_le {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (α u : ℝ) :
    ‖sm_twisted_d2 a b δ α u‖ ≤ 40 * (1 + |α|) ^ 2 / δ ^ 2 := by
  unfold sm_twisted_d2
  rw [norm_mul]
  have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (u : ℂ))‖ = 1 := by
    have heq : -2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (u : ℂ) =
        -2 * Real.pi * Complex.I * ((α * u : ℝ) : ℂ) := by push_cast; ring
    rw [heq]
    exact sm_norm_exp_neg_two_pi_I (α * u)
  rw [hexp, mul_one]
  set c : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (α : ℂ)
  have hc : ‖c‖ = 2 * Real.pi * |α| := by
    dsimp [c]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_assoc]
  have h0 : ‖(sm_bump0 a b δ u : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sm_bump0_nonneg hab hδ u)]
    exact sm_bump0_le_one a b δ u
  have h1 : ‖(sm_bump0_d1 a b δ u : ℂ)‖ ≤ 15 / (8 * δ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact sm_bump0_d1_abs_le hab hδ u
  have h2 : ‖(sm_bump0_d2 a b δ u : ℂ)‖ ≤ 10 / δ ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact sm_bump0_d2_abs_le hab hδ u
  have htri : ‖(sm_bump0_d2 a b δ u : ℂ) +
      2 * c * (sm_bump0_d1 a b δ u : ℂ) + c ^ 2 * (sm_bump0 a b δ u : ℂ)‖ ≤
      10 / δ ^ 2 + 2 * (2 * Real.pi * |α|) * (15 / (8 * δ)) + (2 * Real.pi * |α|) ^ 2 * 1 := by
    calc _ ≤ ‖(sm_bump0_d2 a b δ u : ℂ) + 2 * c * (sm_bump0_d1 a b δ u : ℂ)‖ +
            ‖c ^ 2 * (sm_bump0 a b δ u : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖(sm_bump0_d2 a b δ u : ℂ)‖ + ‖2 * c * (sm_bump0_d1 a b δ u : ℂ)‖ +
            ‖c ^ 2 * (sm_bump0 a b δ u : ℂ)‖ := by gcongr; exact norm_add_le _ _
      _ = ‖(sm_bump0_d2 a b δ u : ℂ)‖ +
            2 * ‖c‖ * ‖(sm_bump0_d1 a b δ u : ℂ)‖ +
            ‖c‖ ^ 2 * ‖(sm_bump0 a b δ u : ℂ)‖ := by
          simp only [norm_mul, norm_pow, Complex.norm_ofNat]
      _ = ‖(sm_bump0_d2 a b δ u : ℂ)‖ +
            2 * (2 * Real.pi * |α|) * ‖(sm_bump0_d1 a b δ u : ℂ)‖ +
            (2 * Real.pi * |α|) ^ 2 * ‖(sm_bump0 a b δ u : ℂ)‖ := by rw [hc]
      _ ≤ _ := by gcongr
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpi_sq : Real.pi ^ 2 < 10 := by nlinarith
  have hδsq : δ ^ 2 ≤ δ := by nlinarith
  have hδsq1 : δ ^ 2 ≤ 1 := by nlinarith
  have hinv1 : 1 / δ ≤ 1 / δ ^ 2 := one_div_le_one_div_of_le (by positivity) hδsq
  have hinv2 : (1 : ℝ) ≤ 1 / δ ^ 2 := (one_le_div (by positivity)).mpr hδsq1
  calc _ ≤ 10 / δ ^ 2 + 2 * (2 * Real.pi * |α|) * (15 / (8 * δ)) + (2 * Real.pi * |α|) ^ 2 * 1 := htri
    _ = 10 * (1 / δ ^ 2) + (15 * Real.pi / 2 * |α|) * (1 / δ) + (4 * Real.pi ^ 2 * |α| ^ 2) * 1 := by
        ring
    _ ≤ 10 * (1 / δ ^ 2) + (15 * Real.pi / 2 * |α|) * (1 / δ ^ 2) +
          (4 * Real.pi ^ 2 * |α| ^ 2) * (1 / δ ^ 2) := by gcongr
    _ = (10 + 15 * Real.pi / 2 * |α| + 4 * Real.pi ^ 2 * |α| ^ 2) / δ ^ 2 := by ring
    _ ≤ 40 * (1 + |α|) ^ 2 / δ ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have ha : 0 ≤ |α| := abs_nonneg α
        have ha2 : 0 ≤ |α| ^ 2 := sq_nonneg |α|
        nlinarith

/-- Relate `sm_fourierCoeff` to Mathlib's `fourierCoeffOn` of `sm_twisted` on `[0, 1]`. -/
lemma sm_fourierCoeff_eq_fourierCoeffOn {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (ha0 : 0 ≤ a - δ) (hb1 : b + δ ≤ 1) (α : ℝ) (n : ℤ) :
    sm_fourierCoeff a b δ α n = fourierCoeffOn zero_lt_one (sm_twisted a b δ α) n := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, smul_eq_mul, sm_fourierCoeff]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le zero_le_one] at hu
  dsimp only
  rw [sm_bump_eq_bump0_unit hab hδ ha0 hb1 hu.1 hu.2, sm_twisted, fourier_coe_apply]
  simp only [sub_zero, Complex.ofReal_one, div_one]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Uniform trivial bound `‖sm_fourierCoeff a b delta alpha n‖ ≤ 1`. -/
lemma sm_fourierCoeff_norm_le_one {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (α : ℝ) (n : ℤ) :
    ‖sm_fourierCoeff a b δ α n‖ ≤ 1 := by
  unfold sm_fourierCoeff
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
    (f := fun u : ℝ => (sm_bump a b δ u : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) + α) * (u : ℂ)))
    (fun u _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sm_bump_nonneg hab hδ u)]
      have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) + α) * (u : ℂ))‖ = 1 := by
        have heq : -2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + α) * (u : ℂ) =
            -2 * Real.pi * Complex.I * ((((n : ℝ) + α) * u : ℝ) : ℂ) := by push_cast; ring
        rw [heq]; exact sm_norm_exp_neg_two_pi_I _
      rw [hexp, mul_one]
      exact sm_bump_le_one a b δ u)
  simpa using hbd

/-- Sharp `O((1 + |alpha|)^2 / (delta^2 * n^2))` decay for nonzero modes `n ≠ 0` via two
integrations by parts. -/
lemma sm_fourierCoeff_decay_ne_zero {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (ha0 : 0 ≤ a - δ) (hb1 : b + δ ≤ 1) (α : ℝ) {n : ℤ} (hn : n ≠ 0) :
    ‖sm_fourierCoeff a b δ α n‖ ≤ 2 * (1 + |α|) ^ 2 / (δ ^ 2 * (n : ℝ) ^ 2) := by
  have hδ1 : δ ≤ 1 := by linarith
  rw [sm_fourierCoeff_eq_fourierCoeffOn hab hδ ha0 hb1 α n]
  have hstep1 := fourierCoeffOn_of_hasDerivAt zero_lt_one hn
    (fun x _ => sm_twisted_hasDerivAt a b δ α x)
    ((sm_twisted_d1_continuous a b δ α).intervalIntegrable 0 1)
  have hstep2 := fourierCoeffOn_of_hasDerivAt zero_lt_one hn
    (fun x _ => sm_twisted_d1_hasDerivAt a b δ α x)
    ((sm_twisted_d2_continuous a b δ α).intervalIntegrable 0 1)
  have hf0 : sm_twisted a b δ α 0 = 0 := by
    simp [sm_twisted, sm_bump0_eq_zero_left hab hδ ha0]
  have hf1 : sm_twisted a b δ α 1 = 0 := by
    simp [sm_twisted, sm_bump0_eq_zero_right hab hδ hb1]
  have hf'0 : sm_twisted_d1 a b δ α 0 = 0 := by
    simp [sm_twisted_d1, sm_bump0_eq_zero_left hab hδ ha0, sm_bump0_d1_eq_zero_left hab hδ ha0]
  have hf'1 : sm_twisted_d1 a b δ α 1 = 0 := by
    simp [sm_twisted_d1, sm_bump0_eq_zero_right hab hδ hb1, sm_bump0_d1_eq_zero_right hab hδ hb1]
  rw [hf0, hf1, sub_self, mul_zero, zero_sub] at hstep1
  rw [hf'0, hf'1, sub_self, mul_zero, zero_sub] at hstep2
  simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_zero, one_mul] at hstep1 hstep2
  rw [hstep1, hstep2]
  have hcoeff : ‖(1 / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ))) *
      (-(1 / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
        -fourierCoeffOn zero_lt_one (sm_twisted_d2 a b δ α) n))‖ =
      (1 / (4 * Real.pi ^ 2 * (n : ℝ) ^ 2)) *
        ‖fourierCoeffOn zero_lt_one (sm_twisted_d2 a b δ α) n‖ := by
    simp only [neg_mul, norm_mul, norm_div, norm_one, norm_neg, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I,
      Complex.norm_intCast, mul_one]
    have hsq : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs _
    have hmul : (2 * Real.pi * |(n : ℝ)|) * (2 * Real.pi * |(n : ℝ)|) =
        4 * Real.pi ^ 2 * (n : ℝ) ^ 2 := by nlinarith
    rw [← mul_assoc, one_div_mul_one_div, hmul]
  rw [hcoeff]
  have hfc2 : ‖fourierCoeffOn zero_lt_one (sm_twisted_d2 a b δ α) n‖ ≤
      40 * (1 + |α|) ^ 2 / δ ^ 2 := by
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul, smul_eq_mul]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := 40 * (1 + |α|) ^ 2 / δ ^ 2)
      (f := fun x : ℝ => fourier (-n) (x : AddCircle (1 - 0 : ℝ)) * sm_twisted_d2 a b δ α x)
      (fun x _ => by
        rw [norm_mul, fourier_coe_apply]
        have hfour : ‖Complex.exp (2 * Real.pi * Complex.I * (-n : ℤ) * x / (1 - 0 : ℝ))‖ = 1 := by
          have heq : 2 * (Real.pi : ℂ) * Complex.I * (-n : ℤ) * (x : ℂ) / ((1 - 0 : ℝ) : ℂ) =
              2 * Real.pi * Complex.I * ((((-n : ℤ) : ℝ) * x : ℝ) : ℂ) := by push_cast; ring
          rw [heq]; exact sm_norm_exp_two_pi_I _
        rw [hfour, one_mul]
        exact sm_twisted_d2_norm_le hab hδ hδ1 α x)
    simpa [sub_zero] using hbd
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    positivity
  have hpi : 3 < Real.pi := Real.pi_gt_three
  calc (1 / (4 * Real.pi ^ 2 * (n : ℝ) ^ 2)) *
        ‖fourierCoeffOn zero_lt_one (sm_twisted_d2 a b δ α) n‖
      ≤ (1 / (4 * Real.pi ^ 2 * (n : ℝ) ^ 2)) * (40 * (1 + |α|) ^ 2 / δ ^ 2) :=
        mul_le_mul_of_nonneg_left hfc2 (by positivity)
    _ ≤ 2 * (1 + |α|) ^ 2 / (δ ^ 2 * (n : ℝ) ^ 2) := by
        have hden : 0 < 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * δ ^ 2 := by positivity
        rw [show (1 / (4 * Real.pi ^ 2 * (n : ℝ) ^ 2)) * (40 * (1 + |α|) ^ 2 / δ ^ 2) =
          (40 * (1 + |α|) ^ 2) / (4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * δ ^ 2) by ring]
        rw [div_le_div_iff₀ hden (by positivity)]
        have hnum : 40 ≤ 8 * Real.pi ^ 2 := by nlinarith
        have hfac : 0 ≤ (1 + |α|) ^ 2 * (δ ^ 2 * (n : ℝ) ^ 2) := by positivity
        nlinarith

/-- Uniform `O((1 + |alpha|)^2 / (delta^2 * (1 + |n|)^2))` decay for all `n : Z`. -/
lemma sm_fourierCoeff_decay {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (ha0 : 0 ≤ a - δ) (hb1 : b + δ ≤ 1) (α : ℝ) (n : ℤ) :
    ‖sm_fourierCoeff a b δ α n‖ ≤ 8 * (1 + |α|) ^ 2 / (δ ^ 2 * (1 + |(n : ℝ)|) ^ 2) := by
  have hδ1 : δ ≤ 1 := by linarith
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, abs_zero, add_zero, one_pow, mul_one]
    have h1 := sm_fourierCoeff_norm_le_one hab hδ α 0
    have h2 : (1 : ℝ) ≤ 8 * (1 + |α|) ^ 2 / δ ^ 2 := by
      rw [one_le_div (by positivity)]
      have hα : 1 ≤ (1 + |α|) ^ 2 := by nlinarith [abs_nonneg α]
      nlinarith
    exact h1.trans h2
  · have hdec := sm_fourierCoeff_decay_ne_zero hab hδ ha0 hb1 α hn
    have hge1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
      exact_mod_cast this
    have hsq : (1 + |(n : ℝ)|) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
      have hnsq : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs _
      nlinarith
    calc ‖sm_fourierCoeff a b δ α n‖
        ≤ 2 * (1 + |α|) ^ 2 / (δ ^ 2 * (n : ℝ) ^ 2) := hdec
      _ = 8 * (1 + |α|) ^ 2 / (δ ^ 2 * (4 * (n : ℝ) ^ 2)) := by ring
      _ ≤ 8 * (1 + |α|) ^ 2 / (δ ^ 2 * (1 + |(n : ℝ)|) ^ 2) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Summability of `‖sm_fourierCoeff a b delta alpha n‖` over `Z`. -/
lemma sm_fourierCoeff_summable {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (ha0 : 0 ≤ a - δ) (hb1 : b + δ ≤ 1) (α : ℝ) :
    Summable (fun n : ℤ => ‖sm_fourierCoeff a b δ α n‖) := by
  have hsum_nat : Summable (fun m : ℕ => 1 / (((m + 1 : ℕ) : ℝ) ^ 2)) := by
    have h0 : Summable (fun m : ℕ => 1 / ((m : ℝ) ^ 2)) := by
      simp only [one_div]
      exact Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))
    exact (summable_nat_add_iff 1).mpr h0
  have hsum_int : Summable (fun n : ℤ =>
      (8 * (1 + |α|) ^ 2 / δ ^ 2) * (1 / (1 + |(n : ℝ)|) ^ 2)) := by
    apply Summable.mul_left
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine hsum_nat.congr fun m => ?_
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), add_comm]
    · refine hsum_nat.congr fun m => ?_
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), add_comm]
  refine Summable.of_norm_bounded hsum_int fun n => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have h := sm_fourierCoeff_decay hab hδ ha0 hb1 α n
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

/-- Exact pointwise twisted Fourier expansion on `[0, 1]`:
`HasSum (fun n : Z => sm_fourierCoeff a b delta alpha n * exp(2 pi i (n + alpha) u)) (sm_bump a b delta u)`. -/
lemma sm_twisted_fourier_hasSum {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (ha0 : 0 ≤ a - δ) (hb1 : b + δ ≤ 1) (α : ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    HasSum (fun n : ℤ => sm_fourierCoeff a b δ α n *
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + α) * (u : ℂ)))
      (sm_bump a b δ u : ℂ) := by
  have hf_eq : sm_twisted a b δ α 0 = sm_twisted a b δ α (0 + 1) := by
    rw [zero_add]
    simp [sm_twisted, sm_bump0_eq_zero_left hab hδ ha0, sm_bump0_eq_zero_right hab hδ hb1]
  have hf_cont : Continuous (sm_twisted a b δ α) :=
    (Complex.continuous_ofReal.comp (sm_bump0_continuous a b δ)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hcont_lift : Continuous (AddCircle.liftIoc (1 : ℝ) 0 (sm_twisted a b δ α)) := by
    rw [AddCircle.liftIoc_eq_liftIco hf_eq]
    exact AddCircle.liftIco_continuous hf_eq hf_cont.continuousOn
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨AddCircle.liftIoc (1 : ℝ) 0 (sm_twisted a b δ α), hcont_lift⟩
  have hcoeff : ∀ n : ℤ, fourierCoeff (F : AddCircle (1 : ℝ) → ℂ) n = sm_fourierCoeff a b δ α n := by
    intro n
    rw [sm_fourierCoeff_eq_fourierCoeffOn hab hδ ha0 hb1 α n, fourierCoeffOn_eq_integral,
      fourierCoeff_eq_intervalIntegral (F : AddCircle (1 : ℝ) → ℂ) n 0]
    simp only [sub_zero, zero_add, div_one, one_smul, smul_eq_mul]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    change fourier (-n) (x : AddCircle (1 : ℝ)) * AddCircle.liftIoc (1 : ℝ) 0 (sm_twisted a b δ α) x =
      fourier (-n) (x : AddCircle (1 - 0 : ℝ)) * sm_twisted a b δ α x
    have hx' : x ∈ Set.Ioc (0 : ℝ) (0 + 1) := by rwa [zero_add]
    rw [AddCircle.liftIoc_coe_apply hx']
    have h10 : (1 - 0 : ℝ) = 1 := sub_zero 1
    rw [h10]
  have hsum : Summable (fourierCoeff (F : AddCircle (1 : ℝ) → ℂ)) := by
    have hfun : fourierCoeff (F : AddCircle (1 : ℝ) → ℂ) = sm_fourierCoeff a b δ α :=
      funext hcoeff
    rw [hfun]
    exact (sm_fourierCoeff_summable hab hδ ha0 hb1 α).of_norm
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum (u : AddCircle (1 : ℝ))
  have hFu : F (u : AddCircle (1 : ℝ)) = sm_twisted a b δ α u := by
    change AddCircle.liftIoc (1 : ℝ) 0 (sm_twisted a b δ α) (u : AddCircle (1 : ℝ)) = _
    rcases eq_or_lt_of_le hu0 with rfl | hpos
    · rw [AddCircle.liftIoc_eq_liftIco hf_eq,
        AddCircle.liftIco_coe_apply (show (0 : ℝ) ∈ Set.Ico 0 (0 + 1) by simp)]
    · rw [AddCircle.liftIoc_coe_apply (show u ∈ Set.Ioc 0 (0 + 1) by simp [hpos, hu1])]
  rw [hFu] at hpt
  have hmul := hpt.mul_right (Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (u : ℂ)))
  have hrhs : sm_twisted a b δ α u * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (u : ℂ)) =
      (sm_bump a b δ u : ℂ) := by
    rw [sm_twisted, mul_assoc, ← Complex.exp_add,
      show -2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (u : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (u : ℂ) = 0 by ring,
      Complex.exp_zero, mul_one, sm_bump_eq_bump0_unit hab hδ ha0 hb1 hu0 hu1]
  rw [hrhs] at hmul
  refine hmul.congr_fun fun n => ?_
  simp only [hcoeff n, smul_eq_mul, fourier_coe_apply, Complex.ofReal_one, div_one]
  symm
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- Pointwise `tsum` form of the twisted Fourier series on `[0, 1]`. -/
lemma sm_twisted_fourier_tsum {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (ha0 : 0 ≤ a - δ) (hb1 : b + δ ≤ 1) (α : ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (sm_bump a b δ u : ℂ) =
      ∑' n : ℤ, sm_fourierCoeff a b δ α n *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + α) * (u : ℂ)) :=
  (sm_twisted_fourier_hasSum hab hδ ha0 hb1 α hu0 hu1).tsum_eq.symm

/-- Elementary tail bound `∑_{m ≥ K + 1} 1 / m^2 ≤ 2 / (K + 1)` for all `K : ℕ`. -/
lemma sm_tail_inv_sq_le (K : ℕ) :
    ∑' m : ℕ, (1 / (((m + K + 1 : ℕ) : ℝ) ^ 2)) ≤ 2 / ((K : ℝ) + 1) := by
  have hsum : Summable (fun m : ℕ => 1 / (((m + K + 1 : ℕ) : ℝ) ^ 2)) := by
    have h0 : Summable (fun m : ℕ => 1 / ((m : ℝ) ^ 2)) := by
      simp only [one_div]
      exact Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))
    have h1 := (summable_nat_add_iff (K + 1)).mpr h0
    refine h1.congr fun m => ?_
    have heq : m + (K + 1) = m + K + 1 := by omega
    rw [heq]
  rcases K with _ | K
  · have hshift : ∑' m : ℕ, (1 / (((m + 0 + 1 : ℕ) : ℝ) ^ 2)) =
        (1 : ℝ) + ∑' m : ℕ, (1 / (((m + 2 : ℕ) : ℝ) ^ 2)) := by
      rw [hsum.tsum_eq_zero_add]
      simp only [zero_add, Nat.cast_one, one_pow, div_one]
    rw [hshift]
    have htele : ∑' m : ℕ, (1 / (((m + 2 : ℕ) : ℝ) ^ 2)) ≤ 1 := by
      have htel_sum : HasSum (fun m : ℕ => 1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ)) 1 := by
        rw [hasSum_iff_tendsto_nat_of_nonneg]
        · have hpart : ∀ N : ℕ,
              ∑ m ∈ Finset.range N, (1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ)) =
                1 - 1 / ((N + 1 : ℕ) : ℝ) := by
            intro N
            induction N with
            | zero => simp
            | succ N ih =>
              rw [Finset.sum_range_succ, ih]
              push_cast; ring
          simp_rw [hpart]
          have hlim : Tendsto (fun N : ℕ => 1 / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
            have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
            refine h.congr fun N => ?_; push_cast; rfl
          simpa using tendsto_const_nhds.sub hlim
        · intro m
          have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
          have hm2 : ((m + 1 : ℕ) : ℝ) ≤ (m + 2 : ℕ) := by exact_mod_cast Nat.le_succ (m + 1)
          exact sub_nonneg.mpr (one_div_le_one_div_of_le hm1 hm2)
      have hsum2 : Summable (fun m : ℕ => 1 / (((m + 2 : ℕ) : ℝ) ^ 2)) := by
        have h0 : Summable (fun m : ℕ => 1 / ((m : ℝ) ^ 2)) := by
          simp only [one_div]
          exact Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))
        exact (summable_nat_add_iff 2).mpr h0
      calc ∑' m : ℕ, (1 / (((m + 2 : ℕ) : ℝ) ^ 2))
          ≤ ∑' m : ℕ, (1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ)) := by
            refine hsum2.tsum_le_tsum (fun m => ?_) htel_sum.summable
            have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
            have hm2 : (0 : ℝ) < (m + 2 : ℕ) := by positivity
            have hdiff : 1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) =
                1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
              field_simp
              push_cast; ring
            rw [hdiff]
            apply one_div_le_one_div_of_le (by positivity)
            have : ((m + 1 : ℕ) : ℝ) ≤ (m + 2 : ℕ) := by exact_mod_cast Nat.le_succ (m + 1)
            nlinarith
        _ = 1 := htel_sum.tsum_eq
    calc (1 : ℝ) + ∑' m : ℕ, (1 / (((m + 2 : ℕ) : ℝ) ^ 2))
        ≤ 1 + 1 := by linarith
      _ = 2 / (((0 : ℕ) : ℝ) + 1) := by norm_num
  · have htel_sum : HasSum (fun m : ℕ =>
        1 / ((m + K + 1 : ℕ) : ℝ) - 1 / ((m + K + 2 : ℕ) : ℝ)) (1 / ((K + 1 : ℕ) : ℝ)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ N : ℕ,
            ∑ m ∈ Finset.range N, (1 / ((m + K + 1 : ℕ) : ℝ) - 1 / ((m + K + 2 : ℕ) : ℝ)) =
              1 / ((K + 1 : ℕ) : ℝ) - 1 / ((N + K + 1 : ℕ) : ℝ) := by
          intro N
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast; ring
        simp_rw [hpart]
        have hlim : Tendsto (fun N : ℕ => 1 / ((N + K + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
          have h0 : Tendsto (fun N : ℕ => 1 / (((N : ℝ) + 1))) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          have hcomp := h0.comp (tendsto_add_atTop_nat K)
          refine hcomp.congr fun N => ?_
          dsimp only [Function.comp_def]; push_cast; ring
        simpa using tendsto_const_nhds.sub hlim
      · intro m
        have hm1 : (0 : ℝ) < (m + K + 1 : ℕ) := by positivity
        have hm2 : ((m + K + 1 : ℕ) : ℝ) ≤ (m + K + 2 : ℕ) := by
          exact_mod_cast Nat.le_succ (m + K + 1)
        exact sub_nonneg.mpr (one_div_le_one_div_of_le hm1 hm2)
    have hle : ∑' m : ℕ, (1 / (((m + (K + 1) + 1 : ℕ) : ℝ) ^ 2)) ≤ 1 / ((K + 1 : ℕ) : ℝ) := by
      rw [← htel_sum.tsum_eq]
      refine hsum.tsum_le_tsum (fun m => ?_) htel_sum.summable
      have hm1 : (0 : ℝ) < (m + K + 1 : ℕ) := by positivity
      have hm2 : (0 : ℝ) < (m + K + 2 : ℕ) := by positivity
      have hdiff : 1 / ((m + K + 1 : ℕ) : ℝ) - 1 / ((m + K + 2 : ℕ) : ℝ) =
          1 / (((m + K + 1 : ℕ) : ℝ) * ((m + K + 2 : ℕ) : ℝ)) := by
        field_simp
        push_cast; ring
      rw [hdiff]
      apply one_div_le_one_div_of_le (by positivity)
      have heq : ((m + (K + 1) + 1 : ℕ) : ℝ) = ((m + K + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [heq]
      have hlt : ((m + K + 1 : ℕ) : ℝ) ≤ (m + K + 2 : ℕ) := by
        exact_mod_cast Nat.le_succ (m + K + 1)
      nlinarith
    calc ∑' m : ℕ, (1 / (((m + (K + 1) + 1 : ℕ) : ℝ) ^ 2))
        ≤ 1 / ((K + 1 : ℕ) : ℝ) := hle
      _ ≤ 2 / (((K + 1 : ℕ) : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast
          have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
          linarith

/-- Tail L1 sum of `sm_fourierCoeff` outside `Finset.Icc (-K) K`. -/
lemma sm_fourierCoeff_tail_l1 {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (ha0 : 0 ≤ a - δ) (hb1 : b + δ ≤ 1) (α : ℝ) (K : ℕ) :
    ∑' n : ((Finset.Icc (-(K : ℤ)) K : Set ℤ)ᶜ : Set ℤ),
        ‖sm_fourierCoeff a b δ α n‖ ≤
      8 * (1 + |α|) ^ 2 / (δ ^ 2 * ((K : ℝ) + 1)) := by
  have hsumm : Summable (fun n : ℤ => ‖sm_fourierCoeff a b δ α n‖) :=
    sm_fourierCoeff_summable hab hδ ha0 hb1 α
  have hpos_sum : Summable (fun m : ℕ => ‖sm_fourierCoeff a b δ α ((m + K + 1 : ℕ) : ℤ)‖) := by
    have hnat : Summable (fun m : ℕ => ‖sm_fourierCoeff a b δ α (m : ℤ)‖) :=
      (summable_int_iff_summable_nat_and_neg.mp hsumm).1
    have h1 := (summable_nat_add_iff (K + 1)).mpr hnat
    refine h1.congr fun m => ?_
    have heq : m + (K + 1) = m + K + 1 := by omega
    rw [heq]
  have hneg_sum : Summable (fun m : ℕ => ‖sm_fourierCoeff a b δ α (-((m + K + 1 : ℕ) : ℤ))‖) := by
    have hnat : Summable (fun m : ℕ => ‖sm_fourierCoeff a b δ α (-(m : ℤ))‖) :=
      (summable_int_iff_summable_nat_and_neg.mp hsumm).2
    have h1 := (summable_nat_add_iff (K + 1)).mpr hnat
    refine h1.congr fun m => ?_
    have heq : m + (K + 1) = m + K + 1 := by omega
    rw [heq]
  let e : ℕ ⊕ ℕ ≃ ((Finset.Icc (-(K : ℤ)) K : Set ℤ)ᶜ : Set ℤ) :=
    { toFun := fun s => match s with
        | Sum.inl m => ⟨((m + K + 1 : ℕ) : ℤ), by simp⟩
        | Sum.inr m => ⟨-((m + K + 1 : ℕ) : ℤ), by simp; omega⟩
      invFun := fun ⟨n, _⟩ =>
        if 0 < n then Sum.inl (Int.toNat (n - K - 1))
        else Sum.inr (Int.toNat (-n - K - 1))
      left_inv := fun s => by
        cases s with
        | inl m =>
          simp only [show (0 : ℤ) < ((m + K + 1 : ℕ) : ℤ) by omega, ↓reduceIte]
          congr 1; omega
        | inr m =>
          simp only [show ¬((0 : ℤ) < -((m + K + 1 : ℕ) : ℤ)) by omega, ↓reduceIte]
          congr 1; omega
      right_inv := fun ⟨n, hn⟩ => by
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc, not_and_or, not_le] at hn
        by_cases h : 0 < n
        · simp only [h, ↓reduceIte]; ext; dsimp; omega
        · simp only [h, ↓reduceIte]; ext; dsimp; omega }
  have hrew : ∑' n : ((Finset.Icc (-(K : ℤ)) K : Set ℤ)ᶜ : Set ℤ),
        ‖sm_fourierCoeff a b δ α n‖ =
      (∑' m : ℕ, ‖sm_fourierCoeff a b δ α ((m + K + 1 : ℕ) : ℤ)‖) +
      (∑' m : ℕ, ‖sm_fourierCoeff a b δ α (-((m + K + 1 : ℕ) : ℤ))‖) := by
    rw [← e.tsum_eq]
    exact Summable.tsum_sum hpos_sum hneg_sum
  rw [hrew]
  have hsum_inv : Summable (fun m : ℕ =>
      (2 * (1 + |α|) ^ 2 / δ ^ 2) * (1 / (((m + K + 1 : ℕ) : ℝ) ^ 2))) := by
    apply Summable.mul_left
    have h0 : Summable (fun m : ℕ => 1 / ((m : ℝ) ^ 2)) := by
      simp only [one_div]
      exact Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))
    have h1 := (summable_nat_add_iff (K + 1)).mpr h0
    refine h1.congr fun m => ?_
    have heq : m + (K + 1) = m + K + 1 := by omega
    rw [heq]
  have hpos_le : ∑' m : ℕ, ‖sm_fourierCoeff a b δ α ((m + K + 1 : ℕ) : ℤ)‖ ≤
      (2 * (1 + |α|) ^ 2 / δ ^ 2) * (∑' m : ℕ, 1 / (((m + K + 1 : ℕ) : ℝ) ^ 2)) := by
    rw [← tsum_mul_left]
    refine hpos_sum.tsum_le_tsum (fun m => ?_) hsum_inv
    have hn : ((m + K + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have h := sm_fourierCoeff_decay_ne_zero hab hδ ha0 hb1 α hn
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h
  have hneg_le : ∑' m : ℕ, ‖sm_fourierCoeff a b δ α (-((m + K + 1 : ℕ) : ℤ))‖ ≤
      (2 * (1 + |α|) ^ 2 / δ ^ 2) * (∑' m : ℕ, 1 / (((m + K + 1 : ℕ) : ℝ) ^ 2)) := by
    rw [← tsum_mul_left]
    refine hneg_sum.tsum_le_tsum (fun m => ?_) hsum_inv
    have hn : -((m + K + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have h := sm_fourierCoeff_decay_ne_zero hab hδ ha0 hb1 α hn
    rw [Int.cast_neg, neg_sq] at h
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h
  calc (∑' m : ℕ, ‖sm_fourierCoeff a b δ α ((m + K + 1 : ℕ) : ℤ)‖) +
        (∑' m : ℕ, ‖sm_fourierCoeff a b δ α (-((m + K + 1 : ℕ) : ℤ))‖)
      ≤ 2 * ((2 * (1 + |α|) ^ 2 / δ ^ 2) * (∑' m : ℕ, 1 / (((m + K + 1 : ℕ) : ℝ) ^ 2))) := by
        linarith
    _ ≤ 2 * ((2 * (1 + |α|) ^ 2 / δ ^ 2) * (2 / ((K : ℝ) + 1))) := by
        gcongr
        exact sm_tail_inv_sq_le K
    _ = 8 * (1 + |α|) ^ 2 / (δ ^ 2 * ((K : ℝ) + 1)) := by field_simp; ring

/-- Truncated 1D twisted Fourier series approximation error on `[0, 1]`. -/
lemma sm_twisted_fourier_trunc_bound {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (ha0 : 0 ≤ a - δ) (hb1 : b + δ ≤ 1) (α : ℝ) (K : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ‖(sm_bump a b δ u : ℂ) -
      ∑ n ∈ Finset.Icc (-(K : ℤ)) K, sm_fourierCoeff a b δ α n *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + α) * (u : ℂ))‖ ≤
      8 * (1 + |α|) ^ 2 / (δ ^ 2 * ((K : ℝ) + 1)) := by
  let g : ℤ → ℂ := fun n => sm_fourierCoeff a b δ α n *
    Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + α) * (u : ℂ))
  have hgnorm : ∀ n : ℤ, ‖g n‖ = ‖sm_fourierCoeff a b δ α n‖ := by
    intro n
    dsimp [g]
    rw [norm_mul]
    have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + α) * (u : ℂ))‖ = 1 := by
      have heq : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + α) * (u : ℂ) =
          2 * Real.pi * Complex.I * ((((n : ℝ) + α) * u : ℝ) : ℂ) := by push_cast; ring
      rw [heq]; exact sm_norm_exp_two_pi_I _
    rw [hexp, mul_one]
  have hhas : HasSum g (sm_bump a b δ u : ℂ) := sm_twisted_fourier_hasSum hab hδ ha0 hb1 α hu0 hu1
  have hgsumm : Summable g := hhas.summable
  have hdiff : (sm_bump a b δ u : ℂ) - ∑ n ∈ Finset.Icc (-(K : ℤ)) K, g n =
      ∑' n : ((Finset.Icc (-(K : ℤ)) K : Set ℤ)ᶜ : Set ℤ), g n := by
    rw [← hhas.tsum_eq]
    have hsplit := hgsumm.sum_add_tsum_compl (s := Finset.Icc (-(K : ℤ)) K)
    exact (eq_sub_of_add_eq' hsplit).symm
  rw [hdiff]
  have hcomp_summ : Summable (fun n : ((Finset.Icc (-(K : ℤ)) K : Set ℤ)ᶜ : Set ℤ) => ‖g n‖) := by
    simp_rw [hgnorm]
    exact (sm_fourierCoeff_summable hab hδ ha0 hb1 α).subtype _
  calc ‖∑' n : ((Finset.Icc (-(K : ℤ)) K : Set ℤ)ᶜ : Set ℤ), g n‖
      ≤ ∑' n : ((Finset.Icc (-(K : ℤ)) K : Set ℤ)ᶜ : Set ℤ), ‖g n‖ := norm_tsum_le_tsum_norm hcomp_summ
    _ = ∑' n : ((Finset.Icc (-(K : ℤ)) K : Set ℤ)ᶜ : Set ℤ), ‖sm_fourierCoeff a b δ α n‖ := by
        simp_rw [hgnorm]
    _ ≤ 8 * (1 + |α|) ^ 2 / (δ ^ 2 * ((K : ℝ) + 1)) :=
        sm_fourierCoeff_tail_l1 hab hδ ha0 hb1 α K

/-- Total L1 norm bound `∑' n : Z, ‖sm_fourierCoeff a b delta alpha n‖ ≤ 11 * (1 + |alpha|)^2 / delta`. -/
lemma sm_fourierCoeff_l1_tsum_le {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (ha0 : 0 ≤ a - δ) (hb1 : b + δ ≤ 1) (α : ℝ) :
    ∑' n : ℤ, ‖sm_fourierCoeff a b δ α n‖ ≤ 11 * (1 + |α|) ^ 2 / δ := by
  set M : ℕ := ⌊1 / δ⌋₊
  have hsumm := sm_fourierCoeff_summable hab hδ ha0 hb1 α
  rw [← hsumm.sum_add_tsum_compl (s := Finset.Icc (-(M : ℤ)) M)]
  have hhead : ∑ n ∈ Finset.Icc (-(M : ℤ)) M, ‖sm_fourierCoeff a b δ α n‖ ≤ 3 / δ := by
    calc ∑ n ∈ Finset.Icc (-(M : ℤ)) M, ‖sm_fourierCoeff a b δ α n‖
        ≤ ∑ _n ∈ Finset.Icc (-(M : ℤ)) M, (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => sm_fourierCoeff_norm_le_one hab hδ α n
      _ = ((Finset.Icc (-(M : ℤ)) M).card : ℝ) := by simp
      _ = 2 * (M : ℝ) + 1 := by
          rw [Int.card_Icc]
          have : (M : ℤ) + 1 - -(M : ℤ) = (2 * M + 1 : ℕ) := by push_cast; ring
          rw [this, Int.toNat_natCast]
          push_cast; ring
      _ ≤ 2 * (1 / δ) + 1 := by
          have hM : (M : ℝ) ≤ 1 / δ := Nat.floor_le (by positivity)
          linarith
      _ ≤ 3 / δ := by
          have hδ1 : δ ≤ 1 := by linarith
          have h1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ).mpr hδ1
          have hsum3 : 2 * (1 / δ) + 1 / δ = 3 / δ := by ring
          linarith
  have htail : ∑' n : ((Finset.Icc (-(M : ℤ)) M : Set ℤ)ᶜ : Set ℤ),
        ‖sm_fourierCoeff a b δ α n‖ ≤
      8 * (1 + |α|) ^ 2 / δ := by
    have hlt : 1 / δ < (M : ℝ) + 1 := Nat.lt_floor_add_one (1 / δ)
    calc ∑' n : ((Finset.Icc (-(M : ℤ)) M : Set ℤ)ᶜ : Set ℤ), ‖sm_fourierCoeff a b δ α n‖
        ≤ 8 * (1 + |α|) ^ 2 / (δ ^ 2 * ((M : ℝ) + 1)) :=
          sm_fourierCoeff_tail_l1 hab hδ ha0 hb1 α M
      _ ≤ 8 * (1 + |α|) ^ 2 / (δ ^ 2 * (1 / δ)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hlt.le (by positivity)
      _ = 8 * (1 + |α|) ^ 2 / δ := by field_simp
  have hα : (1 : ℝ) ≤ (1 + |α|) ^ 2 := by nlinarith [abs_nonneg α]
  have h3 : 3 / δ ≤ 3 * (1 + |α|) ^ 2 / δ := by
    apply div_le_div_of_nonneg_right _ hδ.le
    linarith
  have h11 : 3 * (1 + |α|) ^ 2 / δ + 8 * (1 + |α|) ^ 2 / δ = 11 * (1 + |α|) ^ 2 / δ := by ring
  linarith

/-- Finite L1 norm bound over `Finset.Icc (-K) K`. -/
lemma sm_fourierCoeff_l1_bound {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (ha0 : 0 ≤ a - δ) (hb1 : b + δ ≤ 1) (α : ℝ) (K : ℕ) :
    ∑ n ∈ Finset.Icc (-(K : ℤ)) K, ‖sm_fourierCoeff a b δ α n‖ ≤ 11 * (1 + |α|) ^ 2 / δ := by
  have hsumm := sm_fourierCoeff_summable hab hδ ha0 hb1 α
  have hle : ∑ n ∈ Finset.Icc (-(K : ℤ)) K, ‖sm_fourierCoeff a b δ α n‖ ≤
      ∑' n : ℤ, ‖sm_fourierCoeff a b δ α n‖ :=
    hsumm.sum_le_tsum _ (fun _ _ => norm_nonneg _)
  exact hle.trans (sm_fourierCoeff_l1_tsum_le hab hδ ha0 hb1 α)

/-- Explicit `n = 0` coefficient when `alpha = 0`: equals the real integral `(b - a) + delta`. -/
lemma sm_fourierCoeff_zero_eq {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hlen : b - a + 2 * δ ≤ 1) :
    sm_fourierCoeff a b δ 0 0 = (((b - a) + δ : ℝ) : ℂ) := by
  unfold sm_fourierCoeff
  simp only [Int.cast_zero, Complex.ofReal_zero, add_zero, mul_zero, zero_mul, Complex.exp_zero,
    mul_one]
  rw [intervalIntegral.integral_ofReal, sm_bump_integral hab hδ hlen]

/-! ## Section 4: 3D Product Bump Fourier Expansion on `[0, 1]^3` -/

/-- Product 3D twisted Fourier coefficient on `T^3`. -/
noncomputable def sm_fourierCoeff3 (a1 b1 a2 b2 a3 b3 δ α1 α2 α3 : ℝ) (m k1 k2 : ℤ) : ℂ :=
  sm_fourierCoeff a1 b1 δ α1 m *
    sm_fourierCoeff a2 b2 δ α2 k1 *
    sm_fourierCoeff a3 b3 δ α3 k2

/-- Truncated 3D twisted Fourier polynomial on `[0, 1]^3`. -/
noncomputable def sm_fourierPoly3 (a1 b1 a2 b2 a3 b3 δ α1 α2 α3 : ℝ) (K : ℕ)
    (u1 u2 u3 : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(K : ℤ)) K,
    ∑ k1 ∈ Finset.Icc (-(K : ℤ)) K,
      ∑ k2 ∈ Finset.Icc (-(K : ℤ)) K,
        sm_fourierCoeff3 a1 b1 a2 b2 a3 b3 δ α1 α2 α3 m k1 k2 *
          Complex.exp (2 * Real.pi * Complex.I *
            (((m : ℂ) + α1) * (u1 : ℂ) + ((k1 : ℂ) + α2) * (u2 : ℂ) +
              ((k2 : ℂ) + α3) * (u3 : ℂ)))

lemma sm_fourierPoly3_eq_prod (a1 b1 a2 b2 a3 b3 δ α1 α2 α3 : ℝ) (K : ℕ)
    (u1 u2 u3 : ℝ) :
    sm_fourierPoly3 a1 b1 a2 b2 a3 b3 δ α1 α2 α3 K u1 u2 u3 =
      (∑ m ∈ Finset.Icc (-(K : ℤ)) K, sm_fourierCoeff a1 b1 δ α1 m *
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) + α1) * (u1 : ℂ))) *
      (∑ k1 ∈ Finset.Icc (-(K : ℤ)) K, sm_fourierCoeff a2 b2 δ α2 k1 *
        Complex.exp (2 * Real.pi * Complex.I * ((k1 : ℂ) + α2) * (u2 : ℂ))) *
      (∑ k2 ∈ Finset.Icc (-(K : ℤ)) K, sm_fourierCoeff a3 b3 δ α3 k2 *
        Complex.exp (2 * Real.pi * Complex.I * ((k2 : ℂ) + α3) * (u3 : ℂ))) := by
  unfold sm_fourierPoly3 sm_fourierCoeff3
  set S := Finset.Icc (-(K : ℤ)) K
  set f1 : ℤ → ℂ := fun m => sm_fourierCoeff a1 b1 δ α1 m *
    Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) + α1) * (u1 : ℂ))
  set f2 : ℤ → ℂ := fun k1 => sm_fourierCoeff a2 b2 δ α2 k1 *
    Complex.exp (2 * Real.pi * Complex.I * ((k1 : ℂ) + α2) * (u2 : ℂ))
  set f3 : ℤ → ℂ := fun k2 => sm_fourierCoeff a3 b3 δ α3 k2 *
    Complex.exp (2 * Real.pi * Complex.I * ((k2 : ℂ) + α3) * (u3 : ℂ))
  have hprod : (∑ m ∈ S, f1 m) * (∑ k1 ∈ S, f2 k1) * (∑ k2 ∈ S, f3 k2) =
      ∑ m ∈ S, ∑ k1 ∈ S, ∑ k2 ∈ S, f1 m * f2 k1 * f3 k2 := by
    rw [mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k2 _ => ?_
    ring
  rw [hprod]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k1 _ =>
    Finset.sum_congr rfl fun k2 _ => ?_
  dsimp only [f1, f2, f3]
  have hexp : Complex.exp (2 * Real.pi * Complex.I *
      (((m : ℂ) + α1) * (u1 : ℂ) + ((k1 : ℂ) + α2) * (u2 : ℂ) +
        ((k2 : ℂ) + α3) * (u3 : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) + α1) * (u1 : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((k1 : ℂ) + α2) * (u2 : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((k2 : ℂ) + α3) * (u3 : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  rw [hexp]; ring

/-- Unconditional 3D product bump approximation bound. -/
lemma sm_prod3_fourier_approx_general
    {a1 b1 a2 b2 a3 b3 δ : ℝ} (hδ : 0 < δ)
    (h1ab : a1 ≤ b1) (h1l : 0 ≤ a1 - δ) (h1r : b1 + δ ≤ 1)
    (h2ab : a2 ≤ b2) (h2l : 0 ≤ a2 - δ) (h2r : b2 + δ ≤ 1)
    (h3ab : a3 ≤ b3) (h3l : 0 ≤ a3 - δ) (h3r : b3 + δ ≤ 1)
    (α1 α2 α3 : ℝ) (K : ℕ)
    {u1 u2 u3 : ℝ} (hu1l : 0 ≤ u1) (hu1r : u1 ≤ 1)
    (hu2l : 0 ≤ u2) (hu2r : u2 ≤ 1) (hu3l : 0 ≤ u3) (hu3r : u3 ≤ 1) :
    let E1 := 8 * (1 + |α1|) ^ 2 / (δ ^ 2 * ((K : ℝ) + 1))
    let E2 := 8 * (1 + |α2|) ^ 2 / (δ ^ 2 * ((K : ℝ) + 1))
    let E3 := 8 * (1 + |α3|) ^ 2 / (δ ^ 2 * ((K : ℝ) + 1))
    ‖((sm_bump a1 b1 δ u1 * sm_bump a2 b2 δ u2 * sm_bump a3 b3 δ u3 : ℝ) : ℂ) -
      sm_fourierPoly3 a1 b1 a2 b2 a3 b3 δ α1 α2 α3 K u1 u2 u3‖ ≤
      E1 + (1 + E1) * E2 + (1 + E1) * (1 + E2) * E3 := by
  intro E1 E2 E3
  rw [sm_fourierPoly3_eq_prod]
  set B1 : ℂ := (sm_bump a1 b1 δ u1 : ℂ)
  set B2 : ℂ := (sm_bump a2 b2 δ u2 : ℂ)
  set B3 : ℂ := (sm_bump a3 b3 δ u3 : ℂ)
  set S1 : ℂ := ∑ m ∈ Finset.Icc (-(K : ℤ)) K, sm_fourierCoeff a1 b1 δ α1 m *
    Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) + α1) * (u1 : ℂ))
  set S2 : ℂ := ∑ k1 ∈ Finset.Icc (-(K : ℤ)) K, sm_fourierCoeff a2 b2 δ α2 k1 *
    Complex.exp (2 * Real.pi * Complex.I * ((k1 : ℂ) + α2) * (u2 : ℂ))
  set S3 : ℂ := ∑ k2 ∈ Finset.Icc (-(K : ℤ)) K, sm_fourierCoeff a3 b3 δ α3 k2 *
    Complex.exp (2 * Real.pi * Complex.I * ((k2 : ℂ) + α3) * (u3 : ℂ))
  have hB1 : ‖B1‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sm_bump_nonneg h1ab hδ u1)]
    exact sm_bump_le_one a1 b1 δ u1
  have hB2 : ‖B2‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sm_bump_nonneg h2ab hδ u2)]
    exact sm_bump_le_one a2 b2 δ u2
  have hB3 : ‖B3‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sm_bump_nonneg h3ab hδ u3)]
    exact sm_bump_le_one a3 b3 δ u3
  have hE1 : ‖B1 - S1‖ ≤ E1 := sm_twisted_fourier_trunc_bound h1ab hδ h1l h1r α1 K hu1l hu1r
  have hE2 : ‖B2 - S2‖ ≤ E2 := sm_twisted_fourier_trunc_bound h2ab hδ h2l h2r α2 K hu2l hu2r
  have hE3 : ‖B3 - S3‖ ≤ E3 := sm_twisted_fourier_trunc_bound h3ab hδ h3l h3r α3 K hu3l hu3r
  have hS1 : ‖S1‖ ≤ 1 + E1 := by
    have h := norm_sub_le B1 (B1 - S1)
    rw [sub_sub_cancel] at h
    linarith
  have hS2 : ‖S2‖ ≤ 1 + E2 := by
    have h := norm_sub_le B2 (B2 - S2)
    rw [sub_sub_cancel] at h
    linarith
  have htele : ((sm_bump a1 b1 δ u1 * sm_bump a2 b2 δ u2 * sm_bump a3 b3 δ u3 : ℝ) : ℂ) -
      S1 * S2 * S3 = (B1 - S1) * B2 * B3 + S1 * (B2 - S2) * B3 + S1 * S2 * (B3 - S3) := by
    push_cast
    dsimp [B1, B2, B3]
    ring
  rw [htele]
  calc ‖(B1 - S1) * B2 * B3 + S1 * (B2 - S2) * B3 + S1 * S2 * (B3 - S3)‖
      ≤ ‖(B1 - S1) * B2 * B3 + S1 * (B2 - S2) * B3‖ + ‖S1 * S2 * (B3 - S3)‖ := norm_add_le _ _
    _ ≤ ‖(B1 - S1) * B2 * B3‖ + ‖S1 * (B2 - S2) * B3‖ + ‖S1 * S2 * (B3 - S3)‖ := by
        gcongr; exact norm_add_le _ _
    _ = ‖B1 - S1‖ * ‖B2‖ * ‖B3‖ + ‖S1‖ * ‖B2 - S2‖ * ‖B3‖ + ‖S1‖ * ‖S2‖ * ‖B3 - S3‖ := by
        simp only [norm_mul]
    _ ≤ E1 * 1 * 1 + (1 + E1) * E2 * 1 + (1 + E1) * (1 + E2) * E3 := by
        have hE1' : 0 ≤ E1 := by positivity
        have hE2' : 0 ≤ E2 := by positivity
        have hE3' : 0 ≤ E3 := by positivity
        gcongr
    _ = E1 + (1 + E1) * E2 + (1 + E1) * (1 + E2) * E3 := by ring

/-- Clean 3D product bump approximation bound when truncation `K` satisfies
`8 * (1 + max |alpha1| (max |alpha2| |alpha3|))^2 ≤ delta^2 * (K + 1)`. -/
lemma sm_prod3_fourier_approx
    {a1 b1 a2 b2 a3 b3 δ : ℝ} (hδ : 0 < δ)
    (h1ab : a1 ≤ b1) (h1l : 0 ≤ a1 - δ) (h1r : b1 + δ ≤ 1)
    (h2ab : a2 ≤ b2) (h2l : 0 ≤ a2 - δ) (h2r : b2 + δ ≤ 1)
    (h3ab : a3 ≤ b3) (h3l : 0 ≤ a3 - δ) (h3r : b3 + δ ≤ 1)
    (α1 α2 α3 : ℝ) (K : ℕ)
    (hK : 8 * (1 + max |α1| (max |α2| |α3|)) ^ 2 ≤ δ ^ 2 * ((K : ℝ) + 1))
    {u1 u2 u3 : ℝ} (hu1l : 0 ≤ u1) (hu1r : u1 ≤ 1)
    (hu2l : 0 ≤ u2) (hu2r : u2 ≤ 1) (hu3l : 0 ≤ u3) (hu3r : u3 ≤ 1) :
    ‖((sm_bump a1 b1 δ u1 * sm_bump a2 b2 δ u2 * sm_bump a3 b3 δ u3 : ℝ) : ℂ) -
      sm_fourierPoly3 a1 b1 a2 b2 a3 b3 δ α1 α2 α3 K u1 u2 u3‖ ≤
      56 * (1 + max |α1| (max |α2| |α3|)) ^ 2 / (δ ^ 2 * ((K : ℝ) + 1)) := by
  have hgen := sm_prod3_fourier_approx_general hδ h1ab h1l h1r h2ab h2l h2r h3ab h3l h3r
    α1 α2 α3 K hu1l hu1r hu2l hu2r hu3l hu3r
  set A := max |α1| (max |α2| |α3|)
  set E := 8 * (1 + A) ^ 2 / (δ ^ 2 * ((K : ℝ) + 1))
  have hE_le1 : E ≤ 1 := (div_le_one (by positivity)).mpr hK
  have hA1 : |α1| ≤ A := le_max_left _ _
  have hA2 : |α2| ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hA3 : |α3| ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have h1 : 8 * (1 + |α1|) ^ 2 / (δ ^ 2 * ((K : ℝ) + 1)) ≤ E := by
    dsimp [E]; gcongr
  have h2 : 8 * (1 + |α2|) ^ 2 / (δ ^ 2 * ((K : ℝ) + 1)) ≤ E := by
    dsimp [E]; gcongr
  have h3 : 8 * (1 + |α3|) ^ 2 / (δ ^ 2 * ((K : ℝ) + 1)) ≤ E := by
    dsimp [E]; gcongr
  have hE0 : 0 ≤ E := by positivity
  have hE2 : E ^ 2 ≤ E := by nlinarith
  have hE3 : E ^ 3 ≤ E := by nlinarith
  have hstep : E + (1 + E) * E + (1 + E) * (1 + E) * E ≤ 7 * E := by nlinarith
  calc _ ≤ _ := hgen
    _ ≤ E + (1 + E) * E + (1 + E) * (1 + E) * E := by gcongr
    _ ≤ 7 * E := hstep
    _ = 56 * (1 + A) ^ 2 / (δ ^ 2 * ((K : ℝ) + 1)) := by dsimp [E]; ring

/-- 3D L1 norm bound on `sm_fourierCoeff3` over `[-K, K]^3`. -/
lemma sm_fourierCoeff3_l1_bound
    {a1 b1 a2 b2 a3 b3 δ : ℝ} (hδ : 0 < δ)
    (h1ab : a1 ≤ b1) (h1l : 0 ≤ a1 - δ) (h1r : b1 + δ ≤ 1)
    (h2ab : a2 ≤ b2) (h2l : 0 ≤ a2 - δ) (h2r : b2 + δ ≤ 1)
    (h3ab : a3 ≤ b3) (h3l : 0 ≤ a3 - δ) (h3r : b3 + δ ≤ 1)
    (α1 α2 α3 : ℝ) (K : ℕ) :
    ∑ m ∈ Finset.Icc (-(K : ℤ)) K,
      ∑ k1 ∈ Finset.Icc (-(K : ℤ)) K,
        ∑ k2 ∈ Finset.Icc (-(K : ℤ)) K,
          ‖sm_fourierCoeff3 a1 b1 a2 b2 a3 b3 δ α1 α2 α3 m k1 k2‖ ≤
      1331 * (1 + |α1|) ^ 2 * (1 + |α2|) ^ 2 * (1 + |α3|) ^ 2 / δ ^ 3 := by
  have hfac :
      ∑ m ∈ Finset.Icc (-(K : ℤ)) K,
        ∑ k1 ∈ Finset.Icc (-(K : ℤ)) K,
          ∑ k2 ∈ Finset.Icc (-(K : ℤ)) K,
            ‖sm_fourierCoeff3 a1 b1 a2 b2 a3 b3 δ α1 α2 α3 m k1 k2‖ =
      (∑ m ∈ Finset.Icc (-(K : ℤ)) K, ‖sm_fourierCoeff a1 b1 δ α1 m‖) *
      (∑ k1 ∈ Finset.Icc (-(K : ℤ)) K, ‖sm_fourierCoeff a2 b2 δ α2 k1‖) *
      (∑ k2 ∈ Finset.Icc (-(K : ℤ)) K, ‖sm_fourierCoeff a3 b3 δ α3 k2‖) := by
    unfold sm_fourierCoeff3
    rw [mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k2 _ => ?_
    simp only [norm_mul]; ring
  rw [hfac]
  have hb1 := sm_fourierCoeff_l1_bound h1ab hδ h1l h1r α1 K
  have hb2 := sm_fourierCoeff_l1_bound h2ab hδ h2l h2r α2 K
  have hb3 := sm_fourierCoeff_l1_bound h3ab hδ h3l h3r α3 K
  have hnn1 : 0 ≤ ∑ m ∈ Finset.Icc (-(K : ℤ)) K, ‖sm_fourierCoeff a1 b1 δ α1 m‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hnn2 : 0 ≤ ∑ k1 ∈ Finset.Icc (-(K : ℤ)) K, ‖sm_fourierCoeff a2 b2 δ α2 k1‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hnn3 : 0 ≤ ∑ k2 ∈ Finset.Icc (-(K : ℤ)) K, ‖sm_fourierCoeff a3 b3 δ α3 k2‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc _ ≤ (11 * (1 + |α1|) ^ 2 / δ) * (11 * (1 + |α2|) ^ 2 / δ) *
          (11 * (1 + |α3|) ^ 2 / δ) := by gcongr
    _ = 1331 * (1 + |α1|) ^ 2 * (1 + |α2|) ^ 2 * (1 + |α3|) ^ 2 / δ ^ 3 := by ring

/-- Exact `(0, 0, 0)` coefficient of the untwisted 3D product bump. -/
lemma sm_fourierCoeff3_zero_eq
    {a1 b1 a2 b2 a3 b3 δ : ℝ} (hδ : 0 < δ)
    (h1ab : a1 ≤ b1) (h1len : b1 - a1 + 2 * δ ≤ 1)
    (h2ab : a2 ≤ b2) (h2len : b2 - a2 + 2 * δ ≤ 1)
    (h3ab : a3 ≤ b3) (h3len : b3 - a3 + 2 * δ ≤ 1) :
    sm_fourierCoeff3 a1 b1 a2 b2 a3 b3 δ 0 0 0 0 0 0 =
      ((((b1 - a1 + δ) * (b2 - a2 + δ) * (b3 - a3 + δ)) : ℝ) : ℂ) := by
  unfold sm_fourierCoeff3
  rw [sm_fourierCoeff_zero_eq h1ab hδ h1len, sm_fourierCoeff_zero_eq h2ab hδ h2len,
    sm_fourierCoeff_zero_eq h3ab hδ h3len]
  push_cast; ring

end Cyc5Mitsui

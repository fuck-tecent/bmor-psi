import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.TwistedMangoldtContour (v0.2.0).
Adapted for Goldbach Proofs.
-/

-- Adapted from FrontierTwistedMangoldtInteger.Goldbach.TwistedMangoldtContour.
namespace SpBWA.FrontierTwist

open scoped BigOperators Topology Interval
open Complex Real Set Filter MeasureTheory ArithmeticFunction DirichletCharacter
open GoldbachDensityProgression GoldbachDensity

theorem integral_power_close (t u : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (hlo : (N : ℝ) ≤ u) (hhi : u ≤ (N : ℝ) + 1) :
    ‖(u : ℂ) ^ (1 - t * I) / (1 - t * I) -
      (N : ℂ) ^ (1 - t * I) / (1 - t * I)‖ ≤ 1 := by
  let r : ℂ := -(t * I)
  have hr : r.re = 0 := by simp [r]
  have he : r + 1 = 1 - t * I := by dsimp [r]; ring
  calc
    _ = ‖∫ y : ℝ in (N : ℝ)..u, (y : ℂ) ^ r‖ := by
      rw [integral_cpow (r := r) (Or.inl (by rw [hr]; norm_num)), sub_div, he, Complex.ofReal_natCast]
    _ ≤ 1 * |u - N| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y hy
      rw [Set.uIoc_of_le hlo] at hy
      have hy0 : 0 < y := (Nat.cast_pos.mpr (show 0 < N by omega)).trans hy.1
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0, hr, Real.rpow_zero]
    _ ≤ _ := by rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith

theorem midpoint_power_close (N : ℕ) (hN : 1 ≤ N) (t : ℝ) :
    ‖unitPerronKernel N (1 - t * I) - (N : ℂ) ^ (1 - t * I) / (1 - t * I)‖ ≤ 1 := by
  let r : ℂ := 1 - t * I
  let f := fun y : ℝ => (y : ℂ) ^ r / r
  have hr : r.re = 1 := by simp [r]
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr (show 0 < N by omega)
  have hInt : IntervalIntegrable f volume (N : ℝ) (N + 1) := by
    have hc : Continuous (fun y : ℝ => (y : ℂ) ^ r) :=
      Complex.continuous_ofReal_cpow_const (by rw [hr]; norm_num)
    have hf : Continuous f := hc.div_const r
    exact hf.intervalIntegrable _ _
  have hmean : unitPerronKernel N r = ∫ y : ℝ in (N : ℝ)..(N + 1), f y := by
    rw [show f = fun y : ℝ => (y : ℂ) ^ r / r from rfl, intervalIntegral.integral_div,
      integral_cpow (r := r) (Or.inl (by rw [hr]; norm_num)), div_div, mul_comm (r + 1) r]
    rfl
  change ‖unitPerronKernel N r - (N : ℂ) ^ r / r‖ ≤ 1
  rw [hmean, ← show (∫ _y : ℝ in (N : ℝ)..(N + 1), (N : ℂ) ^ r / r) =
      (N : ℂ) ^ r / r by rw [intervalIntegral.integral_const, add_sub_cancel_left, one_smul],
    ← intervalIntegral.integral_sub hInt intervalIntegrable_const]
  calc
    _ ≤ 1 * |(N : ℝ) + 1 - N| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y hy
      rw [Set.uIoc_of_le (by linarith)] at hy
      exact integral_power_close t y hN hy.1.le hy.2
    _ = _ := by simp
noncomputable def phase (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((-t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)

private theorem norm_phase (t : ℝ) (n : ℕ) : ‖phase t n‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

theorem phase_eq_cpow (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    phase t n = (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg n)]
  unfold phase
  congr 1
  push_cast
  ring

theorem shiftedSharp_error_of_rectangle (F : ℂ → ℂ)
    {m m₀ sharp : ℂ} {a b u v S R A B : ℝ}
    (hsharp : sharp = (1 / (2 * Real.pi) : ℝ) •
      ∫ t : ℝ, F ((b : ℂ) + (t : ℂ) * I))
    (hres : ‖rectangleBoundary a b u v F / (2 * Real.pi * I) -
      m‖ ≤ S)
    (hmid : ‖m - m₀‖ ≤ 1)
    (htail : ‖(∫ t : ℝ, F ((b : ℂ) + (t : ℂ) * I)) -
      (∫ t : ℝ in u..v, F ((b : ℂ) + (t : ℂ) * I))‖ ≤ R)
    (hleft : ‖∫ t : ℝ in u..v, F ((a : ℂ) + (t : ℂ) * I)‖ ≤ A)
    (hbot : ‖∫ s : ℝ in a..b, F ((s : ℂ) + (u : ℂ) * I)‖ ≤ B)
    (htop : ‖∫ s : ℝ in a..b, F ((s : ℂ) + (v : ℂ) * I)‖ ≤ B) :
    ‖sharp - m₀‖ ≤ S + R + A + 2*B + 1 := by
  let W := ∫ t : ℝ, F ((b : ℂ) + (t : ℂ) * I)
  let V (s : ℝ) := ∫ t : ℝ in u..v, F ((s : ℂ) + (t : ℂ) * I)
  let H (t : ℝ) := ∫ s : ℝ in a..b, F ((s : ℂ) + (t : ℂ) * I)
  let N := rectangleBoundary a b u v F / (2 * Real.pi * I)
  have hrect : rectangleBoundary a b u v F = H u - H v + I * V b - I * V a := rfl
  have hc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hN : 1 ≤ ‖(2 * Real.pi * I : ℂ)‖ := by
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    linarith [Real.pi_gt_three]
  have he : sharp - N = (I * (W - V b) + I * V a - H u + H v) / (2 * Real.pi * I) := by
    rw [hsharp]
    change (1 / (2 * Real.pi) : ℝ) • W - rectangleBoundary a b u v F / _ = _
    rw [hrect,Complex.real_smul]
    push_cast
    field_simp [hc,I_ne_zero]
    ring
  change ‖W - V b‖ ≤ R at htail
  change ‖V a‖ ≤ A at hleft
  change ‖H u‖ ≤ B at hbot
  change ‖H v‖ ≤ B at htop
  have hgap : ‖sharp-N‖ ≤ R + A + 2*B := by
    rw [he,norm_div]
    apply (div_le_self (norm_nonneg _) hN).trans
    have h₁ := norm_add_le (I * (W-V b)) (I * V a)
    have h₂ := norm_sub_le (I * (W-V b) + I * V a) (H u)
    have h₃ := norm_add_le (I * (W-V b) + I * V a - H u) (H v)
    simp only [norm_mul,Complex.norm_I,one_mul] at h₁
    linarith
  change ‖N-m‖ ≤ S at hres
  change ‖sharp - m₀‖ ≤ _
  have h₁ := norm_add_le (sharp-N) (N-m)
  have h₂ := norm_add_le (sharp-N+(N-m)) (m-m₀)
  rw [show sharp-N+(N-m)+(m-m₀) = sharp-m₀ by abel] at h₂
  linarith

private noncomputable def shiftedTriangularTwist {d : ℕ}
    (ψ : DirichletCharacter ℂ d) (t : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1),
    ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t n * ((N : ℂ) - n)

private theorem shiftedTriangularTwist_unit_difference {d : ℕ}
    (ψ : DirichletCharacter ℂ d) (t : ℝ) (N : ℕ) :
    shiftedTriangularTwist ψ t (N + 1) - shiftedTriangularTwist ψ t N =
      ∑ n ∈ Finset.range (N + 1),
        ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t n := by
  unfold shiftedTriangularTwist
  rw [Finset.sum_range_succ]
  simp only [sub_self, mul_zero, add_zero, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  push_cast
  ring

private theorem one_div_cpow_neg_mul {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) * ((1 / x : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ (s + 1) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have h1x : ((1 / x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (one_div_pos.mpr hx).ne'
  have hlog : Complex.log ((1 / x : ℝ) : ℂ) = -Complex.log (x : ℂ) := by
    rw [← Complex.ofReal_log (one_div_pos.mpr hx).le, ← Complex.ofReal_log hx.le,
      one_div, Real.log_inv, Complex.ofReal_neg]
  have hpow : ((1 / x : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero h1x, Complex.cpow_def_of_ne_zero hx0, hlog]
    congr 1
    ring
  rw [hpow, Complex.cpow_add _ _ hx0, Complex.cpow_one, mul_comm]

private theorem inv_line_norm_bound (τ : ℝ) :
    1 + τ ^ 2 ≤ ‖(2 : ℂ) + (τ : ℂ) * Complex.I‖ * ‖((2 : ℂ) + (τ : ℂ) * Complex.I) + 1‖ := by
  let s : ℂ := (2 : ℂ) + (τ : ℂ) * Complex.I
  have h1 : ‖s‖ ^ 2 = 2 * 2 + τ * τ := by
    simpa [s, Complex.normSq_apply] using Complex.sq_norm s
  have h2 : ‖s + 1‖ ^ 2 = (2 + 1) * (2 + 1) + τ * τ := by
    simpa [s, Complex.normSq_apply] using Complex.sq_norm (s + 1)
  have hn : ‖s‖ ≤ ‖s + 1‖ := by nlinarith [norm_nonneg (s + 1)]
  nlinarith [mul_le_mul_of_nonneg_left hn (norm_nonneg s)]

private theorem shifted_perron_term_integrable {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun τ : ℝ =>
      negLogL ψ (verticalPoint 2 (τ + t)) *
        ((x : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) /
          (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)))) := by
  have hcont : Continuous (fun τ : ℝ =>
      negLogL ψ (verticalPoint 2 (τ + t)) *
        ((x : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) /
          (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)))) := by
    have h1 : Continuous (fun τ : ℝ => negLogL ψ (verticalPoint 2 (τ + t))) :=
      (negLogL_continuous_right ψ).comp (continuous_id.add continuous_const)
    have h2 : Continuous (fun τ : ℝ => (x : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)) :=
      Continuous.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.mpr hx.ne'))
    have h3 : Continuous (fun τ : ℝ =>
        ((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)) := by
      fun_prop
    have hne : ∀ τ : ℝ,
        ((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) ≠ 0 := by
      intro τ
      apply mul_ne_zero
      · intro h
        have := congrArg Complex.re h
        norm_num at this
      · intro h
        have := congrArg Complex.re h
        norm_num at this
    exact h1.mul (h2.div h3 hne)
  apply (integrable_inv_one_add_sq.const_mul (rightLineBound * x ^ (3 : ℝ))).mono'
    hcont.aestronglyMeasurable
  apply Eventually.of_forall
  intro τ
  have hre : (verticalPoint 2 (τ + t)).re = 2 := by simp [verticalPoint]
  have hL : ‖negLogL ψ (verticalPoint 2 (τ + t))‖ ≤ rightLineBound :=
    negLogL_bound_right ψ hre
  have hpow : ‖(x : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)‖ = x ^ (3 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    norm_num
  have hden : 1 + τ ^ 2 ≤ ‖(2 : ℂ) + (τ : ℂ) * Complex.I‖ * ‖((2 : ℂ) + (τ : ℂ) * Complex.I) + 1‖ :=
    inv_line_norm_bound τ
  rw [norm_mul, norm_div, norm_mul, hpow]
  have hinv :
      x ^ (3 : ℝ) / (‖(2 : ℂ) + (τ : ℂ) * Complex.I‖ * ‖((2 : ℂ) + (τ : ℂ) * Complex.I) + 1‖) ≤
        x ^ (3 : ℝ) * (1 + τ ^ 2)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden) (by positivity)
  calc
    ‖negLogL ψ (verticalPoint 2 (τ + t))‖ *
        (x ^ (3 : ℝ) / (‖(2 : ℂ) + (τ : ℂ) * Complex.I‖ * ‖((2 : ℂ) + (τ : ℂ) * Complex.I) + 1‖))
        ≤ rightLineBound * (x ^ (3 : ℝ) * (1 + τ ^ 2)⁻¹) :=
      mul_le_mul hL hinv (by positivity) rightLineBound_nonneg
    _ = rightLineBound * x ^ (3 : ℝ) * (1 + τ ^ 2)⁻¹ := by ring

private theorem shiftedTriangularTwist_eq_integral {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) (t : ℝ) (N : ℕ) (hN : 0 < N) :
    shiftedTriangularTwist ψ t N =
      (1 / (2 * Real.pi) : ℝ) •
        ∫ τ : ℝ,
          negLogL ψ (verticalPoint 2 (τ + t)) *
            (((N : ℝ) : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) /
              (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1))) := by
  let a (n : ℕ) : ℂ := ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t n
  have ha₀ : a 0 = 0 := by simp [a]
  have ha : LSeriesSummable a 2 := by
    have hbase := (LSeriesSummable_twist_vonMangoldt ψ (s := 2) (by norm_num)).norm
    apply Summable.of_norm
    refine hbase.congr fun n => ?_
    simp only [LSeries.norm_term_eq, Pi.mul_apply, a, norm_mul, norm_phase, mul_one]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hLs (τ : ℝ) :
      LSeries a ((2 : ℂ) + (τ : ℂ) * Complex.I) =
        negLogL ψ (verticalPoint 2 (τ + t)) := by
    have hterm (n : ℕ) :
        LSeries.term a ((2 : ℂ) + (τ : ℂ) * Complex.I) n =
          LSeries.term ((fun k : ℕ => ψ (k : ZMod d)) * (fun k : ℕ => (vonMangoldt k : ℂ)))
            (verticalPoint 2 (τ + t)) n := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
        rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0]
        dsimp only [a, Pi.mul_apply, verticalPoint]
        rw [phase_eq_cpow t hn1]
        have hexp : ((2 : ℝ) : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I =
            ((2 : ℂ) + (τ : ℂ) * Complex.I) + (t : ℂ) * Complex.I := by
          push_cast
          ring
        have hpow : (n : ℂ) ^ (((2 : ℝ) : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I) =
            (n : ℂ) ^ ((2 : ℂ) + (τ : ℂ) * Complex.I) * (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
          rw [hexp, Complex.cpow_add _ _ hnc]
        rw [hpow,
          show -(t : ℂ) * Complex.I = -((t : ℂ) * Complex.I) by ring,
          Complex.cpow_neg, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring
    have hsum :
        LSeries a ((2 : ℂ) + (τ : ℂ) * Complex.I) =
          LSeries ((fun k : ℕ => ψ (k : ZMod d)) * (fun k : ℕ => (vonMangoldt k : ℂ)))
            (verticalPoint 2 (τ + t)) := by
      unfold LSeries
      exact tsum_congr hterm
    have hre : 1 < (verticalPoint 2 (τ + t)).re := by
      simp [verticalPoint]
    rw [hsum, LSeries_twist_vonMangoldt_eq ψ hre,
      ← deriv_LFunction_eq_deriv_LSeries ψ hre, ← LFunction_eq_LSeries ψ hre]
    rfl
  have hperron := smoothed_lseries_perron a ha₀ ha (one_div_pos.mpr hNpos)
  have htsum :
      (∑' n : ℕ, a n * perronWeight ((n : ℝ) * (1 / (N : ℝ)))) =
        ∑ n ∈ Finset.Icc 1 N, a n * (1 - (n : ℂ) / (N : ℂ)) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 N) (fun n hn => ?_)]
    · apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨hnp, hnf⟩ := Finset.mem_Icc.mp hn
      have hnℝ : 0 < (n : ℝ) := Nat.cast_pos.mpr hnp
      have hnx : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnf
      have hm : (n : ℝ) * (1 / (N : ℝ)) ∈ Set.Ioc (0 : ℝ) 1 := by
        rw [mul_one_div]
        exact ⟨div_pos hnℝ hNpos, (div_le_one hNpos).mpr hnx⟩
      rw [perronWeight, Set.indicator_of_mem hm]
      simp only [mul_one_div, Complex.ofReal_div, Complex.ofReal_natCast]
    · by_cases hz : n = 0
      · simp [hz, ha₀]
      · have hn' : N < n := by
          by_contra! h
          exact hn (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hz, h⟩)
        have hx : (N : ℝ) < (n : ℝ) := by exact_mod_cast hn'
        have hm : (n : ℝ) * (1 / (N : ℝ)) ∉ Set.Ioc (0 : ℝ) 1 := by
          intro h
          rw [mul_one_div] at h
          exact (not_le.mpr hx) ((div_le_one hNpos).mp h.2)
        rw [perronWeight, Set.indicator_of_notMem hm, mul_zero]
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have htri : shiftedTriangularTwist ψ t N =
      (N : ℂ) * mellinInv 2 (fun s => LSeries a s * (1 / (s * (s + 1)))) (1 / (N : ℝ)) := by
    rw [hperron, htsum, Finset.mul_sum]
    calc
      shiftedTriangularTwist ψ t N = ∑ n ∈ Finset.Icc 1 N, a n * ((N : ℂ) - n) := by
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub _ (by omega)]
        simp [shiftedTriangularTwist, a]
      _ = ∑ n ∈ Finset.Icc 1 N, (N : ℂ) * (a n * (1 - (n : ℂ) / (N : ℂ))) := by
        apply Finset.sum_congr rfl
        intro n _
        field_simp [hNne]
  rw [htri]
  unfold mellinInv
  rw [mul_smul_comm]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro τ
  simp only [Complex.ofReal_ofNat, smul_eq_mul, hLs τ]
  have hcp := one_div_cpow_neg_mul hNpos ((2 : ℂ) + (τ : ℂ) * Complex.I)
  rw [Complex.ofReal_natCast]
  calc
    (N : ℂ) *
        (((1 / (N : ℝ) : ℝ) : ℂ) ^ (-((2 : ℂ) + (τ : ℂ) * Complex.I)) *
          (negLogL ψ (verticalPoint 2 (τ + t)) *
            (1 / (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1)))))
        = negLogL ψ (verticalPoint 2 (τ + t)) *
            (((N : ℂ) * ((1 / (N : ℝ) : ℝ) : ℂ) ^ (-((2 : ℂ) + (τ : ℂ) * Complex.I))) /
              (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1))) := by
      ring
    _ = negLogL ψ (verticalPoint 2 (τ + t)) *
          ((N : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) /
            (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1))) := by
      rw [← Complex.ofReal_natCast, hcp, Complex.ofReal_natCast]

private theorem shifted_sharp_eq_right_integral {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) (t : ℝ) (N : ℕ) (hN : 0 < N) :
    let F : ℂ → ℂ := fun s =>
      -logDeriv ψ.LFunction s * unitPerronKernel (N : ℝ) (s - (t : ℂ) * Complex.I)
    Integrable (fun y : ℝ => F ((2 : ℂ) + (y : ℂ) * Complex.I)) ∧
      (∑ n ∈ Finset.range (N + 1),
        ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t n) =
        (1 / (2 * Real.pi) : ℝ) • ∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * Complex.I) := by
  intro F
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1pos : (0 : ℝ) < ((N : ℝ) + 1) := by linarith
  have hi1 := shifted_perron_term_integrable ψ t hN1pos
  have hi0 := shifted_perron_term_integrable ψ t hNpos
  have hsubInt : Integrable (fun τ : ℝ => F ((2 : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I)) := by
    refine (hi1.sub hi0).congr (Eventually.of_forall fun τ => ?_)
    have hneg : -logDeriv ψ.LFunction ((2 : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I) =
        negLogL ψ (verticalPoint 2 (τ + t)) := by
      simp [logDeriv_apply, negLogL, verticalPoint, neg_div]
    have hshift :
        ((2 : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I) - (t : ℂ) * Complex.I =
          (2 : ℂ) + (τ : ℂ) * Complex.I := by
      push_cast
      ring
    dsimp only [F]
    simp only [Pi.sub_apply]
    rw [hneg, hshift, unitPerronKernel]
    ring
  have hshiftInt : Integrable (fun y : ℝ => F ((2 : ℂ) + (y : ℂ) * Complex.I)) := by
    have hcomp := hsubInt.comp_sub_right t
    refine hcomp.congr (Eventually.of_forall fun y => ?_)
    simp
  refine ⟨hshiftInt, ?_⟩
  rw [← shiftedTriangularTwist_unit_difference ψ t N,
    shiftedTriangularTwist_eq_integral ψ t (N + 1) (by omega),
    shiftedTriangularTwist_eq_integral ψ t N hN, ← smul_sub]
  congr 1
  simp only [Nat.cast_add_one]
  rw [← integral_sub hi1 hi0]
  have heq :
      (∫ τ : ℝ,
        (negLogL ψ (verticalPoint 2 (τ + t)) *
            ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) /
              (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1))) -
          negLogL ψ (verticalPoint 2 (τ + t)) *
            (((N : ℝ) : ℂ) ^ (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1) /
              (((2 : ℂ) + (τ : ℂ) * Complex.I) * (((2 : ℂ) + (τ : ℂ) * Complex.I) + 1))))) =
        ∫ τ : ℝ, F ((2 : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I) := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro τ
    have hneg : -logDeriv ψ.LFunction ((2 : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I) =
        negLogL ψ (verticalPoint 2 (τ + t)) := by
      simp [logDeriv_apply, negLogL, verticalPoint, neg_div]
    have hshift :
        ((2 : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I) - (t : ℂ) * Complex.I =
          (2 : ℂ) + (τ : ℂ) * Complex.I := by
      push_cast
      ring
    dsimp only [F]
    rw [hneg, hshift, unitPerronKernel]
    ring
  rw [heq]
  exact integral_add_right_eq_self (fun y : ℝ => F ((2 : ℂ) + (y : ℂ) * Complex.I)) t

private theorem shifted_primitive_reciprocal_zero_sum {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) (hprim : ψ.IsPrimitive) {t T : ℝ}
    (hT : 2 ≤ T) (htT : 2 * |t| ≤ T) (Z : Finset ℂ)
    (hGRH : ∀ z : ℂ, 0 < z.re → z.re < 1 → ψ.LFunction z = 0 → z.re = 1 / 2)
    (hZ : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T + 1 ∧ ψ.LFunction z = 0) :
    (∑ z ∈ Z, (analyticOrderNatAt ψ.LFunction z : ℝ) / ‖z - (t : ℂ) * Complex.I‖) ≤
      (120 / Real.log (23 / 22)) * (Real.log (4 * (d : ℝ) * (T + 2))) ^ 2 := by
  classical
  let A : ℝ := 10 / Real.log (23 / 22)
  have hA : 0 ≤ A := div_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  let w (z : ℂ) : ℝ := analyticOrderNatAt ψ.LFunction z
  let level (z : ℂ) : ℕ := ⌊|z.im - t|⌋₊
  let J : ℕ := ⌊2 * T + 1⌋₊ + 1
  let shell (j : ℕ) := Z.filter (fun z => level z = j)
  let L : ℝ := Real.log (4 * (d : ℝ) * (T + 2))
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from d.pos_of_neZero)
  have hLhalf : 1 / 2 ≤ L := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show 2 ≤ 4 * (d : ℝ) * (T + 2) by nlinarith)
    dsimp only [L]
    linarith only [hh, Real.log_two_gt_d9]
  have hL : 0 ≤ L := by linarith
  have hjT {j : ℕ} (hj : j < J) : (j : ℝ) ≤ 2 * T + 1 := by
    have hj' : j ≤ ⌊2 * T + 1⌋₊ := Nat.le_of_lt_succ hj
    exact (Nat.cast_le.mpr hj').trans (Nat.floor_le (by linarith))
  have hmaps (z : ℂ) (hz : z ∈ Z) : level z ∈ Finset.range J := by
    have him : |z.im - t| ≤ 2 * T + 1 := by
      have h1 := (hZ z hz).2.2.1
      have h2 := abs_sub z.im t
      linarith
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono him))
  have hloc {j : ℕ} {z : ℂ} (hz : z ∈ shell j) :
      z ∈ Z ∧ (j : ℝ) ≤ |z.im - t| ∧ |z.im - t| < (j : ℝ) + 1 := by
    obtain ⟨hzZ, hj⟩ := Finset.mem_filter.mp hz
    rw [← hj]
    exact ⟨hzZ, Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
  have hcount (j : ℕ) (hj : j < J) : (∑ z ∈ shell j, w z) ≤ 2 * A * L := by
    have hw (S : Finset ℂ) (c : ℝ) (hc : |c| ≤ |t| + (j : ℝ))
        (hS : ∀ z ∈ S, z ∈ Z ∧ |z.im - c| ≤ 1) : (∑ z ∈ S, w z) ≤ A * L := by
      have hlog : Real.log ((d : ℝ) * (2 + |c|)) ≤ L := by
        apply Real.log_le_log (by positivity)
        have hstep : 2 + |c| ≤ 4 * (T + 2) := by linarith [hjT hj]
        calc
          (d : ℝ) * (2 + |c|) ≤ (d : ℝ) * (4 * (T + 2)) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = 4 * (d : ℝ) * (T + 2) := by ring
      have hc' := primitive_character_window_count ψ hprim c S hGRH (fun z hz =>
        let v := hZ z (hS z hz).1
        ⟨v.1, v.2.1, v.2.2.2, (hS z hz).2⟩)
      exact hc'.trans (mul_le_mul_of_nonneg_left hlog hA)
    have hj0 : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg (Nat.cast_nonneg j)
    have hp : (∑ z ∈ (shell j).filter (fun z => 0 ≤ z.im - t), w z) ≤ A * L := by
      apply hw _ (t + (j : ℝ))
      · calc
          |t + (j : ℝ)| ≤ |t| + |(j : ℝ)| := abs_add_le _ _
          _ = |t| + (j : ℝ) := by rw [hj0]
      · intro z hz
        obtain ⟨hs, him⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzZ, hlo, hhi⟩ := hloc hs
        rw [abs_of_nonneg him] at hlo hhi
        exact ⟨hzZ, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hn : (∑ z ∈ (shell j).filter (fun z => ¬ 0 ≤ z.im - t), w z) ≤ A * L := by
      apply hw _ (t - (j : ℝ))
      · calc
          |t - (j : ℝ)| ≤ |t| + |(j : ℝ)| := abs_sub _ _
          _ = |t| + (j : ℝ) := by rw [hj0]
      · intro z hz
        obtain ⟨hs, him⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzZ, hlo, hhi⟩ := hloc hs
        rw [abs_of_neg (lt_of_not_ge him)] at hlo hhi
        exact ⟨hzZ, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    rw [← Finset.sum_filter_add_sum_filter_not (shell j) (fun z => 0 ≤ z.im - t) w]
    linarith only [hp, hn]
  have hbin (j : ℕ) (hj : j < J) :
      (∑ z ∈ shell j, w z / ‖z - (t : ℂ) * Complex.I‖) ≤
        (4 * A * L) * ((j : ℝ) + 1)⁻¹ := by
    have hjpos : 0 < (j : ℝ) + 1 := by positivity
    have hi (z : ℂ) (hz : z ∈ shell j) :
        ‖z - (t : ℂ) * Complex.I‖⁻¹ ≤ 2 / ((j : ℝ) + 1) := by
      obtain ⟨hzZ, hlo, _⟩ := hloc hz
      obtain ⟨hz0, hz1, _, hroot⟩ := hZ z hzZ
      have hre := Complex.abs_re_le_norm (z - (t : ℂ) * Complex.I)
      have hre' : (z - (t : ℂ) * Complex.I).re = 1 / 2 := by
        simp [hGRH z hz0 hz1 hroot]
      rw [hre'] at hre
      norm_num at hre
      have him := Complex.abs_im_le_norm (z - (t : ℂ) * Complex.I)
      have him' : (z - (t : ℂ) * Complex.I).im = z.im - t := by simp
      rw [him'] at him
      have hnorm : 0 < ‖z - (t : ℂ) * Complex.I‖ := by linarith
      rw [← one_div, div_le_div_iff₀ hnorm hjpos]
      rcases Nat.eq_zero_or_pos j with rfl | hj'
      · norm_num
        linarith
      · have hj1 : 1 ≤ (j : ℝ) := by exact_mod_cast hj'
        linarith only [hj1, hlo, him]
    calc
      ∑ z ∈ shell j, w z / ‖z - (t : ℂ) * Complex.I‖
          ≤ ∑ z ∈ shell j, w z * (2 / ((j : ℝ) + 1)) := by
        apply Finset.sum_le_sum
        intro z hz
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (hi z hz) (Nat.cast_nonneg _)
      _ = (∑ z ∈ shell j, w z) * (2 / ((j : ℝ) + 1)) := (Finset.sum_mul ..).symm
      _ ≤ (2 * A * L) * (2 / ((j : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (hcount j hj) (by positivity)
      _ = (4 * A * L) * ((j : ℝ) + 1)⁻¹ := by ring
  have hJ : (J : ℝ) ≤ 4 * (d : ℝ) * (T + 2) := by
    have hf := Nat.floor_le (show 0 ≤ 2 * T + 1 by linarith)
    dsimp only [J]
    rw [Nat.cast_add_one]
    nlinarith
  have hharm : (harmonic J : ℝ) ≤ 3 * L := by
    have hJpos : (0 : ℝ) < J := by dsimp [J]; positivity
    have hlJ : Real.log (J : ℝ) ≤ L := Real.log_le_log hJpos hJ
    linarith only [harmonic_le_one_add_log J, hlJ, hLhalf]
  calc
    ∑ z ∈ Z, w z / ‖z - (t : ℂ) * Complex.I‖
        = ∑ j ∈ Finset.range J, ∑ z ∈ shell j, w z / ‖z - (t : ℂ) * Complex.I‖ :=
      (Finset.sum_fiberwise_of_maps_to hmaps (fun z => w z / ‖z - (t : ℂ) * Complex.I‖)).symm
    _ ≤ ∑ j ∈ Finset.range J, (4 * A * L) * ((j : ℝ) + 1)⁻¹ :=
      Finset.sum_le_sum fun j hj => hbin j (Finset.mem_range.mp hj)
    _ = (4 * A * L) * (harmonic J : ℝ) := by
      rw [← Finset.mul_sum]
      simp [harmonic]
    _ ≤ (4 * A * L) * (3 * L) := mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = (120 / Real.log (23 / 22)) * L ^ 2 := by dsimp only [A]; ring

private theorem shifted_unitPerronKernel_zero_sum {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) (hprim : ψ.IsPrimitive) {x t T : ℝ}
    (hx : 0 < x) (hT : 2 ≤ T) (htT : 2 * |t| ≤ T) (Z : Finset ℂ)
    (hGRH : ∀ z : ℂ, 0 < z.re → z.re < 1 → ψ.LFunction z = 0 → z.re = 1 / 2)
    (hZ : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T + 1 ∧ ψ.LFunction z = 0) :
    ‖∑ z ∈ Z, (analyticOrderNatAt ψ.LFunction z : ℂ) *
        unitPerronKernel x (z - (t : ℂ) * Complex.I)‖ ≤
      Real.sqrt (x + 1) * ((120 / Real.log (23 / 22)) * (Real.log (4 * (d : ℝ) * (T + 2))) ^ 2) := by
  have H := shifted_primitive_reciprocal_zero_sum ψ hprim hT htT Z hGRH hZ
  calc
    _ ≤ ∑ z ∈ Z, ‖(analyticOrderNatAt ψ.LFunction z : ℂ) *
          unitPerronKernel x (z - (t : ℂ) * Complex.I)‖ := norm_sum_le _ _
    _ ≤ ∑ z ∈ Z, Real.sqrt (x + 1) *
          ((analyticOrderNatAt ψ.LFunction z : ℝ) / ‖z - (t : ℂ) * Complex.I‖) := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨h₀, h₁, _, hL⟩ := hZ z hz
      have hre : (z - (t : ℂ) * Complex.I).re = 1 / 2 := by
        simp [hGRH z h₀ h₁ hL]
      have h := unitPerronKernel_norm (s := z - (t : ℂ) * Complex.I) hx (by rw [hre]; norm_num)
      rw [hre, ← Real.sqrt_eq_rpow] at h
      rw [norm_mul, Complex.norm_natCast]
      calc
        (analyticOrderNatAt ψ.LFunction z : ℝ) *
            ‖unitPerronKernel x (z - (t : ℂ) * Complex.I)‖
            ≤ (analyticOrderNatAt ψ.LFunction z : ℝ) *
              (Real.sqrt (x + 1) / ‖z - (t : ℂ) * Complex.I‖) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
        _ = Real.sqrt (x + 1) *
              ((analyticOrderNatAt ψ.LFunction z : ℝ) / ‖z - (t : ℂ) * Complex.I‖) := by
          ring
    _ = Real.sqrt (x + 1) *
          ∑ z ∈ Z, (analyticOrderNatAt ψ.LFunction z : ℝ) / ‖z - (t : ℂ) * Complex.I‖ :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left H (Real.sqrt_nonneg _)

private theorem inv_sq_integral_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ z : ℝ in Set.Ioi a, ((z ^ 2)⁻¹ : ℝ)) = a⁻¹ := by
  have heq : ∀ z ∈ Set.Ioi a, ((z ^ 2)⁻¹ : ℝ) = z ^ (-2 : ℝ) := by
    intro z hz
    have hz0 : 0 < z := ha.trans hz
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hz0.le, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha]
  norm_num
  rw [show (-1 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_one]

private theorem inv_sq_integrable_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun z : ℝ => ((z ^ 2)⁻¹ : ℝ)) (Set.Ioi a) := by
  have heq : ∀ z ∈ Set.Ioi a, ((z ^ 2)⁻¹ : ℝ) = z ^ (-2 : ℝ) := by
    intro z hz
    have hz0 : 0 < z := ha.trans hz
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hz0.le, Real.rpow_natCast]
  exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha).congr_fun
    (fun z hz => (heq z hz).symm) measurableSet_Ioi

private theorem right_tail_bound {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) {N : ℕ} (hN : 1 ≤ N) {t u v T : ℝ}
    (hT : 2 ≤ T) (hu : u ≤ t - T / 2) (hv : t + T / 2 ≤ v)
    (hNT : ((N : ℝ) + 1) ^ 3 ≤ T)
    (hInt : Integrable (fun y : ℝ =>
      -logDeriv ψ.LFunction ((2 : ℂ) + (y : ℂ) * Complex.I) *
        unitPerronKernel (N : ℝ) (((2 : ℂ) + (y : ℂ) * Complex.I) - (t : ℂ) * Complex.I))) :
    let F : ℂ → ℂ := fun s =>
      -logDeriv ψ.LFunction s * unitPerronKernel (N : ℝ) (s - (t : ℂ) * Complex.I)
    ‖(∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y : ℝ in u..v, F ((2 : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      8 * rightLineBound := by
  intro F
  let g (y : ℝ) : ℂ := F ((2 : ℂ) + (y : ℂ) * Complex.I)
  have huv : u ≤ v := by linarith
  have hsplit : (∫ y : ℝ, g y) - (∫ y : ℝ in u..v, g y) = ∫ y : ℝ in (Set.Ioc u v)ᶜ, g y := by
    rw [intervalIntegral.integral_of_le huv, ← integral_add_compl measurableSet_Ioc hInt]
    ring
  have hcompl : (Set.Ioc u v)ᶜ = Set.Iic u ∪ Set.Ioi v := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
    constructor
    · intro h
      by_cases hy : y ≤ u
      · exact Or.inl hy
      · exact Or.inr (lt_of_not_ge (fun hv' => h ⟨lt_of_not_ge hy, hv'⟩))
    · rintro (hy | hy) ⟨h1, h2⟩ <;> linarith
  have hdisj : Disjoint (Set.Iic u) (Set.Ioi v) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    simp only [Set.mem_Iic, Set.mem_Ioi] at hy1 hy2
    linarith
  have hM : 0 ≤ rightLineBound * (2 * ((N : ℝ) + 1) ^ 3) := by
    have := rightLineBound_nonneg
    positivity
  have hpw (y : ℝ) (hy : y ≠ t) :
      ‖g y‖ ≤ (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (((y - t) ^ 2)⁻¹ : ℝ) := by
    have hre : ((2 : ℂ) + (y : ℂ) * Complex.I).re = 2 := by simp
    have hneg : -logDeriv ψ.LFunction ((2 : ℂ) + (y : ℂ) * Complex.I) =
        negLogL ψ ((2 : ℂ) + (y : ℂ) * Complex.I) := by
      simp [logDeriv_apply, negLogL, neg_div]
    have hL : ‖-logDeriv ψ.LFunction ((2 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ rightLineBound := by
      rw [hneg]
      exact negLogL_bound_right ψ hre
    let s : ℂ := ((2 : ℂ) + (y : ℂ) * Complex.I) - (t : ℂ) * Complex.I
    have hsre : s.re = 2 := by simp [s]
    have hsim : s.im = y - t := by simp [s]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
    have hnum : ‖(((N : ℝ) + 1 : ℝ) : ℂ) ^ (s + 1) - ((N : ℝ) : ℂ) ^ (s + 1)‖ ≤
        2 * ((N : ℝ) + 1) ^ 3 := by
      have h1 : ‖(((N : ℝ) + 1 : ℝ) : ℂ) ^ (s + 1)‖ = ((N : ℝ) + 1) ^ (3 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hN1pos]
        simp [hsre]
        norm_num
      have h2 : ‖((N : ℝ) : ℂ) ^ (s + 1)‖ = (N : ℝ) ^ (3 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
        simp [hsre]
        norm_num
      have hle' : (N : ℝ) ^ (3 : ℕ) ≤ ((N : ℝ) + 1) ^ (3 : ℕ) :=
        pow_le_pow_left₀ hNpos.le (by linarith) 3
      calc
        ‖(((N : ℝ) + 1 : ℝ) : ℂ) ^ (s + 1) - ((N : ℝ) : ℂ) ^ (s + 1)‖
            ≤ ‖(((N : ℝ) + 1 : ℝ) : ℂ) ^ (s + 1)‖ + ‖((N : ℝ) : ℂ) ^ (s + 1)‖ :=
          norm_sub_le _ _
        _ = ((N : ℝ) + 1) ^ (3 : ℕ) + (N : ℝ) ^ (3 : ℕ) := by
          rw [h1, h2]
          norm_cast
        _ ≤ 2 * ((N : ℝ) + 1) ^ 3 := by linarith
    have hden : (y - t) ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
      have h1 : |y - t| ≤ ‖s‖ := by simpa [hsim] using Complex.abs_im_le_norm s
      have h2 : |y - t| ≤ ‖s + 1‖ := by
        have him1 : (s + 1).im = y - t := by simp [hsim]
        simpa [him1] using Complex.abs_im_le_norm (s + 1)
      have hsq : |y - t| * |y - t| = (y - t) ^ 2 := by rw [← sq, sq_abs]
      calc
        (y - t) ^ 2 = |y - t| * |y - t| := hsq.symm
        _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    have hyt : 0 < (y - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy)
    have hker : ‖unitPerronKernel (N : ℝ) s‖ ≤ (2 * ((N : ℝ) + 1) ^ 3) * ((y - t) ^ 2)⁻¹ := by
      rw [unitPerronKernel, norm_div, norm_mul, div_eq_mul_inv]
      exact mul_le_mul hnum (inv_anti₀ hyt hden) (by positivity) (by positivity)
    dsimp only [g, F]
    rw [norm_mul]
    calc
      ‖-logDeriv ψ.LFunction ((2 : ℂ) + (y : ℂ) * Complex.I)‖ * ‖unitPerronKernel (N : ℝ) s‖
          ≤ rightLineBound * ((2 * ((N : ℝ) + 1) ^ 3) * ((y - t) ^ 2)⁻¹) :=
        mul_le_mul hL hker (norm_nonneg _) rightLineBound_nonneg
      _ = (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (((y - t) ^ 2)⁻¹ : ℝ) := by ring
  have hshift_Ioi :
      (∫ y : ℝ in Set.Ioi v, (((y - t) ^ 2)⁻¹ : ℝ)) = (v - t)⁻¹ := by
    have hvpos : 0 < v - t := by linarith
    rw [← integral_indicator measurableSet_Ioi, ← integral_add_right_eq_self _ t]
    have hfun : (fun z : ℝ => (Set.Ioi v).indicator (fun y : ℝ => (((y - t) ^ 2)⁻¹ : ℝ)) (z + t)) =
        (Set.Ioi (v - t)).indicator (fun z : ℝ => ((z ^ 2)⁻¹ : ℝ)) := by
      funext z
      by_cases hz : z ∈ Set.Ioi (v - t)
      · have hz' : z + t ∈ Set.Ioi v := by simp only [Set.mem_Ioi] at hz ⊢; linarith
        simp [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
      · have hz' : z + t ∉ Set.Ioi v := by simp only [Set.mem_Ioi] at hz ⊢; linarith
        simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
    rw [hfun, integral_indicator measurableSet_Ioi, inv_sq_integral_Ioi hvpos]
  have hInt_Ioi : IntegrableOn (fun y : ℝ => (((y - t) ^ 2)⁻¹ : ℝ)) (Set.Ioi v) := by
    have hvpos : 0 < v - t := by linarith
    rw [← integrable_indicator_iff measurableSet_Ioi]
    have hbase := (integrable_indicator_iff measurableSet_Ioi).mpr (inv_sq_integrable_Ioi hvpos)
    have hcomp := hbase.comp_sub_right t
    refine hcomp.congr (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Set.Ioi v
    · have hy' : y - t ∈ Set.Ioi (v - t) := by simp only [Set.mem_Ioi] at hy ⊢; linarith
      simp [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
    · have hy' : y - t ∉ Set.Ioi (v - t) := by simp only [Set.mem_Ioi] at hy ⊢; linarith
      simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  have hshift_Iic :
      (∫ y : ℝ in Set.Iic u, (((y - t) ^ 2)⁻¹ : ℝ)) = (t - u)⁻¹ := by
    have hupos : 0 < t - u := by linarith
    rw [← integral_indicator measurableSet_Iic, ← integral_add_right_eq_self _ t,
      ← integral_neg_eq_self]
    have hfun : (fun z : ℝ =>
        (Set.Iic u).indicator (fun y : ℝ => (((y - t) ^ 2)⁻¹ : ℝ)) (-z + t)) =
        (Set.Ici (t - u)).indicator (fun z : ℝ => ((z ^ 2)⁻¹ : ℝ)) := by
      funext z
      by_cases hz : z ∈ Set.Ici (t - u)
      · have hz' : -z + t ∈ Set.Iic u := by simp only [Set.mem_Ici, Set.mem_Iic] at hz ⊢; linarith
        simp [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
      · have hz' : -z + t ∉ Set.Iic u := by simp only [Set.mem_Ici, Set.mem_Iic] at hz ⊢; linarith
        simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
    rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      inv_sq_integral_Ioi hupos]
  have hInt_Iic : IntegrableOn (fun y : ℝ => (((y - t) ^ 2)⁻¹ : ℝ)) (Set.Iic u) := by
    have hupos : 0 < t - u := by linarith
    rw [← integrable_indicator_iff measurableSet_Iic]
    have hbase0 : IntegrableOn (fun z : ℝ => ((z ^ 2)⁻¹ : ℝ)) (Set.Ici (t - u)) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr (inv_sq_integrable_Ioi hupos)
    have hbase := (integrable_indicator_iff measurableSet_Ici).mpr hbase0
    have hcomp := (hbase.comp_neg).comp_sub_right t
    refine hcomp.congr (Eventually.of_forall fun y => ?_)
    have hneg : -(y - t) = t - y := by ring
    change (Set.Ici (t - u)).indicator (fun z : ℝ => ((z ^ 2)⁻¹ : ℝ)) (-(y - t)) =
      (Set.Iic u).indicator (fun y : ℝ => (((y - t) ^ 2)⁻¹ : ℝ)) y
    rw [hneg]
    by_cases hy : y ∈ Set.Iic u
    · have hy' : t - y ∈ Set.Ici (t - u) := by simp only [Set.mem_Iic, Set.mem_Ici] at hy ⊢; linarith
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
      ring
    · have hy' : t - y ∉ Set.Ici (t - u) := by simp only [Set.mem_Iic, Set.mem_Ici] at hy ⊢; linarith
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  have hIoi_le :
      ‖∫ y : ℝ in Set.Ioi v, g y‖ ≤
        (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) := by
    calc
      ‖∫ y : ℝ in Set.Ioi v, g y‖
          ≤ ∫ y : ℝ in Set.Ioi v, (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (((y - t) ^ 2)⁻¹ : ℝ) := by
        apply norm_integral_le_of_norm_le (hInt_Ioi.const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        exact hpw y (by simp only [Set.mem_Ioi] at hy; linarith)
      _ = (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (v - t)⁻¹ := by
        rw [integral_const_mul, hshift_Ioi]
      _ ≤ (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) := by
        apply mul_le_mul_of_nonneg_left _ hM
        rw [show (2 : ℝ) / T = (T / 2)⁻¹ by field_simp]
        exact inv_anti₀ (by linarith) (by linarith)
  have hIic_le :
      ‖∫ y : ℝ in Set.Iic u, g y‖ ≤
        (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) := by
    calc
      ‖∫ y : ℝ in Set.Iic u, g y‖
          ≤ ∫ y : ℝ in Set.Iic u, (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (((y - t) ^ 2)⁻¹ : ℝ) := by
        apply norm_integral_le_of_norm_le (hInt_Iic.const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
        exact hpw y (by simp only [Set.mem_Iic] at hy; linarith)
      _ = (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (t - u)⁻¹ := by
        rw [integral_const_mul, hshift_Iic]
      _ ≤ (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) := by
        apply mul_le_mul_of_nonneg_left _ hM
        rw [show (2 : ℝ) / T = (T / 2)⁻¹ by field_simp]
        exact inv_anti₀ (by linarith) (by linarith)
  change ‖(∫ y : ℝ, g y) - (∫ y : ℝ in u..v, g y)‖ ≤ 8 * rightLineBound
  rw [hsplit, hcompl, setIntegral_union hdisj measurableSet_Ioi hInt.integrableOn hInt.integrableOn]
  have hratio : ((N : ℝ) + 1) ^ 3 / T ≤ 1 := (div_le_one (by linarith)).2 hNT
  calc
    ‖(∫ y : ℝ in Set.Iic u, g y) + (∫ y : ℝ in Set.Ioi v, g y)‖
        ≤ ‖∫ y : ℝ in Set.Iic u, g y‖ + ‖∫ y : ℝ in Set.Ioi v, g y‖ := norm_add_le _ _
    _ ≤ (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) +
          (rightLineBound * (2 * ((N : ℝ) + 1) ^ 3)) * (2 / T) := add_le_add hIic_le hIoi_le
    _ = 8 * rightLineBound * (((N : ℝ) + 1) ^ 3 / T) := by ring
    _ ≤ 8 * rightLineBound * 1 :=
      mul_le_mul_of_nonneg_left hratio (by linarith [rightLineBound_nonneg])
    _ = 8 * rightLineBound := by ring

noncomputable def primTwistedConst : ℝ :=
  120 / Real.log (23 / 22) + 10 * contourLogDerivBound +
    8 * contourLogDerivBound * (8 + 3 * (10 / Real.log (23 / 22))) +
    32 * rightLineBound + 4

theorem primTwistedConst_pos : 0 < primTwistedConst := by
  unfold primTwistedConst
  have h1 : 0 < Real.log (23 / 22) := Real.log_pos (by norm_num)
  have h2 : 0 < contourLogDerivBound := contourLogDerivBound_pos
  have h3 : 0 ≤ rightLineBound := rightLineBound_nonneg
  positivity

private theorem shifted_left_edge_bound {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) {N : ℕ} (hN : 1 ≤ N) {t T u v : ℝ}
    (hT : 2 ≤ T) (htT : 2 * |t| ≤ T)
    (hu : u ∈ Set.Icc (-T - 1) (-T)) (hv : v ∈ Set.Icc T (T + 1))
    (hleft_ld : ∀ s : ℂ, s.re = 1 / 4 → s.im ∈ Set.Icc u v →
      ‖logDeriv ψ.LFunction s‖ ≤ contourLogDerivBound * Real.log ((d : ℝ) * (2 + (T + 1)))) :
    let F : ℂ → ℂ := fun s =>
      -logDeriv ψ.LFunction s * unitPerronKernel (N : ℝ) (s - (t : ℂ) * Complex.I)
    let L : ℝ := Real.log (4 * (d : ℝ) * (T + 2))
    ‖∫ y : ℝ in u..v, F (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (10 * contourLogDerivBound) * Real.sqrt ((N : ℝ) + 1) * L ^ 2 := by
  intro F L
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d from d.pos_of_neZero)
  have hL : 0 ≤ L := Real.log_nonneg (by nlinarith)
  have h1t := abs_le.mp (show |t| ≤ T / 2 by linarith)
  have hut : u - t ≤ 0 := by linarith [hu.2, h1t.1]
  have hvt : 0 ≤ v - t := by linarith [hv.1, h1t.2]
  have hY0_le : Real.log ((d : ℝ) * (2 + (T + 1))) ≤ L := by
    apply Real.log_le_log (by positivity)
    have hstep : 2 + (T + 1) ≤ 4 * (T + 2) := by linarith
    calc
      (d : ℝ) * (2 + (T + 1)) ≤ (d : ℝ) * (4 * (T + 2)) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 4 * (d : ℝ) * (T + 2) := by ring
  have hrootq : ((N : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ Real.sqrt ((N : ℝ) + 1) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsub_eq :
      (∫ y : ℝ in u..v, F (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ τ : ℝ in (u - t)..(v - t),
          (-logDeriv ψ.LFunction (((1 / 4 : ℂ) + (τ : ℂ) * Complex.I) + (t : ℂ) * Complex.I)) *
            unitPerronKernel (N : ℝ) ((1 / 4 : ℂ) + (τ : ℂ) * Complex.I) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun y : ℝ => F (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) t (a := u - t) (b := v - t)
    simp only [sub_add_cancel] at hcomp
    rw [← hcomp]
    apply intervalIntegral.integral_congr
    intro τ _
    dsimp only [F]
    have h1 : ((1 / 4 : ℝ) : ℂ) + ((τ + t : ℝ) : ℂ) * Complex.I =
        ((1 / 4 : ℂ) + (τ : ℂ) * Complex.I) + (t : ℂ) * Complex.I := by
      push_cast
      ring
    have h2 : (((1 / 4 : ℂ) + (τ : ℂ) * Complex.I) + (t : ℂ) * Complex.I) - (t : ℂ) * Complex.I =
        (1 / 4 : ℂ) + (τ : ℂ) * Complex.I := by ring
    rw [h1, h2]
  rw [hsub_eq]
  have hM_edge : 0 ≤ contourLogDerivBound * L := mul_nonneg contourLogDerivBound_pos.le hL
  have hedge := unit_kernel_left_edge
    (fun s => -logDeriv ψ.LFunction (s + (t : ℂ) * Complex.I)) hNpos hut hvt hM_edge (by
      intro τ hτ
      let s : ℂ := ((1 / 4 : ℂ) + (τ : ℂ) * Complex.I) + (t : ℂ) * Complex.I
      have hre : s.re = 1 / 4 := by simp [s]
      have him : s.im ∈ Set.Icc u v := by
        have him' : s.im = τ + t := by simp [s]
        rw [him']
        exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      rw [norm_neg]
      exact (hleft_ld s hre him).trans
        (mul_le_mul_of_nonneg_left hY0_le contourLogDerivBound_pos.le))
  have hlog_u : Real.log (1 + |u - t|) ≤ L := by
    apply Real.log_le_log (by linarith [abs_nonneg (u - t)])
    have habs : |u - t| ≤ 2 * T + 1 := by
      rw [abs_of_nonpos hut]
      linarith [hu.1, h1t.2]
    nlinarith only [hd1, hT, habs]
  have hlog_v : Real.log (1 + (v - t)) ≤ L := by
    apply Real.log_le_log (by linarith)
    nlinarith only [hd1, hT, hv.2, h1t.1]
  apply hedge.trans
  calc
    (5 * (contourLogDerivBound * L) * ((N : ℝ) + 1) ^ (1 / 4 : ℝ)) *
        (Real.log (1 + |u - t|) + Real.log (1 + (v - t)))
        ≤ (5 * (contourLogDerivBound * L) * Real.sqrt ((N : ℝ) + 1)) * (L + L) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hrootq (by linarith)
      · exact add_le_add hlog_u hlog_v
      · exact add_nonneg (Real.log_nonneg (by linarith [abs_nonneg (u - t)]))
          (Real.log_nonneg (by linarith))
      · positivity [contourLogDerivBound_pos]
    _ = (10 * contourLogDerivBound) * Real.sqrt ((N : ℝ) + 1) * L ^ 2 := by ring

private theorem shifted_horizontal_edge_bound {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) {N : ℕ} (hN : 1 ≤ N) {t T y : ℝ}
    (hT : 2 ≤ T) (hyt : T / 2 ≤ |y - t|) (hNT2 : ((N : ℝ) + 1) ^ 2 ≤ T)
    (hhor : ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 2 → s.im = y →
      ‖logDeriv ψ.LFunction s‖ ≤
        contourLogDerivBound * (1 + 3 * ((10 / Real.log (23 / 22)) *
          Real.log ((d : ℝ) * (2 + (T + 1))) + 1)) *
          Real.log ((d : ℝ) * (2 + (T + 1)))) :
    let F : ℂ → ℂ := fun s =>
      -logDeriv ψ.LFunction s * unitPerronKernel (N : ℝ) (s - (t : ℂ) * Complex.I)
    let L : ℝ := Real.log (4 * (d : ℝ) * (T + 2))
    let D : ℝ := 10 / Real.log (23 / 22)
    ‖∫ σ : ℝ in (1 / 4 : ℝ)..2, F ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (4 * contourLogDerivBound * (8 + 3 * D)) * Real.sqrt ((N : ℝ) + 1) * L ^ 2 := by
  intro F L D
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d from d.pos_of_neZero)
  have hD : 0 < D := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have hLhalf : 1 / 2 ≤ L := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show 2 ≤ 4 * (d : ℝ) * (T + 2) by nlinarith only [hd1, hT])
    dsimp only [L]
    linarith only [hh, Real.log_two_gt_d9]
  have hL : 0 ≤ L := by linarith only [hLhalf]
  have hroot1 : 1 ≤ Real.sqrt ((N : ℝ) + 1) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hY0_le : Real.log ((d : ℝ) * (2 + (T + 1))) ≤ L := by
    apply Real.log_le_log (by positivity)
    have hstep : 2 + (T + 1) ≤ 4 * (T + 2) := by linarith
    calc
      (d : ℝ) * (2 + (T + 1)) ≤ (d : ℝ) * (4 * (T + 2)) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 4 * (d : ℝ) * (T + 2) := by ring
  have hyt_ne : y - t ≠ 0 := by
    intro heq
    rw [heq, abs_zero] at hyt
    linarith
  have hfun :
      (∫ σ : ℝ in (1 / 4 : ℝ)..2, F ((σ : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ σ : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv ψ.LFunction (((σ : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I) + (t : ℂ) * Complex.I)) *
            unitPerronKernel (N : ℝ) ((σ : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro σ _
    dsimp only [F]
    have h1 : ((σ : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I) + (t : ℂ) * Complex.I =
        (σ : ℂ) + (y : ℂ) * Complex.I := by
      push_cast
      ring
    have h2 : ((σ : ℂ) + (y : ℂ) * Complex.I) - (t : ℂ) * Complex.I =
        (σ : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1, h2]
  rw [hfun]
  let M_hor : ℝ := contourLogDerivBound * (8 + 3 * D) * L ^ 2
  have hM_hor : 0 ≤ M_hor := by dsimp only [M_hor]; positivity [contourLogDerivBound_pos]
  have hedge := unit_kernel_horizontal_edge
    (fun s => -logDeriv ψ.LFunction (s + (t : ℂ) * Complex.I)) hNpos hyt_ne hM_hor (by
      intro σ hσ
      let s : ℂ := ((σ : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I) + (t : ℂ) * Complex.I
      have hre : s.re = σ := by simp [s]
      have him : s.im = y := by simp [s]
      rw [norm_neg]
      have hb := hhor s (hre ▸ hσ.1) (hre ▸ hσ.2) him
      have hY0_nn : 0 ≤ Real.log ((d : ℝ) * (2 + (T + 1))) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le hd1 (by linarith))
      have hfac : 1 + 3 * (D * Real.log ((d : ℝ) * (2 + (T + 1))) + 1) ≤ (8 + 3 * D) * L := by
        have hmul := mul_le_mul_of_nonneg_left hY0_le hD.le
        linarith only [hLhalf, hmul]
      apply hb.trans
      calc
        contourLogDerivBound * (1 + 3 * (D * Real.log ((d : ℝ) * (2 + (T + 1))) + 1)) *
            Real.log ((d : ℝ) * (2 + (T + 1)))
            ≤ contourLogDerivBound * ((8 + 3 * D) * L) * L := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hfac contourLogDerivBound_pos.le
          · exact hY0_le
          · exact hY0_nn
          · positivity [contourLogDerivBound_pos]
        _ = M_hor := by dsimp only [M_hor]; ring)
  apply hedge.trans
  have hdiv : ((N : ℝ) + 1) ^ 2 / |y - t| ≤ 2 := by
    have h1 : ((N : ℝ) + 1) ^ 2 / |y - t| ≤ ((N : ℝ) + 1) ^ 2 / (T / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hyt
    have h2 : ((N : ℝ) + 1) ^ 2 / (T / 2) = 2 * (((N : ℝ) + 1) ^ 2 / T) := by ring
    have h3 : ((N : ℝ) + 1) ^ 2 / T ≤ 1 := (div_le_one (by linarith)).2 hNT2
    linarith only [h1, h2, h3]
  calc
    2 * M_hor * ((N : ℝ) + 1) ^ 2 / |y - t|
        = 2 * M_hor * (((N : ℝ) + 1) ^ 2 / |y - t|) := by ring
    _ ≤ 2 * M_hor * 2 := mul_le_mul_of_nonneg_left hdiv (by linarith)
    _ = 4 * M_hor * 1 := by ring
    _ ≤ 4 * M_hor * Real.sqrt ((N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hroot1 (by linarith)
    _ = (4 * contourLogDerivBound * (8 + 3 * D)) * Real.sqrt ((N : ℝ) + 1) * L ^ 2 := by
      dsimp only [M_hor]; ring

theorem primitive_twisted_vonMangoldt_bound {d : ℕ} [NeZero d]
    (ψ : DirichletCharacter ℂ d) (hprim : ψ.IsPrimitive)
    {N : ℕ} (hN : 1 ≤ N) (t : ℝ)
    (hGRH : ∀ z : ℂ, 0 < z.re → z.re < 1 → ψ.LFunction z = 0 → z.re = 1 / 2) :
    let T : ℝ := 2 * |t| + ((N : ℝ) + 2) ^ 3 + 2
    ‖∑ n ∈ Finset.range (N + 1),
        ψ (n : ZMod d) * (vonMangoldt n : ℂ) * phase t n -
      (if ψ = 1 then (N : ℂ)^ (1 - t * I) / (1 - t * I) else 0)‖ ≤
      primTwistedConst * Real.sqrt ((N : ℝ) + 1) *
        (Real.log (4 * (d : ℝ) * (T + 2))) ^ 2 := by
  intro T
  let F : ℂ → ℂ := fun s =>
    -logDeriv ψ.LFunction s * unitPerronKernel (N : ℝ) (s - (t : ℂ) * Complex.I)
  let L : ℝ := Real.log (4 * (d : ℝ) * (T + 2))
  let D : ℝ := 10 / Real.log (23 / 22)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d from d.pos_of_neZero)
  have hT : 2 ≤ T := by
    dsimp only [T]
    have h1 : 0 ≤ 2 * |t| := by positivity
    have h2 : 0 ≤ ((N : ℝ) + 2) ^ 3 := by positivity
    linarith only [h1, h2]
  have htT : 2 * |t| ≤ T := by
    dsimp only [T]
    have h2 : 0 ≤ ((N : ℝ) + 2) ^ 3 := by positivity
    linarith only [h2]
  have hNT3 : ((N : ℝ) + 1) ^ 3 ≤ T := by
    have hle : ((N : ℝ) + 1) ^ 3 ≤ ((N : ℝ) + 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    dsimp only [T]
    linarith only [hle, abs_nonneg t]
  have hNT2 : ((N : ℝ) + 1) ^ 2 ≤ T := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
    have hsq : ((N : ℝ) + 1) ^ 2 ≤ ((N : ℝ) + 1) ^ 3 := by nlinarith only [h1]
    exact hsq.trans hNT3
  have hLhalf : 1 / 2 ≤ L := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show 2 ≤ 4 * (d : ℝ) * (T + 2) by nlinarith only [hd1, hT])
    dsimp only [L]
    linarith only [hh, Real.log_two_gt_d9]
  have hroot1 : 1 ≤ Real.sqrt ((N : ℝ) + 1) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  obtain ⟨hInt, hsharp⟩ := shifted_sharp_eq_right_integral ψ t N (by omega)
  obtain ⟨u, hu, v, hv, hsafe, hhor, hleft_ld⟩ := primitive_good_contour ψ hprim T hT hGRH
  have hu0 : u < 0 := by linarith only [hu.2, hT]
  have hv0 : 0 < v := by linarith only [hv.1, hT]
  have h1t := abs_le.mp (show |t| ≤ T / 2 by linarith only [htT])
  have hut : u ≤ t - T / 2 := by linarith only [hu.2, h1t.1]
  have hvt : t + T / 2 ≤ v := by linarith only [hv.1, h1t.2]
  have hW : ∀ s : ℂ, 0 < s.re →
      AnalyticAt ℂ (fun z => unitPerronKernel (N : ℝ) (z - (t : ℂ) * Complex.I)) s := by
    intro s hs
    have hshift : AnalyticAt ℂ (fun z : ℂ => z - (t : ℂ) * Complex.I) s := by fun_prop
    exact (unitPerronKernel_analyticAt hNpos (by simpa using hs)).comp hshift
  obtain ⟨Z, hZ, hrect⟩ := character_weighted_rectangle_of_GRH ψ
    (fun z => unitPerronKernel (N : ℝ) (z - (t : ℂ) * Complex.I)) hW
    (a := 1 / 4) (b := 2) (by norm_num) (by norm_num) (by norm_num) hu0 hv0 hGRH hsafe
  let S : ℝ := (120 / Real.log (23 / 22)) * Real.sqrt ((N : ℝ) + 1) * L ^ 2
  let mainTerm : ℂ := (N : ℂ) ^ (1 - t * I) / (1 - t * I)
  have hres : ‖rectangleBoundary (1 / 4) 2 u v F / (2 * Real.pi * Complex.I) -
      (if ψ = 1 then unitPerronKernel N (1 - t * I) else 0)‖ ≤ S := by
    have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    change rectangleBoundary (1 / 4) 2 u v F = _ at hrect
    rw [hrect, mul_div_cancel_left₀ _ hc]
    change ‖((if ψ = 1 then unitPerronKernel N (1 - t * I) else 0) -
        ∑ z ∈ Z, (analyticOrderNatAt ψ.LFunction z : ℂ) *
          unitPerronKernel N (z - t * I)) -
        (if ψ = 1 then unitPerronKernel N (1 - t * I) else 0)‖ ≤ S
    rw [sub_sub_cancel_left, norm_neg]
    have hzs := shifted_unitPerronKernel_zero_sum ψ hprim hNpos hT htT Z hGRH (fun z hz => by
      obtain ⟨h₀, h₁, hlo, hhi, hzero⟩ := (hZ z).1 hz
      exact ⟨h₀, h₁, abs_le.mpr ⟨by linarith only [hu.1, hlo], by linarith only [hv.2, hhi]⟩, hzero⟩)
    exact hzs.trans_eq (by dsimp only [S, L]; ring)
  have htail := right_tail_bound ψ hN hT hut hvt hNT3 hInt
  let A_edge : ℝ := (10 * contourLogDerivBound) * Real.sqrt ((N : ℝ) + 1) * L ^ 2
  have hleft : ‖∫ y : ℝ in u..v, F (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ A_edge :=
    shifted_left_edge_bound ψ hN hT htT hu hv hleft_ld
  let B_edge : ℝ :=
    (4 * contourLogDerivBound * (8 + 3 * D)) * Real.sqrt ((N : ℝ) + 1) * L ^ 2
  have hbot : ‖∫ σ : ℝ in (1 / 4 : ℝ)..2, F ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ B_edge := by
    have hut_abs : T / 2 ≤ |u - t| := by
      rw [abs_of_nonpos (by linarith only [hut, hT])]
      linarith only [hut]
    exact shifted_horizontal_edge_bound ψ hN hT hut_abs hNT2
      (fun s hs0 hs1 him => hhor s hs0 hs1 (Or.inl him))
  have htop : ‖∫ σ : ℝ in (1 / 4 : ℝ)..2, F ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤ B_edge := by
    have hvt_abs : T / 2 ≤ |v - t| := by
      rw [abs_of_nonneg (by linarith only [hvt, hT])]
      linarith only [hvt]
    exact shifted_horizontal_edge_bound ψ hN hT hvt_abs hNT2
      (fun s hs0 hs1 him => hhor s hs0 hs1 (Or.inr him))
  let A := if ψ = 1 then unitPerronKernel N (1 - t * I) else 0
  let B := if ψ = 1 then mainTerm else 0
  have hmid : ‖A - B‖ ≤ 1 := by
    by_cases hp : ψ = 1
    · simpa only [A, B, mainTerm, if_pos hp] using midpoint_power_close N hN t
    · simp [A, B, hp]
  have hmain := shiftedSharp_error_of_rectangle F (m := A) (m₀ := B)
    (a := 1 / 4) (b := 2) (u := u) (v := v) (S := S) (R := 8 * rightLineBound)
    (A := A_edge) (B := B_edge)
    (by simpa only [Complex.ofReal_ofNat] using hsharp) hres hmid
    (by simpa only [Complex.ofReal_ofNat] using htail) hleft hbot htop
  have hLsq : 1 / 4 ≤ L ^ 2 := by nlinarith only [hLhalf]
  have h1_le : 1 ≤ 4 * Real.sqrt ((N : ℝ) + 1) * L ^ 2 := by
    have hmul := mul_le_mul hroot1 hLsq (by norm_num) (Real.sqrt_nonneg _)
    linarith only [hmul]
  have hR_le : 8 * rightLineBound ≤ 32 * rightLineBound * Real.sqrt ((N : ℝ) + 1) * L ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1_le (show 0 ≤ 8 * rightLineBound by
      linarith only [rightLineBound_nonneg])
    linarith only [hmul]
  apply hmain.trans
  have hsum_eq :
      S + 32 * rightLineBound * Real.sqrt ((N : ℝ) + 1) * L ^ 2 + A_edge + 2 * B_edge +
          4 * Real.sqrt ((N : ℝ) + 1) * L ^ 2 =
        primTwistedConst * Real.sqrt ((N : ℝ) + 1) * L ^ 2 := by
    dsimp only [S, A_edge, B_edge, D, primTwistedConst]
    ring
  linarith only [h1_le, hR_le, hsum_eq]

end SpBWA.FrontierTwist

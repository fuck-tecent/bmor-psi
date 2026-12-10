import Conjectures.Goldbach.R32S0LeFour.Batch07
import Mathlib
import Conjectures.Goldbach.R32S0LeFour.Upper01

/- Adapted for version 4.36 and regrouped from elliotglazer/ternary-goldbach
   commit 3ca2fcf7e3dd1897ff242d8e482aa7f82abe263b, Apache License 2.0.
   Elliot Glazer and contributors, building on Charlie Reams,
   Copyright 2026 Charlie Reams, and the proof by Harald Helfgott. -/

-- TernaryGoldbach.Explicit.LGrowthLeft
noncomputable section
open Complex MeasureTheory Set Filter
open scoped Real

namespace TernaryGoldbach.Explicit

theorem norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : (0:ℝ) < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx']
  simp

theorem Gamma_le_one_of_mem {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : Real.Gamma x ≤ 1 := by
  have h := Real.convexOn_Gamma.le_max_of_mem_segment (x := 1) (y := 2) (z := x)
    (by norm_num) (by norm_num) (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rw [Real.Gamma_one, Real.Gamma_two, max_self] at h
  exact h

theorem Gamma_le_24 {x : ℝ} (h1 : 3 / 8 ≤ x) (h2 : x ≤ 5) : Real.Gamma x ≤ 24 := by
  have h38 : Real.Gamma (3 / 8) ≤ 8 / 3 := by
    have e := Real.Gamma_add_one (s := 3 / 8) (by norm_num)
    have h := Gamma_le_one_of_mem (x := 3 / 8 + 1) (by norm_num) (by norm_num)
    rw [e] at h
    nlinarith
  have h5 : Real.Gamma 5 = 24 := by
    rw [show (5:ℝ) = ((4:ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have h := Real.convexOn_Gamma.le_max_of_mem_segment (x := 3 / 8) (y := 5) (z := x)
    (by norm_num) (by norm_num) (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rw [h5] at h
  exact h.trans (max_le (by linarith) le_rfl)

theorem norm_sin_le_exp (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h : ‖Complex.sin w‖ ≤ (Real.exp w.im + Real.exp (-w.im)) / 2 := by
    rw [Complex.sin, norm_div, norm_mul]
    simp only [Complex.norm_I, mul_one, Complex.norm_ofNat]
    rw [div_le_div_iff_of_pos_right (by norm_num)]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [Complex.norm_exp, Complex.norm_exp]
    simp [Complex.mul_re, add_comm]
  refine h.trans ?_
  rcases le_total 0 w.im with hw | hw
  · rw [abs_of_nonneg hw]
    have := Real.exp_le_exp.2 (show -w.im ≤ w.im by linarith); linarith
  · rw [abs_of_nonpos hw]
    have := Real.exp_le_exp.2 (show w.im ≤ -w.im by linarith); linarith

theorem norm_Gamma_ge {w : ℂ} (h1 : -4 ≤ w.re) (h2 : w.re ≤ 5 / 8) (him : w.im ≠ 0) :
    π * Real.exp (-(π * |w.im|)) / 24 ≤ ‖Complex.Gamma w‖ := by
  have hrefl := Complex.Gamma_mul_Gamma_one_sub w
  have hsin : Complex.sin (π * w) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k hk
    have := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.intCast_re, Complex.intCast_im, mul_zero] at this
    exact him ((mul_eq_zero.1 this).resolve_left Real.pi_ne_zero)
  have hre1 : 0 < (1 - w).re := by simp; linarith
  have hG1 : ‖Complex.Gamma (1 - w)‖ ≤ 24 :=
    (norm_Gamma_le_Gamma_re hre1).trans (Gamma_le_24 (by simp; linarith) (by simp; linarith))
  have hsinb : ‖Complex.sin (π * w)‖ ≤ Real.exp (π * |w.im|) := by
    refine (norm_sin_le_exp _).trans (le_of_eq ?_)
    congr 1
    simp [abs_mul, abs_of_pos Real.pi_pos]
  have hprod : ‖Complex.Gamma w‖ * ‖Complex.Gamma (1 - w)‖ = π / ‖Complex.sin (π * w)‖ := by
    rw [← norm_mul, hrefl, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hs0 : 0 < ‖Complex.sin (π * w)‖ := norm_pos_iff.2 hsin
  have hG1pos : 0 < ‖Complex.Gamma (1 - w)‖ := by
    rcases (norm_nonneg (Complex.Gamma (1 - w))).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hprod
      exact absurd hprod.symm (div_ne_zero Real.pi_ne_zero hs0.ne')
  have e1 : ‖Complex.Gamma w‖ = π / (‖Complex.sin (π * w)‖ * ‖Complex.Gamma (1 - w)‖) := by
    rw [div_mul_eq_div_div, ← hprod]; field_simp
  rw [e1]
  have hden : ‖Complex.sin (π * w)‖ * ‖Complex.Gamma (1 - w)‖ ≤ 24 * Real.exp (π * |w.im|) := by
    have := mul_le_mul hsinb hG1 hG1pos.le (Real.exp_pos _).le
    linarith
  calc π * Real.exp (-(π * |w.im|)) / 24 = π / (24 * Real.exp (π * |w.im|)) := by
        rw [Real.exp_neg]; field_simp
    _ ≤ π / (‖Complex.sin (π * w)‖ * ‖Complex.Gamma (1 - w)‖) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hden

theorem norm_cpow_pi (s : ℂ) : ‖(π : ℂ) ^ s‖ = π ^ s.re := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]

theorem norm_Gammaℝ_le {s : ℂ} (h1 : 3 / 4 ≤ s.re) (h2 : s.re ≤ 10) : ‖Gammaℝ s‖ ≤ 24 := by
  rw [Gammaℝ_def, norm_mul, norm_cpow_pi]
  have hre : (s / 2).re = s.re / 2 := by simp
  have hpi : π ^ (-s / 2).re ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
    simp; linarith
  have hG : ‖Complex.Gamma (s / 2)‖ ≤ 24 :=
    (norm_Gamma_le_Gamma_re (by rw [hre]; linarith)).trans (Gamma_le_24 (by rw [hre]; linarith)
      (by rw [hre]; linarith))
  calc π ^ (-s / 2).re * ‖Complex.Gamma (s / 2)‖ ≤ 1 * 24 :=
        mul_le_mul hpi hG (norm_nonneg _) (by norm_num)
    _ = 24 := by ring

theorem norm_Gammaℝ_ge {w : ℂ} (h1 : -8 ≤ w.re) (h2 : w.re ≤ 5 / 4) (him : w.im ≠ 0) :
    0.0628 * Real.exp (-(π * |w.im| / 2)) ≤ ‖Gammaℝ w‖ := by
  rw [Gammaℝ_def, norm_mul, norm_cpow_pi]
  have hre : (w / 2).re = w.re / 2 := by simp
  have him2 : (w / 2).im = w.im / 2 := by simp
  have hG := norm_Gamma_ge (w := w / 2) (by rw [hre]; linarith) (by rw [hre]; linarith)
    (by rw [him2]; exact div_ne_zero him two_ne_zero)
  rw [him2, abs_div, abs_two] at hG
  have hpi : 0.48 ≤ π ^ (-w / 2).re := by
    have he : (-w / 2).re = -(w.re / 2) := by simp; ring
    rw [he]
    have : π ^ (-(5 / 8 : ℝ)) ≤ π ^ (-(w.re / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
    refine le_trans ?_ this
    rw [Real.rpow_neg Real.pi_pos.le, le_inv_comm₀ (by norm_num) (by positivity)]
    have hx : 0 ≤ π ^ (5 / 8 : ℝ) := by positivity
    have h8 : (π ^ (5 / 8 : ℝ)) ^ 8 = π ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; norm_num
    have h5 : π ^ 5 ≤ (0.48⁻¹ : ℝ) ^ 8 := by
      have := Real.pi_lt_d2
      calc π ^ 5 ≤ 3.15 ^ 5 := pow_le_pow_left₀ Real.pi_pos.le this.le 5
        _ ≤ (0.48⁻¹ : ℝ) ^ 8 := by norm_num
    rw [← h8] at h5
    exact (pow_le_pow_iff_left₀ hx (by norm_num) (by norm_num : (8:ℕ) ≠ 0)).1 h5
  have hpi3 := Real.pi_gt_d2
  have e : π * |w.im| / 2 = π * (|w.im| / 2) := by ring
  rw [e]
  calc 0.0628 * Real.exp (-(π * (|w.im| / 2)))
      ≤ 0.48 * (π * Real.exp (-(π * (|w.im| / 2))) / 24) := by
        have := Real.exp_pos (-(π * (|w.im| / 2)))
        nlinarith
    _ ≤ π ^ (-w / 2).re * ‖Complex.Gamma (w / 2)‖ :=
        mul_le_mul hpi hG (by positivity) (by positivity)

theorem norm_inv_Gamma_le {w : ℂ} (h1 : -4 ≤ w.re) (h2 : w.re ≤ 5 / 8) :
    ‖(Complex.Gamma w)⁻¹‖ ≤ 24 / π * Real.exp (π * |w.im|) := by
  by_cases hΓ : Complex.Gamma w = 0
  · rw [hΓ, inv_zero, norm_zero]; positivity
  have hre1 : 0 < (1 - w).re := by simp; linarith
  have hΓ1 : Complex.Gamma (1 - w) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre1
  have hrefl := Complex.Gamma_mul_Gamma_one_sub w
  have hsin : Complex.sin (π * w) ≠ 0 := by
    intro h; rw [h, div_zero] at hrefl; exact mul_ne_zero hΓ hΓ1 hrefl
  have e : (Complex.Gamma w)⁻¹ = Complex.Gamma (1 - w) * Complex.sin (π * w) / π := by
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    rw [show Complex.Gamma w * Complex.Gamma (1 - w) * Complex.sin (w * π) =
      (Complex.Gamma w * Complex.Gamma (1 - w)) * Complex.sin (π * w) by ring, hrefl]
    field_simp
  have hG1 : ‖Complex.Gamma (1 - w)‖ ≤ 24 :=
    (norm_Gamma_le_Gamma_re hre1).trans (Gamma_le_24 (by simp; linarith) (by simp; linarith))
  have hsinb : ‖Complex.sin (π * w)‖ ≤ Real.exp (π * |w.im|) := by
    refine (norm_sin_le_exp _).trans (le_of_eq ?_)
    congr 1
    simp [abs_mul, abs_of_pos Real.pi_pos]
  rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [div_le_iff₀ Real.pi_pos]
  calc ‖Complex.Gamma (1 - w)‖ * ‖Complex.sin (π * w)‖ ≤ 24 * Real.exp (π * |w.im|) :=
        mul_le_mul hG1 hsinb (norm_nonneg _) (by norm_num)
    _ = 24 / π * Real.exp (π * |w.im|) * π := by field_simp

theorem norm_inv_Gammaℝ_le {w : ℂ} (h1 : -8 ≤ w.re) (h2 : w.re ≤ 5 / 4) :
    ‖(Gammaℝ w)⁻¹‖ ≤ 16 * Real.exp (π * |w.im| / 2) := by
  rw [Gammaℝ_def, mul_inv, norm_mul, ← Complex.cpow_neg, norm_cpow_pi]
  have hre : (w / 2).re = w.re / 2 := by simp
  have him2 : (w / 2).im = w.im / 2 := by simp
  have hG := norm_inv_Gamma_le (w := w / 2) (by rw [hre]; linarith) (by rw [hre]; linarith)
  rw [him2, abs_div, abs_two] at hG
  have hpi : π ^ (-(-w / 2)).re ≤ 0.48⁻¹ := by
    have he : (-(-w / 2)).re = w.re / 2 := by simp; ring
    rw [he]
    have : π ^ (w.re / 2) ≤ π ^ (5 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
    refine this.trans ?_
    have hx : 0 ≤ π ^ (5 / 8 : ℝ) := by positivity
    have h8 : (π ^ (5 / 8 : ℝ)) ^ 8 = π ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; norm_num
    have h5 : π ^ 5 ≤ (0.48⁻¹ : ℝ) ^ 8 := by
      have := Real.pi_lt_d2
      calc π ^ 5 ≤ 3.15 ^ 5 := pow_le_pow_left₀ Real.pi_pos.le this.le 5
        _ ≤ (0.48⁻¹ : ℝ) ^ 8 := by norm_num
    rw [← h8] at h5
    exact (pow_le_pow_iff_left₀ hx (by norm_num) (by norm_num : (8:ℕ) ≠ 0)).1 h5
  have hpi3 := Real.pi_gt_d2
  have e : π * |w.im| / 2 = π * (|w.im| / 2) := by ring
  rw [e]
  calc π ^ (-(-w / 2)).re * ‖(Complex.Gamma (w / 2))⁻¹‖
      ≤ 0.48⁻¹ * (24 / π * Real.exp (π * (|w.im| / 2))) :=
        mul_le_mul hpi hG (norm_nonneg _) (by norm_num)
    _ ≤ 16 * Real.exp (π * (|w.im| / 2)) := by
        have hE := Real.exp_pos (π * (|w.im| / 2))
        have : 0.48⁻¹ * (24 / π) ≤ 16 := by
          rw [show (0.48⁻¹ : ℝ) * (24 / π) = 50 / π by norm_num; ring, div_le_iff₀ Real.pi_pos]
          linarith
        nlinarith

theorem norm_rootNumber {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    ‖DirichletCharacter.rootNumber χ‖ = 1 := by
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hg : ‖gaussSum χ ZMod.stdAddChar‖ = √N := by
    rw [← TernaryGoldbach.norm_sq_gaussSum_of_isPrimitive hχ, Real.sqrt_sq (norm_nonneg _)]
  rw [DirichletCharacter.rootNumber, norm_div, norm_div, hg, norm_pow, Complex.norm_I, one_pow,
    div_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne N))]
  have : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  rw [this, ← Real.sqrt_eq_rpow, div_self (Real.sqrt_pos.2 hN).ne']

theorem norm_LFunction_left {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) {z : ℂ} (h1 : -8 ≤ z.re) (h2 : z.re ≤ 1 / 4) :
    ‖χ.LFunction z‖ ≤ 512 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|z.im| + 9) *
      Real.exp (π * |z.im| / 2) := by
  have hN : N ≠ 1 := by
    rintro rfl; exact hχ1 (Subsingleton.elim _ _)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set s := 1 - z with hs
  have hz : z = 1 - s := by rw [hs]; ring
  have hsre : s.re = 1 - z.re := by simp [hs]
  have hsim : s.im = -z.im := by simp [hs]
  have hσ1 : 3 / 4 ≤ s.re := by rw [hsre]; linarith
  have hσ2 : s.re ≤ 9 := by rw [hsre]; linarith
  have hχi : χ⁻¹ ≠ 1 := fun h => hχ1 (inv_eq_one.1 h)
  have hGs : ‖DirichletCharacter.gammaFactor χ⁻¹ s‖ ≤ 24 := by
    rcases χ⁻¹.even_or_odd with he | ho
    · rw [he.gammaFactor_def]; exact norm_Gammaℝ_le hσ1 (by linarith)
    · rw [ho.gammaFactor_def]; exact norm_Gammaℝ_le (by simp; linarith) (by simp; linarith)
  have hΛ : DirichletCharacter.completedLFunction χ⁻¹ s =
      DirichletCharacter.gammaFactor χ⁻¹ s * χ⁻¹.LFunction s := by
    have hGs0 : DirichletCharacter.gammaFactor χ⁻¹ s ≠ 0 := by
      rcases χ⁻¹.even_or_odd with he | ho
      · rw [he.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by linarith)
      · rw [ho.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ s (Or.inr hN)]
    field_simp
  have hG1 : ‖(DirichletCharacter.gammaFactor χ (1 - s))⁻¹‖ ≤ 16 * Real.exp (π * |z.im| / 2) := by
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def, ← hz]; exact norm_inv_Gammaℝ_le h1 (by linarith)
    · rw [ho.gammaFactor_def, ← hz]
      have := norm_inv_Gammaℝ_le (w := z + 1) (by simp; linarith) (by simp; linarith)
      simpa using this
  have hL : χ.LFunction z = (N : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ *
      (DirichletCharacter.gammaFactor χ⁻¹ s * χ⁻¹.LFunction s) *
        (DirichletCharacter.gammaFactor χ (1 - s))⁻¹ := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inr hN), hz,
      hχ.completedLFunction_one_sub s, hΛ, div_eq_mul_inv]
  rw [hL, norm_mul, norm_mul, norm_mul, norm_mul, norm_rootNumber hχ, mul_one,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne N))]
  have hNp : (N : ℝ) ^ (s - 1 / 2).re ≤ (N : ℝ) ^ 9 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by simp; push_cast; linarith)
  have hLs : ‖χ⁻¹.LFunction s‖ ≤ ((N : ℝ) + 1) * (|z.im| + 9) / (3 / 4) := by
    refine (norm_LFunction_le hχi (by linarith)).trans ?_
    have hsn : ‖s‖ ≤ |z.im| + 9 := by
      refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
      rw [hsim, abs_neg, abs_of_pos (by linarith : (0:ℝ) < s.re)]; linarith
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsn (by positivity)) (by norm_num) hσ1
  calc (N : ℝ) ^ (s - 1 / 2).re * (‖DirichletCharacter.gammaFactor χ⁻¹ s‖ * ‖χ⁻¹.LFunction s‖) *
        ‖(DirichletCharacter.gammaFactor χ (1 - s))⁻¹‖
      ≤ (N : ℝ) ^ 9 * (24 * (((N : ℝ) + 1) * (|z.im| + 9) / (3 / 4))) *
          (16 * Real.exp (π * |z.im| / 2)) := by
        gcongr
    _ = 512 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|z.im| + 9) * Real.exp (π * |z.im| / 2) := by ring

end TernaryGoldbach.Explicit
end

-- TernaryGoldbach.Explicit.Landau
noncomputable section
open Complex Metric Set Filter Topology

namespace TernaryGoldbach.Explicit

variable {f : ℂ → ℂ} {c : ℂ} {R : ℝ}

noncomputable abbrev divB (f : ℂ → ℂ) (c : ℂ) (R : ℝ) := MeromorphicOn.divisor f (closedBall c R)

theorem divB_finite (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : (divB f c R).support.Finite :=
  (divB f c R).finiteSupport (isCompact_closedBall c R)

noncomputable def zerosIn (f : ℂ → ℂ) (c : ℂ) (R r : ℝ) : Finset ℂ :=
  (divB_finite f c R).toFinset.filter fun u => ‖u - c‖ < r

theorem preperfect_closedBall (hR : 0 < R) : Preperfect (closedBall c R) := by
  rw [← closure_ball c hR.ne']
  exact (isOpen_ball.preperfect).perfect_closure.acc

theorem factor_ball (hf : Differentiable ℂ f) (hfc : f c ≠ 0) (hR : 0 < R) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c R) ∧ (∀ z ∈ ball c (R / 2), g z ≠ 0) ∧
      ∀ z ∈ closedBall c R,
        f z = (∏ u ∈ zerosIn f c R (R / 2), (z - u) ^ (divB f c R u).toNat) * g z := by
  have hfa : AnalyticOnNhd ℂ f (closedBall c R) := fun z _ => hf.analyticAt z
  have hfa' : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have hc0 : analyticOrderAt f c ≠ ⊤ := by
    rw [(hf.analyticAt c).analyticOrderAt_eq_zero.2 hfc]; simp
  have h₂f : ∀ u : closedBall c R, meromorphicOrderAt f u ≠ ⊤ := fun u => by
    rw [(hf.analyticAt u).meromorphicOrderAt_eq]
    have := hfa'.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ c)
      (mem_univ (u : ℂ)) hc0
    intro h
    apply this
    cases hk : analyticOrderAt f u <;> simp_all
  obtain ⟨g, hg, hg0, hfg⟩ := hfa.meromorphicOn.extract_zeros_poles h₂f (divB_finite f c R)
  set D := divB f c R with hD
  set S := (divB_finite f c R).toFinset with hS
  have hDnn : ∀ u, 0 ≤ D u := fun u => (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfa) u

  have hP : ∀ z, (∏ᶠ u, (· - u) ^ D u) z = ∏ u ∈ S, (z - u) ^ (D u).toNat := by
    intro z
    rw [Function.FactorizedRational.finprod_eq_fun (divB_finite f c R)]
    simp only
    rw [finprod_eq_prod_of_mulSupport_subset (s := S)]
    · refine Finset.prod_congr rfl fun u _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (hDnn u)]
    · intro u hu
      rw [Function.mem_mulSupport] at hu
      simp only [hS, Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro h0; apply hu; rw [h0, zpow_zero]

  have heq : ∀ z ∈ closedBall c R, f z = (∏ u ∈ S, (z - u) ^ (D u).toNat) * g z := by
    intro z hz
    have hPa : AnalyticAt ℂ (fun z => (∏ u ∈ S, (z - u) ^ (D u).toNat) * g z) z := by
      refine AnalyticAt.mul ?_ (hg z hz)
      exact Finset.analyticAt_fun_prod _ fun u _ => ((analyticAt_id.sub analyticAt_const).pow _)
    have hfg' : f =ᶠ[codiscreteWithin (closedBall c R)]
        (fun z => (∏ u ∈ S, (z - u) ^ (D u).toNat) * g z) := by
      refine hfg.trans (Filter.Eventually.of_forall fun w => ?_)
      simp only [Pi.smul_apply', smul_eq_mul]
      rw [hP w]
    have h := (hf.analyticAt z).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
      hPa.meromorphicAt hz (preperfect_closedBall hR) hfg'
    exact tendsto_nhds_unique ((hf.continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
      (hPa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.congr' h.symm)

  set Sout := S.filter fun u => ¬ ‖u - c‖ < R / 2
  refine ⟨fun z => (∏ u ∈ Sout, (z - u) ^ (D u).toNat) * g z, ?_, ?_, ?_⟩
  · intro z hz
    refine AnalyticAt.mul ?_ (hg z hz)
    exact Finset.analyticAt_fun_prod _ fun u _ => ((analyticAt_id.sub analyticAt_const).pow _)
  · intro z hz
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ ?_)
      (hg0 ⟨z, ball_subset_closedBall (ball_subset_ball (by linarith) hz)⟩)
    intro h
    rw [sub_eq_zero] at h
    rw [Finset.mem_filter] at hu
    rw [mem_ball, dist_eq_norm, h] at hz
    exact hu.2 hz
  · intro z hz
    rw [heq z hz, zerosIn, ← mul_assoc, Finset.prod_filter_mul_prod_filter_not]

noncomputable def Pin (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  ∏ u ∈ zerosIn f c R (R / 2), (z - u) ^ (divB f c R u).toNat

theorem mem_zerosIn {f : ℂ → ℂ} {c u : ℂ} {R r : ℝ} (hu : u ∈ zerosIn f c R r) :
    ‖u - c‖ < r ∧ divB f c R u ≠ 0 := by
  rw [zerosIn, Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support] at hu
  exact ⟨hu.2, hu.1⟩

theorem ne_of_mem_zerosIn (hf : Differentiable ℂ f) (hfc : f c ≠ 0) {u : ℂ} {r : ℝ}
    (hu : u ∈ zerosIn f c R r) : u ≠ c := by
  rintro rfl
  apply (mem_zerosIn hu).2
  by_cases hcR : u ∈ closedBall u R
  · rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (closedBall u R)) hcR,
      (hf.analyticAt u).analyticOrderAt_eq_zero.2 hfc]
    simp
  · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hcR

theorem logDeriv_Pin {z : ℂ} (hz : ∀ u ∈ zerosIn f c R (R / 2), z ≠ u) :
    logDeriv (Pin f c R) z = ∑ u ∈ zerosIn f c R (R / 2), ((divB f c R u).toNat : ℂ) / (z - u) := by
  have e : Pin f c R = ∏ u ∈ zerosIn f c R (R / 2), (fun z => (z - u) ^ (divB f c R u).toNat) := by
    ext w; simp [Pin, Finset.prod_apply]
  rw [e, logDeriv_prod (f := fun (u : ℂ) (w : ℂ) => (w - u) ^ (divB f c R u).toNat) (x := z)
    (fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hz u hu)))
    (fun u _ => (differentiableAt_id.sub_const u).pow _)]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hd : DifferentiableAt ℂ (fun w : ℂ => w - u) z := differentiableAt_id.sub_const u
  rw [logDeriv_fun_pow hd, logDeriv_apply, deriv_sub_const, deriv_id'']
  ring

set_option maxHeartbeats 1000000 in

theorem landau (hf : Differentiable ℂ f) (hfc : f c ≠ 0) (hR : 0 < R) {B : ℝ}
    (hB : ∀ z ∈ closedBall c R, ‖f z‖ ≤ B) (hBc : ‖f c‖ < B) {z : ℂ} (hz : z ∈ closedBall c (R / 4))
    (hfz : f z ≠ 0) :
    ‖logDeriv f z - ∑ u ∈ zerosIn f c R (R / 2), ((divB f c R u).toNat : ℂ) / (z - u)‖ ≤
      48 * Real.log (B / ‖f c‖) / R := by
  obtain ⟨g, hg, hg0, hfg⟩ := factor_ball hf hfc hR
  set Z := zerosIn f c R (R / 2) with hZ
  set A := Real.log (B / ‖f c‖) with hA
  have hfc0 : 0 < ‖f c‖ := norm_pos_iff.2 hfc
  have hA0 : 0 < A := Real.log_pos (by rw [one_lt_div hfc0]; exact hBc)
  have hcR : c ∈ closedBall c R := mem_closedBall_self hR.le
  have hfg' : ∀ w ∈ closedBall c R, f w = Pin f c R w * g w := hfg

  have hPc : Pin f c R c ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (sub_ne_zero.2 (ne_of_mem_zerosIn hf hfc hu).symm)
  have hgc : g c ≠ 0 := hg0 c (mem_ball_self (by linarith))

  have hgd : DifferentiableOn ℂ g (closedBall c R) := hg.differentiableOn
  have hmax : ∀ w ∈ closedBall c R, ‖g w‖ ≤ B / ‖Pin f c R c‖ := by
    intro w hw
    have hdc : DiffContOnCl ℂ g (ball c R) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball c hR.ne']; exact hgd
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc (fun v hv => ?_)
      (by rw [closure_ball c hR.ne']; exact hw)
    rw [frontier_ball c hR.ne', mem_sphere, dist_eq_norm] at hv
    have hvR : v ∈ closedBall c R := by rw [mem_closedBall, dist_eq_norm, hv]
    have hPv : ‖Pin f c R c‖ ≤ ‖Pin f c R v‖ := by
      simp only [Pin, norm_prod, norm_pow]
      refine Finset.prod_le_prod₀ (fun u _ => by positivity) fun u hu => ?_
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      have h1 := (mem_zerosIn hu).1
      have h2 : ‖v - c‖ ≤ ‖v - u‖ + ‖u - c‖ := by
        calc ‖v - c‖ = ‖(v - u) + (u - c)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      rw [norm_sub_rev c u]; linarith
    have hPv0 : 0 < ‖Pin f c R c‖ := norm_pos_iff.2 hPc
    have := hB v hvR
    rw [hfg' v hvR, norm_mul] at this
    rw [le_div_iff₀ hPv0]
    calc ‖g v‖ * ‖Pin f c R c‖ ≤ ‖g v‖ * ‖Pin f c R v‖ := mul_le_mul_of_nonneg_left hPv (norm_nonneg _)
      _ = ‖Pin f c R v‖ * ‖g v‖ := by ring
      _ ≤ B := this
  have hgc' : ‖g c‖ = ‖f c‖ / ‖Pin f c R c‖ := by
    rw [hfg' c hcR, norm_mul]; field_simp

  set r := R / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hball : ball c r ⊆ closedBall c R := fun w hw =>
    ball_subset_closedBall (ball_subset_ball (by rw [hr]; linarith) hw)
  have hqd : DifferentiableOn ℂ (fun w => deriv g w / g w) (ball c r) := by
    intro w hw
    have hga : AnalyticAt ℂ g w := hg w (hball hw)
    exact (hga.deriv.differentiableAt.div hga.differentiableAt (hg0 w hw)).differentiableWithinAt
  obtain ⟨H, hHc, hH⟩ := hqd.isExactOn_ball.with_val_at c 0
  have hexp : ∀ w ∈ ball c r, g w = g c * Complex.exp (H w) := by
    have hE : ∀ w ∈ ball c r, HasDerivAt (fun w => g w * Complex.exp (-H w)) 0 w := by
      intro w hw
      have hga : HasDerivAt g (deriv g w) w := (hg w (hball hw)).differentiableAt.hasDerivAt
      have := hga.mul (hH w hw).neg.cexp
      refine this.congr_deriv ?_
      have hgw := hg0 w hw
      field_simp
      ring
    intro w hw
    have h := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
      (f := fun w => g w * Complex.exp (-H w))
      (fun w hw => (hE w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hE w hw).deriv) hw (mem_ball_self hr0)
    simp only [hHc, neg_zero, Complex.exp_zero, mul_one] at h
    calc g w = g w * Complex.exp (-H w) * Complex.exp (H w) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = g c * Complex.exp (H w) := by rw [h]
  have hReH : ∀ w ∈ ball c r, (H w).re ≤ A := by
    intro w hw
    have h1 : ‖g w‖ = ‖g c‖ * Real.exp (H w).re := by
      rw [hexp w hw, norm_mul, Complex.norm_exp]
    have h2 := hmax w (hball hw)
    have hgc0 : 0 < ‖g c‖ := norm_pos_iff.2 hgc
    rw [hA, Real.le_log_iff_exp_le (div_pos (by linarith) hfc0)]
    rw [h1, hgc'] at h2
    have hPc0 : 0 < ‖Pin f c R c‖ := norm_pos_iff.2 hPc
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hPc0] at h2
    rw [le_div_iff₀ hfc0]; linarith

  have hBC : ∀ w ∈ closedBall c (3 * R / 8), ‖H w‖ ≤ 6 * A := by
    intro w hw
    have hFd : DifferentiableOn ℂ (fun v => H (c + v)) (ball 0 r) := by
      intro v hv
      have hv' : c + v ∈ ball c r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; rwa [mem_ball, dist_zero_right] at hv
      exact ((hH _ hv').differentiableAt.comp v
        (differentiableAt_const _ |>.add differentiableAt_id)).differentiableWithinAt
    have hFre : Set.MapsTo (fun v => H (c + v)) (ball 0 r) {z | z.re ≤ A} := by
      intro v hv
      have hv' : c + v ∈ ball c r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; rwa [mem_ball, dist_zero_right] at hv
      exact hReH _ hv'
    have hwv : w - c ∈ ball (0:ℂ) r := by
      rw [mem_ball, dist_zero_right]
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [hr]; linarith
    have h := Complex.borelCaratheodory_zero hA0 hFd hFre hr0 hwv (by simp [hHc])
    simp only [add_sub_cancel] at h
    have hn : ‖w - c‖ ≤ 3 * R / 8 := by rwa [mem_closedBall, dist_eq_norm] at hw
    refine h.trans ?_
    rw [div_le_iff₀ (by rw [hr]; linarith)]
    rw [hr]; nlinarith [norm_nonneg (w - c)]

  have hzc : ‖z - c‖ ≤ R / 4 := by rwa [mem_closedBall, dist_eq_norm] at hz
  have hzr : z ∈ ball c r := by rw [mem_ball, dist_eq_norm, hr]; linarith
  have hderiv : ‖deriv H z‖ ≤ 6 * A / (R / 8) := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) ?_ (fun w hw => ?_)
    · refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball z (by linarith : R / 8 ≠ 0)]
      intro w hw
      refine (hH w ?_).differentiableAt.differentiableWithinAt
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball, dist_eq_norm, hr]
      have : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := by
        calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      linarith
    · refine hBC w ?_
      rw [mem_sphere, dist_eq_norm] at hw
      rw [mem_closedBall, dist_eq_norm]
      have : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := by
        calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      linarith

  have hzZ : ∀ u ∈ Z, z ≠ u := by
    intro u hu h
    rw [h] at hfz
    apply hfz
    have hu' := (mem_zerosIn hu).2
    have hucR : u ∈ closedBall c R := by
      rw [mem_closedBall, dist_eq_norm]; linarith [(mem_zerosIn hu).1]
    rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (closedBall c R)) hucR] at hu'
    by_contra hne
    exact hu' (by rw [(hf.analyticAt u).analyticOrderAt_eq_zero.2 hne]; simp)
  have hPz : Pin f c R z ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hzZ u hu))
  have hgz : g z ≠ 0 := hg0 z hzr
  have hloc : f =ᶠ[𝓝 z] fun w => Pin f c R w * g w := by
    have : ball c R ∈ 𝓝 z := isOpen_ball.mem_nhds (by rw [mem_ball, dist_eq_norm]; linarith)
    filter_upwards [this] with w hw
    exact hfg' w (ball_subset_closedBall hw)
  have hPd : DifferentiableAt ℂ (Pin f c R) z := by
    have : Pin f c R = fun w => ∏ u ∈ Z, (w - u) ^ (divB f c R u).toNat := rfl
    rw [this]
    exact DifferentiableAt.fun_finsetProd fun u _ => (differentiableAt_id.sub_const u).pow _
  have hgd' : DifferentiableAt ℂ g z := (hg z (hball hzr)).differentiableAt
  have hlog : logDeriv f z = logDeriv (Pin f c R) z + deriv H z := by
    rw [(logDeriv_congr_nhds hloc).eq_of_nhds]
    have := logDeriv_mul (f := Pin f c R) (g := g) z hPz hgz hPd hgd'
    rw [show (fun w => Pin f c R w * g w) = Pin f c R * g from rfl, this, (hH z hzr).deriv,
      logDeriv_apply g]
  rw [hlog, logDeriv_Pin hzZ, add_sub_cancel_left]
  refine hderiv.trans (le_of_eq ?_)
  field_simp
  ring

end TernaryGoldbach.Explicit
end

-- TernaryGoldbach.Explicit.ZeroCount
noncomputable section
open Complex MeasureTheory Set Filter Metric
open scoped Real

namespace TernaryGoldbach.Explicit

variable {q : ℕ} [NeZero q]

theorem norm_LFunction_two_ge (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.re = 2) :
    2 - π ^ 2 / 6 ≤ ‖χ.LFunction s‖ := by
  have hs1 : 1 < s.re := by rw [hs]; norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1, LSeries]
  have hsum := χ.LSeriesSummable_of_one_lt_re hs1
  rw [hsum.tsum_eq_add_tsum_ite 1]
  have h1 : LSeries.term (fun n => χ (n : ZMod q)) s 1 = 1 := by
    simp [LSeries.term]
  rw [h1]
  set c : ℕ → ℝ := fun n => if n = 1 then 0 else 1 / (n : ℝ) ^ 2
  have hc : HasSum c (π ^ 2 / 6 - 1) := by
    have h := hasSum_zeta_two
    have h' := h.summable.tsum_eq_add_tsum_ite 1
    rw [h.tsum_eq] at h'
    have : ∑' n, c n = π ^ 2 / 6 - 1 := by simp only [c]; norm_num at h' ⊢; linarith
    rw [← this]
    exact (h.summable.congr_cofinite (by
      filter_upwards [Filter.eventually_cofinite_ne 1] with n hn
      simp [c, hn])).hasSum
  have hb : ‖∑' n, (if n = 1 then 0 else LSeries.term (fun n => χ (n : ZMod q)) s n)‖ ≤
      π ^ 2 / 6 - 1 := by
    refine tsum_of_norm_bounded hc fun n => ?_
    by_cases hn : n = 1
    · simp [c, hn]
    · simp only [c, hn, ite_false]
      rw [LSeries.norm_term_eq]
      split_ifs with h0
      · simp [h0]
      · rw [hs]
        have hn0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h0
        have : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
        rw [Real.rpow_two]
        exact div_le_div_of_nonneg_right this (by positivity)
  have := norm_sub_norm_le (1 : ℂ) (-(∑' n, (if n = 1 then 0 else
    LSeries.term (fun n => χ (n : ZMod q)) s n)))
  rw [norm_one, norm_neg, sub_neg_eq_add] at this
  linarith

theorem zero_count_disc {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (T : ℝ) :
    ((∑ᶠ u, MeromorphicOn.divisor χ.LFunction (closedBall (2 + T * I) |(1.6 : ℝ)|) u : ℤ) : ℝ) ≤
      (Real.log ((q : ℝ) + 1) + Real.log (|T| + 4) + 4.04) / 0.1978 := by
  set c : ℂ := 2 + T * I with hc
  have hcre : c.re = 2 := by simp [hc]
  have hcn : ‖c‖ ≤ 2 + |T| := by
    refine (norm_add_le _ _).trans ?_
    simp [Complex.norm_real, Real.norm_eq_abs]
  set M : ℝ := ((q : ℝ) + 1) * (|T| + 4) / 0.05 with hM
  have hM1 : 1 ≤ M := by
    rw [hM, le_div_iff₀ (by norm_num)]
    have : (1:ℝ) ≤ (q : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) q]
    nlinarith [abs_nonneg T]
  have hf : AnalyticOnNhd ℂ χ.LFunction (closedBall c |(1.95 : ℝ)|) := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hLc := norm_LFunction_two_ge χ hcre
  have hpi := Real.pi_lt_d4
  have hLc0 : (0.355 : ℝ) ≤ ‖χ.LFunction c‖ := by nlinarith [Real.pi_pos]
  have hfc : χ.LFunction c ≠ 0 := by
    intro h; rw [h, norm_zero] at hLc0; norm_num at hLc0
  have hbound : ∀ z ∈ sphere c |(1.95 : ℝ)|, ‖χ.LFunction z‖ ≤ M := by
    intro z hz
    rw [mem_sphere, dist_eq_norm, abs_of_pos (by norm_num : (0:ℝ) < 1.95)] at hz
    have hre : 0.05 ≤ z.re := by
      have := Complex.abs_re_le_norm (z - c)
      rw [Complex.sub_re, hcre, hz] at this
      linarith [neg_abs_le (z.re - 2)]
    have hzn : ‖z‖ ≤ |T| + 4 := by
      have := norm_le_insert' z c
      have h2 : ‖z‖ ≤ ‖c‖ + ‖z - c‖ := by
        calc ‖z‖ = ‖c + (z - c)‖ := by ring_nf
          _ ≤ ‖c‖ + ‖z - c‖ := norm_add_le _ _
      linarith
    refine (norm_LFunction_le hχ (by linarith)).trans ?_
    rw [hM]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hzn (by positivity))
      (by norm_num) hre
  have h := hf.sum_divisor_le (r := 1.6) (R := 1.95) (by norm_num) (by norm_num) hM1 hfc hbound
  refine h.trans ?_
  have hlogR : (0.1978 : ℝ) ≤ Real.log (1.95 / 1.6) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_bound' (x := 0.1978) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢
    linarith
  have hnum : Real.log (M / ‖χ.LFunction c‖) ≤
      Real.log ((q : ℝ) + 1) + Real.log (|T| + 4) + 4.04 := by
    have hq1 : (0:ℝ) < (q : ℝ) + 1 := by positivity
    have hT4 : (0:ℝ) < |T| + 4 := by positivity
    have h1 : M / ‖χ.LFunction c‖ ≤ ((q : ℝ) + 1) * (|T| + 4) * 56.4 := by
      rw [div_le_iff₀ (by linarith), hM]
      have hp : (0:ℝ) < ((q : ℝ) + 1) * (|T| + 4) := by positivity
      rw [div_le_iff₀ (by norm_num)]
      nlinarith
    have h2 : Real.log (((q : ℝ) + 1) * (|T| + 4) * 56.4) =
        Real.log ((q : ℝ) + 1) + Real.log (|T| + 4) + Real.log 56.4 := by
      rw [Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity)]
    have h3 : Real.log 56.4 ≤ 4.04 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.exp_one_gt_d9
      calc (56.4 : ℝ) ≤ 2.7182818283 ^ 4 * 1.04 := by norm_num
        _ ≤ Real.exp 1 ^ 4 * Real.exp 0.04 := by
          gcongr
          have := Real.add_one_le_exp (0.04 : ℝ); linarith
        _ = Real.exp 4.04 := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have hpos : 0 < M / ‖χ.LFunction c‖ := by
      have : 0 < M := by linarith
      positivity
    calc Real.log (M / ‖χ.LFunction c‖) ≤ Real.log (((q : ℝ) + 1) * (|T| + 4) * 56.4) :=
          Real.log_le_log hpos h1
      _ ≤ _ := by rw [h2]; linarith
  have hnum0 : 0 ≤ Real.log (M / ‖χ.LFunction c‖) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith)]
    have : ‖χ.LFunction c‖ ≤ M := by
      have := hbound

      have hle : ‖χ.LFunction c‖ ≤ π ^ 2 / 6 := by
        rw [DirichletCharacter.LFunction_eq_LSeries χ (by rw [hcre]; norm_num), LSeries]
        refine tsum_of_norm_bounded hasSum_zeta_two fun n => ?_
        rw [LSeries.norm_term_eq]
        split_ifs with h0
        · simp [h0]
        · rw [hcre, Real.rpow_two]
          exact div_le_div_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (by positivity)
      have h20 : (20 : ℝ) ≤ M := by
        rw [hM, le_div_iff₀ (by norm_num)]
        have : (1:ℝ) ≤ (q : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) q]
        nlinarith [abs_nonneg T]
      have hp2 : π ^ 2 < 10 := by nlinarith [Real.pi_pos]
      linarith
    linarith
  calc Real.log (M / ‖χ.LFunction c‖) / Real.log (1.95 / 1.6)
      ≤ Real.log (M / ‖χ.LFunction c‖) / 0.1978 := div_le_div_of_nonneg_left hnum0 (by norm_num) hlogR
    _ ≤ _ := div_le_div_of_nonneg_right hnum (by norm_num)

end TernaryGoldbach.Explicit
end

-- TernaryGoldbach.Explicit.LogDerivL
noncomputable section
open Complex Metric Set Filter
open scoped Real

namespace TernaryGoldbach.Explicit

noncomputable def BT (N : ℕ) (T : ℝ) : ℝ :=
  512 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|T| + 22) * Real.exp (π * (|T| + 10) / 2)

theorem one_le_BT {N : ℕ} [NeZero N] (T : ℝ) : 512 ≤ BT N T := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h9 : (1:ℝ) ≤ (N : ℝ) ^ 9 := one_le_pow₀ hN1
  have he : (1:ℝ) ≤ Real.exp (π * (|T| + 10) / 2) := Real.one_le_exp (by positivity)
  unfold BT
  have : (1:ℝ) ≤ (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|T| + 22) * Real.exp (π * (|T| + 10) / 2) := by
    have h1 : (1:ℝ) ≤ (N : ℝ) ^ 9 * ((N : ℝ) + 1) := by nlinarith
    have h2 : (1:ℝ) ≤ (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|T| + 22) := by nlinarith [abs_nonneg T]
    nlinarith
  nlinarith

theorem norm_L_le_BT {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) {T : ℝ} {w : ℂ} (hw : w ∈ closedBall (2 + T * I) 10) :
    ‖χ.LFunction w‖ ≤ BT N T := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [mem_closedBall, dist_eq_norm] at hw
  have hre := Complex.abs_re_le_norm (w - (2 + T * I))
  have him := Complex.abs_im_le_norm (w - (2 + T * I))
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im,
    Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add, add_zero] at hre him
  have hwim1 : |w.im| ≤ |T| + 10 := by
    have := abs_sub_abs_le_abs_sub w.im T; linarith [abs_sub_comm w.im T]
  have hre1 : -8 ≤ w.re := by linarith [neg_abs_le (w.re - 2)]
  have hre2 : w.re ≤ 12 := by linarith [le_abs_self (w.re - 2)]
  have he1 : Real.exp (π * |w.im| / 2) ≤ Real.exp (π * (|T| + 10) / 2) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hwim1 Real.pi_pos.le; linarith
  rcases le_total w.re (1 / 4) with h | h
  · refine (norm_LFunction_left hχ hχ1 hre1 h).trans ?_
    unfold BT
    have h1 : |w.im| + 9 ≤ |T| + 22 := by linarith
    have hA : 0 ≤ 512 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hA) he1 (by positivity) (by positivity)
  · refine (norm_LFunction_le hχ1 (by linarith)).trans ?_
    have hwn : ‖w‖ ≤ |T| + 22 := by
      refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
      rw [abs_of_pos (by linarith : (0:ℝ) < w.re)]; linarith
    have h4 : ((N : ℝ) + 1) * ‖w‖ / w.re ≤ 4 * ((N : ℝ) + 1) * (|T| + 22) := by
      rw [div_le_iff₀ (by linarith)]
      have hp : 0 ≤ 4 * ((N : ℝ) + 1) * (|T| + 22) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hwn (by positivity : (0:ℝ) ≤ (N : ℝ) + 1)
      have h2 := mul_le_mul_of_nonneg_left h hp
      nlinarith
    refine h4.trans ?_
    have h9 : (1:ℝ) ≤ (N : ℝ) ^ 9 := one_le_pow₀ hN1
    have he : (1:ℝ) ≤ Real.exp (π * (|T| + 10) / 2) := Real.one_le_exp (by positivity)
    unfold BT
    have hp : 0 ≤ ((N : ℝ) + 1) * (|T| + 22) := by positivity
    calc 4 * ((N : ℝ) + 1) * (|T| + 22) = 4 * (((N : ℝ) + 1) * (|T| + 22)) := by ring
      _ ≤ 512 * (N : ℝ) ^ 9 * (((N : ℝ) + 1) * (|T| + 22)) * Real.exp (π * (|T| + 10) / 2) := by
        have : (4:ℝ) ≤ 512 * (N : ℝ) ^ 9 * Real.exp (π * (|T| + 10) / 2) := by nlinarith
        nlinarith
      _ = _ := by ring

theorem norm_LFunction_two_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : s.re = 2) : ‖χ.LFunction s‖ ≤ π ^ 2 / 6 := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ (by rw [hs]; norm_num), LSeries]
  refine tsum_of_norm_bounded hasSum_zeta_two fun n => ?_
  rw [LSeries.norm_term_eq]
  split_ifs with h0
  · simp [h0]
  · rw [hs, Real.rpow_two]
    exact div_le_div_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (by positivity)

theorem norm_L_center_ge {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (T : ℝ) :
    0.355 ≤ ‖χ.LFunction (2 + T * I)‖ := by
  have h := norm_LFunction_two_ge χ (s := 2 + T * I) (by simp)
  have hpi := Real.pi_lt_d4
  nlinarith [Real.pi_pos]

theorem logDeriv_L_near {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) {T : ℝ} {z : ℂ} (hz : z ∈ closedBall (2 + T * I) (10 / 4))
    (hLz : χ.LFunction z ≠ 0) :
    ‖logDeriv χ.LFunction z - ∑ u ∈ zerosIn χ.LFunction (2 + T * I) 10 (10 / 2),
        ((divB χ.LFunction (2 + T * I) 10 u).toNat : ℂ) / (z - u)‖ ≤
      4.8 * Real.log (BT N T / 0.355) := by
  have hc := norm_L_center_ge χ T
  have hc0 : χ.LFunction (2 + T * I) ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; norm_num at hc
  have hB := one_le_BT (N := N) T
  have hcB : ‖χ.LFunction (2 + T * I)‖ < BT N T := by
    have := norm_LFunction_two_le χ (s := 2 + T * I) (by simp)
    have hpi := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have h := landau (DirichletCharacter.differentiable_LFunction hχ1) hc0 (by norm_num : (0:ℝ) < 10)
    (fun w hw => norm_L_le_BT hχ hχ1 hw) hcB hz hLz
  refine h.trans ?_
  have hpos : 0 < BT N T / ‖χ.LFunction (2 + T * I)‖ := div_pos (by linarith) (by linarith)
  have hle : Real.log (BT N T / ‖χ.LFunction (2 + T * I)‖) ≤ Real.log (BT N T / 0.355) :=
    Real.log_le_log hpos (div_le_div_of_nonneg_left (by linarith) (by norm_num) hc)
  calc 48 * Real.log (BT N T / ‖χ.LFunction (2 + T * I)‖) / 10
      = 4.8 * Real.log (BT N T / ‖χ.LFunction (2 + T * I)‖) := by ring
    _ ≤ 4.8 * Real.log (BT N T / 0.355) := by gcongr

theorem zero_count_5 {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) (T : ℝ) :
    ((∑ᶠ u, MeromorphicOn.divisor χ.LFunction (closedBall (2 + T * I) |(5 : ℝ)|) u : ℤ) : ℝ) ≤
      Real.log (BT N T / 0.355) / Real.log 2 := by
  have hc := norm_L_center_ge χ T
  have hc0 : χ.LFunction (2 + T * I) ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; norm_num at hc
  have hB := one_le_BT (N := N) T
  have hf : AnalyticOnNhd ℂ χ.LFunction (closedBall (2 + T * I) |(10 : ℝ)|) := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ1).analyticAt z
  have h := hf.sum_divisor_le (r := 5) (R := 10) (by norm_num) (by norm_num) (by linarith) hc0
    (fun w hw => norm_L_le_BT hχ hχ1 (sphere_subset_closedBall (by
      rwa [abs_of_pos (by norm_num : (0:ℝ) < 10)] at hw)))
  refine h.trans ?_
  have hpos : 0 < BT N T / ‖χ.LFunction (2 + T * I)‖ := div_pos (by linarith) (by linarith)
  have hle : Real.log (BT N T / ‖χ.LFunction (2 + T * I)‖) ≤ Real.log (BT N T / 0.355) :=
    Real.log_le_log hpos (div_le_div_of_nonneg_left (by linarith) (by norm_num) hc)
  rw [show (10:ℝ) / 5 = 2 by norm_num]
  exact div_le_div_of_nonneg_right hle (Real.log_nonneg (by norm_num))

end TernaryGoldbach.Explicit
end

-- TernaryGoldbach.Explicit.RectResidue
noncomputable section
open Complex Set MeasureTheory intervalIntegral Metric
open scoped Real Interval

namespace TernaryGoldbach.Explicit

noncomputable def rectInt (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I))

theorem integral_inv_add_real {a b : ℝ} {κ : ℂ} (h : ∀ x ∈ [[a, b]], (x : ℂ) + κ ∈ slitPlane) :
    ∫ x : ℝ in a..b, ((x : ℂ) + κ)⁻¹ = Complex.log (b + κ) - Complex.log (a + κ) := by
  have hd : ∀ x ∈ [[a, b]], HasDerivAt (fun x : ℝ => Complex.log ((x : ℂ) + κ)) ((x : ℂ) + κ)⁻¹ x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + κ) 1 x := (hasDerivAt_id x).ofReal_comp.add_const κ
    have := h1.clog_real (h x hx)
    simpa using this
  have hc : ContinuousOn (fun x : ℝ => ((x : ℂ) + κ)⁻¹) [[a, b]] := by
    refine ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_
    exact slitPlane_ne_zero (h x hx)
  exact integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)

theorem integral_inv_add_imag {c d σ : ℝ} {κ : ℂ}
    (h : ∀ y ∈ [[c, d]], (σ : ℂ) + y * I + κ ∈ slitPlane) :
    ∫ y : ℝ in c..d, ((σ : ℂ) + y * I + κ)⁻¹ =
      -I * (Complex.log (σ + d * I + κ) - Complex.log (σ + c * I + κ)) := by
  have hd : ∀ y ∈ [[c, d]], HasDerivAt (fun y : ℝ => -I * Complex.log ((σ : ℂ) + y * I + κ))
      ((σ : ℂ) + y * I + κ)⁻¹ y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => (σ : ℂ) + y * I + κ) I y := by
      have := ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (σ : ℂ) |>.add_const κ
      simpa using this
    have := (h1.clog_real (h y hy)).const_mul (-I)
    refine this.congr_deriv ?_
    have hne := slitPlane_ne_zero (h y hy)
    field_simp
    rw [I_sq]; ring
  have hc : ContinuousOn (fun y : ℝ => ((σ : ℂ) + y * I + κ)⁻¹) [[c, d]] := by
    refine ContinuousOn.inv₀ (by fun_prop) fun y hy => ?_
    exact slitPlane_ne_zero (h y hy)
  rw [integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

theorem integral_inv_add_imag_neg {c d σ : ℝ} {κ : ℂ}
    (h : ∀ y ∈ [[c, d]], -((σ : ℂ) + y * I + κ) ∈ slitPlane) :
    ∫ y : ℝ in c..d, ((σ : ℂ) + y * I + κ)⁻¹ =
      -I * (Complex.log (-((σ : ℂ) + d * I + κ)) - Complex.log (-((σ : ℂ) + c * I + κ))) := by
  have hd : ∀ y ∈ [[c, d]], HasDerivAt (fun y : ℝ => -I * Complex.log (-((σ : ℂ) + y * I + κ)))
      ((σ : ℂ) + y * I + κ)⁻¹ y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => -((σ : ℂ) + y * I + κ)) (-I) y :=
      ((((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (σ : ℂ)).add_const κ).neg.congr_deriv
        (by simp)
    have := (h1.clog_real (h y hy)).const_mul (-I)
    refine this.congr_deriv ?_
    have hne : (σ : ℂ) + y * I + κ ≠ 0 := by
      intro h0; have := slitPlane_ne_zero (h y hy); rw [h0, neg_zero] at this; exact this rfl
    field_simp
    rw [I_sq]; ring
  have hc : ContinuousOn (fun y : ℝ => ((σ : ℂ) + y * I + κ)⁻¹) [[c, d]] := by
    refine ContinuousOn.inv₀ (by fun_prop) fun y hy => ?_
    intro h0; have := slitPlane_ne_zero (h y hy); rw [h0, neg_zero] at this; exact this rfl
  rw [integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

theorem log_sub_log_neg_of_im_pos {p : ℂ} (hp : 0 < p.im) :
    Complex.log p - Complex.log (-p) = π * I := by
  rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hp]
  push_cast; ring

theorem log_sub_log_neg_of_im_neg {p : ℂ} (hp : p.im < 0) :
    Complex.log p - Complex.log (-p) = -(π * I) := by
  rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hp]
  push_cast; ring

theorem rectInt_inv_sub {z w ρ : ℂ} (h1 : z.re < ρ.re) (h2 : ρ.re < w.re) (h3 : z.im < ρ.im)
    (h4 : ρ.im < w.im) : rectInt (fun s => (s - ρ)⁻¹) z w = 2 * π * I := by
  unfold rectInt

  have hB : ∫ x : ℝ in z.re..w.re, ((x : ℂ) + z.im * I - ρ)⁻¹ =
      Complex.log (w.re + (z.im * I - ρ)) - Complex.log (z.re + (z.im * I - ρ)) := by
    have := integral_inv_add_real (a := z.re) (b := w.re) (κ := z.im * I - ρ) (fun x _ => by
      refine Or.inr ?_
      simp; linarith)
    simpa [add_sub_assoc] using this
  have hT : ∫ x : ℝ in z.re..w.re, ((x : ℂ) + w.im * I - ρ)⁻¹ =
      Complex.log (w.re + (w.im * I - ρ)) - Complex.log (z.re + (w.im * I - ρ)) := by
    have := integral_inv_add_real (a := z.re) (b := w.re) (κ := w.im * I - ρ) (fun x _ => by
      refine Or.inr ?_
      simp; linarith)
    simpa [add_sub_assoc] using this
  have hR : ∫ y : ℝ in z.im..w.im, ((w.re : ℂ) + y * I - ρ)⁻¹ =
      -I * (Complex.log (w.re + w.im * I + -ρ) - Complex.log (w.re + z.im * I + -ρ)) := by
    have := integral_inv_add_imag (c := z.im) (d := w.im) (σ := w.re) (κ := -ρ) (fun y _ => by
      refine Or.inl ?_
      simp; linarith)
    simpa [sub_eq_add_neg] using this
  have hL : ∫ y : ℝ in z.im..w.im, ((z.re : ℂ) + y * I - ρ)⁻¹ =
      -I * (Complex.log (-((z.re : ℂ) + w.im * I + -ρ)) - Complex.log (-((z.re : ℂ) + z.im * I + -ρ))) := by
    have := integral_inv_add_imag_neg (c := z.im) (d := w.im) (σ := z.re) (κ := -ρ) (fun y _ => by
      refine Or.inl ?_
      simp; linarith)
    simpa [sub_eq_add_neg] using this
  simp only [smul_eq_mul]
  rw [hB, hT, hR, hL]
  have eTL : Complex.log ((z.re : ℂ) + (w.im * I - ρ)) - Complex.log (-((z.re : ℂ) + w.im * I + -ρ)) =
      π * I := by
    have hp : 0 < ((z.re : ℂ) + (w.im * I - ρ)).im := by simp; linarith
    rw [← log_sub_log_neg_of_im_pos hp]; congr 2; ring
  have eBL : Complex.log ((z.re : ℂ) + (z.im * I - ρ)) - Complex.log (-((z.re : ℂ) + z.im * I + -ρ)) =
      -(π * I) := by
    have hp : ((z.re : ℂ) + (z.im * I - ρ)).im < 0 := by simp; linarith
    rw [← log_sub_log_neg_of_im_neg hp]; congr 2; ring
  have e1 : Complex.log ((w.re : ℂ) + w.im * I + -ρ) = Complex.log ((w.re : ℂ) + (w.im * I - ρ)) := by
    congr 1; ring
  have e2 : Complex.log ((w.re : ℂ) + z.im * I + -ρ) = Complex.log ((w.re : ℂ) + (z.im * I - ρ)) := by
    congr 1; ring
  rw [e1, e2]
  have hII : I * -I = 1 := by rw [mul_neg, I_mul_I, neg_neg]
  linear_combination eTL - eBL + (Complex.log ((w.re : ℂ) + (w.im * I - ρ)) -
    Complex.log ((w.re : ℂ) + (z.im * I - ρ))) * hII -
    (Complex.log (-((z.re : ℂ) + w.im * I + -ρ)) - Complex.log (-((z.re : ℂ) + z.im * I + -ρ))) * hII

theorem mem_rect_boundary_ne {z w ρ : ℂ} (h1 : z.re < ρ.re) (h2 : ρ.re < w.re) (h3 : z.im < ρ.im)
    (h4 : ρ.im < w.im) :
    (∀ x : ℝ, (x : ℂ) + z.im * I ≠ ρ) ∧ (∀ x : ℝ, (x : ℂ) + w.im * I ≠ ρ) ∧
      (∀ y : ℝ, (w.re : ℂ) + y * I ≠ ρ) ∧ (∀ y : ℝ, (z.re : ℂ) + y * I ≠ ρ) := by
  refine ⟨fun x h => ?_, fun x h => ?_, fun y h => ?_, fun y h => ?_⟩
  · have := congrArg Complex.im h; simp at this; linarith
  · have := congrArg Complex.im h; simp at this; linarith
  · have := congrArg Complex.re h; simp at this; linarith
  · have := congrArg Complex.re h; simp at this; linarith

theorem rectInt_add {f g : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f ([[z.re, w.re]] ×ℂ [[z.im, w.im]]))
    (hg : ContinuousOn g ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) :
    rectInt (fun s => f s + g s) z w = rectInt f z w + rectInt g z w := by
  have hseg1 : ∀ c ∈ [[z.im, w.im]], ∀ φ : ℂ → ℂ,
      ContinuousOn φ ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) →
      IntervalIntegrable (fun x : ℝ => φ (x + c * I)) volume z.re w.re := by
    intro c hc φ hφ
    refine ContinuousOn.intervalIntegrable ?_
    refine hφ.comp (by fun_prop) fun x hx => ?_
    simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add]
    exact ⟨hx, hc⟩
  have hseg2 : ∀ c ∈ [[z.re, w.re]], ∀ φ : ℂ → ℂ,
      ContinuousOn φ ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) →
      IntervalIntegrable (fun y : ℝ => φ (c + y * I)) volume z.im w.im := by
    intro c hc φ hφ
    refine ContinuousOn.intervalIntegrable ?_
    refine hφ.comp (by fun_prop) fun y hy => ?_
    simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add]
    exact ⟨hc, hy⟩
  have lz : z.im ∈ [[z.im, w.im]] := left_mem_uIcc
  have lw : w.im ∈ [[z.im, w.im]] := right_mem_uIcc
  have rz : z.re ∈ [[z.re, w.re]] := left_mem_uIcc
  have rw' : w.re ∈ [[z.re, w.re]] := right_mem_uIcc
  unfold rectInt
  rw [integral_add (hseg1 _ lz f hf) (hseg1 _ lz g hg), integral_add (hseg1 _ lw f hf) (hseg1 _ lw g hg),
    integral_add (hseg2 _ rw' f hf) (hseg2 _ rw' g hg), integral_add (hseg2 _ rz f hf) (hseg2 _ rz g hg)]
  simp only [smul_eq_mul]
  ring

theorem rectInt_const_mul (c : ℂ) (f : ℂ → ℂ) (z w : ℂ) :
    rectInt (fun s => c * f s) z w = c * rectInt f z w := by
  unfold rectInt
  simp only [intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

theorem rectInt_add_of_integrable {f g : ℂ → ℂ} {z w : ℂ}
    (hf1 : IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) volume z.re w.re)
    (hf2 : IntervalIntegrable (fun x : ℝ => f (x + w.im * I)) volume z.re w.re)
    (hf3 : IntervalIntegrable (fun y : ℝ => f (w.re + y * I)) volume z.im w.im)
    (hf4 : IntervalIntegrable (fun y : ℝ => f (z.re + y * I)) volume z.im w.im)
    (hg1 : IntervalIntegrable (fun x : ℝ => g (x + z.im * I)) volume z.re w.re)
    (hg2 : IntervalIntegrable (fun x : ℝ => g (x + w.im * I)) volume z.re w.re)
    (hg3 : IntervalIntegrable (fun y : ℝ => g (w.re + y * I)) volume z.im w.im)
    (hg4 : IntervalIntegrable (fun y : ℝ => g (z.re + y * I)) volume z.im w.im) :
    rectInt (fun s => f s + g s) z w = rectInt f z w + rectInt g z w := by
  unfold rectInt
  rw [integral_add hf1 hg1, integral_add hf2 hg2, integral_add hf3 hg3, integral_add hf4 hg4]
  simp only [smul_eq_mul]
  ring

theorem rectInt_congr {f g : ℂ → ℂ} {z w : ℂ}
    (h1 : ∀ x : ℝ, f (x + z.im * I) = g (x + z.im * I)) (h2 : ∀ x : ℝ, f (x + w.im * I) = g (x + w.im * I))
    (h3 : ∀ y : ℝ, f (w.re + y * I) = g (w.re + y * I)) (h4 : ∀ y : ℝ, f (z.re + y * I) = g (z.re + y * I)) :
    rectInt f z w = rectInt g z w := by
  unfold rectInt
  simp only [h1, h2, h3, h4]

theorem rect_sides_integrable {f : ℂ → ℂ} {z w : ℂ}
    (hf : ContinuousOn f ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) :
    IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x : ℝ => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y : ℝ => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y : ℝ => f (z.re + y * I)) volume z.im w.im := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ContinuousOn.intervalIntegrable ?_ <;>
    refine hf.comp (by fun_prop) fun t ht => ?_ <;>
    simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add]
  · exact ⟨ht, left_mem_uIcc⟩
  · exact ⟨ht, right_mem_uIcc⟩
  · exact ⟨right_mem_uIcc, ht⟩
  · exact ⟨left_mem_uIcc, ht⟩

theorem rect_sides_integrable_inv {z w ρ : ℂ} (h1 : z.re < ρ.re) (h2 : ρ.re < w.re)
    (h3 : z.im < ρ.im) (h4 : ρ.im < w.im) :
    IntervalIntegrable (fun x : ℝ => ((x + z.im * I : ℂ) - ρ)⁻¹) volume z.re w.re ∧
    IntervalIntegrable (fun x : ℝ => ((x + w.im * I : ℂ) - ρ)⁻¹) volume z.re w.re ∧
    IntervalIntegrable (fun y : ℝ => ((w.re + y * I : ℂ) - ρ)⁻¹) volume z.im w.im ∧
    IntervalIntegrable (fun y : ℝ => ((z.re + y * I : ℂ) - ρ)⁻¹) volume z.im w.im := by
  obtain ⟨b1, b2, b3, b4⟩ := mem_rect_boundary_ne h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ContinuousOn.intervalIntegrable ?_ <;>
    refine ContinuousOn.inv₀ (by fun_prop) fun t _ => sub_ne_zero.2 ?_
  exacts [b1 t, b2 t, b3 t, b4 t]

theorem rectInt_mul_inv_sub {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {z w ρ : ℂ}
    (hsub : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U) (hg : DifferentiableOn ℂ g U)
    (h1 : z.re < ρ.re) (h2 : ρ.re < w.re) (h3 : z.im < ρ.im) (h4 : ρ.im < w.im) :
    rectInt (fun s => g s * (s - ρ)⁻¹) z w = 2 * π * I * g ρ := by
  set R := [[z.re, w.re]] ×ℂ [[z.im, w.im]] with hR
  have hρU : ρ ∈ U := hsub (mem_reProdIm.2 ⟨Set.mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩),
    Set.mem_uIcc.2 (Or.inl ⟨h3.le, h4.le⟩)⟩)
  have hgρ : DifferentiableAt ℂ g ρ := hg.differentiableAt (hU.mem_nhds hρU)
  have hdc : ContinuousOn (dslope g ρ) R := by
    intro s hs
    by_cases hsρ : s = ρ
    · subst hsρ; exact (continuousAt_dslope_same.2 hgρ).continuousWithinAt
    · have hgs : DifferentiableAt ℂ g s := hg.differentiableAt (hU.mem_nhds (hsub hs))
      exact ((differentiableAt_dslope_of_ne hsρ).2 hgs).continuousAt.continuousWithinAt
  have hdd : ∀ s ∈ Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im) \ {ρ},
      DifferentiableAt ℂ (dslope g ρ) s := by
    intro s hs
    have hsR : s ∈ R := ⟨Ioo_subset_Icc_self hs.1.1, Ioo_subset_Icc_self hs.1.2⟩
    have hgs : DifferentiableAt ℂ g s := hg.differentiableAt (hU.mem_nhds (hsub hsR))
    exact (differentiableAt_dslope_of_ne hs.2).2 hgs
  have h0 : rectInt (dslope g ρ) z w = 0 :=
    Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable (dslope g ρ)
      z w {ρ} (countable_singleton ρ) hdc hdd
  obtain ⟨b1, b2, b3, b4⟩ := mem_rect_boundary_ne h1 h2 h3 h4
  have hpt : ∀ s, s ≠ ρ → g s * (s - ρ)⁻¹ = dslope g ρ s + g ρ * (s - ρ)⁻¹ := by
    intro s hs
    rw [dslope_of_ne _ hs, slope_def_field]
    have : s - ρ ≠ 0 := sub_ne_zero.2 hs
    field_simp
    ring
  rw [rectInt_congr (g := fun s => dslope g ρ s + g ρ * (s - ρ)⁻¹)
    (fun x => hpt _ (b1 x)) (fun x => hpt _ (b2 x)) (fun y => hpt _ (b3 y)) (fun y => hpt _ (b4 y))]
  obtain ⟨d1, d2, d3, d4⟩ := rect_sides_integrable hdc
  obtain ⟨i1, i2, i3, i4⟩ := rect_sides_integrable_inv h1 h2 h3 h4
  rw [rectInt_add_of_integrable d1 d2 d3 d4 (i1.const_mul _) (i2.const_mul _) (i3.const_mul _)
    (i4.const_mul _), h0, zero_add, rectInt_const_mul, rectInt_inv_sub h1 h2 h3 h4]
  ring

theorem rectInt_congr' {f g : ℂ → ℂ} {z w : ℂ}
    (h1 : ∀ x ∈ [[z.re, w.re]], f (x + z.im * I) = g (x + z.im * I))
    (h2 : ∀ x ∈ [[z.re, w.re]], f (x + w.im * I) = g (x + w.im * I))
    (h3 : ∀ y ∈ [[z.im, w.im]], f (w.re + y * I) = g (w.re + y * I))
    (h4 : ∀ y ∈ [[z.im, w.im]], f (z.re + y * I) = g (z.re + y * I)) :
    rectInt f z w = rectInt g z w := by
  unfold rectInt
  rw [integral_congr (fun x hx => h1 x hx), integral_congr (fun x hx => h2 x hx),
    integral_congr (fun y hy => h3 y hy), integral_congr (fun y hy => h4 y hy)]

def RectIntegrable (F : ℂ → ℂ) (z w : ℂ) : Prop :=
  IntervalIntegrable (fun x : ℝ => F (x + z.im * I)) volume z.re w.re ∧
  IntervalIntegrable (fun x : ℝ => F (x + w.im * I)) volume z.re w.re ∧
  IntervalIntegrable (fun y : ℝ => F (w.re + y * I)) volume z.im w.im ∧
  IntervalIntegrable (fun y : ℝ => F (z.re + y * I)) volume z.im w.im

theorem RectIntegrable.add {F G : ℂ → ℂ} {z w : ℂ} (hF : RectIntegrable F z w)
    (hG : RectIntegrable G z w) : RectIntegrable (fun s => F s + G s) z w :=
  ⟨hF.1.add hG.1, hF.2.1.add hG.2.1, hF.2.2.1.add hG.2.2.1, hF.2.2.2.add hG.2.2.2⟩

theorem RectIntegrable.const_mul {F : ℂ → ℂ} {z w : ℂ} (hF : RectIntegrable F z w) (c : ℂ) :
    RectIntegrable (fun s => c * F s) z w :=
  ⟨hF.1.const_mul c, hF.2.1.const_mul c, hF.2.2.1.const_mul c, hF.2.2.2.const_mul c⟩

theorem rectIntegrable_of_continuousOn {F : ℂ → ℂ} {z w : ℂ}
    (hF : ContinuousOn F ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) : RectIntegrable F z w :=
  rect_sides_integrable hF

theorem rectInt_add' {F G : ℂ → ℂ} {z w : ℂ} (hF : RectIntegrable F z w) (hG : RectIntegrable G z w) :
    rectInt (fun s => F s + G s) z w = rectInt F z w + rectInt G z w :=
  rectInt_add_of_integrable hF.1 hF.2.1 hF.2.2.1 hF.2.2.2 hG.1 hG.2.1 hG.2.2.1 hG.2.2.2

theorem rectInt_finset_sum {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) {z w : ℂ}
    (hF : ∀ i ∈ S, RectIntegrable (F i) z w) :
    rectInt (fun s => ∑ i ∈ S, F i s) z w = ∑ i ∈ S, rectInt (F i) z w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rectInt]
  | insert a S ha ih =>
    have hS : RectIntegrable (fun s => ∑ i ∈ S, F i s) z w := by
      have key : ∀ (φ : ℝ → ℂ) (a b : ℝ),
          (∀ i ∈ S, IntervalIntegrable (fun t => F i (φ t)) volume a b) →
          IntervalIntegrable (fun t => ∑ i ∈ S, F i (φ t)) volume a b := by
        intro φ a b h
        have := IntervalIntegrable.sum S h
        have heq : (fun t : ℝ => ∑ i ∈ S, F i (φ t)) =
            ∑ i ∈ S, (fun t : ℝ => F i (φ t)) := by
          ext t
          simp only [Finset.sum_apply]
        rw [heq]
        exact this
      exact ⟨key _ _ _ fun i hi => (hF i (Finset.mem_insert_of_mem hi)).1,
        key _ _ _ fun i hi => (hF i (Finset.mem_insert_of_mem hi)).2.1,
        key _ _ _ fun i hi => (hF i (Finset.mem_insert_of_mem hi)).2.2.1,
        key _ _ _ fun i hi => (hF i (Finset.mem_insert_of_mem hi)).2.2.2⟩
    simp only [Finset.sum_insert ha]
    rw [rectInt_add' (hF a (Finset.mem_insert_self a S)) hS,
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

theorem mem_rect_cases {z w u : ℂ} (hu : u ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]]) (hzw1 : z.re < w.re)
    (hzw2 : z.im < w.im) :
    (z.re < u.re ∧ u.re < w.re ∧ z.im < u.im ∧ u.im < w.im) ∨ u.im = z.im ∨ u.im = w.im ∨
      u.re = w.re ∨ u.re = z.re := by
  rw [mem_reProdIm, Set.uIcc_of_le hzw1.le, Set.uIcc_of_le hzw2.le] at hu
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hu
  rcases a1.lt_or_eq with a1 | a1
  · rcases a2.lt_or_eq with a2 | a2
    · rcases b1.lt_or_eq with b1 | b1
      · rcases b2.lt_or_eq with b2 | b2
        · exact Or.inl ⟨a1, a2, b1, b2⟩
        · exact Or.inr (Or.inr (Or.inl b2))
      · exact Or.inr (Or.inl b1.symm)
    · exact Or.inr (Or.inr (Or.inr (Or.inl a2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr a1.symm)))

def NoZerosOnSides (F : ℂ → ℂ) (z w : ℂ) : Prop :=
  (∀ x ∈ [[z.re, w.re]], F (x + z.im * I) ≠ 0) ∧ (∀ x ∈ [[z.re, w.re]], F (x + w.im * I) ≠ 0) ∧
  (∀ y ∈ [[z.im, w.im]], F (w.re + y * I) ≠ 0) ∧ (∀ y ∈ [[z.im, w.im]], F (z.re + y * I) ≠ 0)

theorem rectIntegrable_mul_inv_sub {h : ℂ → ℂ} {z w u : ℂ}
    (hh : ContinuousOn h ([[z.re, w.re]] ×ℂ [[z.im, w.im]]))
    (hu1 : ∀ x ∈ [[z.re, w.re]], (x : ℂ) + z.im * I ≠ u) (hu2 : ∀ x ∈ [[z.re, w.re]], (x : ℂ) + w.im * I ≠ u)
    (hu3 : ∀ y ∈ [[z.im, w.im]], (w.re : ℂ) + y * I ≠ u) (hu4 : ∀ y ∈ [[z.im, w.im]], (z.re : ℂ) + y * I ≠ u) :
    RectIntegrable (fun s => h s * (s - u)⁻¹) z w := by
  have hs := rect_sides_integrable hh
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ContinuousOn.intervalIntegrable ?_
  · refine ContinuousOn.mul ?_ (ContinuousOn.inv₀ (by fun_prop) fun x hx => sub_ne_zero.2 (hu1 x hx))
    exact hh.comp (by fun_prop) fun x hx => by
      simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add]; exact ⟨hx, left_mem_uIcc⟩
  · refine ContinuousOn.mul ?_ (ContinuousOn.inv₀ (by fun_prop) fun x hx => sub_ne_zero.2 (hu2 x hx))
    exact hh.comp (by fun_prop) fun x hx => by
      simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add]; exact ⟨hx, right_mem_uIcc⟩
  · refine ContinuousOn.mul ?_ (ContinuousOn.inv₀ (by fun_prop) fun y hy => sub_ne_zero.2 (hu3 y hy))
    exact hh.comp (by fun_prop) fun y hy => by
      simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add]; exact ⟨right_mem_uIcc, hy⟩
  · refine ContinuousOn.mul ?_ (ContinuousOn.inv₀ (by fun_prop) fun y hy => sub_ne_zero.2 (hu4 y hy))
    exact hh.comp (by fun_prop) fun y hy => by
      simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add]; exact ⟨left_mem_uIcc, hy⟩

theorem rectInt_logDeriv_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hfc : f c ≠ 0) {z w : ℂ} (hzw1 : z.re < w.re) (hzw2 : z.im < w.im)
    (hrect : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ ball c (R / 2)) (hbd : NoZerosOnSides f z w)
    {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hsubU : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U)
    (hh : DifferentiableOn ℂ h U) :
    rectInt (fun s => logDeriv f s * h s) z w = 2 * π * I *
      ∑ u ∈ (zerosIn f c R (R / 2)).filter
        (fun u => z.re < u.re ∧ u.re < w.re ∧ z.im < u.im ∧ u.im < w.im),
        ((divB f c R u).toNat : ℂ) * h u := by
  classical
  obtain ⟨g, hg, hg0, hfg⟩ := factor_ball hf hfc hR
  set Z := zerosIn f c R (R / 2) with hZ
  set Rect := [[z.re, w.re]] ×ℂ [[z.im, w.im]] with hRect
  have hRb : Rect ⊆ ball c R := hrect.trans (ball_subset_ball (by linarith))

  have hfu : ∀ u ∈ Z, f u = 0 := by
    intro u hu
    have hu' := (mem_zerosIn hu).2
    have hucR : u ∈ closedBall c R := by
      rw [mem_closedBall, dist_eq_norm]; linarith [(mem_zerosIn hu).1]
    rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (closedBall c R)) hucR] at hu'
    by_contra hne
    exact hu' (by rw [(hf.analyticAt u).analyticOrderAt_eq_zero.2 hne]; simp)

  have hdec : ∀ s ∈ Rect, f s ≠ 0 →
      logDeriv f s = ∑ u ∈ Z, ((divB f c R u).toNat : ℂ) / (s - u) + logDeriv g s := by
    intro s hs hfs
    have hsZ : ∀ u ∈ Z, s ≠ u := fun u hu h => hfs (h ▸ hfu u hu)
    have hsb : s ∈ ball c R := hRb hs
    have hsb2 : s ∈ ball c (R / 2) := hrect hs
    have hPs : Pin f c R s ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hsZ u hu))
    have hgs : g s ≠ 0 := hg0 s hsb2
    have hloc : f =ᶠ[nhds s] fun w => Pin f c R w * g w := by
      filter_upwards [isOpen_ball.mem_nhds hsb] with v hv
      exact hfg v (ball_subset_closedBall hv)
    have hPd : DifferentiableAt ℂ (Pin f c R) s := by
      have : Pin f c R = fun w => ∏ u ∈ Z, (w - u) ^ (divB f c R u).toNat := rfl
      rw [this]
      exact DifferentiableAt.fun_finsetProd fun u _ => (differentiableAt_id.sub_const u).pow _
    have hgd : DifferentiableAt ℂ g s := (hg s (ball_subset_closedBall hsb)).differentiableAt
    rw [(logDeriv_congr_nhds hloc).eq_of_nhds,
      show (fun w => Pin f c R w * g w) = Pin f c R * g from rfl,
      logDeriv_mul (f := Pin f c R) (g := g) s hPs hgs hPd hgd, logDeriv_Pin hsZ]
  have hside1 : ∀ x ∈ [[z.re, w.re]], (x : ℂ) + z.im * I ∈ Rect := fun x hx =>
    mem_reProdIm.2 ⟨by simpa using hx, by simp [left_mem_uIcc]⟩
  have hside2 : ∀ x ∈ [[z.re, w.re]], (x : ℂ) + w.im * I ∈ Rect := fun x hx =>
    mem_reProdIm.2 ⟨by simpa using hx, by simp [right_mem_uIcc]⟩
  have hside3 : ∀ y ∈ [[z.im, w.im]], (w.re : ℂ) + y * I ∈ Rect := fun y hy =>
    mem_reProdIm.2 ⟨by simp [right_mem_uIcc], by simpa using hy⟩
  have hside4 : ∀ y ∈ [[z.im, w.im]], (z.re : ℂ) + y * I ∈ Rect := fun y hy =>
    mem_reProdIm.2 ⟨by simp [left_mem_uIcc], by simpa using hy⟩
  set F : ℂ → ℂ := fun s => (∑ u ∈ Z, ((divB f c R u).toNat : ℂ) * (h s * (s - u)⁻¹)) +
    logDeriv g s * h s with hF
  have hpt : ∀ s ∈ Rect, f s ≠ 0 → logDeriv f s * h s = F s := by
    intro s hs hfs
    rw [hdec s hs hfs, add_mul, Finset.sum_mul, hF]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [div_eq_mul_inv]; ring
  obtain ⟨b1, b2, b3, b4⟩ := hbd
  rw [rectInt_congr' (g := F) (fun x hx => hpt _ (hside1 x hx) (b1 x hx))
    (fun x hx => hpt _ (hside2 x hx) (b2 x hx)) (fun y hy => hpt _ (hside3 y hy) (b3 y hy))
    (fun y hy => hpt _ (hside4 y hy) (b4 y hy))]
  have hhc : ContinuousOn h Rect := hh.continuousOn.mono hsubU

  have hnot : ∀ u ∈ Z, (∀ x ∈ [[z.re, w.re]], (x : ℂ) + z.im * I ≠ u) ∧
      (∀ x ∈ [[z.re, w.re]], (x : ℂ) + w.im * I ≠ u) ∧
      (∀ y ∈ [[z.im, w.im]], (w.re : ℂ) + y * I ≠ u) ∧ (∀ y ∈ [[z.im, w.im]], (z.re : ℂ) + y * I ≠ u) := by
    intro u hu
    refine ⟨fun x hx h' => b1 x hx (h' ▸ hfu u hu), fun x hx h' => b2 x hx (h' ▸ hfu u hu),
      fun y hy h' => b3 y hy (h' ▸ hfu u hu), fun y hy h' => b4 y hy (h' ▸ hfu u hu)⟩
  have hint_u : ∀ u ∈ Z, RectIntegrable (fun s => h s * (s - u)⁻¹) z w := fun u hu =>
    rectIntegrable_mul_inv_sub hhc (hnot u hu).1 (hnot u hu).2.1 (hnot u hu).2.2.1 (hnot u hu).2.2.2

  have hgdiff : DifferentiableOn ℂ (fun s => logDeriv g s * h s) Rect := by
    intro s hs
    have hga : AnalyticAt ℂ g s := hg s (ball_subset_closedBall (hRb hs))
    have hgs : g s ≠ 0 := hg0 s (hrect hs)
    have hhs : DifferentiableAt ℂ h s := hh.differentiableAt (hU.mem_nhds (hsubU hs))
    have : DifferentiableAt ℂ (logDeriv g) s := by
      have e : logDeriv g = fun s => deriv g s / g s := rfl
      rw [e]; exact hga.deriv.differentiableAt.div hga.differentiableAt hgs
    exact (this.mul hhs).differentiableWithinAt
  have hint_g : RectIntegrable (fun s => logDeriv g s * h s) z w :=
    rectIntegrable_of_continuousOn hgdiff.continuousOn
  have hint_sum : RectIntegrable (fun s => ∑ u ∈ Z, ((divB f c R u).toNat : ℂ) * (h s * (s - u)⁻¹)) z w := by
    have key : ∀ (φ : ℝ → ℂ) (a b : ℝ),
        (∀ u ∈ Z, IntervalIntegrable (fun t => h (φ t) * (φ t - u)⁻¹) volume a b) →
        IntervalIntegrable (fun t => ∑ u ∈ Z, ((divB f c R u).toNat : ℂ) * (h (φ t) * (φ t - u)⁻¹))
          volume a b := by
      intro φ a b hφ
      have := IntervalIntegrable.sum Z fun u hu => (hφ u hu).const_mul ((divB f c R u).toNat : ℂ)
      have heq : (fun t : ℝ => ∑ u ∈ Z, ((divB f c R u).toNat : ℂ) * (h (φ t) * (φ t - u)⁻¹)) =
          ∑ u ∈ Z, (fun t : ℝ => ((divB f c R u).toNat : ℂ) * (h (φ t) * (φ t - u)⁻¹)) := by
        ext t
        simp only [Finset.sum_apply]
      rw [heq]
      exact this
    exact ⟨key _ _ _ fun u hu => (hint_u u hu).1, key _ _ _ fun u hu => (hint_u u hu).2.1,
      key _ _ _ fun u hu => (hint_u u hu).2.2.1, key _ _ _ fun u hu => (hint_u u hu).2.2.2⟩
  have hg0' : rectInt (fun s => logDeriv g s * h s) z w = 0 :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn (fun s : ℂ => logDeriv g s * h s) z w hgdiff
  rw [hF, rectInt_add' hint_sum hint_g, hg0', add_zero,
    rectInt_finset_sum Z _ fun u hu => (hint_u u hu).const_mul _]
  simp only [rectInt_const_mul]

  have hterm : ∀ u ∈ Z, ((divB f c R u).toNat : ℂ) * rectInt (fun s => h s * (s - u)⁻¹) z w =
      if z.re < u.re ∧ u.re < w.re ∧ z.im < u.im ∧ u.im < w.im then
        2 * π * I * (((divB f c R u).toNat : ℂ) * h u) else 0 := by
    intro u hu
    split_ifs with hin
    · rw [rectInt_mul_inv_sub hU hsubU hh hin.1 hin.2.1 hin.2.2.1 hin.2.2.2]; ring
    · by_cases huR : u ∈ Rect
      · exfalso
        rcases mem_rect_cases huR hzw1 hzw2 with h' | h' | h' | h' | h'
        · exact hin h'
        · exact (hnot u hu).1 u.re (by
            rw [mem_reProdIm] at huR; exact huR.1) (by apply Complex.ext <;> simp [h'])
        · exact (hnot u hu).2.1 u.re (by
            rw [mem_reProdIm] at huR; exact huR.1) (by apply Complex.ext <;> simp [h'])
        · exact (hnot u hu).2.2.1 u.im (by
            rw [mem_reProdIm] at huR; exact huR.2) (by apply Complex.ext <;> simp [h'])
        · exact (hnot u hu).2.2.2 u.im (by
            rw [mem_reProdIm] at huR; exact huR.2) (by apply Complex.ext <;> simp [h'])
      · have hd : DifferentiableOn ℂ (fun s => h s * (s - u)⁻¹) Rect := by
          intro s hs
          have hsu : s - u ≠ 0 := sub_ne_zero.2 (fun h' => huR (h' ▸ hs))
          exact ((hh.differentiableAt (hU.mem_nhds (hsubU hs))).mul
            ((differentiableAt_id.sub_const u).inv hsu)).differentiableWithinAt
        have h0 : rectInt (fun s => h s * (s - u)⁻¹) z w = 0 :=
          Complex.integral_boundary_rect_eq_zero_of_differentiableOn (fun s : ℂ => h s * (s - u)⁻¹) z w hd
        rw [h0, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum]

end TernaryGoldbach.Explicit
end

namespace FourPrime.Raw
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch07x13 : RangeOK 166539034630 167579222022 :=
  checked dataBatch07x13 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch07x14 : RangeOK 167579222022 168619409414 :=
  checked dataBatch07x14 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch07x15 : RangeOK 168619409414 169659596806 :=
  checked dataBatch07x15 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch07x16 : RangeOK 169659596806 170699784198 :=
  checked dataBatch07x16 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch07x17 : RangeOK 170699784198 171739971590 :=
  checked dataBatch07x17 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch07x18 : RangeOK 171739971590 172682641414 :=
  checked dataBatch07x18 (by decide +kernel) (by decide) (by decide +kernel)
end FourPrime.Raw

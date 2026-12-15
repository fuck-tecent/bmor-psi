import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C000ErdosGRH

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

/- Analytic bridge, Copyright 2026 Rahil Banthia, Apache-2.0.
Includes work from lsernau/grh-lean at 72fead1, Copyright 2026 Anthropic, PBC.
The latter rewrites work by Levent Alpöge and adapts Mathlib declarations.
See the full notices in ErdosGRH/NOTICE in the cited revision. -/

-- ErdosGRH.Bridge.Engine
/-
Copyright 2026 Rahil Banthia. Apache License 2.0. See ErdosGRH/NOTICE.
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for version modules. The contour shift below now takes generic regular-part bounds.
-/

/-!
# The engine: averaged sums from any `BridgeInput`

On `re s = 2`: `L(a, s) = ρ/(s-1) - logDeriv E s` (`BridgeInput.hasSum`), so
`(ψ₁(x+h) - ψ₁(x))/h = ρ (x - 1 + h/2) - (1/2π) ∫_{(2)} logDeriv E · K`. Move the second integral
to `re s = 1/2 + δ` (holomorphic there under GRH) and bound it there:
`(1/2π) · 20 · 144/δ² · X^{1/2+δ} · log(M(X/h+5)) · log(X/h+5)` with `X = x + h`.
Fixing `δ` gives the ε-loss bridge; `δ ≍ 1/log x` gives `√x (log qx)^4`.
-/

noncomputable section

open Complex MeasureTheory Filter Topology

namespace ErdosGRH

variable {a : ℕ → ℂ} {E : ℂ → ℂ} {ρ : ℂ} {M : ℝ}

/-- `‖s‖² ≥ 1/4 + (im s)²` for `re s ≥ 1/2`. -/
theorem quarter_add_sq_le_norm_sq {s : ℂ} (hs : 1 / 2 ≤ s.re) : 1 / 4 + s.im ^ 2 ≤ ‖s‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith

/-- Data needed to shift the *regular* part of the Perron integrand.
The pole can be evaluated separately even when a frequency moves it away from one. -/
structure RegularBound (G : ℂ → ℂ) (M : ℝ) : Prop where
  one_le_M : 1 ≤ M
  holomorphic : ∀ {s : ℂ}, 1 / 2 < s.re → DifferentiableAt ℂ G s
  bound : ∀ {δ σ : ℝ}, 0 < δ → δ ≤ 1 / 2 → 1 / 2 + δ ≤ σ → σ ≤ 2 →
    ∀ t : ℝ, ‖G (σ + t * I)‖ ≤ 144 / δ ^ 2 * Real.log (M * (|t| + 5))

theorem BridgeInput.regular (hI : BridgeInput a E ρ M) : RegularBound (logDeriv E) M where
  one_le_M := hI.one_le_M
  holomorphic := hI.differentiableAt_logDeriv
  bound := hI.norm_logDeriv_le

variable {G : ℂ → ℂ}

/-- The integrand `G · K` on a strip `σ₀ ≤ re s ≤ 2`, uniformly. -/
theorem RegularBound.norm_logDeriv_kernel_le (hI : RegularBound G M) {x h σ₀ : ℝ} (hx : 0 < x)
    (hh : 0 < h) (hσ₀ : 1 / 2 < σ₀) {s : ℂ} (hs1 : σ₀ ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖G s * kernel x h s‖ ≤ 144 / (min (σ₀ - 1 / 2) (1 / 2)) ^ 2 *
      Real.log (M * (|s.im| + 5)) * (2 * (1 + x + h) ^ 3 / (h * (1 / 4 + s.im ^ 2))) := by
  set δ₀ := min (σ₀ - 1 / 2) (1 / 2) with hδ₀
  have hδ₀pos : 0 < δ₀ := lt_min (by linarith) (by norm_num)
  have hδ₀2 : δ₀ ≤ 1 / 2 := min_le_right _ _
  have hδ₀σ : δ₀ ≤ σ₀ - 1 / 2 := min_le_left _ _
  have hM := hI.one_le_M
  have hL := hI.bound hδ₀pos hδ₀2 (σ := s.re) (by linarith) hs2 s.im
  rw [Complex.re_add_im] at hL
  have hre0 : 0 < s.re := by linarith
  have hK := norm_kernel_le' hx hh hre0
  have hpow : (x + h) ^ (s.re + 1) ≤ (1 + x + h) ^ 3 := by
    calc (x + h) ^ (s.re + 1) ≤ (1 + x + h) ^ (s.re + 1) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      _ ≤ (1 + x + h) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (1 + x + h) ^ 3 := by norm_cast
  have hnorm : 1 / 4 + s.im ^ 2 ≤ ‖s‖ ^ 2 := quarter_add_sq_le_norm_sq (by linarith)
  have hK2 : ‖kernel x h s‖ ≤ 2 * (1 + x + h) ^ 3 / (h * (1 / 4 + s.im ^ 2)) := by
    calc ‖kernel x h s‖ ≤ 2 * (x + h) ^ (s.re + 1) / (h * ‖s‖ ^ 2) := hK
      _ ≤ 2 * (1 + x + h) ^ 3 / (h * (1 / 4 + s.im ^ 2)) := by
        apply div_le_div₀ (by positivity) (by linarith) (by positivity)
        exact mul_le_mul_of_nonneg_left hnorm hh.le
  have hlog0 : 0 ≤ Real.log (M * (|s.im| + 5)) := by
    apply Real.log_nonneg
    have := abs_nonneg s.im
    nlinarith
  rw [norm_mul]
  calc ‖G s‖ * ‖kernel x h s‖
      ≤ (144 / δ₀ ^ 2 * Real.log (M * (|s.im| + 5))) *
          (2 * (1 + x + h) ^ 3 / (h * (1 / 4 + s.im ^ 2))) :=
        mul_le_mul hL hK2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem RegularBound.continuous_line (hI : RegularBound G M) {x h σ : ℝ} (hx : 0 < x)
    (hh : 0 < h) (hσ : 1 / 2 < σ) :
    Continuous (fun t : ℝ ↦ G (σ + t * I) * kernel x h (σ + t * I)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hre : ((σ : ℂ) + t * I).re = σ := by simp
  have hc : ContinuousAt (fun t : ℝ ↦ (σ : ℂ) + t * I) t := by fun_prop
  have h1 := (hI.holomorphic (s := σ + t * I) (by rw [hre]; exact hσ)).continuousAt
  have h2 := (differentiableAt_kernel hx hh (s := σ + t * I) (by rw [hre]; linarith)).continuousAt
  exact (h1.comp_of_eq hc rfl).mul (h2.comp_of_eq hc rfl)

theorem RegularBound.integrable_line (hI : RegularBound G M) {x h σ : ℝ} (hx : 0 < x)
    (hh : 0 < h) (hσ : 1 / 2 < σ) (hσ2 : σ ≤ 2) :
    Integrable (fun t : ℝ ↦ G (σ + t * I) * kernel x h (σ + t * I)) := by
  set C₀ := 144 / (min (σ - 1 / 2) (1 / 2)) ^ 2 * (2 * (1 + x + h) ^ 3 / h) with hC₀
  refine ((integrable_log_div_sq hI.one_le_M).const_mul C₀).mono'
    (hI.continuous_line hx hh hσ).aestronglyMeasurable (Filter.Eventually.of_forall (fun t ↦ ?_))
  have hre : ((σ : ℂ) + t * I).re = σ := by simp
  have him : ((σ : ℂ) + t * I).im = t := by simp
  have hb := hI.norm_logDeriv_kernel_le hx hh hσ (s := σ + t * I) (by rw [hre])
    (by rw [hre]; exact hσ2)
  rw [him] at hb
  calc ‖G (σ + t * I) * kernel x h (σ + t * I)‖ ≤ _ := hb
    _ = C₀ * (Real.log (M * (|t| + 5)) / (1 / 4 + t ^ 2)) := by
      rw [hC₀]
      have : 0 < 1 / 4 + t ^ 2 := by positivity
      field_simp

/-- `(ψ₁(x+h) - ψ₁(x))/h = ρ (x - 1 + h/2) - (1/2π) ∫_{(2)} logDeriv E · K`. -/
theorem BridgeInput.psi1_diff_eq (hI : BridgeInput a E ρ M) {x h : ℝ} (hx : 1 ≤ x) (hh : 0 < h) :
    (psi1 a (x + h) - psi1 a x) / h =
      ρ * ((x - 1 + h / 2 : ℝ) : ℂ) -
        (1 / (2 * Real.pi)) • ∫ t : ℝ, logDeriv E (2 + t * I) * kernel x h (2 + t * I) := by
  have hx0 : 0 < x := by linarith
  rw [psi1_diff_eq_integral hI.coeff_le hx0 hh]
  have hLS : ∀ t : ℝ, LSeries a (2 + t * I) =
      ρ / ((2 : ℂ) + t * I - 1) - logDeriv E (2 + t * I) := by
    intro t
    exact (hI.hasSum (2 + t * I) (by simp)).LSeries_eq
  have hpt : ∀ t : ℝ, LSeries a (2 + t * I) * kernel x h (2 + t * I) =
      ρ * (kernel x h (2 + t * I) / ((2 : ℂ) + t * I - 1)) -
        logDeriv E (2 + t * I) * kernel x h (2 + t * I) := by
    intro t
    rw [hLS t]
    ring
  -- integrability of the two pieces
  have hint2 : Integrable (fun t : ℝ ↦ logDeriv E (2 + t * I) * kernel x h (2 + t * I)) := by
    have h := hI.regular.integrable_line hx0 hh (σ := 2) (by norm_num) le_rfl
    simpa using h
  have hint1 : Integrable (fun t : ℝ ↦ ρ * (kernel x h (2 + t * I) / ((2 : ℂ) + t * I - 1))) := by
    refine Integrable.const_mul ?_ ρ
    have hcont : Continuous (fun t : ℝ ↦ kernel x h (2 + t * I) / ((2 : ℂ) + t * I - 1)) := by
      rw [continuous_iff_continuousAt]
      intro t
      have hc : ContinuousAt (fun t : ℝ ↦ (2 : ℂ) + t * I) t := by fun_prop
      have hk := (differentiableAt_kernel hx0 hh (s := 2 + t * I) (by simp)).continuousAt
      refine (hk.comp_of_eq hc rfl).div (by fun_prop) ?_
      exact ne_zero_of_re_pos (by simp)
    refine ((integrable_inv_one_add_sq).const_mul (2 * (x + h) ^ (3 : ℝ) / h)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun t ↦ ?_))
    have hre : ((2 : ℂ) + t * I).re = 2 := by simp
    have hK := norm_kernel_le' hx0 hh (s := 2 + t * I) (by rw [hre]; norm_num)
    rw [hre] at hK
    have hs1 : 1 ≤ ‖(2 : ℂ) + t * I - 1‖ := by
      have h := norm_sub_one_ge (σ := 2) (t := t) le_rfl
      simpa using h
    have hnorm : 1 + t ^ 2 ≤ ‖(2 : ℂ) + t * I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp <;> nlinarith [sq_nonneg t]
    rw [norm_div]
    have hk0 := norm_nonneg (kernel x h (2 + t * I))
    calc ‖kernel x h (2 + t * I)‖ / ‖(2 : ℂ) + t * I - 1‖ ≤ ‖kernel x h (2 + t * I)‖ :=
          div_le_self hk0 hs1
      _ ≤ 2 * (x + h) ^ ((2 : ℝ) + 1) / (h * ‖(2 : ℂ) + t * I‖ ^ 2) := hK
      _ ≤ 2 * (x + h) ^ (3 : ℝ) / (h * (1 + t ^ 2)) := by
          rw [show (2 : ℝ) + 1 = 3 by norm_num]
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hnorm hh.le
      _ = 2 * (x + h) ^ (3 : ℝ) / h * (1 + t ^ 2)⁻¹ := by
          field_simp
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub hint1 hint2,
    integral_const_mul, smul_sub, ← mul_smul_comm, main_term_kernel hx hh]

theorem RegularBound.integral_shift (hI : RegularBound G M) {x h σ : ℝ} (hx : 0 < x)
    (hh : 0 < h) (hσ : 1 / 2 < σ) (hσ2 : σ ≤ 2) :
    ∫ t : ℝ, G (2 + t * I) * kernel x h (2 + t * I) =
      ∫ t : ℝ, G (σ + t * I) * kernel x h (σ + t * I) := by
  set C₀ := 144 / (min (σ - 1 / 2) (1 / 2)) ^ 2 * (2 * (1 + x + h) ^ 3 / h) with hC₀
  set g : ℝ → ℝ := fun t ↦ C₀ * (Real.log (M * (|t| + 5)) / (1 / 4 + t ^ 2)) with hg_def
  have hg : Integrable g := (integrable_log_div_sq hI.one_le_M).const_mul C₀
  have hg0 : Tendsto g (cocompact ℝ) (𝓝 0) := by
    have h := (tendsto_log_div_sq hI.one_le_M).const_mul C₀
    rwa [mul_zero] at h
  have hstrip := integral_vertical_eq_of_strip (Φ := fun s ↦ G s * kernel x h s) hσ2
    (fun s hs1 hs2 ↦ (hI.holomorphic (by linarith)).mul
      (differentiableAt_kernel hx hh (by linarith)))
    hg hg0 (fun s hs1 hs2 ↦ by
      have hb := hI.norm_logDeriv_kernel_le hx hh hσ hs1 hs2
      calc ‖G s * kernel x h s‖ ≤ _ := hb
        _ = g s.im := by
          simp only [hg_def, hC₀]
          have : 0 < 1 / 4 + s.im ^ 2 := by positivity
          field_simp)
  have h2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
  simp only [h2] at hstrip
  exact hstrip.symm

theorem RegularBound.norm_integral_line_le (hI : RegularBound G M) {x h δ : ℝ} (hx : 0 < x)
    (hh : 0 < h) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ‖∫ t : ℝ, G ((1 / 2 + δ : ℝ) + t * I) * kernel x h ((1 / 2 + δ : ℝ) + t * I)‖ ≤
      2880 / δ ^ 2 * (x + h) ^ (1 / 2 + δ) * Real.log (M * ((x + h) / h + 5)) *
        Real.log ((x + h) / h + 5) := by
  set σ : ℝ := 1 / 2 + δ with hσ_def
  have hσ : 1 / 2 < σ := by rw [hσ_def]; linarith
  have hσ2 : σ ≤ 2 := by rw [hσ_def]; linarith
  have hM := hI.one_le_M
  have key := norm_integral_le_of_kernel_bound
    (F := fun t : ℝ ↦ G (σ + t * I) * kernel x h (σ + t * I))
    (M := M) (X := x + h) (h := h) (σ := σ) (B := 144 / δ ^ 2) hM hh (by linarith)
    (by linarith) (by positivity) (hI.integrable_line hx hh hσ hσ2) ?_ ?_
  · calc _ ≤ 20 * (144 / δ ^ 2) * (x + h) ^ σ * Real.log (M * ((x + h) / h + 5)) *
          Real.log ((x + h) / h + 5) := key
      _ = _ := by ring
  · intro t
    have hre : ((σ : ℂ) + t * I).re = σ := by simp
    have hL := hI.bound hδ hδ2 (σ := σ) le_rfl hσ2 t
    have hK := norm_kernel_le hx hh (s := σ + t * I) (by rw [hre]; linarith)
    rw [hre] at hK
    have hmax : max (1 / 2) |t| ≤ ‖(σ : ℂ) + t * I‖ := by
      apply max_le
      · calc (1 / 2 : ℝ) ≤ |((σ : ℂ) + t * I).re| := by rw [hre, abs_of_pos (by linarith)]; linarith
          _ ≤ ‖(σ : ℂ) + t * I‖ := Complex.abs_re_le_norm _
      · calc |t| = |((σ : ℂ) + t * I).im| := by simp
          _ ≤ ‖(σ : ℂ) + t * I‖ := Complex.abs_im_le_norm _
    have hK2 : ‖kernel x h (σ + t * I)‖ ≤ (x + h) ^ σ / max (1 / 2) |t| :=
      hK.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hmax)
    have hlog0 : 0 ≤ Real.log (M * (|t| + 5)) := by
      apply Real.log_nonneg
      have := abs_nonneg t
      nlinarith
    rw [norm_mul]
    exact mul_le_mul hL hK2 (norm_nonneg _) (by positivity)
  · intro t
    have hre : ((σ : ℂ) + t * I).re = σ := by simp
    have him : ((σ : ℂ) + t * I).im = t := by simp
    have hL := hI.bound hδ hδ2 (σ := σ) le_rfl hσ2 t
    have hK := norm_kernel_le' hx hh (s := σ + t * I) (by rw [hre]; linarith)
    rw [hre] at hK
    have hnorm := quarter_add_sq_le_norm_sq (s := σ + t * I) (by rw [hre]; linarith)
    rw [him] at hnorm
    have hK2 : ‖kernel x h (σ + t * I)‖ ≤ 2 * (x + h) ^ (σ + 1) / (h * (1 / 4 + t ^ 2)) :=
      hK.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hnorm hh.le))
    have hlog0 : 0 ≤ Real.log (M * (|t| + 5)) := by
      apply Real.log_nonneg
      have := abs_nonneg t
      nlinarith
    rw [norm_mul]
    exact mul_le_mul hL hK2 (norm_nonneg _) (by positivity)

/-- **Engine.** One absolute constant for every `BridgeInput`. -/
theorem engine : ∃ C : ℝ, 0 < C ∧ ∀ ⦃a : ℕ → ℂ⦄ ⦃E : ℂ → ℂ⦄ ⦃ρ : ℂ⦄ ⦃M : ℝ⦄,
    BridgeInput a E ρ M → ∀ ⦃x h δ : ℝ⦄, 1 ≤ x → 0 < h → 0 < δ → δ ≤ 1 / 2 →
      ‖(psi1 a (x + h) - psi1 a x) / h - ρ * ((x - 1 + h / 2 : ℝ) : ℂ)‖ ≤
        C / δ ^ 2 * (x + h) ^ (1 / 2 + δ) * Real.log (M * ((x + h) / h + 5)) *
          Real.log ((x + h) / h + 5) := by
  refine ⟨2880, by norm_num, ?_⟩
  intro a E ρ M hI x h δ hx hh hδ hδ2
  have hx0 : 0 < x := by linarith
  rw [hI.psi1_diff_eq hx hh, hI.regular.integral_shift hx0 hh (σ := 1 / 2 + δ) (by linarith) (by linarith),
    sub_sub_cancel_left, norm_neg, norm_smul]
  have hpi : ‖(1 / (2 * Real.pi) : ℝ)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  calc ‖(1 / (2 * Real.pi) : ℝ)‖ *
        ‖∫ t : ℝ, logDeriv E ((1 / 2 + δ : ℝ) + t * I) * kernel x h ((1 / 2 + δ : ℝ) + t * I)‖
      ≤ 1 * (2880 / δ ^ 2 * (x + h) ^ (1 / 2 + δ) * Real.log (M * ((x + h) / h + 5)) *
          Real.log ((x + h) / h + 5)) :=
        mul_le_mul hpi (hI.regular.norm_integral_line_le hx0 hh hδ hδ2) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

end ErdosGRH
end

-- ErdosGRH.Bridge.Growth
/-
Copyright 2026 Rahil Banthia. Apache License 2.0. See ErdosGRH/NOTICE.
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the version module system and the local statement of Dirichlet nonvanishing.
-/

/-!
# Uniform growth of `entireL χ` on `re s ≥ 1/2`

Everything down to `norm_regularL_le_linear` contains modified code from grh
`src/Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth.lean` lines 30–275 (lsernau/grh-lean
@ 72fead1, Copyright 2026 Anthropic, PBC, Apache-2.0, same pin); the line numbers below are in that
file. Changes: namespace `New` → `ErdosGRH`, coercions made explicit, names qualified.
grh's `ATTRIBUTION.md` records that `norm_regularL_le_linear` adapts Mathlib's
`LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_aux₃`.
The only new statement is `norm_entireL_le`.
-/

noncomputable section

open Complex Set MeasureTheory Filter Topology Asymptotics
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ErdosGRH

section Transform

variable {r : ℝ → ℂ} {C : ℝ} {s : ℂ}

/-- Source `:36`. -/
theorem norm_mul_cpow_neg_add_one_le (h_bound : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ C) {t : ℝ}
    (ht : 1 < t) : ‖r t * (t : ℂ) ^ (-(s + 1))‖ ≤ C * t ^ (-(s.re + 1)) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (one_pos.trans ht), neg_re, add_re, one_re]
  exact mul_le_mul_of_nonneg_right (h_bound t ht) (by positivity)

/-- Source `:43`. -/
theorem integrableOn_mul_cpow_of_bounded (hr : Measurable r)
    (h_bound : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ C) (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ r t * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  have h_exp : -(s.re + 1) < -1 := by linarith
  exact ((integrableOn_Ioi_rpow_of_lt h_exp one_pos).const_mul C).mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ↦ norm_mul_cpow_neg_add_one_le h_bound)

/-- Source `:50`. -/
theorem norm_integral_mul_cpow_le (h_bound : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ C) (hs : 0 < s.re) :
    ‖∫ t : ℝ in Ioi (1 : ℝ), r t * (t : ℂ) ^ (-(s + 1))‖ ≤ C / s.re := by
  have h_exp : -(s.re + 1) < -1 := by linarith
  calc
    _ ≤ ∫ t in Ioi (1 : ℝ), C * t ^ (-(s.re + 1)) :=
      norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt h_exp one_pos).const_mul C)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ↦ norm_mul_cpow_neg_add_one_le h_bound)
    _ = C / s.re := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt h_exp one_pos, Real.one_rpow, neg_add,
        neg_add_cancel_right, neg_div_neg_eq, mul_one_div]

/-- Source `:63`. -/
theorem differentiableAt_integral_mul_cpow (hr : Measurable r)
    (h_bound : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ C) (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ ↦ ∫ t : ℝ in Ioi (1 : ℝ), r t * (t : ℂ) ^ (-(z + 1))) s := by
  let f : ℝ → ℂ := (Ioi 1).indicator r
  have h_mellin (z : ℂ) : ∫ t in Ioi (1 : ℝ), r t * (t : ℂ) ^ (-(z + 1)) = mellin f (-z) := by
    rw [mellin, ← inter_eq_right.2 (Ioi_subset_Ioi zero_le_one),
      ← setIntegral_indicator measurableSet_Ioi]
    simp [f, indicator, mul_comm, sub_eq_add_neg, add_comm]
  have f_bound (t : ℝ) : ‖f t‖ ≤ |C| := by
    by_cases ht : 1 < t <;> simp [f, ht, (h_bound t _).trans (le_abs_self C)]
  have f_loc : LocallyIntegrable f :=
    (locallyIntegrable_const |C|).mono (hr.indicator measurableSet_Ioi).aestronglyMeasurable
      (.of_forall fun t ↦ by simpa using f_bound t)
  have f_top : f =O[atTop] fun t : ℝ ↦ t ^ (-(0 : ℝ)) :=
    .of_bound |C| (.of_forall fun t ↦ by simpa using f_bound t)
  have f_bot : f =O[𝓝[>] 0] fun t : ℝ ↦ t ^ (-(-s.re - 1)) := by
    refine (isBigO_zero _ _).congr' ?_ .rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with t (ht : t < 1)
    simp [f, ht.le]
  simp only [h_mellin]
  exact (mellin_differentiableAt_of_isBigO_rpow (f_loc.locallyIntegrableOn _) f_top
    (by simpa : (-s).re < 0) f_bot (by simp)).comp s differentiableAt_id.neg

end Transform

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

/-- Source `:93`. The mean value of `χ` over the classes mod `N`. -/
def charMean : ℂ := (∑ a : ZMod N, χ a) / N

/-- Source `:96`. -/
theorem norm_charMean_le_one : ‖charMean χ‖ ≤ 1 := by
  have h_sum : ‖∑ a : ZMod N, χ a‖ ≤ N := by
    simpa using norm_sum_le_of_le Finset.univ fun a _ ↦ χ.norm_le_one a
  rw [charMean, norm_div, Complex.norm_natCast]
  exact div_le_one_of_le₀ h_sum N.cast_nonneg

/-- Source `:103`. -/
theorem charMean_eq_zero (hχ : χ ≠ 1) : charMean χ = 0 := by
  rw [charMean, MulChar.sum_eq_zero_of_ne_one hχ, zero_div]

/-- Source `:108`. -/
theorem sum_range_char_add (M : ℕ) :
    ∑ n ∈ Finset.range N, χ (M + n : ℕ) = N * charMean χ := by
  rw [charMean, mul_div_cancel₀ _ (NeZero.natCast_ne N ℂ),
    ← Equiv.sum_comp (Equiv.addLeft (M : ZMod N))]
  have val_natCast : ∀ n ∈ Finset.range N, (n : ZMod N).val = n :=
    fun n hn ↦ ZMod.val_natCast_of_lt (Finset.mem_range.1 hn)
  exact Finset.sum_nbij' (fun n ↦ (n : ZMod N)) ZMod.val (by simp) (by simp [ZMod.val_lt])
    val_natCast (fun a _ ↦ ZMod.natCast_zmod_val a) (by simp)

/-- Source `:120`. Pólya-type truncated-sum bound, uniform in `N`. -/
theorem norm_sum_char_sub_le {x : ℝ} (hx : 0 ≤ x) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n - charMean χ * x‖ ≤ 2 * N := by
  let S (M : ℕ) : ℂ := ∑ n ∈ Finset.range M, (χ (1 + n : ℕ) - charMean χ)
  have S_periodic : Function.Periodic S N := by
    intro M
    simp only [S, Finset.sum_range_add, add_eq_left, ← add_assoc]
    rw [Finset.sum_sub_distrib, sum_range_char_add, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, sub_self]
  have S_le (M : ℕ) : ‖S M‖ ≤ 2 * M := by
    have term_le (n : ℕ) : ‖χ (1 + n : ℕ) - charMean χ‖ ≤ 2 :=
      (norm_sub_le_of_le (χ.norm_le_one _) (norm_charMean_le_one χ)).trans_eq one_add_one_eq_two
    exact (norm_sum_le_of_le (Finset.range M) fun n _ ↦ term_le n).trans_eq (by simp [mul_comm])
  have h_mod : ((⌊x⌋₊ % N : ℕ) : ℝ) + 1 ≤ N := mod_cast Nat.mod_lt _ (NeZero.pos N)
  have h_split : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n - charMean χ * x =
      S ⌊x⌋₊ - charMean χ * (x - ⌊x⌋₊ : ℝ) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [S, Finset.sum_sub_distrib]
    ring
  calc
    _ ≤ ‖S (⌊x⌋₊ % N)‖ + ‖charMean χ‖ * |x - ⌊x⌋₊| := by
      rw [h_split, S_periodic.map_mod_nat, ← Real.norm_eq_abs, ← norm_real, ← norm_mul]
      exact norm_sub_le _ _
    _ ≤ 2 * (⌊x⌋₊ % N : ℕ) + 1 * 1 := by
      gcongr
      exacts [S_le _, norm_charMean_le_one χ, Nat.abs_sub_floor_le hx]
    _ ≤ 2 * N := by linarith

/-- Source `:181`. -/
theorem differentiableAt_regularL {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (regularL χ) s := by
  have h_denom_diff : DifferentiableAt ℂ (fun z : ℂ ↦ if χ = 1 then z else 1) s := by
    split_ifs <;> fun_prop
  have h_denom_ne : (if χ = 1 then s else 1) ≠ 0 := by
    split_ifs
    exacts [ne_zero_of_re_pos hs, one_ne_zero]
  exact ((differentiable_entireL χ) s).div h_denom_diff h_denom_ne

/-- Source `:191`. -/
theorem regularL_eq {s : ℂ} (hs : 1 < s.re) :
    regularL χ s = LSeries (fun n : ℕ ↦ χ n) s / s * (s - if χ = 1 then 1 else 0) := by
  have hs_zero : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  rw [regularL, entireL, ← χ.LFunction_eq_LSeries hs]
  split_ifs with hχ
  · rw [hχ, DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne (ne_of_apply_ne re hs.ne')]
    field
  · field

/-- Source `:202`. -/
theorem norm_sub_ite_le {p : Prop} [Decidable p] {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖s - if p then 1 else 0‖ ≤ ‖s‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  split_ifs
  · simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, one_re, one_im]
    linarith
  · simp

/-- Source `:213`. `|𝖿_χ(s)| ≤ 1 + 4 N |s|` on `re s ≥ 1/2`, uniform in the modulus `N`. -/
theorem norm_regularL_le_linear {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖regularL χ s‖ ≤ 1 + 4 * N * ‖s‖ := by
  let κ : ℂ := charMean χ
  let δ : ℂ := if χ = 1 then 1 else 0
  let r (t : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ n - κ * t
  let Φ (z : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), r t * (t : ℂ) ^ (-(z + 1))
  have r_meas : Measurable r :=
    ((measurable_of_countable fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, χ n).comp
      Nat.measurable_floor).sub (by fun_prop)
  have r_le (t : ℝ) (ht : 1 < t) : ‖r t‖ ≤ 2 * N := norm_sum_char_sub_le χ (by linarith)
  have series_eq (z : ℂ) (hz : 1 < z.re) :
      LSeries (fun n : ℕ ↦ χ n) z = z * (Φ z + κ / (z - 1)) := by
    have h_exp : (-z).re < -1 := by simpa
    have h_sum : (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, ‖χ n‖) =O[atTop]
        fun M : ℕ ↦ (M : ℝ) ^ (1 : ℝ) := by
      refine isBigO_of_le _ fun M ↦ ?_
      have sum_le : ∑ n ∈ Finset.Icc 1 M, ‖χ n‖ ≤ M := by
        simpa using (Finset.Icc 1 M).sum_le_card_nsmul _ 1 fun n _ ↦ χ.norm_le_one n
      simpa [abs_of_nonneg, Finset.sum_nonneg] using sum_le
    have h_main : κ / (z - 1) = ∫ t in Ioi (1 : ℝ), κ * (t : ℂ) ^ (-z) := by
      rw [integral_const_mul, integral_Ioi_cpow_of_lt h_exp one_pos, ofReal_one, one_cpow,
        neg_add_eq_sub, ← neg_sub z, neg_div_neg_eq, mul_one_div]
    have h_int_r : IntegrableOn (fun t : ℝ ↦ r t * (t : ℂ) ^ (-(z + 1))) (Ioi 1) :=
      integrableOn_mul_cpow_of_bounded r_meas r_le (by linarith)
    have h_int_main : IntegrableOn (fun t : ℝ ↦ κ * (t : ℂ) ^ (-z)) (Ioi 1) :=
      (integrableOn_Ioi_cpow_of_lt h_exp one_pos).const_mul κ
    rw [LSeries_eq_mul_integral' _ zero_le_one hz h_sum, h_main,
      ← integral_add h_int_r h_int_main]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (one_pos.trans ht).ne'
    simp only [r, neg_add, cpow_add _ _ ht_ne, cpow_neg_one]
    field
  have far_right (z : ℂ) (hz : 1 < z.re) : regularL χ z = κ + Φ z * (z - δ) := by
    have hz_one : z - 1 ≠ 0 := ne_zero_of_re_pos (by simpa using hz)
    rw [regularL_eq χ hz, series_eq z hz,
      mul_div_cancel_left₀ _ (ne_zero_of_re_pos (by linarith))]
    by_cases hχ : χ = 1
    · simp only [δ, ite_eq_left hχ]
      field
    · simp [δ, κ, ite_eq_right hχ, charMean_eq_zero χ hχ]
  have identity : EqOn (regularL χ) (fun z ↦ κ + Φ z * (z - δ)) {z : ℂ | 0 < z.re} := by
    have analytic {F : ℂ → ℂ} (hF : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ F z) :
        AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re} :=
      DifferentiableOn.analyticOnNhd (fun z hz ↦ (hF z hz).differentiableWithinAt)
        (isOpen_re_gt 0)
    have h_right : AnalyticOnNhd ℂ (fun z ↦ κ + Φ z * (z - δ)) {z : ℂ | 0 < z.re} :=
      analytic fun z hz ↦
        ((differentiableAt_integral_mul_cpow r_meas r_le hz).mul (by fun_prop)).const_add κ
    have h_near_two : regularL χ =ᶠ[𝓝 2] fun z ↦ κ + Φ z * (z - δ) :=
      eventually_of_mem ((isOpen_re_gt 1).mem_nhds (by simp)) far_right
    exact (analytic fun z ↦ differentiableAt_regularL χ).eqOn_of_preconnected_of_eventuallyEq
      h_right (convex_halfSpace_re_gt 0).isPreconnected (by simp) h_near_two
  have hs_pos : 0 < s.re := by linarith
  calc
    ‖regularL χ s‖ ≤ ‖κ‖ + ‖Φ s‖ * ‖s - δ‖ := by
      rw [identity hs_pos, ← norm_mul]
      exact norm_add_le _ _
    _ ≤ 1 + 2 * N / s.re * ‖s‖ := by
      gcongr
      exacts [norm_charMean_le_one χ, norm_integral_mul_cpow_le r_le hs_pos, norm_sub_ite_le hs]
    _ ≤ 1 + 2 * N / (1 / 2) * ‖s‖ := by gcongr
    _ = 1 + 4 * N * ‖s‖ := by ring

/-- NEW. `‖entireL χ s‖ ≤ 4N (1 + ‖s‖)²` on `re s ≥ 1/2`: for `χ ≠ 1`, `entireL = regularL`; for
`χ = 1`, `entireL χ s = s · regularL χ s`. This is the `growth` field of `BridgeInput` with
`M = 4N`. -/
theorem norm_entireL_le {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖entireL χ s‖ ≤ 4 * N * (1 + ‖s‖) ^ 2 := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hreg := norm_regularL_le_linear χ hs
  have hs0 : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  have hnorm := norm_nonneg s
  have key : 1 + 4 * N * ‖s‖ ≤ 4 * N * (1 + ‖s‖) := by nlinarith
  by_cases hχ : χ = 1
  · have heq : entireL χ s = s * regularL χ s := by
      rw [regularL, ite_eq_left hχ]
      field
    rw [heq, norm_mul]
    calc ‖s‖ * ‖regularL χ s‖ ≤ (1 + ‖s‖) * (4 * N * (1 + ‖s‖)) := by
          gcongr
          · linarith
          · linarith
      _ = 4 * N * (1 + ‖s‖) ^ 2 := by ring
  · have heq : entireL χ s = regularL χ s := by
      rw [regularL, ite_eq_right hχ, div_one]
    rw [heq]
    calc ‖regularL χ s‖ ≤ 4 * N * (1 + ‖s‖) := hreg.trans key
      _ ≤ 4 * N * (1 + ‖s‖) ^ 2 := by
          have : (1 + ‖s‖) ≤ (1 + ‖s‖) ^ 2 := by nlinarith
          have h4 : (0 : ℝ) ≤ 4 * N := by positivity
          exact mul_le_mul_of_nonneg_left this h4

end ErdosGRH
end

-- ErdosGRH.Bridge.LowerBound
/-
Copyright 2026 Rahil Banthia. Apache License 2.0. See ErdosGRH/NOTICE.
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the version module system and the local statement of Dirichlet nonvanishing.
-/

/-!
# An absolute lower bound for `entireL χ` on `re s = 2`

`|L(s, χ)| ≥ 1 - ∑_{n ≥ 2} n^{-2} = 2 - π²/6 > 1/3` for `re s ≥ 2`, and `|s - 1| ≥ 1` on
`re s = 2`. No Euler product or Möbius inversion needed. These points are the centres of the
Borel–Carathéodory discs in `LogDeriv.lean`.
-/

noncomputable section

open Complex
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ErdosGRH

/-- Term `n = 1` is `1`; the rest is at most `π²/6 - 1 < 2/3` (since `π < 3.15`). -/
theorem norm_LSeries_char_ge {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 2 ≤ s.re) :
    1 / 3 ≤ ‖LSeries (fun n : ℕ ↦ χ n) s‖ := by
  have hsum : LSeriesSummable (fun n : ℕ ↦ χ n) s :=
    χ.LSeriesSummable_of_one_lt_re (by linarith)
  have h1 : Summable (fun n ↦ LSeries.term (fun n : ℕ ↦ χ n) s (n + 1)) :=
    (summable_nat_add_iff 1).2 hsum
  set rest := ∑' n : ℕ, LSeries.term (fun n : ℕ ↦ χ n) s (n + 1 + 1) with hrest_def
  have hsplit : LSeries (fun n : ℕ ↦ χ n) s = 1 + rest := by
    rw [LSeries, hsum.tsum_eq_zero_add, h1.tsum_eq_zero_add, hrest_def]
    simp
  have hg : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have := (hasSum_nat_add_iff' 2).2 hasSum_zeta_two
    simpa [Finset.sum_range_succ] using this
  have hterm : ∀ n : ℕ,
      ‖LSeries.term (fun n : ℕ ↦ χ n) s (n + 1 + 1)‖ ≤ 1 / ((n : ℝ) + 2) ^ 2 := by
    intro n
    rw [LSeries.norm_term_eq, ite_eq_right (by omega)]
    have hn1 : (1 : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) := by norm_cast; omega
    have hpow : ((n + 1 + 1 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le hn1 hs
    have hpos : (0 : ℝ) < ((n + 1 + 1 : ℕ) : ℝ) ^ (2 : ℝ) := by positivity
    calc ‖χ ↑(n + 1 + 1)‖ / ((n + 1 + 1 : ℕ) : ℝ) ^ s.re
        ≤ 1 / ((n + 1 + 1 : ℕ) : ℝ) ^ (2 : ℝ) :=
          div_le_div₀ zero_le_one (χ.norm_le_one _) hpos hpow
      _ = 1 / ((n : ℝ) + 2) ^ 2 := by
          rw [Real.rpow_two]
          push_cast
          ring
  have hrest : ‖rest‖ ≤ Real.pi ^ 2 / 6 - 1 := tsum_of_norm_bounded hg hterm
  have key : (1 : ℝ) ≤ ‖1 + rest‖ + ‖rest‖ := by
    have := norm_add_le (1 + rest) (-rest)
    simpa using this
  have hpi : Real.pi ^ 2 < 10 := by
    have h := Real.pi_lt_d2
    have h0 := Real.pi_pos
    norm_num at h
    nlinarith
  rw [hsplit]
  linarith

/-- The `lower` field of `BridgeInput`. -/
theorem quarter_le_norm_entireL_two {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (t : ℝ) :
    1 / 4 ≤ ‖entireL χ (2 + t * I)‖ := by
  set s : ℂ := 2 + t * I with hs_def
  have hre : s.re = 2 := by simp [s]
  have hs1 : 1 < s.re := by rw [hre]; norm_num
  have hL := norm_LSeries_char_ge χ (s := s) (by rw [hre])
  rw [entireL]
  split_ifs with hχ
  · subst hχ
    have hne : s ≠ 1 := by
      intro h
      rw [h] at hre
      norm_num at hre
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hne,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_eq_LSeries _ hs1,
      norm_mul]
    have h1 : 1 ≤ ‖s - 1‖ := by
      have hre1 : (s - 1).re = 1 := by rw [sub_re, hre]; norm_num
      calc (1 : ℝ) = |(s - 1).re| := by rw [hre1]; norm_num
        _ ≤ ‖s - 1‖ := Complex.abs_re_le_norm _
    nlinarith [norm_nonneg (LSeries (fun n : ℕ ↦ (1 : DirichletCharacter ℂ N) n) s)]
  · rw [DirichletCharacter.LFunction_eq_LSeries _ hs1]
    linarith

end ErdosGRH
end

-- ErdosGRH.Bridge.Nonvanishing
/-
Copyright 2026 Rahil Banthia. Apache License 2.0. See ErdosGRH/NOTICE.
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the version module system and the local statement of Dirichlet nonvanishing.
-/

/-!
# Where GRH enters, and the `BridgeInput` instance for Dirichlet characters

The only use of GRH in the whole bridge is `entireL χ s ≠ 0` for `re s > 1/2`.
`bridgeInput_entireL` takes that nonvanishing as a hypothesis, so the `q = 1` pipeline can use the
weaker `ZetaNonvanishingRightOfHalf` (implied by Mathlib's `RiemannHypothesis` and by GRH alike).
-/

noncomputable section

open Complex
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ErdosGRH

/-- `ζ(s) ≠ 0` for `re s > 1/2`, `s ≠ 1`: the only input the `q = 1` pipeline needs. -/
def ZetaNonvanishingRightOfHalf : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0

/-- Trivial zeros have negative real part. Same argument as
`ErdosGRH.Smoke.riemannZeta_ne_zero_of_half_lt_re` (`Smoke.lean`). -/
theorem zetaNonvanishing_of_RH (hRH : RiemannHypothesis) : ZetaNonvanishingRightOfHalf := by
  intro s hs h1 h
  have hnt : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    rw [this] at hs
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have := hRH s h hnt h1
  linarith

/-- `hGRH 1 1 s hs (.inr hs1)` and `DirichletCharacter.LFunction_modOne_eq`. -/
theorem zetaNonvanishing_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) :
    ZetaNonvanishingRightOfHalf := by
  intro s hs hs1
  have := hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (.inr hs1)
  rwa [DirichletCharacter.LFunction_modOne_eq] at this

/-- GRH, in the form the engine uses. -/
theorem entireL_ne_zero_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 / 2 < s.re) : entireL χ s ≠ 0 := by
  rw [entireL]
  split_ifs with hχ
  · obtain rfl | hs1 := eq_or_ne s 1
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N
    · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
      exact mul_ne_zero (sub_ne_zero.2 hs1) (hGRH N 1 s hs (.inr hs1))
  · exact hGRH N χ s hs (.inl hχ)

/-- `q = 1`: `entireL 1 = (s - 1) ζ(s)` away from `1`. -/
theorem entireL_one_ne_zero_of_zeta (hζ : ZetaNonvanishingRightOfHalf) {s : ℂ}
    (hs : 1 / 2 < s.re) : entireL (1 : DirichletCharacter ℂ 1) s ≠ 0 := by
  rw [entireL, ite_eq_left rfl]
  obtain rfl | hs1 := eq_or_ne s 1
  · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
  · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    exact mul_ne_zero (sub_ne_zero.2 hs1) (hζ s hs hs1)

/-- The `BridgeInput` instance, uniform in `N`: `M = 4N`, `ρ = 1_{χ = 1}`. -/
theorem bridgeInput_entireL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hne : ∀ s : ℂ, 1 / 2 < s.re → entireL χ s ≠ 0) :
    BridgeInput (fun n : ℕ ↦ χ n * (Λ n : ℂ)) (entireL χ) (if χ = 1 then 1 else 0) (4 * N) where
  coeff_le n := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
  differentiable := differentiable_entireL χ
  hasSum _ hs := LSeriesHasSum_mul_vonMangoldt χ hs
  ne_zero := hne
  one_le_M := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
    linarith
  growth _ hs := norm_entireL_le χ hs
  lower t := quarter_le_norm_entireL_two χ t

end ErdosGRH
end

-- ErdosGRH.Bridge.Zeta
/-
Copyright 2026 Rahil Banthia. Apache License 2.0. See ErdosGRH/NOTICE.
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the version module system and the local statement of Dirichlet nonvanishing.
-/

/-!
# Pipeline test: `q = 1`

`ψ(x) = x + O(√x (log x)^4)` from `ζ(s) ≠ 0` on `re s > 1/2`. This exercises the whole analytic
engine; only orthogonality and the `φ(q)` bookkeeping are left for the general case.
Choice: `h = √x`, `δ = 1/log x` (so `δ ≤ 1/2` for `x ≥ 16`, `(x+h)^δ ≤ e² < 8`,
`δ⁻² = log² x`), sandwich at `x` and `x - h`; `x < 16` by the trivial bound.
-/

noncomputable section

open Complex
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ErdosGRH

/-- `(1 : DirichletCharacter ℂ 1) n = 1` for every `n` (everything is a unit in `ZMod 1`). -/
theorem bridgeInput_zeta (hζ : ZetaNonvanishingRightOfHalf) :
    BridgeInput (fun n : ℕ ↦ (Λ n : ℂ)) (entireL (1 : DirichletCharacter ℂ 1)) 1 4 := by
  have h := bridgeInput_entireL (1 : DirichletCharacter ℂ 1)
    (fun s hs ↦ entireL_one_ne_zero_of_zeta hζ hs)
  have h1 : (fun n : ℕ ↦ (1 : DirichletCharacter ℂ 1) n * (Λ n : ℂ)) = fun n ↦ (Λ n : ℂ) := by
    ext n
    rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul]
  rw [h1, ite_eq_left rfl] at h
  simpa using h

theorem psiR_vonMangoldt_eq (x : ℝ) : psiR (fun n ↦ Λ n) x = Chebyshev.psi x := by
  unfold psiR Chebyshev.psi
  congr 1

/-- The engine for `ψ`, in real form. -/
theorem psi1R_vonMangoldt_bound (hζ : ZetaNonvanishingRightOfHalf) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ ⦃x h δ : ℝ⦄, 1 ≤ x → 0 < h → 0 < δ → δ ≤ 1 / 2 →
      |(psi1R (fun n ↦ Λ n) (x + h) - psi1R (fun n ↦ Λ n) x) / h - (x - 1 + h / 2)| ≤
        C₀ / δ ^ 2 * (x + h) ^ (1 / 2 + δ) * Real.log (4 * ((x + h) / h + 5)) *
          Real.log ((x + h) / h + 5) := by
  obtain ⟨C₀, hC₀, hE⟩ := engine
  refine ⟨C₀, hC₀, fun x h δ hx hh hδ hδ2 ↦ ?_⟩
  have hb := hE (bridgeInput_zeta hζ) hx hh hδ hδ2
  have hofReal : ∀ y : ℝ, psi1 (fun n : ℕ ↦ (Λ n : ℂ)) y = (psi1R (fun n ↦ Λ n) y : ℂ) :=
    fun y ↦ psi1_ofReal (fun n ↦ Λ n) y
  rw [hofReal, hofReal, one_mul] at hb
  have hcast : ((psi1R (fun n ↦ Λ n) (x + h) : ℂ) - (psi1R (fun n ↦ Λ n) x : ℂ)) / (h : ℂ) -
      ((x - 1 + h / 2 : ℝ) : ℂ) =
      (((psi1R (fun n ↦ Λ n) (x + h) - psi1R (fun n ↦ Λ n) x) / h - (x - 1 + h / 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs] at hb
  exact hb

/-- `X^{1/2 + 1/log x} ≤ 16 √x` for `16 ≤ x`, `0 < X ≤ 2x`. -/
theorem rpow_half_add_inv_log_le {x X : ℝ} (hx : 16 ≤ x) (hX0 : 0 < X) (hX : X ≤ 2 * x) :
    X ^ (1 / 2 + 1 / Real.log x) ≤ 16 * Real.sqrt x := by
  set L := Real.log x with hL
  have hx0 : 0 < x := by linarith
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL2 : 2 ≤ L := by
    have : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    have h16 : Real.log 16 ≤ L := Real.log_le_log (by norm_num) hx
    linarith
  have hLpos : 0 < L := by linarith
  rw [Real.rpow_add hX0]
  have h1 : X ^ (1 / 2 : ℝ) ≤ 2 * Real.sqrt x := by
    calc X ^ (1 / 2 : ℝ) ≤ (2 * x) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hX0.le hX (by norm_num)
      _ = Real.sqrt 2 * Real.sqrt x := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
      _ ≤ 2 * Real.sqrt x := by
          have : Real.sqrt 2 ≤ 2 := by
            rw [Real.sqrt_le_left (by norm_num)]
            norm_num
          have := Real.sqrt_nonneg x
          nlinarith
  have h2 : X ^ (1 / L) ≤ 8 := by
    calc X ^ (1 / L) ≤ (2 * x) ^ (1 / L) :=
          Real.rpow_le_rpow hX0.le hX (by positivity)
      _ = Real.exp (Real.log (2 * x) * (1 / L)) := Real.rpow_def_of_pos (by positivity) _
      _ ≤ Real.exp 2 := by
          apply Real.exp_le_exp.2
          have : Real.log (2 * x) ≤ 2 * L := by
            have e : 2 * L = Real.log (x ^ 2) := by rw [Real.log_pow, hL]; norm_num
            rw [e]
            exact Real.log_le_log (by positivity) (by nlinarith)
          rw [mul_one_div, div_le_iff₀ hLpos]
          linarith
      _ ≤ 8 := by
          have : 2 ≤ Real.log 8 := by
            rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
            norm_num
            linarith
          calc Real.exp 2 ≤ Real.exp (Real.log 8) := Real.exp_le_exp.2 this
            _ = 8 := Real.exp_log (by norm_num)
  have h3 : 0 ≤ X ^ (1 / 2 : ℝ) := by positivity
  have h4 : 0 ≤ X ^ (1 / L) := by positivity
  calc X ^ (1 / 2 : ℝ) * X ^ (1 / L) ≤ (2 * Real.sqrt x) * 8 :=
        mul_le_mul h1 h2 h4 (by positivity)
    _ = 16 * Real.sqrt x := by ring

/-- The error term with `h = √x`, `δ = 1/log x`, for `16 ≤ x`, `X ≤ 2x`, `X/h ≤ √x + 1`. -/
theorem err_le {C₀ x X h : ℝ} (hC₀ : 0 < C₀) (hx : 16 ≤ x) (hh : h = Real.sqrt x)
    (hX0 : 0 < X) (hX : X ≤ 2 * x) (hXh : X / h ≤ Real.sqrt x + 1) :
    C₀ / (1 / Real.log x) ^ 2 * X ^ (1 / 2 + 1 / Real.log x) * Real.log (4 * (X / h + 5)) *
      Real.log (X / h + 5) ≤ 32 * C₀ * Real.sqrt x * Real.log x ^ 4 := by
  set L := Real.log x with hL
  have hx0 : 0 < x := by linarith
  have hsx : 4 ≤ Real.sqrt x := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL2 : 2 ≤ L := by
    have : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    have h16 : Real.log 16 ≤ L := Real.log_le_log (by norm_num) hx
    linarith
  have hLpos : 0 < L := by linarith
  have hpow : X ^ (1 / 2 + 1 / L) ≤ 16 * Real.sqrt x := rpow_half_add_inv_log_le hx hX0 hX
  -- the two logarithms
  have hXh5 : X / h + 5 ≤ x := by
    have : Real.sqrt x ≤ x / 4 := by
      have hsq := Real.sq_sqrt hx0.le
      nlinarith
    linarith
  have hXhnn : 0 ≤ X / h := by
    rw [hh]
    positivity
  have hXh0 : 0 < X / h + 5 := by linarith
  have hlogA : Real.log (4 * (X / h + 5)) ≤ 2 * L := by
    have e : 2 * L = Real.log (x ^ 2) := by rw [Real.log_pow, hL]; norm_num
    rw [e]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hlogB : Real.log (X / h + 5) ≤ L := Real.log_le_log hXh0 hXh5
  have hlogA0 : 0 ≤ Real.log (4 * (X / h + 5)) := Real.log_nonneg (by linarith)
  have hlogB0 : 0 ≤ Real.log (X / h + 5) := Real.log_nonneg (by linarith)
  have hinv : C₀ / (1 / L) ^ 2 = C₀ * L ^ 2 := by field_simp
  rw [hinv]
  have hpow0 : 0 ≤ X ^ (1 / 2 + 1 / L) := by positivity
  calc C₀ * L ^ 2 * X ^ (1 / 2 + 1 / L) * Real.log (4 * (X / h + 5)) * Real.log (X / h + 5)
      ≤ C₀ * L ^ 2 * (16 * Real.sqrt x) * (2 * L) * L := by
        gcongr
    _ = 32 * C₀ * Real.sqrt x * L ^ 4 := by ring

/-- **q = 1 bridge.** -/
theorem chebyshev_psi_of_zeta (hζ : ZetaNonvanishingRightOfHalf) :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log x ^ 4 := by
  obtain ⟨C₀, hC₀, hB⟩ := psi1R_vonMangoldt_bound hζ
  refine ⟨32 * C₀ + 400, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL0 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hsx0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hL4 : 0 < Real.log x ^ 4 := pow_pos (by linarith) 4
  have hb : (0 : ℝ) ≤ Λ 0 := le_rfl
  have hΛ : ∀ n, 0 ≤ (fun n ↦ Λ n) n := fun n ↦ ArithmeticFunction.vonMangoldt_nonneg
  rcases lt_or_ge x 16 with hsmall | hlarge
  · -- trivial range
    have hpsi := Chebyshev.psi_le_const_mul_self hx0.le
    have hpsi0 := Chebyshev.psi_nonneg x
    have hlog4 : Real.log 4 < 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      have : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9
        norm_num at this
        linarith
      linarith
    have habs : |Chebyshev.psi x - x| ≤ 112 := by
      rw [abs_le]
      constructor <;> nlinarith
    have hsx : 1.4 ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) hx0.le]
      norm_num
      linarith
    have hL4' : 0.22 ≤ Real.log x ^ 4 := by
      have h1 : 0.69 ≤ Real.log x := by linarith
      have h2 : (0.69 : ℝ) ^ 4 ≤ Real.log x ^ 4 := by
        apply pow_le_pow_left₀ (by norm_num) h1
      norm_num at h2 ⊢
      linarith
    have hprod : 0.308 ≤ Real.sqrt x * Real.log x ^ 4 := by nlinarith
    have hC0 : 0 ≤ 32 * C₀ * (Real.sqrt x * Real.log x ^ 4) := by positivity
    calc |Chebyshev.psi x - x| ≤ 112 := habs
      _ ≤ 400 * (Real.sqrt x * Real.log x ^ 4) := by nlinarith
      _ ≤ (32 * C₀ + 400) * Real.sqrt x * Real.log x ^ 4 := by nlinarith
  · -- main range
    set h := Real.sqrt x with hh_def
    set δ := 1 / Real.log x with hδ_def
    have hsx : 4 ≤ h := by
      rw [hh_def, show (4 : ℝ) = Real.sqrt 16 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hlarge
    have hsq : h ^ 2 = x := Real.sq_sqrt hx0.le
    have hhx : h ≤ x / 4 := by nlinarith
    have hL2 : 2 ≤ Real.log x := by
      have : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
        norm_num
      have h16 : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hlarge
      linarith
    have hδ0 : 0 < δ := by rw [hδ_def]; positivity
    have hδ2 : δ ≤ 1 / 2 := by
      rw [hδ_def, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hh0 : 0 < h := by linarith
    have hxh_div : x / h = h := by rw [div_eq_iff hh0.ne', ← hsq]; ring
    -- upper bound: sandwich at x
    have hup := hB (x := x) (h := h) (by linarith) hh0 hδ0 hδ2
    have herr1 := err_le hC₀ hlarge hh_def (X := x + h) (by linarith) (by linarith)
      (by rw [← hh_def, add_div, div_self hh0.ne', hxh_div])
    have hsand1 := psiR_le_psi1R_diff hΛ hx0.le hh0
    rw [psiR_vonMangoldt_eq] at hsand1
    -- lower bound: sandwich at x - h
    have hxh1 : 1 ≤ x - h := by linarith
    have hlow := hB (x := x - h) (h := h) hxh1 hh0 hδ0 hδ2
    rw [sub_add_cancel] at hlow
    have herr2 := err_le hC₀ hlarge hh_def (X := x) hx0 (by linarith)
      (by rw [← hh_def, hxh_div]; linarith)
    rw [← hh_def] at herr1 herr2
    have hsand2 := psi1R_diff_le_psiR hΛ (by linarith : 0 ≤ x - h) hh0
    rw [sub_add_cancel, psiR_vonMangoldt_eq] at hsand2
    have hE1 := abs_le.1 (hup.trans herr1)
    have hE2 := abs_le.1 (hlow.trans herr2)
    have hmain : |Chebyshev.psi x - x| ≤ 1 + h / 2 + 32 * C₀ * h * Real.log x ^ 4 := by
      rw [abs_le]
      constructor <;> linarith [hE1.1, hE1.2, hE2.1, hE2.2]
    have hL4' : 1 ≤ Real.log x ^ 4 := one_le_pow₀ (by linarith)
    have hhL : h ≤ h * Real.log x ^ 4 := le_mul_of_one_le_right (by linarith) hL4'
    calc |Chebyshev.psi x - x| ≤ 1 + h / 2 + 32 * C₀ * h * Real.log x ^ 4 := hmain
      _ ≤ (32 * C₀ + 400) * h * Real.log x ^ 4 := by nlinarith

end ErdosGRH
end

-- ErdosGRH.Bridge.Orthogonality
/-
Copyright 2026 Rahil Banthia. Apache License 2.0. See ErdosGRH/NOTICE.
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the version module system and the local statement of Dirichlet nonvanishing.
-/

/-!
# Orthogonality of characters, at the level of `ψ₁`

`residueClass a n = φ(q)⁻¹ ∑_χ χ(a)⁻¹ χ(n) Λ(n)` (Mathlib `residueClass_apply`), so `ψ₁` of the
residue class is the character average of the `ψ₁(·, χ)`. Averages of uniformly bounded errors
stay bounded by the same constant (there are `φ(q)` characters).
-/

noncomputable section

open Complex
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ErdosGRH

theorem psi1R_residueClass_eq {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (y : ℝ) :
    (psi1R (ArithmeticFunction.vonMangoldt.residueClass a) y : ℂ) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * psi1 (fun n ↦ χ n * (Λ n : ℂ)) y := by
  unfold psi1R psi1
  push_cast
  simp_rw [ArithmeticFunction.vonMangoldt.residueClass_apply ha]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun χ _ ↦ Finset.sum_congr rfl (fun n _ ↦ ?_))
  ring

theorem card_dirichletCharacter (q : ℕ) [NeZero q] :
    Fintype.card (DirichletCharacter ℂ q) = q.totient := by
  rw [← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q

theorem norm_average_le {q : ℕ} [NeZero q] (a : ZMod q) (z : DirichletCharacter ℂ q → ℂ) {B : ℝ}
    (hz : ∀ χ, ‖z χ‖ ≤ B) :
    ‖(q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * z χ‖ ≤ B := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have hsum : ‖∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * z χ‖ ≤ q.totient * B := by
    calc ‖∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * z χ‖
        ≤ ∑ χ : DirichletCharacter ℂ q, ‖χ a⁻¹ * z χ‖ := norm_sum_le _ _
      _ ≤ ∑ _χ : DirichletCharacter ℂ q, B := by
          refine Finset.sum_le_sum (fun χ _ ↦ ?_)
          rw [norm_mul]
          calc ‖χ a⁻¹‖ * ‖z χ‖ ≤ 1 * B :=
                mul_le_mul (χ.norm_le_one _) (hz χ) (norm_nonneg _) zero_le_one
            _ = B := one_mul B
      _ = q.totient * B := by
          rw [Finset.sum_const, Finset.card_univ, card_dirichletCharacter, nsmul_eq_mul]
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (q.totient : ℝ)⁻¹ * ‖∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * z χ‖
      ≤ (q.totient : ℝ)⁻¹ * (q.totient * B) := by gcongr
    _ = B := by field_simp

/-- Only `χ = 1` carries the main term. -/
theorem sum_char_inv_mul_ite_one {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (if χ = 1 then (1 : ℂ) else 0) = 1 := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (1 : DirichletCharacter ℂ q), ite_eq_left (Finset.mem_univ _)]
  obtain ⟨u, rfl⟩ := ha
  apply MulChar.one_apply
  rw [ZMod.inv_coe_unit]
  exact Units.isUnit _

end ErdosGRH
end

-- ErdosGRH.Bridge.PsiAP
/-
Copyright 2026 Rahil Banthia. Apache License 2.0. See ErdosGRH/NOTICE.
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the version module system and the local statement of Dirichlet nonvanishing.
-/

/-!
# The uniform bridge: `ψ(x; q, a) = x/φ(q) + O(√x (log qx)^4)` under GRH

Sandwich with `h = φ(q) √x` when `φ(q) ≤ √x/4` (so `h ≤ x/4` and the lower base point `x - h ≥ 1`),
`δ = 1/log x`; then `(x+h)/h ≤ √x + 1`, `log(4q((x+h)/h+5)) ≤ 2 log(qx)`, and the main-term slack
is `(1 + h/2)/φ(q) ≤ 1 + √x/2`. When `φ(q) > √x/4` the trivial bound
`ψ(x;q,a) ≤ log x · (x/q + 1)` and `x/φ(q) < 4√x` suffice; `x < 16` is trivial too.
-/

noncomputable section

open Complex
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ErdosGRH

/-- The engine for one character mod `q`, constant uniform in `q` and `χ`. -/
theorem psi1_char_diff_bound (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) ⦃x h δ : ℝ⦄,
      1 ≤ x → 0 < h → 0 < δ → δ ≤ 1 / 2 →
      ‖(psi1 (fun n ↦ χ n * (Λ n : ℂ)) (x + h) - psi1 (fun n ↦ χ n * (Λ n : ℂ)) x) / h
          - (if χ = 1 then 1 else 0) * ((x - 1 + h / 2 : ℝ) : ℂ)‖ ≤
        C / δ ^ 2 * (x + h) ^ (1 / 2 + δ) * Real.log (4 * q * ((x + h) / h + 5)) *
          Real.log ((x + h) / h + 5) := by
  obtain ⟨C, hC, hE⟩ := engine
  exact ⟨C, hC, fun q _ χ x h δ hx hh hδ hδ2 ↦
    hE (bridgeInput_entireL χ (fun s hs ↦ entireL_ne_zero_of_GRH hGRH χ hs)) hx hh hδ hδ2⟩

/-- Averaged sums in a reduced residue class. -/
theorem psi1R_residueClass_diff_bound (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
      ∀ ⦃x h δ : ℝ⦄, 1 ≤ x → 0 < h → 0 < δ → δ ≤ 1 / 2 →
        |(psi1R (ArithmeticFunction.vonMangoldt.residueClass a) (x + h)
            - psi1R (ArithmeticFunction.vonMangoldt.residueClass a) x) / h
            - (x - 1 + h / 2) / q.totient| ≤
          C / δ ^ 2 * (x + h) ^ (1 / 2 + δ) * Real.log (4 * q * ((x + h) / h + 5)) *
            Real.log ((x + h) / h + 5) := by
  obtain ⟨C, hC, hB⟩ := psi1_char_diff_bound hGRH
  refine ⟨C, hC, fun q _ a ha x h δ hx hh hδ hδ2 ↦ ?_⟩
  set z : DirichletCharacter ℂ q → ℂ := fun χ ↦
    (psi1 (fun n ↦ χ n * (Λ n : ℂ)) (x + h) - psi1 (fun n ↦ χ n * (Λ n : ℂ)) x) / h -
      (if χ = 1 then 1 else 0) * ((x - 1 + h / 2 : ℝ) : ℂ) with hz_def
  have hz := norm_average_le a z (fun χ ↦ hB q χ hx hh hδ hδ2)
  have hsum : ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * z χ =
      ((∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * psi1 (fun n ↦ χ n * (Λ n : ℂ)) (x + h)) -
        (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * psi1 (fun n ↦ χ n * (Λ n : ℂ)) x)) / h -
      (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (if χ = 1 then (1 : ℂ) else 0)) *
        ((x - 1 + h / 2 : ℝ) : ℂ) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun χ _ ↦ ?_)
    simp only [hz_def]
    ring
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q)).ne'
  have hh0 : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have hkey : (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * z χ =
      (((psi1R (ArithmeticFunction.vonMangoldt.residueClass a) (x + h)
          - psi1R (ArithmeticFunction.vonMangoldt.residueClass a) x) / h
          - (x - 1 + h / 2) / q.totient : ℝ) : ℂ) := by
    rw [hsum, sum_char_inv_mul_ite_one ha]
    push_cast
    rw [psi1R_residueClass_eq ha, psi1R_residueClass_eq ha]
    field_simp
  rw [hkey, Complex.norm_real, Real.norm_eq_abs] at hz
  exact hz

/-- Trivial range. -/
theorem psiR_residueClass_le {q : ℕ} [NeZero q] (a : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    psiR (ArithmeticFunction.vonMangoldt.residueClass a) x ≤ Real.log x * (x / q + 1) := by
  have hx0 : 0 < x := by linarith
  have hq : 0 < q := NeZero.pos q
  set S := Finset.filter (fun n : ℕ ↦ ((n : ℕ) : ZMod q) = a) (Finset.Icc 1 ⌊x⌋₊) with hS
  have hsum : psiR (ArithmeticFunction.vonMangoldt.residueClass a) x =
      ∑ n ∈ S, Λ n := by
    unfold psiR
    rw [hS, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ ↦ ?_)
    simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply,
      Set.mem_ofPred_eq]
  have hterm : ∀ n ∈ S, Λ n ≤ Real.log x := by
    intro n hn
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1.1
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).1 hn.1.2
    exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by linarith) hnx)
  have hcard : (S.card : ℝ) ≤ x / q + 1 := by
    have hc : S.card ≤ (Finset.range (⌊x⌋₊ / q + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun n ↦ n / q) ?_ ?_
      · intro n hn
        simp only [Finset.coe_range, Set.mem_Iio]
        rw [Finset.mem_coe, hS, Finset.mem_filter, Finset.mem_Icc] at hn
        have := Nat.div_le_div_right (c := q) hn.1.2
        omega
      · intro n₁ hn₁ n₂ hn₂ heq
        rw [Finset.mem_coe, hS, Finset.mem_filter] at hn₁ hn₂
        have hmod : n₁ % q = n₂ % q := by
          have h1 : (n₁ : ZMod q) = (n₂ : ZMod q) := hn₁.2.trans hn₂.2.symm
          exact (ZMod.natCast_eq_natCast_iff' n₁ n₂ q).1 h1
        simp only at heq
        rw [← Nat.div_add_mod n₁ q, ← Nat.div_add_mod n₂ q, heq, hmod]
    rw [Finset.card_range] at hc
    have h1 : ((⌊x⌋₊ / q : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) / q := Nat.cast_div_le
    have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
    have h3 : (⌊x⌋₊ : ℝ) / q ≤ x / q := div_le_div_of_nonneg_right h2 (by positivity)
    calc (S.card : ℝ) ≤ ((⌊x⌋₊ / q + 1 : ℕ) : ℝ) := by exact_mod_cast hc
      _ = ((⌊x⌋₊ / q : ℕ) : ℝ) + 1 := by push_cast; ring
      _ ≤ x / q + 1 := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [hsum]
  calc ∑ n ∈ S, Λ n ≤ ∑ _n ∈ S, Real.log x := Finset.sum_le_sum hterm
    _ = S.card * Real.log x := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (x / q + 1) * Real.log x := by gcongr
    _ = Real.log x * (x / q + 1) := by ring

/-- The error term in the AP bridge. -/
theorem err_le_AP {C₀ x X h : ℝ} {q : ℕ} (hq : (1 : ℝ) ≤ q) (hC₀ : 0 < C₀) (hx : 16 ≤ x)
    (hh0 : 0 < h) (hX0 : 0 < X) (hX : X ≤ 2 * x) (hXh : X / h ≤ Real.sqrt x + 1) :
    C₀ / (1 / Real.log x) ^ 2 * X ^ (1 / 2 + 1 / Real.log x) * Real.log (4 * q * (X / h + 5)) *
      Real.log (X / h + 5) ≤ 32 * C₀ * Real.sqrt x * Real.log ((q : ℝ) * x) ^ 4 := by
  set L := Real.log x with hL
  set Lq := Real.log ((q : ℝ) * x) with hLq
  have hx0 : 0 < x := by linarith
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL2 : 2 ≤ L := by
    have : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    have h16 : Real.log 16 ≤ L := Real.log_le_log (by norm_num) hx
    linarith
  have hLpos : 0 < L := by linarith
  have hLLq : L ≤ Lq := Real.log_le_log hx0 (by nlinarith)
  have hpow : X ^ (1 / 2 + 1 / L) ≤ 16 * Real.sqrt x := rpow_half_add_inv_log_le hx hX0 hX
  have hXh5 : X / h + 5 ≤ x := by
    have : Real.sqrt x ≤ x / 4 := by
      have hsq := Real.sq_sqrt hx0.le
      have hsx : 4 ≤ Real.sqrt x := by
        rw [show (4 : ℝ) = Real.sqrt 16 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hx
      nlinarith
    linarith
  have hXhnn : 0 ≤ X / h := div_nonneg hX0.le hh0.le
  have hXh0 : 0 < X / h + 5 := by linarith
  have hlogA : Real.log (4 * q * (X / h + 5)) ≤ 2 * Lq := by
    have e : 2 * Lq = Real.log (((q : ℝ) * x) ^ 2) := by rw [Real.log_pow, hLq]; norm_num
    rw [e]
    apply Real.log_le_log (by positivity)
    have h4 : 4 * (q : ℝ) * (X / h + 5) ≤ 4 * q * x := by
      have : (0 : ℝ) ≤ 4 * q := by positivity
      nlinarith
    have hqx : (16 : ℝ) ≤ q * x := by nlinarith
    have h5 : 4 * (q : ℝ) * x ≤ ((q : ℝ) * x) ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ q * x) (by linarith : (0 : ℝ) ≤ q * x - 4)]
    linarith
  have hlogB : Real.log (X / h + 5) ≤ L := Real.log_le_log hXh0 hXh5
  have hlogA0 : 0 ≤ Real.log (4 * q * (X / h + 5)) := by
    apply Real.log_nonneg
    have h5 : (5 : ℝ) ≤ X / h + 5 := by linarith
    nlinarith
  have hlogB0 : 0 ≤ Real.log (X / h + 5) := Real.log_nonneg (by linarith)
  have hinv : C₀ / (1 / L) ^ 2 = C₀ * L ^ 2 := by field_simp
  rw [hinv]
  have hpow0 : 0 ≤ X ^ (1 / 2 + 1 / L) := by positivity
  have hL2' : L ^ 2 ≤ Lq ^ 2 := pow_le_pow_left₀ hLpos.le hLLq 2
  have hLq0 : 0 ≤ Lq := by linarith
  have hB' : Real.log (X / h + 5) ≤ Lq := hlogB.trans hLLq
  calc C₀ * L ^ 2 * X ^ (1 / 2 + 1 / L) * Real.log (4 * q * (X / h + 5)) * Real.log (X / h + 5)
      ≤ C₀ * Lq ^ 2 * (16 * Real.sqrt x) * (2 * Lq) * Lq := by
        apply mul_le_mul _ hB' hlogB0 (by positivity)
        apply mul_le_mul _ hlogA hlogA0 (by positivity)
        apply mul_le_mul _ hpow hpow0 (by positivity)
        exact mul_le_mul_of_nonneg_left hL2' hC₀.le
    _ = 32 * C₀ * Real.sqrt x * Lq ^ 4 := by ring

/-- `x < 16`: trivial. -/
theorem psi_AP_small {q : ℕ} [NeZero q] (a : ZMod q) {C₀ x : ℝ} (hC₀ : 0 < C₀) (hx : 2 ≤ x)
    (hsmall : x < 16) :
    |psiR (ArithmeticFunction.vonMangoldt.residueClass a) x - x / (q.totient : ℝ)| ≤
      (32 * C₀ + 400) * Real.sqrt x * Real.log ((q : ℝ) * x) ^ 4 := by
  set rc := ArithmeticFunction.vonMangoldt.residueClass a with hrc_def
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have hφpos : (0 : ℝ) < q.totient := by linarith
  have hx0 : 0 < x := by linarith
  set Lq := Real.log ((q : ℝ) * x) with hLq
  have hLLq : Real.log x ≤ Lq := Real.log_le_log hx0 (by nlinarith)
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL0 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hrc : ∀ n, 0 ≤ rc n := fun n ↦ ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
  have hpsi0 : 0 ≤ psiR rc x := Finset.sum_nonneg (fun n _ ↦ hrc n)
  have htriv := psiR_residueClass_le a (by linarith : (1 : ℝ) ≤ x)
  have hxφ0 : 0 ≤ x / q.totient := by positivity
  have hxφ : x / q.totient ≤ x := div_le_self hx0.le hφ1
  have hlogx : Real.log x ≤ 3 := by
    have h16 : Real.log x ≤ Real.log 16 := Real.log_le_log hx0 hsmall.le
    have : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    have : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    linarith
  have hlogx0 : 0 ≤ Real.log x := by linarith
  have hpsi : psiR rc x ≤ 51 := by
    have : x / q + 1 ≤ 17 := by
      have : x / q ≤ x := div_le_self hx0.le hq1
      linarith
    calc psiR rc x ≤ Real.log x * (x / q + 1) := htriv
      _ ≤ 3 * 17 := mul_le_mul hlogx this (by positivity) (by norm_num)
      _ = 51 := by norm_num
  have habs : |psiR rc x - x / q.totient| ≤ 67 := by
    rw [abs_le]
    constructor <;> linarith
  have hsx : 1.4 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]
    norm_num
    linarith
  have hL4' : 0.22 ≤ Lq ^ 4 := by
    have h1 : 0.69 ≤ Lq := by linarith
    have h2 : (0.69 : ℝ) ^ 4 ≤ Lq ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
    norm_num at h2 ⊢
    linarith
  have hprod : 0.308 ≤ Real.sqrt x * Lq ^ 4 := by nlinarith
  have hC0 : 0 ≤ 32 * C₀ * (Real.sqrt x * Lq ^ 4) := by positivity
  calc |psiR rc x - x / q.totient| ≤ 67 := habs
    _ ≤ 400 * (Real.sqrt x * Lq ^ 4) := by linarith
    _ ≤ (32 * C₀ + 400) * Real.sqrt x * Lq ^ 4 := by linarith

/-- `x ≥ 16`, `φ(q) > √x/4`: trivial, since `x/φ(q) < 4√x`. -/
theorem psi_AP_large {q : ℕ} [NeZero q] (a : ZMod q) {C₀ x : ℝ} (hC₀ : 0 < C₀)
    (hlarge : 16 ≤ x) (hφx : Real.sqrt x / 4 < q.totient) :
    |psiR (ArithmeticFunction.vonMangoldt.residueClass a) x - x / (q.totient : ℝ)| ≤
      (32 * C₀ + 400) * Real.sqrt x * Real.log ((q : ℝ) * x) ^ 4 := by
  set rc := ArithmeticFunction.vonMangoldt.residueClass a with hrc_def
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have hφpos : (0 : ℝ) < q.totient := by linarith
  have hφq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hx0 : 0 < x := by linarith
  set Lq := Real.log ((q : ℝ) * x) with hLq
  have hLLq : Real.log x ≤ Lq := Real.log_le_log hx0 (by nlinarith)
  have hsx0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hsx4 : 4 ≤ Real.sqrt x := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hlarge
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL2 : 2 ≤ Real.log x := by
    have : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    have h16 : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hlarge
    linarith
  have hLq4 : 1 ≤ Lq ^ 4 := one_le_pow₀ (by linarith)
  have hLqLq4 : Lq ≤ Lq ^ 4 := by
    calc Lq = Lq ^ 1 := (pow_one Lq).symm
      _ ≤ Lq ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hrc : ∀ n, 0 ≤ rc n := fun n ↦ ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
  have hpsi0 : 0 ≤ psiR rc x := Finset.sum_nonneg (fun n _ ↦ hrc n)
  have htriv := psiR_residueClass_le a (by linarith : (1 : ℝ) ≤ x)
  have hxφ0 : 0 ≤ x / q.totient := by positivity
  have hxq : x / q ≤ x / q.totient := div_le_div_of_nonneg_left hx0.le hφpos hφq
  have hxφ4 : x / q.totient ≤ 4 * Real.sqrt x := by
    rw [div_le_iff₀ hφpos]
    have : x = Real.sqrt x * Real.sqrt x := by rw [← sq, hsq]
    nlinarith
  have hpsi : psiR rc x ≤ 5 * Real.sqrt x * Real.log x := by
    have hlogx0 : 0 ≤ Real.log x := by linarith
    calc psiR rc x ≤ Real.log x * (x / q + 1) := htriv
      _ ≤ Real.log x * (4 * Real.sqrt x + Real.sqrt x) := by
        apply mul_le_mul_of_nonneg_left _ hlogx0
        linarith
      _ = 5 * Real.sqrt x * Real.log x := by ring
  have habs : |psiR rc x - x / q.totient| ≤ 5 * Real.sqrt x * Real.log x + 4 * Real.sqrt x := by
    have h0 : 0 ≤ Real.sqrt x * Real.log x := mul_nonneg hsx0.le (by linarith)
    rw [abs_le]
    constructor <;> linarith
  have h1 : Real.sqrt x * Real.log x ≤ Real.sqrt x * Lq ^ 4 :=
    mul_le_mul_of_nonneg_left (hLLq.trans hLqLq4) hsx0.le
  have h2 : Real.sqrt x ≤ Real.sqrt x * Lq ^ 4 := le_mul_of_one_le_right hsx0.le hLq4
  have hC0 : 0 ≤ C₀ * (Real.sqrt x * Lq ^ 4) := by positivity
  calc |psiR rc x - x / q.totient| ≤ 5 * Real.sqrt x * Real.log x + 4 * Real.sqrt x := habs
    _ ≤ (32 * C₀ + 400) * Real.sqrt x * Lq ^ 4 := by nlinarith

/-- `x ≥ 16`, `φ(q) ≤ √x/4`: the sandwich with `h = φ(q) √x`. -/
theorem psi_AP_main (hGRH : DirichletLNonvanishingRightOfHalf) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hB : ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
      ∀ ⦃x h δ : ℝ⦄, 1 ≤ x → 0 < h → 0 < δ → δ ≤ 1 / 2 →
        |(psi1R (ArithmeticFunction.vonMangoldt.residueClass a) (x + h)
            - psi1R (ArithmeticFunction.vonMangoldt.residueClass a) x) / h
            - (x - 1 + h / 2) / q.totient| ≤
          C₀ / δ ^ 2 * (x + h) ^ (1 / 2 + δ) * Real.log (4 * q * ((x + h) / h + 5)) *
            Real.log ((x + h) / h + 5))
    {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) {x : ℝ}
    (hlarge : 16 ≤ x) (hφx : (q.totient : ℝ) ≤ Real.sqrt x / 4) :
    |psiR (ArithmeticFunction.vonMangoldt.residueClass a) x - x / (q.totient : ℝ)| ≤
      (32 * C₀ + 400) * Real.sqrt x * Real.log ((q : ℝ) * x) ^ 4 := by
  set rc := ArithmeticFunction.vonMangoldt.residueClass a with hrc_def
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have hφpos : (0 : ℝ) < q.totient := by linarith
  have hx0 : 0 < x := by linarith
  set Lq := Real.log ((q : ℝ) * x) with hLq
  have hLLq : Real.log x ≤ Lq := Real.log_le_log hx0 (by nlinarith)
  have hsx0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hsx4 : 4 ≤ Real.sqrt x := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hlarge
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL2 : 2 ≤ Real.log x := by
    have : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    have h16 : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hlarge
    linarith
  have hLq4 : 1 ≤ Lq ^ 4 := one_le_pow₀ (by linarith)
  have hrc : ∀ n, 0 ≤ rc n := fun n ↦ ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
  set h := (q.totient : ℝ) * Real.sqrt x with hh_def
  set δ := 1 / Real.log x with hδ_def
  have hh0 : 0 < h := by positivity
  have hhx : h ≤ x / 4 := by
    have : h ≤ Real.sqrt x / 4 * Real.sqrt x := by
      rw [hh_def]
      exact mul_le_mul_of_nonneg_right hφx hsx0.le
    nlinarith
  have hδ0 : 0 < δ := by rw [hδ_def]; positivity
  have hδ2 : δ ≤ 1 / 2 := by
    rw [hδ_def, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hxh_div : x / h = Real.sqrt x / q.totient := by
    rw [hh_def, div_eq_div_iff hh0.ne' hφpos.ne']
    linear_combination (-(q.totient : ℝ)) * hsq
  have hsqφ : Real.sqrt x / q.totient ≤ Real.sqrt x := div_le_self hsx0.le hφ1
  -- upper bound
  have hup := hB q a ha (x := x) (h := h) (by linarith) hh0 hδ0 hδ2
  have herr1 := err_le_AP (q := q) (X := x + h) hq1 hC₀ hlarge hh0 (by linarith)
    (by linarith) (by rw [add_div, div_self hh0.ne', hxh_div]; linarith)
  have hsand1 := psiR_le_psi1R_diff hrc hx0.le hh0
  -- lower bound
  have hxh1 : 1 ≤ x - h := by linarith
  have hlow := hB q a ha (x := x - h) (h := h) hxh1 hh0 hδ0 hδ2
  rw [sub_add_cancel] at hlow
  have herr2 := err_le_AP (q := q) (X := x) hq1 hC₀ hlarge hh0 hx0 (by linarith)
    (by rw [hxh_div]; linarith)
  have hsand2 := psi1R_diff_le_psiR hrc (by linarith : 0 ≤ x - h) hh0
  rw [sub_add_cancel] at hsand2
  have hE1 := abs_le.1 (hup.trans herr1)
  have hE2 := abs_le.1 (hlow.trans herr2)
  have e1 : (x - 1 + h / 2) / q.totient =
      x / q.totient - 1 / q.totient + Real.sqrt x / 2 := by
    rw [hh_def]
    field_simp
  have e2 : (x - h - 1 + h / 2) / q.totient =
      x / q.totient - 1 / q.totient - Real.sqrt x / 2 := by
    rw [hh_def]
    field_simp
    ring
  have hinvφ : 0 < 1 / (q.totient : ℝ) := by positivity
  have hinvφ1 : 1 / (q.totient : ℝ) ≤ 1 := by
    rw [div_le_one hφpos]
    exact hφ1
  rw [e1] at hE1
  rw [e2] at hE2
  have hmain : |psiR rc x - x / q.totient| ≤
      1 + Real.sqrt x / 2 + 32 * C₀ * Real.sqrt x * Lq ^ 4 := by
    rw [abs_le]
    constructor <;> linarith [hE1.1, hE1.2, hE2.1, hE2.2]
  have hsL : Real.sqrt x ≤ Real.sqrt x * Lq ^ 4 := le_mul_of_one_le_right hsx0.le hLq4
  calc |psiR rc x - x / q.totient| ≤ 1 + Real.sqrt x / 2 + 32 * C₀ * Real.sqrt x * Lq ^ 4 :=
        hmain
    _ ≤ (32 * C₀ + 400) * Real.sqrt x * Lq ^ 4 := by linarith

/-- **The uniform bridge**, with the exponent `4`. -/
theorem psi_AP_of_GRH_four (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n)
          - x / (q.totient : ℝ)| ≤ C * Real.sqrt x * Real.log ((q : ℝ) * x) ^ 4 := by
  obtain ⟨C₀, hC₀, hB⟩ := psi1R_residueClass_diff_bound hGRH
  refine ⟨32 * C₀ + 400, fun q _ a ha x hx ↦ ?_⟩
  change |psiR (ArithmeticFunction.vonMangoldt.residueClass a) x - x / q.totient| ≤ _
  rcases lt_or_ge x 16 with hsmall | hlarge
  · exact psi_AP_small a hC₀ hx hsmall
  · rcases le_or_gt (q.totient : ℝ) (Real.sqrt x / 4) with hφx | hφx
    · exact psi_AP_main hGRH hC₀ hB a ha hlarge hφx
    · exact psi_AP_large a hC₀ hlarge hφx

/-- **The uniform bridge** (proved with `A = 4`, see `psi_AP_of_GRH_four`). -/
theorem psi_AP_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∃ C A : ℝ, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n)
          - x / (q.totient : ℝ)| ≤ C * Real.sqrt x * Real.log (q * x) ^ A := by
  obtain ⟨C, hC⟩ := psi_AP_of_GRH_four hGRH
  refine ⟨C, 4, fun q _ a ha x hx ↦ ?_⟩
  have e : Real.log ((q : ℝ) * x) ^ (4 : ℝ) = Real.log ((q : ℝ) * x) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [e]
  exact hC q a ha x hx

end ErdosGRH
end

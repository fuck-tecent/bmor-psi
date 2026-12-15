import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattProdFiber

/-!
Layer 3 (Extension 1e): Combined `(A₁, Ψ)` Fourier transform bounds and smooth `C^4`/`C^K`
derivative bounds for `WattProdSieve.lean`.
-/

noncomputable section

namespace Bfi47Spec.Watt

open Finset Filter MeasureTheory Set Real
open scoped ComplexConjugate BigOperators ContDiff Topology FourierTransform

open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Bfi47Spec.Exc
open Bfi47Spec.Sparse
open Bfi47Spec.Weighted

/-! ### 4. Combined `(A₁, Ψ)` Fourier transform bounds (`ContDiff ℝ 4` on `A₁`!) -/

/-- Smoothness of `τ ↦ 𝓕 A₁ (ξ₁ / τ)` on `τ ∈ [1/2, 6]` for any compactly supported continuous `A₁`. -/
theorem contDiffOn_fourier_inv_scale {A₁ : ℝ → ℂ} {M : ℝ} (hM : 0 < M)
    (hA₁_cont : Continuous A₁) (hA₁_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ x = 0) (ξ₁ : ℝ) :
    ContDiffOn ℝ 2 (fun τ : ℝ => 𝓕 A₁ (ξ₁ / τ)) (Set.Ioo (1 / 2 : ℝ) 6) := by
  -- Use `ContDiff ℝ ∞ (𝓕 A₁)` for compactly supported continuous `A₁`, composed with `τ ↦ ξ₁ / τ`!
  -- Actually prove `ContDiff ℝ 2 (𝓕 A₁)` directly via `hasDerivAt_integral_of_dominated_loc_of_deriv_le` twice!
  have hF_c2 : ContDiff ℝ 2 (𝓕 A₁) := by
    have hIcc (f : ℝ → ℂ) (hf_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), f x = 0) (ξ : ℝ) :
        𝓕 f ξ = ∫ x in Set.Icc (M / 2) (2 * M),
          Complex.exp (-(2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) * f x := by
      rw [Real.fourier_eq', ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only; rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
      by_cases hx : x ∈ Set.Icc (M / 2) (2 * M)
      · rw [Set.indicator_of_mem hx]
        have he : ↑(-2 * Real.pi * (ξ * x)) * Complex.I = -(2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) := by
          push_cast; ring
        rw [he]
      · rw [Set.indicator_of_notMem hx, hf_supp x hx, mul_zero]
    have hderiv_step (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), f x = 0) :
        ∀ ξ : ℝ, HasDerivAt (𝓕 f) (𝓕 (fun x : ℝ => -(2 * ↑Real.pi * Complex.I * (x : ℂ)) * f x) ξ) ξ := by
      intro ξ₀
      have hsupp' : ∀ x ∉ Set.Icc (M / 2) (2 * M), (-(2 * ↑Real.pi * Complex.I * (x : ℂ)) * f x) = 0 :=
        fun x hx => by rw [hf_supp x hx, mul_zero]
      have heq_f : 𝓕 f = fun ξ : ℝ => ∫ x in Set.Icc (M / 2) (2 * M),
          Complex.exp (-(2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) * f x :=
        funext (hIcc f hf_supp)
      rw [heq_f, hIcc _ hsupp' ξ₀]
      obtain ⟨Bf, hBf⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (M / 2) (2 * M)) hf_cont.continuousOn
      have hBf_nn : 0 ≤ max 0 Bf := le_max_left _ _
      let F (ξ x : ℝ) : ℂ := Complex.exp (-(2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) * f x
      let F' (ξ x : ℝ) : ℂ := Complex.exp (-(2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) *
        (-(2 * ↑Real.pi * Complex.I * (x : ℂ)) * f x)
      have h1 : ∀ᶠ ξ in 𝓝 ξ₀, AEStronglyMeasurable (F ξ) (volume.restrict (Set.Icc (M / 2) (2 * M))) :=
        Eventually.of_forall fun ξ =>
          ((Complex.continuous_exp.comp (by fun_prop)).mul hf_cont).aestronglyMeasurable
      have h2 : Integrable (F ξ₀) (volume.restrict (Set.Icc (M / 2) (2 * M))) :=
        ((Complex.continuous_exp.comp (by fun_prop)).mul hf_cont).integrableOn_Icc
      have h3 : AEStronglyMeasurable (F' ξ₀) (volume.restrict (Set.Icc (M / 2) (2 * M))) :=
        ((Complex.continuous_exp.comp (by fun_prop)).mul
          ((by fun_prop : Continuous fun x : ℝ => -(2 * ↑Real.pi * Complex.I * (x : ℂ))).mul hf_cont)).aestronglyMeasurable
      have h4 : ∀ᵐ x ∂(volume.restrict (Set.Icc (M / 2) (2 * M))), ∀ ξ ∈ Metric.ball ξ₀ 1,
          ‖F' ξ x‖ ≤ (2 * Real.pi * (2 * M) * max 0 Bf) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx ξ _
        unfold F'
        rw [norm_mul, norm_mul, norm_neg]
        have hexp : ‖Complex.exp (-(2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))‖ = 1 := by
          have hre : (-(2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))).re = 0 := by simp [Complex.mul_re]
          rw [Complex.norm_exp, hre, Real.exp_zero]
        rw [hexp, one_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hx.1])]
        have hfx : ‖f x‖ ≤ max 0 Bf := (hBf x hx).trans (le_max_right _ _)
        gcongr; exact hx.2
      have h5 : Integrable (fun _ : ℝ => (2 * Real.pi * (2 * M) * max 0 Bf))
          (volume.restrict (Set.Icc (M / 2) (2 * M))) := integrableOn_const (by simp)
      have h6 : ∀ᵐ x ∂(volume.restrict (Set.Icc (M / 2) (2 * M))), ∀ ξ ∈ Metric.ball ξ₀ 1,
          HasDerivAt (fun t => F t x) (F' ξ x) ξ := by
        filter_upwards with x ξ _
        unfold F F'
        have harg : HasDerivAt (fun t : ℝ => -(2 * ↑Real.pi * Complex.I * (t : ℂ) * (x : ℂ)))
            (-(2 * ↑Real.pi * Complex.I * (x : ℂ))) ξ := by
          have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 ξ := Complex.ofRealCLM.hasDerivAt
          have h1 := ((hc.const_mul (2 * ↑Real.pi * Complex.I)).mul_const (x : ℂ)).neg
          simp only [mul_one] at h1
          exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        have hexp := harg.cexp.mul_const (f x)
        convert hexp using 1; ring
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ξ₀ zero_lt_one)
        h1 h2 h3 h4 h5 h6).2
    have hd1 : Differentiable ℝ (𝓕 A₁) := fun ξ => (hderiv_step A₁ hA₁_cont hA₁_supp ξ).differentiableAt
    have heq1 : deriv (𝓕 A₁) = 𝓕 (fun x : ℝ => -(2 * ↑Real.pi * Complex.I * (x : ℂ)) * A₁ x) :=
      funext fun ξ => (hderiv_step A₁ hA₁_cont hA₁_supp ξ).deriv
    have hf1_cont : Continuous (fun x : ℝ => -(2 * ↑Real.pi * Complex.I * (x : ℂ)) * A₁ x) := by fun_prop
    have hf1_supp : ∀ x ∉ Set.Icc (M / 2) (2 * M), -(2 * ↑Real.pi * Complex.I * (x : ℂ)) * A₁ x = 0 :=
      fun x hx => by rw [hA₁_supp x hx, mul_zero]
    have hd2 : Differentiable ℝ (deriv (𝓕 A₁)) := by
      rw [heq1]; exact fun ξ => (hderiv_step _ hf1_cont hf1_supp ξ).differentiableAt
    have heq2 : deriv (deriv (𝓕 A₁)) = 𝓕 (fun x : ℝ => -(2 * ↑Real.pi * Complex.I * (x : ℂ)) *
        (-(2 * ↑Real.pi * Complex.I * (x : ℂ)) * A₁ x)) := by
      rw [heq1]; exact funext fun ξ => (hderiv_step _ hf1_cont hf1_supp ξ).deriv
    have hc2 : Continuous (deriv (deriv (𝓕 A₁))) := by
      rw [heq2]
      have hf2_int : Integrable (fun x : ℝ => -(2 * ↑Real.pi * Complex.I * (x : ℂ)) *
          (-(2 * ↑Real.pi * Complex.I * (x : ℂ)) * A₁ x)) := by
        have hcont : Continuous (fun x : ℝ => -(2 * ↑Real.pi * Complex.I * (x : ℂ)) *
            (-(2 * ↑Real.pi * Complex.I * (x : ℂ)) * A₁ x)) := by fun_prop
        have hsupp : ∀ x ∉ Set.Icc (M / 2) (2 * M), -(2 * ↑Real.pi * Complex.I * (x : ℂ)) *
            (-(2 * ↑Real.pi * Complex.I * (x : ℂ)) * A₁ x) = 0 := fun x hx => by rw [hA₁_supp x hx, mul_zero, mul_zero]
        have heq : (fun x : ℝ => -(2 * ↑Real.pi * Complex.I * (x : ℂ)) *
            (-(2 * ↑Real.pi * Complex.I * (x : ℂ)) * A₁ x)) =
            Set.indicator (Set.Icc (M / 2) (2 * M)) (fun x : ℝ => -(2 * ↑Real.pi * Complex.I * (x : ℂ)) *
              (-(2 * ↑Real.pi * Complex.I * (x : ℂ)) * A₁ x)) := by
          funext x; by_cases hx : x ∈ Set.Icc (M / 2) (2 * M)
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx, hsupp x hx]
        rw [heq]; exact (integrable_indicator_iff measurableSet_Icc).mpr hcont.integrableOn_Icc
      exact VectorFourier.fourierIntegral_continuous continuous_fourierChar
        (innerSL ℝ).continuous₂ hf2_int
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨hd1, ?_, ?_⟩
    · simp
    · rw [Nat.cast_one, contDiff_one_iff_deriv]; exact ⟨hd2, hc2⟩
  refine hF_c2.contDiffOn.comp (contDiffOn_const.div contDiffOn_id fun τ hτ => by linarith [hτ.1])
    (Set.mapsTo_univ _ _)

/-- **Core Range-2 `(A₁, Ψ)` Fourier transform bound** using ONLY `ContDiff ℝ 4` on `A₁` and `ContDiff ℝ 2` on `Ψ`!
Splits into non-stationary (`4 * |ξ₁ * x| ≤ |ξ_t|` and `1 ≤ |ξ_t|`, order-2 IBP) vs stationary (`|ξ_t| < max 1 (4 |ξ₁ x|)`)
to obtain joint decay `(1 + M |ξ₁|)^(-5/2) * (1 + |ξ_t|)^(-3/2)` with ZERO extra derivatives! -/
theorem fourier_prod_A1_bound :
    ∃ C_pair : ℝ, 0 < C_pair ∧
      ∀ {A₁ Ψ : ℝ → ℂ} {M K_A K_Ψ ξ₁ ξ_t : ℝ},
        0 < M → 0 ≤ K_A → 0 ≤ K_Ψ →
        ContDiff ℝ 4 A₁ → (∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k A₁ x‖ ≤ K_A * M ^ (-(k : ℤ))) →
        ContDiff ℝ 2 Ψ → (∀ τ ∉ Set.Icc (3 / 4 : ℝ) 5, Ψ τ = 0) →
        (∀ j ≤ 2, ∀ τ, ‖iteratedDeriv j Ψ τ‖ ≤ K_Ψ) →
        ‖∫ τ : ℝ, Ψ τ * 𝓕 A₁ (ξ₁ / τ) * Complex.exp (-(2 * ↑Real.pi * Complex.I * (ξ_t : ℂ) * (τ : ℂ)))‖ ≤
          C_pair * K_Ψ * K_A * M * (1 + M * |ξ₁|) ^ (-(5 / 2 : ℝ)) * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := nonstat_ibp_decay 2
  refine ⟨max 1 (100000000 * max 1 C₂), by positivity, fun {A₁ Ψ M K_A K_Ψ ξ₁ ξ_t} hM hKA hKΨ hA₁_sm hA₁_supp hA₁_bd hΨ_sm hΨ_supp hΨ_bd => ?_⟩
  -- For `k ∈ {0, 4}`, `𝓕 A₁ (ξ₁ / τ) = τ^k / (2 π I ξ₁)^k * ∫_{M/2}^{2M} A₁^(k)(x) e(-ξ₁ x / τ) dx` (when `k = 4` and `ξ₁ ≠ 0`).
  have hFubini (k : ℕ) (hk : k ≤ 4) (hξ : k = 0 ∨ ξ₁ ≠ 0) :
      (∫ τ : ℝ, Ψ τ * 𝓕 A₁ (ξ₁ / τ) * Complex.exp (-(2 * ↑Real.pi * Complex.I * (ξ_t : ℂ) * (τ : ℂ)))) =
        (if k = 0 then (1 : ℂ) else ((2 * ↑Real.pi * Complex.I * (ξ₁ : ℂ)) ^ k)⁻¹) *
          ∫ x in Set.Icc (M / 2) (2 * M), iteratedDeriv k A₁ x *
            ∫ τ : ℝ, (Ψ τ * (τ : ℂ) ^ k) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ - ξ_t * τ : ℝ) : ℂ)) := by
    have hpt_τ (τ : ℝ) (hτ : τ ∈ Set.Icc (3 / 4 : ℝ) 5) :
        Ψ τ * 𝓕 A₁ (ξ₁ / τ) * Complex.exp (-(2 * ↑Real.pi * Complex.I * (ξ_t : ℂ) * (τ : ℂ))) =
          (if k = 0 then (1 : ℂ) else ((2 * ↑Real.pi * Complex.I * (ξ₁ : ℂ)) ^ k)⁻¹) *
            ∫ x in Set.Icc (M / 2) (2 * M), iteratedDeriv k A₁ x *
              ((Ψ τ * (τ : ℂ) ^ k) *
                Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ - ξ_t * τ : ℝ) : ℂ))) := by
      have hτ_pos : 0 < τ := by linarith [hτ.1]
      have hF_eq : 𝓕 A₁ (ξ₁ / τ) =
          (if k = 0 then (1 : ℂ) else ((2 * ↑Real.pi * Complex.I * (ξ₁ : ℂ)) ^ k)⁻¹) * (τ : ℂ) ^ k *
            ∫ x in Set.Icc (M / 2) (2 * M), iteratedDeriv k A₁ x *
              Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ : ℝ) : ℂ)) := by
        have hid := fourier_iteratedDeriv_eq (by linarith : M / 2 ≤ 2 * M) k
          (hA₁_sm.of_le (by exact_mod_cast hk)) hA₁_supp (ξ₁ / τ)
        have hIcc : 𝓕 (iteratedDeriv k A₁) (ξ₁ / τ) =
            ∫ x in Set.Icc (M / 2) (2 * M), iteratedDeriv k A₁ x *
              Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ : ℝ) : ℂ)) := by
          rw [Real.fourier_eq', ← integral_indicator measurableSet_Icc]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only; rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
          by_cases hx : x ∈ Set.Icc (M / 2) (2 * M)
          · rw [Set.indicator_of_mem hx, mul_comm]
            have he : ↑(-2 * Real.pi * (ξ₁ / τ * x)) * Complex.I =
                2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ : ℝ) : ℂ) := by
              push_cast; ring
            rw [he]
          · have hev : A₁ =ᶠ[𝓝 x] 0 := by
              filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy; exact hA₁_supp y hy
            rw [Set.indicator_of_notMem hx, hev.iteratedDeriv_eq]; simp
        rw [hIcc] at hid
        rcases hξ with rfl | hξne
        · simp only [↓reduceIte, pow_zero, one_mul] at hid ⊢; exact hid.symm
        · by_cases hk0 : k = 0
          · subst hk0; simp only [↓reduceIte, pow_zero, one_mul] at hid ⊢; exact hid.symm
          · rw [ite_eq_right hk0]
            have hne : (2 * ↑Real.pi * Complex.I * ((ξ₁ / τ : ℝ) : ℂ)) ^ k ≠ 0 := by
              refine pow_ne_zero k (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
                (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)
                (Complex.ofReal_ne_zero.mpr (div_ne_zero hξne hτ_pos.ne')))
            have hdiv : 𝓕 A₁ (ξ₁ / τ) = ((2 * ↑Real.pi * Complex.I * ((ξ₁ / τ : ℝ) : ℂ)) ^ k)⁻¹ *
                ∫ x in Set.Icc (M / 2) (2 * M), iteratedDeriv k A₁ x *
                  Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ : ℝ) : ℂ)) := by
              rw [hid, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
            rw [hdiv]
            refine congrArg (· * _) ?_
            have hne2 : (2 * ↑Real.pi * Complex.I * (ξ₁ : ℂ)) ^ k ≠ 0 :=
              pow_ne_zero k (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
                (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)
                (Complex.ofReal_ne_zero.mpr hξne))
            have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_pos.ne'
            rw [Complex.ofReal_div, ← mul_div_assoc, div_pow, inv_div]
            field_simp [hne2, hτC]
      rw [hF_eq]
      let C_k : ℂ := if k = 0 then (1 : ℂ) else ((2 * ↑Real.pi * Complex.I * (ξ₁ : ℂ)) ^ k)⁻¹
      change Ψ τ * (C_k * (τ : ℂ) ^ k * ∫ x in Set.Icc (M / 2) (2 * M), _) * _ = C_k * _
      have hrearr :
          Ψ τ * (C_k * (τ : ℂ) ^ k *
              ∫ x in Set.Icc (M / 2) (2 * M), iteratedDeriv k A₁ x *
                Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ : ℝ) : ℂ))) *
            Complex.exp (-(2 * ↑Real.pi * Complex.I * (ξ_t : ℂ) * (τ : ℂ))) =
          C_k * ((Ψ τ * (τ : ℂ) ^ k * Complex.exp (-(2 * ↑Real.pi * Complex.I * (ξ_t : ℂ) * (τ : ℂ)))) *
            ∫ x in Set.Icc (M / 2) (2 * M), iteratedDeriv k A₁ x *
              Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ : ℝ) : ℂ))) := by ring
      rw [hrearr, ← integral_const_mul]
      refine congrArg (C_k * ·) (setIntegral_congr_fun measurableSet_Icc fun x _ => ?_)
      have hexp :
          Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ : ℝ) : ℂ)) *
            Complex.exp (-(2 * ↑Real.pi * Complex.I * (ξ_t : ℂ) * (τ : ℂ))) =
          Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ - ξ_t * τ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (Ψ τ * (τ : ℂ) ^ k * Complex.exp (-(2 * ↑Real.pi * Complex.I * (ξ_t : ℂ) * (τ : ℂ)))) *
            (iteratedDeriv k A₁ x * Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ : ℝ) : ℂ)))
          = iteratedDeriv k A₁ x * (Ψ τ * (τ : ℂ) ^ k) *
              (Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ : ℝ) : ℂ)) *
                Complex.exp (-(2 * ↑Real.pi * Complex.I * (ξ_t : ℂ) * (τ : ℂ)))) := by ring
        _ = iteratedDeriv k A₁ x * ((Ψ τ * (τ : ℂ) ^ k) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ - ξ_t * τ : ℝ) : ℂ))) := by rw [hexp]; ring
    have hlhs_Icc :
        (∫ τ : ℝ, Ψ τ * 𝓕 A₁ (ξ₁ / τ) * Complex.exp (-(2 * ↑Real.pi * Complex.I * (ξ_t : ℂ) * (τ : ℂ)))) =
          ∫ τ in Set.Icc (3 / 4 : ℝ) 5, Ψ τ * 𝓕 A₁ (ξ₁ / τ) *
            Complex.exp (-(2 * ↑Real.pi * Complex.I * (ξ_t : ℂ) * (τ : ℂ))) := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      by_cases hτ : τ ∈ Set.Icc (3 / 4 : ℝ) 5
      · rw [Set.indicator_of_mem hτ]
      · dsimp only; rw [Set.indicator_of_notMem hτ, hΨ_supp τ hτ, zero_mul, zero_mul]
    rw [hlhs_Icc, setIntegral_congr_fun measurableSet_Icc hpt_τ, integral_const_mul]
    refine congrArg ((if k = 0 then (1 : ℂ) else ((2 * ↑Real.pi * Complex.I * (ξ₁ : ℂ)) ^ k)⁻¹) * ·) ?_
    let G (p : ℝ × ℝ) : ℂ := iteratedDeriv k A₁ p.2 *
      ((Ψ p.1 * (p.1 : ℂ) ^ k) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * p.2)) / p.1 - ξ_t * p.1 : ℝ) : ℂ)))
    have hG_cont : ContinuousOn G (Set.Icc (3 / 4 : ℝ) 5 ×ˢ Set.Icc (M / 2) (2 * M)) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k A₁ p.2)
          (Set.Icc (3 / 4 : ℝ) 5 ×ˢ Set.Icc (M / 2) (2 * M)) :=
        (hA₁_sm.continuous_iteratedDeriv k (by exact_mod_cast hk)).comp_continuousOn continuousOn_snd
      have h2 : ContinuousOn (fun p : ℝ × ℝ => Ψ p.1 * (p.1 : ℂ) ^ k)
          (Set.Icc (3 / 4 : ℝ) 5 ×ˢ Set.Icc (M / 2) (2 * M)) :=
        (hΨ_sm.continuous.comp_continuousOn continuousOn_fst).mul
          ((Complex.continuous_ofReal.comp_continuousOn continuousOn_fst).pow k)
      have h3 : ContinuousOn (fun p : ℝ × ℝ => Complex.exp (2 * ↑Real.pi * Complex.I *
            (((-(ξ₁ * p.2)) / p.1 - ξ_t * p.1 : ℝ) : ℂ)))
          (Set.Icc (3 / 4 : ℝ) 5 ×ˢ Set.Icc (M / 2) (2 * M)) :=
        Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn
            (((continuousOn_const.mul continuousOn_snd).neg.div continuousOn_fst fun p hp => by linarith [hp.1.1]).sub
              (continuousOn_const.mul continuousOn_fst))))
      exact h1.mul (h2.mul h3)
    have hG_int : Integrable G
        ((volume.restrict (Set.Icc (3 / 4 : ℝ) 5)).prod (volume.restrict (Set.Icc (M / 2) (2 * M)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hG_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [MeasureTheory.integral_integral_swap hG_int]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    rw [integral_const_mul]
    refine congrArg (iteratedDeriv k A₁ x * ·) ?_
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    by_cases hτ : τ ∈ Set.Icc (3 / 4 : ℝ) 5
    · rw [Set.indicator_of_mem hτ]
    · dsimp only; rw [Set.indicator_of_notMem hτ, hΨ_supp τ hτ, zero_mul, zero_mul]
  -- Derivative bound for `g_k(τ) := Ψ τ * τ^k` (`k ∈ {0, 4}`, order `j ≤ 2`).
  have hgk_bd (k : ℕ) (hk : k ≤ 4) :
      ContDiff ℝ 2 (fun τ : ℝ => Ψ τ * (τ : ℂ) ^ k) ∧
      (∀ τ ∉ Set.Icc (3 / 4 : ℝ) 5, Ψ τ * (τ : ℂ) ^ k = 0) ∧
      (∀ j ≤ 2, ∀ τ, ‖iteratedDeriv j (fun t : ℝ => Ψ t * (t : ℂ) ^ k) τ‖ ≤ 10000 * K_Ψ) := by
    refine ⟨hΨ_sm.mul (Complex.ofRealCLM.contDiff.pow k),
      fun τ hτ => by rw [hΨ_supp τ hτ, zero_mul], fun j hj τ => ?_⟩
    by_cases hτ : τ ∈ Set.Icc (3 / 4 : ℝ) 5
    · have hp_bd (m : ℕ) (hm : m ≤ 2) : ‖iteratedDeriv m (fun t : ℝ => (t : ℂ) ^ k) τ‖ ≤ 2500 := by
        have hderiv0 : iteratedDeriv 0 (fun t : ℝ => (t : ℂ) ^ k) τ = (τ : ℂ) ^ k := by simp [iteratedDeriv_zero]
        have hderiv1 : iteratedDeriv 1 (fun t : ℝ => (t : ℂ) ^ k) τ = (k : ℂ) * (τ : ℂ) ^ (k - 1) := by
          rw [iteratedDeriv_one]
          have h : HasDerivAt (fun t : ℝ => (t : ℂ) ^ k) ((k : ℂ) * (τ : ℂ) ^ (k - 1)) τ := by
            have h' := ((hasDerivAt_id τ).pow k).ofReal_comp
            simpa [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast] using h'
          exact h.deriv
        have hderiv2 : iteratedDeriv 2 (fun t : ℝ => (t : ℂ) ^ k) τ =
            (k : ℂ) * ((k - 1 : ℕ) : ℂ) * (τ : ℂ) ^ (k - 2) := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          have hfn : deriv (fun t : ℝ => (t : ℂ) ^ k) = fun t : ℝ => (k : ℂ) * (t : ℂ) ^ (k - 1) :=
            funext fun t => by
              have h : HasDerivAt (fun s : ℝ => (s : ℂ) ^ k) ((k : ℂ) * (t : ℂ) ^ (k - 1)) t := by
                have h' := ((hasDerivAt_id t).pow k).ofReal_comp
                simpa [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast] using h'
              exact h.deriv
          rw [hfn]
          have h : HasDerivAt (fun t : ℝ => (k : ℂ) * (t : ℂ) ^ (k - 1))
              ((k : ℂ) * (((k - 1 : ℕ) : ℂ) * (τ : ℂ) ^ (k - 1 - 1))) τ := by
            have h' := (((hasDerivAt_id τ).pow (k - 1)).const_mul (k : ℝ)).ofReal_comp
            simpa [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast] using h'
          simpa [Nat.sub_sub, mul_assoc] using h.deriv
        have hτ_le : ‖(τ : ℂ)‖ ≤ 5 := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hτ.1])]; exact hτ.2
        have hτp (n : ℕ) (hn : n ≤ 4) : ‖(τ : ℂ) ^ n‖ ≤ 625 := by
          rw [norm_pow]
          calc ‖(τ : ℂ)‖ ^ n ≤ 5 ^ n := pow_le_pow_left₀ (norm_nonneg _) hτ_le n
            _ ≤ 5 ^ 4 := pow_le_pow_right₀ (by norm_num) hn
            _ = 625 := by norm_num
        interval_cases m
        · rw [hderiv0]; exact (hτp k hk).trans (by norm_num)
        · rw [hderiv1, norm_mul, Complex.norm_natCast]
          have hk4 : (k : ℝ) ≤ 4 := by exact_mod_cast hk
          have hnn : 0 ≤ ‖(τ : ℂ) ^ (k - 1)‖ := norm_nonneg _
          have := hτp (k - 1) (by omega); nlinarith
        · rw [hderiv2, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
          have hk4 : (k : ℝ) ≤ 4 := by exact_mod_cast hk
          have hk1 : ((k - 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : k - 1 ≤ 3)
          have h12 : (k : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ 12 := by nlinarith
          have hτ2 : ‖(τ : ℂ) ^ (k - 2)‖ ≤ 25 := by
            rw [norm_pow]
            calc ‖(τ : ℂ)‖ ^ (k - 2) ≤ 5 ^ (k - 2) := pow_le_pow_left₀ (norm_nonneg _) hτ_le _
              _ ≤ 5 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
              _ = 25 := by norm_num
          have hnn : 0 ≤ ‖(τ : ℂ) ^ (k - 2)‖ := norm_nonneg _
          have hnn2 : 0 ≤ (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by positivity
          nlinarith
      have hpow_sm : ContDiffAt ℝ j (fun t : ℝ => (t : ℂ) ^ k) τ :=
        ((Complex.ofRealCLM.contDiff.pow k).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      change ‖iteratedDeriv j (Ψ * fun t : ℝ => (t : ℂ) ^ k) τ‖ ≤ _
      rw [iteratedDeriv_mul (hΨ_sm.of_le (by exact_mod_cast hj)).contDiffAt hpow_sm]
      refine (norm_sum_le _ _).trans ?_
      have hper (m : ℕ) (hm : m ∈ Finset.range (j + 1)) :
          ‖(j.choose m : ℂ) * iteratedDeriv m Ψ τ * iteratedDeriv (j - m) (fun t : ℝ => (t : ℂ) ^ k) τ‖ ≤
            (j.choose m : ℝ) * (2500 * K_Ψ) := by
        have hm_le : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have h1 := hΨ_bd m (by omega) τ
        have h2 := hp_bd (j - m) (by omega)
        calc (j.choose m : ℝ) * ‖iteratedDeriv m Ψ τ‖ * ‖iteratedDeriv (j - m) (fun t : ℝ => (t : ℂ) ^ k) τ‖
            ≤ (j.choose m : ℝ) * K_Ψ * 2500 := by gcongr
          _ = (j.choose m : ℝ) * (2500 * K_Ψ) := by ring
      refine (Finset.sum_le_sum hper).trans ?_
      rw [← Finset.sum_mul]
      have hch : (∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ)) = 2 ^ j := by exact_mod_cast Nat.sum_range_choose j
      rw [hch]
      have h2j : (2 : ℝ) ^ j ≤ 4 := by
        calc (2 : ℝ) ^ j ≤ (2 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hj
          _ = 4 := by norm_num
      nlinarith
    · have hev : (fun t : ℝ => Ψ t * (t : ℂ) ^ k) =ᶠ[𝓝 τ] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hτ] with s hs; simp [hΨ_supp s hs]
      rw [hev.iteratedDeriv_eq]; simp; positivity
  -- Inner `τ`-integral bound for fixed `x ∈ [M/2, 2M]`!
  have hinner_bd (k : ℕ) (hk : k ≤ 4) (x : ℝ) (hx : x ∈ Set.Icc (M / 2) (2 * M)) :
      ‖∫ τ : ℝ, (Ψ τ * (τ : ℂ) ^ k) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ - ξ_t * τ : ℝ) : ℂ))‖ ≤
        5 * max 1 C₂ * 10000 * K_Ψ * (27 * (1 + M * |ξ₁|) ^ (3 / 2 : ℝ)) * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ)) := by
    obtain ⟨hgk_sm, hgk_supp, hgk_b⟩ := hgk_bd k hk
    by_cases hnonstat : 4 * |-(ξ₁ * x)| ≤ |ξ_t| ∧ 1 ≤ |ξ_t|
    · have hbd := hC₂ (by positivity : 0 ≤ 10000 * K_Ψ) hnonstat.1 hnonstat.2 hgk_sm hgk_supp hgk_b
      refine hbd.trans ?_
      have h1 : |ξ_t| ^ (-(2 : ℤ)) ≤ 4 * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ)) := by
        have hξ1 : 1 + |ξ_t| ≤ 2 * |ξ_t| := by linarith [hnonstat.2]
        have hξ_pos : 0 < |ξ_t| := by linarith [hnonstat.2]
        rw [zpow_neg, zpow_ofNat, Real.rpow_neg (by positivity)]
        have hpow : (1 + |ξ_t|) ^ (3 / 2 : ℝ) ≤ 4 * |ξ_t| ^ 2 := by
          have h1' : (1 + |ξ_t|) ^ (3 / 2 : ℝ) ≤ (1 + |ξ_t|) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [hnonstat.2]) (by norm_num)
          rw [Real.rpow_two] at h1'
          nlinarith
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hM1 : (1 : ℝ) ≤ (1 + M * |ξ₁|) ^ (3 / 2 : ℝ) :=
        Real.one_le_rpow (by linarith [show 0 ≤ M * |ξ₁| by positivity]) (by norm_num)
      have hC_le : C₂ ≤ max 1 C₂ := le_max_right _ _
      calc C₂ * (10000 * K_Ψ) * |ξ_t| ^ (-(2 : ℤ))
          ≤ max 1 C₂ * (10000 * K_Ψ) * (4 * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ))) := by gcongr
        _ ≤ 5 * max 1 C₂ * 10000 * K_Ψ * (27 * (1 + M * |ξ₁|) ^ (3 / 2 : ℝ)) * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ)) := by
            have hnn : 0 ≤ max 1 C₂ * 10000 * K_Ψ * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ)) := by positivity
            nlinarith
    · -- Stationary / low-frequency case: `1 + |ξ_t| ≤ 9 * (1 + M * |ξ₁|)`!
      have hstat : 1 + |ξ_t| ≤ 9 * (1 + M * |ξ₁|) := by
        have hax : |-(ξ₁ * x)| ≤ 2 * M * |ξ₁| := by
          have hxpos : 0 < x := by linarith [hx.1]
          rw [abs_neg, abs_mul, abs_of_pos hxpos]
          have : x ≤ 2 * M := hx.2
          nlinarith [abs_nonneg ξ₁]
        by_cases h1 : 1 ≤ |ξ_t|
        · have hlt : |ξ_t| < 4 * |-(ξ₁ * x)| := by
            by_contra hle; push Not at hle; exact hnonstat ⟨hle, h1⟩
          linarith
        · have : 0 ≤ M * |ξ₁| := by positivity
          linarith
      have hpow_stat : (1 + |ξ_t|) ^ (3 / 2 : ℝ) ≤ 27 * (1 + M * |ξ₁|) ^ (3 / 2 : ℝ) := by
        have h1 : (1 + |ξ_t|) ^ (3 / 2 : ℝ) ≤ (9 * (1 + M * |ξ₁|)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hstat (by norm_num)
        rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
        have h9 : (9 : ℝ) ^ (3 / 2 : ℝ) = 27 := by
          rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
          norm_num
        rwa [h9] at h1
      have hIcc :
          (∫ τ : ℝ, (Ψ τ * (τ : ℂ) ^ k) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ - ξ_t * τ : ℝ) : ℂ))) =
          ∫ τ in Set.Icc (3 / 4 : ℝ) 5, (Ψ τ * (τ : ℂ) ^ k) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ - ξ_t * τ : ℝ) : ℂ)) := by
        rw [← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
        by_cases hτ : τ ∈ Set.Icc (3 / 4 : ℝ) 5
        · rw [Set.indicator_of_mem hτ]
        · dsimp only; rw [Set.indicator_of_notMem hτ, hgk_supp τ hτ, zero_mul]
      rw [hIcc]
      have htriv :
          ‖∫ τ in Set.Icc (3 / 4 : ℝ) 5, (Ψ τ * (τ : ℂ) ^ k) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ - ξ_t * τ : ℝ) : ℂ))‖ ≤
            5 * (10000 * K_Ψ) := by
        refine (norm_setIntegral_le_of_norm_le_const (C := 10000 * K_Ψ)
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) fun τ _ => ?_).trans ?_
        · rw [norm_mul]
          have hexp : ‖Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ - ξ_t * τ : ℝ) : ℂ))‖ = 1 := by
            have hre : (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ - ξ_t * τ : ℝ) : ℂ)).re = 0 := by
              simp [Complex.mul_re]
            rw [Complex.norm_exp, hre, Real.exp_zero]
          rw [hexp, mul_one]
          simpa [iteratedDeriv_zero] using hgk_b 0 (by omega) τ
        · rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; nlinarith
      have hinv_le : (1 : ℝ) ≤ 27 * (1 + M * |ξ₁|) ^ (3 / 2 : ℝ) * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, one_le_div (by positivity)]
        exact hpow_stat
      have h1_le : (1 : ℝ) ≤ max 1 C₂ := le_max_left _ _
      calc ‖∫ τ in Set.Icc (3 / 4 : ℝ) 5, (Ψ τ * (τ : ℂ) ^ k) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ - ξ_t * τ : ℝ) : ℂ))‖
          ≤ 5 * (10000 * K_Ψ) * 1 := by linarith
        _ ≤ 5 * max 1 C₂ * 10000 * K_Ψ * (27 * (1 + M * |ξ₁|) ^ (3 / 2 : ℝ) * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ))) := by
            have h1 : 5 * (10000 * K_Ψ) ≤ 5 * max 1 C₂ * 10000 * K_Ψ := by nlinarith
            exact mul_le_mul h1 hinv_le zero_le_one (by positivity)
        _ = 5 * max 1 C₂ * 10000 * K_Ψ * (27 * (1 + M * |ξ₁|) ^ (3 / 2 : ℝ)) * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ)) := by ring
  -- Choose `k = 0` if `M * |ξ₁| ≤ 1`, and `k = 4` if `M * |ξ₁| > 1`!
  have hC_ge : 2 * 16 * (5 * max 1 C₂ * 10000 * 27) ≤ max 1 (100000000 * max 1 C₂) := by
    have h1 : 2 * 16 * (5 * max 1 C₂ * 10000 * 27) = 43200000 * max 1 C₂ := by ring
    rw [h1]; exact le_trans (by nlinarith [le_max_left (1 : ℝ) C₂]) (le_max_right _ _)
  by_cases hMξ : M * |ξ₁| ≤ 1
  · rw [hFubini 0 (by omega) (Or.inl rfl), ite_eq_left rfl, one_mul]
    have hbd_int :
        ‖∫ x in Set.Icc (M / 2) (2 * M), iteratedDeriv 0 A₁ x *
            ∫ τ : ℝ, (Ψ τ * (τ : ℂ) ^ 0) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ - ξ_t * τ : ℝ) : ℂ))‖ ≤
          (2 * M) * (K_A * (5 * max 1 C₂ * 10000 * K_Ψ * (27 * (1 + M * |ξ₁|) ^ (3 / 2 : ℝ)) * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ)))) := by
      refine (norm_setIntegral_le_of_norm_le_const
        (C := K_A * (5 * max 1 C₂ * 10000 * K_Ψ * (27 * (1 + M * |ξ₁|) ^ (3 / 2 : ℝ)) * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ))))
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) fun x hx => ?_).trans ?_
      · rw [norm_mul]
        have h1 : ‖iteratedDeriv 0 A₁ x‖ ≤ K_A := by simpa using hA₁_bd 0 (by omega) x
        have h2 := hinner_bd 0 (by omega) x hx
        exact mul_le_mul h1 h2 (norm_nonneg _) hKA
      · rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), mul_comm]
        gcongr; linarith
    refine hbd_int.trans ?_
    have hpow4 : (1 : ℝ) ≤ 16 * (1 + M * |ξ₁|) ^ (-(4 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, one_le_div (by positivity)]
      have h1 : (1 + M * |ξ₁|) ^ (4 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      rwa [show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num] at h1
    have hcomb : (1 + M * |ξ₁|) ^ (3 / 2 : ℝ) * (1 + M * |ξ₁|) ^ (-(4 : ℝ)) = (1 + M * |ξ₁|) ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
    calc (2 * M) * (K_A * (5 * max 1 C₂ * 10000 * K_Ψ * (27 * (1 + M * |ξ₁|) ^ (3 / 2 : ℝ)) * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ))))
        = (2 * (5 * max 1 C₂ * 10000 * 27)) * K_Ψ * K_A * M * (1 + M * |ξ₁|) ^ (3 / 2 : ℝ) * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ)) * 1 := by ring
      _ ≤ (2 * (5 * max 1 C₂ * 10000 * 27)) * K_Ψ * K_A * M * (1 + M * |ξ₁|) ^ (3 / 2 : ℝ) * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ)) *
            (16 * (1 + M * |ξ₁|) ^ (-(4 : ℝ))) := by gcongr
      _ = (2 * 16 * (5 * max 1 C₂ * 10000 * 27)) * K_Ψ * K_A * M *
            ((1 + M * |ξ₁|) ^ (3 / 2 : ℝ) * (1 + M * |ξ₁|) ^ (-(4 : ℝ))) * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ)) := by ring
      _ = (2 * 16 * (5 * max 1 C₂ * 10000 * 27)) * K_Ψ * K_A * M * (1 + M * |ξ₁|) ^ (-(5 / 2 : ℝ)) * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ)) := by
            rw [hcomb]
      _ ≤ max 1 (100000000 * max 1 C₂) * K_Ψ * K_A * M * (1 + M * |ξ₁|) ^ (-(5 / 2 : ℝ)) * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ)) := by
            gcongr
  · push Not at hMξ
    have hξ_ne : ξ₁ ≠ 0 := fun h0 => by rw [h0, abs_zero, mul_zero] at hMξ; linarith
    rw [hFubini 4 le_rfl (Or.inr hξ_ne), ite_eq_right (by decide : (4 : ℕ) ≠ 0), norm_mul, norm_inv,
      norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hbd_int :
        ‖∫ x in Set.Icc (M / 2) (2 * M), iteratedDeriv 4 A₁ x *
            ∫ τ : ℝ, (Ψ τ * (τ : ℂ) ^ 4) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ - ξ_t * τ : ℝ) : ℂ))‖ ≤
          (2 * M) * ((K_A * M ^ (-4 : ℤ)) *
            (5 * max 1 C₂ * 10000 * K_Ψ * (27 * (1 + M * |ξ₁|) ^ (3 / 2 : ℝ)) * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ)))) := by
      refine (norm_setIntegral_le_of_norm_le_const
        (C := (K_A * M ^ (-4 : ℤ)) *
          (5 * max 1 C₂ * 10000 * K_Ψ * (27 * (1 + M * |ξ₁|) ^ (3 / 2 : ℝ)) * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ))))
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) fun x hx => ?_).trans ?_
      · rw [norm_mul]
        have h1 := hA₁_bd 4 le_rfl x
        have h2 := hinner_bd 4 le_rfl x hx
        exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      · rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), mul_comm]
        gcongr; linarith
    have h2pi_ge : (1 : ℝ) ≤ (2 * Real.pi) ^ 4 := one_le_pow₀ (by linarith [Real.pi_gt_three])
    have hinv_le : ((2 * Real.pi * |ξ₁|) ^ 4)⁻¹ * M ^ (-4 : ℤ) ≤ 16 * (1 + M * |ξ₁|) ^ (-(4 : ℝ)) := by
      have h1 : 1 + M * |ξ₁| ≤ 2 * (M * |ξ₁|) := by linarith
      have hpow : (1 + M * |ξ₁|) ^ (4 : ℝ) ≤ 16 * (M * |ξ₁|) ^ 4 := by
        have := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 4)
        rw [Real.mul_rpow (by norm_num) (by positivity), show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num,
          show (M * |ξ₁|) ^ (4 : ℝ) = (M * |ξ₁|) ^ (4 : ℕ) by exact_mod_cast Real.rpow_natCast (M * |ξ₁|) 4] at this
        exact this
      have hM4 : ((2 * Real.pi * |ξ₁|) ^ 4)⁻¹ * M ^ (-4 : ℤ) ≤ ((M * |ξ₁|) ^ 4)⁻¹ := by
        rw [zpow_neg, zpow_ofNat, ← mul_inv]
        refine inv_anti₀ (by positivity) ?_
        calc (M * |ξ₁|) ^ 4 = 1 * (|ξ₁| ^ 4 * M ^ 4) := by ring
          _ ≤ (2 * Real.pi) ^ 4 * (|ξ₁| ^ 4 * M ^ 4) := by gcongr
          _ = (2 * Real.pi * |ξ₁|) ^ 4 * M ^ 4 := by ring
      refine hM4.trans ?_
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hcomb : (1 + M * |ξ₁|) ^ (3 / 2 : ℝ) * (1 + M * |ξ₁|) ^ (-(4 : ℝ)) = (1 + M * |ξ₁|) ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
    calc ((2 * Real.pi * |ξ₁|) ^ 4)⁻¹ *
          ‖∫ x in Set.Icc (M / 2) (2 * M), iteratedDeriv 4 A₁ x *
              ∫ τ : ℝ, (Ψ τ * (τ : ℂ) ^ 4) *
                Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ - ξ_t * τ : ℝ) : ℂ))‖
        ≤ ((2 * Real.pi * |ξ₁|) ^ 4)⁻¹ *
            ((2 * M) * ((K_A * M ^ (-4 : ℤ)) *
              (5 * max 1 C₂ * 10000 * K_Ψ * (27 * (1 + M * |ξ₁|) ^ (3 / 2 : ℝ)) * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ))))) := by
          gcongr
      _ = (2 * (5 * max 1 C₂ * 10000 * 27)) * K_Ψ * K_A * M * (1 + M * |ξ₁|) ^ (3 / 2 : ℝ) * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ)) *
            (((2 * Real.pi * |ξ₁|) ^ 4)⁻¹ * M ^ (-4 : ℤ)) := by ring
      _ ≤ (2 * (5 * max 1 C₂ * 10000 * 27)) * K_Ψ * K_A * M * (1 + M * |ξ₁|) ^ (3 / 2 : ℝ) * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ)) *
            (16 * (1 + M * |ξ₁|) ^ (-(4 : ℝ))) := by gcongr
      _ = (2 * 16 * (5 * max 1 C₂ * 10000 * 27)) * K_Ψ * K_A * M *
            ((1 + M * |ξ₁|) ^ (3 / 2 : ℝ) * (1 + M * |ξ₁|) ^ (-(4 : ℝ))) * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ)) := by ring
      _ = (2 * 16 * (5 * max 1 C₂ * 10000 * 27)) * K_Ψ * K_A * M * (1 + M * |ξ₁|) ^ (-(5 / 2 : ℝ)) * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ)) := by
            rw [hcomb]
      _ ≤ max 1 (100000000 * max 1 C₂) * K_Ψ * K_A * M * (1 + M * |ξ₁|) ^ (-(5 / 2 : ℝ)) * (1 + |ξ_t|) ^ (-(3 / 2 : ℝ)) := by
            gcongr

/-- **Core Range-1 non-stationary `(A₁, Ψ)` Fourier bound** of arbitrary order `K : ℕ` using ONLY `ContDiff ℝ 0` (`Continuous`) on `A₁`! -/
theorem fourier_prod_A1_nonstat (K : ℕ) :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ {A₁ Ψ : ℝ → ℂ} {M K_A K_Ψ Φ_rec ξ₁ ξ_t : ℝ},
        0 < M → 0 ≤ K_A → 0 ≤ K_Ψ →
        Continuous A₁ → (∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ x = 0) → (∀ x, ‖A₁ x‖ ≤ K_A) →
        ContDiff ℝ K Ψ → (∀ τ ∉ Set.Icc (3 / 4 : ℝ) 5, Ψ τ = 0) →
        (∀ j ≤ K, ∀ τ, ‖iteratedDeriv j Ψ τ‖ ≤ K_Ψ) →
        4 * |Φ_rec| + 8 * M * |ξ₁| ≤ |ξ_t| → 1 ≤ |ξ_t| →
        ‖∫ τ : ℝ, Ψ τ * 𝓕 A₁ (ξ₁ / τ) *
            Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / τ - ξ_t * τ : ℝ) : ℂ))‖ ≤
          C_K * K_Ψ * K_A * M * |ξ_t| ^ (-(K : ℤ)) := by
  obtain ⟨CK, hCK_pos, hCK⟩ := nonstat_ibp_decay K
  refine ⟨2 * CK, by positivity, fun {A₁ Ψ M K_A K_Ψ Φ_rec ξ₁ ξ_t} hM hKA hKΨ hA₁_c hA₁_supp hA₁_bd hΨ_sm hΨ_supp hΨ_bd hns hξ1 => ?_⟩
  have hFubini :
      (∫ τ : ℝ, Ψ τ * 𝓕 A₁ (ξ₁ / τ) *
          Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / τ - ξ_t * τ : ℝ) : ℂ))) =
        ∫ x in Set.Icc (M / 2) (2 * M), A₁ x *
          ∫ τ : ℝ, Ψ τ * Complex.exp (2 * ↑Real.pi * Complex.I * (((Φ_rec - ξ₁ * x) / τ - ξ_t * τ : ℝ) : ℂ)) := by
    have hpt_τ (τ : ℝ) (hτ : τ ∈ Set.Icc (3 / 4 : ℝ) 5) :
        Ψ τ * 𝓕 A₁ (ξ₁ / τ) * Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / τ - ξ_t * τ : ℝ) : ℂ)) =
          ∫ x in Set.Icc (M / 2) (2 * M), A₁ x *
            (Ψ τ * Complex.exp (2 * ↑Real.pi * Complex.I * (((Φ_rec - ξ₁ * x) / τ - ξ_t * τ : ℝ) : ℂ))) := by
      have hIcc : 𝓕 A₁ (ξ₁ / τ) =
          ∫ x in Set.Icc (M / 2) (2 * M), A₁ x * Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ : ℝ) : ℂ)) := by
        rw [Real.fourier_eq', ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only; rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
        by_cases hx : x ∈ Set.Icc (M / 2) (2 * M)
        · rw [Set.indicator_of_mem hx, mul_comm]
          have he : ↑(-2 * Real.pi * (ξ₁ / τ * x)) * Complex.I =
              2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ : ℝ) : ℂ) := by
            push_cast; ring
          rw [he]
        · rw [Set.indicator_of_notMem hx, hA₁_supp x hx, mul_zero]
      rw [hIcc, mul_comm (Ψ τ * _), ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
      have hexp :
          Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / τ - ξ_t * τ : ℝ) : ℂ)) *
            Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ : ℝ) : ℂ)) =
          Complex.exp (2 * ↑Real.pi * Complex.I * (((Φ_rec - ξ₁ * x) / τ - ξ_t * τ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / τ - ξ_t * τ : ℝ) : ℂ)) *
            (Ψ τ * (A₁ x * Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ : ℝ) : ℂ))))
          = A₁ x * Ψ τ * (Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / τ - ξ_t * τ : ℝ) : ℂ)) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (((-(ξ₁ * x)) / τ : ℝ) : ℂ))) := by ring
        _ = A₁ x * (Ψ τ * Complex.exp (2 * ↑Real.pi * Complex.I * (((Φ_rec - ξ₁ * x) / τ - ξ_t * τ : ℝ) : ℂ))) := by
            rw [hexp]; ring
    have hlhs_Icc :
        (∫ τ : ℝ, Ψ τ * 𝓕 A₁ (ξ₁ / τ) * Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / τ - ξ_t * τ : ℝ) : ℂ))) =
          ∫ τ in Set.Icc (3 / 4 : ℝ) 5, Ψ τ * 𝓕 A₁ (ξ₁ / τ) *
            Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / τ - ξ_t * τ : ℝ) : ℂ)) := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      by_cases hτ : τ ∈ Set.Icc (3 / 4 : ℝ) 5
      · rw [Set.indicator_of_mem hτ]
      · dsimp only; rw [Set.indicator_of_notMem hτ, hΨ_supp τ hτ, zero_mul, zero_mul]
    rw [hlhs_Icc, setIntegral_congr_fun measurableSet_Icc hpt_τ]
    let G (p : ℝ × ℝ) : ℂ := A₁ p.2 *
      (Ψ p.1 * Complex.exp (2 * ↑Real.pi * Complex.I * (((Φ_rec - ξ₁ * p.2) / p.1 - ξ_t * p.1 : ℝ) : ℂ)))
    have hG_cont : ContinuousOn G (Set.Icc (3 / 4 : ℝ) 5 ×ˢ Set.Icc (M / 2) (2 * M)) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => A₁ p.2) (Set.Icc (3 / 4 : ℝ) 5 ×ˢ Set.Icc (M / 2) (2 * M)) :=
        hA₁_c.comp_continuousOn continuousOn_snd
      have h2 : ContinuousOn (fun p : ℝ × ℝ => Ψ p.1) (Set.Icc (3 / 4 : ℝ) 5 ×ˢ Set.Icc (M / 2) (2 * M)) :=
        hΨ_sm.continuous.comp_continuousOn continuousOn_fst
      have h3 : ContinuousOn (fun p : ℝ × ℝ => Complex.exp (2 * ↑Real.pi * Complex.I *
            (((Φ_rec - ξ₁ * p.2) / p.1 - ξ_t * p.1 : ℝ) : ℂ)))
          (Set.Icc (3 / 4 : ℝ) 5 ×ˢ Set.Icc (M / 2) (2 * M)) :=
        Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn
            (((continuousOn_const.sub (continuousOn_const.mul continuousOn_snd)).div
              continuousOn_fst fun p hp => by linarith [hp.1.1]).sub (continuousOn_const.mul continuousOn_fst))))
      exact h1.mul (h2.mul h3)
    have hG_int : Integrable G
        ((volume.restrict (Set.Icc (3 / 4 : ℝ) 5)).prod (volume.restrict (Set.Icc (M / 2) (2 * M)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hG_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [MeasureTheory.integral_integral_swap hG_int]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    rw [integral_const_mul]
    refine congrArg (A₁ x * ·) ?_
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    by_cases hτ : τ ∈ Set.Icc (3 / 4 : ℝ) 5
    · rw [Set.indicator_of_mem hτ]
    · dsimp only; rw [Set.indicator_of_notMem hτ, hΨ_supp τ hτ, zero_mul]
  rw [hFubini]
  refine (norm_setIntegral_le_of_norm_le_const (C := K_A * (CK * K_Ψ * |ξ_t| ^ (-(K : ℤ))))
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) fun x hx => ?_).trans ?_
  · rw [norm_mul]
    have h1 := hA₁_bd x
    have hns_x : 4 * |Φ_rec - ξ₁ * x| ≤ |ξ_t| := by
      have htri : |Φ_rec - ξ₁ * x| ≤ |Φ_rec| + |ξ₁ * x| := abs_sub _ _
      have hax : |ξ₁ * x| ≤ 2 * M * |ξ₁| := by
        have hxpos : 0 < x := by linarith [hx.1]
        rw [abs_mul, abs_of_pos hxpos]
        have : x ≤ 2 * M := hx.2
        nlinarith [abs_nonneg ξ₁]
      linarith
    have h2 := hCK hKΨ hns_x hξ1 hΨ_sm hΨ_supp hΨ_bd
    exact mul_le_mul h1 h2 (norm_nonneg _) hKA
  · rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    calc (K_A * (CK * K_Ψ * |ξ_t| ^ (-(K : ℤ)))) * (2 * M - M / 2)
        ≤ (K_A * (CK * K_Ψ * |ξ_t| ^ (-(K : ℤ)))) * (2 * M) := by gcongr; linarith
      _ = 2 * CK * K_Ψ * K_A * M * |ξ_t| ^ (-(K : ℤ)) := by ring

/-! ### 5. Smooth `C^4` and `C^K` derivative bounds for `A₁`, `W`/`Φ` Mellin-Taylor bumps, and `prodPsi` -/

private theorem iteratedDeriv_conj_eq (f : ℝ → ℂ) :
    ∀ n : ℕ, ContDiff ℝ n f → ∀ x : ℝ,
      iteratedDeriv n (fun t => conj (f t)) x = conj (iteratedDeriv n f x) := by
  intro n
  induction n with
  | zero => intro _ x; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro hf x
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfn : iteratedDeriv k (fun t => conj (f t)) = fun t => conj (iteratedDeriv k f t) :=
      funext (ih (hf.of_le (by exact_mod_cast Nat.le_succ k)))
    rw [hfn]
    have hd : HasDerivAt (iteratedDeriv k f) (deriv (iteratedDeriv k f) x) x :=
      (hf.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k) x).hasDerivAt
    have hcomp := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hd.hasFDerivAt).hasDerivAt
    simpa [Function.comp_def] using hcomp.deriv

private theorem iteratedDeriv_comp_const_mul_open {U : Set ℝ} (hU : IsOpen U) (c : ℝ) (f : ℝ → ℂ) :
    ∀ n : ℕ, (∀ m < n, ∀ y ∈ U, DifferentiableAt ℝ (iteratedDeriv m f) y) → ∀ x : ℝ, c * x ∈ U →
      iteratedDeriv n (fun t => f (c * t)) x = (c : ℂ) ^ n * iteratedDeriv n f (c * x) := by
  intro n
  induction n with
  | zero => intro _ x _; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro hf x hcx
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hopen_pre : IsOpen {t : ℝ | c * t ∈ U} :=
      hU.preimage (continuous_const.mul continuous_id)
    have hev : iteratedDeriv k (fun t => f (c * t)) =ᶠ[𝓝 x]
        fun t => (c : ℂ) ^ k * iteratedDeriv k f (c * t) := by
      filter_upwards [hopen_pre.mem_nhds hcx] with t ht
      exact ih (fun m hm y hy => hf m (Nat.lt_succ_of_lt hm) y hy) t ht
    rw [hev.deriv_eq]
    have hd : HasDerivAt (iteratedDeriv k f) (deriv (iteratedDeriv k f) (c * x)) (c * x) :=
      (hf k (Nat.lt_succ_self k) (c * x) hcx).hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ => c * t) c x := by simpa using (hasDerivAt_id x).const_mul c
    have hcomp : HasDerivAt (fun t : ℝ => iteratedDeriv k f (c * t))
        (c • deriv (iteratedDeriv k f) (c * x)) x := by
      simpa [Function.comp_def] using hd.scomp x hlin
    have hmul := (hasDerivAt_const x ((c : ℂ) ^ k)).mul hcomp
    simp only [zero_mul, zero_add] at hmul
    have hmul' : HasDerivAt (fun t : ℝ => (c : ℂ) ^ k * iteratedDeriv k f (c * t))
        ((c : ℂ) ^ k * (c • deriv (iteratedDeriv k f) (c * x))) x :=
      hmul.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    rw [hmul'.deriv, Complex.real_smul, pow_succ]
    ring

private theorem iteratedDeriv_cexp_log :
    ∀ (m : ℕ) (α : ℂ) (v : ℝ), 0 < v →
      iteratedDeriv m (fun s : ℝ => Complex.exp (α * (Real.log s : ℂ))) v =
        (∏ r ∈ Finset.range m, (α - (r : ℂ))) * ((v : ℂ) ^ m)⁻¹ *
          Complex.exp (α * (Real.log v : ℂ)) := by
  intro m α
  induction m with
  | zero => intro v _; simp [iteratedDeriv_zero]
  | succ n ih =>
    intro v hv
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (fun s : ℝ => Complex.exp (α * (Real.log s : ℂ))) =ᶠ[𝓝 v]
        fun s => (∏ r ∈ Finset.range n, (α - (r : ℂ))) * ((s : ℂ) ^ n)⁻¹ *
          Complex.exp (α * (Real.log s : ℂ)) := by
      filter_upwards [Ioi_mem_nhds hv] with s hs; exact ih s hs
    rw [hev.deriv_eq]
    have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    have h1 : HasDerivAt (fun s : ℝ => ((s : ℂ) ^ n)⁻¹) (-(n : ℂ) * ((v : ℂ) ^ (n + 1))⁻¹) v := by
      have hp : HasDerivAt (fun s : ℝ => (s : ℂ) ^ n) ((n : ℂ) * (v : ℂ) ^ (n - 1)) v := by
        have h' := ((hasDerivAt_id v).pow n).ofReal_comp
        simpa [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast] using h'
      have hinv := hp.inv (pow_ne_zero n hvC)
      convert hinv using 1
      cases n with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel]
        field_simp [hvC, pow_ne_zero (k + 1) hvC]; ring
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp (α * (Real.log s : ℂ)))
        (α * (v : ℂ)⁻¹ * Complex.exp (α * (Real.log v : ℂ))) v := by
      have hlog : HasDerivAt (fun s : ℝ => (Real.log s : ℂ)) ((v⁻¹ : ℝ) : ℂ) v :=
        (Real.hasDerivAt_log hv.ne').ofReal_comp
      have harg : HasDerivAt (fun s : ℝ => α * (Real.log s : ℂ)) (α * (v : ℂ)⁻¹) v := by
        have hm := (hasDerivAt_const v α).mul hlog
        simp only [zero_mul, zero_add, Complex.ofReal_inv] at hm
        exact hm.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      simpa [mul_comm] using harg.cexp
    have h3 : HasDerivAt
        (fun s : ℝ => (∏ r ∈ Finset.range n, (α - (r : ℂ))) * ((s : ℂ) ^ n)⁻¹ *
          Complex.exp (α * (Real.log s : ℂ)))
        ((∏ r ∈ Finset.range n, (α - (r : ℂ))) *
          (-(n : ℂ) * ((v : ℂ) ^ (n + 1))⁻¹ * Complex.exp (α * (Real.log v : ℂ)) +
            ((v : ℂ) ^ n)⁻¹ * (α * (v : ℂ)⁻¹ * Complex.exp (α * (Real.log v : ℂ))))) v := by
      have hm := (hasDerivAt_const v (∏ r ∈ Finset.range n, (α - (r : ℂ)))).mul (h1.mul h2)
      simp only [zero_mul, zero_add] at hm
      exact hm.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [Pi.mul_def, mul_assoc])
    rw [h3.deriv, Finset.prod_range_succ, pow_succ]
    field_simp [hvC, pow_ne_zero n hvC]; ring

/-- Uniform `C^4` derivative bound for `A₁(x) = conj(W x) * profile 0 d (u * (f₁/F) * (x/M)) * exp(2πi β₁ x)`. -/
theorem deriv_A1_c4_bound :
    ∃ C_A1 : ℝ, 0 < C_A1 ∧
      ∀ {W : ℝ → ℂ} {M KW d u s₁ β₁ : ℝ},
        0 < M → 0 ≤ KW → 0 < d →
        d / 4 * Real.exp (-8) ≤ u → u ≤ 4 * d * Real.exp 8 →
        1 / 2 ≤ s₁ → s₁ ≤ 2 → |β₁| * M ≤ 12 * Real.exp 8 →
        ContDiff ℝ 4 W → (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ KW * M ^ (-(k : ℤ))) →
        let A₁ : ℝ → ℂ := fun x =>
          conj (W x) * R15Spec.profile 0 d (u * s₁ * (x / M)) *
            Complex.exp (2 * ↑Real.pi * Complex.I * ((β₁ * x : ℝ) : ℂ))
        ContDiff ℝ 4 A₁ ∧ (∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ x = 0) ∧
          (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k A₁ x‖ ≤ C_A1 * KW * M ^ (-(k : ℤ))) := by
  -- Precompute `C^4` bounds of `v ↦ R15Spec.profile 0 1 v` on `[e⁻¹⁰, e¹⁰]`, which scales as `c^k` under `x ↦ c * x`!
  have hprof_bd : ∃ B_p : ℝ, 0 < B_p ∧ ∀ k ≤ 4, ∀ v : ℝ,
      ‖iteratedDeriv k (R15Spec.profile 0 1) v‖ ≤ B_p := by
    have hsm : ContDiff ℝ ∞ (R15Spec.profile 0 1) := R15Spec.profile_smooth 0 zero_lt_one
    have hper (k : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ v : ℝ, ‖iteratedDeriv k (R15Spec.profile 0 1) v‖ ≤ B := by
      have hc := hsm.continuous_iteratedDeriv k (by simp)
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc (1 * Real.exp (-8)) (1 * Real.exp 8)) hc.continuousOn
      refine ⟨max 1 B, by positivity, fun v => ?_⟩
      by_cases hv : v ∈ Set.Icc (1 * Real.exp (-8)) (1 * Real.exp 8)
      · exact (hB v hv).trans (le_max_right _ _)
      · have hev : R15Spec.profile 0 1 =ᶠ[𝓝 v] 0 := by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hv] with y hy
          exact R15Spec.profile_support 0 zero_lt_one y hy
        rw [hev.iteratedDeriv_eq]; simp
    choose Bk hBk_pos hBk using hper
    refine ⟨∑ k ∈ Finset.range 5, Bk k, Finset.sum_pos (fun k _ => hBk_pos k) ⟨0, Finset.mem_range.mpr (by omega)⟩,
      fun k hk v => (hBk k v).trans (Finset.single_le_sum (fun j _ => (hBk_pos j).le)
        (Finset.mem_range.mpr (by omega)))⟩
  obtain ⟨Bp, hBp_pos, hBp⟩ := hprof_bd
  set C_sc : ℝ := (8 * Real.exp 8) ^ 4 * Bp
  set C_ex : ℝ := (2 * Real.pi * (12 * Real.exp 8) + 1) ^ 4
  refine ⟨256 * C_sc * C_ex, by unfold C_sc C_ex; positivity,
    fun {W M KW d u s₁ β₁} hM hKW hd hu_lo hu_hi hs₁_lo hs₁_hi hβ₁ hW_sm hW_supp hW_bd => ?_⟩
  intro A₁
  have hprof_eq (x : ℝ) : R15Spec.profile 0 d (u * s₁ * (x / M)) = R15Spec.profile 0 1 ((u * s₁ / (d * M)) * x) := by
    unfold R15Spec.profile
    have h1 : (0 < u * s₁ * (x / M)) ↔ (0 < (u * s₁ / (d * M)) * x) := by
      have hpos1 : 0 < u * s₁ / M := by have : 0 < u := lt_of_lt_of_le (by positivity) hu_lo; positivity
      have hpos2 : 0 < u * s₁ / (d * M) := by have : 0 < u := lt_of_lt_of_le (by positivity) hu_lo; positivity
      have heq1 : u * s₁ * (x / M) = (u * s₁ / M) * x := by ring
      rw [heq1, mul_pos_iff_of_pos_left hpos1, mul_pos_iff_of_pos_left hpos2]
    by_cases h1' : 0 < u * s₁ * (x / M)
    · have h2' : 0 < (u * s₁ / (d * M)) * x := h1.mp h1'
      rw [ite_eq_left h1', ite_eq_left h2']
      have harg : u * s₁ * (x / M) / d = (u * s₁ / (d * M)) * x / 1 := by field_simp [hd.ne', hM.ne']
      rw [harg]
    · have h2' : ¬ (0 < (u * s₁ / (d * M)) * x) := mt h1.mpr h1'
      rw [ite_eq_right h1', ite_eq_right h2']
  have hconj_sm : ContDiff ℝ 4 (fun x => conj (W x)) :=
    Complex.conjCLE.contDiff.comp hW_sm
  have hprof_sm : ContDiff ℝ 4 (fun x => R15Spec.profile 0 d (u * s₁ * (x / M))) := by
    have heq : (fun x => R15Spec.profile 0 d (u * s₁ * (x / M))) =
        fun x => R15Spec.profile 0 1 ((u * s₁ / (d * M)) * x) := funext hprof_eq
    rw [heq]
    exact ((R15Spec.profile_smooth 0 zero_lt_one).of_le (by simp)).comp (contDiff_const.mul contDiff_id)
  have hexp_sm : ContDiff ℝ 4 (fun x : ℝ => Complex.exp (2 * ↑Real.pi * Complex.I * ((β₁ * x : ℝ) : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)))
  refine ⟨(hconj_sm.mul hprof_sm).mul hexp_sm, fun x hx => by unfold A₁; rw [hW_supp x hx, map_zero, zero_mul, zero_mul],
    fun k hk x => ?_⟩
  have hconj_bd (j : ℕ) (hj : j ≤ 4) (y : ℝ) : ‖iteratedDeriv j (fun t => conj (W t)) y‖ ≤ KW * M ^ (-(j : ℤ)) := by
    rw [iteratedDeriv_conj_eq W j (hW_sm.of_le (by exact_mod_cast hj)) y, Complex.norm_conj]
    exact hW_bd j hj y
  have hprof_d (j : ℕ) (hj : j ≤ 4) (y : ℝ) :
      ‖iteratedDeriv j (fun t => R15Spec.profile 0 d (u * s₁ * (t / M))) y‖ ≤ C_sc * M ^ (-(j : ℤ)) := by
    have heq : (fun t => R15Spec.profile 0 d (u * s₁ * (t / M))) =
        fun t => R15Spec.profile 0 1 ((u * s₁ / (d * M)) * t) := funext hprof_eq
    rw [heq, iteratedDeriv_comp_const_mul_open isOpen_univ (u * s₁ / (d * M)) (R15Spec.profile 0 1) j
      (fun r _ z _ => (R15Spec.profile_smooth 0 zero_lt_one).differentiable_iteratedDeriv r
        (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top r)) z) y trivial]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by
      have : 0 < u := lt_of_lt_of_le (by positivity) hu_lo; positivity)]
    have hsc_le : u * s₁ / (d * M) ≤ (8 * Real.exp 8) * M⁻¹ := by
      have h1 : u * s₁ ≤ (4 * d * Real.exp 8) * 2 := mul_le_mul hu_hi hs₁_hi (by linarith) (by positivity)
      have h2 : u * s₁ / (d * M) ≤ (8 * d * Real.exp 8) / (d * M) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h3 : (8 * d * Real.exp 8) / (d * M) = (8 * Real.exp 8) * M⁻¹ := by field_simp [hd.ne', hM.ne']
      linarith
    have hpow : (u * s₁ / (d * M)) ^ j ≤ (8 * Real.exp 8) ^ 4 * M ^ (-(j : ℤ)) := by
      have h1 : (u * s₁ / (d * M)) ^ j ≤ ((8 * Real.exp 8) * M⁻¹) ^ j :=
        pow_le_pow_left₀ (by have : 0 < u := lt_of_lt_of_le (by positivity) hu_lo; positivity) hsc_le j
      rw [mul_pow (8 * Real.exp 8) M⁻¹ j, inv_pow, ← zpow_natCast M j, ← zpow_neg M (j : ℤ)] at h1
      have h2 : (8 * Real.exp 8) ^ j ≤ (8 * Real.exp 8) ^ 4 :=
        pow_le_pow_right₀ (by have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 8); linarith) hj
      calc (u * s₁ / (d * M)) ^ j ≤ (8 * Real.exp 8) ^ j * M ^ (-(j : ℤ)) := h1
        _ ≤ (8 * Real.exp 8) ^ 4 * M ^ (-(j : ℤ)) := by gcongr
    have hbp := hBp j hj ((u * s₁ / (d * M)) * y)
    unfold C_sc
    calc (u * s₁ / (d * M)) ^ j * ‖iteratedDeriv j (R15Spec.profile 0 1) ((u * s₁ / (d * M)) * y)‖
        ≤ ((8 * Real.exp 8) ^ 4 * M ^ (-(j : ℤ))) * Bp := mul_le_mul hpow hbp (norm_nonneg _) (by positivity)
      _ = (8 * Real.exp 8) ^ 4 * Bp * M ^ (-(j : ℤ)) := by ring
  have hexp_d (j : ℕ) (hj : j ≤ 4) (y : ℝ) :
      ‖iteratedDeriv j (fun t : ℝ => Complex.exp (2 * ↑Real.pi * Complex.I * ((β₁ * t : ℝ) : ℂ))) y‖ ≤
        C_ex * M ^ (-(j : ℤ)) := by
    have hformula : ∀ m : ℕ, ∀ t : ℝ,
        iteratedDeriv m (fun s : ℝ => Complex.exp (2 * ↑Real.pi * Complex.I * ((β₁ * s : ℝ) : ℂ))) t =
          (2 * ↑Real.pi * Complex.I * (β₁ : ℂ)) ^ m *
            Complex.exp (2 * ↑Real.pi * Complex.I * ((β₁ * t : ℝ) : ℂ)) := by
      intro m
      induction m with
      | zero => intro t; simp [iteratedDeriv_zero]
      | succ n ih =>
        intro t
        rw [iteratedDeriv_succ, show iteratedDeriv n _ = _ from funext ih]
        have harg : HasDerivAt (fun s : ℝ => 2 * ↑Real.pi * Complex.I * ((β₁ * s : ℝ) : ℂ))
            (2 * ↑Real.pi * Complex.I * (β₁ : ℂ)) t := by
          have hlin : HasDerivAt (fun s : ℝ => β₁ * s) β₁ t := by simpa using (hasDerivAt_id t).const_mul β₁
          have hm := (hasDerivAt_const t (2 * ↑Real.pi * Complex.I)).mul hlin.ofReal_comp
          simp only [zero_mul, zero_add] at hm
          exact hm.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        have h2 : HasDerivAt
            (fun s : ℝ => (2 * ↑Real.pi * Complex.I * (β₁ : ℂ)) ^ n *
              Complex.exp (2 * ↑Real.pi * Complex.I * ((β₁ * s : ℝ) : ℂ)))
            ((2 * ↑Real.pi * Complex.I * (β₁ : ℂ)) ^ n *
              (Complex.exp (2 * ↑Real.pi * Complex.I * ((β₁ * t : ℝ) : ℂ)) * (2 * ↑Real.pi * Complex.I * (β₁ : ℂ)))) t := by
          have hm := (hasDerivAt_const t ((2 * ↑Real.pi * Complex.I * (β₁ : ℂ)) ^ n)).mul harg.cexp
          simp only [zero_mul, zero_add] at hm
          exact hm.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        rw [h2.deriv, pow_succ]; ring
    rw [hformula j y, norm_mul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hexp1 : ‖Complex.exp (2 * ↑Real.pi * Complex.I * ((β₁ * y : ℝ) : ℂ))‖ = 1 := by
      have hre : (2 * ↑Real.pi * Complex.I * ((β₁ * y : ℝ) : ℂ)).re = 0 := by simp [Complex.mul_re]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    rw [hexp1, mul_one]
    have hβ_le : 2 * Real.pi * |β₁| ≤ (2 * Real.pi * (12 * Real.exp 8) + 1) * M⁻¹ := by
      have h1 : |β₁| ≤ 12 * Real.exp 8 * M⁻¹ := (le_mul_inv_iff₀ hM).mpr hβ₁
      have h2 : 2 * Real.pi * |β₁| ≤ 2 * Real.pi * (12 * Real.exp 8) * M⁻¹ := by nlinarith [Real.pi_pos]
      have h3 : 0 ≤ M⁻¹ := inv_nonneg.mpr hM.le
      nlinarith
    have hpow : (2 * Real.pi * |β₁|) ^ j ≤ ((2 * Real.pi * (12 * Real.exp 8) + 1) * M⁻¹) ^ j :=
      pow_le_pow_left₀ (by positivity) hβ_le j
    rw [mul_pow (2 * Real.pi * (12 * Real.exp 8) + 1) M⁻¹ j, inv_pow, ← zpow_natCast M j, ← zpow_neg M (j : ℤ)] at hpow
    have hge1 : (1 : ℝ) ≤ 2 * Real.pi * (12 * Real.exp 8) + 1 := by
      have : 0 ≤ 2 * Real.pi * (12 * Real.exp 8) := by positivity
      linarith
    have hpow4 : (2 * Real.pi * (12 * Real.exp 8) + 1) ^ j ≤ C_ex := by
      unfold C_ex; exact pow_le_pow_right₀ hge1 hj
    calc (2 * Real.pi * |β₁|) ^ j ≤ (2 * Real.pi * (12 * Real.exp 8) + 1) ^ j * M ^ (-(j : ℤ)) := hpow
      _ ≤ C_ex * M ^ (-(j : ℤ)) := by gcongr
  -- Apply Leibniz rule twice: first to `g := conj W * prof`, then to `A₁ = g * exp`!
  have hg_d (j : ℕ) (hj : j ≤ 4) (y : ℝ) :
      ‖iteratedDeriv j (fun t => conj (W t) * R15Spec.profile 0 d (u * s₁ * (t / M))) y‖ ≤
        16 * C_sc * KW * M ^ (-(j : ℤ)) := by
    change ‖iteratedDeriv j ((fun t => conj (W t)) * fun t => R15Spec.profile 0 d (u * s₁ * (t / M))) y‖ ≤ _
    rw [iteratedDeriv_mul (hconj_sm.of_le (by exact_mod_cast hj)).contDiffAt
      (hprof_sm.of_le (by exact_mod_cast hj)).contDiffAt]
    refine (norm_sum_le _ _).trans ?_
    have hper (m : ℕ) (hm : m ∈ Finset.range (j + 1)) :
        ‖(j.choose m : ℂ) * iteratedDeriv m (fun t => conj (W t)) y *
            iteratedDeriv (j - m) (fun t => R15Spec.profile 0 d (u * s₁ * (t / M))) y‖ ≤
          (j.choose m : ℝ) * (C_sc * KW * M ^ (-(j : ℤ))) := by
      have hm_le : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have h1 := hconj_bd m (by omega) y
      have h2 := hprof_d (j - m) (by omega) y
      have hpow : M ^ (-(m : ℤ)) * M ^ (-((j - m : ℕ) : ℤ)) = M ^ (-(j : ℤ)) := by
        rw [← zpow_add₀ hM.ne']; congr 1; omega
      calc (j.choose m : ℝ) * ‖iteratedDeriv m (fun t => conj (W t)) y‖ *
            ‖iteratedDeriv (j - m) (fun t => R15Spec.profile 0 d (u * s₁ * (t / M))) y‖
          ≤ (j.choose m : ℝ) * (KW * M ^ (-(m : ℤ))) * (C_sc * M ^ (-((j - m : ℕ) : ℤ))) := by gcongr
        _ = (j.choose m : ℝ) * (C_sc * KW * (M ^ (-(m : ℤ)) * M ^ (-((j - m : ℕ) : ℤ)))) := by ring
        _ = (j.choose m : ℝ) * (C_sc * KW * M ^ (-(j : ℤ))) := by rw [hpow]
    refine (Finset.sum_le_sum hper).trans ?_
    rw [← Finset.sum_mul]
    have hch : (∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ)) = 2 ^ j := by exact_mod_cast Nat.sum_range_choose j
    rw [hch]
    have h2j : (2 : ℝ) ^ j ≤ 16 := by
      calc (2 : ℝ) ^ j ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hj
        _ = 16 := by norm_num
    have hnn : 0 ≤ C_sc * KW * M ^ (-(j : ℤ)) := by unfold C_sc; positivity
    nlinarith
  change ‖iteratedDeriv k ((fun t => conj (W t) * R15Spec.profile 0 d (u * s₁ * (t / M))) *
      fun t => Complex.exp (2 * ↑Real.pi * Complex.I * ((β₁ * t : ℝ) : ℂ))) x‖ ≤ _
  rw [iteratedDeriv_mul ((hconj_sm.mul hprof_sm).of_le (by exact_mod_cast hk)).contDiffAt
    (hexp_sm.of_le (by exact_mod_cast hk)).contDiffAt]
  refine (norm_sum_le _ _).trans ?_
  have hper (m : ℕ) (hm : m ∈ Finset.range (k + 1)) :
      ‖(k.choose m : ℂ) * iteratedDeriv m (fun t => conj (W t) * R15Spec.profile 0 d (u * s₁ * (t / M))) x *
          iteratedDeriv (k - m) (fun t : ℝ => Complex.exp (2 * ↑Real.pi * Complex.I * ((β₁ * t : ℝ) : ℂ))) x‖ ≤
        (k.choose m : ℝ) * (16 * C_sc * C_ex * KW * M ^ (-(k : ℤ))) := by
    have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have h1 := hg_d m (by omega) x
    have h2 := hexp_d (k - m) (by omega) x
    have hpow : M ^ (-(m : ℤ)) * M ^ (-((k - m : ℕ) : ℤ)) = M ^ (-(k : ℤ)) := by
      rw [← zpow_add₀ hM.ne']; congr 1; omega
    calc (k.choose m : ℝ) * ‖iteratedDeriv m _ x‖ * ‖iteratedDeriv (k - m) _ x‖
        ≤ (k.choose m : ℝ) * (16 * C_sc * KW * M ^ (-(m : ℤ))) * (C_ex * M ^ (-((k - m : ℕ) : ℤ))) := by gcongr
      _ = (k.choose m : ℝ) * (16 * C_sc * C_ex * KW * (M ^ (-(m : ℤ)) * M ^ (-((k - m : ℕ) : ℤ)))) := by ring
      _ = (k.choose m : ℝ) * (16 * C_sc * C_ex * KW * M ^ (-(k : ℤ))) := by rw [hpow]
  refine (Finset.sum_le_sum hper).trans ?_
  rw [← Finset.sum_mul]
  have hch : (∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ)) = 2 ^ k := by exact_mod_cast Nat.sum_range_choose k
  rw [hch]
  have h2k : (2 : ℝ) ^ k ≤ 16 := by
    calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hk
      _ = 16 := by norm_num
  have hnn : 0 ≤ C_sc * C_ex * KW * M ^ (-(k : ℤ)) := by unfold C_sc C_ex; positivity
  nlinarith

/-- Unified `C^4` derivative bound for Mellin-Taylor weighted bumps `x ↦ W(h * x) * (h * x / L)^{2πi t_M} * (h * x / (2 L))^j`. -/
theorem deriv_mellin_taylor_c4 :
    ∃ C_mt : ℝ, 0 < C_mt ∧
      ∀ {W : ℝ → ℂ} {L K h t_M : ℝ} (j : ℕ),
        0 < L → 0 ≤ K → 0 < h →
        ContDiff ℝ 4 W → (∀ x ∉ Set.Icc (L / 2) (2 * L), W x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ K * L ^ (-(k : ℤ))) →
        let f : ℝ → ℂ := fun x =>
          if 0 < x then
            W (h * x) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log (h * x / L) : ℂ)) *
              (((h * x / (2 * L) : ℝ) : ℂ) ^ j)
          else 0
        ContDiff ℝ 4 f ∧ (∀ x ∉ Set.Icc (L / (2 * h)) (2 * L / h), f x = 0) ∧
          (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k f x‖ ≤ C_mt * K * (1 + |t_M|) ^ 4 * ((j + 1 : ℕ) : ℝ) ^ 4 * (L / h) ^ (-(k : ℤ))) := by
  refine ⟨10000000, by norm_num, fun {W L K h t_M} j hL hK hh hW_sm hW_supp hW_bd => ?_⟩
  intro f
  let α : ℂ := 2 * ↑Real.pi * Complex.I * (t_M : ℂ) + (j : ℂ)
  let c : ℝ := h / L
  have hc_pos : 0 < c := div_pos hh hL
  have hsupp : ∀ x ∉ Set.Icc (L / (2 * h)) (2 * L / h), f x = 0 := by
    intro x hx
    unfold f
    split_ifs with hx0
    · have hnot : h * x ∉ Set.Icc (L / 2) (2 * L) := fun hm => hx
        ⟨(div_le_iff₀ (by positivity)).mpr (by linarith [hm.1]),
         (le_div_iff₀ hh).mpr (by linarith [hm.2])⟩
      rw [hW_supp _ hnot, zero_mul, zero_mul]
    · rfl
  have hf_eq_on (x : ℝ) (hx : 0 < x) :
      f x = W (h * x) * (((2 : ℝ)⁻¹ : ℂ) ^ j * Complex.exp (α * (Real.log (c * x) : ℂ))) := by
    unfold f; rw [ite_eq_left hx]
    have hcx_pos : 0 < c * x := mul_pos hc_pos hx
    have hcx_eq : c * x = h * x / L := by unfold c; ring
    have hpow_eq : (((h * x / (2 * L) : ℝ) : ℂ) ^ j) =
        (((2 : ℝ)⁻¹ : ℂ) ^ j) * Complex.exp ((j : ℂ) * (Real.log (c * x) : ℂ)) := by
      have h1 : (h * x / (2 * L) : ℝ) = 2⁻¹ * (c * x) := by unfold c; ring
      rw [h1, Complex.ofReal_mul, mul_pow]
      refine congrArg₂ (· * ·) (by simp [Complex.ofReal_inv]) ?_
      rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
        mul_comm (j : ℝ) (Real.log (c * x)), Real.exp_mul, Real.exp_log hcx_pos, Real.rpow_natCast]
    rw [hpow_eq, ← hcx_eq]
    have hexp :
        Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log (c * x) : ℂ)) *
          Complex.exp ((j : ℂ) * (Real.log (c * x) : ℂ)) =
        Complex.exp (α * (Real.log (c * x) : ℂ)) := by
      rw [← Complex.exp_add]; unfold α; congr 1; ring
    calc W (h * x) * Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log (c * x) : ℂ)) *
          (((2 : ℝ)⁻¹ : ℂ) ^ j * Complex.exp ((j : ℂ) * (Real.log (c * x) : ℂ)))
        = W (h * x) * (((2 : ℝ)⁻¹ : ℂ) ^ j *
            (Complex.exp (2 * ↑Real.pi * Complex.I * (t_M : ℂ) * (Real.log (c * x) : ℂ)) *
              Complex.exp ((j : ℂ) * (Real.log (c * x) : ℂ)))) := by ring
      _ = W (h * x) * (((2 : ℝ)⁻¹ : ℂ) ^ j * Complex.exp (α * (Real.log (c * x) : ℂ))) := by rw [hexp]
  have hf_sm : ContDiff ℝ 4 f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : 0 < x
    · have hev : f =ᶠ[𝓝 x] fun s => W (h * s) * (((2 : ℝ)⁻¹ : ℂ) ^ j * Complex.exp (α * (Real.log (c * s) : ℂ))) := by
        filter_upwards [Ioi_mem_nhds hx] with s hs; exact hf_eq_on s hs
      have h1 : ContDiffAt ℝ 4 (fun s : ℝ => W (h * s)) x :=
        hW_sm.contDiffAt.comp x (contDiffAt_const.mul contDiffAt_id)
      have h2 : ContDiffAt ℝ 4 (fun s : ℝ => Complex.exp (α * (Real.log (c * s) : ℂ))) x :=
        Complex.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul
          (Complex.ofRealCLM.contDiff.contDiffAt.comp x
            ((Real.contDiffAt_log.mpr (mul_pos hc_pos hx).ne').comp x (contDiffAt_const.mul contDiffAt_id))))
      exact (h1.mul (contDiffAt_const.mul h2)).congr_of_eventuallyEq hev
    · have hnot : x ∉ Set.Icc (L / (2 * h)) (2 * L / h) := fun hm => hx (lt_of_lt_of_le (by positivity) hm.1)
      have hev : f =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot] with s hs; exact hsupp s hs
      exact contDiffAt_const.congr_of_eventuallyEq hev
  refine ⟨hf_sm, hsupp, fun k hk x => ?_⟩
  by_cases hx : x ∈ Set.Icc (L / (2 * h)) (2 * L / h)
  · have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    have hcx_lo : 1 / 2 ≤ c * x := by unfold c; have := (div_le_iff₀ (by positivity)).mp hx.1; rw [div_mul_eq_mul_div, le_div_iff₀ hL]; linarith
    have hcx_hi : c * x ≤ 2 := by unfold c; have := (le_div_iff₀ hh).mp hx.2; rw [div_mul_eq_mul_div, div_le_iff₀ hL]; linarith
    have hev : f =ᶠ[𝓝 x] fun s => W (h * s) * (((2 : ℝ)⁻¹ : ℂ) ^ j * Complex.exp (α * (Real.log (c * s) : ℂ))) := by
      filter_upwards [Ioi_mem_nhds hx_pos] with s hs; exact hf_eq_on s hs
    rw [hev.iteratedDeriv_eq]
    have h1_at : ContDiffAt ℝ k (fun s : ℝ => W (h * s)) x :=
      (hW_sm.of_le (by exact_mod_cast hk)).contDiffAt.comp x (contDiffAt_const.mul contDiffAt_id)
    have h2_at : ContDiffAt ℝ k (fun s : ℝ => ((2 : ℝ)⁻¹ : ℂ) ^ j * Complex.exp (α * (Real.log (c * s) : ℂ))) x :=
      contDiffAt_const.mul (Complex.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp x
          ((Real.contDiffAt_log.mpr (mul_pos hc_pos hx_pos).ne').comp x (contDiffAt_const.mul contDiffAt_id)))))
    change ‖iteratedDeriv k ((fun s => W (h * s)) *
      fun s => ((2 : ℝ)⁻¹ : ℂ) ^ j * Complex.exp (α * (Real.log (c * s) : ℂ))) x‖ ≤ _
    rw [iteratedDeriv_mul h1_at h2_at]
    refine (norm_sum_le _ _).trans ?_
    have hper (m : ℕ) (hm : m ∈ Finset.range (k + 1)) :
        ‖(k.choose m : ℂ) * iteratedDeriv m (fun s => W (h * s)) x *
            iteratedDeriv (k - m) (fun s => ((2 : ℝ)⁻¹ : ℂ) ^ j * Complex.exp (α * (Real.log (c * s) : ℂ))) x‖ ≤
          (k.choose m : ℝ) * (400000 * K * (1 + |t_M|) ^ 4 * ((j + 1 : ℕ) : ℝ) ^ 4 * (L / h) ^ (-(k : ℤ))) := by
      have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      -- Bound `iteratedDeriv m (W ∘ (h * ·)) x`.
      have hW_m : ‖iteratedDeriv m (fun s => W (h * s)) x‖ ≤ K * (L / h) ^ (-(m : ℤ)) := by
        rw [iteratedDeriv_comp_const_mul_open isOpen_univ h W m
          (fun r hr y _ => hW_sm.differentiable_iteratedDeriv r (by exact_mod_cast (by omega : r < 4)) y) x trivial,
          norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.le]
        refine (mul_le_mul_of_nonneg_left (hW_bd m (by omega) (h * x)) (pow_nonneg hh.le m)).trans_eq ?_
        rw [div_zpow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_inv_eq_mul]; ring
      -- Bound `iteratedDeriv n (2^{-j} * exp(α * log(c * ·))) x` (`n = k - m ≤ 4`).
      let n := k - m
      have hn_le : n ≤ 4 := by omega
      have hcexp_diff (r : ℕ) (y : ℝ) (hy : y ∈ Set.Ioi (0 : ℝ)) :
          DifferentiableAt ℝ (iteratedDeriv r (fun v => Complex.exp (α * (Real.log v : ℂ)))) y := by
        have hy_pos : 0 < y := Set.mem_Ioi.mp hy
        have hev_r : iteratedDeriv r (fun v => Complex.exp (α * (Real.log v : ℂ))) =ᶠ[𝓝 y]
            fun s => (∏ i ∈ Finset.range r, (α - (i : ℂ))) * ((s : ℂ) ^ r)⁻¹ *
              Complex.exp (α * (Real.log s : ℂ)) := by
          filter_upwards [Ioi_mem_nhds hy_pos] with s hs; exact iteratedDeriv_cexp_log r α s (Set.mem_Ioi.mp hs)
        have hd_pow : DifferentiableAt ℝ (fun s : ℝ => ((s : ℂ) ^ r)⁻¹) y :=
          ((Complex.ofRealCLM.differentiableAt.pow r).inv (pow_ne_zero r (Complex.ofReal_ne_zero.mpr hy_pos.ne')))
        have hd_exp : DifferentiableAt ℝ (fun s : ℝ => Complex.exp (α * (Real.log s : ℂ))) y :=
          ((Complex.ofRealCLM.differentiableAt.comp y (Real.differentiableAt_log hy_pos.ne')).const_mul α).cexp
        exact (((differentiableAt_const _).mul hd_pow).mul hd_exp).congr_of_eventuallyEq hev_r
      have hg_n : ‖iteratedDeriv n (fun s => ((2 : ℝ)⁻¹ : ℂ) ^ j * Complex.exp (α * (Real.log (c * s) : ℂ))) x‖ ≤
          400000 * (1 + |t_M|) ^ 4 * ((j + 1 : ℕ) : ℝ) ^ 4 * (L / h) ^ (-(n : ℤ)) := by
        rw [iteratedDeriv_const_mul_field,
          iteratedDeriv_comp_const_mul_open (isOpen_Ioi (a := (0 : ℝ))) c
            (fun v => Complex.exp (α * (Real.log v : ℂ))) n
            (fun r _ y hy => hcexp_diff r y hy)
            x (Set.mem_Ioi.mpr (mul_pos hc_pos hx_pos)),
          iteratedDeriv_cexp_log n α (c * x) (mul_pos hc_pos hx_pos)]
        simp only [norm_mul, norm_pow, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hc_pos.le, Real.norm_of_nonneg (mul_pos hc_pos hx_pos).le]
        -- `2^{-j} * ‖exp(α * log(c x))‖ = (c x / 2)^j ≤ 1`!
        have hexp_norm : (2 : ℝ)⁻¹ ^ j * ‖Complex.exp (α * (Real.log (c * x) : ℂ))‖ ≤ 1 := by
          have hre : (α * (Real.log (c * x) : ℂ)).re = (j : ℝ) * Real.log (c * x) := by
            unfold α; simp [Complex.add_re, Complex.mul_re]
          rw [Complex.norm_exp, hre, mul_comm (j : ℝ) (Real.log (c * x)), Real.exp_mul,
            Real.exp_log (mul_pos hc_pos hx_pos), Real.rpow_natCast, ← mul_pow]
          have hle1 : (2 : ℝ)⁻¹ * (c * x) ≤ 1 := by linarith
          exact (pow_le_pow_left₀ (by positivity) hle1 j).trans_eq (one_pow j)
        -- `‖∏_{r < n} (α - r)‖ ≤ (12 * (1 + |t_M|) * (j + 1))^4`!
        have hprod_norm : ‖∏ r ∈ Finset.range n, (α - (r : ℂ))‖ ≤ (12 * (1 + |t_M|) * ((j + 1 : ℕ) : ℝ)) ^ 4 := by
          rw [norm_prod]
          have hfac (r : ℕ) (hr : r ∈ Finset.range n) : ‖α - (r : ℂ)‖ ≤ 12 * (1 + |t_M|) * ((j + 1 : ℕ) : ℝ) := by
            have hr4 : (r : ℝ) ≤ 4 := by exact_mod_cast (by have := Finset.mem_range.mp hr; omega : r ≤ 4)
            have hα : ‖α‖ ≤ 8 * |t_M| + (j : ℝ) := by
              unfold α
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
                Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
                Real.norm_eq_abs, Complex.norm_natCast]
              nlinarith [Real.pi_lt_four, abs_nonneg t_M]
            have hsub : ‖α - (r : ℂ)‖ ≤ ‖α‖ + (r : ℝ) := by
              simpa [Complex.norm_natCast] using norm_sub_le α (r : ℂ)
            have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
            have hj_eq : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; rfl
            nlinarith [abs_nonneg t_M]
          have hple : (∏ r ∈ Finset.range n, ‖α - (r : ℂ)‖) ≤
              ∏ _r ∈ Finset.range n, (12 * (1 + |t_M|) * ((j + 1 : ℕ) : ℝ)) := by
            gcongr with r hr; exact hfac r hr
          refine hple.trans ?_
          rw [Finset.prod_const, Finset.card_range]
          have hge1 : (1 : ℝ) ≤ 12 * (1 + |t_M|) * ((j + 1 : ℕ) : ℝ) := by
            have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
            nlinarith [abs_nonneg t_M]
          exact pow_le_pow_right₀ hge1 hn_le
        have hinv_cx : ((c * x) ^ n)⁻¹ ≤ 16 := by
          have h1 : (1 / 2 : ℝ) ^ n ≤ (c * x) ^ n := pow_le_pow_left₀ (by norm_num) hcx_lo n
          have h2 : ((c * x) ^ n)⁻¹ ≤ ((1 / 2 : ℝ) ^ n)⁻¹ := inv_anti₀ (by positivity) h1
          rw [one_div, inv_pow, inv_inv] at h2
          exact h2.trans ((pow_le_pow_right₀ (by norm_num) hn_le).trans_eq (by norm_num))
        have hcn_eq : c ^ n = (L / h) ^ (-(n : ℤ)) := by
          unfold c; rw [zpow_neg, zpow_natCast, div_pow, div_pow, inv_div]
        have hconst : (12 : ℝ) ^ 4 * 16 ≤ 400000 := by norm_num
        calc (2 : ℝ)⁻¹ ^ j * (c ^ n * (‖∏ r ∈ Finset.range n, (α - (r : ℂ))‖ * ((c * x) ^ n)⁻¹ *
              ‖Complex.exp (α * (Real.log (c * x) : ℂ))‖))
            = ((2 : ℝ)⁻¹ ^ j * ‖Complex.exp (α * (Real.log (c * x) : ℂ))‖) *
              (‖∏ r ∈ Finset.range n, (α - (r : ℂ))‖ * ((c * x) ^ n)⁻¹) * c ^ n := by ring
          _ ≤ 1 * ((12 * (1 + |t_M|) * ((j + 1 : ℕ) : ℝ)) ^ 4 * 16) * (L / h) ^ (-(n : ℤ)) := by
              rw [← hcn_eq]
              gcongr
          _ = ((12 : ℝ) ^ 4 * 16) * (1 + |t_M|) ^ 4 * ((j + 1 : ℕ) : ℝ) ^ 4 * (L / h) ^ (-(n : ℤ)) := by ring
          _ ≤ 400000 * (1 + |t_M|) ^ 4 * ((j + 1 : ℕ) : ℝ) ^ 4 * (L / h) ^ (-(n : ℤ)) := by gcongr
      have hpow : (L / h) ^ (-(m : ℤ)) * (L / h) ^ (-(n : ℤ)) = (L / h) ^ (-(k : ℤ)) := by
        rw [← zpow_add₀ (div_pos hL hh).ne']; congr 1; unfold n; omega
      calc (k.choose m : ℝ) * ‖iteratedDeriv m (fun s => W (h * s)) x‖ *
            ‖iteratedDeriv n (fun s => ((2 : ℝ)⁻¹ : ℂ) ^ j * Complex.exp (α * (Real.log (c * s) : ℂ))) x‖
          ≤ (k.choose m : ℝ) * (K * (L / h) ^ (-(m : ℤ))) *
              (400000 * (1 + |t_M|) ^ 4 * ((j + 1 : ℕ) : ℝ) ^ 4 * (L / h) ^ (-(n : ℤ))) := by gcongr
        _ = (k.choose m : ℝ) * (400000 * K * (1 + |t_M|) ^ 4 * ((j + 1 : ℕ) : ℝ) ^ 4 *
              ((L / h) ^ (-(m : ℤ)) * (L / h) ^ (-(n : ℤ)))) := by ring
        _ = (k.choose m : ℝ) * (400000 * K * (1 + |t_M|) ^ 4 * ((j + 1 : ℕ) : ℝ) ^ 4 * (L / h) ^ (-(k : ℤ))) := by
              rw [hpow]
    refine (Finset.sum_le_sum hper).trans ?_
    rw [← Finset.sum_mul]
    have hch : (∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ)) = 2 ^ k := by exact_mod_cast Nat.sum_range_choose k
    rw [hch]
    have h2k : (2 : ℝ) ^ k ≤ 16 := (pow_le_pow_right₀ (by norm_num) hk).trans_eq (by norm_num)
    have hnn : 0 ≤ K * (1 + |t_M|) ^ 4 * ((j + 1 : ℕ) : ℝ) ^ 4 * (L / h) ^ (-(k : ℤ)) := by positivity
    nlinarith
  · have hev : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with s hs; exact hsupp s hs
    rw [hev.iteratedDeriv_eq]; simp; positivity

/-- Arbitrary-order `C^K` derivative bound for `τ ↦ prodPsi τ * τ^{-1 - j - 4πi t_M}` on `[3/4, 5]`. -/
theorem deriv_Psi_mellin_taylor_cK (K : ℕ) :
    ∃ C_Ψ : ℝ, 0 < C_Ψ ∧
      ∀ (t_M : ℝ) (j : ℕ),
        let Ψ : ℝ → ℂ := fun τ =>
          if 0 < τ then
            (prodPsi τ : ℂ) * Complex.exp ((-(1 : ℂ) - (j : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)) * (Real.log τ : ℂ))
          else 0
        ContDiff ℝ K Ψ ∧ (∀ τ ∉ Set.Icc (3 / 4 : ℝ) 5, Ψ τ = 0) ∧
          (∀ m ≤ K, ∀ τ, ‖iteratedDeriv m Ψ τ‖ ≤ C_Ψ * (1 + |t_M|) ^ K * ((j + 1 : ℕ) : ℝ) ^ K * (4 / 3 : ℝ) ^ j) := by
  choose Bpsi hBpsi_pos hBpsi using prodPsi_deriv_bound
  set M_psi : ℝ := ∑ m ∈ Finset.range (K + 1), Bpsi m
  have hMpsi_pos : 0 < M_psi := Finset.sum_pos (fun m _ => hBpsi_pos m) ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
  set C_K : ℝ := 2 ^ K * M_psi * ((20 + (K : ℝ)) * (4 / 3 : ℝ)) ^ K * (4 / 3 : ℝ)
  refine ⟨C_K, by unfold C_K; positivity, fun t_M j => ?_⟩
  intro Ψ
  let α : ℂ := -(1 : ℂ) - (j : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)
  have hsupp : ∀ τ ∉ Set.Icc (3 / 4 : ℝ) 5, Ψ τ = 0 := fun τ hτ => by
    unfold Ψ; split_ifs with h0
    · rw [prodPsi_eq_zero hτ, Complex.ofReal_zero, zero_mul]
    · rfl
  have hsm : ContDiff ℝ K Ψ := by
    rw [contDiff_iff_contDiffAt]
    intro τ
    by_cases hτ : 0 < τ
    · have hev : Ψ =ᶠ[𝓝 τ] fun s => (prodPsi s : ℂ) * Complex.exp (α * (Real.log s : ℂ)) := by
        filter_upwards [Ioi_mem_nhds hτ] with s hs; unfold Ψ; rw [ite_eq_left (Set.mem_Ioi.mp hs)]
      have h1 : ContDiffAt ℝ K (fun s : ℝ => (prodPsi s : ℂ)) τ :=
        (Complex.ofRealCLM.contDiff.comp prodPsi_smooth).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
      have h2 : ContDiffAt ℝ K (fun s : ℝ => Complex.exp (α * (Real.log s : ℂ))) τ :=
        Complex.contDiff_exp.contDiffAt.comp τ (contDiffAt_const.mul
          (Complex.ofRealCLM.contDiff.contDiffAt.comp τ (Real.contDiffAt_log.mpr hτ.ne')))
      exact (h1.mul h2).congr_of_eventuallyEq hev
    · have hnot : τ ∉ Set.Icc (3 / 4 : ℝ) 5 := fun hm => hτ (by linarith [hm.1])
      have hev : Ψ =ᶠ[𝓝 τ] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot] with s hs; exact hsupp s hs
      exact contDiffAt_const.congr_of_eventuallyEq hev
  refine ⟨hsm, hsupp, fun m hm τ => ?_⟩
  by_cases hτ : τ ∈ Set.Icc (3 / 4 : ℝ) 5
  · have hτ_pos : 0 < τ := by linarith [hτ.1]
    have hev : Ψ =ᶠ[𝓝 τ] fun s => (prodPsi s : ℂ) * Complex.exp (α * (Real.log s : ℂ)) := by
      filter_upwards [Ioi_mem_nhds hτ_pos] with s hs; unfold Ψ; rw [ite_eq_left (Set.mem_Ioi.mp hs)]
    rw [hev.iteratedDeriv_eq]
    have h1_at : ContDiffAt ℝ m (fun s : ℝ => (prodPsi s : ℂ)) τ :=
      (Complex.ofRealCLM.contDiff.comp prodPsi_smooth).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    have h2_at : ContDiffAt ℝ m (fun s : ℝ => Complex.exp (α * (Real.log s : ℂ))) τ :=
      Complex.contDiff_exp.contDiffAt.comp τ (contDiffAt_const.mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp τ (Real.contDiffAt_log.mpr hτ_pos.ne')))
    change ‖iteratedDeriv m ((fun s : ℝ => (prodPsi s : ℂ)) * fun s : ℝ => Complex.exp (α * (Real.log s : ℂ))) τ‖ ≤ _
    rw [iteratedDeriv_mul h1_at h2_at]
    refine (norm_sum_le _ _).trans ?_
    have hper (r : ℕ) (hr : r ∈ Finset.range (m + 1)) :
        ‖(m.choose r : ℂ) * iteratedDeriv r (fun s : ℝ => (prodPsi s : ℂ)) τ *
            iteratedDeriv (m - r) (fun s : ℝ => Complex.exp (α * (Real.log s : ℂ))) τ‖ ≤
          (m.choose r : ℝ) * (M_psi * ((20 + (K : ℝ)) * (4 / 3 : ℝ)) ^ K * (4 / 3 : ℝ) *
            (1 + |t_M|) ^ K * ((j + 1 : ℕ) : ℝ) ^ K * (4 / 3 : ℝ) ^ j) := by
      have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have hpsi_r : ‖iteratedDeriv r (fun s : ℝ => (prodPsi s : ℂ)) τ‖ ≤ M_psi :=
        (hBpsi r r le_rfl τ).trans (Finset.single_le_sum (fun i _ => (hBpsi_pos i).le)
          (Finset.mem_range.mpr (by omega)))
      let n := m - r
      have hn_le : n ≤ K := by omega
      have hexp_n : ‖iteratedDeriv n (fun s : ℝ => Complex.exp (α * (Real.log s : ℂ))) τ‖ ≤
          ((20 + (K : ℝ)) * (4 / 3 : ℝ)) ^ K * (4 / 3 : ℝ) *
            (1 + |t_M|) ^ K * ((j + 1 : ℕ) : ℝ) ^ K * (4 / 3 : ℝ) ^ j := by
        rw [iteratedDeriv_cexp_log n α τ hτ_pos, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hτ_pos.le, norm_prod]
        have hexp_norm : ‖Complex.exp (α * (Real.log τ : ℂ))‖ ≤ (4 / 3 : ℝ) * (4 / 3 : ℝ) ^ j := by
          have hre : (α * (Real.log τ : ℂ)).re = -(((j + 1 : ℕ) : ℝ)) * Real.log τ := by
            unfold α
            simp [Complex.sub_re, Complex.mul_re, Complex.mul_im]
            left; ring
          rw [Complex.norm_exp, hre, mul_comm _ (Real.log τ), Real.exp_mul, Real.exp_log hτ_pos,
            Real.rpow_neg hτ_pos.le, Real.rpow_natCast, pow_succ', mul_inv, ← inv_pow]
          have hinv_le : τ⁻¹ ≤ 4 / 3 := by
            calc τ⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hτ.1
              _ = 4 / 3 := by norm_num
          exact mul_le_mul hinv_le (pow_le_pow_left₀ (by positivity) hinv_le j) (by positivity) (by norm_num)
        have hinv_n : (τ ^ n)⁻¹ ≤ (4 / 3 : ℝ) ^ K := by
          rw [← inv_pow]
          have hinv_le : τ⁻¹ ≤ 4 / 3 := by
            calc τ⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hτ.1
              _ = 4 / 3 := by norm_num
          exact (pow_le_pow_left₀ (by positivity) hinv_le n).trans (pow_le_pow_right₀ (by norm_num) hn_le)
        have hprod_le : (∏ i ∈ Finset.range n, ‖α - (i : ℂ)‖) ≤
            ((20 + (K : ℝ)) * (1 + |t_M|) * ((j + 1 : ℕ) : ℝ)) ^ K := by
          have hfac (i : ℕ) (hi : i ∈ Finset.range n) :
              ‖α - (i : ℂ)‖ ≤ (20 + (K : ℝ)) * (1 + |t_M|) * ((j + 1 : ℕ) : ℝ) := by
            have hiK : (i : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by have := Finset.mem_range.mp hi; omega : i ≤ K)
            have hα : ‖α‖ ≤ 1 + (j : ℝ) + 16 * |t_M| := by
              unfold α
              have h1 : ‖-(1 : ℂ) - (j : ℂ) - 4 * ↑Real.pi * Complex.I * (t_M : ℂ)‖ ≤
                  ‖-(1 : ℂ) - (j : ℂ)‖ + ‖4 * ↑Real.pi * Complex.I * (t_M : ℂ)‖ := norm_sub_le _ _
              have h2 : ‖-(1 : ℂ) - (j : ℂ)‖ ≤ 1 + (j : ℝ) := by
                have := norm_sub_le (-(1 : ℂ)) (j : ℂ)
                simpa [Complex.norm_natCast] using this
              have h3 : ‖4 * ↑Real.pi * Complex.I * (t_M : ℂ)‖ ≤ 16 * |t_M| := by
                rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
                  Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
                  Real.norm_eq_abs]
                nlinarith [Real.pi_lt_four, abs_nonneg t_M]
              linarith
            have hsub : ‖α - (i : ℂ)‖ ≤ ‖α‖ + (i : ℝ) := by
              simpa [Complex.norm_natCast] using norm_sub_le α (i : ℂ)
            have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
            have hj_eq : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; rfl
            have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg (α := ℝ) K
            have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg (α := ℝ) j
            have h12 : 1 + (j : ℝ) + 16 * |t_M| + (K : ℝ) ≤ (20 + (K : ℝ)) * (1 + |t_M|) * ((j + 1 : ℕ) : ℝ) := by
              have ha : 16 * |t_M| + (20 + (K : ℝ)) ≤ (20 + (K : ℝ)) * (1 + |t_M|) := by nlinarith [abs_nonneg t_M]
              nlinarith [abs_nonneg t_M]
            linarith
          have hple : (∏ i ∈ Finset.range n, ‖α - (i : ℂ)‖) ≤
              ∏ _i ∈ Finset.range n, ((20 + (K : ℝ)) * (1 + |t_M|) * ((j + 1 : ℕ) : ℝ)) := by
            gcongr with i hi; exact hfac i hi
          refine hple.trans ?_
          rw [Finset.prod_const, Finset.card_range]
          have hge1 : (1 : ℝ) ≤ (20 + (K : ℝ)) * (1 + |t_M|) * ((j + 1 : ℕ) : ℝ) := by
            have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
            have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg (α := ℝ) K
            have h12 : (1 : ℝ) ≤ (20 + (K : ℝ)) * (1 + |t_M|) := by nlinarith [abs_nonneg t_M]
            nlinarith
          exact pow_le_pow_right₀ hge1 hn_le
        calc (∏ i ∈ Finset.range n, ‖α - (i : ℂ)‖) * (τ ^ n)⁻¹ * ‖Complex.exp (α * (Real.log τ : ℂ))‖
            ≤ ((20 + (K : ℝ)) * (1 + |t_M|) * ((j + 1 : ℕ) : ℝ)) ^ K * (4 / 3 : ℝ) ^ K *
                ((4 / 3 : ℝ) * (4 / 3 : ℝ) ^ j) := by gcongr
          _ = ((20 + (K : ℝ)) * (4 / 3 : ℝ)) ^ K * (4 / 3 : ℝ) *
                (1 + |t_M|) ^ K * ((j + 1 : ℕ) : ℝ) ^ K * (4 / 3 : ℝ) ^ j := by
                rw [mul_pow, mul_pow, mul_pow (20 + (K : ℝ)) (4 / 3 : ℝ) K]; ring
      calc (m.choose r : ℝ) * ‖iteratedDeriv r (fun s : ℝ => (prodPsi s : ℂ)) τ‖ *
            ‖iteratedDeriv n (fun s : ℝ => Complex.exp (α * (Real.log s : ℂ))) τ‖
          ≤ (m.choose r : ℝ) * M_psi * (((20 + (K : ℝ)) * (4 / 3 : ℝ)) ^ K * (4 / 3 : ℝ) *
              (1 + |t_M|) ^ K * ((j + 1 : ℕ) : ℝ) ^ K * (4 / 3 : ℝ) ^ j) := by gcongr
        _ = (m.choose r : ℝ) * (M_psi * ((20 + (K : ℝ)) * (4 / 3 : ℝ)) ^ K * (4 / 3 : ℝ) *
              (1 + |t_M|) ^ K * ((j + 1 : ℕ) : ℝ) ^ K * (4 / 3 : ℝ) ^ j) := by ring
    refine (Finset.sum_le_sum hper).trans ?_
    rw [← Finset.sum_mul]
    have hch : (∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ)) = 2 ^ m := by exact_mod_cast Nat.sum_range_choose m
    rw [hch]
    have h2m : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hm
    unfold C_K
    calc (2 : ℝ) ^ m * (M_psi * ((20 + (K : ℝ)) * (4 / 3 : ℝ)) ^ K * (4 / 3 : ℝ) *
          (1 + |t_M|) ^ K * ((j + 1 : ℕ) : ℝ) ^ K * (4 / 3 : ℝ) ^ j)
        ≤ (2 : ℝ) ^ K * (M_psi * ((20 + (K : ℝ)) * (4 / 3 : ℝ)) ^ K * (4 / 3 : ℝ) *
          (1 + |t_M|) ^ K * ((j + 1 : ℕ) : ℝ) ^ K * (4 / 3 : ℝ) ^ j) := by gcongr
      _ = 2 ^ K * M_psi * ((20 + (K : ℝ)) * (4 / 3 : ℝ)) ^ K * (4 / 3 : ℝ) *
          (1 + |t_M|) ^ K * ((j + 1 : ℕ) : ℝ) ^ K * (4 / 3 : ℝ) ^ j := by ring
  · have hev : Ψ =ᶠ[𝓝 τ] 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hτ] with s hs; exact hsupp s hs
    rw [hev.iteratedDeriv_eq]; simp; unfold C_K; positivity

end Bfi47Spec.Watt
end

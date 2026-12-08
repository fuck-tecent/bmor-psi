import Mathlib

section
/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/MixedGrunsky.lean.
This adaptation selects dependencies, reorganizes declarations and supports version 4.36.
-/

noncomputable section

namespace DualSmale.Proofs
open DualSmale Polynomial Filter Set MeasureTheory
open scoped Topology BigOperators Classical

private lemma det_complex_mul_eq_norm_sq (a : ℂ) :
    (a • (1 : ℂ →L[ℝ] ℂ)).det = ‖a‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [LinearMap.toMatrix_apply, Complex.basisOneI, smul_eq_mul]

lemma integral_image_holomorphic {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) (h : ℂ → ℝ) :
    ∫ w in f '' U, h w = ∫ z in U, ‖deriv f z‖ ^ 2 * h (f z) := by
  have hfd : ∀ z ∈ U, HasFDerivWithinAt f ((deriv f z) • (1 : ℂ →L[ℝ] ℂ)) U z := fun z hz =>
    (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt.complexToReal_fderiv.hasFDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hU.measurableSet hfd hinj h]
  refine MeasureTheory.setIntegral_congr_fun hU.measurableSet (fun z _ => ?_)
  rw [det_complex_mul_eq_norm_sq, abs_of_nonneg (sq_nonneg _), smul_eq_mul]

lemma integral_image_holomorphic_complex {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) (h : ℂ → ℂ) :
    ∫ w in f '' U, h w = ∫ z in U, ((‖deriv f z‖ ^ 2 : ℝ) : ℂ) * h (f z) := by
  have hfd : ∀ z ∈ U, HasFDerivWithinAt f ((deriv f z) • (1 : ℂ →L[ℝ] ℂ)) U z := fun z hz =>
    (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt.complexToReal_fderiv.hasFDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hU.measurableSet hfd hinj h]
  refine MeasureTheory.setIntegral_congr_fun hU.measurableSet (fun z _ => ?_)
  rw [det_complex_mul_eq_norm_sq, abs_of_nonneg (sq_nonneg _), Complex.real_smul]

lemma integral_square_eq_iterated (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (h : ℂ → ℂ)
    (hint : IntegrableOn h (Set.Icc a b ×ℂ Set.Icc c d) volume) :
    ∫ z in Set.Icc a b ×ℂ Set.Icc c d, h z =
      ∫ x in a..b, ∫ y in c..d, h ((x : ℂ) + (y : ℂ) * Complex.I) := by
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hpre : Complex.measurableEquivRealProd ⁻¹' (Set.Icc a b ×ˢ Set.Icc c d) =
      Set.Icc a b ×ℂ Set.Icc c d := rfl
  have h1 : ∫ z in Set.Icc a b ×ℂ Set.Icc c d, h z =
      ∫ p in Set.Icc a b ×ˢ Set.Icc c d, h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    rw [← hpre]
    have hcomp := hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (Set.Icc a b ×ˢ Set.Icc c d)
    rw [← hcomp]
    refine MeasureTheory.setIntegral_congr_fun (by rw [hpre]; exact (isClosed_Icc.reProdIm isClosed_Icc).measurableSet)
      (fun z _ => ?_)
    simp [Complex.measurableEquivRealProd_apply, Complex.re_add_im]
  rw [h1]
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc a b ×ˢ Set.Icc c d) volume := by
    have hcomp := hmp.integrableOn_comp_preimage Complex.measurableEquivRealProd.measurableEmbedding
      (f := fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (s := Set.Icc a b ×ˢ Set.Icc c d)
    refine hcomp.mp ?_
    rw [hpre]
    refine hint.congr_fun (fun z _ => ?_) (isClosed_Icc.reProdIm isClosed_Icc).measurableSet
    simp [Complex.measurableEquivRealProd_apply, Complex.re_add_im]
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  simp only [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hcd]

lemma integral_annulus_polar {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (h : ℂ → ℂ) (hcont : ContinuousOn h {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂}) :
    ∫ z in {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}, h z =
      ∫ ρ in r₁..r₂, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((ρ : ℝ) : ℂ) * h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let Φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  let S : Set (ℝ × ℝ) := Set.Ioo r₁ r₂ ×ˢ Set.Ioo 0 (2 * Real.pi)
  let A : Set ℂ := {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}
  let ray : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.im = 0}
  have hS_open : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
  have hΦ_inj : InjOn Φ S := by
    rintro ⟨ρ₁, θ₁⟩ h1 ⟨ρ₂, θ₂⟩ h2 heq
    have hρ₁ : 0 < ρ₁ := lt_trans hr₁ h1.1.1
    have hρ₂ : 0 < ρ₂ := lt_trans hr₁ h2.1.1
    have hnorm := congr_arg norm heq
    simp only [Φ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ₁),
      Real.norm_of_nonneg (le_of_lt hρ₂), Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
    subst hnorm
    have hρ₁_ne : (ρ₁ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hρ₁
    have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) :=
      mul_left_cancel₀ hρ₁_ne heq
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hk_real : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
      have him := congr_arg Complex.im hk
      simp [Complex.mul_im, Complex.I_re, Complex.I_im] at him
      linarith
    have hk0 : k = 0 := by
      have hlt1 : θ₁ - θ₂ < 2 * Real.pi := by linarith [h1.2.2, h2.2.1]
      have hgt1 : -(2 * Real.pi) < θ₁ - θ₂ := by linarith [h1.2.1, h2.2.2]
      have hpi : 0 < 2 * Real.pi := by positivity
      have hk_lt : (k : ℝ) < 1 := by nlinarith
      have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
      have hk1 : k < 1 := by exact_mod_cast hk_lt
      have hk2 : -1 < k := by exact_mod_cast hk_gt
      omega
    subst hk0
    simp at hk_real
    exact Prod.ext rfl hk_real
  have hΦ_img : Φ '' S = A \ ray := by
    ext z
    constructor
    · rintro ⟨⟨ρ, θ⟩, ⟨⟨hρ1, hρ2⟩, ⟨hθ1, hθ2⟩⟩, rfl⟩
      have hρ_pos : 0 < ρ := lt_trans hr₁ hρ1
      refine ⟨?_, ?_⟩
      · change r₁ < ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ∧
          ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < r₂
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos),
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact ⟨hρ1, hρ2⟩
      · rintro ⟨hre, him⟩
        have him' : ρ * Real.sin θ = 0 := by
          simpa [Φ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using him
        have hre' : 0 ≤ ρ * Real.cos θ := by
          simpa [Φ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hre
        have hsin0 : Real.sin θ = 0 := (mul_eq_zero.mp him').resolve_left (ne_of_gt hρ_pos)
        have hcos_nn : 0 ≤ Real.cos θ := nonneg_of_mul_nonneg_right hre' hρ_pos
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
        have hk_gt : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos, hθ1]
        have hk_lt : (k : ℝ) < 2 := by nlinarith [Real.pi_pos, hθ2]
        have hk1 : k = 1 := by
          have ha : 0 < k := by exact_mod_cast hk_gt
          have hb : k < 2 := by exact_mod_cast hk_lt
          omega
        subst hk1
        have hθpi : θ = Real.pi := by simp at hk; exact hk.symm
        rw [hθpi, Real.cos_pi] at hcos_nn
        linarith
    · rintro ⟨⟨hz1, hz2⟩, hzray⟩
      have hz_pos : 0 < ‖z‖ := lt_trans hr₁ hz1
      set ρ : ℝ := ‖z‖
      set θ : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
      have harg_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
      have harg_le : z.arg ≤ Real.pi := Complex.arg_le_pi z
      have hθ_pos : 0 < θ := by
        dsimp [θ]
        split_ifs with h0
        · rcases lt_or_eq_of_le h0 with hlt | heq
          · exact hlt
          · exfalso
            apply hzray
            have h1 := Complex.arg_eq_zero_iff.mp heq.symm
            exact h1
        · linarith
      have hθ_lt : θ < 2 * Real.pi := by
        dsimp [θ]
        split_ifs with h0
        · linarith [Real.pi_pos]
        · linarith
      refine ⟨(ρ, θ), ⟨⟨hz1, hz2⟩, ⟨hθ_pos, hθ_lt⟩⟩, ?_⟩
      dsimp [Φ, θ, ρ]
      split_ifs with h0
      · exact Complex.norm_mul_exp_arg_mul_I z
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          simp [Complex.ofReal_mul, Complex.ofReal_ofNat]
        rw [h2pi, mul_one]
        exact Complex.norm_mul_exp_arg_mul_I z
  have hray_null : volume ray = 0 := by
    have hmp := Complex.volume_preserving_equiv_real_prod
    have hpre : ray = Complex.measurableEquivRealProd ⁻¹' (Set.Ici (0 : ℝ) ×ˢ ({0} : Set ℝ)) := by
      ext z; simp [ray, Complex.measurableEquivRealProd_apply]
    rw [hpre, hmp.measure_preimage (MeasurableSet.prod measurableSet_Ici (measurableSet_singleton 0)).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hAE : (A : Set ℂ) =ᵐ[volume] Φ '' S := by
    rw [hΦ_img]
    exact (MeasureTheory.ae_eq_set.mpr ⟨by
      have : A \ (A \ ray) ⊆ ray := fun z hz => by
        by_contra hn; exact hz.2 ⟨hz.1, hn⟩
      exact measure_mono_null this hray_null,
      by simp⟩)
  rw [MeasureTheory.setIntegral_congr_set hAE]
  -- Pull back via `Complex.measurableEquivRealProd` and Jacobian on `ℝ × ℝ`
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)
  have hΨ_eq : ∀ p : ℝ × ℝ, Complex.measurableEquivRealProd (Φ p) = Ψ p := fun p => by
    simp [Φ, Ψ, Complex.measurableEquivRealProd_apply, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  have hΨ_inj : InjOn Ψ S := fun p1 h1 p2 h2 heq => by
    apply hΦ_inj h1 h2
    apply Complex.measurableEquivRealProd.injective
    rw [hΨ_eq p1, hΨ_eq p2, heq]
  have hΨ_fderiv : ∀ p ∈ S,
      HasFDerivWithinAt Ψ
        (ContinuousLinearMap.prod
          ((p.1 * (-Real.sin p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
            Real.cos p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)
          ((p.1 * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ +
            Real.sin p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)) S p := by
    intro p _
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * Real.cos q.2)
        (Real.cos p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (p.1 * (-Real.sin p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have ha : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        hasFDerivAt_fst
      have hb : HasFDerivAt (fun q : ℝ × ℝ => Real.cos q.2)
          ((-Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        have hsnd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
          hasFDerivAt_snd
        exact ((Real.hasDerivAt_cos p.2).comp_hasFDerivAt p hsnd).congr_fderiv (by rw [neg_smul])
      have hm := ha.fun_mul hb
      convert hm using 1
      ext <;> simp
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * Real.sin q.2)
        (Real.sin p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (p.1 * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have ha : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        hasFDerivAt_fst
      have hb : HasFDerivAt (fun q : ℝ × ℝ => Real.sin q.2)
          ((Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        have hsnd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
          hasFDerivAt_snd
        simpa [Function.comp_def] using (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p hsnd
      have hm := ha.fun_mul hb
      convert hm using 1
      ext <;> simp
    have hp := h1.prodMk h2
    convert hp.hasFDerivWithinAt using 1
    ext <;> simp
  have hdet_Ψ : ∀ p : ℝ × ℝ,
      (ContinuousLinearMap.prod
        ((p.1 * (-Real.sin p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          Real.cos p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)
        ((p.1 * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          Real.sin p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)).det = p.1 := by
    intro p
    let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
      Module.Basis.ofEquivFun (LinearEquiv.finTwoArrow ℝ ℝ).symm
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have hb0 : b 0 = (1, 0) := by simp [b, LinearEquiv.finTwoArrow]
    have hb1 : b 1 = (0, 1) := by simp [b, LinearEquiv.finTwoArrow]
    simp [LinearMap.toMatrix_apply, b, hb0, hb1]
    linear_combination p.1 * Real.cos_sq_add_sin_sq p.2
  have hmp := Complex.volume_preserving_equiv_real_prod
  have himg_eq : Complex.measurableEquivRealProd ⁻¹' (Ψ '' S) = Φ '' S := by
    ext z
    constructor
    · rintro ⟨p, hp, heq⟩
      exact ⟨p, hp, Complex.measurableEquivRealProd.injective (by rw [hΨ_eq p, heq])⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (hΨ_eq p).symm⟩
  have hpull : ∫ x in Φ '' S, h x = ∫ q in Ψ '' S, h (Complex.measurableEquivRealProd.symm q) := by
    have heq_f : h = fun x => h (Complex.measurableEquivRealProd.symm (Complex.measurableEquivRealProd x)) :=
      funext fun x => by simp
    conv_lhs => rw [heq_f, ← himg_eq]
    exact hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
      (fun q => h (Complex.measurableEquivRealProd.symm q)) (Ψ '' S)
  rw [hpull]
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    hS_open.measurableSet hΨ_fderiv hΨ_inj (fun q => h (Complex.measurableEquivRealProd.symm q))
  rw [hchg]
  have hcongr_S : ∫ p in S,
      |(ContinuousLinearMap.prod
        ((p.1 * (-Real.sin p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          Real.cos p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)
        ((p.1 * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          Real.sin p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)).det| •
        h (Complex.measurableEquivRealProd.symm (Ψ p)) =
      ∫ p in S, ((p.1 : ℝ) : ℂ) * h (Φ p) := by
    refine MeasureTheory.setIntegral_congr_fun hS_open.measurableSet (fun p hp => ?_)
    rw [hdet_Ψ p, abs_of_nonneg (le_of_lt (lt_trans hr₁ hp.1.1)), ← hΨ_eq p,
      MeasurableEquiv.symm_apply_apply, Complex.real_smul]
  rw [hcongr_S]
  have hint_S : IntegrableOn (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) * h (Φ p)) S volume := by
    have hcont_cl : ContinuousOn (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) * h (Φ p))
        (Set.Icc r₁ r₂ ×ˢ Set.Icc 0 (2 * Real.pi)) := by
      refine (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul ?_
      refine hcont.comp ((Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
          continuous_const))).continuousOn ?_
      rintro ⟨ρ, θ⟩ ⟨⟨hρ1, hρ2⟩, _⟩
      have hρ_pos : 0 < ρ := lt_of_lt_of_le hr₁ hρ1
      change r₁ ≤ ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ∧
        ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ r₂
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨hρ1, hρ2⟩
    exact (hcont_cl.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  have hinner_eq : ∀ ρ : ℝ,
      ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ((ρ : ℝ) : ℂ) * h (Φ (ρ, θ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ((ρ : ℝ) : ℂ) * h (Φ (ρ, θ)) := fun ρ => by
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]
  simp_rw [hinner_eq]
  rw [← intervalIntegral.integral_of_le (le_of_lt hr₁₂)]

end DualSmale.Proofs
end
end


section

/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/MixedGrunsky.lean.
This adaptation selects dependencies, reorganizes declarations and supports version 4.36.
-/

noncomputable section

namespace DualSmale.Proofs
open DualSmale Polynomial Filter Set MeasureTheory
open scoped Topology BigOperators Classical

def quinticCutoff (a b r : ℝ) : ℝ :=
  if r ≤ a then 1
  else if b ≤ r then 0
  else
    let u := (r - a) / (b - a)
    1 - (10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5)

def quinticCutoffDeriv (a b r : ℝ) : ℝ :=
  if r ≤ a then 0
  else if b ≤ r then 0
  else
    let u := (r - a) / (b - a);
    -(30 * u ^ 2 - 60 * u ^ 3 + 30 * u ^ 4) / (b - a)

lemma quinticCutoff_hasDerivAt {a b : ℝ} (hab : a < b) (r : ℝ) :
    HasDerivAt (quinticCutoff a b) (quinticCutoffDeriv a b r) r := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hba_ne : b - a ≠ 0 := ne_of_gt hba
  let p : ℝ → ℝ := fun x =>
    let u := (x - a) / (b - a)
    1 - (10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5)
  let p' : ℝ → ℝ := fun x =>
    let u := (x - a) / (b - a);
    -(30 * u ^ 2 - 60 * u ^ 3 + 30 * u ^ 4) / (b - a)
  have hp_deriv : ∀ x : ℝ, HasDerivAt p (p' x) x := fun x => by
    have hu : HasDerivAt (fun y : ℝ => (y - a) / (b - a)) (1 / (b - a)) x :=
      ((hasDerivAt_id' x).sub_const a).div_const (b - a)
    have h1 := (((hu.fun_pow 3).const_mul 10).fun_sub ((hu.fun_pow 4).const_mul 15)).fun_add ((hu.fun_pow 5).const_mul 6)
    have h2 := h1.const_sub (1 : ℝ)
    convert h2 using 1
    dsimp [p']
    field_simp [hba_ne]
    ring
  have hpa : p a = 1 := by simp [p]
  have hpb : p b = 0 := by simp [p, div_self hba_ne]; norm_num
  have hp'a : p' a = 0 := by simp [p']
  have hp'b : p' b = 0 := by dsimp [p']; rw [div_self hba_ne]; ring
  have hasDeriv_of_Iic_Ici : ∀ (f : ℝ → ℝ) (d x : ℝ),
      HasDerivWithinAt f d (Set.Iic x) x → HasDerivWithinAt f d (Set.Ici x) x → HasDerivAt f d x := by
    intro f d x hL hR
    rw [hasDerivAt_iff_tendsto_slope]
    rw [hasDerivWithinAt_iff_tendsto_slope] at hL hR
    have hunion : (Set.Iic x \ {x}) ∪ (Set.Ici x \ {x}) = ({x} : Set ℝ)ᶜ := by
      ext y; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_Iic, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_compl_iff]
      constructor
      · rintro (⟨_, hne⟩ | ⟨_, hne⟩) <;> exact hne
      · intro hne; rcases le_total y x with h | h <;> [exact Or.inl ⟨h, hne⟩; exact Or.inr ⟨h, hne⟩]
    have hsup := hL.sup hR
    rw [← nhdsWithin_union, hunion] at hsup
    exact hsup
  rcases lt_trichotomy r a with hra | hreq | hra
  · have hev : quinticCutoff a b =ᶠ[𝓝 r] fun _ => 1 :=
      Filter.eventually_of_mem (Iio_mem_nhds hra) (fun x hx => by simp [quinticCutoff, le_of_lt (Set.mem_Iio.mp hx)])
    have hd : quinticCutoffDeriv a b r = 0 := by simp [quinticCutoffDeriv, le_of_lt hra]
    rw [hd]
    exact (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq hev
  · subst r
    have hd : quinticCutoffDeriv a b a = 0 := by simp [quinticCutoffDeriv]
    rw [hd]
    refine hasDeriv_of_Iic_Ici (quinticCutoff a b) 0 a ?_ ?_
    · have hev : quinticCutoff a b =ᶠ[𝓝[≤] a] fun _ => 1 :=
        Filter.eventually_of_mem self_mem_nhdsWithin (fun x hx => by simp [quinticCutoff, Set.mem_Iic.mp hx])
      exact (hasDerivAt_const a (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [quinticCutoff])
    · have hev : quinticCutoff a b =ᶠ[𝓝[≥] a] p := by
        filter_upwards [Ico_mem_nhdsGE hab] with x hx
        by_cases hxa : x = a
        · subst hxa; simp [quinticCutoff, hpa]
        · simp [quinticCutoff, not_le.mpr (lt_of_le_of_ne hx.1 (Ne.symm hxa)), not_le.mpr hx.2, p]
      have h1 : HasDerivWithinAt p 0 (Set.Ici a) a := by
        simpa [hp'a] using (hp_deriv a).hasDerivWithinAt
      exact h1.congr_of_eventuallyEq hev (by simp [quinticCutoff, hpa])
  · rcases lt_trichotomy r b with hrb | hreq | hrb
    · have hev : quinticCutoff a b =ᶠ[𝓝 r] p :=
        Filter.eventually_of_mem (Ioo_mem_nhds hra hrb) (fun x hx => by
          simp [quinticCutoff, not_le.mpr hx.1, not_le.mpr hx.2, p])
      have hd : quinticCutoffDeriv a b r = p' r := by
        simp [quinticCutoffDeriv, not_le.mpr hra, not_le.mpr hrb, p']
      rw [hd]
      exact (hp_deriv r).congr_of_eventuallyEq hev
    · subst r
      have hd : quinticCutoffDeriv a b b = 0 := by simp [quinticCutoffDeriv, not_le.mpr hab]
      rw [hd]
      refine hasDeriv_of_Iic_Ici (quinticCutoff a b) 0 b ?_ ?_
      · have hev : quinticCutoff a b =ᶠ[𝓝[≤] b] p := by
          filter_upwards [Ioc_mem_nhdsLE hab] with x hx
          by_cases hxb : x = b
          · subst hxb; simp [quinticCutoff, not_le.mpr hab, hpb]
          · simp [quinticCutoff, not_le.mpr hx.1, not_le.mpr (lt_of_le_of_ne hx.2 hxb), p]
        have h1 : HasDerivWithinAt p 0 (Set.Iic b) b := by
          simpa [hp'b] using (hp_deriv b).hasDerivWithinAt
        exact h1.congr_of_eventuallyEq hev (by simp [quinticCutoff, not_le.mpr hab, hpb])
      · have hev : quinticCutoff a b =ᶠ[𝓝[≥] b] fun _ => 0 :=
          Filter.eventually_of_mem self_mem_nhdsWithin (fun x hx => by
            simp [quinticCutoff, not_le.mpr (lt_of_lt_of_le hab (Set.mem_Ici.mp hx)), Set.mem_Ici.mp hx])
        exact (hasDerivAt_const b (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hev
          (by simp [quinticCutoff, not_le.mpr hab])
    · have hev : quinticCutoff a b =ᶠ[𝓝 r] fun _ => 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hrb) (fun x hx => by
          simp [quinticCutoff, not_le.mpr (lt_trans hab (Set.mem_Ioi.mp hx)), le_of_lt (Set.mem_Ioi.mp hx)])
      have hd : quinticCutoffDeriv a b r = 0 := by
        simp [quinticCutoffDeriv, not_le.mpr hra, le_of_lt hrb]
      rw [hd]
      exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev

lemma quinticCutoffDeriv_continuous {a b : ℝ} (hab : a < b) :
    Continuous (quinticCutoffDeriv a b) := by
  have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  let p' : ℝ → ℝ := fun x =>
    let u := (x - a) / (b - a);
    -(30 * u ^ 2 - 60 * u ^ 3 + 30 * u ^ 4) / (b - a)
  have hp'_cont : Continuous p' := by fun_prop
  rw [continuous_iff_continuousAt]
  intro r
  rcases lt_trichotomy r a with hra | hreq | hra
  · exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventually_of_mem (Iio_mem_nhds hra) (fun x hx => by
      simp [quinticCutoffDeriv, le_of_lt (Set.mem_Iio.mp hx)]))
  · subst r
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hp'a : p' a = 0 := by simp [p']
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hp'_cont.continuousAt ε hε
    refine ⟨min δ (b - a), lt_min hδ (sub_pos.mpr hab), fun x hx => ?_⟩
    have hxa_δ : dist x a < δ := lt_of_lt_of_le hx (min_le_left _ _)
    have hxa_b : dist x a < b - a := lt_of_lt_of_le hx (min_le_right _ _)
    simp only [quinticCutoffDeriv, le_refl, ↓reduceIte]
    split_ifs with h1 h2
    · simpa using hε
    · simpa using hε
    · have := hball hxa_δ
      simpa [hp'a, p'] using this
  · rcases lt_trichotomy r b with hrb | hreq | hrb
    · exact hp'_cont.continuousAt.congr (Filter.eventually_of_mem (Ioo_mem_nhds hra hrb) (fun x hx => by
        simp [quinticCutoffDeriv, not_le.mpr hx.1, not_le.mpr hx.2, p']))
    · subst r
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hp'b : p' b = 0 := by dsimp [p']; rw [div_self hba]; ring
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hp'_cont.continuousAt ε hε
      refine ⟨min δ (b - a), lt_min hδ (sub_pos.mpr hab), fun x hx => ?_⟩
      have hxb_δ : dist x b < δ := lt_of_lt_of_le hx (min_le_left _ _)
      simp only [quinticCutoffDeriv, not_le.mpr hab, le_refl, ↓reduceIte]
      split_ifs with h1 h2
      · simpa using hε
      · simpa using hε
      · have hball' := hball hxb_δ
        rw [Real.dist_eq, hp'b, sub_zero] at hball'
        simpa [p', Real.dist_eq, abs_div] using hball'
    · exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventually_of_mem (Ioi_mem_nhds hrb) (fun x hx => by
        simp [quinticCutoffDeriv, not_le.mpr (lt_trans hab (Set.mem_Ioi.mp hx)), le_of_lt (Set.mem_Ioi.mp hx)]))

lemma green_rectangle_div {R : ℝ} (hR : 0 < R) {G Gx Gy : ℂ → ℂ}
    (hGx : ∀ z ∈ Set.Icc (-R) R ×ℂ Set.Icc (-R) R,
      HasDerivAt (fun x : ℝ => G ((x : ℂ) + (z.im : ℂ) * Complex.I)) (Gx z) z.re)
    (hGy : ∀ z ∈ Set.Icc (-R) R ×ℂ Set.Icc (-R) R,
      HasDerivAt (fun y : ℝ => G ((z.re : ℂ) + (y : ℂ) * Complex.I)) (Gy z) z.im)
    (hGx_cont : ContinuousOn Gx (Set.Icc (-R) R ×ℂ Set.Icc (-R) R))
    (hGy_cont : ContinuousOn Gy (Set.Icc (-R) R ×ℂ Set.Icc (-R) R)) :
    ∫ z in Set.Icc (-R) R ×ℂ Set.Icc (-R) R, (Gx z + Complex.I * Gy z) =
      (∫ y in (-R)..R, (G ((R : ℂ) + (y : ℂ) * Complex.I) - G ((-R : ℂ) + (y : ℂ) * Complex.I))) +
      Complex.I * (∫ x in (-R)..R, (G ((x : ℂ) + (R : ℂ) * Complex.I) - G ((x : ℂ) + (-R : ℂ) * Complex.I))) := by
  have hcomp : IsCompact (Set.Icc (-R) R ×ℂ Set.Icc (-R) R) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hint_Gx : IntegrableOn Gx (Set.Icc (-R) R ×ℂ Set.Icc (-R) R) volume :=
    hGx_cont.integrableOn_compact hcomp
  have hint_Gy : IntegrableOn Gy (Set.Icc (-R) R ×ℂ Set.Icc (-R) R) volume :=
    hGy_cont.integrableOn_compact hcomp
  rw [MeasureTheory.integral_add hint_Gx (hint_Gy.const_mul Complex.I),
    MeasureTheory.integral_const_mul]
  have hle : -R ≤ R := by linarith
  -- Term 2: `∫_x ∫_y Gy(x + i y) dy dx`
  have hterm2 : ∫ z in Set.Icc (-R) R ×ℂ Set.Icc (-R) R, Gy z =
      ∫ x in (-R)..R, (G ((x : ℂ) + (R : ℂ) * Complex.I) - G ((x : ℂ) + (-R : ℂ) * Complex.I)) := by
    rw [integral_square_eq_iterated (-R) R (-R) R hle hle Gy hint_Gy]
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [Set.uIcc_of_le hle] at hx
    rw [← Complex.ofReal_neg]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => G ((x : ℂ) + (y : ℂ) * Complex.I)) (fun y hy => ?_) ?_
    · rw [Set.uIcc_of_le hle] at hy
      have hz := hGy ((x : ℂ) + (y : ℂ) * Complex.I) ⟨by simpa using hx, by simpa using hy⟩
      simpa using hz
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hle]
      exact hGy_cont.comp (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
        (fun y hy => ⟨by simpa using hx, by simpa using hy⟩)
  -- Term 1: `∫_y ∫_x Gx(x + i y) dx dy` (swap Fubini order!)
  have hterm1 : ∫ z in Set.Icc (-R) R ×ℂ Set.Icc (-R) R, Gx z =
      ∫ y in (-R)..R, (G ((R : ℂ) + (y : ℂ) * Complex.I) - G ((-R : ℂ) + (y : ℂ) * Complex.I)) := by
    rw [integral_square_eq_iterated (-R) R (-R) R hle hle Gx hint_Gx]
    have hswap :
        ∫ x in (-R)..R, ∫ y in (-R)..R, Gx ((x : ℂ) + (y : ℂ) * Complex.I) =
        ∫ y in (-R)..R, ∫ x in (-R)..R, Gx ((x : ℂ) + (y : ℂ) * Complex.I) := by
      have hint_prod : IntegrableOn (fun p : ℝ × ℝ => Gx ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
          (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) volume := by
        refine (hGx_cont.comp ((Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
          (fun p hp => ⟨by simpa using hp.1, by simpa using hp.2⟩)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      have hint_swap : Integrable (Function.uncurry (fun x y : ℝ => Gx ((x : ℂ) + (y : ℂ) * Complex.I)))
          ((volume.restrict (Set.Icc (-R) R)).prod (volume.restrict (Set.Icc (-R) R))) := by
        rw [Measure.prod_restrict]
        rw [IntegrableOn, Measure.volume_eq_prod] at hint_prod
        exact hint_prod
      have h1 := MeasureTheory.integral_integral_swap hint_swap
      simp only [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hle] at h1
      exact h1
    rw [hswap]
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le hle] at hy
    rw [← Complex.ofReal_neg]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => G ((x : ℂ) + (y : ℂ) * Complex.I)) (fun x hx => ?_) ?_
    · rw [Set.uIcc_of_le hle] at hx
      have hz := hGx ((x : ℂ) + (y : ℂ) * Complex.I) ⟨by simpa using hx, by simpa using hy⟩
      simpa using hz
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hle]
      exact hGx_cont.comp ((Complex.continuous_ofReal.continuousOn).add continuousOn_const)
        (fun x hx => ⟨by simpa using hx, by simpa using hy⟩)
  rw [hterm1, hterm2]

private lemma polar_slice_angle {t s r : ℝ} {F : ℝ → ℝ → ℂ}
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc t s ×ˢ Set.Icc 0 (2 * Real.pi)))
    (hr : r ∈ Set.Icc t s) : IntervalIntegrable (F r) volume 0 (2 * Real.pi) := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  exact ContinuousOn.comp' (g := fun p : ℝ × ℝ => F p.1 p.2)
    (f := fun θ : ℝ => (r, θ)) (s := Set.Icc 0 (2 * Real.pi))
    (t := Set.Icc t s ×ˢ Set.Icc 0 (2 * Real.pi)) hF
    (continuous_const.prodMk continuous_id).continuousOn (fun θ hθ => ⟨hr, hθ⟩)

private lemma polar_slice_radius {t s θ : ℝ} {F : ℝ → ℝ → ℂ}
    (hts : t ≤ s)
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc t s ×ˢ Set.Icc 0 (2 * Real.pi)))
    (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) : IntervalIntegrable (fun r => F r θ) volume t s := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hts]
  exact ContinuousOn.comp' (g := fun p : ℝ × ℝ => F p.1 p.2)
    (f := fun r : ℝ => (r, θ)) (s := Set.Icc t s)
    (t := Set.Icc t s ×ˢ Set.Icc 0 (2 * Real.pi)) hF
    (continuous_id.prodMk continuous_const).continuousOn (fun r hr => ⟨hr, hθ⟩)

set_option maxHeartbeats 650000 in
private lemma green_annulus_polar {t s : ℝ} (ht : 0 < t) (hts : t < s) {B Bx By : ℂ → ℂ}
    (hBx : ∀ ζ : ℂ, t ≤ ‖ζ‖ → ‖ζ‖ ≤ s →
      HasDerivAt (fun x : ℝ => B ((x : ℂ) + (ζ.im : ℂ) * Complex.I)) (Bx ζ) ζ.re)
    (hBy : ∀ ζ : ℂ, t ≤ ‖ζ‖ → ‖ζ‖ ≤ s →
      HasDerivAt (fun y : ℝ => B ((ζ.re : ℂ) + (y : ℂ) * Complex.I)) (By ζ) ζ.im)
    (hB_fderiv : ∀ ζ : ℂ, t ≤ ‖ζ‖ → ‖ζ‖ ≤ s →
      HasFDerivAt B (Complex.reCLM.smulRight (Bx ζ) + Complex.imCLM.smulRight (By ζ)) ζ)
    (hBx_cont : ContinuousOn Bx {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s})
    (hBy_cont : ContinuousOn By {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s})
    (hB_cont : ContinuousOn B {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s})
    (hBs : ∀ ζ : ℂ, ‖ζ‖ = s → B ζ = 0) :
    ∫ ζ in {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < s}, (Bx ζ + Complex.I * By ζ) =
      -∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have _ := hBx
  have _ := hBy
  rw [integral_annulus_polar ht hts _ (hBx_cont.fun_add (continuousOn_const.fun_mul hBy_cont))]
  let P : ℝ → ℝ → ℂ := fun ρ θ =>
    let e := Complex.exp ((θ : ℂ) * Complex.I)
    let ζ := (ρ : ℂ) * e
    e * B ζ + (ρ : ℂ) * e * ((Real.cos θ : ℂ) * Bx ζ + (Real.sin θ : ℂ) * By ζ)
  let Q : ℝ → ℝ → ℂ := fun ρ θ =>
    let e := Complex.exp ((θ : ℂ) * Complex.I);
    let ζ := (ρ : ℂ) * e;
    -e * B ζ + (ρ : ℂ) * e * ((-Complex.I * (Real.sin θ : ℂ)) * Bx ζ +
      (Complex.I * (Real.cos θ : ℂ)) * By ζ)
  have hsum_PQ : ∀ ρ θ : ℝ,
      P ρ θ + Q ρ θ =
        ((ρ : ℝ) : ℂ) * (Bx ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
          Complex.I * By ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
    intro ρ θ
    dsimp [P, Q]
    have hexp_inv : Complex.exp ((θ : ℂ) * Complex.I) *
        ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) = 1 := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq θ
      linear_combination hcs - (Real.sin θ : ℂ) ^ 2 * Complex.I_sq
    have h1 : Complex.exp ((θ : ℂ) * Complex.I) *
        ((Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ)) = Complex.I := by
      calc
        Complex.exp ((θ : ℂ) * Complex.I) * ((Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ))
            = Complex.I * (Complex.exp ((θ : ℂ) * Complex.I) *
                ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ))) := by ring_nf; simp [Complex.I_sq]
        _ = Complex.I * 1 := by rw [hexp_inv]
        _ = Complex.I := mul_one _
    linear_combination ((ρ : ℂ) * Bx ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) * hexp_inv +
      ((ρ : ℂ) * By ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) * h1
  have hP_deriv : ∀ ρ ∈ Set.Icc t s, ∀ θ : ℝ,
      HasDerivAt (fun r : ℝ => ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        B ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (P ρ θ) ρ := by
    intro ρ hρ θ
    have hρ_pos : 0 < ρ := lt_of_lt_of_le ht hρ.1
    set e := Complex.exp ((θ : ℂ) * Complex.I)
    have hnorm : ‖(ρ : ℂ) * e‖ = ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) * e) e ρ := by
      simpa [one_mul] using (hasDerivAt_id ρ).ofReal_comp.mul_const e
    have hB_comp : HasDerivAt (fun r : ℝ => B ((r : ℂ) * e))
        ((Real.cos θ : ℂ) * Bx ((ρ : ℂ) * e) + (Real.sin θ : ℂ) * By ((ρ : ℂ) * e)) ρ := by
      have hfd := (hB_fderiv ((ρ : ℂ) * e) (by rw [hnorm]; exact hρ.1) (by rw [hnorm]; exact hρ.2)).comp_hasDerivAt ρ hlin
      refine hfd.congr_deriv ?_
      simp [e, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.real_smul]
    have hmul := hlin.fun_mul hB_comp
    exact hmul.congr_deriv (by dsimp [P, e])
  have hQ_deriv : ∀ ρ ∈ Set.Icc t s, ∀ θ : ℝ,
      HasDerivAt (fun φ : ℝ => Complex.I * (Complex.exp ((φ : ℂ) * Complex.I) *
        B ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))) (Q ρ θ) θ := by
    intro ρ hρ θ
    have hρ_pos : 0 < ρ := lt_of_lt_of_le ht hρ.1
    set e := Complex.exp ((θ : ℂ) * Complex.I)
    have hnorm : ‖(ρ : ℂ) * e‖ = ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hexp_d : HasDerivAt (fun φ : ℝ => Complex.exp ((φ : ℂ) * Complex.I)) (Complex.I * e) θ := by
      have h1 : HasDerivAt (fun φ : ℝ => (φ : ℂ) * Complex.I) Complex.I θ := by
        simpa [one_mul] using (hasDerivAt_id' θ).ofReal_comp.mul_const Complex.I
      exact (h1.cexp).congr_deriv (by dsimp [e]; ring)
    have hζ_d : HasDerivAt (fun φ : ℝ => (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
        ((ρ : ℂ) * (Complex.I * e)) θ := hexp_d.const_mul (ρ : ℂ)
    have hB_comp : HasDerivAt (fun φ : ℝ => B ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
        ((-(ρ * Real.sin θ) : ℂ) * Bx ((ρ : ℂ) * e) + ((ρ * Real.cos θ) : ℂ) * By ((ρ : ℂ) * e)) θ := by
      have hfd := (hB_fderiv ((ρ : ℂ) * e) (by rw [hnorm]; exact hρ.1) (by rw [hnorm]; exact hρ.2)).comp_hasDerivAt θ hζ_d
      refine hfd.congr_deriv ?_
      simp [e, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.real_smul, Complex.mul_re, Complex.mul_im]
    have hmul := (hexp_d.fun_mul hB_comp).const_mul Complex.I
    convert hmul using 1
    dsimp [Q, e]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  have hcont_P : ContinuousOn (fun p : ℝ × ℝ => P p.1 p.2)
      (Set.Icc t s ×ˢ Set.Icc 0 (2 * Real.pi)) := by
    have hζ_cont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Set.Icc t s ×ˢ Set.Icc 0 (2 * Real.pi)) {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s} := by
      rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
      have hρ_pos : 0 < ρ := lt_of_lt_of_le ht h1
      change t ≤ ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ∧
        ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ s
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨h1, h2⟩
    have he_cont : Continuous (fun p : ℝ × ℝ => Complex.exp ((p.2 : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    exact (he_cont.continuousOn.mul (hB_cont.comp hζ_cont.continuousOn hmaps)).add
      (((Complex.continuous_ofReal.comp continuous_fst).mul he_cont).continuousOn.mul
        (((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).continuousOn.mul
          (hBx_cont.comp hζ_cont.continuousOn hmaps)).add
          ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).continuousOn.mul
            (hBy_cont.comp hζ_cont.continuousOn hmaps))))
  have hcont_Q : ContinuousOn (fun p : ℝ × ℝ => Q p.1 p.2)
      (Set.Icc t s ×ˢ Set.Icc 0 (2 * Real.pi)) := by
    have hζ_cont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Set.Icc t s ×ˢ Set.Icc 0 (2 * Real.pi)) {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s} := by
      rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
      have hρ_pos : 0 < ρ := lt_of_lt_of_le ht h1
      change t ≤ ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ∧
        ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ s
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨h1, h2⟩
    have he_cont : Continuous (fun p : ℝ × ℝ => Complex.exp ((p.2 : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    exact ((he_cont.neg.continuousOn).mul (hB_cont.comp hζ_cont.continuousOn hmaps)).add
      (((Complex.continuous_ofReal.comp continuous_fst).mul he_cont).continuousOn.mul
        (((continuousOn_const.mul (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).continuousOn).mul
          (hBx_cont.comp hζ_cont.continuousOn hmaps)).add
          ((continuousOn_const.mul (Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).continuousOn).mul
            (hBy_cont.comp hζ_cont.continuousOn hmaps))))
  have hQ_zero : ∀ ρ ∈ Set.Icc t s, (∫ θ in (0 : ℝ)..(2 * Real.pi), Q ρ θ) = 0 := by
    intro ρ hρ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun φ : ℝ => Complex.I * (Complex.exp ((φ : ℂ) * Complex.I) *
        B ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))))
      (f' := fun φ => Q ρ φ)
      (fun θ _ => hQ_deriv ρ hρ θ)
      (polar_slice_angle (F := Q) hcont_Q hρ)
    have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      simp [Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [hftc, h2pi, Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_self]
  have hinner_eq : ∀ ρ ∈ Set.Icc t s,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((ρ : ℝ) : ℂ) * (Bx ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
          Complex.I * By ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), P ρ θ := by
    intro ρ hρ
    have hciP := polar_slice_angle (F := P) hcont_P hρ
    have hciQ := polar_slice_angle (F := Q) hcont_Q hρ
    have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((ρ : ℝ) : ℂ) * (Bx ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
          Complex.I * By ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (P ρ θ + Q ρ θ) :=
      intervalIntegral.integral_congr (fun θ _ => (hsum_PQ ρ θ).symm)
    rw [hcongr, intervalIntegral.integral_add hciP hciQ, hQ_zero ρ hρ, add_zero]
  rw [intervalIntegral.integral_congr (fun ρ hρ => hinner_eq ρ (by rwa [Set.uIcc_of_le (le_of_lt hts)] at hρ))]
  -- Swap `∫ ρ ∫ θ P ρ θ` via Fubini and evaluate `∫_t^s P ρ θ dρ`
  have hint_P : IntegrableOn (fun p : ℝ × ℝ => P p.1 p.2)
      (Set.Icc t s ×ˢ Set.Icc 0 (2 * Real.pi)) volume :=
    hcont_P.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hswap : (∫ ρ in t..s, ∫ θ in (0 : ℝ)..(2 * Real.pi), P ρ θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ ρ in t..s, P ρ θ := by
    have hint_swap : Integrable (Function.uncurry P)
        ((volume.restrict (Set.Icc t s)).prod (volume.restrict (Set.Icc 0 (2 * Real.pi)))) := by
      rw [Measure.prod_restrict]
      rw [IntegrableOn, Measure.volume_eq_prod] at hint_P
      exact hint_P
    have h1 := MeasureTheory.integral_integral_swap hint_swap
    simp only [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (le_of_lt hts),
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at h1
    exact h1
  rw [hswap, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr (fun θ hθ => ?_)
  rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := t) (b := s)
    (f := fun r : ℝ => ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      B ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    (f' := fun r => P r θ)
    (fun ρ hρ => hP_deriv ρ (by rwa [Set.uIcc_of_le (le_of_lt hts)] at hρ) θ)
    (polar_slice_radius (F := P) hts.le hcont_P hθ)
  have hs_zero : B ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 := by
    apply hBs
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (lt_trans ht hts)),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hftc, hs_zero, mul_zero, zero_sub]

lemma hasFDerivAt_complex_norm (z : ℂ) (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ => ‖w‖)
      ((z.re / ‖z‖) • Complex.reCLM + (z.im / ‖z‖) • Complex.imCLM) z := by
  have hns_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have hns_fd : HasFDerivAt (fun w : ℂ => w.re * w.re + w.im * w.im)
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
    have hre : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
    have him : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
    have h1 := (hre.fun_mul hre).fun_add (him.fun_mul him)
    refine h1.congr_fderiv ?_
    ext v
    simp [Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    ring
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (z.re * z.re + z.im * z.im)))
      (z.re * z.re + z.im * z.im) :=
    Real.hasDerivAt_sqrt (ne_of_gt (show 0 < z.re * z.re + z.im * z.im by rwa [← Complex.normSq_apply]))
  have hcomp := hsqrt.comp_hasFDerivAt z hns_fd
  have hfn_eq : (fun w : ℂ => ‖w‖) = Real.sqrt ∘ (fun w : ℂ => w.re * w.re + w.im * w.im) := by
    ext w
    simp [Complex.norm_def, Complex.normSq_apply]
  rw [hfn_eq]
  refine hcomp.congr_fderiv ?_
  have hnorm_eq : Real.sqrt (z.re * z.re + z.im * z.im) = ‖z‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
  have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  ext v
  simp only [smul_apply, add_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul, hnorm_eq]
  field_simp [hnorm_ne]

set_option maxHeartbeats 650000 in
lemma exterior_dirichlet_annulus_green
    {φ : ℂ → ℂ} {ξ : ℂ} (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_inj : InjOn φ (Metric.ball 0 1)) (hφ0 : φ 0 = ξ)
    {F : ℂ → ℂ} (hF_an : AnalyticOnNhd ℂ F ({ξ}ᶜ))
    {t s t₁ t₂ : ℝ} (ht0 : 0 < t) (hts : t < s) (hs1 : s < 1)
    (ht_t₁ : t < t₁) (ht₁_t₂ : t₁ < t₂) (ht₂_s : t₂ < s) :
    ∫ ζ in {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < s},
      (((((quinticCutoffDeriv t₁ t₂ ‖ζ‖ * (ζ.re / ‖ζ‖) : ℝ)) : ℂ) *
          (star (F (φ ζ)) * deriv (fun u => F (φ u)) ζ) +
        ((quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) *
          (star (deriv (fun u => F (φ u)) ζ) * deriv (fun u => F (φ u)) ζ +
            star (F (φ ζ)) * deriv (deriv (fun u => F (φ u))) ζ)) +
      Complex.I * ((((quinticCutoffDeriv t₁ t₂ ‖ζ‖ * (ζ.im / ‖ζ‖) : ℝ)) : ℂ) *
          (star (F (φ ζ)) * deriv (fun u => F (φ u)) ζ) +
        ((quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) *
          (-Complex.I * (star (deriv (fun u => F (φ u)) ζ) * deriv (fun u => F (φ u)) ζ) +
            Complex.I * (star (F (φ ζ)) * deriv (deriv (fun u => F (φ u))) ζ)))) =
      -∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          star (F (φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) *
          deriv (fun u => F (φ u)) ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let B : ℂ → ℂ := fun ζ => ((quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) *
    (star (F (φ ζ)) * deriv (fun u => F (φ u)) ζ)
  let Bx : ℂ → ℂ := fun ζ =>
    (((quinticCutoffDeriv t₁ t₂ ‖ζ‖ * (ζ.re / ‖ζ‖) : ℝ)) : ℂ) *
      (star (F (φ ζ)) * deriv (fun u => F (φ u)) ζ) +
    ((quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) *
      (star (deriv (fun u => F (φ u)) ζ) * deriv (fun u => F (φ u)) ζ +
        star (F (φ ζ)) * deriv (deriv (fun u => F (φ u))) ζ)
  let By : ℂ → ℂ := fun ζ =>
    (((quinticCutoffDeriv t₁ t₂ ‖ζ‖ * (ζ.im / ‖ζ‖) : ℝ)) : ℂ) *
      (star (F (φ ζ)) * deriv (fun u => F (φ u)) ζ) +
    ((quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) *
      (-Complex.I * (star (deriv (fun u => F (φ u)) ζ) * deriv (fun u => F (φ u)) ζ) +
        Complex.I * (star (F (φ ζ)) * deriv (deriv (fun u => F (φ u))) ζ))
  change ∫ ζ in {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < s}, (Bx ζ + Complex.I * By ζ) = _
  have hFφ_an : AnalyticOnNhd ℂ (fun ζ => F (φ ζ)) ({ζ : ℂ | 0 < ‖ζ‖ ∧ ‖ζ‖ < 1}) := by
    intro ζ hζ
    have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hζ.2
    have hφ_ne : φ ζ ≠ ξ := by
      intro h0
      have := hφ_inj hζ_ball (Metric.mem_ball_self zero_lt_one) (h0.trans hφ0.symm)
      have h1 : 0 < ‖ζ‖ := hζ.1
      rw [this, norm_zero] at h1
      exact lt_irrefl 0 h1
    exact (hF_an (φ ζ) hφ_ne).comp ((hφ_diff.analyticOnNhd Metric.isOpen_ball) ζ hζ_ball)
  have hB_fd : ∀ ζ : ℂ, t ≤ ‖ζ‖ → ‖ζ‖ ≤ s →
      HasFDerivAt B (Complex.reCLM.smulRight (Bx ζ) + Complex.imCLM.smulRight (By ζ)) ζ := by
    intro ζ hζ1 hζ2
    have hζ_pos : 0 < ‖ζ‖ := lt_of_lt_of_le ht0 hζ1
    have hζ_lt1 : ‖ζ‖ < 1 := lt_of_le_of_lt hζ2 hs1
    have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp hζ_pos
    have hg_an : AnalyticAt ℂ (fun u => F (φ u)) ζ := hFφ_an ζ ⟨hζ_pos, hζ_lt1⟩
    have hnorm_at : HasFDerivAt (fun z : ℂ => ‖z‖)
        ((ζ.re / ‖ζ‖) • Complex.reCLM + (ζ.im / ‖ζ‖) • Complex.imCLM) ζ :=
      hasFDerivAt_complex_norm ζ hζ_ne
    have hχ_fd : HasFDerivAt (fun z : ℂ => ((quinticCutoff t₁ t₂ ‖z‖ : ℝ) : ℂ))
        (Complex.reCLM.smulRight (((quinticCutoffDeriv t₁ t₂ ‖ζ‖ * (ζ.re / ‖ζ‖) : ℝ) : ℂ)) +
          Complex.imCLM.smulRight (((quinticCutoffDeriv t₁ t₂ ‖ζ‖ * (ζ.im / ‖ζ‖) : ℝ) : ℂ))) ζ := by
      have h1 : HasFDerivAt (fun z : ℂ => ((quinticCutoff t₁ t₂ ‖z‖ : ℝ) : ℂ)) _ ζ :=
        Complex.ofRealCLM.hasFDerivAt.comp ζ
          ((quinticCutoff_hasDerivAt ht₁_t₂ ‖ζ‖).comp_hasFDerivAt ζ hnorm_at)
      refine h1.congr_fderiv ?_
      ext v; simp [Complex.real_smul]; ring
    have hg_star : HasFDerivAt (fun z => star (F (φ z)))
        (Complex.reCLM.smulRight (star (deriv (fun u => F (φ u)) ζ)) +
          Complex.imCLM.smulRight (-Complex.I * star (deriv (fun u => F (φ u)) ζ))) ζ := by
      have h1 : HasFDerivAt (fun z => star (F (φ z))) _ ζ :=
        Complex.conjCLE.hasFDerivAt.comp ζ hg_an.differentiableAt.hasDerivAt.complexToReal_fderiv
      refine h1.congr_fderiv ?_; ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        one_apply_eq_self, add_apply,
        ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply,
        Complex.imCLM_apply, Complex.star_def, smul_eq_mul, Complex.real_smul]
      change (starRingEnd ℂ) (deriv (fun u => F (φ u)) ζ * v) =
        (v.re : ℂ) * (starRingEnd ℂ) (deriv (fun u => F (φ u)) ζ) +
          (v.im : ℂ) * (-Complex.I * (starRingEnd ℂ) (deriv (fun u => F (φ u)) ζ))
      have hv : v = (v.re : ℂ) + (v.im : ℂ) * Complex.I := (Complex.re_add_im v).symm
      conv_lhs => rw [hv]
      rw [map_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hg'_fd : HasFDerivAt (deriv (fun u => F (φ u)))
        (Complex.reCLM.smulRight (deriv (deriv (fun u => F (φ u))) ζ) +
          Complex.imCLM.smulRight (Complex.I * deriv (deriv (fun u => F (φ u))) ζ)) ζ := by
      have h1 := hg_an.deriv.differentiableAt.hasDerivAt.complexToReal_fderiv
      refine h1.congr_fderiv ?_; ext v
      simp only [smul_apply, one_apply_eq_self,
        ContinuousLinearMap.smulRight_apply, add_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, Complex.real_smul]
      have hv : v = (v.re : ℂ) + (v.im : ℂ) * Complex.I := (Complex.re_add_im v).symm
      conv_lhs => rw [hv]
      ring
    have hmul : HasFDerivAt B _ ζ := hχ_fd.mul (hg_star.mul hg'_fd)
    refine hmul.congr_fderiv ?_
    ext v
    simp [Bx, By, Complex.real_smul]
    ring
  have hBx_p : ∀ ζ : ℂ, t ≤ ‖ζ‖ → ‖ζ‖ ≤ s →
      HasDerivAt (fun x : ℝ => B ((x : ℂ) + (ζ.im : ℂ) * Complex.I)) (Bx ζ) ζ.re := fun ζ h1 h2 => by
    have hline : HasDerivAt (fun x : ℝ => (x : ℂ) + (ζ.im : ℂ) * Complex.I) 1 ζ.re :=
      ((hasDerivAt_id ζ.re).ofReal_comp).add_const _
    have hfd : HasFDerivAt B (Complex.reCLM.smulRight (Bx ζ) + Complex.imCLM.smulRight (By ζ))
        ((ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I) := by
      rw [Complex.re_add_im]; exact hB_fd ζ h1 h2
    refine (hfd.comp_hasDerivAt ζ.re hline).congr_deriv ?_
    simp
  have hBy_p : ∀ ζ : ℂ, t ≤ ‖ζ‖ → ‖ζ‖ ≤ s →
      HasDerivAt (fun y : ℝ => B ((ζ.re : ℂ) + (y : ℂ) * Complex.I)) (By ζ) ζ.im := fun ζ h1 h2 => by
    have hline : HasDerivAt (fun y : ℝ => (ζ.re : ℂ) + (y : ℂ) * Complex.I) Complex.I ζ.im := by
      simpa [one_mul] using (((hasDerivAt_id ζ.im).ofReal_comp).mul_const Complex.I).const_add (ζ.re : ℂ)
    have hfd : HasFDerivAt B (Complex.reCLM.smulRight (Bx ζ) + Complex.imCLM.smulRight (By ζ))
        ((ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I) := by
      rw [Complex.re_add_im]; exact hB_fd ζ h1 h2
    refine (hfd.comp_hasDerivAt ζ.im hline).congr_deriv ?_
    simp
  have hsub_ann : {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s} ⊆ {ζ : ℂ | 0 < ‖ζ‖ ∧ ‖ζ‖ < 1} :=
    fun ζ hζ => ⟨lt_of_lt_of_le ht0 hζ.1, lt_of_le_of_lt hζ.2 hs1⟩
  have hc_g : ContinuousOn (fun u => F (φ u)) {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s} :=
    hFφ_an.continuousOn.mono hsub_ann
  have hc_g' : ContinuousOn (deriv (fun u => F (φ u))) {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s} :=
    hFφ_an.deriv.continuousOn.mono hsub_ann
  have hc_g'' : ContinuousOn (deriv (deriv (fun u => F (φ u)))) {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s} :=
    hFφ_an.deriv.deriv.continuousOn.mono hsub_ann
  have hc_χ : Continuous (fun ζ : ℂ => quinticCutoff t₁ t₂ ‖ζ‖) :=
    (continuous_iff_continuousAt.mpr (fun r => (quinticCutoff_hasDerivAt ht₁_t₂ r).continuousAt)).comp continuous_norm
  have hc_χ' : Continuous (fun ζ : ℂ => quinticCutoffDeriv t₁ t₂ ‖ζ‖) :=
    (quinticCutoffDeriv_continuous ht₁_t₂).comp continuous_norm
  have hden : ∀ ζ ∈ {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s}, ‖ζ‖ ≠ 0 :=
    fun ζ hζ => ne_of_gt (lt_of_lt_of_le ht0 hζ.1)
  have hBx_cont : ContinuousOn Bx {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s} := by
    refine ((Complex.continuous_ofReal.comp_continuousOn
      (hc_χ'.continuousOn.mul (Complex.continuous_re.continuousOn.div continuous_norm.continuousOn
        hden))).mul
      ((Complex.continuous_conj.comp_continuousOn hc_g).mul hc_g')).add
      ((Complex.continuous_ofReal.comp hc_χ).continuousOn.mul
        (((Complex.continuous_conj.comp_continuousOn hc_g').mul hc_g').add
          ((Complex.continuous_conj.comp_continuousOn hc_g).mul hc_g'')))
  have hBy_cont : ContinuousOn By {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s} := by
    refine ((Complex.continuous_ofReal.comp_continuousOn
      (hc_χ'.continuousOn.mul (Complex.continuous_im.continuousOn.div continuous_norm.continuousOn
        hden))).mul
      ((Complex.continuous_conj.comp_continuousOn hc_g).mul hc_g')).add
      ((Complex.continuous_ofReal.comp hc_χ).continuousOn.mul
        ((continuousOn_const.mul ((Complex.continuous_conj.comp_continuousOn hc_g').mul hc_g')).add
          (continuousOn_const.mul ((Complex.continuous_conj.comp_continuousOn hc_g).mul hc_g''))))
  have hB_cont : ContinuousOn B {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s} :=
    (Complex.continuous_ofReal.comp hc_χ).continuousOn.mul
      ((Complex.continuous_conj.comp_continuousOn hc_g).mul hc_g')
  have hBs : ∀ ζ : ℂ, ‖ζ‖ = s → B ζ = 0 := fun ζ hζ => by
    dsimp [B]; rw [hζ]
    simp [quinticCutoff, not_le.mpr (lt_trans ht₁_t₂ ht₂_s), le_of_lt ht₂_s]
  have hgr := green_annulus_polar ht0 hts hBx_p hBy_p hB_fd hBx_cont hBy_cont hB_cont hBs
  rw [hgr]
  congr 1
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  have hnorm : ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = t := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  dsimp [B]
  rw [hnorm]
  simp [quinticCutoff, le_of_lt ht_t₁, mul_assoc]

lemma exterior_dirichlet_outer_bdry_bound
    {F : ℂ → ℂ} {ξ : ℂ} {CF R : ℝ}
    (hCF_nn : 0 ≤ CF)
    (hCF : ∀ W : ℂ, 1 ≤ ‖W - ξ‖ → ‖F W‖ ≤ CF / ‖W - ξ‖ ∧ ‖deriv F W‖ ≤ CF / ‖W - ξ‖ ^ 2)
    (hR_pos : 0 < R) (hR_ξ : ‖ξ‖ + 2 < R) :
    ‖(∫ y in (-R)..R, (star (F ((R : ℂ) + (y : ℂ) * Complex.I)) * deriv F ((R : ℂ) + (y : ℂ) * Complex.I) -
        star (F ((-R : ℂ) + (y : ℂ) * Complex.I)) * deriv F ((-R : ℂ) + (y : ℂ) * Complex.I))) +
      Complex.I * (∫ x in (-R)..R,
        (star (F ((x : ℂ) + (R : ℂ) * Complex.I)) * deriv F ((x : ℂ) + (R : ℂ) * Complex.I) -
          star (F ((x : ℂ) + (-R : ℂ) * Complex.I)) * deriv F ((x : ℂ) + (-R : ℂ) * Complex.I)))‖ ≤
      16 * CF ^ 2 * R / (R - ‖ξ‖) ^ 3 := by
  let A : ℂ → ℂ := fun W => star (F W) * deriv F W
  change ‖(∫ y in (-R)..R, (A ((R : ℂ) + (y : ℂ) * Complex.I) - A ((-R : ℂ) + (y : ℂ) * Complex.I))) +
    Complex.I * (∫ x in (-R)..R,
      (A ((x : ℂ) + (R : ℂ) * Complex.I) - A ((x : ℂ) + (-R : ℂ) * Complex.I)))‖ ≤ _
  have hA_le : ∀ W : ℂ, R ≤ ‖W‖ → ‖A W‖ ≤ CF ^ 2 / (R - ‖ξ‖) ^ 3 := by
    intro W hW
    have hdist : R - ‖ξ‖ ≤ ‖W - ξ‖ := by
      have := norm_sub_norm_le W ξ; linarith
    have h1le : 1 ≤ ‖W - ξ‖ := by linarith
    have hdec := hCF W h1le
    have hsub_pos : 0 < R - ‖ξ‖ := by linarith
    dsimp [A]
    rw [norm_mul, RCLike.norm_conj]
    calc
      ‖F W‖ * ‖deriv F W‖ ≤ (CF / ‖W - ξ‖) * (CF / ‖W - ξ‖ ^ 2) :=
        mul_le_mul hdec.1 hdec.2 (norm_nonneg _) (div_nonneg hCF_nn (norm_nonneg _))
      _ = CF ^ 2 / ‖W - ξ‖ ^ 3 := by ring
      _ ≤ CF ^ 2 / (R - ‖ξ‖) ^ 3 :=
        div_le_div_of_nonneg_left (sq_nonneg CF) (pow_pos hsub_pos 3)
          (pow_le_pow_left₀ (le_of_lt hsub_pos) hdist 3)
  have hnorm1 : ‖∫ y in (-R)..R, (A ((R : ℂ) + (y : ℂ) * Complex.I) - A ((-R : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      (2 * CF ^ 2 / (R - ‖ξ‖) ^ 3) * (2 * R) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
      (C := 2 * CF ^ 2 / (R - ‖ξ‖) ^ 3) (fun y _ => by
        have h1a : R ≤ ‖(R : ℂ) + (y : ℂ) * Complex.I‖ := by
          have := Complex.abs_re_le_norm ((R : ℂ) + (y : ℂ) * Complex.I)
          simp [abs_of_pos hR_pos] at this; exact this
        have h1b : R ≤ ‖(-R : ℂ) + (y : ℂ) * Complex.I‖ := by
          have := Complex.abs_re_le_norm ((-R : ℂ) + (y : ℂ) * Complex.I)
          simp [abs_of_pos hR_pos] at this; exact this
        calc
          ‖A ((R : ℂ) + (y : ℂ) * Complex.I) - A ((-R : ℂ) + (y : ℂ) * Complex.I)‖
              ≤ ‖A ((R : ℂ) + (y : ℂ) * Complex.I)‖ + ‖A ((-R : ℂ) + (y : ℂ) * Complex.I)‖ := norm_sub_le _ _
          _ ≤ CF ^ 2 / (R - ‖ξ‖) ^ 3 + CF ^ 2 / (R - ‖ξ‖) ^ 3 := add_le_add (hA_le _ h1a) (hA_le _ h1b)
          _ = 2 * CF ^ 2 / (R - ‖ξ‖) ^ 3 := by ring)
    simpa [sub_neg_eq_add, two_mul, abs_of_pos (by linarith : 0 < R + R)] using h1
  have hnorm2 : ‖∫ x in (-R)..R, (A ((x : ℂ) + (R : ℂ) * Complex.I) - A ((x : ℂ) + (-R : ℂ) * Complex.I))‖ ≤
      (2 * CF ^ 2 / (R - ‖ξ‖) ^ 3) * (2 * R) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
      (C := 2 * CF ^ 2 / (R - ‖ξ‖) ^ 3) (fun x _ => by
        have h1a : R ≤ ‖(x : ℂ) + (R : ℂ) * Complex.I‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + (R : ℂ) * Complex.I)
          simp [abs_of_pos hR_pos] at this; exact this
        have h1b : R ≤ ‖(x : ℂ) + (-R : ℂ) * Complex.I‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)
          simp [abs_of_pos hR_pos] at this
          simpa using this
        calc
          ‖A ((x : ℂ) + (R : ℂ) * Complex.I) - A ((x : ℂ) + (-R : ℂ) * Complex.I)‖
              ≤ ‖A ((x : ℂ) + (R : ℂ) * Complex.I)‖ + ‖A ((x : ℂ) + (-R : ℂ) * Complex.I)‖ := norm_sub_le _ _
          _ ≤ CF ^ 2 / (R - ‖ξ‖) ^ 3 + CF ^ 2 / (R - ‖ξ‖) ^ 3 := add_le_add (hA_le _ h1a) (hA_le _ h1b)
          _ = 2 * CF ^ 2 / (R - ‖ξ‖) ^ 3 := by ring)
    simpa [sub_neg_eq_add, two_mul, abs_of_pos (by linarith : 0 < R + R)] using h1
  calc
    ‖(∫ y in (-R)..R, (A ((R : ℂ) + (y : ℂ) * Complex.I) - A ((-R : ℂ) + (y : ℂ) * Complex.I))) +
        Complex.I * (∫ x in (-R)..R,
          (A ((x : ℂ) + (R : ℂ) * Complex.I) - A ((x : ℂ) + (-R : ℂ) * Complex.I)))‖
        ≤ ‖∫ y in (-R)..R, (A ((R : ℂ) + (y : ℂ) * Complex.I) - A ((-R : ℂ) + (y : ℂ) * Complex.I))‖ +
          ‖Complex.I * ∫ x in (-R)..R,
            (A ((x : ℂ) + (R : ℂ) * Complex.I) - A ((x : ℂ) + (-R : ℂ) * Complex.I))‖ := norm_add_le _ _
    _ = ‖∫ y in (-R)..R, (A ((R : ℂ) + (y : ℂ) * Complex.I) - A ((-R : ℂ) + (y : ℂ) * Complex.I))‖ +
          ‖∫ x in (-R)..R, (A ((x : ℂ) + (R : ℂ) * Complex.I) - A ((x : ℂ) + (-R : ℂ) * Complex.I))‖ := by
            rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ (2 * CF ^ 2 / (R - ‖ξ‖) ^ 3) * (2 * R) + (2 * CF ^ 2 / (R - ‖ξ‖) ^ 3) * (2 * R) :=
          (add_le_add hnorm1 hnorm2)
    _ = 8 * CF ^ 2 * R / (R - ‖ξ‖) ^ 3 := by ring
    _ ≤ 16 * CF ^ 2 * R / (R - ‖ξ‖) ^ 3 := by
          have hnn : 0 ≤ CF ^ 2 * R / (R - ‖ξ‖) ^ 3 :=
            div_nonneg (mul_nonneg (sq_nonneg CF) (le_of_lt hR_pos)) (pow_nonneg (by linarith) 3)
          have h8 : 8 * CF ^ 2 * R / (R - ‖ξ‖) ^ 3 = 8 * (CF ^ 2 * R / (R - ‖ξ‖) ^ 3) := by ring
          have h16 : 16 * CF ^ 2 * R / (R - ‖ξ‖) ^ 3 = 16 * (CF ^ 2 * R / (R - ‖ξ‖) ^ 3) := by ring
          linarith

end DualSmale.Proofs
end
end

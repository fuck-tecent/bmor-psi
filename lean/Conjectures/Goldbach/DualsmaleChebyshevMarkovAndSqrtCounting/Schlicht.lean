import Mathlib
/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/SchlichtAndKoebe.lean.
This version selects dependencies, reorganizes declarations and updates them for prover version 4.36.
-/

noncomputable section

namespace DualSmale.Proofs
open DualSmale Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Classical

private lemma s6_det_complex_mul_eq_norm_sq (a : ℂ) :
    (a • (1 : ℂ →L[ℝ] ℂ)).det = ‖a‖ ^ 2 := by
  have hmat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (a • (1 : ℂ →L[ℝ] ℂ)).toLinearMap =
      !![a.re, -a.im; a.im, a.re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, hmat, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

lemma s6_integral_image_holomorphic {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) (h : ℂ → ℝ) :
    ∫ w in f '' U, h w = ∫ z in U, ‖deriv f z‖ ^ 2 * h (f z) := by
  have hfd : ∀ z ∈ U, HasFDerivWithinAt f ((deriv f z) • (1 : ℂ →L[ℝ] ℂ)) U z := fun z hz =>
    (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt.complexToReal_fderiv.hasFDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hU.measurableSet hfd hinj h]
  refine MeasureTheory.setIntegral_congr_fun hU.measurableSet (fun z _ => ?_)
  rw [s6_det_complex_mul_eq_norm_sq, abs_of_nonneg (sq_nonneg _), smul_eq_mul]

lemma s6_integral_square_eq_iterated (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (h : ℂ → ℝ)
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
    refine MeasureTheory.setIntegral_congr_fun
      (by rw [hpre]; exact (isClosed_Icc.reProdIm isClosed_Icc).measurableSet) (fun z _ => ?_)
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

lemma s6_integral_square_swap (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (h : ℂ → ℝ)
    (hint : IntegrableOn h (Set.Icc a b ×ℂ Set.Icc c d) volume) :
    ∫ z in Set.Icc a b ×ℂ Set.Icc c d, h z =
      ∫ y in c..d, ∫ x in a..b, h ((x : ℂ) + (y : ℂ) * Complex.I) := by
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hpre : Complex.measurableEquivRealProd ⁻¹' (Set.Icc a b ×ˢ Set.Icc c d) =
      Set.Icc a b ×ℂ Set.Icc c d := rfl
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc a b ×ˢ Set.Icc c d) volume := by
    have hcomp := hmp.integrableOn_comp_preimage Complex.measurableEquivRealProd.measurableEmbedding
      (f := fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (s := Set.Icc a b ×ˢ Set.Icc c d)
    refine hcomp.mp ?_
    rw [hpre]
    refine hint.congr_fun (fun z _ => ?_) (isClosed_Icc.reProdIm isClosed_Icc).measurableSet
    simp [Complex.measurableEquivRealProd_apply, Complex.re_add_im]
  rw [s6_integral_square_eq_iterated a b c d hab hcd h hint]
  have hint_swap : Integrable (Function.uncurry fun (x y : ℝ) => h ((x : ℂ) + (y : ℂ) * Complex.I))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hint_prod.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simpa only [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hcd] using
    MeasureTheory.integral_integral_swap hint_swap

lemma s6_integral_annulus_polar {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (h : ℂ → ℝ) (hcont : ContinuousOn h {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂}) :
    ∫ z in {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}, h z =
      ∫ ρ in r₁..r₂, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ρ * h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let Φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  let S : Set (ℝ × ℝ) := Set.Ioo r₁ r₂ ×ˢ Set.Ioo 0 (2 * Real.pi)
  let A : Set ℂ := {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}
  let ray : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.im = 0}
  have hS_open : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
  have hΦ_inj : InjOn Φ S := by
    rintro ⟨ρ₁, θ₁⟩ h1 ⟨ρ₂, θ₂⟩ h2 heq
    have hρ₁ : 0 < ρ₁ := lt_trans hr₁ h1.1.1
    have hρ₂ : 0 < ρ₂ := lt_trans hr₁ h2.1.1
    have hnorm := congrArg norm heq
    simp only [Φ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ₁),
      Real.norm_of_nonneg (le_of_lt hρ₂), Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
    subst hnorm
    have hρ₁_ne : (ρ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ₁)
    have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) :=
      mul_left_cancel₀ hρ₁_ne heq
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hk_real : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat,
        mul_one, mul_zero, zero_mul, add_zero, sub_zero] at him
      linarith
    have hk0 : k = 0 := by
      have h1' : θ₁ ∈ Ioo 0 (2 * Real.pi) := h1.2
      have h2' : θ₂ ∈ Ioo 0 (2 * Real.pi) := h2.2
      have hlt : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith [h1'.1, h1'.2, h2'.1, h2'.2]
      have hgt : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [h1'.1, h1'.2, h2'.1, h2'.2]
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hk1 : (-1 : ℝ) < (k : ℝ) := by nlinarith
      have hk2 : (k : ℝ) < 1 := by nlinarith
      have hk1' : (-1 : ℤ) < k := by exact_mod_cast hk1
      have hk2' : k < (1 : ℤ) := by exact_mod_cast hk2
      omega
    subst hk0; simp at hk_real; exact Prod.ext rfl hk_real
  have hΦ_img : Φ '' S = A \ ray := by
    ext z; constructor
    · rintro ⟨⟨ρ, θ⟩, ⟨hρ, hθ⟩, rfl⟩
      have hρ_pos : 0 < ρ := lt_trans hr₁ hρ.1
      refine ⟨?_, ?_⟩
      · simp only [A, Φ, mem_ofPred_eq, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hρ_pos), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact ⟨hρ.1, hρ.2⟩
      · rintro ⟨hre, him⟩
        simp only [Φ, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero] at hre him
        have hsin0 : Real.sin θ = 0 := (mul_eq_zero.mp him).resolve_left (ne_of_gt hρ_pos)
        have hcos_nn : 0 ≤ Real.cos θ := nonneg_of_mul_nonneg_right hre hρ_pos
        have hθ_eq : θ = Real.pi := by
          obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
          have hk1 : (0 : ℝ) < (k : ℝ) := by nlinarith [hθ.1, Real.pi_pos]
          have hk2 : (k : ℝ) < 2 := by nlinarith [hθ.2, Real.pi_pos]
          have hk1' : (0 : ℤ) < k := by exact_mod_cast hk1
          have hk2' : k < (2 : ℤ) := by exact_mod_cast hk2
          have : k = 1 := by omega
          subst this; simpa using hk.symm
        rw [hθ_eq, Real.cos_pi] at hcos_nn; linarith
    · rintro ⟨⟨hz1, hz2⟩, hnotray⟩
      have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_trans hr₁ hz1)
      let θ : ℝ := if 0 < Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
      have harg_ne0 : Complex.arg z ≠ 0 := fun h0 => by
        apply hnotray
        have h1 := (Complex.arg_eq_zero_iff (z := z)).mp h0
        exact ⟨h1.1, h1.2⟩
      have hθ_mem : θ ∈ Ioo 0 (2 * Real.pi) := by
        dsimp [θ]
        split_ifs with hp
        · exact ⟨hp, lt_of_le_of_lt (Complex.arg_le_pi z) (by linarith [Real.pi_pos])⟩
        · have hneg : Complex.arg z < 0 := lt_of_le_of_ne (not_lt.mp hp) harg_ne0
          exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩
      refine ⟨(‖z‖, θ), ⟨⟨hz1, hz2⟩, hθ_mem⟩, ?_⟩
      dsimp [Φ, θ]
      split_ifs
      · exact Complex.norm_mul_exp_arg_mul_I z
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add,
          show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_two_pi_mul_I, mul_one]
        exact Complex.norm_mul_exp_arg_mul_I z
  have hray_zero : volume ray = 0 := by
    have hsub : ray ⊆ Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ {(0 : ℝ)}) := fun z hz => by
      simp [Complex.measurableEquivRealProd_apply, hz.2]
    refine measure_mono_null hsub ?_
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
      (MeasurableSet.univ.prod (MeasurableSet.singleton 0)).nullMeasurableSet]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hA_eq : ∫ z in A, h z = ∫ z in A \ ray, h z := by
    refine (MeasureTheory.setIntegral_congr_set ?_).symm
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (fun z hz => by simp at hz) measure_empty,
      measure_mono_null (fun z hz => by
        simp only [Set.mem_sdiff] at hz
        by_contra hnr; exact hz.2 ⟨hz.1, hnr⟩) hray_zero⟩
  let e : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  have hΦ_fderiv : ∀ p ∈ S,
      HasFDerivWithinAt Φ
        (((Complex.exp ((p.2 : ℂ) * Complex.I)) • (1 : ℂ →L[ℝ] ℂ)).comp
          (e.toContinuousLinearMap.comp
            (ContinuousLinearMap.prod
              (ContinuousLinearMap.fst ℝ ℝ ℝ)
              ((p.1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)))) S p := by
    intro p _
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q.1 : ℂ))
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => Complex.exp ((q.2 : ℂ) * Complex.I))
        ((Complex.exp ((p.2 : ℂ) * Complex.I) * Complex.I) •
          (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) p := by
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
          (Complex.exp ((p.2 : ℂ) * Complex.I) * Complex.I) p.2 := by
        simpa [Function.comp_def] using
          ((Complex.hasDerivAt_exp _).comp (p.2 : ℂ) ((hasDerivAt_id' (p.2 : ℂ)).mul_const Complex.I)).comp_ofReal
      have hfd := hexp.hasFDerivAt.comp p hasFDerivAt_snd
      refine hfd.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
      simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Complex.real_smul]; ring
    have hprod := h1.mul h2
    refine hprod.hasFDerivWithinAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
    have he_val : e (a, p.1 * b) = (a : ℂ) + ((p.1 * b : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · change a = ((a : ℂ) + ((p.1 * b : ℝ) : ℂ) * Complex.I).re; simp
      · change p.1 * b = ((a : ℂ) + ((p.1 * b : ℝ) : ℂ) * Complex.I).im; simp
    change (p.1 : ℂ) * ((Complex.exp ((p.2 : ℂ) * Complex.I) * Complex.I) * (b : ℂ)) +
        Complex.exp ((p.2 : ℂ) * Complex.I) * (a : ℂ) =
      Complex.exp ((p.2 : ℂ) * Complex.I) * e (a, p.1 * b)
    rw [he_val]; push_cast; ring
  have hdet : ∀ p ∈ S,
      |((((Complex.exp ((p.2 : ℂ) * Complex.I)) • (1 : ℂ →L[ℝ] ℂ)).comp
        (e.toContinuousLinearMap.comp
          (ContinuousLinearMap.prod
            (ContinuousLinearMap.fst ℝ ℝ ℝ)
            ((p.1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)))).comp e.symm.toContinuousLinearMap).det| = p.1 := by
    intro p hp
    have hρ_pos : 0 < p.1 := lt_trans hr₁ hp.1.1
    set D : ℂ →L[ℝ] ℂ := e.toContinuousLinearMap.comp
      ((ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
        ((p.1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)).comp e.symm.toContinuousLinearMap)
    have hD_det : D.det = p.1 := by
      have hmat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI D.toLinearMap =
          !![1, 0; 0, p.1] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [D, e, LinearMap.toMatrix_apply, Complex.basisOneI]
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, hmat, Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hcomp_eq :
        (((Complex.exp ((p.2 : ℂ) * Complex.I)) • (1 : ℂ →L[ℝ] ℂ)).comp
          (e.toContinuousLinearMap.comp
            (ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
              ((p.1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)))).comp e.symm.toContinuousLinearMap =
        ((Complex.exp ((p.2 : ℂ) * Complex.I)) • (1 : ℂ →L[ℝ] ℂ)).comp D := by
      ext z; simp [D]
    rw [hcomp_eq]
    change |LinearMap.det (((Complex.exp ((p.2 : ℂ) * Complex.I)) • (1 : ℂ →L[ℝ] ℂ)).toLinearMap.comp D.toLinearMap)| = p.1
    rw [LinearMap.det_comp, ← ContinuousLinearMap.det, ← ContinuousLinearMap.det,
      s6_det_complex_mul_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul, hD_det, abs_of_pos hρ_pos]
  -- Pull back from `S` via `e : ℝ × ℝ ≃ ℂ` to apply `integral_image_eq_integral_abs_det_fderiv_smul`!
  let Ψ : ℂ → ℂ := Φ ∘ e.symm
  have hΨ_img : Ψ '' (e '' S) = A \ ray := by
    rw [← Set.image_comp, show Ψ ∘ e = Φ from by ext p; simp [Ψ], hΦ_img]
  have hΨ_inj : InjOn Ψ (e '' S) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ heq
    have h1 : Φ p₁ = Φ p₂ := by simpa [Ψ] using heq
    rw [hΦ_inj hp₁ hp₂ h1]
  have heS_open : IsOpen (e '' S) := e.toHomeomorph.isOpenMap S hS_open
  let LΨ : ℂ → (ℂ →L[ℝ] ℂ) := fun z =>
    (((Complex.exp (((e.symm z).2 : ℂ) * Complex.I)) • (1 : ℂ →L[ℝ] ℂ)).comp
      (e.toContinuousLinearMap.comp
        (ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
          (((e.symm z).1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)))).comp e.symm.toContinuousLinearMap
  have hΨ_fderiv : ∀ z ∈ e '' S, HasFDerivWithinAt Ψ (LΨ z) (e '' S) z := by
    rintro _ ⟨p, hp, rfl⟩
    have hmaps : MapsTo e.symm (e '' S) S := by
      rintro _ ⟨q, hq, rfl⟩; simpa using hq
    have hfd := (hΦ_fderiv p hp).comp (e p) (e.symm.hasFDerivAt.hasFDerivWithinAt (s := e '' S)) hmaps
    simpa [Ψ, LΨ] using hfd
  rw [hA_eq, ← hΨ_img]
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume heS_open.measurableSet hΨ_fderiv hΨ_inj h]
  have heS_pre : e '' S = Complex.measurableEquivRealProd ⁻¹' S := by
    ext z; constructor
    · rintro ⟨p, hp, rfl⟩; simpa [e, Complex.measurableEquivRealProd_apply] using hp
    · intro hz; refine ⟨Complex.measurableEquivRealProd z, hz, ?_⟩
      change Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z) = z
      exact Complex.equivRealProdCLM.symm_apply_apply z
  rw [heS_pre]
  -- Directly rewrite via `Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb`!
  have hrew : (∫ z in Complex.measurableEquivRealProd ⁻¹' S, |(LΨ z).det| • h (Ψ z)) =
      ∫ p in S, p.1 * h (Φ p) := by
    have h1 := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ => |(LΨ (e p)).det| • h (Φ p)) S
    have heq_f : ∀ z, |(LΨ z).det| • h (Ψ z) =
        |(LΨ (e (Complex.measurableEquivRealProd z))).det| • h (Φ (Complex.measurableEquivRealProd z)) := fun z => by
      have hz_eq : e (Complex.measurableEquivRealProd z) = z :=
        Complex.equivRealProdCLM.symm_apply_apply z
      rw [hz_eq]; rfl
    simp_rw [heq_f]
    rw [h1]
    refine MeasureTheory.setIntegral_congr_fun hS_open.measurableSet (fun p hp => ?_)
    have hdet_eq : |(LΨ (e p)).det| = p.1 := by
      have hclm : LΨ (e p) =
          (((Complex.exp ((p.2 : ℂ) * Complex.I)) • (1 : ℂ →L[ℝ] ℂ)).comp
            (e.toContinuousLinearMap.comp
              (ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
                ((p.1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)))).comp e.symm.toContinuousLinearMap := by
        ext z; simp [LΨ]
      rw [hclm, hdet p hp]
    rw [smul_eq_mul, hdet_eq]
  rw [hrew]
  have hint_S : IntegrableOn (fun p : ℝ × ℝ => p.1 * h (Φ p)) S (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hcomp_cont : ContinuousOn (fun p : ℝ × ℝ => p.1 * h (Φ p)) (Icc r₁ r₂ ×ˢ Icc 0 (2 * Real.pi)) := by
      refine continuousOn_fst.mul (hcont.comp
        ((Complex.continuous_ofReal.comp continuous_fst).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).continuousOn ?_)
      rintro ⟨ρ, θ⟩ ⟨hρ, _⟩
      have hρ_pos : 0 < ρ := lt_of_lt_of_le hr₁ hρ.1
      dsimp only [Φ]
      simp only [Set.mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hρ
    exact (hcomp_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint_S]
  have hIoo_Ioc : ∀ {a b : ℝ} (f : ℝ → ℝ), ∫ x in Ioo a b, f x = ∫ x in Ioc a b, f x :=
    fun f => MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc
  simp_rw [hIoo_Ioc, ← intervalIntegral.integral_of_le (le_of_lt hr₁₂),
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  rfl

def s6Cutoff (a b r : ℝ) : ℝ :=
  if r ≤ a then 1
  else if b ≤ r then 0
  else let t := (r - a) / (b - a); 1 - 3 * t ^ 2 + 2 * t ^ 3

def s6CutoffDeriv (a b r : ℝ) : ℝ :=
  if r ≤ a then 0
  else if b ≤ r then 0
  else let t := (r - a) / (b - a); (-6 * t + 6 * t ^ 2) / (b - a)

lemma s6Cutoff_bounds {a b : ℝ} (_hab : a < b) (r : ℝ) :
    0 ≤ s6Cutoff a b r ∧ s6Cutoff a b r ≤ 1 := by
  dsimp [s6Cutoff]
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · push Not at h1 h2
    set t := (r - a) / (b - a)
    have ht0 : 0 < t := div_pos (by linarith) (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hlo : 1 - 3 * t ^ 2 + 2 * t ^ 3 = (1 - t) ^ 2 * (1 + 2 * t) := by ring
    have hhi : 1 - (1 - 3 * t ^ 2 + 2 * t ^ 3) = t ^ 2 * (3 - 2 * t) := by ring
    constructor <;> nlinarith

lemma s6CutoffDeriv_nonpos {a b : ℝ} (_hab : a < b) (r : ℝ) :
    s6CutoffDeriv a b r ≤ 0 := by
  dsimp [s6CutoffDeriv]
  split_ifs with h1 h2
  · exact le_rfl
  · exact le_rfl
  · push Not at h1 h2
    set t := (r - a) / (b - a)
    have ht0 : 0 < t := div_pos (by linarith) (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hnum : -6 * t + 6 * t ^ 2 ≤ 0 := by nlinarith
    exact div_nonpos_of_nonpos_of_nonneg hnum (by linarith)

lemma s6Cutoff_hasDerivAt {a b : ℝ} (hab : a < b) (r : ℝ) :
    HasDerivAt (s6Cutoff a b) (s6CutoffDeriv a b r) r := by
  let p : ℝ → ℝ := fun x => 1 - 3 * ((x - a) / (b - a)) ^ 2 + 2 * ((x - a) / (b - a)) ^ 3
  let p' : ℝ → ℝ := fun x => (-6 * ((x - a) / (b - a)) + 6 * ((x - a) / (b - a)) ^ 2) / (b - a)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
  have hp_deriv : ∀ x : ℝ, HasDerivAt p (p' x) x := fun x => by
    have ht : HasDerivAt (fun y : ℝ => (y - a) / (b - a)) (1 / (b - a)) x := by
      simpa using ((hasDerivAt_id x).sub_const a).div_const (b - a)
    have h1 := ((hasDerivAt_const x (1 : ℝ)).sub ((ht.pow 2).const_mul 3)).add ((ht.pow 3).const_mul 2)
    convert h1 using 1
    dsimp [p']; field_simp [hba]; ring
  have hpa : p a = 1 := by dsimp [p]; simp
  have hpb : p b = 0 := by dsimp [p]; rw [div_self hba]; ring
  have hp'a : p' a = 0 := by dsimp [p']; simp
  have hp'b : p' b = 0 := by dsimp [p']; rw [div_self hba]; ring
  have hasDeriv_of_Iic_Ici : ∀ (f : ℝ → ℝ) (d x : ℝ),
      HasDerivWithinAt f d (Iic x) x → HasDerivWithinAt f d (Ici x) x → HasDerivAt f d x := by
    intro f d x hL hR
    rw [hasDerivAt_iff_tendsto_slope]
    rw [hasDerivWithinAt_iff_tendsto_slope] at hL hR
    have hunion : (Iic x \ {x}) ∪ (Ici x \ {x}) = ({x} : Set ℝ)ᶜ := by
      ext y; simp only [mem_union, Set.mem_sdiff, mem_Iic, mem_Ici, mem_singleton_iff, mem_compl_iff]
      constructor
      · rintro (⟨_, hne⟩ | ⟨_, hne⟩) <;> exact hne
      · intro hne; rcases le_total y x with h | h <;> [exact Or.inl ⟨h, hne⟩; exact Or.inr ⟨h, hne⟩]
    have hsup := hL.sup hR
    rw [← nhdsWithin_union, hunion] at hsup
    exact hsup
  rcases lt_trichotomy r a with hra | rfl | hra
  · have hev : s6Cutoff a b =ᶠ[𝓝 r] fun _ => 1 :=
      Filter.eventually_of_mem (Iio_mem_nhds hra) (fun x hx => by simp [s6Cutoff, le_of_lt (Set.mem_Iio.mp hx)])
    have hd : s6CutoffDeriv a b r = 0 := by simp [s6CutoffDeriv, le_of_lt hra]
    rw [hd]; exact (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq hev
  · rw [show s6CutoffDeriv r b r = 0 by simp [s6CutoffDeriv]]
    refine hasDeriv_of_Iic_Ici (s6Cutoff r b) 0 r ?_ ?_
    · have hev : s6Cutoff r b =ᶠ[𝓝[≤] r] fun _ => 1 :=
        Filter.eventually_of_mem self_mem_nhdsWithin (fun x hx => by simp [s6Cutoff, Set.mem_Iic.mp hx])
      exact (hasDerivAt_const r (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [s6Cutoff])
    · have hev : s6Cutoff r b =ᶠ[𝓝[≥] r] p := by
        filter_upwards [Ico_mem_nhdsGE hab] with x hx
        by_cases hxa : x = r
        · subst hxa; simp [s6Cutoff, hpa]
        · simp [s6Cutoff, not_le.mpr (lt_of_le_of_ne hx.1 (Ne.symm hxa)), not_le.mpr hx.2, p]
      have h1 : HasDerivWithinAt p 0 (Ici r) r := by simpa [hp'a] using (hp_deriv r).hasDerivWithinAt
      exact h1.congr_of_eventuallyEq hev (by simp [s6Cutoff, hpa])
  · rcases lt_trichotomy r b with hrb | rfl | hrb
    · have hev : s6Cutoff a b =ᶠ[𝓝 r] p :=
        Filter.eventually_of_mem (Ioo_mem_nhds hra hrb) (fun x hx => by
          simp [s6Cutoff, not_le.mpr hx.1, not_le.mpr hx.2, p])
      have hd : s6CutoffDeriv a b r = p' r := by
        simp [s6CutoffDeriv, not_le.mpr hra, not_le.mpr hrb, p']
      rw [hd]; exact (hp_deriv r).congr_of_eventuallyEq hev
    · rw [show s6CutoffDeriv a r r = 0 by simp [s6CutoffDeriv]]
      refine hasDeriv_of_Iic_Ici (s6Cutoff a r) 0 r ?_ ?_
      · have hev : s6Cutoff a r =ᶠ[𝓝[≤] r] p := by
          filter_upwards [Ioc_mem_nhdsLE hab] with x hx
          by_cases hxb : x = r
          · subst hxb; simp [s6Cutoff, not_le.mpr hab, hpb]
          · simp [s6Cutoff, not_le.mpr hx.1, not_le.mpr (lt_of_le_of_ne hx.2 hxb), p]
        have h1 : HasDerivWithinAt p 0 (Iic r) r := by simpa [hp'b] using (hp_deriv r).hasDerivWithinAt
        exact h1.congr_of_eventuallyEq hev (by simp [s6Cutoff, not_le.mpr hab, hpb])
      · have hev : s6Cutoff a r =ᶠ[𝓝[≥] r] fun _ => 0 :=
          Filter.eventually_of_mem self_mem_nhdsWithin (fun x hx => by
            simp [s6Cutoff, not_le.mpr (lt_of_lt_of_le hab (Set.mem_Ici.mp hx)), Set.mem_Ici.mp hx])
        exact (hasDerivAt_const r (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hev
          (by simp [s6Cutoff, not_le.mpr hab])
    · have hev : s6Cutoff a b =ᶠ[𝓝 r] fun _ => 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hrb) (fun x hx => by
          simp [s6Cutoff, not_le.mpr (lt_trans hab (Set.mem_Ioi.mp hx)), le_of_lt (Set.mem_Ioi.mp hx)])
      have hd : s6CutoffDeriv a b r = 0 := by
        simp [s6CutoffDeriv, not_le.mpr hra, le_of_lt hrb]
      rw [hd]; exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev

lemma s6CutoffDeriv_continuous {a b : ℝ} (hab : a < b) :
    Continuous (s6CutoffDeriv a b) := by
  let p' : ℝ → ℝ := fun x => (-6 * ((x - a) / (b - a)) + 6 * ((x - a) / (b - a)) ^ 2) / (b - a)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
  have hp'_cont : Continuous p' := by dsimp [p']; fun_prop
  have h1 : ContinuousOn (s6CutoffDeriv a b) (Iic a) :=
    (continuousOn_const (c := (0 : ℝ))).congr (fun x hx => by simp [s6CutoffDeriv, Set.mem_Iic.mp hx])
  have h2 : ContinuousOn (s6CutoffDeriv a b) (Icc a b) :=
    hp'_cont.continuousOn.congr (fun x hx => by
      dsimp [s6CutoffDeriv]
      by_cases hxa : x ≤ a
      · have heq : x = a := le_antisymm hxa hx.1
        subst heq; simp [p']
      · by_cases hxb : b ≤ x
        · have heq : x = b := le_antisymm hx.2 hxb
          subst heq; simp [p', div_self hba]
        · simp [p', hxa, hxb])
  have h3 : ContinuousOn (s6CutoffDeriv a b) (Ici b) :=
    (continuousOn_const (c := (0 : ℝ))).congr (fun x hx => by
      simp [s6CutoffDeriv, not_le.mpr (lt_of_lt_of_le hab hx), Set.mem_Ici.mp hx])
  have h12 : ContinuousOn (s6CutoffDeriv a b) (Iic b) := by
    have heq : Iic b = Iic a ∪ Icc a b := by
      ext x; simp only [mem_Iic, mem_union, mem_Icc]; constructor
      · intro hx; rcases le_total x a with h | h <;> [exact Or.inl h; exact Or.inr ⟨h, hx⟩]
      · rintro (h | h); exact le_trans h (le_of_lt hab); exact h.2
    rw [heq]; exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
  have hall : ContinuousOn (s6CutoffDeriv a b) univ := by
    have heq : (univ : Set ℝ) = Iic b ∪ Ici b := by
      ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Ici, true_iff]; exact le_total x b
    rw [heq]; exact h12.union_of_isClosed h3 isClosed_Iic isClosed_Ici
  exact continuousOn_univ.mp hall

private lemma circle_l2_ge_center {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    2 * Real.pi * ‖F 0‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 := by
  have hmean : (2 * Real.pi : ℂ) * F 0 =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    have hcauchy := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      countable_empty (Metric.mem_ball_self hr0) (hF.continuousOn.mono (Metric.closedBall_subset_ball hr1))
      (fun z hz => hF.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (le_of_lt hr1) hz.1)))
    have hci : (∮ z in C(0, r), (z - 0)⁻¹ • F z) =
        Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      simp only [circleIntegral, deriv_circleMap, circleMap, zero_add, sub_zero, smul_eq_mul]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr0)
      have he : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      field_simp [hrc, he]
    rw [hci] at hcauchy
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have h2piI : (2 * Real.pi * Complex.I : ℂ) * F 0 =
        Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      simpa [smul_eq_mul] using hcauchy.symm
    exact mul_left_cancel₀ hI (by linear_combination h2piI)
  have hcont : Continuous (fun θ : ℝ => F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
    hF.continuousOn.comp_continuous
      (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
      (fun θ => by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hr0), Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1)
  have hnonneg : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - F 0‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)
  have hexpand : ∀ θ : ℝ,
      ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - F 0‖ ^ 2 =
        ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 + ‖F 0‖ ^ 2 -
          2 * (star (F 0) * F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := by
    intro θ
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hint1 : IntervalIntegrable (fun θ => ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2)
      volume 0 (2 * Real.pi) := (hcont.norm.pow 2).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun _ : ℝ => ‖F 0‖ ^ 2) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hint3 : IntervalIntegrable
      (fun θ => 2 * (star (F 0) * F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re)
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul hcont))).intervalIntegrable _ _
  have hcross : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (star (F 0) * F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re) =
      2 * Real.pi * ‖F 0‖ ^ 2 := by
    have hint_f : IntervalIntegrable (fun θ : ℝ => star (F 0) * F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        volume 0 (2 * Real.pi) :=
      ((continuous_const (y := star (F 0))).mul hcont).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have hre_int := Complex.reCLM.intervalIntegral_comp_comm hint_f
    have hconst_mul := intervalIntegral.integral_const_mul (μ := volume) (star (F 0))
      (fun θ : ℝ => F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (a := 0) (b := 2 * Real.pi)
    change ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.reCLM (star (F 0) * F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) = _
    rw [hre_int, hconst_mul, ← hmean]
    have hmul : star (F 0) * ((2 * Real.pi : ℂ) * F 0) = (((2 * Real.pi * ‖F 0‖ ^ 2 : ℝ) : ℂ)) := by
      rw [mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      push_cast; ring
    rw [hmul, Complex.reCLM_apply, Complex.ofReal_re]
  have hstep : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - F 0‖ ^ 2) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) +
        2 * Real.pi * ‖F 0‖ ^ 2 - 2 * (2 * Real.pi * ‖F 0‖ ^ 2) := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_sub (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul, hcross]
  linarith

lemma circle_re_star_mul_z_deriv_ge {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    2 * Real.pi * ‖deriv h 0‖ ^ 2 * ρ ^ 2 ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (star (h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := by
  let w : ℝ → ℝ → ℂ := fun r θ =>
    star (h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
      ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      deriv h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  let ψ : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), (w r θ).re
  have hh'_diff : DifferentiableOn ℂ (deriv h) (Metric.ball 0 1) := hh.deriv Metric.isOpen_ball
  have hh''_diff : DifferentiableOn ℂ (deriv (deriv h)) (Metric.ball 0 1) := hh'_diff.deriv Metric.isOpen_ball
  -- Pointwise identity: `∂_r (Re w) = 2 * r * ‖h'(r e^{iθ})‖² + (1 / r) * ∂_θ (Im w)` for `r ∈ (0, 1)`!
  have hw_deriv_r : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ θ : ℝ,
      HasDerivAt (fun t : ℝ => (w t θ).re)
        (2 * r * ‖deriv h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 +
          r⁻¹ * ((star (h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (Complex.I * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              (deriv h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
                ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                  deriv (deriv h) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) -
            Complex.I * star (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              deriv h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
              (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                deriv h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).im)) r := by
    intro r hr θ
    set eθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    set z : ℂ := (r : ℂ) * eθ
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hr.1), Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2
    have hpath : HasDerivAt (fun t : ℝ => (t : ℂ) * eθ) eθ r := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const eθ
    have hh_r : HasDerivAt (fun t : ℝ => h ((t : ℂ) * eθ)) (deriv h z * eθ) r := by
      have h1 := ((hh.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r hpath
      exact h1.congr_deriv (by change eθ * deriv h z = deriv h z * eθ; ring)
    have hstar_r : HasDerivAt (fun t : ℝ => star (h ((t : ℂ) * eθ))) (star (deriv h z * eθ)) r := by
      simpa [Function.comp_def, Complex.star_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r hh_r
    have hh'_r : HasDerivAt (fun t : ℝ => deriv h ((t : ℂ) * eθ)) (deriv (deriv h) z * eθ) r := by
      have h1 := ((hh'_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r hpath
      exact h1.congr_deriv (by change eθ * deriv (deriv h) z = deriv (deriv h) z * eθ; ring)
    have hzf'_r : HasDerivAt (fun t : ℝ => ((t : ℂ) * eθ) * deriv h ((t : ℂ) * eθ))
        (eθ * deriv h z + z * (deriv (deriv h) z * eθ)) r := hpath.fun_mul hh'_r
    have hw_r : HasDerivAt (fun t : ℝ => w t θ)
        (star (deriv h z * eθ) * (z * deriv h z) +
          star (h z) * (eθ * deriv h z + z * (deriv (deriv h) z * eθ))) r := by
      have h1 := hstar_r.fun_mul hzf'_r
      simpa [w, z, eθ, mul_assoc] using h1
    have hre_r : HasDerivAt (fun t : ℝ => (w t θ).re)
        (star (deriv h z * eθ) * (z * deriv h z) +
          star (h z) * (eθ * deriv h z + z * (deriv (deriv h) z * eθ))).re r := by
      simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hw_r
    convert hre_r using 1
    have hre_term1 : (star (deriv h z * eθ) * (z * deriv h z)).re = r * ‖deriv h z‖ ^ 2 := by
      have h1 : star (deriv h z * eθ) * (z * deriv h z) = (r : ℂ) * (star (deriv h z) * deriv h z) := by
        have he_mul : star eθ * eθ = 1 := by
          dsimp [eθ]; rw [Complex.conj_mul', Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_pow]
        rw [star_mul']
        dsimp only [z]
        calc star (deriv h ((r : ℂ) * eθ)) * star eθ * ((r : ℂ) * eθ * deriv h ((r : ℂ) * eθ))
            = (r : ℂ) * (star eθ * eθ) * (star (deriv h ((r : ℂ) * eθ)) * deriv h ((r : ℂ) * eθ)) := by ring
          _ = (r : ℂ) * (star (deriv h ((r : ℂ) * eθ)) * deriv h ((r : ℂ) * eθ)) := by rw [he_mul, mul_one]
      rw [h1, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hre_term2 : (Complex.I * star (z * deriv h z) * (z * deriv h z)).im = r ^ 2 * ‖deriv h z‖ ^ 2 := by
      have h1 : star (z * deriv h z) * (z * deriv h z) = ((r ^ 2 * ‖deriv h z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, norm_mul, mul_pow,
          show ‖z‖ = r by dsimp [z, eθ]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr.1),
            Complex.norm_exp_ofReal_mul_I, mul_one]]
      rw [mul_assoc, h1, Complex.I_mul_im, Complex.ofReal_re]
    have hre_term3 : (star (h z) * (Complex.I * z * (deriv h z + z * deriv (deriv h) z))).im =
        r * (star (h z) * (eθ * deriv h z + z * (deriv (deriv h) z * eθ))).re := by
      have h1 : star (h z) * (Complex.I * z * (deriv h z + z * deriv (deriv h) z)) =
          Complex.I * ((r : ℂ) * (star (h z) * (eθ * deriv h z + z * (deriv (deriv h) z * eθ)))) := by
        dsimp [z]; ring
      rw [h1, Complex.I_mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [Complex.add_re, hre_term1, Complex.sub_im, hre_term3, hre_term2]
    field_simp [ne_of_gt hr.1]
    ring
  -- Also the `θ`-derivative of `Im (w r θ)` is precisely that second bracket!
  have hw_deriv_θ : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ θ : ℝ,
      HasDerivAt (fun φ : ℝ => (w r φ).im)
        (star (h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (Complex.I * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              (deriv h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
                ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                  deriv (deriv h) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) -
          Complex.I * star (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              deriv h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              deriv h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).im θ := by
    intro r hr θ
    set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hr.1), Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2
    have hpath : HasDerivAt (fun φ : ℝ => (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) (Complex.I * z) θ := by
      have h1 : HasDerivAt (fun φ : ℝ => Complex.exp ((φ : ℂ) * Complex.I))
          (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
        simpa [Function.comp_def] using
          ((Complex.hasDerivAt_exp _).comp (θ : ℂ) ((hasDerivAt_id' (θ : ℂ)).mul_const Complex.I)).comp_ofReal
      convert h1.const_mul (r : ℂ) using 1
      dsimp [z]; ring
    have hh_θ : HasDerivAt (fun φ : ℝ => h ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
        (deriv h z * (Complex.I * z)) θ := by
      have h1 := ((hh.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hpath
      exact h1.congr_deriv (by change (Complex.I * z) * deriv h z = deriv h z * (Complex.I * z); ring)
    have hstar_θ : HasDerivAt (fun φ : ℝ => star (h ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))))
        (-Complex.I * star (z * deriv h z)) θ := by
      have h1 := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt θ hh_θ
      refine h1.congr_deriv ?_
      change starRingEnd ℂ (deriv h z * (Complex.I * z)) = -Complex.I * star (z * deriv h z)
      simp only [Complex.star_def, map_mul, Complex.conj_I]; ring
    have hh'_θ : HasDerivAt (fun φ : ℝ => deriv h ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
        (deriv (deriv h) z * (Complex.I * z)) θ := by
      have h1 := ((hh'_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hpath
      exact h1.congr_deriv (by change (Complex.I * z) * deriv (deriv h) z = deriv (deriv h) z * (Complex.I * z); ring)
    have hzf'_θ : HasDerivAt (fun φ : ℝ => ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
        deriv h ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
        (Complex.I * z * (deriv h z + z * deriv (deriv h) z)) θ := by
      convert hpath.fun_mul hh'_θ using 1; ring
    have hw_θ := hstar_θ.fun_mul hzf'_θ
    have him_θ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hw_θ
    have hfn_eq : (fun φ : ℝ => (w r φ).im) =
        Complex.imCLM ∘ fun φ : ℝ =>
          star (h ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) *
            (((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
              deriv h ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) := by
      ext φ; simp [w, mul_assoc]
    rw [hfn_eq]
    refine him_θ.congr_deriv ?_
    simp only [Complex.imCLM_apply]; congr 1; ring
  -- Apply 1D FTC + Fubini on `[ε, ρ] × [0, 2π]` for every `ε ∈ (0, ρ)` and let `ε ↓ 0`!
  set D_fun : ℝ → ℝ → ℝ := fun t θ =>
    (star (deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I)) *
      (((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) +
      star (h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
        (Complex.exp ((θ : ℂ) * Complex.I) * deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
          ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (deriv (deriv h) ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.exp ((θ : ℂ) * Complex.I)))).re
  have hD_cont : ContinuousOn (fun p : ℝ × ℝ => D_fun p.1 p.2) (Icc 0 ρ ×ˢ Icc 0 (2 * Real.pi)) := by
    have hz_cont : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Icc 0 ρ ×ˢ Icc 0 (2 * Real.pi)) :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
    have hz_maps : MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Icc 0 ρ ×ˢ Icc 0 (2 * Real.pi)) (Metric.ball 0 1) := fun p hp => by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hp.1.1, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact lt_of_le_of_lt hp.1.2 hρ1
    have h1 := hh.continuousOn.comp hz_cont hz_maps
    have h2 := hh'_diff.continuousOn.comp hz_cont hz_maps
    have h3 := hh''_diff.continuousOn.comp hz_cont hz_maps
    have he : ContinuousOn (fun p : ℝ × ℝ => Complex.exp ((p.2 : ℂ) * Complex.I))
        (Icc 0 ρ ×ˢ Icc 0 (2 * Real.pi)) :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
    exact Complex.continuous_re.continuousOn.comp
      (((Complex.continuous_conj.continuousOn.comp (h2.mul he) (mapsTo_univ _ _)).mul (hz_cont.mul h2)).add
        ((Complex.continuous_conj.continuousOn.comp h1 (mapsTo_univ _ _)).mul
          ((he.mul h2).add (hz_cont.mul (h3.mul he))))) (mapsTo_univ _ _)
  have hw_deriv_D : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ θ : ℝ, HasDerivAt (fun s : ℝ => (w s θ).re) (D_fun t θ) t := by
    intro t ht θ
    set eθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    set z : ℂ := (t : ℂ) * eθ
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt ht.1), Complex.norm_exp_ofReal_mul_I, mul_one]; exact ht.2
    have hpath : HasDerivAt (fun s : ℝ => (s : ℂ) * eθ) eθ t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const eθ
    have hh_r : HasDerivAt (fun s : ℝ => h ((s : ℂ) * eθ)) (deriv h z * eθ) t := by
      have h1 := ((hh.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hpath
      exact h1.congr_deriv (by change eθ * deriv h z = deriv h z * eθ; ring)
    have hstar_r : HasDerivAt (fun s : ℝ => star (h ((s : ℂ) * eθ))) (star (deriv h z * eθ)) t := by
      simpa [Function.comp_def, Complex.star_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hh_r
    have hh'_r : HasDerivAt (fun s : ℝ => deriv h ((s : ℂ) * eθ)) (deriv (deriv h) z * eθ) t := by
      have h1 := ((hh'_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hpath
      exact h1.congr_deriv (by change eθ * deriv (deriv h) z = deriv (deriv h) z * eθ; ring)
    have hzf'_r : HasDerivAt (fun s : ℝ => ((s : ℂ) * eθ) * deriv h ((s : ℂ) * eθ))
        (eθ * deriv h z + z * (deriv (deriv h) z * eθ)) t := hpath.fun_mul hh'_r
    have hw_r : HasDerivAt (fun s : ℝ => w s θ)
        (star (deriv h z * eθ) * (z * deriv h z) +
          star (h z) * (eθ * deriv h z + z * (deriv (deriv h) z * eθ))) t := by
      simpa [w, z, eθ, mul_assoc] using hstar_r.fun_mul hzf'_r
    simpa [D_fun, z, eθ, Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw_r
  have hD_eq_split : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ θ : ℝ,
      D_fun t θ = 2 * t * ‖deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 +
        t⁻¹ * (star (h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          (Complex.I * ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                deriv (deriv h) ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) -
          Complex.I * star (((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).im := fun t ht θ =>
    (hw_deriv_D t ht θ).unique (hw_deriv_r t ht θ)
  have hstep_eps : ∀ ε : ℝ, 0 < ε → ε < ρ →
      2 * Real.pi * ‖deriv h 0‖ ^ 2 * (ρ ^ 2 - ε ^ 2) ≤ ψ ρ - ψ ε := by
    intro ε hε0 hερ
    have hint_D : IntegrableOn (fun p : ℝ × ℝ => D_fun p.1 p.2) (Icc ε ρ ×ˢ Icc 0 (2 * Real.pi)) volume :=
      (hD_cont.mono (Set.prod_mono (Icc_subset_Icc_left (le_of_lt hε0)) Subset.rfl)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have hftc_t : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        ∫ t in ε..ρ, D_fun t θ = (w ρ θ).re - (w ε θ).re := fun θ hθ => by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => (w s θ).re) (f' := fun t => D_fun t θ)
        (fun t ht => ?_) ?_
      · rw [Set.uIcc_of_le (le_of_lt hερ)] at ht
        exact hw_deriv_D t ⟨lt_of_lt_of_le hε0 ht.1, lt_of_le_of_lt ht.2 hρ1⟩ θ
      · refine (hD_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun t ht => ⟨⟨le_trans (le_of_lt hε0) (Set.mem_Icc.mp ht).1, (Set.mem_Icc.mp ht).2⟩, hθ⟩)).intervalIntegrable_of_Icc (le_of_lt hερ)
    have hw_cont : ∀ r ∈ Icc (0 : ℝ) ρ, Continuous (fun θ : ℝ => (w r θ).re) := fun r hr => by
      have hz_c : Continuous (fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
      have hz_m : ∀ θ : ℝ, (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := fun θ => by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.1, Complex.norm_exp_ofReal_mul_I, mul_one]; exact lt_of_le_of_lt hr.2 hρ1
      exact Complex.continuous_re.comp (((Complex.continuous_conj.comp (hh.continuousOn.comp_continuous hz_c hz_m)).mul hz_c).mul
        (hh'_diff.continuousOn.comp_continuous hz_c hz_m))
    have hdiff_ψ : ψ ρ - ψ ε = ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t in ε..ρ, D_fun t θ := by
      dsimp [ψ]
      rw [← intervalIntegral.integral_sub
        ((hw_cont ρ ⟨le_of_lt hρ0, le_rfl⟩).intervalIntegrable _ _)
        ((hw_cont ε ⟨le_of_lt hε0, le_of_lt hερ⟩).intervalIntegrable _ _)]
      refine (intervalIntegral.integral_congr (fun θ hθ => ?_)).symm
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
      exact hftc_t θ hθ
    have hswap : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t in ε..ρ, D_fun t θ) =
        ∫ t in ε..ρ, ∫ θ in (0 : ℝ)..(2 * Real.pi), D_fun t θ := by
      have hint_swap : Integrable (Function.uncurry D_fun)
          ((volume.restrict (Ioc ε ρ)).prod (volume.restrict (Ioc 0 (2 * Real.pi)))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact hint_D.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      simpa only [← intervalIntegral.integral_of_le (le_of_lt hερ),
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using
        (MeasureTheory.integral_integral_swap hint_swap).symm
    have hinner_ge : ∀ t ∈ Icc ε ρ,
        4 * Real.pi * ‖deriv h 0‖ ^ 2 * t ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), D_fun t θ := by
      intro t ht
      have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hε0 ht.1, lt_of_le_of_lt ht.2 hρ1⟩
      have hz_c : Continuous (fun θ : ℝ => (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
      have hz_m : ∀ θ : ℝ, (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := fun θ => by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt ht_oo.1), Complex.norm_exp_ofReal_mul_I, mul_one]; exact ht_oo.2
      have hterm1_cont : Continuous (fun θ : ℝ => 2 * t * ‖deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) :=
        continuous_const.mul ((hh'_diff.continuousOn.comp_continuous hz_c hz_m).norm.pow 2)
      let g_θ : ℝ → ℝ := fun θ =>
        (star (h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          (Complex.I * ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                deriv (deriv h) ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) -
          Complex.I * star (((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).im
      have hgθ_cont : Continuous g_θ := by
        have h1 := hh.continuousOn.comp_continuous hz_c hz_m
        have h2 := hh'_diff.continuousOn.comp_continuous hz_c hz_m
        have h3 := hh''_diff.continuousOn.comp_continuous hz_c hz_m
        exact Complex.continuous_im.comp
          (((Complex.continuous_conj.comp h1).mul ((continuous_const.mul hz_c).mul (h2.add (hz_c.mul h3)))).sub
            ((continuous_const.mul (Complex.continuous_conj.comp (hz_c.mul h2))).mul (hz_c.mul h2)))
      have hzero_θ : ∫ θ in (0 : ℝ)..(2 * Real.pi), g_θ θ = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hw_deriv_θ t ht_oo θ)
          (hgθ_cont.intervalIntegrable _ _)]
        simp [w, Complex.exp_two_pi_mul_I]
      have hsplit_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), D_fun t θ) =
          (∫ θ in (0 : ℝ)..(2 * Real.pi), 2 * t * ‖deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) +
            t⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g_θ θ := by
        have hi_t1 : IntervalIntegrable (fun θ : ℝ => 2 * t * ‖deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2)
            volume 0 (2 * Real.pi) := hterm1_cont.intervalIntegrable _ _
        have hi_t2 : IntervalIntegrable (fun θ : ℝ => t⁻¹ * g_θ θ) volume 0 (2 * Real.pi) :=
          (continuous_const.mul hgθ_cont).intervalIntegrable _ _
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi_t1 hi_t2]
        exact intervalIntegral.integral_congr (fun θ _ => hD_eq_split t ht_oo θ)
      rw [hsplit_int, hzero_θ, mul_zero, add_zero, intervalIntegral.integral_const_mul]
      have hl2 := circle_l2_ge_center hh'_diff ht_oo.1 ht_oo.2
      nlinarith [ht_oo.1]
    have hlhs_int : (∫ t in ε..ρ, 4 * Real.pi * ‖deriv h 0‖ ^ 2 * t) =
        2 * Real.pi * ‖deriv h 0‖ ^ 2 * (ρ ^ 2 - ε ^ 2) := by
      have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => 2 * Real.pi * ‖deriv h 0‖ ^ 2 * s ^ 2)
          (4 * Real.pi * ‖deriv h 0‖ ^ 2 * t) t := fun t => by
        have h1 := ((hasDerivAt_pow 2 t).const_mul (2 * Real.pi * ‖deriv h 0‖ ^ 2))
        convert h1 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
      ring
    rw [hdiff_ψ, hswap, ← hlhs_int]
    refine intervalIntegral.integral_mono_on (le_of_lt hερ)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _) ?_ hinner_ge
    -- Continuity of `t ↦ ∫ θ in 0..2π, D_fun t θ` on `[ε, ρ]` via uniform continuity on compact `[0, ρ] × [0, 2π]`
    have houter_cont : ContinuousOn (fun t : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), D_fun t θ) (Icc ε ρ) := by
      have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hD_cont
      rw [Metric.continuousOn_iff]
      intro t ht η hη
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (η / (2 * Real.pi + 1)) (by positivity)
      refine ⟨δ, hδ, fun s hs hst => ?_⟩
      have hi_s : IntervalIntegrable (fun θ => D_fun s θ) volume 0 (2 * Real.pi) :=
        (hD_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun θ hθ => ⟨⟨le_trans (le_of_lt hε0) hs.1, hs.2⟩, hθ⟩)).intervalIntegrable_of_Icc (by positivity)
      have hi_t : IntervalIntegrable (fun θ => D_fun t θ) volume 0 (2 * Real.pi) :=
        (hD_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun θ hθ => ⟨⟨le_trans (le_of_lt hε0) (Set.mem_Icc.mp ht).1, (Set.mem_Icc.mp ht).2⟩, hθ⟩)).intervalIntegrable_of_Icc (by positivity)
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hi_s hi_t]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
        (f := fun θ => D_fun s θ - D_fun t θ) (C := η / (2 * Real.pi + 1)) (fun θ hθ => by
          rw [Set.uIoc_of_le (by positivity)] at hθ
          have hθ_cc : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨le_of_lt hθ.1, hθ.2⟩
          have hdist_p : dist (s, θ) (t, θ) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hst
          have h1 := hδ_uc (s, θ) ⟨⟨le_trans (le_of_lt hε0) hs.1, hs.2⟩, hθ_cc⟩
            (t, θ) ⟨⟨le_trans (le_of_lt hε0) (Set.mem_Icc.mp ht).1, (Set.mem_Icc.mp ht).2⟩, hθ_cc⟩ hdist_p
          simpa [Real.dist_eq] using h1.le)
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hbd
      have hlt : η / (2 * Real.pi + 1) * (2 * Real.pi) < η := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
      linarith
    exact houter_cont.intervalIntegrable_of_Icc (le_of_lt hερ)
  -- Let `ε ↓ 0` in `hstep_eps` using `ψ ε → 0`!
  have hψ_lim0 : Tendsto ψ (𝓝[>] 0) (𝓝 0) := by
    have hcomp_b : IsCompact (Metric.closedBall (0 : ℂ) ρ) := isCompact_closedBall 0 ρ
    obtain ⟨M₁, hM₁⟩ := (hcomp_b.image_of_continuousOn (hh.continuousOn.mono (Metric.closedBall_subset_ball hρ1))).isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨M₂, hM₂⟩ := (hcomp_b.image_of_continuousOn (hh'_diff.continuousOn.mono (Metric.closedBall_subset_ball hρ1))).isBounded.subset_closedBall (0 : ℂ)
    let C : ℝ := 2 * Real.pi * max M₁ 1 * max M₂ 1
    have hlim_C : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ => C * ε) := continuous_const.mul continuous_id
      have ht : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 (C * 0)) := (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using ht
    refine squeeze_zero_norm' ?_ hlim_C
    filter_upwards [Ioo_mem_nhdsGT hρ0] with ε hε
    rw [Real.norm_eq_abs]
    have hpt : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), ‖(w ε θ).re‖ ≤ max M₁ 1 * max M₂ 1 * ε := by
      intro θ _
      set z : ℂ := (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hz_cb : z ∈ Metric.closedBall (0 : ℂ) ρ := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hε.1), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact le_of_lt hε.2
      have h1 : ‖h z‖ ≤ max M₁ 1 :=
        le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hM₁ ⟨z, hz_cb, rfl⟩) (le_max_left _ _)
      have h2 : ‖deriv h z‖ ≤ max M₂ 1 :=
        le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hM₂ ⟨z, hz_cb, rfl⟩) (le_max_left _ _)
      have hzn : ‖z‖ = ε := by
        dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hε.1),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      calc ‖(w ε θ).re‖ ≤ ‖w ε θ‖ := Complex.abs_re_le_norm _
        _ = ‖h z‖ * ε * ‖deriv h z‖ := by dsimp [w]; rw [norm_mul, norm_mul, Complex.norm_conj, hzn]
        _ ≤ max M₁ 1 * ε * max M₂ 1 := by
          have hM1p : 0 ≤ max M₁ 1 := le_trans zero_le_one (le_max_right _ _)
          exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (le_of_lt hε.1)) h2 (norm_nonneg _)
            (mul_nonneg hM1p (le_of_lt hε.1))
        _ = max M₁ 1 * max M₂ 1 * ε := by ring
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun θ => (w ε θ).re) (C := max M₁ 1 * max M₂ 1 * ε) (fun θ hθ => by
        rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ; exact hpt θ hθ)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hbd
    have hmulC : max M₁ 1 * max M₂ 1 * ε * (2 * Real.pi) = C * ε := by dsimp [C]; ring
    dsimp [ψ]; linarith
  have hlimL : Tendsto (fun ε : ℝ => 2 * Real.pi * ‖deriv h 0‖ ^ 2 * (ρ ^ 2 - ε ^ 2)) (𝓝[>] 0)
      (𝓝 (2 * Real.pi * ‖deriv h 0‖ ^ 2 * ρ ^ 2)) := by
    have hc : Continuous (fun ε : ℝ => 2 * Real.pi * ‖deriv h 0‖ ^ 2 * (ρ ^ 2 - ε ^ 2)) := by fun_prop
    have ht : Tendsto (fun ε : ℝ => 2 * Real.pi * ‖deriv h 0‖ ^ 2 * (ρ ^ 2 - ε ^ 2)) (𝓝[>] 0)
        (𝓝 (2 * Real.pi * ‖deriv h 0‖ ^ 2 * (ρ ^ 2 - (0 : ℝ) ^ 2))) :=
      (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using ht
  have hlimR : Tendsto (fun ε : ℝ => ψ ρ - ψ ε) (𝓝[>] 0) (𝓝 (ψ ρ)) := by
    simpa using tendsto_const_nhds.sub hψ_lim0
  exact le_of_tendsto_of_tendsto hlimL hlimR
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hρ0) fun ε hε => hstep_eps ε hε.1 hε.2)

lemma s6_hasFDerivAt_norm_complex {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ => ‖w‖)
      ((‖z‖⁻¹ : ℝ) • (Complex.reCLM.comp ((star z) • (1 : ℂ →L[ℝ] ℂ)))) z := by
  have hsq : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2)
      ((2 : ℝ) • (Complex.reCLM.comp ((star z) • (1 : ℂ →L[ℝ] ℂ)))) z := by
    have h1 : HasFDerivAt (fun w : ℂ => star w * w)
        ((star z) • (1 : ℂ →L[ℝ] ℂ) + (z • (Complex.conjCLE : ℂ →L[ℝ] ℂ))) z := by
      have hmul := (Complex.conjCLE.hasFDerivAt (x := z)).mul (hasFDerivAt_id z)
      refine hmul.congr_fderiv ?_
      ext v; simp [smul_eq_mul]
    have h2 := Complex.reCLM.hasFDerivAt.comp z h1
    have hfn : (Complex.reCLM ∘ fun w : ℂ => star w * w) = fun w : ℂ => ‖w‖ ^ 2 := by
      ext w; simp [Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hfn] at h2
    refine h2.congr_fderiv ?_
    ext v
    change (star z * v + z * starRingEnd ℂ v).re = 2 * (star z * v).re
    rw [Complex.add_re]
    have hconj : (z * starRingEnd ℂ v).re = (star z * v).re := by
      rw [← Complex.conj_re, map_mul, Complex.conj_conj, Complex.star_def, mul_comm]
    rw [hconj]; ring
  have hsqrt := Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  have hcomp := hsqrt.hasFDerivAt.comp z hsq
  have hfn : Real.sqrt ∘ (fun w : ℂ => ‖w‖ ^ 2) = fun w : ℂ => ‖w‖ := by
    ext w; exact Real.sqrt_sq (norm_nonneg w)
  rw [hfn, Real.sqrt_sq (norm_nonneg z)] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  change (2 * (star z * v).re) * (1 / (2 * ‖z‖)) = ‖z‖⁻¹ * (star z * v).re
  field_simp [norm_ne_zero_iff.mpr hz]

end DualSmale.Proofs
end

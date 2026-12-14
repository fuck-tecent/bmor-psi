import Conjectures.Goldbach.KnapowskiTuran1962ChebyshevBiasMod4SignChanges.Kernel
import Conjectures.Goldbach.KnapowskiTuran1962ChebyshevBiasMod4SignChanges.Definitions

/-!
Adapted from Pedro Bessa's Littlewood sign changes proof in open-math-agents,
proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean at
5ae6bc7d9f7b5f37d71c45f3ae45f00c32ac5bd5. Copyright Guillaume Baud and
Left to Solve contributors. SPDX-License-Identifier: Apache-2.0.
Split into modules and adapted to version 4.36.0 and the frozen statement.
See the Apache License, Version 2.0 in the repository root.
-/

open Complex Real Filter Finset MeasureTheory Topology
open scoped ComplexConjugate FourierTransform

namespace GoldbachChebyshevModFour

lemma pole_integral_eq_fejer {T : ℝ} (hT : 0 < T) (γ x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ t in (-T)..T,
        ((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - γ : ℝ) : ℂ) * Complex.I)) *
          Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) =
      ∫ u in Set.Ioi (0 : ℝ),
        (Real.exp (-ε * u) : ℂ) * Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) *
          (fejerKernel T (x - u) : ℂ) := by
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have hsub :
      ∫ t in Set.Ioc (-T) T,
        ((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - γ : ℝ) : ℂ) * Complex.I)) *
          Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) =
      ∫ t in Set.Ioc (-T) T, ∫ u in Set.Ioi (0 : ℝ),
        ((1 - |t| / T : ℝ) : ℂ) * (Real.exp (-ε * u) : ℂ) *
          Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) *
          Complex.exp ((t : ℂ) * ((x - u : ℝ) : ℂ) * Complex.I) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    let a : ℂ := -((ε : ℂ) + ((t - γ : ℝ) : ℂ) * Complex.I)
    have ha_re : a.re < 0 := by simp [a]; linarith
    have hint_a := integral_exp_mul_complex_Ioi ha_re 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hint_a
    have hinv : (1 : ℂ) / ((ε : ℂ) + ((t - γ : ℝ) : ℂ) * Complex.I) =
        ∫ u in Set.Ioi (0 : ℝ), Complex.exp (a * (u : ℂ)) := by
      rw [hint_a]
      dsimp [a]
      rw [div_neg, neg_div, neg_neg]
    rw [hinv, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_mul_const]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hexp : Complex.exp (a * (u : ℂ)) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) =
        (Real.exp (-ε * u) : ℂ) * Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) *
          Complex.exp ((t : ℂ) * ((x - u : ℝ) : ℂ) * Complex.I) := by
      rw [show (Real.exp (-ε * u) : ℂ) = Complex.exp (-(ε : ℂ) * (u : ℂ)) by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      dsimp [a]
      push_cast
      ring
    linear_combination ((1 - |t| / T : ℝ) : ℂ) * hexp
  rw [hsub]
  have hint_t : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc (-T) T) :=
    integrableOn_const (by simp)
  have hint_u : IntegrableOn (fun u : ℝ ↦ Real.exp (-ε * u)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (by linarith : -ε < 0) 0
  have hprod_bound : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * Real.exp (-ε * p.2))
      ((volume.restrict (Set.Ioc (-T) T)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    Integrable.mul_prod hint_t hint_u
  have hjoint_cont : Continuous (fun p : ℝ × ℝ ↦
      ((1 - |p.1| / T : ℝ) : ℂ) * (Real.exp (-ε * p.2) : ℂ) *
        Complex.exp ((γ : ℂ) * (p.2 : ℂ) * Complex.I) *
        Complex.exp ((p.1 : ℂ) * ((x - p.2 : ℝ) : ℂ) * Complex.I)) := by fun_prop
  have hjoint_int : Integrable (Function.uncurry fun t u : ℝ ↦
      ((1 - |t| / T : ℝ) : ℂ) * (Real.exp (-ε * u) : ℂ) *
        Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) *
        Complex.exp ((t : ℂ) * ((x - u : ℝ) : ℂ) * Complex.I))
      ((volume.restrict (Set.Ioc (-T) T)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    refine hprod_bound.mono' hjoint_cont.aestronglyMeasurable ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc (-T) T)).prod (volume.restrict (Set.Ioi (0 : ℝ)))),
        p.1 ∈ Set.Ioc (-T) T :=
      MeasureTheory.Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with p hp
    dsimp [Function.uncurry]
    have habs_t : |p.1| ≤ T := abs_le.mpr ⟨hp.1.le, hp.2⟩
    have htent_le : |1 - |p.1| / T| ≤ 1 := by
      have h1 : 0 ≤ |p.1| / T := by positivity
      have h2 : |p.1| / T ≤ 1 := (div_le_one hT).mpr habs_t
      rw [abs_of_nonneg (by linarith)]; linarith
    have he1 : ‖Complex.exp ((γ : ℂ) * (p.2 : ℂ) * Complex.I)‖ = 1 := by
      rw [show (γ : ℂ) * (p.2 : ℂ) * Complex.I = ((γ * p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have he2 : ‖Complex.exp ((p.1 : ℂ) * ((x - p.2 : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      rw [show (p.1 : ℂ) * ((x - p.2 : ℝ) : ℂ) * Complex.I =
        ((p.1 * (x - p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, norm_mul, he1, he2, mul_one, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    exact mul_le_of_le_one_left (Real.exp_pos _).le htent_le
  rw [MeasureTheory.integral_integral_swap hjoint_int, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  have hpull :
      ∫ t in Set.Ioc (-T) T,
        ((1 - |t| / T : ℝ) : ℂ) * (Real.exp (-ε * u) : ℂ) *
          Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) *
          Complex.exp ((t : ℂ) * ((x - u : ℝ) : ℂ) * Complex.I) =
      (Real.exp (-ε * u) : ℂ) * Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) *
        ∫ t in (-T)..T,
          ((1 - |t| / T : ℝ) : ℂ) * Complex.exp ((t : ℂ) * ((x - u : ℝ) : ℂ) * Complex.I) := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    ring
  rw [hpull]
  have hfe := integral_tent_exp_eq_fejerKernel hT (x - u)
  linear_combination (Real.exp (-ε * u) : ℂ) * Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) * hfe

lemma integrable_fejerKernel_sub {T : ℝ} (hT : 0 < T) (x : ℝ) :
    Integrable (fun u : ℝ ↦ fejerKernel T (x - u)) := by
  have h1 : Integrable (fun u : ℝ ↦ fejerKernel T (u - x)) :=
    (integrable_fejerKernel hT).comp_sub_right x
  refine h1.congr (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [← fejerKernel_even T (u - x)]
  congr 1; ring

set_option maxHeartbeats 800000 in
lemma pole_integral_tendsto {T : ℝ} (hT : 0 < T) {γ : ℝ} (hγ : |γ| ≤ T) (x : ℝ) :
    Filter.Tendsto
      (fun ε : ℝ ↦
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t in (-T)..T,
            ((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - γ : ℝ) : ℂ) * Complex.I)) *
              Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ))
      (nhds
        (Complex.exp ((γ : ℂ) * (x : ℂ) * Complex.I) * ((1 - |γ| / T : ℝ) : ℂ) -
          ∫ u in Set.Iic (0 : ℝ),
            Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ))) := by
  have heq_ev :
      (fun ε : ℝ ↦
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t in (-T)..T,
            ((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - γ : ℝ) : ℂ) * Complex.I)) *
              Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦
        ∫ u in Set.Ioi (0 : ℝ),
          (Real.exp (-ε * u) : ℂ) * Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) *
            (fejerKernel T (x - u) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact pole_integral_eq_fejer hT γ x hε
  rw [Filter.tendsto_congr' heq_ev]
  have hdct :
      Filter.Tendsto
        (fun ε : ℝ ↦
          ∫ u in Set.Ioi (0 : ℝ),
            (Real.exp (-ε * u) : ℂ) * Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) *
              (fejerKernel T (x - u) : ℂ))
        (𝓝[>] (0 : ℝ))
        (nhds
          (∫ u in Set.Ioi (0 : ℝ),
            Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ fejerKernel T (x - u)) ?_ ?_ (integrable_fejerKernel_sub hT x).integrableOn ?_
    · refine Filter.Eventually.of_forall fun ε ↦ ?_
      have hm : Measurable (fun u : ℝ ↦
          (Real.exp (-ε * u) : ℂ) * Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) *
            (fejerKernel T (x - u) : ℂ)) :=
        (((Complex.continuous_ofReal.measurable.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).mul
          (Complex.continuous_exp.measurable.comp
            ((measurable_const.mul Complex.continuous_ofReal.measurable).mul measurable_const))).mul
          (Complex.continuous_ofReal.measurable.comp
            ((measurable_fejerKernel T).comp (measurable_const.sub measurable_id))))
      exact hm.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hεpos : 0 < ε := hε
      have hupos : 0 < u := hu
      have he1 : ‖Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I)‖ = 1 := by
        rw [show (γ : ℂ) * (u : ℂ) * Complex.I = ((γ * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, he1, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (fejerKernel_nonneg hT _)]
      have hexp1 : Real.exp (-ε * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      exact mul_le_of_le_one_left (fejerKernel_nonneg hT _) hexp1
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have ht1 : Filter.Tendsto (fun ε : ℝ ↦ (Real.exp (-ε * u) : ℂ)) (𝓝[>] (0 : ℝ)) (nhds (1 : ℂ)) := by
        have hc : Continuous (fun ε : ℝ ↦ (Real.exp (-ε * u) : ℂ)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hmul : Filter.Tendsto
          (fun ε : ℝ ↦ (Real.exp (-ε * u) : ℂ) * Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) *
            (fejerKernel T (x - u) : ℂ))
          (𝓝[>] (0 : ℝ))
          (nhds ((1 : ℂ) * Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) *
            (fejerKernel T (x - u) : ℂ))) :=
        (ht1.mul tendsto_const_nhds).mul tendsto_const_nhds
      simpa using hmul
  -- Evaluate ∫ u in Ioi 0 = (∫ u : ℝ) - (∫ u in Iic 0)
  have hint_full : Integrable
      (fun u : ℝ ↦ Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ)) := by
    refine (integrable_fejerKernel_sub hT x).mono' ?_ (Filter.Eventually.of_forall fun u ↦ ?_)
    · exact ((Complex.continuous_exp.measurable.comp
        ((measurable_const.mul Complex.continuous_ofReal.measurable).mul measurable_const)).mul
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_fejerKernel T).comp (measurable_const.sub measurable_id)))).aestronglyMeasurable
    · have he1 : ‖Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I)‖ = 1 := by
        rw [show (γ : ℂ) * (u : ℂ) * Complex.I = ((γ * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, he1, one_mul, Complex.norm_real, Real.norm_of_nonneg (fejerKernel_nonneg hT _)]
  have hsplit :
      ∫ u in Set.Ioi (0 : ℝ),
        Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ) =
      (∫ u : ℝ, Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ)) -
        ∫ u in Set.Iic (0 : ℝ),
          Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ) := by
    have hunion :
        (∫ u in Set.Iic (0 : ℝ),
          Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ)) +
        (∫ u in Set.Ioi (0 : ℝ),
          Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ)) =
        ∫ u : ℝ, Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ) := by
      rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_full.integrableOn hint_full.integrableOn, Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ]
    exact eq_sub_of_add_eq' hunion
  have hfull_eq :
      ∫ u : ℝ, Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ) =
        Complex.exp ((γ : ℂ) * (x : ℂ) * Complex.I) * ((1 - |γ| / T : ℝ) : ℂ) := by
    have hshift := MeasureTheory.integral_sub_left_eq_self
      (fun v : ℝ ↦ Complex.exp ((γ : ℂ) * ((x - v : ℝ) : ℂ) * Complex.I) * (fejerKernel T v : ℂ))
      volume x
    have hsimp :
        ∫ u : ℝ, Complex.exp ((γ : ℂ) * ((x - (x - u) : ℝ) : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ) =
        ∫ u : ℝ, Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ) := by
      congr 1; ext u; simp
    rw [← hsimp, hshift]
    have hpull :
        ∫ v : ℝ, Complex.exp ((γ : ℂ) * ((x - v : ℝ) : ℂ) * Complex.I) * (fejerKernel T v : ℂ) =
        Complex.exp ((γ : ℂ) * (x : ℂ) * Complex.I) *
          ∫ v : ℝ, Complex.exp (((-γ : ℝ) : ℂ) * (v : ℂ) * Complex.I) * (fejerKernel T v : ℂ) := by
      rw [← MeasureTheory.integral_const_mul]
      congr 1; ext v
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hpull, integral_fejerKernel_exp_eq_tent hT (-γ), abs_neg]
    have hnn : 0 ≤ 1 - |γ| / T := sub_nonneg.mpr ((div_le_one hT).mpr hγ)
    rw [max_eq_left hnn]
  rwa [hsplit, hfull_eq] at hdct

lemma tendsto_pole_tail_zero {T : ℝ} (hT : 0 < T) (γ : ℝ) :
    Filter.Tendsto
      (fun x : ℝ ↦
        ∫ u in Set.Iic (0 : ℝ),
          Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  refine ⟨max 1 (4 / (Real.pi * T * δ)), fun x hx ↦ ?_⟩
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hx)
  have hxbd : 4 / (Real.pi * T * δ) ≤ x := (le_max_right _ _).trans hx
  rw [dist_zero_right]
  have hnorm_le :
      ‖∫ u in Set.Iic (0 : ℝ),
          Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ)‖ ≤
        ∫ u in Set.Iic (0 : ℝ), fejerKernel T (x - u) := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun u _ ↦ ?_
    have he1 : ‖Complex.exp ((γ : ℂ) * (u : ℂ) * Complex.I)‖ = 1 := by
      rw [show (γ : ℂ) * (u : ℂ) * Complex.I = ((γ * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, he1, one_mul, Complex.norm_real, Real.norm_of_nonneg (fejerKernel_nonneg hT _)]
  have hchg : ∫ u in Set.Iic (0 : ℝ), fejerKernel T (x - u) = ∫ v in Set.Ici x, fejerKernel T v := by
    have himg : (fun u : ℝ ↦ x - u) '' Set.Iic (0 : ℝ) = Set.Ici x := by
      ext v
      simp only [Set.mem_image, Set.mem_Iic, Set.mem_Ici]
      constructor
      · rintro ⟨u, hu, rfl⟩; linarith
      · intro hv; exact ⟨x - v, by linarith, by ring⟩
    have hderiv_sub : ∀ u ∈ Set.Iic (0 : ℝ), HasDerivWithinAt (fun u : ℝ ↦ x - u) (-1) (Set.Iic 0) u := by
      intro u _
      have h : HasDerivAt (fun u : ℝ ↦ x - u) (-1) u := by
        simpa using (hasDerivAt_const u x).fun_sub (hasDerivAt_id u)
      exact h.hasDerivWithinAt
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Iic
      hderiv_sub (fun u₁ _ u₂ _ h ↦ by linarith)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun u _ ↦ ?_
    simp
  have htail := fejerKernel_tail_le hT hxpos
  have hlt : 2 / (Real.pi * T * x) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hxbd (by positivity : 0 ≤ Real.pi * T * δ)
    rw [mul_div_cancel₀ _ (by positivity : Real.pi * T * δ ≠ 0)] at hmul
    linarith
  exact lt_of_le_of_lt (hnorm_le.trans (hchg ▸ htail)) hlt

lemma smooth_integral_tendsto {T : ℝ} (hT : 0 < T) {F : ℝ × ℝ → ℂ}
    (hFc : ContinuousOn F (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (-T) T)) :
    IntervalIntegrable (fun t : ℝ ↦ F (0, t)) volume (-T) T ∧
    ∀ x : ℝ, Filter.Tendsto
      (fun ε : ℝ ↦ ∫ t in (-T)..T, F (ε, t) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ))
      (nhds (∫ t in (-T)..T, F (0, t) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))) := by
  have hK : IsCompact (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (-T) T) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hFc
  have hF0_cont : ContinuousOn (fun t : ℝ ↦ F (0, t)) (Set.uIcc (-T) T) := by
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)]
    refine hFc.comp (continuous_const.prodMk continuous_id).continuousOn ?_
    intro t ht
    exact ⟨⟨le_rfl, by norm_num⟩, ht⟩
  refine ⟨hF0_cont.intervalIntegrable, fun x ↦ ?_⟩
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ ↦ max M 0) ?_ ?_ intervalIntegrable_const ?_
  · have hIoo : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hIoo] with ε hε
    have hc : ContinuousOn (fun t : ℝ ↦ F (ε, t) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
        (Set.Icc (-T) T) := by
      have h1 : ContinuousOn (fun t : ℝ ↦ F (ε, t)) (Set.Icc (-T) T) :=
        hFc.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦
          ⟨⟨hε.1.le, hε.2.le⟩, ht⟩
      exact h1.mul (by fun_prop : Continuous (fun t : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))).continuousOn
    have hu : Set.uIoc (-T) T ⊆ Set.Icc (-T) T := by
      rw [Set.uIoc_of_le (by linarith : -T ≤ T)]
      exact Set.Ioc_subset_Icc_self
    exact (hc.mono hu).aestronglyMeasurable measurableSet_uIoc
  · have hIoo : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hIoo] with ε hε
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le (by linarith : -T ≤ T)] at ht
    have he1 : ‖Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
      rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, he1, mul_one]
    exact (hM (ε, t) ⟨⟨hε.1.le, hε.2.le⟩, ⟨ht.1.le, ht.2⟩⟩).trans (le_max_left M 0)
  · refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le (by linarith : -T ≤ T)] at ht
    have htIcc : t ∈ Set.Icc (-T) T := ⟨ht.1.le, ht.2⟩
    have hmap : Filter.Tendsto (fun ε : ℝ ↦ (ε, t)) (𝓝[>] (0 : ℝ))
        (𝓝[Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (-T) T] (0, t)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · exact ((continuous_id.prodMk (continuous_const (y := t))).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
        exact ⟨⟨hε.1.le, hε.2.le⟩, htIcc⟩
    have hF_lim : Filter.Tendsto (fun ε : ℝ ↦ F (ε, t)) (𝓝[>] (0 : ℝ)) (nhds (F (0, t))) :=
      (hFc (0, t) ⟨⟨le_rfl, by norm_num⟩, htIcc⟩).tendsto.comp hmap
    exact hF_lim.mul tendsto_const_nhds

lemma continuous_logTerm {T ε : ℝ} {ρ : ℂ} (hε : 0 < ε) (hρre : ρ.re ≤ 1 / 2) :
    Continuous (fun t : ℝ ↦ ((1 - |t| / T : ℝ) : ℂ) *
      (Complex.log ((1 / 2 + (ε : ℂ)) + (t : ℂ) * Complex.I - ρ) /
        ((1 / 2 + (ε : ℂ)) + (t : ℂ) * Complex.I) ^ 2)) := by
  let z (t : ℝ) : ℂ := (1 / 2 + (ε : ℂ)) + (t : ℂ) * Complex.I
  have hz : Continuous z := by dsimp [z]; fun_prop
  have hsub : Continuous (fun t ↦ z t - ρ) := hz.sub continuous_const
  have hlog : Continuous (fun t ↦ Complex.log (z t - ρ)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hslit : z t - ρ ∈ Complex.slitPlane := by
      left
      simp [z]
      linarith
    exact ContinuousAt.comp (g := Complex.log) (f := fun u : ℝ ↦ z u - ρ)
      (continuousAt_clog hslit) hsub.continuousAt
  have hden : ∀ t, z t ^ 2 ≠ 0 := by
    intro t
    apply pow_ne_zero 2
    intro hz0
    have hre := congr_arg Complex.re hz0
    simp [z] at hre
    linarith
  have hw : Continuous (fun t : ℝ ↦ ((1 - |t| / T : ℝ) : ℂ)) := by fun_prop
  exact hw.mul (hlog.div (hz.pow 2) hden)

set_option maxHeartbeats 800000 in
lemma log_integral_tendsto {T : ℝ} (hT : 2 ≤ T) {ρ : ℂ}
    (hρB : ρ ∈ Metric.closedBall (1 / 2 : ℂ) (T + 1)) (hρre : ρ.re ≤ 1 / 2) :
    let Lterm : ℝ → ℝ → ℂ := fun ε t ↦
      ((1 - |t| / T : ℝ) : ℂ) *
        (Complex.log ((1 / 2 + (ε : ℂ)) + (t : ℂ) * Complex.I - ρ) /
          ((1 / 2 + (ε : ℂ)) + (t : ℂ) * Complex.I) ^ 2)
    IntervalIntegrable (fun t : ℝ ↦ Lterm 0 t) volume (-T) T ∧
    ∀ x : ℝ, Filter.Tendsto
      (fun ε : ℝ ↦ ∫ t in (-T)..T, Lterm ε t * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ))
      (nhds (∫ t in (-T)..T, Lterm 0 t * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))) := by
  intro Lterm
  have hTpos : 0 < T := by linarith
  let bound : ℝ → ℝ := fun t ↦ 4 * (|Real.log (t - ρ.im)| + Real.log (2 * T + 2) + Real.pi)
  have hbound_int : IntervalIntegrable bound volume (-T) T := by
    have hlog_int : IntervalIntegrable (fun t : ℝ ↦ |Real.log (t - ρ.im)|) volume (-T) T := by
      have h1 : IntervalIntegrable (fun u : ℝ ↦ Real.log u) volume (-T - ρ.im) (T - ρ.im) :=
        intervalIntegral.intervalIntegrable_log'
      simpa [Real.norm_eq_abs] using (h1.comp_sub_right ρ.im).norm
    exact ((hlog_int.add intervalIntegrable_const).add intervalIntegrable_const).const_mul 4
  have hLterm_bd : ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ t ∈ Set.Icc (-T) T, t ≠ ρ.im →
      ‖Lterm ε t‖ ≤ bound t := by
    intro ε hε t ht hne
    dsimp [Lterm, bound]
    have habs_t : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
    have htent_le : |1 - |t| / T| ≤ 1 := by
      have h1 : 0 ≤ |t| / T := by positivity
      have h2 : |t| / T ≤ 1 := (div_le_one hTpos).mpr habs_t
      rw [abs_of_nonneg (by linarith)]; linarith
    let s : ℂ := 1 / 2 + (ε : ℂ) + (t : ℂ) * Complex.I
    let z : ℂ := s - ρ
    have hs_norm : (1 / 2 : ℝ) ≤ ‖s‖ := by
      have hre : (1 / 2 : ℝ) ≤ s.re := by simp [s]; linarith [hε.1]
      exact hre.trans (Complex.re_le_norm s)
    have hs2_ge : (1 / 4 : ℝ) ≤ ‖s ^ 2‖ := by
      rw [norm_pow]; nlinarith
    have hz_upper : ‖z‖ ≤ 2 * T + 2 := by
      have h1 : z = ((ε : ℂ) + (t : ℂ) * Complex.I) + ((1 / 2 : ℂ) - ρ) := by dsimp [z, s]; ring
      rw [h1]
      have h2 : ‖(1 / 2 : ℂ) - ρ‖ ≤ T + 1 := by
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hρB
        exact hρB
      have h3 : ‖(ε : ℂ) + (t : ℂ) * Complex.I‖ ≤ 1 / 2 + T := by
        calc ‖(ε : ℂ) + (t : ℂ) * Complex.I‖
            ≤ ‖(ε : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |ε| + |t| := by simp [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 / 2 + T := by linarith [abs_of_nonneg hε.1, hε.2, habs_t]
      linarith [norm_add_le ((ε : ℂ) + (t : ℂ) * Complex.I) ((1 / 2 : ℂ) - ρ)]
    have hz_lower : |t - ρ.im| ≤ ‖z‖ := by
      have him : z.im = t - ρ.im := by simp [z, s]
      rw [← him]; exact Complex.abs_im_le_norm z
    have htim_pos : 0 < |t - ρ.im| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hz_pos : 0 < ‖z‖ := htim_pos.trans_le hz_lower
    have hlog_norm : ‖Complex.log z‖ ≤ |Real.log (t - ρ.im)| + Real.log (2 * T + 2) + Real.pi := by
      have h1 : ‖Complex.log z‖ ≤ |(Complex.log z).re| + |(Complex.log z).im| :=
        Complex.norm_le_abs_re_add_abs_im (Complex.log z)
      rw [Complex.log_re, Complex.log_im] at h1
      have harg : |Complex.arg z| ≤ Real.pi := Complex.abs_arg_le_pi z
      have hlog_bd : |Real.log ‖z‖| ≤ |Real.log (t - ρ.im)| + Real.log (2 * T + 2) := by
        have hlog2T : 0 ≤ Real.log (2 * T + 2) := Real.log_nonneg (by linarith)
        by_cases hge1 : 1 ≤ ‖z‖
        · rw [abs_of_nonneg (Real.log_nonneg hge1)]
          have : Real.log ‖z‖ ≤ Real.log (2 * T + 2) := Real.log_le_log hz_pos hz_upper
          linarith [abs_nonneg (Real.log (t - ρ.im))]
        · push Not at hge1
          have hneg : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hz_pos.le hge1.le
          rw [abs_of_nonpos hneg]
          have hle1 : Real.log |t - ρ.im| ≤ Real.log ‖z‖ := Real.log_le_log htim_pos hz_lower
          rw [Real.log_abs] at hle1
          have hle2 : -Real.log (t - ρ.im) ≤ |Real.log (t - ρ.im)| := neg_le_abs _
          linarith
      linarith
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
    have hdiv_le : ‖Complex.log z‖ / ‖s ^ 2‖ ≤ 4 * (|Real.log (t - ρ.im)| + Real.log (2 * T + 2) + Real.pi) := by
      rw [div_le_iff₀ (by linarith : 0 < ‖s ^ 2‖)]
      have hnn : 0 ≤ |Real.log (t - ρ.im)| + Real.log (2 * T + 2) + Real.pi := by
        linarith [abs_nonneg (Real.log (t - ρ.im)), Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * T + 2),
          Real.pi_pos]
      nlinarith
    exact (mul_le_of_le_one_left (by positivity) htent_le).trans hdiv_le
  have hae_ne : ∀ᵐ t : ℝ ∂volume, t ≠ ρ.im := by
    rw [MeasureTheory.ae_iff]
    simp
  have hlim_pt : ∀ t : ℝ, t ≠ ρ.im →
      Filter.Tendsto (fun ε : ℝ ↦ Lterm ε t) (𝓝[>] (0 : ℝ)) (nhds (Lterm 0 t)) := by
    intro t hne
    have hslit : (1 / 2 : ℂ) + (t : ℂ) * Complex.I - ρ ∈ Complex.slitPlane := by
      right
      simp only [Complex.sub_im, Complex.add_im, Complex.div_ofNat_im, Complex.one_im, zero_div,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re,
        mul_zero, add_zero, zero_add]
      exact sub_ne_zero.mpr hne
    have hcont_log : ContinuousAt
        (fun ε : ℝ ↦ Complex.log ((1 / 2 + (ε : ℂ)) + (t : ℂ) * Complex.I - ρ)) 0 := by
      have h1 : Continuous (fun ε : ℝ ↦ (1 / 2 + (ε : ℂ)) + (t : ℂ) * Complex.I - ρ) := by fun_prop
      exact (continuousAt_clog (by simpa using hslit)).comp h1.continuousAt
    have hs0_ne : ((1 / 2 + ((0 : ℝ) : ℂ)) + (t : ℂ) * Complex.I) ^ 2 ≠ 0 := by
      apply pow_ne_zero 2
      intro h0
      have hre := congr_arg Complex.re h0
      simp at hre
    have hcont_den : ContinuousAt
        (fun ε : ℝ ↦ ((1 / 2 + (ε : ℂ)) + (t : ℂ) * Complex.I) ^ 2) 0 := by fun_prop
    have hcont_all : ContinuousAt (fun ε : ℝ ↦ Lterm ε t) 0 :=
      continuousAt_const.mul (hcont_log.div hcont_den hs0_ne)
    exact hcont_all.tendsto.mono_left nhdsWithin_le_nhds
  have hLterm_meas : ∀ ε : ℝ, 0 < ε → AEStronglyMeasurable (Lterm ε) (volume.restrict (Set.uIoc (-T) T)) := by
    intro ε hε
    have hc : Continuous (Lterm ε) := continuous_logTerm hε hρre
    exact hc.aestronglyMeasurable
  have hL0_int : IntervalIntegrable (fun t : ℝ ↦ Lterm 0 t) volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -T ≤ T)]
    have hbound_Ioc : IntegrableOn bound (Set.Ioc (-T) T) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -T ≤ T)).mp hbound_int
    have hmeas0 : AEStronglyMeasurable (fun t : ℝ ↦ Lterm 0 t) (volume.restrict (Set.Ioc (-T) T)) := by
      have hseq : ∀ n : ℕ, AEStronglyMeasurable (fun t : ℝ ↦ Lterm (1 / ((n : ℝ) + 1)) t)
          (volume.restrict (Set.Ioc (-T) T)) := fun n ↦ by
        have h := hLterm_meas (1 / ((n : ℝ) + 1)) (by positivity)
        rwa [Set.uIoc_of_le (by linarith : -T ≤ T)] at h
      refine aestronglyMeasurable_of_tendsto_ae Filter.atTop hseq ?_
      filter_upwards [ae_restrict_of_ae hae_ne] with t hne
      have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Filter.Eventually.of_forall fun n ↦ show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity⟩
      exact (hlim_pt t hne).comp hinv
    refine hbound_Ioc.mono' hmeas0 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae_ne] with t ht hne
    exact hLterm_bd 0 ⟨le_rfl, by norm_num⟩ t ⟨ht.1.le, ht.2⟩ hne
  refine ⟨hL0_int, fun x ↦ ?_⟩
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact (hLterm_meas ε hε.1).mul
      (by fun_prop : Continuous (fun t : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    filter_upwards [hae_ne] with t hne ht
    rw [Set.uIoc_of_le (by linarith : -T ≤ T)] at ht
    have he1 : ‖Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
      rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, he1, mul_one]
    exact hLterm_bd ε ⟨hε.1.le, hε.2.le⟩ t ⟨ht.1.le, ht.2⟩ hne
  · filter_upwards [hae_ne] with t hne _
    exact (hlim_pt t hne).mul tendsto_const_nhds

lemma tendsto_fourier_interval_zero {T : ℝ} (hT : 0 < T) {F : ℝ → ℂ}
    (_hF : IntervalIntegrable F volume (-T) T) :
    Filter.Tendsto
      (fun x : ℝ ↦ ∫ t in (-T)..T, F t * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
      Filter.atTop (nhds 0) := by
  let g : ℝ → ℂ := Set.indicator (Set.Ioc (-T) T) F
  have hrl : Filter.Tendsto (𝓕 g) (Filter.cocompact ℝ) (nhds 0) :=
    Real.zero_at_infty_fourier g
  have hscale : Filter.Tendsto (fun x : ℝ ↦ -x / (2 * Real.pi)) Filter.atTop (Filter.cocompact ℝ) := by
    have hneg : Filter.Tendsto (fun x : ℝ ↦ -x / (2 * Real.pi)) Filter.atTop Filter.atBot := by
      have h1 : Filter.Tendsto (fun x : ℝ ↦ -x) Filter.atTop Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot
      exact h1.atBot_div_const (by positivity : 0 < 2 * Real.pi)
    exact hneg.mono_right atBot_le_cocompact
  refine (hrl.comp hscale).congr fun x ↦ ?_
  simp only [Function.comp_apply, Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  congr 1
  ext t
  dsimp [g]
  by_cases ht : t ∈ Set.Ioc (-T) T
  · simp only [Set.indicator_of_mem ht]
    rw [mul_comm]
    congr 2
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h1 : -2 * Real.pi * t * (-x / (2 * Real.pi)) = t * x := by field_simp
    rw [h1]
    push_cast
    ring
  · simp [Set.indicator_of_notMem ht]

lemma sum_S_seg_re
    {T : ℝ} (_hT : 2 ≤ T) (S_all : Finset ℂ) (Z : Finset ℝ)
    (hS_mem : ∀ ρ ∈ S_all, ρ ∈ Metric.closedBall (1 / 2 : ℂ) (T + 1) ∧ ρ.re ≤ 1 / 2 ∧ L₄ ρ = 0)
    (hS_complete : ∀ ρ ∈ Metric.closedBall (1 / 2 : ℂ) (T + 1), L₄ ρ = 0 → ρ ∈ S_all)
    (hZ : ∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ T ∧ L₄ (1 / 2 + (g : ℂ) * Complex.I) = 0)
    (x : ℝ) :
    let S_seg := S_all.filter (fun ρ ↦ ρ.re = 1 / 2 ∧ |ρ.im| ≤ T)
    (∑ ρ ∈ S_seg,
      ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
        (Complex.exp ((ρ.im : ℂ) * (x : ℂ) * Complex.I) * ((1 - |ρ.im| / T : ℝ) : ℂ))).re =
      2 * ∑ g ∈ Z,
        let v : ℂ := Complex.exp ((g : ℂ) * (x : ℂ) * Complex.I)
        ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) *
          ((1 - g / T) * (v.re / 2 + g * v.im) / (1 / 4 + g ^ 2)) := by
  classical
  intro S_seg
  let fpos : ℝ → ℂ := fun g ↦ (1 / 2 : ℂ) + (g : ℂ) * Complex.I
  let fneg : ℝ → ℂ := fun g ↦ (1 / 2 : ℂ) - (g : ℂ) * Complex.I
  have hS_eq : S_seg = Z.image fpos ∪ Z.image fneg := by
    ext ρ
    simp only [S_seg, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hρS, hre, him⟩
      have hL0 : L₄ ρ = 0 := (hS_mem ρ hρS).2.2
      have him_ne : ρ.im ≠ 0 := by
        intro h0
        have hρ_eq : ρ = ((1 / 2 : ℝ) : ℂ) := Complex.ext (by simpa using hre) (by simpa using h0)
        rw [hρ_eq] at hL0
        exact L₄_real_ne_zero (by norm_num : (0 : ℝ) < 1 / 2) hL0
      rcases lt_or_gt_of_ne him_ne with hlt | hgt
      · right
        refine ⟨-ρ.im, (hZ (-ρ.im)).mpr ⟨by linarith, by linarith [(abs_le.mp him).1], ?_⟩, ?_⟩
        · have hconj : (1 / 2 : ℂ) + ((-ρ.im : ℝ) : ℂ) * Complex.I = conj ρ :=
            Complex.ext (by simp [hre]) (by simp)
          rw [hconj, L₄_conj, hL0, map_zero]
        · exact Complex.ext (by simp [fneg, hre]) (by simp [fneg])
      · left
        refine ⟨ρ.im, (hZ ρ.im).mpr ⟨hgt, (abs_le.mp him).2, ?_⟩, ?_⟩
        · have heq : (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I = ρ :=
            Complex.ext (by simp [hre]) (by simp)
          rw [heq]; exact hL0
        · exact Complex.ext (by simp [fpos, hre]) (by simp [fpos])
    · rintro (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
      · obtain ⟨hg0, hgT, hL0⟩ := (hZ g).mp hg
        have hmemU : fpos g ∈ Metric.closedBall (1 / 2 : ℂ) (T + 1) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have : fpos g - 1 / 2 = (g : ℂ) * Complex.I := by dsimp [fpos]; ring
          rw [this, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hg0.le]
          linarith
        refine ⟨hS_complete _ hmemU hL0, by simp [fpos], ?_⟩
        simp [fpos, abs_of_pos hg0, hgT]
      · obtain ⟨hg0, hgT, hL0⟩ := (hZ g).mp hg
        have hL0c : L₄ (fneg g) = 0 := by
          have : fneg g = conj (fpos g) := Complex.ext (by simp [fneg, fpos]) (by simp [fneg, fpos])
          rw [this, L₄_conj, hL0, map_zero]
        have hmemU : fneg g ∈ Metric.closedBall (1 / 2 : ℂ) (T + 1) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have : fneg g - 1 / 2 = -((g : ℂ) * Complex.I) := by dsimp [fneg]; ring
          rw [this, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_of_nonneg hg0.le]
          linarith
        refine ⟨hS_complete _ hmemU hL0c, by simp [fneg], ?_⟩
        simp [fneg, abs_of_pos hg0, hgT]
  have hdisj : Disjoint (Z.image fpos) (Z.image fneg) := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    obtain ⟨g1, hg1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨g2, hg2, hEq⟩ := Finset.mem_image.mp h2
    have him := congr_arg Complex.im hEq
    simp [fpos, fneg] at him
    linarith [((hZ g1).mp hg1).1, ((hZ g2).mp hg2).1]
  have hinj_pos : Set.InjOn fpos (Z : Set ℝ) := fun a _ b _ h ↦ by
    have := congr_arg Complex.im h; simpa [fpos] using this
  have hinj_neg : Set.InjOn fneg (Z : Set ℝ) := fun a _ b _ h ↦ by
    have := congr_arg Complex.im h; simpa [fneg] using this
  rw [hS_eq, Finset.sum_union hdisj, Finset.sum_image hinj_pos, Finset.sum_image hinj_neg,
    Complex.add_re, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  obtain ⟨hg0, _, _⟩ := (hZ g).mp hg
  have hconj_eq : fneg g = conj (fpos g) :=
    Complex.ext (by simp [fneg, fpos]) (by simp [fneg, fpos])
  have hord_eq : (analyticOrderAt L₄ (fneg g)).toNat = (analyticOrderAt L₄ (fpos g)).toNat := by
    rw [hconj_eq, analyticOrderAt_L₄_conj]
  have hterm_conj :
      ((analyticOrderAt L₄ (fneg g)).toNat : ℂ) / fneg g *
          (Complex.exp (((fneg g).im : ℂ) * (x : ℂ) * Complex.I) * ((1 - |(fneg g).im| / T : ℝ) : ℂ)) =
      conj (((analyticOrderAt L₄ (fpos g)).toNat : ℂ) / fpos g *
          (Complex.exp (((fpos g).im : ℂ) * (x : ℂ) * Complex.I) * ((1 - |(fpos g).im| / T : ℝ) : ℂ))) := by
    rw [hord_eq, hconj_eq]
    have him1 : (fpos g).im = g := by simp [fpos]
    have him2 : (conj (fpos g)).im = -g := by simp [fpos]
    rw [him1, him2, abs_neg]
    simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_natCast, ← Complex.exp_conj]
    congr 2
    simp only [Complex.conj_I]
    push_cast
    ring
  rw [hterm_conj, Complex.conj_re, ← two_mul]
  congr 1
  -- Compute real part of m / (1/2 + i g) * (v * (1 - g/T))
  have him1 : (fpos g).im = g := by simp [fpos]
  rw [him1, abs_of_pos hg0]
  let v : ℂ := Complex.exp ((g : ℂ) * (x : ℂ) * Complex.I)
  have hden_pos : (0 : ℝ) < 1 / 4 + g ^ 2 := by positivity
  have hinv_eq : (1 : ℂ) / fpos g = ((1 / 2 : ℂ) - (g : ℂ) * Complex.I) / ((1 / 4 + g ^ 2 : ℝ) : ℂ) := by
    have hne1 : fpos g ≠ 0 := by intro h0; have := congr_arg Complex.re h0; simp [fpos] at this
    have hne2 : ((1 / 4 + g ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
    rw [div_eq_div_iff hne1 hne2]
    dsimp [fpos]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hprod_eq :
      ((analyticOrderAt L₄ (fpos g)).toNat : ℂ) / fpos g * (v * ((1 - g / T : ℝ) : ℂ)) =
      (((analyticOrderAt L₄ (fpos g)).toNat : ℝ) * (1 - g / T) / (1 / 4 + g ^ 2) : ℝ) *
        (v * ((1 / 2 : ℂ) - (g : ℂ) * Complex.I)) := by
    rw [div_eq_mul_one_div, hinv_eq]
    push_cast
    ring
  rw [hprod_eq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.one_re,
    Complex.div_ofNat_im, Complex.one_im, zero_div, Complex.I_re, Complex.I_im, mul_zero,
    mul_one]
  dsimp only [fpos, v]
  ring

set_option maxHeartbeats 800000 in
private lemma continuous_fejerPoleWeight {ε : ℝ} (hε : 0 < ε) {T x γ : ℝ} :
    Continuous (fun t : ℝ ↦
      ((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - γ : ℝ) : ℂ) * Complex.I)) *
        Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) := by
  have hden : ∀ t : ℝ, (ε : ℂ) + ((t - γ : ℝ) : ℂ) * Complex.I ≠ 0 := by
    intro t h0
    have hre := congrArg Complex.re h0
    simp [ne_of_gt hε] at hre
  have hline : Continuous (fun t : ℝ ↦ (ε : ℂ) + ((t - γ : ℝ) : ℂ) * Complex.I) := by fun_prop
  have hfrac : Continuous (fun t : ℝ ↦ 1 / ((ε : ℂ) + ((t - γ : ℝ) : ℂ) * Complex.I)) :=
    continuous_const.div hline hden
  have hweight : Continuous (fun t : ℝ ↦ ((1 - |t| / T : ℝ) : ℂ)) := by fun_prop
  exact (hweight.mul hfrac).mul (by fun_prop : Continuous (fun t : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)))

set_option maxHeartbeats 3000000 in
theorem pillar3_fejer_bound
    {ε_sign C : ℝ} (hε : ε_sign = 1 ∨ ε_sign = -1) (hC : 0 < C)
    (hbound : ∀ᶠ n : ℕ in Filter.atTop, -C * (Real.sqrt n / Real.log n) ≤ ε_sign * J_sum n)
    (hzf : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0)
    (ℓ : ℂ → ℂ)
    (hℓ_diff : DifferentiableOn ℂ ℓ {s : ℂ | 1 / 2 < s.re})
    (hℓ_exp : ∀ s : ℂ, 1 / 2 < s.re → Complex.exp (ℓ s) = L₄ s)
    (hℓ_int : ∀ s : ℂ, 1 / 2 < s.re →
      IntegrableOn (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1))
    (hℓ_eq : ∀ s : ℂ, 1 / 2 < s.re →
      ℓ s / s = ∫ t : ℝ in Set.Ioi (1 : ℝ), (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)))
    {T : ℝ} (hT : 2 ≤ T) (Z : Finset ℝ)
    (hZ : ∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ T ∧ L₄ (1 / 2 + (g : ℂ) * Complex.I) = 0)
    (δ_shift : ℝ) :
    ∀ᶠ k : ℕ in Filter.atTop,
      ε_sign * (∑ g ∈ Z,
        let v := (((Circle.exp g : Circle) ^ k : Circle) : ℂ) * (Circle.exp (g * δ_shift) : ℂ)
        ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) *
          ((1 - g / T) * (v.re / 2 + g * v.im) / (1 / 4 + g ^ 2))) ≤ C + 1 := by
  classical
  have hTpos : 0 < T := by linarith
  -- Step 1: Time-side uniform lower bound
  obtain ⟨X₀, hX₀⟩ := time_side_lower_bound hε hC hbound hℓ_int hTpos
  -- Step 2: Local zero extraction on ball (1/2) (T + 1)
  obtain ⟨S_all, ℓ_H, c₀, hS_mem, hS_complete, hℓH_diff, hℓ_decomp, hderiv_decomp⟩ :=
    extract_L₄_zeros hzf ℓ hℓ_diff hℓ_exp hT
  let S_seg : Finset ℂ := S_all.filter (fun ρ ↦ ρ.re = 1 / 2 ∧ |ρ.im| ≤ T)
  let S_off : Finset ℂ := S_all.filter (fun ρ ↦ ¬(ρ.re = 1 / 2 ∧ |ρ.im| ≤ T))
  -- Step 3: Smooth part F_sm(ε, t)
  let F_sm : ℝ × ℝ → ℂ := fun p ↦
    let s : ℂ := 1 / 2 + (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
    (1 / (2 * (Real.pi : ℂ))) * ((1 - |p.2| / T : ℝ) : ℂ) *
      ((-deriv ℓ_H s - ∑ ρ ∈ S_off, ((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ) +
          ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ) / s +
        (c₀ + ℓ_H s) / s ^ 2)
  have hFsm_cont : ContinuousOn F_sm (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (-T) T) := by
    let smap : ℝ × ℝ → ℂ := fun p ↦ 1 / 2 + (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
    have hsmap_cont : Continuous smap := by dsimp [smap]; fun_prop
    have hsmap_ball : ∀ p ∈ Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (-T) T,
        smap p ∈ Metric.ball (1 / 2 : ℂ) (T + 1) := by
      intro p hp
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : smap p - 1 / 2 = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by dsimp [smap]; ring
      rw [hsub]
      calc ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖
          ≤ ‖(p.1 : ℂ)‖ + ‖(p.2 : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |p.1| + |p.2| := by simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 1 / 2 + T := by
            have h1 : |p.1| ≤ 1 / 2 := by rw [abs_of_nonneg hp.1.1]; exact hp.1.2
            have h2 : |p.2| ≤ T := abs_le.mpr hp.2
            linarith
        _ < T + 1 := by linarith
    have hsmap_ne0 : ∀ p ∈ Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (-T) T, smap p ≠ 0 := by
      intro p hp h0
      have hre := congr_arg Complex.re h0
      simp [smap] at hre
      linarith [hp.1.1]
    have hℓH_cont : ContinuousOn (fun p ↦ ℓ_H (smap p)) (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (-T) T) :=
      hℓH_diff.continuousOn.comp hsmap_cont.continuousOn hsmap_ball
    have hdℓH_cont : ContinuousOn (fun p ↦ deriv ℓ_H (smap p))
        (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (-T) T) :=
      (hℓH_diff.deriv Metric.isOpen_ball).continuousOn.comp hsmap_cont.continuousOn hsmap_ball
    have hoff_cont : ContinuousOn
        (fun p ↦ ∑ ρ ∈ S_off, ((analyticOrderAt L₄ ρ).toNat : ℂ) / (smap p - ρ))
        (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (-T) T) := by
      refine continuousOn_finsetSum _ fun ρ hρ ↦ continuousOn_const.div
        (hsmap_cont.continuousOn.sub continuousOn_const) fun p hp h0 ↦ ?_
      have hρ_mem := Finset.mem_filter.mp hρ
      have hρre : ρ.re ≤ 1 / 2 := (hS_mem ρ hρ_mem.1).2.1
      have heq_re := congr_arg Complex.re (sub_eq_zero.mp h0)
      have heq_im := congr_arg Complex.im (sub_eq_zero.mp h0)
      simp [smap] at heq_re heq_im
      have hre_eq : ρ.re = 1 / 2 := by linarith [hp.1.1]
      have him_le : |ρ.im| ≤ T := by rw [← heq_im]; exact abs_le.mpr hp.2
      exact hρ_mem.2 ⟨hre_eq, him_le⟩
    dsimp only [F_sm]
    refine ((continuousOn_const.mul (by fun_prop : Continuous _).continuousOn).mul ?_)
    refine (((hdℓH_cont.neg.sub hoff_cont).add continuousOn_const).div
      hsmap_cont.continuousOn hsmap_ne0).add ?_
    exact (continuousOn_const.add hℓH_cont).div (hsmap_cont.continuousOn.pow 2)
      (fun p hp ↦ pow_ne_zero 2 (hsmap_ne0 p hp))
  obtain ⟨hFsm_int0, hFsm_lim⟩ := smooth_integral_tendsto hTpos hFsm_cont
  -- Step 4: Log part L_term(ρ, ε, t)
  let Lterm : ℂ → ℝ → ℝ → ℂ := fun ρ ε t ↦
    ((1 - |t| / T : ℝ) : ℂ) *
      (Complex.log ((1 / 2 + (ε : ℂ)) + (t : ℂ) * Complex.I - ρ) /
        ((1 / 2 + (ε : ℂ)) + (t : ℂ) * Complex.I) ^ 2)
  have hLog_int0 : ∀ ρ ∈ S_all, IntervalIntegrable (fun t : ℝ ↦ Lterm ρ 0 t) volume (-T) T :=
    fun ρ hρ ↦ (log_integral_tendsto hT (hS_mem ρ hρ).1 (hS_mem ρ hρ).2.1).1
  have hLog_lim : ∀ ρ ∈ S_all, ∀ x : ℝ,
      Filter.Tendsto
        (fun ε : ℝ ↦ ∫ t in (-T)..T, Lterm ρ ε t * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
        (𝓝[>] (0 : ℝ))
        (nhds (∫ t in (-T)..T, Lterm ρ 0 t * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))) :=
    fun ρ hρ x ↦ (log_integral_tendsto hT (hS_mem ρ hρ).1 (hS_mem ρ hρ).2.1).2 x
  -- Step 5: Spectral limit as ε → 0⁺ for fixed x ≥ X₀
  let E_FT : ℝ → ℂ := fun x ↦
    (∫ t in (-T)..T, F_sm (0, t) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) +
      (1 / (2 * (Real.pi : ℂ))) *
        ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) *
          ∫ t in (-T)..T, Lterm ρ 0 t * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
  let E_tail : ℝ → ℂ := fun x ↦
    ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
      ∫ u in Set.Iic (0 : ℝ),
        Complex.exp ((ρ.im : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ)
  let MainSum : ℝ → ℂ := fun x ↦
    ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
      (Complex.exp ((ρ.im : ℂ) * (x : ℂ) * Complex.I) * ((1 - |ρ.im| / T : ℝ) : ℂ))
  have hspectral_lim : ∀ x : ℝ,
      Filter.Tendsto
        (fun ε : ℝ ↦
          ∫ u in Set.Ioi (0 : ℝ),
            (g_u u : ℂ) * (Real.exp (-ε * u) : ℂ) * (fejerKernel T (x - u) : ℂ))
        (𝓝[>] (0 : ℝ))
        (nhds (E_FT x - MainSum x + E_tail x)) := by
    intro x
    -- Algebraic split for ε ∈ (0, 1/2)
    have hsplit_ev :
        (fun ε : ℝ ↦
          ∫ u in Set.Ioi (0 : ℝ),
            (g_u u : ℂ) * (Real.exp (-ε * u) : ℂ) * (fejerKernel T (x - u) : ℂ)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε : ℝ ↦
          (∫ t in (-T)..T, F_sm (ε, t) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) +
          ((1 / (2 * (Real.pi : ℂ))) *
            ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) *
              ∫ t in (-T)..T, Lterm ρ ε t * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) -
          ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
            ((1 / (2 * (Real.pi : ℂ))) *
              ∫ t in (-T)..T,
                ((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I)) *
                  Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε_ioo
      rw [← fubini_fejer_phi hzf ℓ hℓ_diff hℓ_exp hℓ_int hℓ_eq hTpos hε_ioo.1 x]
      -- Integrability of each piece on (-T)..T for fixed ε ∈ (0, 1/2)
      have hint_sm : IntervalIntegrable
          (fun t : ℝ ↦ F_sm (ε, t) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) volume (-T) T := by
        have hc : ContinuousOn (fun t : ℝ ↦ F_sm (ε, t) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
            (Set.uIcc (-T) T) := by
          rw [Set.uIcc_of_le (by linarith : -T ≤ T)]
          exact (hFsm_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦
            ⟨⟨hε_ioo.1.le, hε_ioo.2.le⟩, ht⟩).mul
            (by fun_prop : Continuous _).continuousOn
        exact hc.intervalIntegrable
      have hint_log : ∀ ρ ∈ S_all, IntervalIntegrable
          (fun t : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) * (((analyticOrderAt L₄ ρ).toNat : ℂ) *
            (Lterm ρ ε t * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)))) volume (-T) T := by
        intro ρ hρ
        have hc : Continuous (fun t : ℝ ↦ Lterm ρ ε t * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) :=
          (continuous_logTerm (T := T) hε_ioo.1 (hS_mem ρ hρ).2.1).mul
            (by fun_prop : Continuous (fun t : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)))
        exact ((hc.intervalIntegrable (-T) T).const_mul _).const_mul _
      have hint_pole : ∀ ρ ∈ S_seg, IntervalIntegrable
          (fun t : ℝ ↦ ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
            ((1 / (2 * (Real.pi : ℂ))) *
              (((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I)) *
                Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)))) volume (-T) T := by
        intro ρ _
        have hc : Continuous (fun t : ℝ ↦
            ((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I)) *
              Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) := by
          exact continuous_fejerPoleWeight hε_ioo.1
        exact ((hc.intervalIntegrable (-T) T).const_mul _).const_mul _
      -- Combine RHS integrals into a single intervalIntegral
      have hint_log_sum : IntervalIntegrable
          (fun t : ℝ ↦ ∑ ρ ∈ S_all, (1 / (2 * (Real.pi : ℂ))) * (((analyticOrderAt L₄ ρ).toNat : ℂ) *
            (Lterm ρ ε t * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)))) volume (-T) T := by
        have heq : (fun t : ℝ ↦ ∑ ρ ∈ S_all, (1 / (2 * (Real.pi : ℂ))) *
            (((analyticOrderAt L₄ ρ).toNat : ℂ) *
              (Lterm ρ ε t * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)))) =
            ∑ ρ ∈ S_all, fun t : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) *
              (((analyticOrderAt L₄ ρ).toNat : ℂ) *
                (Lterm ρ ε t * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))) := by
          ext t; simp [Finset.sum_apply]
        rw [heq]
        exact IntervalIntegrable.sum S_all hint_log
      have hint_pole_sum : IntervalIntegrable
          (fun t : ℝ ↦ ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
            ((1 / (2 * (Real.pi : ℂ))) *
              (((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I)) *
                Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)))) volume (-T) T := by
        have heq : (fun t : ℝ ↦ ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
            ((1 / (2 * (Real.pi : ℂ))) *
              (((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I)) *
                Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)))) =
            ∑ ρ ∈ S_seg, fun t : ℝ ↦ ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
              ((1 / (2 * (Real.pi : ℂ))) *
                (((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I)) *
                  Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))) := by
          ext t; simp [Finset.sum_apply]
        rw [heq]
        exact IntervalIntegrable.sum S_seg hint_pole
      have hlog_comb :
          (1 / (2 * (Real.pi : ℂ))) *
            ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) *
              ∫ t in (-T)..T, Lterm ρ ε t * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) =
          ∫ t in (-T)..T,
            ∑ ρ ∈ S_all, (1 / (2 * (Real.pi : ℂ))) * (((analyticOrderAt L₄ ρ).toNat : ℂ) *
              (Lterm ρ ε t * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))) := by
        rw [intervalIntegral.integral_finsetSum hint_log, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hpole_comb :
          ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
            ((1 / (2 * (Real.pi : ℂ))) *
              ∫ t in (-T)..T,
                ((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I)) *
                  Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =
          ∫ t in (-T)..T,
            ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
              ((1 / (2 * (Real.pi : ℂ))) *
                (((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I)) *
                  Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))) := by
        rw [intervalIntegral.integral_finsetSum hint_pole]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hlog_comb, hpole_comb, ← intervalIntegral.integral_add hint_sm hint_log_sum,
        ← intervalIntegral.integral_sub (hint_sm.add hint_log_sum) hint_pole_sum,
        ← intervalIntegral.integral_const_mul]
      -- Now match integrands pointwise on [-T, T]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
      let s : ℂ := 1 / 2 + (ε : ℂ) + (t : ℂ) * Complex.I
      have hsB : s ∈ Metric.ball (1 / 2 : ℂ) (T + 1) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : s - 1 / 2 = (ε : ℂ) + (t : ℂ) * Complex.I := by dsimp [s]; ring
        rw [hsub]
        calc ‖(ε : ℂ) + (t : ℂ) * Complex.I‖
            ≤ ‖(ε : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |ε| + |t| := by simp [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 / 2 + T := by
              rw [abs_of_pos hε_ioo.1]
              linarith [hε_ioo.2, abs_le.mpr ht]
          _ < T + 1 := by linarith
      have hsre : 1 / 2 < s.re := by simp [s]; linarith [hε_ioo.1]
      have hs0 : s ≠ 0 := by intro h0; have := congr_arg Complex.re h0; simp [s] at this; linarith [hε_ioo.1]
      have hℓs := hℓ_decomp s hsB hsre
      have hds := hderiv_decomp s hsB hsre
      -- Split ∑_{S_all} = ∑_{S_seg} + ∑_{S_off}
      have hsum_split :
          ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ) =
          (∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ)) +
          (∑ ρ ∈ S_off, ((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ)) := by
        simpa [S_seg, S_off] using (Finset.sum_filter_add_sum_filter_not S_all
          (fun ρ ↦ ρ.re = 1 / 2 ∧ |ρ.im| ≤ T)
          (fun ρ ↦ ((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ))).symm
      -- Partial fractions for each ρ ∈ S_seg
      have hpf :
          (∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ)) / s =
          (∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
              (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I))) -
          (∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ) / s := by
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
        have hρ_re : ρ.re = 1 / 2 := (Finset.mem_filter.mp hρ).2.1
        have hρ0 : ρ ≠ 0 := by intro h0; rw [h0] at hρ_re; simp at hρ_re
        have hsρ_eq : s - ρ = (ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [s, hρ_re]
        have hsρ0 : s - ρ ≠ 0 := by
          intro h0; have := congr_arg Complex.re h0; rw [hsρ_eq] at this; simp at this; linarith [hε_ioo.1]
        rw [← hsρ_eq]
        field_simp
        ring
      -- Assemble algebra
      have hphi_eq :
          -(deriv L₄ s / L₄ s) / s + ℓ s / s ^ 2 =
          ((-deriv ℓ_H s - ∑ ρ ∈ S_off, ((analyticOrderAt L₄ ρ).toNat : ℂ) / (s - ρ) +
              ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ) / s +
            (c₀ + ℓ_H s) / s ^ 2) +
          (∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) * Complex.log (s - ρ)) / s ^ 2 -
          ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
            (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I)) := by
        rw [hds, hℓs, hsum_split]
        linear_combination -hpf
      dsimp only [F_sm, Lterm]
      change (1 / (2 * (Real.pi : ℂ))) *
          (((1 - |t| / T : ℝ) : ℂ) * (-(deriv L₄ s / L₄ s) / s + ℓ s / s ^ 2) *
            Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) = _
      rw [hphi_eq]
      have hlog_alg :
          ∑ ρ ∈ S_all, (1 / (2 * (Real.pi : ℂ))) * (((analyticOrderAt L₄ ρ).toNat : ℂ) *
            (((1 - |t| / T : ℝ) : ℂ) * (Complex.log (s - ρ) / s ^ 2) *
              Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))) =
          (1 / (2 * (Real.pi : ℂ))) * (((1 - |t| / T : ℝ) : ℂ) *
            ((∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) * Complex.log (s - ρ)) / s ^ 2) *
            Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) := by
        rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        ring
      have hpole_alg :
          ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
            ((1 / (2 * (Real.pi : ℂ))) *
              (((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I)) *
                Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))) =
          (1 / (2 * (Real.pi : ℂ))) * (((1 - |t| / T : ℝ) : ℂ) *
            (∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
              (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I))) *
            Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        ring
      rw [hlog_alg, hpole_alg]
      ring
    rw [Filter.tendsto_congr' hsplit_ev]
    -- Take limit as ε → 0⁺ of each of the 3 pieces
    have hlim1 := hFsm_lim x
    have hlim2 :
        Filter.Tendsto
          (fun ε : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) *
            ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) *
              ∫ t in (-T)..T, Lterm ρ ε t * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
          (𝓝[>] (0 : ℝ))
          (nhds ((1 / (2 * (Real.pi : ℂ))) *
            ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) *
              ∫ t in (-T)..T, Lterm ρ 0 t * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))) := by
      refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun ρ hρ ↦ tendsto_const_nhds.mul ?_)
      exact hLog_lim ρ hρ x
    have hlim3 :
        Filter.Tendsto
          (fun ε : ℝ ↦
            ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
              ((1 / (2 * (Real.pi : ℂ))) *
                ∫ t in (-T)..T,
                  ((1 - |t| / T : ℝ) : ℂ) * (1 / ((ε : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I)) *
                    Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)))
          (𝓝[>] (0 : ℝ))
          (nhds (MainSum x - E_tail x)) := by
      have heq_sub : MainSum x - E_tail x =
          ∑ ρ ∈ S_seg, ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ *
            (Complex.exp ((ρ.im : ℂ) * (x : ℂ) * Complex.I) * ((1 - |ρ.im| / T : ℝ) : ℂ) -
              ∫ u in Set.Iic (0 : ℝ),
                Complex.exp ((ρ.im : ℂ) * (u : ℂ) * Complex.I) * (fejerKernel T (x - u) : ℂ)) := by
        dsimp [MainSum, E_tail]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ρ _ ↦ by ring
      rw [heq_sub]
      refine tendsto_finsetSum _ fun ρ hρ ↦ tendsto_const_nhds.mul ?_
      exact pole_integral_tendsto hTpos (Finset.mem_filter.mp hρ).2.2 x
    have htot := (hlim1.add hlim2).sub hlim3
    have hlim_eq :
        ((∫ t in (-T)..T, F_sm (0, t) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) +
          (1 / (2 * (Real.pi : ℂ))) *
            ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) *
              ∫ t in (-T)..T, Lterm ρ 0 t * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) -
          (MainSum x - E_tail x) = E_FT x - MainSum x + E_tail x := by
      dsimp [E_FT]
      ring
    rwa [hlim_eq] at htot
  -- Step 6: Pass ε → 0⁺ into the uniform lower bound for all x ≥ X₀
  have hineq_x : ∀ x : ℝ, X₀ ≤ x →
      -(C + 1 / 5) ≤ ε_sign * (E_FT x - MainSum x + E_tail x).re := by
    intro x hx
    have hlim_re :
        Filter.Tendsto
          (fun ε : ℝ ↦
            ε_sign * (∫ u in Set.Ioi (0 : ℝ),
              (g_u u : ℂ) * (Real.exp (-ε * u) : ℂ) * (fejerKernel T (x - u) : ℂ)).re)
          (𝓝[>] (0 : ℝ))
          (nhds (ε_sign * (E_FT x - MainSum x + E_tail x).re)) :=
      tendsto_const_nhds.mul ((Complex.continuous_re.tendsto _).comp (hspectral_lim x))
    have hge_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        -(C + 1 / 5) ≤
          ε_sign * (∫ u in Set.Ioi (0 : ℝ),
            (g_u u : ℂ) * (Real.exp (-ε * u) : ℂ) * (fejerKernel T (x - u) : ℂ)).re := by
      filter_upwards [self_mem_nhdsWithin] with ε hε_pos
      exact hX₀ x hx ε hε_pos
    exact ge_of_tendsto hlim_re hge_ev
  -- Step 7: Show E_FT x + E_tail x → 0 as x → ∞
  have hEFT_lim : Filter.Tendsto E_FT Filter.atTop (nhds 0) := by
    have h1 := tendsto_fourier_interval_zero hTpos hFsm_int0
    have h2 : Filter.Tendsto
        (fun x : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) *
          ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) *
            ∫ t in (-T)..T, Lterm ρ 0 t * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
        Filter.atTop (nhds 0) := by
      have hs : Filter.Tendsto
          (fun x : ℝ ↦ ∑ ρ ∈ S_all, ((analyticOrderAt L₄ ρ).toNat : ℂ) *
            ∫ t in (-T)..T, Lterm ρ 0 t * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
          Filter.atTop (nhds 0) := by
        have hsum0 : (0 : ℂ) = ∑ _ρ ∈ S_all, (0 : ℂ) := by simp
        rw [hsum0]
        refine tendsto_finsetSum S_all fun ρ hρ ↦ ?_
        have hterm := (tendsto_const_nhds (x := ((analyticOrderAt L₄ ρ).toNat : ℂ))).mul
          (tendsto_fourier_interval_zero hTpos (hLog_int0 ρ hρ))
        simpa using hterm
      have hmul := (tendsto_const_nhds (x := (1 / (2 * (Real.pi : ℂ))))).mul hs
      simpa using hmul
    simpa [E_FT] using h1.add h2
  have hEtail_lim : Filter.Tendsto E_tail Filter.atTop (nhds 0) := by
    have hsum0 : (0 : ℂ) = ∑ _ρ ∈ S_seg, (0 : ℂ) := by simp
    dsimp [E_tail]
    rw [hsum0]
    refine tendsto_finsetSum S_seg fun ρ _ ↦ ?_
    have hterm := (tendsto_const_nhds (x := ((analyticOrderAt L₄ ρ).toNat : ℂ) / ρ)).mul
      (tendsto_pole_tail_zero hTpos ρ.im)
    simpa using hterm
  have herr_lim : Filter.Tendsto (fun x : ℝ ↦ E_FT x + E_tail x) Filter.atTop (nhds 0) := by
    simpa using hEFT_lim.add hEtail_lim
  obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp herr_lim) (1 / 5) (by norm_num)
  -- Step 8: Specialize to x = k + δ_shift for sufficiently large k : ℕ
  have hev_k : ∀ᶠ k : ℕ in Filter.atTop, max X₀ X₁ ≤ (k : ℝ) + δ_shift := by
    have hten : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + δ_shift) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact hten.eventually (Filter.eventually_ge_atTop (max X₀ X₁))
  filter_upwards [hev_k] with k hk
  let x : ℝ := (k : ℝ) + δ_shift
  have hx0 : X₀ ≤ x := (le_max_left _ _).trans hk
  have hx1 : X₁ ≤ x := (le_max_right _ _).trans hk
  have hin := hineq_x x hx0
  have herr_small : ‖E_FT x + E_tail x‖ < 1 / 5 := by
    simpa [dist_zero_right] using hX₁ x hx1
  have herr_re : |ε_sign * (E_FT x + E_tail x).re| < 1 / 5 := by
    have hε1 : |ε_sign| = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [abs_mul, hε1, one_mul]
    exact lt_of_le_of_lt (Complex.abs_re_le_norm _) herr_small
  have hre_split : (E_FT x - MainSum x + E_tail x).re = (E_FT x + E_tail x).re - (MainSum x).re := by
    simp; ring
  rw [hre_split] at hin
  have hmain_eq := sum_S_seg_re hT S_all Z hS_mem hS_complete hZ x
  have hv_eq : ∀ g : ℝ,
      (((Circle.exp g : Circle) ^ k : Circle) : ℂ) * (Circle.exp (g * δ_shift) : ℂ) =
        Complex.exp ((g : ℂ) * (x : ℂ) * Complex.I) := by
    intro g
    rw [Circle.coe_pow, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    dsimp [x]
    push_cast
    ring
  have hS_eq :
      (∑ g ∈ Z,
        let v := (((Circle.exp g : Circle) ^ k : Circle) : ℂ) * (Circle.exp (g * δ_shift) : ℂ)
        ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) *
          ((1 - g / T) * (v.re / 2 + g * v.im) / (1 / 4 + g ^ 2))) =
      (MainSum x).re / 2 := by
    have h1 : (MainSum x).re = 2 * ∑ g ∈ Z,
        let v := (((Circle.exp g : Circle) ^ k : Circle) : ℂ) * (Circle.exp (g * δ_shift) : ℂ)
        ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) *
          ((1 - g / T) * (v.re / 2 + g * v.im) / (1 / 4 + g ^ 2)) := by
      rw [hmain_eq]
      congr 1
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      dsimp only
      rw [hv_eq g]
    linarith
  rw [hS_eq]
  have herr_ub : ε_sign * (E_FT x + E_tail x).re < 1 / 5 := (abs_lt.mp herr_re).2
  linarith


/- Section 5: Unified contradiction (both signs) + prime-power reduction + final theorem -/

lemma trig_sin_bound {g T : ℝ} (hg : 0 < g) (hT : 0 < T) (hle : g ≤ T) :
    0 ≤ (1 - g / T) * (g * Real.sin (g / T)) / (1 / 4 + g ^ 2) ∧
    (1 ≤ g → g ≤ T / 2 →
      1 / (8 * T) ≤ (1 - g / T) * (g * Real.sin (g / T)) / (1 / 4 + g ^ 2)) := by
  have h0 : 0 ≤ g / T := div_nonneg hg.le hT.le
  have h1 : g / T ≤ 1 := (div_le_one hT).mpr hle
  have hp : g / T ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsin : (g / T) / 2 ≤ Real.sin (g / T) := by
    have hcoef : (1 : ℝ) / 2 ≤ 2 / Real.pi :=
      (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
    exact (show (g / T) / 2 ≤ 2 / Real.pi * (g / T) by
      nlinarith [mul_le_mul_of_nonneg_right hcoef h0]).trans (Real.mul_le_sin h0 hp)
  have hden : 0 < (1 : ℝ) / 4 + g ^ 2 := by positivity
  have hsin_nn : 0 ≤ Real.sin (g / T) := by linarith
  refine ⟨div_nonneg (mul_nonneg (by linarith) (mul_nonneg hg.le hsin_nn)) hden.le, ?_⟩
  intro hg1 hhalf
  apply (le_div_iff₀ hden).mpr
  calc 1 / (8 * T) * (1 / 4 + g ^ 2)
      ≤ (1 / 2) * (g * ((g / T) / 2)) := by
        field_simp
        nlinarith [sq_nonneg (g - 1)]
    _ ≤ (1 - g / T) * (g * Real.sin (g / T)) := by
        apply mul_le_mul _ _ (by positivity) (by linarith)
        · have ht : g / T ≤ 1 / 2 := (div_le_iff₀ hT).mpr (by linarith)
          linarith
        · exact mul_le_mul_of_nonneg_left hsin hg.le

theorem unified_contradiction {ε_sign C : ℝ} (hε : ε_sign = 1 ∨ ε_sign = -1) (hC : 0 < C)
    (hbound : ∀ᶠ n : ℕ in Filter.atTop, -C * (Real.sqrt n / Real.log n) ≤ ε_sign * J_sum n) :
    False := by
  classical
  have hε_sq : ε_sign * ε_sign = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_abs : |ε_sign| = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨hzf, ℓ, hℓ_diff, hℓ_exp, hℓ_int, hℓ_eq⟩ := pillar1_landau hε hC hbound
  obtain ⟨C_sum, hCsum⟩ := pillar2_zero_sum_bound hzf
  let C_sum' : ℝ := max C_sum 0
  let A : ℝ := 8 * (C + 2 + C_sum' / 2)
  obtain ⟨T, Z, hT, hZ, hmass⟩ := pillar2_zero_count_lower hzf A
  have hTpos : 0 < T := by linarith
  let δ_shift : ℝ := ε_sign / T
  let w : ℝ → ℝ := fun g ↦ ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ)
  let phase : (ℝ → Circle) → ℝ := fun z ↦
    ε_sign * ∑ g ∈ Z,
      let v := (z g : ℂ) * (Circle.exp (g * δ_shift) : ℂ)
      w g * ((1 - g / T) * (v.re / 2 + g * v.im) / (1 / 4 + g ^ 2))
  have hc : Continuous phase := by dsimp only [phase]; fun_prop
  have hatOne : C + 1 < phase 1 := by
    have hr (r : ℝ) : (Circle.exp r : ℂ).re = Real.cos r := Complex.exp_ofReal_mul_I_re r
    have hi (r : ℝ) : (Circle.exp r : ℂ).im = Real.sin r := Complex.exp_ofReal_mul_I_im r
    have hphase1 : phase 1 = ∑ g ∈ Z,
        w g * ((1 - g / T) * (g * Real.sin (g / T) + ε_sign * Real.cos (g / T) / 2) /
          (1 / 4 + g ^ 2)) := by
      dsimp only [phase]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      simp only [Pi.one_apply, Circle.coe_one, one_mul, hr, hi]
      have hcos : Real.cos (g * δ_shift) = Real.cos (g / T) := by
        dsimp [δ_shift]
        rcases hε with rfl | rfl
        · congr 1; ring
        · rw [show g * (-1 / T) = -(g / T) by ring, Real.cos_neg]
      have hsin : Real.sin (g * δ_shift) = ε_sign * Real.sin (g / T) := by
        dsimp [δ_shift]
        rcases hε with rfl | rfl
        · rw [one_mul]; congr 1; ring
        · rw [show g * (-1 / T) = -(g / T) by ring, Real.sin_neg]; ring
      rw [hcos, hsin]
      have hlin : ε_sign * (Real.cos (g / T) / 2 + g * (ε_sign * Real.sin (g / T))) =
          g * Real.sin (g / T) + ε_sign * Real.cos (g / T) / 2 := by
        calc ε_sign * (Real.cos (g / T) / 2 + g * (ε_sign * Real.sin (g / T)))
            = (ε_sign * ε_sign) * (g * Real.sin (g / T)) + ε_sign * Real.cos (g / T) / 2 := by ring
          _ = g * Real.sin (g / T) + ε_sign * Real.cos (g / T) / 2 := by rw [hε_sq, one_mul]
      calc ε_sign * (w g * ((1 - g / T) * (Real.cos (g / T) / 2 + g * (ε_sign * Real.sin (g / T))) /
              (1 / 4 + g ^ 2)))
          = w g * ((1 - g / T) * (ε_sign * (Real.cos (g / T) / 2 + g * (ε_sign * Real.sin (g / T)))) /
              (1 / 4 + g ^ 2)) := by ring
        _ = w g * ((1 - g / T) * (g * Real.sin (g / T) + ε_sign * Real.cos (g / T) / 2) /
              (1 / 4 + g ^ 2)) := by rw [hlin]
    rw [hphase1]
    have hpt : ∀ g ∈ Z,
        w g * ((1 - g / T) * (g * Real.sin (g / T)) / (1 / 4 + g ^ 2)) -
          (1 / 2) * (w g / (1 / 4 + g ^ 2)) ≤
        w g * ((1 - g / T) * (g * Real.sin (g / T) + ε_sign * Real.cos (g / T) / 2) /
          (1 / 4 + g ^ 2)) := by
      intro g hg
      obtain ⟨hg0, hgle, _⟩ := (hZ g).mp hg
      have hw_nn : 0 ≤ w g := by dsimp [w]; positivity
      have hden_pos : 0 < (1 : ℝ) / 4 + g ^ 2 := by positivity
      have h1_nn : 0 ≤ 1 - g / T := sub_nonneg.mpr ((div_le_one hTpos).mpr hgle)
      have h1_le : 1 - g / T ≤ 1 := by linarith [div_nonneg hg0.le hTpos.le]
      have hcos_ge : -1 / 2 ≤ ε_sign * Real.cos (g / T) / 2 := by
        have h1 : |ε_sign * Real.cos (g / T)| ≤ 1 := by
          rw [abs_mul, hε_abs, one_mul]; exact Real.abs_cos_le_one _
        linarith [(abs_le.mp h1).1]
      have hterm_ge : -(1 / 2 : ℝ) ≤ (1 - g / T) * (ε_sign * Real.cos (g / T) / 2) := by
        calc -(1 / 2 : ℝ)
            ≤ (1 - g / T) * (-1 / 2) := by nlinarith
          _ ≤ (1 - g / T) * (ε_sign * Real.cos (g / T) / 2) :=
              mul_le_mul_of_nonneg_left hcos_ge h1_nn
      have hdiv_ge := div_le_div_of_nonneg_right hterm_ge hden_pos.le
      have hmul_ge := mul_le_mul_of_nonneg_left hdiv_ge hw_nn
      have halg :
          w g * ((1 - g / T) * (g * Real.sin (g / T) + ε_sign * Real.cos (g / T) / 2) /
            (1 / 4 + g ^ 2)) =
          w g * ((1 - g / T) * (g * Real.sin (g / T)) / (1 / 4 + g ^ 2)) +
          w g * ((1 - g / T) * (ε_sign * Real.cos (g / T) / 2) / (1 / 4 + g ^ 2)) := by ring
      rw [halg]
      have hneg_alg : -(1 / 2) * (w g / (1 / 4 + g ^ 2)) = w g * (-(1 / 2) / (1 / 4 + g ^ 2)) := by ring
      linarith
    have hsum_ge :
        (∑ g ∈ Z, w g * ((1 - g / T) * (g * Real.sin (g / T)) / (1 / 4 + g ^ 2))) -
          (1 / 2) * (∑ g ∈ Z, w g / (1 / 4 + g ^ 2)) ≤
        ∑ g ∈ Z, w g * ((1 - g / T) * (g * Real.sin (g / T) + ε_sign * Real.cos (g / T) / 2) /
          (1 / 4 + g ^ 2)) := by
      have h1 := Finset.sum_le_sum hpt
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
      exact h1
    let Z_mid : Finset ℝ := Z.filter (fun g ↦ 1 ≤ g ∧ g ≤ T / 2)
    have hpos_ge : (∑ g ∈ Z_mid, w g) / (8 * T) ≤
        ∑ g ∈ Z, w g * ((1 - g / T) * (g * Real.sin (g / T)) / (1 / 4 + g ^ 2)) := by
      have h1 : (∑ g ∈ Z_mid, w g) / (8 * T) ≤
          ∑ g ∈ Z_mid, w g * ((1 - g / T) * (g * Real.sin (g / T)) / (1 / 4 + g ^ 2)) := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun g hg ↦ ?_
        obtain ⟨hgZ, hg1, hg2⟩ := Finset.mem_filter.mp hg
        obtain ⟨hg0, hgle, _⟩ := (hZ g).mp hgZ
        have hh := (trig_sin_bound hg0 hTpos hgle).2 hg1 hg2
        simpa only [div_eq_mul_inv, one_mul] using
          mul_le_mul_of_nonneg_left hh (by dsimp [w]; positivity : 0 ≤ w g)
      have h2 : ∑ g ∈ Z_mid, w g * ((1 - g / T) * (g * Real.sin (g / T)) / (1 / 4 + g ^ 2)) ≤
          ∑ g ∈ Z, w g * ((1 - g / T) * (g * Real.sin (g / T)) / (1 / 4 + g ^ 2)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro g hg _
        obtain ⟨hg0, hgle, _⟩ := (hZ g).mp hg
        exact mul_nonneg (by dsimp [w]; positivity) (trig_sin_bound hg0 hTpos hgle).1
      exact h1.trans h2
    have hneg_le : ∑ g ∈ Z, w g / (1 / 4 + g ^ 2) ≤ C_sum' :=
      (hCsum T Z hT hZ).trans (le_max_left _ _)
    have hmass_div : C + 2 + C_sum' / 2 < (∑ g ∈ Z_mid, w g) / (8 * T) := by
      rw [lt_div_iff₀ (by positivity : 0 < 8 * T)]
      dsimp [A, Z_mid, w] at hmass ⊢
      linarith
    linarith
  let a : ℝ → Circle := fun g ↦ Circle.exp g
  have hrec := mapClusterPt_one_atTop_pow a
  have hnear : {z : ℝ → Circle | C + 1 < phase z} ∈ 𝓝 (1 : ℝ → Circle) :=
    hc.continuousAt.eventually (lt_mem_nhds hatOne)
  have hoften := (mapClusterPt_iff_frequently.mp hrec) _ hnear
  have htail := pillar3_fejer_bound hε hC hbound hzf ℓ hℓ_diff hℓ_exp hℓ_int hℓ_eq hT Z hZ δ_shift
  obtain ⟨k, hlo, hhi⟩ := (hoften.and_eventually htail).exists
  have hphase_eq : phase (a ^ k) =
      ε_sign * ∑ g ∈ Z,
        let v := (((Circle.exp g : Circle) ^ k : Circle) : ℂ) * (Circle.exp (g * δ_shift) : ℂ)
        ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) *
          ((1 - g / T) * (v.re / 2 + g * v.im) / (1 / 4 + g ^ 2)) := by
    dsimp only [phase, a, w]
    simp only [Pi.pow_apply]
  change C + 1 < phase (a ^ k) at hlo
  rw [hphase_eq] at hlo
  exact not_lt_of_ge hhi hlo

lemma weighted_prime_power_race (n : ℕ) :
    let oddSquares := (Nat.primesLE n.sqrt).filter (fun p ↦ p % 2 = 1)
    |J_sum n - ((n.primeCountingMod 4 1 : ℝ) - n.primeCountingMod 4 3) - (oddSquares.card : ℝ) / 2|
      ≤ (⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) * (Nat.log 2 n : ℝ) := by
  let S (a : ℕ) := (Nat.primesLE n).filter fun p ↦ p ^ a ≤ n
  let w (a : ℕ) := ∑ p ∈ S a, (ZMod.χ₄ (p : ZMod 4) : ℝ) ^ a / a
  let L := Nat.log 2 n
  let U := (Nat.primesLE n.sqrt).filter fun p ↦ p % 2 = 1
  let R := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  change |(∑ j ∈ Finset.range L, w (j + 1)) -
    ((n.primeCountingMod 4 1 : ℝ) - n.primeCountingMod 4 3) - (U.card : ℝ) / 2| ≤ (R : ℝ) * L
  have hχ (p : ℕ) : (ZMod.χ₄ (p : ZMod 4) : ℝ) =
      (if p % 4 = 1 then 1 else 0) - (if p % 4 = 3 then 1 else 0) := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> norm_num <;> omega
  have hcount (r : ℕ) : (n.primeCountingMod 4 (r : ZMod 4) : ℝ) =
      ∑ p ∈ Nat.primesLE n, if p % 4 = r % 4 then 1 else 0 := by
    rw [Nat.primeCountingMod_natCast_eq_card_filter_mod,
      Nat.primesLE_eq_filter_Icc_one, Finset.sum_boole, Finset.filter_filter]
  have h₁ : w 1 = (n.primeCountingMod 4 1 : ℝ) - n.primeCountingMod 4 3 := by
    have hs : S 1 = Nat.primesLE n := by
      ext p
      simp [S, Nat.mem_primesLE]
      tauto
    have hc₁ := hcount 1
    have hc₃ := hcount 3
    norm_num at hc₁ hc₃
    simp only [w, hs, pow_one, Nat.cast_one, div_one, hχ, Finset.sum_sub_distrib]
    rw [hc₁, hc₃]
    simp
  have h₂ : w 2 = (U.card : ℝ) / 2 := by
    have hs : S 2 = Nat.primesLE n.sqrt := by
      ext p
      simp only [S, Finset.mem_filter, Nat.mem_primesLE, Nat.le_sqrt']
      constructor
      · rintro ⟨⟨_, hprime⟩, hpow⟩
        exact ⟨hpow, hprime⟩
      · rintro ⟨hpow, hprime⟩
        exact ⟨⟨(Nat.le_sqrt'.mpr hpow).trans (Nat.sqrt_le_self n), hprime⟩, hpow⟩
    dsimp only [w, U]
    rw [hs, ← Finset.sum_div]
    congr 1
    rw [← Finset.sum_boole (R := ℝ)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hχ]
    split_ifs <;> norm_num <;> omega
  have vanish (a : ℕ) (ha : L < a) : w a = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hp, hpow⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hprime⟩ := Nat.mem_primesLE.mp hp
    have hh := Nat.le_log_of_pow_le (by decide : 1 < 2)
      ((Nat.pow_le_pow_left hprime.two_le a).trans hpow)
    exact (not_lt_of_ge hh ha).elim
  have splitSum : (∑ j ∈ Finset.range L, w (j + 1)) =
      w 1 + w 2 + ∑ j ∈ Finset.range L, w (2 + j + 1) := by
    calc _ = ∑ j ∈ Finset.range (L + 2), w (j + 1) := by
          rw [Finset.sum_range_add]
          have hz : ∑ j ∈ Finset.range 2, w (L + j + 1) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ vanish _ (by omega)
          rw [hz, add_zero]
      _ = _ := by
          rw [Nat.add_comm L 2, Finset.sum_range_add]
          simp [Finset.sum_range_succ]
  have tail (a : ℕ) (ha : 3 ≤ a) : |w a| ≤ (R : ℝ) := by
    have hsize : (S a).card ≤ R := by
      calc (S a).card ≤ (Finset.Icc 1 R).card := by
            apply Finset.card_le_card
            intro p hp
            obtain ⟨hp, hpow⟩ := Finset.mem_filter.mp hp
            obtain ⟨_, prime⟩ := Nat.mem_primesLE.mp hp
            have cube : p ^ 3 ≤ n := (Nat.pow_le_pow_right prime.pos ha).trans hpow
            have hc : (p : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast cube
            have hc' := Real.rpow_le_rpow (by positivity) hc (by norm_num : 0 ≤ (1 / 3 : ℝ))
            rw [← Real.rpow_natCast_mul (by positivity)] at hc'
            norm_num at hc'
            exact Finset.mem_Icc.mpr ⟨prime.one_le, (Nat.le_floor_iff (by positivity)).2 hc'⟩
        _ = R := by simp
    calc |w a| ≤ ∑ p ∈ S a, |(ZMod.χ₄ (p : ZMod 4) : ℝ) ^ a / a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ S a, (1 : ℝ) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have hz : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
          rw [abs_div, abs_pow, abs_of_pos hz, div_le_iff₀ hz, one_mul]
          have hh : |(ZMod.χ₄ (p : ZMod 4) : ℝ)| ≤ 1 := by
            rw [hχ]
            split_ifs <;> norm_num
          have ht := pow_le_pow_left₀ (abs_nonneg _) hh a
          simpa using ht.trans (by simpa using (show (1 : ℝ) ≤ a by exact_mod_cast (show 1 ≤ a by omega)))
      _ ≤ (R : ℝ) := by simpa using (show ((S a).card : ℝ) ≤ R by exact_mod_cast hsize)
  rw [splitSum, ← h₁, ← h₂]
  have he : w 1 + w 2 + ∑ j ∈ Finset.range L, w (2 + j + 1) - w 1 - w 2 =
      ∑ j ∈ Finset.range L, w (2 + j + 1) := by abel
  rw [he]
  calc _ ≤ ∑ j ∈ Finset.range L, |w (2 + j + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range L, (R : ℝ) := Finset.sum_le_sum fun j _ ↦ tail _ (by omega)
    _ = (R : ℝ) * L := by simp [mul_comm]

lemma prime_race_budget :
    ∀ᶠ n : ℕ in Filter.atTop, 1 < n ∧
      (n.sqrt.primeCounting : ℝ) / 2 ≤ 3 * (Real.sqrt n / Real.log n) ∧
      (n : ℝ) ^ (1 / 3 : ℝ) * (Nat.log 2 n : ℝ) ≤ Real.sqrt n / Real.log n := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hp := (Real.tendsto_sqrt_atTop.comp hn).eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  have ht := hn.eventually
    ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 6)).bound
       (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
  filter_upwards [hp, ht, eventually_gt_atTop 1] with n hp ht hn'
  have n0 : (0 : ℝ) ≤ n := by positivity
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn')
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs := Real.sqrt_nonneg (n : ℝ)
  have h4 : Real.log 4 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hr : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  refine ⟨hn', ?_, ?_⟩
  · change (Nat.primeCounting ⌊Real.sqrt (n : ℝ)⌋₊ : ℝ) ≤
      (Real.log 4 + 1) * Real.sqrt n / Real.log (Real.sqrt n) at hp
    rw [Real.nat_floor_real_sqrt_eq_nat_sqrt, Real.log_sqrt n0] at hp
    have hh := (le_div_iff₀ (half_pos hl)).mp hp
    rw [← mul_div_assoc, le_div_iff₀ hl]
    nlinarith [mul_nonneg (sub_nonneg.mpr h4) hs]
  · have hp3 : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have h16 : 0 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by positivity
    change ‖Real.log (n : ℝ) ^ (2 : ℝ)‖ ≤ Real.log 2 * ‖(n : ℝ) ^ (1 / 6 : ℝ)‖ at ht
    rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg h16] at ht
    have hlog := Real.natLog_le_logb n 2
    rw [Real.logb] at hlog
    push_cast at hlog
    rw [le_div_iff₀ hl2] at hlog
    have hprod : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = Real.sqrt n := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < n), show (1 / 3 : ℝ) + 1 / 6 = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]
    apply (le_div_iff₀ hl).mpr
    apply (mul_le_mul_iff_left₀ hl2).mp
    nlinarith only [mul_le_mul_of_nonneg_right ht hp3,
      mul_le_mul_of_nonneg_right hlog (mul_nonneg hp3 hl.le), hprod,
      congrArg (fun x : ℝ ↦ x * Real.log 2) hprod]

lemma prime_race_correction :
    ∀ᶠ n : ℕ in Filter.atTop,
      let D := (n.primeCountingMod 4 1 : ℝ) - n.primeCountingMod 4 3
      let s := Real.sqrt n / Real.log n;
      -s ≤ J_sum n - D ∧ J_sum n - D ≤ 4 * s := by
  filter_upwards [prime_race_budget] with n hn
  obtain ⟨_, hs, ht⟩ := hn
  let D := (n.primeCountingMod 4 1 : ℝ) - n.primeCountingMod 4 3
  let s := Real.sqrt n / Real.log n
  let Q := (Nat.primesLE n.sqrt).filter (fun p ↦ p % 2 = 1)
  change -s ≤ J_sum n - D ∧ J_sum n - D ≤ 4 * s
  change (_ : ℝ) ≤ 3 * s at hs
  change _ ≤ s at ht
  have hb := weighted_prime_power_race n
  change |J_sum n - D - (Q.card : ℝ) / 2| ≤ (⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) * Nat.log 2 n at hb
  have hf := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (1 / 3 : ℝ))
  have he := hb.trans ((mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (Nat.log 2 n))).trans ht)
  have hq : (Q.card : ℝ) ≤ n.sqrt.primeCounting := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (Nat.primesLE_card_eq_primeCounting n.sqrt).le
  have ⟨hlo, hhi⟩ := abs_le.mp he
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) Q.card]

lemma J_sum_neg_frequently :
    ∀ N : ℕ, ∃ n ≥ N, J_sum n < -(Real.sqrt n / Real.log n) := by
  intro N
  by_contra h
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      -(1 : ℝ) * (Real.sqrt n / Real.log n) ≤ (1 : ℝ) * J_sum n := by
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hge : -(Real.sqrt n / Real.log n) ≤ J_sum n := le_of_not_gt fun hlt ↦ h ⟨n, hn, hlt⟩
    linarith
  exact unified_contradiction (Or.inl rfl) zero_lt_one hbound

lemma J_sum_pos_frequently :
    ∀ N : ℕ, ∃ n ≥ N, 4 * (Real.sqrt n / Real.log n) < J_sum n := by
  intro N
  by_contra h
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      -(4 : ℝ) * (Real.sqrt n / Real.log n) ≤ (-1 : ℝ) * J_sum n := by
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hle : J_sum n ≤ 4 * (Real.sqrt n / Real.log n) := le_of_not_gt fun hgt ↦ h ⟨n, hn, hgt⟩
    linarith
  exact unified_contradiction (Or.inr rfl) (by norm_num) hbound

end GoldbachChebyshevModFour

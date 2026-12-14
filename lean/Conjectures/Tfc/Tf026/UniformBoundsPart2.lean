import Conjectures.Tfc.Tf026.UniformBoundsPart1

/-!
# Module A (Part 2) for TF026: Uniform ground envelopes, Riesz compactness, and limit passage

Section 3 of the TF026 proof:
- Shifted ball Riesz integral and uniform two/three-region bound (`riesz_three_region_bound`);
- Uniform weighted Riesz estimate `(3.2)` (`riesz_weighted_estimate`);
- First absorption (`‖V‖_∞`), radial tail bound, individual decay bootstrap, and second absorption
  (`uniform_ground_envelopes`);
- Uniform local equicontinuity, Arzela-Ascoli weighted compactness in `X_σ`
  (`riesz_weighted_compactness`), and Riesz potential limit passage as `α_j → 2`
  (`riesz_potential_pass`, `riesz_potential_pass_L1`).
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TF026

open TfcTf000

/-! ### Section 3a: Shifted ball Riesz integral and uniform decay bound -/

lemma integral_ball_shift_rieszKernel {N : ℕ} (hN : 1 ≤ N) {α R : ℝ}
    (hα : 0 < α) (hαN : α < (N : ℝ)) (hR : 0 < R) (x : Space N) :
    IntegrableOn (fun y : Space N => rieszKernel N α (x - y)) (Metric.ball x R) (lebesgue N) ∧
    (∫ y in Metric.ball x R, rieszKernel N α (x - y) ∂lebesgue N) =
      rieszConstant N α * sphereArea N * R ^ α / α := by
  have hsub : MeasurePreserving (fun y : Space N => x - y) (lebesgue N) (lebesgue N) := by
    unfold lebesgue
    exact Measure.measurePreserving_sub_left volume x
  have himg : (fun y : Space N => x - y) ⁻¹' Metric.ball (0 : Space N) R = Metric.ball x R := by
    ext y
    simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  have hint0 : IntegrableOn (fun z : Space N => rieszKernel N α z)
      (Metric.ball (0 : Space N) R) (lebesgue N) :=
    rieszKernel_integrableOn_ball hN hα hαN R
  refine ⟨?_, ?_⟩
  · rw [← himg]
    exact (hsub.integrableOn_comp_preimage (Homeomorph.subLeft x).measurableEmbedding).mpr hint0
  · rw [← himg]
    have hcomp := hsub.setIntegral_preimage_emb (Homeomorph.subLeft x).measurableEmbedding
      (fun z : Space N => rieszKernel N α z) (Metric.ball (0 : Space N) R)
    rw [hcomp]
    exact integral_ball_rieszKernel hN hα hαN hR

lemma rieszKernel_integrable_mul_decay {N : ℕ} {α β C_f : ℝ}
    (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < (N : ℝ)) (hβ : (N : ℝ) < β) (hCf : 0 ≤ C_f)
    {f : Space N → ℝ} (hf_meas : AEStronglyMeasurable f (lebesgue N))
    (hf_bd : ∀ y : Space N, |f y| ≤ C_f * decay β y) (x : Space N) :
    Integrable (fun y : Space N => rieszKernel N α (x - y) * f y) (lebesgue N) := by
  have hβ0 : 0 ≤ β := (Nat.cast_nonneg N).trans hβ.le
  have hc_pos : 0 < rieszConstant N α := rieszConstant_pos hα hαN
  have hker_meas : AEStronglyMeasurable (fun y : Space N => rieszKernel N α (x - y)) (lebesgue N) :=
    ((rieszKernel_measurable N α).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun y : Space N => rieszKernel N α (x - y) * f y) (lebesgue N) :=
    hker_meas.mul hf_meas
  let B : Set (Space N) := Metric.ball x 1
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hint_in : IntegrableOn (fun y : Space N => rieszKernel N α (x - y) * f y) B (lebesgue N) := by
    have hshift := (integral_ball_shift_rieszKernel hN hα hαN zero_lt_one x).1
    refine (hshift.const_mul C_f).mono' hmeas.restrict (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rieszKernel_nonneg hα hαN _)]
    have hfC : |f y| ≤ C_f := (hf_bd y).trans (by
      calc
        C_f * decay β y ≤ C_f * 1 := mul_le_mul_of_nonneg_left (decay_le_one hβ0 y) hCf
        _ = C_f := mul_one C_f)
    calc
      rieszKernel N α (x - y) * |f y| ≤ rieszKernel N α (x - y) * C_f :=
        mul_le_mul_of_nonneg_left hfC (rieszKernel_nonneg hα hαN _)
      _ = C_f * rieszKernel N α (x - y) := mul_comm _ _
  have hint_out : IntegrableOn (fun y : Space N => rieszKernel N α (x - y) * f y) Bᶜ (lebesgue N) := by
    have hdec : Integrable (fun y : Space N => (rieszConstant N α * C_f) * decay β y) (lebesgue N) :=
      (decay_integrable hβ).const_mul _
    refine hdec.integrableOn.mono' hmeas.restrict ?_
    rw [ae_restrict_iff' hB_meas.compl]
    refine Eventually.of_forall fun y hy => ?_
    have hge : 1 ≤ ‖x - y‖ := by
      simpa [B, Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
    have hne : x - y ≠ 0 := by intro h0; rw [h0, norm_zero] at hge; linarith
    rw [rieszKernel_eq_of_ne_zero N α hne, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _))]
    have hrpow : ‖x - y‖ ^ (α - (N : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hge (by linarith)
    calc
      rieszConstant N α * ‖x - y‖ ^ (α - (N : ℝ)) * |f y|
          ≤ rieszConstant N α * 1 * (C_f * decay β y) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrpow hc_pos.le) (hf_bd y) (abs_nonneg _)
              (by positivity)
      _ = rieszConstant N α * C_f * decay β y := by ring
  rw [← integrableOn_univ, ← Set.union_compl_self B]
  exact hint_in.union hint_out

theorem riesz_three_region_bound {N : ℕ} {α₀ β : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α₀) (hα₀2 : α₀ < 2) (hβ : (N : ℝ) < β) :
    ∃ C_3 : ℝ, 0 < C_3 ∧
      ∀ α : ℝ, α₀ ≤ α → α ≤ 2 →
        ∀ C_f : ℝ, 0 ≤ C_f →
          ∀ f : Space N → ℝ, AEStronglyMeasurable f (lebesgue N) →
            (∀ y : Space N, |f y| ≤ C_f * decay β y) →
            ∀ x : Space N,
              Integrable (fun y : Space N => rieszKernel N α (x - y) * f y) (lebesgue N) ∧
              |TfcTf000.SmallSetInteraction.densityPotential N α f x| ≤
                C_3 * C_f * decay ((N : ℝ) - 2) x := by
  obtain ⟨_, c_max, _, hc_max, hcb⟩ := rieszConstant_uniform_bounds hN hα₀ hα₀2.le
  have hN1 : 1 ≤ N := by omega
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  have hm_pos : 0 < (N : ℝ) - 2 := sub_pos.mpr hN2
  have hβ0 : 0 ≤ β := (Nat.cast_nonneg N).trans hβ.le
  have hdec_int : Integrable (decay (N := N) β) (lebesgue N) := decay_integrable hβ
  let I_dec : ℝ := ∫ y : Space N, decay β y ∂lebesgue N
  have hI_dec_nn : 0 ≤ I_dec := integral_nonneg fun y => decay_nonneg β y
  let M_near : ℝ := (3 : ℝ) ^ ((N : ℝ) - 2) * (c_max * sphereArea N / α₀ + c_max * I_dec)
  let M_far : ℝ := (4 : ℝ) ^ ((N : ℝ) - 2) * (c_max * sphereArea N / α₀ + c_max * I_dec)
  let C_3 : ℝ := max M_near M_far + 1
  have hC3_pos : 0 < C_3 := by
    have hsp := sphereArea_pos hN1
    have hM1 : 0 ≤ M_near := by dsimp only [M_near]; positivity
    dsimp only [C_3]
    linarith [le_max_left M_near M_far]
  refine ⟨C_3, hC3_pos, fun α hα1 hα2 C_f hCf f hf_meas hf_bd x => ?_⟩
  have hα_pos : 0 < α := hα₀.trans_le hα1
  have hα_ltN : α < (N : ℝ) := hα2.trans_lt hN2
  have hc_le : rieszConstant N α ≤ c_max := (hcb α ⟨hα1, hα2⟩).2
  have hc_pos : 0 < rieszConstant N α := rieszConstant_pos hα_pos hα_ltN
  have hint := rieszKernel_integrable_mul_decay hN1 hα_pos hα_ltN hβ hCf hf_meas hf_bd x
  refine ⟨hint, ?_⟩
  unfold TfcTf000.SmallSetInteraction.densityPotential
  by_cases hx2 : ‖x‖ < 2
  · -- Small x: split at B(x, 1)
    let B : Set (Space N) := Metric.ball x 1
    have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have hshift := integral_ball_shift_rieszKernel hN1 hα_pos hα_ltN zero_lt_one x
    have hIn : (∫ y in B, |rieszKernel N α (x - y) * f y| ∂lebesgue N) ≤
        C_f * (c_max * sphereArea N / α₀) := by
      calc
        (∫ y in B, |rieszKernel N α (x - y) * f y| ∂lebesgue N)
            ≤ ∫ y in B, C_f * rieszKernel N α (x - y) ∂lebesgue N := by
              refine setIntegral_mono_on hint.norm.integrableOn (hshift.1.const_mul C_f) hB_meas fun y _ => ?_
              rw [abs_mul, abs_of_nonneg (rieszKernel_nonneg hα_pos hα_ltN _)]
              have hfC : |f y| ≤ C_f := (hf_bd y).trans (by
                calc C_f * decay β y ≤ C_f * 1 := mul_le_mul_of_nonneg_left (decay_le_one hβ0 y) hCf
                  _ = C_f := mul_one C_f)
              calc
                rieszKernel N α (x - y) * |f y| ≤ rieszKernel N α (x - y) * C_f :=
                  mul_le_mul_of_nonneg_left hfC (rieszKernel_nonneg hα_pos hα_ltN _)
                _ = C_f * rieszKernel N α (x - y) := mul_comm _ _
        _ = C_f * (rieszConstant N α * sphereArea N / α) := by
              rw [integral_const_mul, hshift.2, Real.one_rpow, mul_one]
        _ ≤ C_f * (c_max * sphereArea N / α₀) := by
              refine mul_le_mul_of_nonneg_left ?_ hCf
              have hsp := sphereArea_pos hN1
              exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hc_le hsp.le) hα₀ hα1
    have hOut : (∫ y in Bᶜ, |rieszKernel N α (x - y) * f y| ∂lebesgue N) ≤
        C_f * (c_max * I_dec) := by
      calc
        (∫ y in Bᶜ, |rieszKernel N α (x - y) * f y| ∂lebesgue N)
            ≤ ∫ y in Bᶜ, (c_max * C_f) * decay β y ∂lebesgue N := by
              refine setIntegral_mono_on hint.norm.integrableOn (hdec_int.const_mul _).integrableOn
                hB_meas.compl fun y hy => ?_
              have hge : 1 ≤ ‖x - y‖ := by
                simpa [B, Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
              have hne : x - y ≠ 0 := by intro h0; rw [h0, norm_zero] at hge; linarith
              rw [abs_mul, abs_of_nonneg (rieszKernel_nonneg hα_pos hα_ltN _),
                rieszKernel_eq_of_ne_zero N α hne]
              have hrpow : ‖x - y‖ ^ (α - (N : ℝ)) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos hge (by linarith)
              calc
                rieszConstant N α * ‖x - y‖ ^ (α - (N : ℝ)) * |f y|
                    ≤ c_max * 1 * (C_f * decay β y) :=
                      mul_le_mul (mul_le_mul hc_le hrpow (Real.rpow_nonneg (norm_nonneg _) _) hc_max.le)
                        (hf_bd y) (abs_nonneg _) (by positivity)
                _ = (c_max * C_f) * decay β y := by ring
        _ ≤ ∫ y : Space N, (c_max * C_f) * decay β y ∂lebesgue N :=
              setIntegral_le_integral (hdec_int.const_mul _)
                (Eventually.of_forall fun y => mul_nonneg (by positivity) (decay_nonneg β y))
        _ = C_f * (c_max * I_dec) := by rw [integral_const_mul]; dsimp only [I_dec]; ring
    have hdec_ge : (3 : ℝ) ^ (-((N : ℝ) - 2)) ≤ decay ((N : ℝ) - 2) x :=
      Real.rpow_le_rpow_of_nonpos (bracket_pos x) (by linarith) (by linarith)
    have h1le : 1 ≤ (3 : ℝ) ^ ((N : ℝ) - 2) * decay ((N : ℝ) - 2) x := by
      have hmul := mul_le_mul_of_nonneg_left hdec_ge
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) ((N : ℝ) - 2))
      rwa [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), add_neg_cancel, Real.rpow_zero] at hmul
    have habs : |∫ y : Space N, rieszKernel N α (x - y) * f y ∂lebesgue N| ≤
        C_f * (c_max * sphereArea N / α₀ + c_max * I_dec) := by
      calc
        |∫ y : Space N, rieszKernel N α (x - y) * f y ∂lebesgue N|
            ≤ ∫ y : Space N, |rieszKernel N α (x - y) * f y| ∂lebesgue N := abs_integral_le_integral_abs
        _ = (∫ y in B, |rieszKernel N α (x - y) * f y| ∂lebesgue N) +
              (∫ y in Bᶜ, |rieszKernel N α (x - y) * f y| ∂lebesgue N) :=
              (integral_add_compl hB_meas hint.norm).symm
        _ ≤ C_f * (c_max * sphereArea N / α₀) + C_f * (c_max * I_dec) := by exact add_le_add hIn hOut
        _ = C_f * (c_max * sphereArea N / α₀ + c_max * I_dec) := by ring
    have hM_le : M_near ≤ C_3 := (le_max_left M_near M_far).trans (by dsimp only [C_3]; linarith)
    calc
      |∫ y : Space N, rieszKernel N α (x - y) * f y ∂lebesgue N|
          ≤ C_f * (c_max * sphereArea N / α₀ + c_max * I_dec) * 1 := by linarith
      _ ≤ C_f * (c_max * sphereArea N / α₀ + c_max * I_dec) *
            ((3 : ℝ) ^ ((N : ℝ) - 2) * decay ((N : ℝ) - 2) x) :=
            mul_le_mul_of_nonneg_left h1le (by have hsp := sphereArea_pos hN1; positivity)
      _ = M_near * C_f * decay ((N : ℝ) - 2) x := by dsimp only [M_near]; ring
      _ ≤ C_3 * C_f * decay ((N : ℝ) - 2) x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le hCf) (decay_nonneg _ x)
  · -- Large x: ‖x‖ ≥ 2, split at B(x, ‖x‖ / 2)
    have hr2 : 2 ≤ ‖x‖ := le_of_not_gt hx2
    let r : ℝ := ‖x‖
    have hr_half_ge1 : 1 ≤ r / 2 := by dsimp only [r]; linarith
    have hr_half_pos : 0 < r / 2 := by linarith
    have h4dec : (r / 2) ^ (-((N : ℝ) - 2)) ≤ (4 : ℝ) ^ ((N : ℝ) - 2) * decay ((N : ℝ) - 2) x := by
      have h1r : 1 + ‖x‖ ≤ 4 * (r / 2) := by dsimp only [r]; linarith
      have hpow := Real.rpow_le_rpow_of_nonpos (bracket_pos x) h1r (by linarith : -((N : ℝ) - 2) ≤ 0)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hr_half_pos.le] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) ((N : ℝ) - 2))
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4), add_neg_cancel,
        Real.rpow_zero, one_mul] at hmul
      exact hmul
    let B : Set (Space N) := Metric.ball x (r / 2)
    have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have hshift := integral_ball_shift_rieszKernel hN1 hα_pos hα_ltN hr_half_pos x
    have hIn : (∫ y in B, |rieszKernel N α (x - y) * f y| ∂lebesgue N) ≤
        (c_max * sphereArea N / α₀) * C_f * ((4 : ℝ) ^ ((N : ℝ) - 2) * decay ((N : ℝ) - 2) x) := by
      calc
        (∫ y in B, |rieszKernel N α (x - y) * f y| ∂lebesgue N)
            ≤ ∫ y in B, (C_f * (r / 2) ^ (-β)) * rieszKernel N α (x - y) ∂lebesgue N := by
              refine setIntegral_mono_on hint.norm.integrableOn (hshift.1.const_mul _) hB_meas fun y hy => ?_
              have hxy : ‖x - y‖ < r / 2 := by
                simpa [B, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
              have hy_ge : r / 2 ≤ 1 + ‖y‖ := by
                have htri := norm_sub_le x y
                have htri2 : r ≤ ‖x - y‖ + ‖y‖ := by
                  have := norm_add_le (x - y) y
                  simpa [sub_add_cancel] using this
                linarith
              have hdec_y : decay β y ≤ (r / 2) ^ (-β) :=
                Real.rpow_le_rpow_of_nonpos hr_half_pos hy_ge (by linarith)
              rw [abs_mul, abs_of_nonneg (rieszKernel_nonneg hα_pos hα_ltN _)]
              calc
                rieszKernel N α (x - y) * |f y|
                    ≤ rieszKernel N α (x - y) * (C_f * (r / 2) ^ (-β)) :=
                      mul_le_mul_of_nonneg_left ((hf_bd y).trans (mul_le_mul_of_nonneg_left hdec_y hCf))
                        (rieszKernel_nonneg hα_pos hα_ltN _)
                _ = (C_f * (r / 2) ^ (-β)) * rieszKernel N α (x - y) := mul_comm _ _
        _ = (C_f * (r / 2) ^ (-β)) * (rieszConstant N α * sphereArea N * (r / 2) ^ α / α) := by
              rw [integral_const_mul, hshift.2]
        _ = (rieszConstant N α * sphereArea N / α) * C_f * (r / 2) ^ (α - β) := by
              have hpow : (r / 2) ^ (-β) * (r / 2) ^ α = (r / 2) ^ (α - β) := by
                rw [← Real.rpow_add hr_half_pos]; congr 1; ring
              calc
                (C_f * (r / 2) ^ (-β)) * (rieszConstant N α * sphereArea N * (r / 2) ^ α / α)
                    = (rieszConstant N α * sphereArea N / α) * C_f * ((r / 2) ^ (-β) * (r / 2) ^ α) := by ring
                _ = _ := by rw [hpow]
        _ ≤ (c_max * sphereArea N / α₀) * C_f * ((4 : ℝ) ^ ((N : ℝ) - 2) * decay ((N : ℝ) - 2) x) := by
              have hsp := sphereArea_pos hN1
              have h1 : rieszConstant N α * sphereArea N / α ≤ c_max * sphereArea N / α₀ :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hc_le hsp.le) hα₀ hα1
              have h2 : (r / 2) ^ (α - β) ≤ (r / 2) ^ (-((N : ℝ) - 2)) :=
                Real.rpow_le_rpow_of_exponent_le hr_half_ge1 (by linarith)
              exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hCf) (h2.trans h4dec)
                (Real.rpow_nonneg hr_half_pos.le _) (by positivity)
    have hOut : (∫ y in Bᶜ, |rieszKernel N α (x - y) * f y| ∂lebesgue N) ≤
        (c_max * I_dec) * C_f * ((4 : ℝ) ^ ((N : ℝ) - 2) * decay ((N : ℝ) - 2) x) := by
      let K_out : ℝ := c_max * ((4 : ℝ) ^ ((N : ℝ) - 2) * decay ((N : ℝ) - 2) x) * C_f
      have hK_out_nn : 0 ≤ K_out :=
        mul_nonneg (mul_nonneg hc_max.le (mul_nonneg (by positivity) (decay_nonneg _ x))) hCf
      calc
        (∫ y in Bᶜ, |rieszKernel N α (x - y) * f y| ∂lebesgue N)
            ≤ ∫ y in Bᶜ, K_out * decay β y ∂lebesgue N := by
              refine setIntegral_mono_on hint.norm.integrableOn (hdec_int.const_mul K_out).integrableOn
                hB_meas.compl fun y hy => ?_
              have hge : r / 2 ≤ ‖x - y‖ := by
                simpa [B, Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
              have hne : x - y ≠ 0 := by intro h0; rw [h0, norm_zero] at hge; linarith
              rw [abs_mul, abs_of_nonneg (rieszKernel_nonneg hα_pos hα_ltN _),
                rieszKernel_eq_of_ne_zero N α hne]
              have hpow1 : ‖x - y‖ ^ (α - (N : ℝ)) ≤ (r / 2) ^ (α - (N : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos hr_half_pos hge (by linarith)
              have hpow2 : (r / 2) ^ (α - (N : ℝ)) ≤ (r / 2) ^ (-((N : ℝ) - 2)) :=
                Real.rpow_le_rpow_of_exponent_le hr_half_ge1 (by linarith)
              have hker_le : rieszConstant N α * ‖x - y‖ ^ (α - (N : ℝ)) ≤
                  c_max * ((4 : ℝ) ^ ((N : ℝ) - 2) * decay ((N : ℝ) - 2) x) :=
                mul_le_mul hc_le ((hpow1.trans hpow2).trans h4dec)
                  (Real.rpow_nonneg (norm_nonneg _) _) hc_max.le
              calc
                rieszConstant N α * ‖x - y‖ ^ (α - (N : ℝ)) * |f y|
                    ≤ (c_max * ((4 : ℝ) ^ ((N : ℝ) - 2) * decay ((N : ℝ) - 2) x)) * (C_f * decay β y) :=
                      mul_le_mul hker_le (hf_bd y) (abs_nonneg _)
                        (mul_nonneg hc_max.le (mul_nonneg (by positivity) (decay_nonneg _ x)))
                _ = K_out * decay β y := by dsimp only [K_out]; ring
        _ ≤ ∫ y : Space N, K_out * decay β y ∂lebesgue N :=
              setIntegral_le_integral (hdec_int.const_mul K_out)
                (Eventually.of_forall fun y => mul_nonneg hK_out_nn (decay_nonneg β y))
        _ = (c_max * I_dec) * C_f * ((4 : ℝ) ^ ((N : ℝ) - 2) * decay ((N : ℝ) - 2) x) := by
              rw [integral_const_mul]; dsimp only [K_out, I_dec]; ring
    have hM_le : M_far ≤ C_3 := (le_max_right M_near M_far).trans (by dsimp only [C_3]; linarith)
    calc
      |∫ y : Space N, rieszKernel N α (x - y) * f y ∂lebesgue N|
          ≤ ∫ y : Space N, |rieszKernel N α (x - y) * f y| ∂lebesgue N := abs_integral_le_integral_abs
      _ = (∫ y in B, |rieszKernel N α (x - y) * f y| ∂lebesgue N) +
            (∫ y in Bᶜ, |rieszKernel N α (x - y) * f y| ∂lebesgue N) :=
            (integral_add_compl hB_meas hint.norm).symm
      _ ≤ (c_max * sphereArea N / α₀) * C_f * ((4 : ℝ) ^ ((N : ℝ) - 2) * decay ((N : ℝ) - 2) x) +
            (c_max * I_dec) * C_f * ((4 : ℝ) ^ ((N : ℝ) - 2) * decay ((N : ℝ) - 2) x) := by
            exact add_le_add hIn hOut
      _ = M_far * C_f * decay ((N : ℝ) - 2) x := by dsimp only [M_far]; ring
      _ ≤ C_3 * C_f * decay ((N : ℝ) - 2) x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le hCf) (decay_nonneg _ x)

/-! ### Section 3b: Uniform weighted Riesz estimate (3.2) -/

private lemma riesz_weighted_small_x {N : ℕ} {α₀ α σ c_max : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α₀) (hα1 : α₀ ≤ α) (hα2 : α ≤ 2)
    (hσ0 : 0 < σ) (hc_max : 0 < c_max) (hc_le : rieszConstant N α ≤ c_max)
    {x : Space N} (hx2 : ‖x‖ < 2) :
    let g : Space N → ℝ :=
      (Metric.ball (0 : Space N) 1)ᶜ.indicator fun y => ‖y‖ ^ (-α) * decay σ y
    Integrable (fun y : Space N => rieszKernel N α (x - y) * g y) (lebesgue N) ∧
    (∫ y : Space N, rieszKernel N α (x - y) * g y ∂lebesgue N) ≤
      ((3 : ℝ) ^ σ * (c_max * sphereArea N * 36 / α₀ +
        c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / σ)) * decay σ x := by
  dsimp only
  have hN1 : 1 ≤ N := by omega
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  have hα_pos : 0 < α := hα₀.trans_le hα1
  have hα_ltN : α < (N : ℝ) := hα2.trans_lt hN2
  let g : Space N → ℝ :=
    (Metric.ball (0 : Space N) 1)ᶜ.indicator fun y => ‖y‖ ^ (-α) * decay σ y
  have hg_meas : Measurable g :=
    ((continuous_norm.measurable.pow_const (-α)).mul (decay_measurable σ)).indicator
      measurableSet_ball.compl
  have hg_nn : ∀ y : Space N, 0 ≤ g y := fun y =>
    indicator_nonneg (fun z _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _) (decay_nonneg σ z)) y
  have hmeas : AEStronglyMeasurable (fun y : Space N => rieszKernel N α (x - y) * g y) (lebesgue N) :=
    (((rieszKernel_measurable N α).comp (measurable_const.sub measurable_id)).mul hg_meas).aestronglyMeasurable
  let B₀ : Set (Space N) := Metric.ball (0 : Space N) 4
  have hB₀_meas : MeasurableSet B₀ := Metric.isOpen_ball.measurableSet
  have hB₀_sub : B₀ ⊆ Metric.ball x 6 := by
    intro y hy
    have hy4 : ‖y‖ < 4 := by simpa [B₀, Metric.mem_ball, dist_zero_right] using hy
    have htri := norm_sub_le y x
    simpa [Metric.mem_ball, dist_eq_norm] using (by linarith : ‖y - x‖ < 6)
  have hshift6 := integral_ball_shift_rieszKernel hN1 hα_pos hα_ltN (by norm_num : (0 : ℝ) < 6) x
  have hcompl4 := integral_compl_ball_rpow_norm hN1 (s := (N : ℝ) + σ) (R := 4)
    (by linarith) (by norm_num : (0 : ℝ) < 4)
  have hg_le1 : ∀ y : Space N, g y ≤ 1 := by
    intro y
    by_cases hy : y ∈ (Metric.ball (0 : Space N) 1)ᶜ
    · have hy1 : 1 ≤ ‖y‖ := by simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hy
      simp only [g, indicator_of_mem hy]
      have h1 : ‖y‖ ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)
      have h2 : decay σ y ≤ 1 := decay_le_one hσ0.le y
      calc
        ‖y‖ ^ (-α) * decay σ y ≤ 1 * 1 := mul_le_mul h1 h2 (decay_nonneg σ y) zero_le_one
        _ = 1 := one_mul 1
    · simp [g, hy]
  have hint_in : IntegrableOn (fun y : Space N => rieszKernel N α (x - y) * g y) B₀ (lebesgue N) := by
    refine (hshift6.1.mono_set hB₀_sub).mono' hmeas.restrict (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rieszKernel_nonneg hα_pos hα_ltN _) (hg_nn y))]
    calc
      rieszKernel N α (x - y) * g y ≤ rieszKernel N α (x - y) * 1 :=
        mul_le_mul_of_nonneg_left (hg_le1 y) (rieszKernel_nonneg hα_pos hα_ltN _)
      _ = rieszKernel N α (x - y) := mul_one _
  have hout_pt : ∀ y ∈ B₀ᶜ,
      rieszKernel N α (x - y) * g y ≤ c_max * (2 : ℝ) ^ (N : ℝ) * ‖y‖ ^ (-((N : ℝ) + σ)) := by
    intro y hy
    have hy4 : 4 ≤ ‖y‖ := by simpa [B₀, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hy
    have hy0 : 0 < ‖y‖ := by linarith
    have hxy_ge : ‖y‖ / 2 ≤ ‖x - y‖ := by
      have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
        have := norm_add_le (y - x) x
        rw [sub_add_cancel, norm_sub_rev] at this
        exact this
      linarith
    have hxy_ne : x - y ≠ 0 := by intro h0; rw [h0, norm_zero] at hxy_ge; linarith
    rw [rieszKernel_eq_of_ne_zero N α hxy_ne]
    have hker : rieszConstant N α * ‖x - y‖ ^ (α - (N : ℝ)) ≤
        c_max * (2 : ℝ) ^ (N : ℝ) * ‖y‖ ^ (α - (N : ℝ)) := by
      have h1 : ‖x - y‖ ^ (α - (N : ℝ)) ≤ (‖y‖ / 2) ^ (α - (N : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hy0) hxy_ge (by linarith)
      rw [Real.div_rpow hy0.le two_pos.le, div_eq_mul_inv, ← Real.rpow_neg two_pos.le, neg_sub] at h1
      have h2 : (2 : ℝ) ^ ((N : ℝ) - α) ≤ (2 : ℝ) ^ (N : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc
        rieszConstant N α * ‖x - y‖ ^ (α - (N : ℝ))
            ≤ c_max * (‖y‖ ^ (α - (N : ℝ)) * (2 : ℝ) ^ ((N : ℝ) - α)) :=
              mul_le_mul hc_le h1 (Real.rpow_nonneg (norm_nonneg _) _) hc_max.le
        _ ≤ c_max * (‖y‖ ^ (α - (N : ℝ)) * (2 : ℝ) ^ (N : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hy0.le _)) hc_max.le
        _ = c_max * (2 : ℝ) ^ (N : ℝ) * ‖y‖ ^ (α - (N : ℝ)) := by ring
    have hg_le : g y ≤ ‖y‖ ^ (-(α + σ)) := by
      have hy1 : y ∈ (Metric.ball (0 : Space N) 1)ᶜ := by
        simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using (by linarith : 1 ≤ ‖y‖)
      simp only [g, indicator_of_mem hy1]
      have hdec : decay σ y ≤ ‖y‖ ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos hy0 (by linarith) (by linarith)
      calc
        ‖y‖ ^ (-α) * decay σ y ≤ ‖y‖ ^ (-α) * ‖y‖ ^ (-σ) :=
          mul_le_mul_of_nonneg_left hdec (Real.rpow_nonneg hy0.le _)
        _ = ‖y‖ ^ (-(α + σ)) := by rw [← Real.rpow_add hy0]; congr 1; ring
    calc
      rieszConstant N α * ‖x - y‖ ^ (α - (N : ℝ)) * g y
          ≤ (c_max * (2 : ℝ) ^ (N : ℝ) * ‖y‖ ^ (α - (N : ℝ))) * ‖y‖ ^ (-(α + σ)) :=
            mul_le_mul hker hg_le (hg_nn y) (by positivity)
      _ = c_max * (2 : ℝ) ^ (N : ℝ) * ‖y‖ ^ (-((N : ℝ) + σ)) := by
            rw [mul_assoc, ← Real.rpow_add hy0]; congr 2; ring
  have hint_out : IntegrableOn (fun y : Space N => rieszKernel N α (x - y) * g y) B₀ᶜ (lebesgue N) := by
    refine (hcompl4.1.const_mul (c_max * (2 : ℝ) ^ (N : ℝ))).mono' hmeas.restrict ?_
    rw [ae_restrict_iff' hB₀_meas.compl]
    exact Eventually.of_forall fun y hy => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rieszKernel_nonneg hα_pos hα_ltN _) (hg_nn y))]
      exact hout_pt y hy
  have hint : Integrable (fun y : Space N => rieszKernel N α (x - y) * g y) (lebesgue N) := by
    rw [← integrableOn_univ, ← Set.union_compl_self B₀]
    exact hint_in.union hint_out
  refine ⟨hint, ?_⟩
  have hIn : (∫ y in B₀, rieszKernel N α (x - y) * g y ∂lebesgue N) ≤
      c_max * sphereArea N * 36 / α₀ := by
    have h1 : (∫ y in B₀, rieszKernel N α (x - y) * g y ∂lebesgue N) ≤
        ∫ y in B₀, rieszKernel N α (x - y) ∂lebesgue N :=
      setIntegral_mono_on hint_in (hshift6.1.mono_set hB₀_sub) hB₀_meas fun y _ => by
        calc
          rieszKernel N α (x - y) * g y ≤ rieszKernel N α (x - y) * 1 :=
            mul_le_mul_of_nonneg_left (hg_le1 y) (rieszKernel_nonneg hα_pos hα_ltN _)
          _ = rieszKernel N α (x - y) := mul_one _
    have h2 : (∫ y in B₀, rieszKernel N α (x - y) ∂lebesgue N) ≤
        ∫ y in Metric.ball x 6, rieszKernel N α (x - y) ∂lebesgue N :=
      setIntegral_mono_set hshift6.1 (Eventually.of_forall fun y => rieszKernel_nonneg hα_pos hα_ltN _)
        (Eventually.of_forall fun y hy => hB₀_sub hy)
    rw [hshift6.2] at h2
    have h6 : (6 : ℝ) ^ α ≤ 36 := by
      calc (6 : ℝ) ^ α ≤ (6 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα2
        _ = 36 := by norm_num
    have h3 : rieszConstant N α * sphereArea N * (6 : ℝ) ^ α / α ≤ c_max * sphereArea N * 36 / α₀ := by
      have hsp := sphereArea_pos hN1
      exact div_le_div₀ (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_right hc_le hsp.le) h6 (by positivity) (by positivity))
        hα₀ hα1
    exact (h1.trans h2).trans h3
  have hOut : (∫ y in B₀ᶜ, rieszKernel N α (x - y) * g y ∂lebesgue N) ≤
      c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / σ := by
    have h1 := setIntegral_mono_on hint_out (hcompl4.1.const_mul (c_max * (2 : ℝ) ^ (N : ℝ)))
      hB₀_meas.compl hout_pt
    rw [integral_const_mul] at h1
    have hcompl4_eq : (∫ y in B₀ᶜ, ‖y‖ ^ (-((N : ℝ) + σ)) ∂lebesgue N) =
        sphereArea N * (4 : ℝ) ^ ((N : ℝ) - ((N : ℝ) + σ)) / ((N : ℝ) + σ - (N : ℝ)) := hcompl4.2
    rw [hcompl4_eq] at h1
    have hexp1 : (N : ℝ) - ((N : ℝ) + σ) = -σ := by ring
    have hexp2 : (N : ℝ) + σ - (N : ℝ) = σ := by ring
    rw [hexp1, hexp2] at h1
    have h4le : (4 : ℝ) ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    calc
      (∫ y in B₀ᶜ, rieszKernel N α (x - y) * g y ∂lebesgue N)
          ≤ c_max * (2 : ℝ) ^ (N : ℝ) * (sphereArea N * (4 : ℝ) ^ (-σ) / σ) := h1
      _ ≤ c_max * (2 : ℝ) ^ (N : ℝ) * (sphereArea N * 1 / σ) := by
            have hsp := sphereArea_pos hN1
            gcongr
      _ = c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / σ := by ring
  have hdec_ge : (3 : ℝ) ^ (-σ) ≤ decay σ x :=
    Real.rpow_le_rpow_of_nonpos (bracket_pos x) (by linarith) (by linarith)
  have h1le : 1 ≤ (3 : ℝ) ^ σ * decay σ x := by
    have hmul := mul_le_mul_of_nonneg_left hdec_ge (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) σ)
    rwa [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), add_neg_cancel, Real.rpow_zero] at hmul
  rw [← integral_add_compl hB₀_meas hint]
  have hsum : (∫ y in B₀, rieszKernel N α (x - y) * g y ∂lebesgue N) +
      (∫ y in B₀ᶜ, rieszKernel N α (x - y) * g y ∂lebesgue N) ≤
      c_max * sphereArea N * 36 / α₀ + c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / σ := by
    exact add_le_add hIn hOut
  calc
    _ ≤ (c_max * sphereArea N * 36 / α₀ + c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / σ) * 1 := by linarith
    _ ≤ (c_max * sphereArea N * 36 / α₀ + c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / σ) *
          ((3 : ℝ) ^ σ * decay σ x) :=
          mul_le_mul_of_nonneg_left h1le (by have hsp := sphereArea_pos hN1; positivity)
    _ = ((3 : ℝ) ^ σ * (c_max * sphereArea N * 36 / α₀ +
          c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / σ)) * decay σ x := by ring

private lemma riesz_weighted_large_x {N : ℕ} {α₀ α σ c_max : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α₀) (hα1 : α₀ ≤ α) (hα2 : α ≤ 2)
    (hσ0 : 0 < σ) (hσm : σ < (N : ℝ) - 2) (hc_max : 0 < c_max) (hc_le : rieszConstant N α ≤ c_max)
    {x : Space N} (hx2 : 2 ≤ ‖x‖) :
    let g : Space N → ℝ :=
      (Metric.ball (0 : Space N) 1)ᶜ.indicator fun y => ‖y‖ ^ (-α) * decay σ y
    Integrable (fun y : Space N => rieszKernel N α (x - y) * g y) (lebesgue N) ∧
    (∫ y : Space N, rieszKernel N α (x - y) * g y ∂lebesgue N) ≤
      ((2 : ℝ) ^ σ * (c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / ((N : ℝ) - 2 - σ) +
        (2 : ℝ) ^ (2 + σ) * (c_max * sphereArea N * 9 / α₀) +
        c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / σ)) * decay σ x := by
  dsimp only
  have hN1 : 1 ≤ N := by omega
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  have hα_pos : 0 < α := hα₀.trans_le hα1
  have hα_ltN : α < (N : ℝ) := hα2.trans_lt hN2
  let r : ℝ := ‖x‖
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hr_half_ge1 : 1 ≤ r / 2 := by dsimp only [r]; linarith
  have hr_half_pos : 0 < r / 2 := by linarith
  let g : Space N → ℝ :=
    (Metric.ball (0 : Space N) 1)ᶜ.indicator fun y => ‖y‖ ^ (-α) * decay σ y
  have hg_meas : Measurable g :=
    ((continuous_norm.measurable.pow_const (-α)).mul (decay_measurable σ)).indicator
      measurableSet_ball.compl
  have hg_nn : ∀ y : Space N, 0 ≤ g y := fun y =>
    indicator_nonneg (fun z _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _) (decay_nonneg σ z)) y
  have hmeas : AEStronglyMeasurable (fun y : Space N => rieszKernel N α (x - y) * g y) (lebesgue N) :=
    (((rieszKernel_measurable N α).comp (measurable_const.sub measurable_id)).mul hg_meas).aestronglyMeasurable
  have hg_le_pow : ∀ y : Space N, g y ≤ ‖y‖ ^ (-(α + σ)) := by
    intro y
    by_cases hy : y ∈ (Metric.ball (0 : Space N) 1)ᶜ
    · have hy1 : 1 ≤ ‖y‖ := by simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hy
      have hy0 : 0 < ‖y‖ := by linarith
      simp only [g, indicator_of_mem hy]
      have hdec : decay σ y ≤ ‖y‖ ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos hy0 (by linarith) (by linarith)
      calc
        ‖y‖ ^ (-α) * decay σ y ≤ ‖y‖ ^ (-α) * ‖y‖ ^ (-σ) :=
          mul_le_mul_of_nonneg_left hdec (Real.rpow_nonneg hy0.le _)
        _ = ‖y‖ ^ (-(α + σ)) := by rw [← Real.rpow_add hy0]; congr 1; ring
    · simp only [g, indicator_of_notMem hy]
      exact Real.rpow_nonneg (norm_nonneg y) _
  let S₁ : Set (Space N) := Metric.ball (0 : Space N) (r / 2)
  let S₂ : Set (Space N) := (Metric.ball (0 : Space N) (r / 2))ᶜ ∩ Metric.ball (0 : Space N) (2 * r)
  let S₃ : Set (Space N) := (Metric.ball (0 : Space N) (2 * r))ᶜ
  have hS₁_meas : MeasurableSet S₁ := Metric.isOpen_ball.measurableSet
  have hS₂_meas : MeasurableSet S₂ := Metric.isOpen_ball.measurableSet.compl.inter Metric.isOpen_ball.measurableSet
  have hS₃_meas : MeasurableSet S₃ := Metric.isOpen_ball.measurableSet.compl
  -- Region 1: ‖y‖ < r / 2
  have hball1 := integral_ball_rpow_norm hN1 (s := α + σ) (R := r / 2) (by linarith) hr_half_pos
  have h1_pt : ∀ y ∈ S₁,
      rieszKernel N α (x - y) * g y ≤
        (c_max * (2 : ℝ) ^ (N : ℝ) * r ^ (α - (N : ℝ))) * ‖y‖ ^ (-(α + σ)) := by
    intro y hy
    have hy_lt : ‖y‖ < r / 2 := by simpa [S₁, Metric.mem_ball, dist_zero_right] using hy
    have hxy_ge : r / 2 ≤ ‖x - y‖ := by
      have htri : r ≤ ‖x - y‖ + ‖y‖ := by
        have := norm_add_le (x - y) y
        simpa [sub_add_cancel] using this
      linarith
    have hxy_ne : x - y ≠ 0 := by intro h0; rw [h0, norm_zero] at hxy_ge; linarith
    rw [rieszKernel_eq_of_ne_zero N α hxy_ne]
    have h1 : ‖x - y‖ ^ (α - (N : ℝ)) ≤ (r / 2) ^ (α - (N : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hr_half_pos hxy_ge (by linarith)
    rw [Real.div_rpow hr_pos.le two_pos.le, div_eq_mul_inv, ← Real.rpow_neg two_pos.le, neg_sub] at h1
    have h2 : (2 : ℝ) ^ ((N : ℝ) - α) ≤ (2 : ℝ) ^ (N : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hker : rieszConstant N α * ‖x - y‖ ^ (α - (N : ℝ)) ≤
        c_max * (2 : ℝ) ^ (N : ℝ) * r ^ (α - (N : ℝ)) := by
      calc
        rieszConstant N α * ‖x - y‖ ^ (α - (N : ℝ))
            ≤ c_max * (r ^ (α - (N : ℝ)) * (2 : ℝ) ^ ((N : ℝ) - α)) :=
              mul_le_mul hc_le h1 (Real.rpow_nonneg (norm_nonneg _) _) hc_max.le
        _ ≤ c_max * (r ^ (α - (N : ℝ)) * (2 : ℝ) ^ (N : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hr_pos.le _)) hc_max.le
        _ = c_max * (2 : ℝ) ^ (N : ℝ) * r ^ (α - (N : ℝ)) := by ring
    exact mul_le_mul hker (hg_le_pow y) (hg_nn y) (by positivity)
  have hint1 : IntegrableOn (fun y : Space N => rieszKernel N α (x - y) * g y) S₁ (lebesgue N) := by
    refine (hball1.1.const_mul (c_max * (2 : ℝ) ^ (N : ℝ) * r ^ (α - (N : ℝ)))).mono' hmeas.restrict ?_
    rw [ae_restrict_iff' hS₁_meas]
    exact Eventually.of_forall fun y hy => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rieszKernel_nonneg hα_pos hα_ltN _) (hg_nn y))]
      exact h1_pt y hy
  have hI1 : (∫ y in S₁, rieszKernel N α (x - y) * g y ∂lebesgue N) ≤
      (c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / ((N : ℝ) - 2 - σ)) * r ^ (-σ) := by
    have hmono := setIntegral_mono_on hint1
      (hball1.1.const_mul (c_max * (2 : ℝ) ^ (N : ℝ) * r ^ (α - (N : ℝ)))) hS₁_meas h1_pt
    rw [integral_const_mul] at hmono
    have hball1_eq : (∫ y in S₁, ‖y‖ ^ (-(α + σ)) ∂lebesgue N) =
        sphereArea N * (r / 2) ^ ((N : ℝ) - (α + σ)) / ((N : ℝ) - (α + σ)) := hball1.2
    rw [hball1_eq] at hmono
    have hrpow_le : (r / 2) ^ ((N : ℝ) - (α + σ)) ≤ r ^ ((N : ℝ) - (α + σ)) :=
      Real.rpow_le_rpow hr_half_pos.le (by linarith) (by linarith)
    have hdiv_le : sphereArea N * (r / 2) ^ ((N : ℝ) - (α + σ)) / ((N : ℝ) - (α + σ)) ≤
        sphereArea N * r ^ ((N : ℝ) - (α + σ)) / ((N : ℝ) - 2 - σ) := by
      have hsp := sphereArea_pos hN1
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hrpow_le hsp.le) (by linarith) (by linarith)
    have hcomb : r ^ (α - (N : ℝ)) * r ^ ((N : ℝ) - (α + σ)) = r ^ (-σ) := by
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    calc
      (∫ y in S₁, rieszKernel N α (x - y) * g y ∂lebesgue N)
          ≤ (c_max * (2 : ℝ) ^ (N : ℝ) * r ^ (α - (N : ℝ))) *
              (sphereArea N * r ^ ((N : ℝ) - (α + σ)) / ((N : ℝ) - 2 - σ)) :=
            hmono.trans (mul_le_mul_of_nonneg_left hdiv_le (by positivity))
      _ = (c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / ((N : ℝ) - 2 - σ)) *
            (r ^ (α - (N : ℝ)) * r ^ ((N : ℝ) - (α + σ))) := by ring
      _ = (c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / ((N : ℝ) - 2 - σ)) * r ^ (-σ) := by rw [hcomb]
  -- Region 2: r / 2 ≤ ‖y‖ < 2 * r
  have hS₂_sub : S₂ ⊆ Metric.ball x (3 * r) := by
    intro y hy
    have hy2r : ‖y‖ < 2 * r := by simpa [Metric.mem_ball, dist_zero_right] using hy.2
    have htri := norm_sub_le y x
    simpa [Metric.mem_ball, dist_eq_norm] using (by linarith : ‖y - x‖ < 3 * r)
  have hshift3 := integral_ball_shift_rieszKernel hN1 hα_pos hα_ltN (by positivity : 0 < 3 * r) x
  have h2_pt : ∀ y ∈ S₂,
      rieszKernel N α (x - y) * g y ≤
        ((2 : ℝ) ^ (2 + σ) * r ^ (-(α + σ))) * rieszKernel N α (x - y) := by
    intro y hy
    have hy_ge : r / 2 ≤ ‖y‖ := by
      simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hy.1
    have hgy : g y ≤ (2 : ℝ) ^ (2 + σ) * r ^ (-(α + σ)) := by
      have h1 : ‖y‖ ^ (-(α + σ)) ≤ (r / 2) ^ (-(α + σ)) :=
        Real.rpow_le_rpow_of_nonpos hr_half_pos hy_ge (by linarith)
      rw [Real.div_rpow hr_pos.le two_pos.le, div_eq_mul_inv, ← Real.rpow_neg two_pos.le, neg_neg] at h1
      have h2 : (2 : ℝ) ^ (α + σ) ≤ (2 : ℝ) ^ (2 + σ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc
        g y ≤ ‖y‖ ^ (-(α + σ)) := hg_le_pow y
        _ ≤ r ^ (-(α + σ)) * (2 : ℝ) ^ (α + σ) := h1
        _ ≤ r ^ (-(α + σ)) * (2 : ℝ) ^ (2 + σ) :=
              mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hr_pos.le _)
        _ = (2 : ℝ) ^ (2 + σ) * r ^ (-(α + σ)) := mul_comm _ _
    calc
      rieszKernel N α (x - y) * g y ≤ rieszKernel N α (x - y) * ((2 : ℝ) ^ (2 + σ) * r ^ (-(α + σ))) :=
        mul_le_mul_of_nonneg_left hgy (rieszKernel_nonneg hα_pos hα_ltN _)
      _ = ((2 : ℝ) ^ (2 + σ) * r ^ (-(α + σ))) * rieszKernel N α (x - y) := mul_comm _ _
  have hint2 : IntegrableOn (fun y : Space N => rieszKernel N α (x - y) * g y) S₂ (lebesgue N) := by
    refine ((hshift3.1.mono_set hS₂_sub).const_mul ((2 : ℝ) ^ (2 + σ) * r ^ (-(α + σ)))).mono'
      hmeas.restrict ?_
    rw [ae_restrict_iff' hS₂_meas]
    exact Eventually.of_forall fun y hy => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rieszKernel_nonneg hα_pos hα_ltN _) (hg_nn y))]
      exact h2_pt y hy
  have hI2 : (∫ y in S₂, rieszKernel N α (x - y) * g y ∂lebesgue N) ≤
      ((2 : ℝ) ^ (2 + σ) * (c_max * sphereArea N * 9 / α₀)) * r ^ (-σ) := by
    have hmono := setIntegral_mono_on hint2
      ((hshift3.1.mono_set hS₂_sub).const_mul ((2 : ℝ) ^ (2 + σ) * r ^ (-(α + σ)))) hS₂_meas h2_pt
    rw [integral_const_mul] at hmono
    have hset := setIntegral_mono_set hshift3.1
      (Eventually.of_forall fun y => rieszKernel_nonneg hα_pos hα_ltN _)
      (Eventually.of_forall fun y hy => hS₂_sub hy)
    rw [hshift3.2] at hset
    have h3 : (3 : ℝ) ^ α ≤ 9 := by
      calc (3 : ℝ) ^ α ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα2
        _ = 9 := by norm_num
    have hker3 : rieszConstant N α * sphereArea N * (3 * r) ^ α / α ≤
        (c_max * sphereArea N * 9 / α₀) * r ^ α := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hr_pos.le]
      have hsp := sphereArea_pos hN1
      have hd : rieszConstant N α * sphereArea N * (3 : ℝ) ^ α / α ≤ c_max * sphereArea N * 9 / α₀ :=
        div_le_div₀ (by positivity)
          (mul_le_mul (mul_le_mul_of_nonneg_right hc_le hsp.le) h3 (by positivity) (by positivity))
          hα₀ hα1
      calc
        rieszConstant N α * sphereArea N * ((3 : ℝ) ^ α * r ^ α) / α
            = (rieszConstant N α * sphereArea N * (3 : ℝ) ^ α / α) * r ^ α := by ring
        _ ≤ (c_max * sphereArea N * 9 / α₀) * r ^ α :=
              mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hr_pos.le _)
    have hcomb : r ^ (-(α + σ)) * r ^ α = r ^ (-σ) := by
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    calc
      (∫ y in S₂, rieszKernel N α (x - y) * g y ∂lebesgue N)
          ≤ ((2 : ℝ) ^ (2 + σ) * r ^ (-(α + σ))) * ((c_max * sphereArea N * 9 / α₀) * r ^ α) :=
            hmono.trans (mul_le_mul_of_nonneg_left (hset.trans hker3) (by positivity))
      _ = ((2 : ℝ) ^ (2 + σ) * (c_max * sphereArea N * 9 / α₀)) * (r ^ (-(α + σ)) * r ^ α) := by ring
      _ = ((2 : ℝ) ^ (2 + σ) * (c_max * sphereArea N * 9 / α₀)) * r ^ (-σ) := by rw [hcomb]
  -- Region 3: ‖y‖ ≥ 2 * r
  have hcompl3 := integral_compl_ball_rpow_norm hN1 (s := (N : ℝ) + σ) (R := 2 * r)
    (by linarith) (by positivity)
  have h3_pt : ∀ y ∈ S₃,
      rieszKernel N α (x - y) * g y ≤ c_max * (2 : ℝ) ^ (N : ℝ) * ‖y‖ ^ (-((N : ℝ) + σ)) := by
    intro y hy
    have hy2r : 2 * r ≤ ‖y‖ := by
      simpa [S₃, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hy
    have hy0 : 0 < ‖y‖ := by linarith
    have hxy_ge : ‖y‖ / 2 ≤ ‖x - y‖ := by
      have htri : ‖y‖ ≤ ‖x - y‖ + r := by
        have := norm_add_le (y - x) x
        rw [sub_add_cancel, norm_sub_rev] at this
        exact this
      linarith
    have hxy_ne : x - y ≠ 0 := by intro h0; rw [h0, norm_zero] at hxy_ge; linarith
    rw [rieszKernel_eq_of_ne_zero N α hxy_ne]
    have h1 : ‖x - y‖ ^ (α - (N : ℝ)) ≤ (‖y‖ / 2) ^ (α - (N : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (half_pos hy0) hxy_ge (by linarith)
    rw [Real.div_rpow hy0.le two_pos.le, div_eq_mul_inv, ← Real.rpow_neg two_pos.le, neg_sub] at h1
    have h2 : (2 : ℝ) ^ ((N : ℝ) - α) ≤ (2 : ℝ) ^ (N : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hker : rieszConstant N α * ‖x - y‖ ^ (α - (N : ℝ)) ≤
        c_max * (2 : ℝ) ^ (N : ℝ) * ‖y‖ ^ (α - (N : ℝ)) := by
      calc
        rieszConstant N α * ‖x - y‖ ^ (α - (N : ℝ))
            ≤ c_max * (‖y‖ ^ (α - (N : ℝ)) * (2 : ℝ) ^ ((N : ℝ) - α)) :=
              mul_le_mul hc_le h1 (Real.rpow_nonneg (norm_nonneg _) _) hc_max.le
        _ ≤ c_max * (‖y‖ ^ (α - (N : ℝ)) * (2 : ℝ) ^ (N : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hy0.le _)) hc_max.le
        _ = c_max * (2 : ℝ) ^ (N : ℝ) * ‖y‖ ^ (α - (N : ℝ)) := by ring
    calc
      rieszConstant N α * ‖x - y‖ ^ (α - (N : ℝ)) * g y
          ≤ (c_max * (2 : ℝ) ^ (N : ℝ) * ‖y‖ ^ (α - (N : ℝ))) * ‖y‖ ^ (-(α + σ)) :=
            mul_le_mul hker (hg_le_pow y) (hg_nn y) (by positivity)
      _ = c_max * (2 : ℝ) ^ (N : ℝ) * ‖y‖ ^ (-((N : ℝ) + σ)) := by
            rw [mul_assoc, ← Real.rpow_add hy0]; congr 2; ring
  have hint3 : IntegrableOn (fun y : Space N => rieszKernel N α (x - y) * g y) S₃ (lebesgue N) := by
    refine (hcompl3.1.const_mul (c_max * (2 : ℝ) ^ (N : ℝ))).mono' hmeas.restrict ?_
    rw [ae_restrict_iff' hS₃_meas]
    exact Eventually.of_forall fun y hy => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rieszKernel_nonneg hα_pos hα_ltN _) (hg_nn y))]
      exact h3_pt y hy
  have hI3 : (∫ y in S₃, rieszKernel N α (x - y) * g y ∂lebesgue N) ≤
      (c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / σ) * r ^ (-σ) := by
    have hmono := setIntegral_mono_on hint3 (hcompl3.1.const_mul _) hS₃_meas h3_pt
    rw [integral_const_mul] at hmono
    have hcompl3_eq : (∫ y in S₃, ‖y‖ ^ (-((N : ℝ) + σ)) ∂lebesgue N) =
        sphereArea N * (2 * r) ^ ((N : ℝ) - ((N : ℝ) + σ)) / ((N : ℝ) + σ - (N : ℝ)) := hcompl3.2
    rw [hcompl3_eq] at hmono
    have hexp1 : (N : ℝ) - ((N : ℝ) + σ) = -σ := by ring
    have hexp2 : (N : ℝ) + σ - (N : ℝ) = σ := by ring
    rw [hexp1, hexp2, Real.mul_rpow two_pos.le hr_pos.le] at hmono
    have h2le : (2 : ℝ) ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    calc
      (∫ y in S₃, rieszKernel N α (x - y) * g y ∂lebesgue N)
          ≤ c_max * (2 : ℝ) ^ (N : ℝ) * (sphereArea N * ((2 : ℝ) ^ (-σ) * r ^ (-σ)) / σ) := hmono
      _ ≤ c_max * (2 : ℝ) ^ (N : ℝ) * (sphereArea N * (1 * r ^ (-σ)) / σ) := by
            have hsp := sphereArea_pos hN1
            gcongr
      _ = (c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / σ) * r ^ (-σ) := by ring
  -- Combine S₁, S₂, S₃
  have hS12_eq : S₁ ∪ S₂ = Metric.ball (0 : Space N) (2 * r) := by
    ext y
    simp only [S₁, S₂, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Metric.mem_ball,
      dist_zero_right]
    constructor
    · rintro (h | ⟨_, h⟩)
      · linarith
      · exact h
    · intro h
      by_cases hy : ‖y‖ < r / 2
      · exact Or.inl hy
      · exact Or.inr ⟨hy, h⟩
  have hdisj12 : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h1 h2 => h2.1 h1
  have hint12 : IntegrableOn (fun y : Space N => rieszKernel N α (x - y) * g y)
      (Metric.ball (0 : Space N) (2 * r)) (lebesgue N) := by
    rw [← hS12_eq]
    exact hint1.union hint2
  have hint : Integrable (fun y : Space N => rieszKernel N α (x - y) * g y) (lebesgue N) := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : Space N) (2 * r))]
    exact hint12.union hint3
  refine ⟨hint, ?_⟩
  have hsplit : (∫ y : Space N, rieszKernel N α (x - y) * g y ∂lebesgue N) =
      (∫ y in S₁, rieszKernel N α (x - y) * g y ∂lebesgue N) +
        (∫ y in S₂, rieszKernel N α (x - y) * g y ∂lebesgue N) +
        (∫ y in S₃, rieszKernel N α (x - y) * g y ∂lebesgue N) := by
    rw [← integral_add_compl Metric.isOpen_ball.measurableSet hint]
    change (∫ y in Metric.ball (0 : Space N) (2 * r), rieszKernel N α (x - y) * g y ∂lebesgue N) +
        (∫ y in S₃, rieszKernel N α (x - y) * g y ∂lebesgue N) = _
    rw [← hS12_eq, setIntegral_union hdisj12 hS₂_meas hint1 hint2]
  have hr_dec : r ^ (-σ) ≤ (2 : ℝ) ^ σ * decay σ x := by
    have h1r : 1 + ‖x‖ ≤ 2 * r := by dsimp only [r]; linarith
    have hpow := Real.rpow_le_rpow_of_nonpos (bracket_pos x) h1r (by linarith : -σ ≤ 0)
    rw [Real.mul_rpow two_pos.le hr_pos.le] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg two_pos.le σ)
    rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
    exact hmul
  rw [hsplit]
  have hK_nn : 0 ≤ c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / ((N : ℝ) - 2 - σ) +
      (2 : ℝ) ^ (2 + σ) * (c_max * sphereArea N * 9 / α₀) +
      c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / σ := by
    have hsp := sphereArea_pos hN1
    have hgap : 0 < (N : ℝ) - 2 - σ := by linarith
    positivity
  calc
    _ ≤ (c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / ((N : ℝ) - 2 - σ)) * r ^ (-σ) +
          ((2 : ℝ) ^ (2 + σ) * (c_max * sphereArea N * 9 / α₀)) * r ^ (-σ) +
          (c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / σ) * r ^ (-σ) := by
          exact add_le_add (add_le_add hI1 hI2) hI3
    _ = (c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / ((N : ℝ) - 2 - σ) +
          (2 : ℝ) ^ (2 + σ) * (c_max * sphereArea N * 9 / α₀) +
          c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / σ) * r ^ (-σ) := by ring
    _ ≤ (c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / ((N : ℝ) - 2 - σ) +
          (2 : ℝ) ^ (2 + σ) * (c_max * sphereArea N * 9 / α₀) +
          c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / σ) * ((2 : ℝ) ^ σ * decay σ x) :=
          mul_le_mul_of_nonneg_left hr_dec hK_nn
    _ = ((2 : ℝ) ^ σ * (c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / ((N : ℝ) - 2 - σ) +
          (2 : ℝ) ^ (2 + σ) * (c_max * sphereArea N * 9 / α₀) +
          c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / σ)) * decay σ x := by ring

lemma riesz_weighted_estimate {N : ℕ} {α₀ σ : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α₀) (hα₀2 : α₀ < 2) (hσ0 : 0 < σ) (hσm : σ < (N : ℝ) - 2) :
    ∃ C_σ : ℝ, 0 < C_σ ∧
      ∀ α : ℝ, α₀ ≤ α → α ≤ 2 →
        ∀ x : Space N,
          let g : Space N → ℝ :=
            (Metric.ball (0 : Space N) 1)ᶜ.indicator fun y => ‖y‖ ^ (-α) * decay σ y
          Integrable (fun y : Space N => rieszKernel N α (x - y) * g y) (lebesgue N) ∧
          (∫ y : Space N, rieszKernel N α (x - y) * g y ∂lebesgue N) ≤ C_σ * decay σ x := by
  obtain ⟨_, c_max, _, hc_max, hcb⟩ := rieszConstant_uniform_bounds hN hα₀ hα₀2.le
  have hN1 : 1 ≤ N := by omega
  let C₁ : ℝ := (3 : ℝ) ^ σ * (c_max * sphereArea N * 36 / α₀ +
    c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / σ)
  let C₂ : ℝ := (2 : ℝ) ^ σ * (c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / ((N : ℝ) - 2 - σ) +
    (2 : ℝ) ^ (2 + σ) * (c_max * sphereArea N * 9 / α₀) +
    c_max * (2 : ℝ) ^ (N : ℝ) * sphereArea N / σ)
  let C_σ : ℝ := max C₁ C₂ + 1
  have hC_pos : 0 < C_σ := by
    have hsp := sphereArea_pos hN1
    have h1 : 0 ≤ C₁ := by dsimp only [C₁]; positivity
    dsimp only [C_σ]
    linarith [le_max_left C₁ C₂]
  refine ⟨C_σ, hC_pos, fun α hα1 hα2 x => ?_⟩
  have hc_le : rieszConstant N α ≤ c_max := (hcb α ⟨hα1, hα2⟩).2
  by_cases hx2 : ‖x‖ < 2
  · obtain ⟨hint, hbd⟩ := riesz_weighted_small_x hN hα₀ hα1 hα2 hσ0 hc_max hc_le hx2
    refine ⟨hint, hbd.trans (mul_le_mul_of_nonneg_right ?_ (decay_nonneg σ x))⟩
    exact (le_max_left C₁ C₂).trans (by dsimp only [C_σ]; linarith)
  · obtain ⟨hint, hbd⟩ := riesz_weighted_large_x hN hα₀ hα1 hα2 hσ0 hσm hc_max hc_le (le_of_not_gt hx2)
    refine ⟨hint, hbd.trans (mul_le_mul_of_nonneg_right ?_ (decay_nonneg σ x))⟩
    exact (le_max_right C₁ C₂).trans (by dsimp only [C_σ]; linarith)

/-! ### Section 3c: Two finite-norm absorptions and uniform ground-state envelopes -/

private lemma potential_outside_young_bound {N : ℕ} {α δ c_max C_mom : ℝ}
    (hN : 3 ≤ N) (hα_pos : 0 < α) (hα2 : α ≤ 2) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (hc_max : 0 < c_max) (hc_le : rieszConstant N α ≤ c_max)
    {ρ : Space N → ℝ} (hρ_nn : ∀ y, 0 ≤ ρ y) (x : Space N)
    (hrow_int : Integrable (fun y : Space N => rieszKernel N α (x - y) * ρ y) (lebesgue N))
    (hpr₀_int : Integrable (fun y : Space N => ρ y ^ (2 * (N : ℝ) / ((N : ℝ) + 2))) (lebesgue N))
    (hpr₀_bd : (∫ y : Space N, ρ y ^ (2 * (N : ℝ) / ((N : ℝ) + 2)) ∂lebesgue N) ≤ C_mom) :
    let r₀ : ℝ := 2 * (N : ℝ) / ((N : ℝ) + 2)
    let r₀' : ℝ := 2 * (N : ℝ) / ((N : ℝ) - 2)
    (∫ y in (Metric.ball x δ)ᶜ, rieszKernel N α (x - y) * ρ y ∂lebesgue N) ≤
      (c_max * δ ^ (-2 : ℝ)) ^ r₀' * (sphereArea N * δ ^ (-(N : ℝ)) / (N : ℝ)) / r₀' +
        C_mom / r₀ := by
  dsimp only
  have hN1 : 1 ≤ N := by omega
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  have hα_ltN : α < (N : ℝ) := hα2.trans_lt hN2
  let r₀ : ℝ := 2 * (N : ℝ) / ((N : ℝ) + 2)
  let r₀' : ℝ := 2 * (N : ℝ) / ((N : ℝ) - 2)
  have hr₀_gt1 : 1 < r₀ := by dsimp only [r₀]; rw [one_lt_div (by positivity)]; linarith
  have hr₀'_gt1 : 1 < r₀' := by dsimp only [r₀']; rw [one_lt_div (by linarith)]; linarith
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt1
  have hr₀'_pos : 0 < r₀' := zero_lt_one.trans hr₀'_gt1
  have hconj : r₀'.HolderConjugate r₀ := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr₀'_gt1, ?_⟩
    dsimp only [r₀, r₀']
    field_simp [hNr.ne', (show (N : ℝ) - 2 ≠ 0 by linarith), (show (N : ℝ) + 2 ≠ 0 by positivity)]
    ring
  let B : Set (Space N) := Metric.ball x δ
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hcompl := integral_compl_ball_rpow_norm hN1 (s := 2 * (N : ℝ)) (R := δ) (by linarith) hδ_pos
  have hsub : MeasurePreserving (fun y : Space N => x - y) (lebesgue N) (lebesgue N) := by
    unfold lebesgue; exact Measure.measurePreserving_sub_left volume x
  have himg : (fun y : Space N => x - y) ⁻¹' (Metric.ball (0 : Space N) δ)ᶜ = Bᶜ := by
    ext y; simp [B, Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  have hshift_out_int : IntegrableOn (fun y : Space N => ‖x - y‖ ^ (-(2 * (N : ℝ)))) Bᶜ (lebesgue N) := by
    rw [← himg]
    exact (hsub.integrableOn_comp_preimage (Homeomorph.subLeft x).measurableEmbedding).mpr hcompl.1
  have hshift_out_val : (∫ y in Bᶜ, ‖x - y‖ ^ (-(2 * (N : ℝ))) ∂lebesgue N) =
      sphereArea N * δ ^ (-(N : ℝ)) / (N : ℝ) := by
    rw [← himg]
    have hcomp := hsub.setIntegral_preimage_emb (Homeomorph.subLeft x).measurableEmbedding
      (fun z : Space N => ‖z‖ ^ (-(2 * (N : ℝ)))) (Metric.ball (0 : Space N) δ)ᶜ
    rw [hcomp]
    have hval : (∫ z in (Metric.ball (0 : Space N) δ)ᶜ, ‖z‖ ^ (-(2 * (N : ℝ))) ∂lebesgue N) =
        sphereArea N * δ ^ ((N : ℝ) - 2 * (N : ℝ)) / (2 * (N : ℝ) - (N : ℝ)) := hcompl.2
    rw [hval]
    have hexp1 : (N : ℝ) - 2 * (N : ℝ) = -(N : ℝ) := by ring
    have hexp2 : 2 * (N : ℝ) - (N : ℝ) = (N : ℝ) := by ring
    rw [hexp1, hexp2]
  let c_k : ℝ := (c_max * δ ^ (-2 : ℝ)) ^ r₀' / r₀'
  have hdom_int : IntegrableOn (fun y : Space N =>
      c_k * ‖x - y‖ ^ (-(2 * (N : ℝ))) + ρ y ^ r₀ / r₀) Bᶜ (lebesgue N) :=
    (hshift_out_int.const_mul c_k).add (hpr₀_int.integrableOn.div_const r₀)
  have hpt_out : ∀ y ∈ Bᶜ,
      rieszKernel N α (x - y) * ρ y ≤ c_k * ‖x - y‖ ^ (-(2 * (N : ℝ))) + ρ y ^ r₀ / r₀ := by
    intro y hy
    have hge : δ ≤ ‖x - y‖ := by
      simpa [B, Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
    have hpos_xy : 0 < ‖x - y‖ := hδ_pos.trans_le hge
    have hne_xy : x - y ≠ 0 := norm_pos_iff.mp hpos_xy
    have hyoung : rieszKernel N α (x - y) * ρ y ≤
        rieszKernel N α (x - y) ^ r₀' / r₀' + ρ y ^ r₀ / r₀ :=
      Real.young_inequality_of_nonneg (rieszKernel_nonneg hα_pos hα_ltN (x - y)) (hρ_nn y) hconj
    have hker_le : rieszKernel N α (x - y) ≤ (c_max * δ ^ (-2 : ℝ)) * ‖x - y‖ ^ (-((N : ℝ) - 2)) := by
      rw [rieszKernel_eq_of_ne_zero N α hne_xy]
      have hsplit_pow : ‖x - y‖ ^ (α - (N : ℝ)) = ‖x - y‖ ^ (α - 2) * ‖x - y‖ ^ (-((N : ℝ) - 2)) := by
        rw [← Real.rpow_add hpos_xy]; congr 1; ring
      have h1 : ‖x - y‖ ^ (α - 2) ≤ δ ^ (α - 2) :=
        Real.rpow_le_rpow_of_nonpos hδ_pos hge (by linarith)
      have h2 : δ ^ (α - 2) ≤ δ ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 (by linarith)
      rw [hsplit_pow]
      calc
        rieszConstant N α * (‖x - y‖ ^ (α - 2) * ‖x - y‖ ^ (-((N : ℝ) - 2)))
            = (rieszConstant N α * ‖x - y‖ ^ (α - 2)) * ‖x - y‖ ^ (-((N : ℝ) - 2)) := by ring
        _ ≤ (c_max * δ ^ (-2 : ℝ)) * ‖x - y‖ ^ (-((N : ℝ) - 2)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hc_le (h1.trans h2) (Real.rpow_nonneg hpos_xy.le _) hc_max.le)
                (Real.rpow_nonneg hpos_xy.le _)
    have hker_pow : rieszKernel N α (x - y) ^ r₀' ≤
        (c_max * δ ^ (-2 : ℝ)) ^ r₀' * ‖x - y‖ ^ (-(2 * (N : ℝ))) := by
      have hpow := Real.rpow_le_rpow (rieszKernel_nonneg hα_pos hα_ltN _) hker_le hr₀'_pos.le
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hpos_xy.le _),
        ← Real.rpow_mul hpos_xy.le] at hpow
      have hexp : -((N : ℝ) - 2) * r₀' = -(2 * (N : ℝ)) := by
        dsimp only [r₀']; field_simp [(show (N : ℝ) - 2 ≠ 0 by linarith)]
      rwa [hexp] at hpow
    have hterm1 : rieszKernel N α (x - y) ^ r₀' / r₀' ≤ c_k * ‖x - y‖ ^ (-(2 * (N : ℝ))) := by
      dsimp only [c_k]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hker_pow hr₀'_pos.le
    exact hyoung.trans (add_le_add hterm1 le_rfl)
  have hmono := setIntegral_mono_on hrow_int.integrableOn hdom_int hB_meas.compl hpt_out
  rw [integral_add (hshift_out_int.const_mul c_k) (hpr₀_int.integrableOn.div_const r₀),
    integral_const_mul, hshift_out_val, integral_div] at hmono
  have htail_le : (∫ y in Bᶜ, ρ y ^ r₀ ∂lebesgue N) ≤ C_mom :=
    (setIntegral_le_integral hpr₀_int
      (Eventually.of_forall fun y => Real.rpow_nonneg (hρ_nn y) _)).trans hpr₀_bd
  calc
    (∫ y in Bᶜ, rieszKernel N α (x - y) * ρ y ∂lebesgue N)
        ≤ c_k * (sphereArea N * δ ^ (-(N : ℝ)) / (N : ℝ)) +
            (∫ y in Bᶜ, ρ y ^ r₀ ∂lebesgue N) / r₀ := hmono
    _ ≤ c_k * (sphereArea N * δ ^ (-(N : ℝ)) / (N : ℝ)) + C_mom / r₀ := by
          exact add_le_add le_rfl (div_le_div_of_nonneg_right htail_le hr₀_pos.le)
    _ = (c_max * δ ^ (-2 : ℝ)) ^ r₀' * (sphereArea N * δ ^ (-(N : ℝ)) / (N : ℝ)) / r₀' +
          C_mom / r₀ := by dsimp only [c_k]; ring

private lemma uniform_potential_sup_bound {N : ℕ} {p α₀ : ℝ}
    (hN : 3 ≤ N) (hp_lo : 1 + 2 / (N : ℝ) < p) (hp_hi : p < 2)
    (hα₀ : 0 < α₀) (hα₀2 : α₀ < 2) :
    ∃ M_V : ℝ, 0 < M_V ∧
      ∀ α q : ℝ, α₀ ≤ α → α ≤ 2 → 2 * p ≤ q →
        ∀ u : Profile N, IsGroundState ⟨N, α, p, q⟩ u →
          TfcTf000.RadialBoundary.WeakRadialWitness u →
            ∀ x : Space N, potential ⟨N, α, p, q⟩ u x ≤ M_V := by
  obtain ⟨_, c_max, _, hc_max, hcb⟩ := rieszConstant_uniform_bounds hN hα₀ hα₀2.le
  obtain ⟨_, C_mom, _, hC_mom, hmom⟩ := uniform_moments hN hp_lo hp_hi hα₀ hα₀2
  have hN1 : 1 ≤ N := by omega
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  have hsp : 0 < sphereArea N := sphereArea_pos hN1
  have hp1 : 1 < p := by
    have : 0 < 2 / (N : ℝ) := by positivity
    linarith
  let r₀ : ℝ := 2 * (N : ℝ) / ((N : ℝ) + 2)
  let r₀' : ℝ := 2 * (N : ℝ) / ((N : ℝ) - 2)
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  have hr₀'_pos : 0 < r₀' := by dsimp only [r₀']; exact div_pos (by positivity) (by linarith)
  let δ : ℝ := min 1 ((α₀ / (2 * c_max * sphereArea N)) ^ (1 / α₀))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_small : c_max * sphereArea N * δ ^ α₀ / α₀ ≤ 1 / 2 := by
    have h1 : δ ≤ (α₀ / (2 * c_max * sphereArea N)) ^ (1 / α₀) := min_le_right _ _
    have h2 : δ ^ α₀ ≤ α₀ / (2 * c_max * sphereArea N) := by
      have hp := Real.rpow_le_rpow hδ_pos.le h1 hα₀.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα₀.ne', Real.rpow_one] at hp
    calc
      c_max * sphereArea N * δ ^ α₀ / α₀
          ≤ c_max * sphereArea N * (α₀ / (2 * c_max * sphereArea N)) / α₀ :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hα₀.le
      _ = 1 / 2 := by field_simp [hc_max.ne', hsp.ne', hα₀.ne']
  let K_out : ℝ := (c_max * δ ^ (-2 : ℝ)) ^ r₀' * (sphereArea N * δ ^ (-(N : ℝ)) / (N : ℝ)) / r₀' +
    C_mom / r₀
  have hK_out_pos : 0 < K_out := by dsimp only [K_out]; positivity
  refine ⟨2 * K_out, by positivity, fun α q hα1 hα2 hq u hu w => ?_⟩
  have hα_pos : 0 < α := hα₀.trans_le hα1
  have hα_ltN : α < (N : ℝ) := hα2.trans_lt hN2
  have hc_le : rieszConstant N α ≤ c_max := (hcb α ⟨hα1, hα2⟩).2
  have hadm := hu.isAdmissible
  have hVprops := ground_potential_eq_reactF hu hp_hi w
  let V : Space N → ℝ := potential ⟨N, α, p, q⟩ u
  let ρ : Space N → ℝ := fun y => reactF p q (V y)
  have hV_pos : ∀ x, 0 < V x := hVprops.2.2.1
  have hV_bdd : BddAbove (Set.range V) := by
    obtain ⟨M, hM⟩ := hVprops.2.2.2.1
    exact ⟨M, fun _ ⟨x, hx⟩ => hx ▸ hM x⟩
  let M₀ : ℝ := ⨆ y : Space N, V y
  have hV_le_M₀ : ∀ y : Space N, V y ≤ M₀ := fun y => le_ciSup hV_bdd y
  have hM₀_nn : 0 ≤ M₀ := (hV_pos 0).le.trans (hV_le_M₀ 0)
  have hpr₀_bd : (∫ y : Space N, ρ y ^ r₀ ∂lebesgue N) ≤ C_mom := by
    have hae : (fun y : Space N => ρ y ^ r₀) =ᵐ[lebesgue N] fun y => |u y| ^ (p * r₀) := by
      filter_upwards [hVprops.2.2.2.2.2.1] with y hy
      change reactF p q (V y) ^ r₀ = |u y| ^ (p * r₀)
      rw [← hy]; unfold absPow; rw [← Real.rpow_mul (abs_nonneg _)]
    rw [integral_congr_ae hae]
    exact (hmom α q hα1 hα2 hq u hu).2.2.2.2.2.2
  have hpr₀_int : Integrable (fun y : Space N => ρ y ^ r₀) (lebesgue N) := by
    have hpr₀_ge2 : 2 ≤ p * r₀ := by
      dsimp only [r₀]
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      have := (div_lt_iff₀ hNr).mp (show 2 / (N : ℝ) < p - 1 by linarith)
      linarith
    have hpr₀_leq : p * r₀ ≤ q := by
      have hr₀_lt2 : r₀ < 2 := by dsimp only [r₀]; rw [div_lt_iff₀ (by positivity)]; linarith
      nlinarith [hadm.p_pos]
    have h1 := hu.isSolution.1.absPow_integrable_between hadm hpr₀_ge2 hpr₀_leq
    refine h1.congr ?_
    filter_upwards [hVprops.2.2.2.2.2.1] with y hy
    change |u y| ^ (p * r₀) = reactF p q (V y) ^ r₀
    rw [← hy]; unfold absPow; rw [← Real.rpow_mul (abs_nonneg _)]
  have hpt_bd : ∀ x : Space N, V x ≤ (1 / 2) * M₀ + K_out := by
    intro x
    dsimp only [V]
    rw [hVprops.2.2.2.2.2.2 x]
    unfold TfcTf000.SmallSetInteraction.densityPotential
    have hrow_int : Integrable (fun y : Space N => rieszKernel N α (x - y) * ρ y) (lebesgue N) := by
      have h1 := hu.isSolution.potential_row_integrable hadm x
      refine h1.congr ?_
      filter_upwards [hVprops.2.2.2.2.2.1] with y hy
      change rieszKernel N α (x - y) * absPow p u y = rieszKernel N α (x - y) * ρ y
      rw [hy]
    let B : Set (Space N) := Metric.ball x δ
    have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
    rw [← integral_add_compl hB_meas hrow_int]
    have hshift := integral_ball_shift_rieszKernel hN1 hα_pos hα_ltN hδ_pos x
    have hIn : (∫ y in B, rieszKernel N α (x - y) * ρ y ∂lebesgue N) ≤ (1 / 2) * M₀ := by
      have h1 : (∫ y in B, rieszKernel N α (x - y) * ρ y ∂lebesgue N) ≤
          ∫ y in B, M₀ * rieszKernel N α (x - y) ∂lebesgue N := by
        refine setIntegral_mono_on hrow_int.integrableOn (hshift.1.const_mul M₀) hB_meas fun y _ => ?_
        have hρ_le : ρ y ≤ M₀ := (reactF_le_self hp1.le hp_hi hq (hV_pos y).le).trans (hV_le_M₀ y)
        calc
          rieszKernel N α (x - y) * ρ y ≤ rieszKernel N α (x - y) * M₀ :=
            mul_le_mul_of_nonneg_left hρ_le (rieszKernel_nonneg hα_pos hα_ltN _)
          _ = M₀ * rieszKernel N α (x - y) := mul_comm _ _
      rw [integral_const_mul, hshift.2] at h1
      have hδα : δ ^ α ≤ δ ^ α₀ := Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 hα1
      have hmass : rieszConstant N α * sphereArea N * δ ^ α / α ≤ 1 / 2 := by
        have hstep : rieszConstant N α * sphereArea N * δ ^ α / α ≤
            c_max * sphereArea N * δ ^ α₀ / α₀ :=
          div_le_div₀ (by positivity)
            (mul_le_mul (mul_le_mul_of_nonneg_right hc_le hsp.le) hδα (by positivity) (by positivity))
            hα₀ hα1
        exact hstep.trans hδ_small
      calc
        (∫ y in B, rieszKernel N α (x - y) * ρ y ∂lebesgue N)
            ≤ M₀ * (rieszConstant N α * sphereArea N * δ ^ α / α) := h1
        _ ≤ M₀ * (1 / 2) := mul_le_mul_of_nonneg_left hmass hM₀_nn
        _ = (1 / 2) * M₀ := mul_comm _ _
    have hOut : (∫ y in Bᶜ, rieszKernel N α (x - y) * ρ y ∂lebesgue N) ≤ K_out :=
      potential_outside_young_bound hN hα_pos hα2 hδ_pos hδ_le1 hc_max hc_le
        (fun y => reactF_nonneg hp_hi hadm.q_gt_p (V y)) x hrow_int hpr₀_int hpr₀_bd
    linarith
  have hM₀_le : M₀ ≤ (1 / 2) * M₀ + K_out := ciSup_le hpt_bd
  intro x
  linarith [hV_le_M₀ x]

private lemma radial_invG_decay {N : ℕ} {α p q : ℝ}
    (hN : 1 ≤ N) (hp2 : p < 2) {u : Profile N}
    (hu : IsGroundState ⟨N, α, p, q⟩ u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    {x : Space N} (hx : x ≠ 0) :
    (invG p q (potential ⟨N, α, p, q⟩ u x)) ^ (2 : ℕ) ≤
      (massL2 u / (lebesgue N).real (Metric.ball (0 : Space N) 1)) * ‖x‖ ^ (-(N : ℝ)) := by
  have hadm := hu.isAdmissible
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hV_pos : 0 < potential ⟨N, α, p, q⟩ u x := hu.isSolution.potential_pos hadm x
  have hinv_eq : invG p q (potential ⟨N, α, p, q⟩ u x) = w.radial ‖x‖ := by
    rw [invG_eq_branchInverse hp2 hadm.q_gt_p hV_pos.le]
    exact (TfcTf000.OriginalPositiveInverse.ground_radial_inverse_p_lt_two w hu hp2 hx_pos).symm
  rw [hinv_eq]
  let r : ℝ := ‖x‖
  have hvol : (lebesgue N).real (Metric.ball (0 : Space N) r) =
      (lebesgue N).real (Metric.ball (0 : Space N) 1) * r ^ (N : ℝ) := by
    have h1 := (integral_ball_rpow_norm hN (s := 0) (R := r) hNr hx_pos).2
    simp only [neg_zero, Real.rpow_zero, sub_zero, setIntegral_const, smul_eq_mul, mul_one] at h1
    change (lebesgue N).real (Metric.ball (0 : Space N) r) = _
    unfold sphereArea at h1
    unfold lebesgue at h1 ⊢
    rw [h1]
    field_simp [hNr.ne']
  have hne : ∀ᵐ y : Space N ∂lebesgue N, y ≠ 0 := by
    let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    unfold lebesgue
    exact (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hae_le : ∀ᵐ y : Space N ∂(lebesgue N).restrict (Metric.ball (0 : Space N) r),
      w.radial r ^ (2 : ℕ) ≤ |u y| ^ (2 : ℕ) := by
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    filter_upwards [w.ae_eq, hne] with y hy hyne hym
    have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hyne
    have hyr : ‖y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hym
    have hmono : w.radial r ≤ w.radial ‖y‖ := w.antitone hy0 hx_pos hyr.le
    have hnn : 0 ≤ w.radial r := w.nonnegative r hx_pos
    rw [hy, abs_of_nonneg (hnn.trans hmono)]
    exact pow_le_pow_left₀ hnn hmono 2
  have hA_int : Integrable (fun y : Space N => |u y| ^ (2 : ℕ)) (lebesgue N) :=
    hu.isSolution.1.massL2_integrable
  have hconst_int : IntegrableOn (fun _ : Space N => w.radial r ^ (2 : ℕ))
      (Metric.ball (0 : Space N) r) (lebesgue N) := by
    unfold lebesgue
    exact integrableOn_const (hs := measure_ball_lt_top.ne)
  have hmono_int := setIntegral_mono_ae_restrict hconst_int hA_int.integrableOn hae_le
  rw [setIntegral_const, smul_eq_mul, hvol] at hmono_int
  have hset_le : (∫ y in Metric.ball (0 : Space N) r, |u y| ^ (2 : ℕ) ∂lebesgue N) ≤ massL2 u :=
    setIntegral_le_integral hA_int (Eventually.of_forall fun y => sq_nonneg _)
  have hprod : (lebesgue N).real (Metric.ball (0 : Space N) 1) * r ^ (N : ℝ) * w.radial r ^ (2 : ℕ) ≤
      massL2 u := hmono_int.trans hset_le
  have hV1 : 0 < (lebesgue N).real (Metric.ball (0 : Space N) 1) := unitBall_vol_pos N
  have hrN : 0 < r ^ (N : ℝ) := Real.rpow_pos_of_pos hx_pos _
  have hdiv : w.radial r ^ (2 : ℕ) ≤ massL2 u / ((lebesgue N).real (Metric.ball (0 : Space N) 1) * r ^ (N : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hV1 hrN)]
    linarith
  calc
    w.radial r ^ (2 : ℕ)
        ≤ massL2 u / ((lebesgue N).real (Metric.ball (0 : Space N) 1) * r ^ (N : ℝ)) := hdiv
    _ = (massL2 u / (lebesgue N).real (Metric.ball (0 : Space N) 1)) * r ^ (-(N : ℝ)) := by
          rw [Real.rpow_neg hx_pos.le, div_mul_eq_div_div, div_eq_mul_inv]

private lemma riesz_one_step_decay {N : ℕ} {α γ A M : ℝ}
    (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < (N : ℝ)) (hγα : α < γ) (hA : 0 ≤ A) (hM : 0 ≤ M)
    {ρ : Space N → ℝ} (hρ_int : Integrable ρ (lebesgue N))
    (hρ_nn : ∀ y, 0 ≤ ρ y) (hρ_bd : ∀ y, ρ y ≤ A * decay γ y)
    (hV_bd : ∀ x, TfcTf000.SmallSetInteraction.densityPotential N α ρ x ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ x : Space N, TfcTf000.SmallSetInteraction.densityPotential N α ρ x ≤
        C * decay (min (γ - α) ((N : ℝ) - α)) x := by
  let s : ℝ := min (γ - α) ((N : ℝ) - α)
  have hs_pos : 0 < s := lt_min (sub_pos.mpr hγα) (sub_pos.mpr hαN)
  have hc_pos : 0 < rieszConstant N α := rieszConstant_pos hα hαN
  have hsp : 0 < sphereArea N := sphereArea_pos hN
  let I_ρ : ℝ := ∫ y : Space N, ρ y ∂lebesgue N
  have hI_nn : 0 ≤ I_ρ := integral_nonneg hρ_nn
  let C : ℝ := max (M * (3 : ℝ) ^ s)
    ((4 : ℝ) ^ s * (A * (rieszConstant N α * sphereArea N / α) + rieszConstant N α * I_ρ)) + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ M * (3 : ℝ) ^ s := by positivity
    dsimp only [C]
    linarith [le_max_left (M * (3 : ℝ) ^ s)
      ((4 : ℝ) ^ s * (A * (rieszConstant N α * sphereArea N / α) + rieszConstant N α * I_ρ))]
  refine ⟨C, hC_pos, fun x => ?_⟩
  by_cases hx2 : ‖x‖ < 2
  · have hdec_ge : (3 : ℝ) ^ (-s) ≤ decay s x :=
      Real.rpow_le_rpow_of_nonpos (bracket_pos x) (by linarith) (by linarith)
    have h1le : 1 ≤ (3 : ℝ) ^ s * decay s x := by
      have hmul := mul_le_mul_of_nonneg_left hdec_ge (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) s)
      rwa [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), add_neg_cancel, Real.rpow_zero] at hmul
    have hM_le : M * (3 : ℝ) ^ s ≤ C := (le_max_left _ _).trans (by dsimp only [C]; linarith)
    calc
      TfcTf000.SmallSetInteraction.densityPotential N α ρ x ≤ M * 1 := by linarith [hV_bd x]
      _ ≤ M * ((3 : ℝ) ^ s * decay s x) := mul_le_mul_of_nonneg_left h1le hM
      _ = M * (3 : ℝ) ^ s * decay s x := by ring
      _ ≤ C * decay s x := mul_le_mul_of_nonneg_right hM_le (decay_nonneg s x)
  · have hr2 : 2 ≤ ‖x‖ := le_of_not_gt hx2
    let r : ℝ := ‖x‖
    have hr_half_ge1 : 1 ≤ r / 2 := by dsimp only [r]; linarith
    have hr_half_pos : 0 < r / 2 := by linarith
    have h4dec : (r / 2) ^ (-s) ≤ (4 : ℝ) ^ s * decay s x := by
      have h1r : 1 + ‖x‖ ≤ 4 * (r / 2) := by dsimp only [r]; linarith
      have hpow := Real.rpow_le_rpow_of_nonpos (bracket_pos x) h1r (by linarith : -s ≤ 0)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hr_half_pos.le] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) s)
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4), add_neg_cancel,
        Real.rpow_zero, one_mul] at hmul
      exact hmul
    let B : Set (Space N) := Metric.ball x (r / 2)
    have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have hshift := integral_ball_shift_rieszKernel hN hα hαN hr_half_pos x
    have hrow_int : Integrable (fun y : Space N => rieszKernel N α (x - y) * ρ y) (lebesgue N) := by
      have hmeas : AEStronglyMeasurable (fun y : Space N => rieszKernel N α (x - y) * ρ y) (lebesgue N) :=
        ((rieszKernel_measurable N α).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
          hρ_int.aestronglyMeasurable
      have hin : IntegrableOn (fun y : Space N => rieszKernel N α (x - y) * ρ y) B (lebesgue N) := by
        refine (hshift.1.const_mul A).mono' hmeas.restrict (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rieszKernel_nonneg hα hαN _) (hρ_nn y))]
        have hρA : ρ y ≤ A := (hρ_bd y).trans (by
          calc A * decay γ y ≤ A * 1 := mul_le_mul_of_nonneg_left (decay_le_one (by linarith) y) hA
            _ = A := mul_one A)
        calc
          rieszKernel N α (x - y) * ρ y ≤ rieszKernel N α (x - y) * A :=
            mul_le_mul_of_nonneg_left hρA (rieszKernel_nonneg hα hαN _)
          _ = A * rieszKernel N α (x - y) := mul_comm _ _
      have hout : IntegrableOn (fun y : Space N => rieszKernel N α (x - y) * ρ y) Bᶜ (lebesgue N) := by
        refine (hρ_int.const_mul (rieszConstant N α * (r / 2) ^ (α - (N : ℝ)))).integrableOn.mono'
          hmeas.restrict ?_
        rw [ae_restrict_iff' hB_meas.compl]
        exact Eventually.of_forall fun y hy => by
          have hge : r / 2 ≤ ‖x - y‖ := by
            simpa [B, Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
          have hne : x - y ≠ 0 := by intro h0; rw [h0, norm_zero] at hge; linarith
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rieszKernel_nonneg hα hαN _) (hρ_nn y)),
            rieszKernel_eq_of_ne_zero N α hne]
          have hpow := Real.rpow_le_rpow_of_nonpos hr_half_pos hge (by linarith : α - (N : ℝ) ≤ 0)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc_pos.le) (hρ_nn y)
      rw [← integrableOn_univ, ← Set.union_compl_self B]
      exact hin.union hout
    unfold TfcTf000.SmallSetInteraction.densityPotential
    rw [← integral_add_compl hB_meas hrow_int]
    have hIn : (∫ y in B, rieszKernel N α (x - y) * ρ y ∂lebesgue N) ≤
        A * (rieszConstant N α * sphereArea N / α) * ((4 : ℝ) ^ s * decay s x) := by
      have h1 : (∫ y in B, rieszKernel N α (x - y) * ρ y ∂lebesgue N) ≤
          ∫ y in B, (A * (r / 2) ^ (-γ)) * rieszKernel N α (x - y) ∂lebesgue N := by
        refine setIntegral_mono_on hrow_int.integrableOn (hshift.1.const_mul _) hB_meas fun y hy => ?_
        have hxy : ‖x - y‖ < r / 2 := by
          simpa [B, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
        have hy_ge : r / 2 ≤ 1 + ‖y‖ := by
          have htri : r ≤ ‖x - y‖ + ‖y‖ := by
            have := norm_add_le (x - y) y; simpa [sub_add_cancel] using this
          linarith
        have hdec_y : decay γ y ≤ (r / 2) ^ (-γ) :=
          Real.rpow_le_rpow_of_nonpos hr_half_pos hy_ge (by linarith)
        calc
          rieszKernel N α (x - y) * ρ y ≤ rieszKernel N α (x - y) * (A * (r / 2) ^ (-γ)) :=
            mul_le_mul_of_nonneg_left ((hρ_bd y).trans (mul_le_mul_of_nonneg_left hdec_y hA))
              (rieszKernel_nonneg hα hαN _)
          _ = (A * (r / 2) ^ (-γ)) * rieszKernel N α (x - y) := mul_comm _ _
      rw [integral_const_mul, hshift.2] at h1
      have hpow : (r / 2) ^ (-γ) * (r / 2) ^ α = (r / 2) ^ (-(γ - α)) := by
        rw [← Real.rpow_add hr_half_pos]; congr 1; ring
      have hle_s : (r / 2) ^ (-(γ - α)) ≤ (r / 2) ^ (-s) :=
        Real.rpow_le_rpow_of_exponent_le hr_half_ge1 (neg_le_neg (min_le_left _ _))
      calc
        (∫ y in B, rieszKernel N α (x - y) * ρ y ∂lebesgue N)
            ≤ A * (rieszConstant N α * sphereArea N / α) * ((r / 2) ^ (-γ) * (r / 2) ^ α) :=
              h1.trans_eq (by ring)
        _ = A * (rieszConstant N α * sphereArea N / α) * (r / 2) ^ (-(γ - α)) := by rw [hpow]
        _ ≤ A * (rieszConstant N α * sphereArea N / α) * ((4 : ℝ) ^ s * decay s x) :=
              mul_le_mul_of_nonneg_left (hle_s.trans h4dec) (by positivity)
    have hOut : (∫ y in Bᶜ, rieszKernel N α (x - y) * ρ y ∂lebesgue N) ≤
        rieszConstant N α * I_ρ * ((4 : ℝ) ^ s * decay s x) := by
      let c_out : ℝ := rieszConstant N α * ((4 : ℝ) ^ s * decay s x)
      have hc_out_nn : 0 ≤ c_out :=
        mul_nonneg hc_pos.le (mul_nonneg (by positivity) (decay_nonneg s x))
      have h1 : (∫ y in Bᶜ, rieszKernel N α (x - y) * ρ y ∂lebesgue N) ≤
          ∫ y in Bᶜ, c_out * ρ y ∂lebesgue N := by
        refine setIntegral_mono_on hrow_int.integrableOn (hρ_int.const_mul c_out).integrableOn
          hB_meas.compl fun y hy => ?_
        have hge : r / 2 ≤ ‖x - y‖ := by
          simpa [B, Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
        have hne : x - y ≠ 0 := by intro h0; rw [h0, norm_zero] at hge; linarith
        rw [rieszKernel_eq_of_ne_zero N α hne]
        have hpow1 : ‖x - y‖ ^ (α - (N : ℝ)) ≤ (r / 2) ^ (-((N : ℝ) - α)) := by
          calc
            ‖x - y‖ ^ (α - (N : ℝ)) ≤ (r / 2) ^ (α - (N : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos hr_half_pos hge (by linarith)
            _ = (r / 2) ^ (-((N : ℝ) - α)) := by congr 1; ring
        have hpow2 : (r / 2) ^ (-((N : ℝ) - α)) ≤ (r / 2) ^ (-s) :=
          Real.rpow_le_rpow_of_exponent_le hr_half_ge1 (neg_le_neg (min_le_right _ _))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((hpow1.trans hpow2).trans h4dec) hc_pos.le) (hρ_nn y)
      calc
        (∫ y in Bᶜ, rieszKernel N α (x - y) * ρ y ∂lebesgue N)
            ≤ ∫ y : Space N, c_out * ρ y ∂lebesgue N :=
              h1.trans (setIntegral_le_integral (hρ_int.const_mul c_out)
                (Eventually.of_forall fun y => mul_nonneg hc_out_nn (hρ_nn y)))
        _ = rieszConstant N α * I_ρ * ((4 : ℝ) ^ s * decay s x) := by
              rw [integral_const_mul]; dsimp only [c_out, I_ρ]; ring
    have hC_ge : (4 : ℝ) ^ s * (A * (rieszConstant N α * sphereArea N / α) + rieszConstant N α * I_ρ) ≤ C :=
      (le_max_right _ _).trans (by dsimp only [C]; linarith)
    calc
      (∫ y in B, rieszKernel N α (x - y) * ρ y ∂lebesgue N) +
          (∫ y in Bᶜ, rieszKernel N α (x - y) * ρ y ∂lebesgue N)
          ≤ A * (rieszConstant N α * sphereArea N / α) * ((4 : ℝ) ^ s * decay s x) +
              rieszConstant N α * I_ρ * ((4 : ℝ) ^ s * decay s x) := by exact add_le_add hIn hOut
      _ = (4 : ℝ) ^ s * (A * (rieszConstant N α * sphereArea N / α) + rieszConstant N α * I_ρ) *
            decay s x := by ring
      _ ≤ C * decay s x := mul_le_mul_of_nonneg_right hC_ge (decay_nonneg s x)

private lemma individual_potential_decay {N : ℕ} {α p q σ : ℝ}
    (hN : 3 ≤ N) (hp_lo : 1 + 2 / (N : ℝ) < p) (hp_hi : p < 2)
    (hα : 0 < α) (hα2 : α ≤ 2) (hσm : σ < (N : ℝ) - 2)
    {u : Profile N} (hu : IsGroundState ⟨N, α, p, q⟩ u)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    ∃ C_ind : ℝ, 0 < C_ind ∧ ∀ x : Space N, potential ⟨N, α, p, q⟩ u x ≤ C_ind * decay σ x := by
  have hadm := hu.isAdmissible
  have hN1 : 1 ≤ N := by omega
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  have hαN : α < (N : ℝ) := hα2.trans_lt hN2
  have hp1 : 1 < p := by
    have : 0 < 2 / (N : ℝ) := by positivity
    linarith
  have hp0 : 0 < p := by linarith
  have ha : 0 < 2 - p := sub_pos.mpr hp_hi
  have hNp : (N : ℝ) + 2 < (N : ℝ) * p := by
    have := (div_lt_iff₀ hNr).mp (show 2 / (N : ℝ) < p - 1 by linarith)
    linarith
  have hVprops := ground_potential_eq_reactF hu hp_hi w
  let V : Space N → ℝ := potential ⟨N, α, p, q⟩ u
  let ρ : Space N → ℝ := fun y => reactF p q (V y)
  obtain ⟨M, hM⟩ := hVprops.2.2.2.1
  have hM_nn : 0 ≤ M := (hVprops.2.2.1 0).le.trans (hM 0)
  have hρ_int : Integrable ρ (lebesgue N) :=
    (hu.isSolution.density_integrable hadm).congr hVprops.2.2.2.2.2.1
  have hρ_nn : ∀ y, 0 ≤ ρ y := fun y => reactF_nonneg hp_hi hadm.q_gt_p (V y)
  have hV_eq : ∀ x, TfcTf000.SmallSetInteraction.densityPotential N α ρ x = V x :=
    fun x => (hVprops.2.2.2.2.2.2 x).symm
  -- Step 0: initial decay of ρ from radial L2 bound: ρ(y) ≤ A₀ * decay (N * p / 2) y
  let A_rad : ℝ := (massL2 u / (lebesgue N).real (Metric.ball (0 : Space N) 1)) ^ (p / 2)
  have hA_rad_nn : 0 ≤ A_rad := Real.rpow_nonneg (div_nonneg (massL2_nonneg u) (unitBall_vol_pos N).le) _
  let M_ρ : ℝ := M ^ (p / (2 - p))
  have hM_ρ_nn : 0 ≤ M_ρ := Real.rpow_nonneg hM_nn _
  let A₀ : ℝ := max (M_ρ * (2 : ℝ) ^ ((N : ℝ) * p / 2)) (A_rad * (2 : ℝ) ^ ((N : ℝ) * p / 2))
  have hA₀_nn : 0 ≤ A₀ := (by positivity : 0 ≤ M_ρ * (2 : ℝ) ^ ((N : ℝ) * p / 2)).trans (le_max_left _ _)
  have hρ_init : ∀ y : Space N, ρ y ≤ A₀ * decay ((N : ℝ) * p / 2) y := by
    intro y
    by_cases hy1 : ‖y‖ < 1
    · have hρM : ρ y ≤ M_ρ :=
        (reactF_le_rpow hp0 hp_hi hadm.q_gt_p (hVprops.2.2.1 y).le).trans
          (Real.rpow_le_rpow (hVprops.2.2.1 y).le (hM y) (by positivity))
      have hdec : (2 : ℝ) ^ (-((N : ℝ) * p / 2)) ≤ decay ((N : ℝ) * p / 2) y :=
        Real.rpow_le_rpow_of_nonpos (bracket_pos y) (by linarith)
          (neg_nonpos.mpr (by positivity))
      have h1le : 1 ≤ (2 : ℝ) ^ ((N : ℝ) * p / 2) * decay ((N : ℝ) * p / 2) y := by
        have hmul := mul_le_mul_of_nonneg_left hdec (Real.rpow_nonneg two_pos.le ((N : ℝ) * p / 2))
        rwa [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero] at hmul
      calc
        ρ y ≤ M_ρ * 1 := by linarith
        _ ≤ M_ρ * ((2 : ℝ) ^ ((N : ℝ) * p / 2) * decay ((N : ℝ) * p / 2) y) :=
              mul_le_mul_of_nonneg_left h1le hM_ρ_nn
        _ = (M_ρ * (2 : ℝ) ^ ((N : ℝ) * p / 2)) * decay ((N : ℝ) * p / 2) y := by ring
        _ ≤ A₀ * decay ((N : ℝ) * p / 2) y :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (decay_nonneg _ y)
    · have hy_ge1 : 1 ≤ ‖y‖ := le_of_not_gt hy1
      have hy_pos : 0 < ‖y‖ := by linarith
      have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
      have hsq := radial_invG_decay hN1 hp_hi hu w hy_ne
      have hinv_nn : 0 ≤ invG p q (V y) := invG_nonneg hp_hi hadm.q_gt_p (V y)
      have hpow := Real.rpow_le_rpow (sq_nonneg _) hsq (half_pos hp0).le
      rw [← Real.rpow_natCast (invG p q (V y)) 2, ← Real.rpow_mul hinv_nn,
        show (2 : ℕ) * (p / 2) = p by norm_num; ring,
        Real.mul_rpow (div_nonneg (massL2_nonneg u) (unitBall_vol_pos N).le) (Real.rpow_nonneg hy_pos.le _),
        ← Real.rpow_mul hy_pos.le, show -(N : ℝ) * (p / 2) = -((N : ℝ) * p / 2) by ring] at hpow
      have hdec : ‖y‖ ^ (-((N : ℝ) * p / 2)) ≤ (2 : ℝ) ^ ((N : ℝ) * p / 2) * decay ((N : ℝ) * p / 2) y := by
        have h1y : 1 + ‖y‖ ≤ 2 * ‖y‖ := by linarith
        have hp' := Real.rpow_le_rpow_of_nonpos (z := -((N : ℝ) * p / 2)) (bracket_pos y) h1y
          (neg_nonpos.mpr (by positivity))
        rw [Real.mul_rpow two_pos.le hy_pos.le] at hp'
        have hmul := mul_le_mul_of_nonneg_left hp' (Real.rpow_nonneg two_pos.le ((N : ℝ) * p / 2))
        rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
        exact hmul
      calc
        ρ y ≤ A_rad * ‖y‖ ^ (-((N : ℝ) * p / 2)) := hpow
        _ ≤ A_rad * ((2 : ℝ) ^ ((N : ℝ) * p / 2) * decay ((N : ℝ) * p / 2) y) :=
              mul_le_mul_of_nonneg_left hdec hA_rad_nn
        _ = (A_rad * (2 : ℝ) ^ ((N : ℝ) * p / 2)) * decay ((N : ℝ) * p / 2) y := by ring
        _ ≤ A₀ * decay ((N : ℝ) * p / 2) y :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (decay_nonneg _ y)
  -- Step 1: initial potential decay exponent s₀ ≥ (N - 2) / 2
  have hγ₀_gt : α < (N : ℝ) * p / 2 := by linarith
  obtain ⟨C₀, hC₀_pos, hV₀⟩ := riesz_one_step_decay hN1 hα hαN hγ₀_gt hA₀_nn hM_nn
    hρ_int hρ_nn hρ_init (fun x => by rw [hV_eq x]; exact hM x)
  let s₀ : ℝ := min ((N : ℝ) * p / 2 - α) ((N : ℝ) - α)
  have hs₀_ge : ((N : ℝ) - 2) / 2 ≤ s₀ := le_min (by linarith) (by linarith)
  -- Step 2: bootstrap step δ_step = (K - 1) * ((N - 2) / 2) - 2 > 0
  let K : ℝ := p / (2 - p)
  have hK_pos : 0 < K := div_pos hp0 ha
  have hK_sub1 : 4 / ((N : ℝ) - 2) < K - 1 := by
    have hnum : 4 / (N : ℝ) < 2 * p - 2 := by
      have := (div_lt_iff₀ hNr).mp (show 2 / (N : ℝ) < p - 1 by linarith)
      rw [div_lt_iff₀ hNr]; linarith
    have h1 : K - 1 = (2 * p - 2) / (2 - p) := by dsimp only [K]; field_simp [ha.ne']; ring
    rw [h1, div_lt_div_iff₀ (by linarith) ha]
    have h2 : 2 - p < ((N : ℝ) - 2) / (N : ℝ) := by
      rw [lt_div_iff₀ hNr]; linarith
    have h3 : 4 * (2 - p) < (2 * p - 2) * ((N : ℝ) - 2) := by
      have h4 := (div_lt_iff₀ hNr).mp hnum
      have h5 := (lt_div_iff₀ hNr).mp h2
      nlinarith
    exact h3
  let δ_step : ℝ := (K - 1) * (((N : ℝ) - 2) / 2) - 2
  have hδ_pos : 0 < δ_step := by
    dsimp only [δ_step]
    have h1 := (div_lt_iff₀ (by linarith : (0 : ℝ) < (N : ℝ) - 2)).mp hK_sub1
    linarith
  have hboot : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ x : Space N, V x ≤ C * decay (min (s₀ + (k : ℝ) * δ_step) ((N : ℝ) - α)) x := by
    intro k
    induction k with
    | zero =>
      refine ⟨C₀, hC₀_pos, fun x => ?_⟩
      have hs0_le : s₀ ≤ (N : ℝ) - α := min_le_right _ _
      have hmin : min (s₀ + ((0 : ℕ) : ℝ) * δ_step) ((N : ℝ) - α) = s₀ := by
        simpa only [Nat.cast_zero, zero_mul, add_zero] using min_eq_left hs0_le
      rw [hmin]
      simpa only [hV_eq x] using hV₀ x
    | succ k ih =>
      obtain ⟨C_k, hC_k_pos, hV_k⟩ := ih
      let s_k : ℝ := min (s₀ + (k : ℝ) * δ_step) ((N : ℝ) - α)
      have hs_k_ge : ((N : ℝ) - 2) / 2 ≤ s_k :=
        le_min (by have : 0 ≤ (k : ℝ) * δ_step := mul_nonneg (Nat.cast_nonneg k) hδ_pos.le; linarith)
          (by linarith)
      have hKsk_gt : α < K * s_k := by
        have hstep_k : δ_step ≤ (K - 1) * s_k - α := by
          have hK1_pos : 0 < K - 1 := (by positivity : (0 : ℝ) < 4 / ((N : ℝ) - 2)).trans hK_sub1
          have hmul := mul_le_mul_of_nonneg_left hs_k_ge hK1_pos.le
          dsimp only [δ_step]
          linarith
        have : s_k + δ_step ≤ K * s_k - α := by linarith
        linarith
      have hρ_k : ∀ y : Space N, ρ y ≤ C_k ^ K * decay (K * s_k) y := by
        intro y
        have h1 := reactF_le_rpow hp0 hp_hi hadm.q_gt_p (hVprops.2.2.1 y).le
        have h2 := Real.rpow_le_rpow (hVprops.2.2.1 y).le (hV_k y) hK_pos.le
        rw [Real.mul_rpow hC_k_pos.le (decay_nonneg s_k y)] at h2
        have h3 : (decay s_k y) ^ K = decay (K * s_k) y := by
          unfold decay
          rw [← Real.rpow_mul (show (0 : ℝ) ≤ 1 + ‖y‖ from (bracket_pos y).le)]
          congr 1; ring
        rw [h3] at h2
        exact h1.trans h2
      obtain ⟨C_next, hC_next_pos, hV_next⟩ := riesz_one_step_decay hN1 hα hαN hKsk_gt
        (Real.rpow_nonneg hC_k_pos.le K) hM_nn hρ_int hρ_nn hρ_k
        (fun x => by rw [hV_eq x]; exact hM x)
      refine ⟨C_next, hC_next_pos, fun x => ?_⟩
      have hexp_le : min (s₀ + ((k + 1 : ℕ) : ℝ) * δ_step) ((N : ℝ) - α) ≤
          min (K * s_k - α) ((N : ℝ) - α) := by
        refine le_min ?_ (min_le_right _ _)
        by_cases hcase : s₀ + (k : ℝ) * δ_step ≤ (N : ℝ) - α
        · have hsk_eq : s_k = s₀ + (k : ℝ) * δ_step := min_eq_left hcase
          have hK1_pos : 0 < K - 1 := (by positivity : (0 : ℝ) < 4 / ((N : ℝ) - 2)).trans hK_sub1
          have hstep_k : δ_step ≤ (K - 1) * s_k - α := by
            have hmul := mul_le_mul_of_nonneg_left hs_k_ge hK1_pos.le
            dsimp only [δ_step]; linarith
          calc
            min (s₀ + ((k + 1 : ℕ) : ℝ) * δ_step) ((N : ℝ) - α)
                ≤ s₀ + ((k + 1 : ℕ) : ℝ) * δ_step := min_le_left _ _
            _ = s_k + δ_step := by push_cast; rw [hsk_eq]; ring
            _ ≤ K * s_k - α := by linarith
        · have hsk_eq : s_k = (N : ℝ) - α := min_eq_right (le_of_not_ge hcase)
          have hK1_pos : 0 < K - 1 := (by positivity : (0 : ℝ) < 4 / ((N : ℝ) - 2)).trans hK_sub1
          have hstep_k : δ_step ≤ (K - 1) * s_k - α := by
            have hmul := mul_le_mul_of_nonneg_left hs_k_ge hK1_pos.le
            dsimp only [δ_step]; linarith
          calc
            min (s₀ + ((k + 1 : ℕ) : ℝ) * δ_step) ((N : ℝ) - α)
                ≤ (N : ℝ) - α := min_le_right _ _
            _ = s_k := hsk_eq.symm
            _ ≤ K * s_k - α := by linarith
      have hstep := hV_next x
      rw [hV_eq x] at hstep
      exact hstep.trans (mul_le_mul_of_nonneg_left (decay_antitone_exp hexp_le x) hC_next_pos.le)
  -- Pick k so s₀ + k * δ_step ≥ N - α
  obtain ⟨k, hk⟩ := exists_nat_gt (((N : ℝ) - α - s₀) / δ_step)
  obtain ⟨C_ind, hC_ind_pos, hV_ind⟩ := hboot k
  have hk_ge : (N : ℝ) - α ≤ s₀ + (k : ℝ) * δ_step := by
    have h1 := (div_lt_iff₀ hδ_pos).mp hk
    linarith
  refine ⟨C_ind, hC_ind_pos, fun x => ?_⟩
  have h1 := hV_ind x
  rw [min_eq_right hk_ge] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (decay_antitone_exp (by linarith) x) hC_ind_pos.le)

theorem uniform_ground_envelopes {N : ℕ} {p α₀ σ : ℝ}
    (hN : 3 ≤ N) (hp_lo : 1 + 2 / (N : ℝ) < p) (hp_hi : p < 2)
    (hα₀ : 0 < α₀) (hα₀2 : α₀ < 2) (hσ0 : 0 < σ) (hσm : σ < (N : ℝ) - 2) :
    ∃ M_V M_u M_ρ C_V C_ρ C_u : ℝ,
      0 < M_V ∧ 0 < M_u ∧ 0 < M_ρ ∧ 0 < C_V ∧ 0 < C_ρ ∧ 0 < C_u ∧
      ∀ α q : ℝ, α₀ ≤ α → α ≤ 2 → 2 * p ≤ q →
        ∀ u : Profile N, IsGroundState ⟨N, α, p, q⟩ u →
          TfcTf000.RadialBoundary.WeakRadialWitness u →
            let V := potential ⟨N, α, p, q⟩ u
            Continuous V ∧
            (∀ x y : Space N, ‖x‖ = ‖y‖ → V x = V y) ∧
            (∀ x : Space N, 0 < V x ∧ V x ≤ M_V) ∧
            (∀ x : Space N, 0 < invG p q (V x) ∧ invG p q (V x) ≤ M_u) ∧
            (∀ x : Space N, 0 < reactF p q (V x) ∧ reactF p q (V x) ≤ M_ρ) ∧
            (u =ᵐ[lebesgue N] fun x => invG p q (V x)) ∧
            (absPow p u =ᵐ[lebesgue N] fun x => reactF p q (V x)) ∧
            (∀ x : Space N, V x = TfcTf000.SmallSetInteraction.densityPotential N α
              (fun y => reactF p q (V y)) x) ∧
            (∀ x : Space N, V x ≤ C_V * decay σ x) ∧
            (∀ x : Space N, reactF p q (V x) ≤ C_ρ * decay (σ * (p / (2 - p))) x) ∧
            (∀ x : Space N, (invG p q (V x)) ^ (2 : ℕ) ≤ C_u * decay (2 * σ / (2 - p)) x) := by
  obtain ⟨_, C_mom, _, hC_mom, hmom⟩ := uniform_moments hN hp_lo hp_hi hα₀ hα₀2
  obtain ⟨M_V, hM_V, hV_sup⟩ := uniform_potential_sup_bound hN hp_lo hp_hi hα₀ hα₀2
  obtain ⟨C_σ, hC_σ, hwt⟩ := riesz_weighted_estimate hN hα₀ hα₀2 hσ0 hσm
  obtain ⟨C_3, hC_3, h3reg⟩ := riesz_three_region_bound hN hα₀ hα₀2 (β := (N : ℝ) + 1) (by linarith)
  have hN1 : 1 ≤ N := by omega
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  have hp1 : 1 < p := by
    have : 0 < 2 / (N : ℝ) := by positivity
    linarith
  have hp0 : 0 < p := by linarith
  have ha : 0 < 2 - p := sub_pos.mpr hp_hi
  have hgap : 0 < (N : ℝ) * (p - 1) - 2 := by
    have := (div_lt_iff₀ hNr).mp (show 2 / (N : ℝ) < p - 1 by linarith)
    linarith
  let C_rad : ℝ := (C_mom / (lebesgue N).real (Metric.ball (0 : Space N) 1)) ^ (p - 1)
  have hC_rad_pos : 0 < C_rad :=
    Real.rpow_pos_of_pos (div_pos hC_mom (unitBall_vol_pos N)) _
  let R : ℝ := max 1 ((2 * C_σ * C_rad) ^ (1 / ((N : ℝ) * (p - 1) - 2)))
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hR_small : C_rad * R ^ (-((N : ℝ) * (p - 1) - 2)) * C_σ ≤ 1 / 2 := by
    have h1 : (2 * C_σ * C_rad) ^ (1 / ((N : ℝ) * (p - 1) - 2)) ≤ R := le_max_right _ _
    have h2 : 2 * C_σ * C_rad ≤ R ^ ((N : ℝ) * (p - 1) - 2) := by
      have hp := Real.rpow_le_rpow (by positivity) h1 hgap.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hgap.ne', Real.rpow_one] at hp
    rw [Real.rpow_neg hR_pos.le]
    have hRpow_pos : 0 < R ^ ((N : ℝ) * (p - 1) - 2) := Real.rpow_pos_of_pos hR_pos _
    rw [show C_rad * (R ^ ((N : ℝ) * (p - 1) - 2))⁻¹ * C_σ =
      C_rad * C_σ / R ^ ((N : ℝ) * (p - 1) - 2) by ring, div_le_iff₀ hRpow_pos]
    linarith
  let C_core : ℝ := C_3 * (M_V * (1 + R) ^ ((N : ℝ) + 1))
  have hC_core_pos : 0 < C_core := by dsimp only [C_core]; positivity
  let C_V : ℝ := 2 * C_core
  let M_u : ℝ := M_V ^ (1 / (2 - p))
  let M_ρ : ℝ := M_V ^ (p / (2 - p))
  let C_ρ : ℝ := C_V ^ (p / (2 - p))
  let C_u : ℝ := C_V ^ (2 / (2 - p))
  have hC_V_pos : 0 < C_V := by dsimp only [C_V]; positivity
  have hM_u_pos : 0 < M_u := Real.rpow_pos_of_pos hM_V _
  have hM_ρ_pos : 0 < M_ρ := Real.rpow_pos_of_pos hM_V _
  have hC_ρ_pos : 0 < C_ρ := Real.rpow_pos_of_pos hC_V_pos _
  have hC_u_pos : 0 < C_u := Real.rpow_pos_of_pos hC_V_pos _
  refine ⟨M_V, M_u, M_ρ, C_V, C_ρ, C_u,
    hM_V, hM_u_pos, hM_ρ_pos, hC_V_pos, hC_ρ_pos, hC_u_pos,
    fun α q hα1 hα2 hq u hu w => ?_⟩
  have hα_pos : 0 < α := hα₀.trans_le hα1
  have hα_ltN : α < (N : ℝ) := hα2.trans_lt hN2
  have hadm := hu.isAdmissible
  have hVprops := ground_potential_eq_reactF hu hp_hi w
  let V : Space N → ℝ := potential ⟨N, α, p, q⟩ u
  let ρ : Space N → ℝ := fun y => reactF p q (V y)
  have hV_pos : ∀ x, 0 < V x := hVprops.2.2.1
  have hV_le_M : ∀ x, V x ≤ M_V := hV_sup α q hα1 hα2 hq u hu w
  have hu_pos_bd : ∀ x : Space N, 0 < invG p q (V x) ∧ invG p q (V x) ≤ M_u := fun x =>
    ⟨invG_pos hp_hi hadm.q_gt_p (hV_pos x),
      (invG_le_rpow hp_hi hadm.q_gt_p (hV_pos x).le).trans
        (Real.rpow_le_rpow (hV_pos x).le (hV_le_M x) (by positivity))⟩
  have hρ_pos_bd : ∀ x : Space N, 0 < ρ x ∧ ρ x ≤ M_ρ := fun x =>
    ⟨Real.rpow_pos_of_pos (hu_pos_bd x).1 p,
      (reactF_le_rpow hp0 hp_hi hadm.q_gt_p (hV_pos x).le).trans
        (Real.rpow_le_rpow (hV_pos x).le (hV_le_M x) (by positivity))⟩
  -- Second absorption: finite individual X_σ norm first
  obtain ⟨C_ind, _, hV_ind⟩ := individual_potential_decay hN hp_lo hp_hi hα_pos hα2 hσm hu w
  have hX_bdd : BddAbove (Set.range fun x : Space N => (1 + ‖x‖) ^ σ * V x) := by
    refine ⟨C_ind, fun _ ⟨x, hx⟩ => ?_⟩
    rw [← hx]
    have h1x : (0 : ℝ) < 1 + ‖x‖ := bracket_pos x
    have h1 := mul_le_mul_of_nonneg_left (hV_ind x) (Real.rpow_nonneg h1x.le σ)
    unfold decay at h1
    rw [← mul_assoc, mul_comm ((1 + ‖x‖) ^ σ) C_ind, mul_assoc,
      ← Real.rpow_add h1x, add_neg_cancel, Real.rpow_zero, mul_one] at h1
    exact h1
  let S : ℝ := ⨆ x : Space N, (1 + ‖x‖) ^ σ * V x
  have hV_le_S : ∀ y : Space N, V y ≤ S * decay σ y := by
    intro y
    have h1y : (0 : ℝ) < 1 + ‖y‖ := bracket_pos y
    have h1 : (1 + ‖y‖) ^ σ * V y ≤ S := le_ciSup hX_bdd y
    have h2 := mul_le_mul_of_nonneg_left h1 (decay_nonneg σ y)
    unfold decay at h2 ⊢
    rw [← mul_assoc, ← Real.rpow_add h1y, neg_add_cancel, Real.rpow_zero, one_mul,
      mul_comm] at h2
    exact h2
  have hS_nn : 0 ≤ S :=
    (mul_nonneg (Real.rpow_nonneg (bracket_pos (0 : Space N)).le σ) (hV_pos 0).le).trans
      (le_ciSup hX_bdd 0)
  -- Pointwise tail bound on ρ for ‖y‖ ≥ R
  have hmass_le : massL2 u ≤ C_mom := (hmom α q hα1 hα2 hq u hu).2.1
  have hρ_tail : ∀ y : Space N, R ≤ ‖y‖ →
      ρ y ≤ (1 / (2 * C_σ)) * S * (‖y‖ ^ (-α) * decay σ y) := by
    intro y hyR
    have hy_ge1 : 1 ≤ ‖y‖ := hR_ge1.trans hyR
    have hy_pos : 0 < ‖y‖ := by linarith
    have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
    have hsq := radial_invG_decay hN1 hp_hi hu w hy_ne
    have hsq' : (invG p q (V y)) ^ (2 : ℕ) ≤
        (C_mom / (lebesgue N).real (Metric.ball (0 : Space N) 1)) * ‖y‖ ^ (-(N : ℝ)) :=
      hsq.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hmass_le (unitBall_vol_pos N).le) (Real.rpow_nonneg hy_pos.le _))
    have hinv_pos : 0 < invG p q (V y) := (hu_pos_bd y).1
    have hpow := Real.rpow_le_rpow (sq_nonneg _) hsq' (sub_pos.mpr hp1).le
    rw [← Real.rpow_natCast (invG p q (V y)) 2, ← Real.rpow_mul hinv_pos.le,
      show (2 : ℕ) * (p - 1) = 2 * p - 2 by norm_num; ring,
      Real.mul_rpow (div_nonneg hC_mom.le (unitBall_vol_pos N).le) (Real.rpow_nonneg hy_pos.le _),
      ← Real.rpow_mul hy_pos.le] at hpow
    -- ρ y = s^p = s^(2p-2) * s^(2-p) ≤ s^(2p-2) * V y
    have hV_ge_sa : (invG p q (V y)) ^ (2 - p) ≤ V y := by
      have heq := fwd_invG hp_hi hadm.q_gt_p (hV_pos y).le
      unfold fwd at heq
      linarith [Real.rpow_nonneg hinv_pos.le (q - p)]
    have hρ_le_W : ρ y ≤ (invG p q (V y)) ^ (2 * p - 2) * V y := by
      have hsp : ρ y = (invG p q (V y)) ^ (2 * p - 2) * (invG p q (V y)) ^ (2 - p) := by
        unfold ρ reactF
        rw [← Real.rpow_add hinv_pos]; congr 1; ring
      rw [hsp]
      exact mul_le_mul_of_nonneg_left hV_ge_sa (Real.rpow_nonneg hinv_pos.le _)
    have hnorm_split : ‖y‖ ^ (-(N : ℝ) * (p - 1)) ≤ R ^ (-((N : ℝ) * (p - 1) - 2)) * ‖y‖ ^ (-α) := by
      have heq : ‖y‖ ^ (-(N : ℝ) * (p - 1)) = ‖y‖ ^ (-((N : ℝ) * (p - 1) - α)) * ‖y‖ ^ (-α) := by
        rw [← Real.rpow_add hy_pos]; congr 1; ring
      rw [heq]
      have h1 : ‖y‖ ^ (-((N : ℝ) * (p - 1) - α)) ≤ ‖y‖ ^ (-((N : ℝ) * (p - 1) - 2)) :=
        Real.rpow_le_rpow_of_exponent_le hy_ge1 (by linarith)
      have h2 : ‖y‖ ^ (-((N : ℝ) * (p - 1) - 2)) ≤ R ^ (-((N : ℝ) * (p - 1) - 2)) :=
        Real.rpow_le_rpow_of_nonpos hR_pos hyR (by linarith)
      exact mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg hy_pos.le _)
    have hcoeff : C_rad * R ^ (-((N : ℝ) * (p - 1) - 2)) ≤ 1 / (2 * C_σ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [hR_small]
    calc
      ρ y ≤ (C_rad * ‖y‖ ^ (-(N : ℝ) * (p - 1))) * (S * decay σ y) :=
            hρ_le_W.trans (mul_le_mul hpow (hV_le_S y) (hV_pos y).le (by positivity))
      _ ≤ (C_rad * (R ^ (-((N : ℝ) * (p - 1) - 2)) * ‖y‖ ^ (-α))) * (S * decay σ y) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_split hC_rad_pos.le)
              (mul_nonneg hS_nn (decay_nonneg σ y))
      _ = (C_rad * R ^ (-((N : ℝ) * (p - 1) - 2))) * S * (‖y‖ ^ (-α) * decay σ y) := by ring
      _ ≤ (1 / (2 * C_σ)) * S * (‖y‖ ^ (-α) * decay σ y) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hS_nn)
              (mul_nonneg (Real.rpow_nonneg hy_pos.le _) (decay_nonneg σ y))
  -- Split V x into core (‖y‖ < R) and tail (‖y‖ ≥ R)
  have hX_pt : ∀ x : Space N, (1 + ‖x‖) ^ σ * V x ≤ C_core + (1 / 2) * S := by
    intro x
    have hV_split : V x ≤ (C_core + (1 / 2) * S) * decay σ x := by
      dsimp only [V]
      rw [hVprops.2.2.2.2.2.2 x]
      unfold TfcTf000.SmallSetInteraction.densityPotential
      have hrow_int : Integrable (fun y : Space N => rieszKernel N α (x - y) * ρ y) (lebesgue N) := by
        have h1 := hu.isSolution.potential_row_integrable hadm x
        refine h1.congr ?_
        filter_upwards [hVprops.2.2.2.2.2.1] with y hy
        change rieszKernel N α (x - y) * absPow p u y = rieszKernel N α (x - y) * ρ y
        rw [hy]
      let B_R : Set (Space N) := Metric.ball (0 : Space N) R
      have hBR_meas : MeasurableSet B_R := Metric.isOpen_ball.measurableSet
      rw [← integral_add_compl hBR_meas hrow_int]
      -- Core bound via riesz_three_region_bound
      let f_core : Space N → ℝ := B_R.indicator ρ
      have hf_core_meas : AEStronglyMeasurable f_core (lebesgue N) :=
        ((reactF_continuous hp0 hp_hi hadm.q_gt_p).comp hVprops.1).aestronglyMeasurable.indicator hBR_meas
      have hf_core_bd : ∀ y : Space N, |f_core y| ≤ (M_V * (1 + R) ^ ((N : ℝ) + 1)) * decay ((N : ℝ) + 1) y := by
        intro y
        by_cases hy : y ∈ B_R
        · have hyR : ‖y‖ < R := by simpa [B_R, Metric.mem_ball, dist_zero_right] using hy
          simp only [f_core, indicator_of_mem hy, abs_of_nonneg (hρ_pos_bd y).1.le]
          have hρV : ρ y ≤ M_V := (reactF_le_self hp1.le hp_hi hq (hV_pos y).le).trans (hV_le_M y)
          have hdec : (1 + R) ^ (-((N : ℝ) + 1)) ≤ decay ((N : ℝ) + 1) y :=
            Real.rpow_le_rpow_of_nonpos (bracket_pos y) (by linarith)
              (neg_nonpos.mpr (by positivity))
          have h1le : 1 ≤ (1 + R) ^ ((N : ℝ) + 1) * decay ((N : ℝ) + 1) y := by
            have hmul := mul_le_mul_of_nonneg_left hdec
              (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + R) ((N : ℝ) + 1))
            rwa [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + R), add_neg_cancel, Real.rpow_zero] at hmul
          calc
            ρ y ≤ M_V * 1 := by linarith
            _ ≤ M_V * ((1 + R) ^ ((N : ℝ) + 1) * decay ((N : ℝ) + 1) y) :=
                  mul_le_mul_of_nonneg_left h1le hM_V.le
            _ = (M_V * (1 + R) ^ ((N : ℝ) + 1)) * decay ((N : ℝ) + 1) y := by ring
        · simp only [f_core, indicator_of_notMem hy, abs_zero]
          exact mul_nonneg (by positivity) (decay_nonneg _ y)
      have hcore_est := (h3reg α hα1 hα2 (M_V * (1 + R) ^ ((N : ℝ) + 1)) (by positivity)
        f_core hf_core_meas hf_core_bd x).2
      have hCore_eq : (∫ y in B_R, rieszKernel N α (x - y) * ρ y ∂lebesgue N) =
          TfcTf000.SmallSetInteraction.densityPotential N α f_core x := by
        unfold TfcTf000.SmallSetInteraction.densityPotential
        rw [← integral_indicator hBR_meas]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ B_R <;> simp [f_core, hy]
      have hCore : (∫ y in B_R, rieszKernel N α (x - y) * ρ y ∂lebesgue N) ≤ C_core * decay σ x := by
        rw [hCore_eq]
        exact (le_abs_self _).trans
          (hcore_est.trans (mul_le_mul_of_nonneg_left (decay_antitone_exp hσm.le x) hC_core_pos.le))
      -- Tail bound via riesz_weighted_estimate
      obtain ⟨hwt_int, hwt_bd⟩ := hwt α hα1 hα2 x
      let g : Space N → ℝ := (Metric.ball (0 : Space N) 1)ᶜ.indicator fun y => ‖y‖ ^ (-α) * decay σ y
      have hTail : (∫ y in B_Rᶜ, rieszKernel N α (x - y) * ρ y ∂lebesgue N) ≤
          (1 / 2) * S * decay σ x := by
        have h1 : (∫ y in B_Rᶜ, rieszKernel N α (x - y) * ρ y ∂lebesgue N) ≤
            ∫ y in B_Rᶜ, ((1 / (2 * C_σ)) * S) * (rieszKernel N α (x - y) * g y) ∂lebesgue N := by
          refine setIntegral_mono_on hrow_int.integrableOn
            (hwt_int.const_mul ((1 / (2 * C_σ)) * S)).integrableOn hBR_meas.compl fun y hy => ?_
          have hyR : R ≤ ‖y‖ := by
            simpa [B_R, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hy
          have hy1 : y ∈ (Metric.ball (0 : Space N) 1)ᶜ := by
            simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hR_ge1.trans hyR
          simp only [g, indicator_of_mem hy1]
          calc
            rieszKernel N α (x - y) * ρ y
                ≤ rieszKernel N α (x - y) * ((1 / (2 * C_σ)) * S * (‖y‖ ^ (-α) * decay σ y)) :=
                  mul_le_mul_of_nonneg_left (hρ_tail y hyR) (rieszKernel_nonneg hα_pos hα_ltN _)
            _ = ((1 / (2 * C_σ)) * S) * (rieszKernel N α (x - y) * (‖y‖ ^ (-α) * decay σ y)) := by ring
        have h2 : (∫ y in B_Rᶜ, ((1 / (2 * C_σ)) * S) * (rieszKernel N α (x - y) * g y) ∂lebesgue N) ≤
            ∫ y : Space N, ((1 / (2 * C_σ)) * S) * (rieszKernel N α (x - y) * g y) ∂lebesgue N :=
          setIntegral_le_integral (hwt_int.const_mul _)
            (Eventually.of_forall fun y => mul_nonneg (by positivity)
              (mul_nonneg (rieszKernel_nonneg hα_pos hα_ltN _)
                (indicator_nonneg (fun z _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _)
                  (decay_nonneg σ z)) y)))
        calc
          (∫ y in B_Rᶜ, rieszKernel N α (x - y) * ρ y ∂lebesgue N)
              ≤ ((1 / (2 * C_σ)) * S) * (∫ y : Space N, rieszKernel N α (x - y) * g y ∂lebesgue N) := by
                rw [← integral_const_mul]; exact h1.trans h2
          _ ≤ ((1 / (2 * C_σ)) * S) * (C_σ * decay σ x) :=
                mul_le_mul_of_nonneg_left hwt_bd (by positivity)
          _ = (1 / 2) * S * decay σ x := by field_simp [hC_σ.ne']
      calc
        (∫ y in B_R, rieszKernel N α (x - y) * ρ y ∂lebesgue N) +
            (∫ y in B_Rᶜ, rieszKernel N α (x - y) * ρ y ∂lebesgue N)
            ≤ C_core * decay σ x + (1 / 2) * S * decay σ x := by exact add_le_add hCore hTail
        _ = (C_core + (1 / 2) * S) * decay σ x := by ring
    have h1x : (0 : ℝ) < 1 + ‖x‖ := bracket_pos x
    have hmul := mul_le_mul_of_nonneg_left hV_split (Real.rpow_nonneg h1x.le σ)
    unfold decay at hmul
    rw [← mul_assoc, mul_comm ((1 + ‖x‖) ^ σ) (C_core + (1 / 2) * S), mul_assoc,
      ← Real.rpow_add h1x, add_neg_cancel, Real.rpow_zero, mul_one] at hmul
    exact hmul
  have hS_le : S ≤ C_V := by
    have h1 : S ≤ C_core + (1 / 2) * S := ciSup_le hX_pt
    dsimp only [C_V]
    linarith
  have hV_env : ∀ x : Space N, V x ≤ C_V * decay σ x := fun x =>
    (hV_le_S x).trans (mul_le_mul_of_nonneg_right hS_le (decay_nonneg σ x))
  have hρ_env : ∀ x : Space N, ρ x ≤ C_ρ * decay (σ * (p / (2 - p))) x := by
    intro x
    have h1 := (reactF_le_rpow hp0 hp_hi hadm.q_gt_p (hV_pos x).le).trans
      (Real.rpow_le_rpow (hV_pos x).le (hV_env x) (by positivity))
    rw [Real.mul_rpow hC_V_pos.le (decay_nonneg σ x)] at h1
    have h2 : (decay σ x) ^ (p / (2 - p)) = decay (σ * (p / (2 - p))) x := by
      unfold decay
      rw [← Real.rpow_mul (show (0 : ℝ) ≤ 1 + ‖x‖ from (bracket_pos x).le)]
      congr 1; ring
    rwa [h2] at h1
  have hu_env : ∀ x : Space N, (invG p q (V x)) ^ (2 : ℕ) ≤ C_u * decay (2 * σ / (2 - p)) x := by
    intro x
    have h1 := pow_le_pow_left₀ (invG_nonneg hp_hi hadm.q_gt_p (V x))
      ((invG_le_rpow hp_hi hadm.q_gt_p (hV_pos x).le).trans
        (Real.rpow_le_rpow (hV_pos x).le (hV_env x) (by positivity))) 2
    rw [Real.mul_rpow hC_V_pos.le (decay_nonneg σ x), mul_pow,
      ← Real.rpow_natCast (C_V ^ (1 / (2 - p))) 2, ← Real.rpow_mul hC_V_pos.le,
      ← Real.rpow_natCast ((decay σ x) ^ (1 / (2 - p))) 2, ← Real.rpow_mul (decay_nonneg σ x)] at h1
    have hexp1 : 1 / (2 - p) * (2 : ℕ) = 2 / (2 - p) := by norm_num; ring
    rw [hexp1] at h1
    have h2 : (decay σ x) ^ (2 / (2 - p)) = decay (2 * σ / (2 - p)) x := by
      unfold decay
      rw [← Real.rpow_mul (show (0 : ℝ) ≤ 1 + ‖x‖ from (bracket_pos x).le)]
      congr 1; ring
    rwa [h2] at h1
  exact ⟨hVprops.1, hVprops.2.1, fun x => ⟨hV_pos x, hV_le_M x⟩, hu_pos_bd, hρ_pos_bd,
    hVprops.2.2.2.2.1, hVprops.2.2.2.2.2.1, hVprops.2.2.2.2.2.2, hV_env, hρ_env, hu_env⟩

end TF026

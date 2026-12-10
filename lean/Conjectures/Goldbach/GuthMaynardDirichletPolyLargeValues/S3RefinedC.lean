import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.S3RefinedB

namespace GMProof
noncomputable section
open Complex MeasureTheory Finset Filter Topology Metric
open scoped BigOperators FourierTransform


set_option maxHeartbeats 600000 in
lemma s3_dyadic_piece_bound {N R M₁ M₂ : ℕ} {η C_aff C_l2 C_l4 : ℝ}
    {t : Fin R → ℝ}
    (hN : 10000 ≤ N) (hR : 1 ≤ R) (hη : 0 < η) (hη_le : η ≤ 1 / 100)
    (hM₁_ge : 1 ≤ M₁) (hM₂_ge : 1 ≤ M₂) (hM12 : M₁ ≤ 2 * M₂)
    (hI : InIcc ((N : ℝ) ^ ((6 : ℝ) / 5)) t)
    (hS : IsSep (((N : ℝ) ^ ((6 : ℝ) / 5)) ^ η) t)
    (hM₂_le : M₂ ≤ Nat.ceil (((N : ℝ) ^ ((6 : ℝ) / 5)) ^ (1 + η) / (N : ℝ)) + 2)
    (hCaff_pos : 0 < C_aff) (hCl2_pos : 0 < C_l2) (hCl4_pos : 0 < C_l4)
    (haff : ∀ (T : ℝ) (M M1 M2 M3 : ℕ) (f : ℝ → ℝ),
      2 ≤ T → 1 ≤ M → 1 ≤ M1 → M1 ≤ M → 1 ≤ M2 → M2 ≤ M → 1 ≤ M3 → M3 ≤ M →
      GoodAffineFn T s3_K_fn f →
      gmAffineEnergy M1 M2 M3 f ≤
        C_aff * T ^ η * ((M : ℝ) ^ 6 * (∫ u : ℝ, f u) ^ 2 + (M : ℝ) ^ 4 * ∫ u : ℝ, f u ^ 2))
    (hl2 : ∫ v in Set.Icc (1 / 10 : ℝ) 10, ‖gmR t v‖ ^ 2 ≤ C_l2 * (R : ℝ))
    (hl4 : ∫ v in Set.Icc (1 / 10 : ℝ) 10, ‖gmR t v‖ ^ 4 ≤
      C_l4 * ((N : ℝ) ^ ((6 : ℝ) / 5)) ^ η * gmEnergy t) :
    let T : ℝ := (N : ℝ) ^ ((6 : ℝ) / 5)
    let B : ℝ := (N : ℝ) * (M₂ : ℝ) / (5 * T ^ η)
    let D₁ : Finset ℤ := (Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁ : ℤ)).filter
      (fun m₁ => (M₁ : ℤ) ≤ |m₁| ∧ |m₁| ≤ (2 * M₁ : ℤ))
    let D₂ : Finset ℤ := (Finset.Icc (-(2 * M₂ : ℤ)) (2 * M₂ : ℤ)).filter
      (fun m₂ => (M₂ : ℤ) ≤ |m₂| ∧ |m₂| ≤ (2 * M₂ : ℤ))
    let D₃ : Finset ℤ := (Finset.Icc (-(20 * M₂ : ℤ)) (20 * M₂ : ℤ)).filter
      (fun m₃ => (M₂ : ℤ) ≤ |m₃| ∧ |m₃| ≤ (20 * M₂ : ℤ))
    ((N : ℝ) ^ 3 / B) *
      Finset.sum (D₁ ×ˢ D₂ ×ˢ D₃) (fun m =>
        ∫ v₁ in Set.Icc (1 / 5 : ℝ) 5,
          ‖gmR t v₁‖ *
            Real.sqrt (s3_f B t (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ) * v₁))) *
            Real.sqrt (s3_f B t (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ))))) ≤
      (40000000 : ℝ) * Real.sqrt C_l2 * Real.sqrt C_aff * (4 * C_l2 + 4 * Real.sqrt C_l4) *
        T ^ (4 * η) *
        (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) +
          T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) := by
  intro T B D₁ D₂ D₃
  have hN_ge : (10000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hT_ge2 : (2 : ℝ) ≤ T := by
    calc (2 : ℝ) ≤ (N : ℝ) := by linarith
      _ = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (N : ℝ) ^ ((6 : ℝ) / 5) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hT_pos : 0 < T := by linarith
  have hT_ge1 : (1 : ℝ) ≤ T := by linarith
  have hTη_ge1 : (1 : ℝ) ≤ T ^ η := Real.one_le_rpow hT_ge1 hη.le
  have hTη_pos : 0 < T ^ η := by linarith
  have hM₂_pos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM₂_ge1 : (1 : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM₂_ge
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hTη_div_N := s3_Tη_div_N_le hN hη hη_le
  have hB_ge20 : 20 ≤ B := by
    dsimp only [B]
    have h2 : 100 * T ^ η ≤ (N : ℝ) := by
      have := (div_le_iff₀ hN_pos).mp hTη_div_N; linarith
    have h3 : 20 * (5 * T ^ η) ≤ (N : ℝ) * (M₂ : ℝ) := by nlinarith
    exact (le_div_iff₀ (by positivity)).mpr h3
  have hNM2_le : (N : ℝ) * (M₂ : ℝ) ≤ 4 * T ^ (1 + η) := by
    have hN_le_T : (N : ℝ) ≤ T := by
      calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (N : ℝ) ^ ((6 : ℝ) / 5) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hT_le_T1η : T ≤ T ^ (1 + η) := by
      calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
        _ ≤ T ^ (1 + η) := Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith)
    have hM2r : (M₂ : ℝ) ≤ (Nat.ceil (T ^ (1 + η) / (N : ℝ)) : ℝ) + 2 := by
      exact_mod_cast hM₂_le
    have hceil : (Nat.ceil (T ^ (1 + η) / (N : ℝ)) : ℝ) ≤ T ^ (1 + η) / (N : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hM2_le2 : (M₂ : ℝ) ≤ T ^ (1 + η) / (N : ℝ) + 3 := by linarith
    calc
      (N : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) * (T ^ (1 + η) / (N : ℝ) + 3) :=
            mul_le_mul_of_nonneg_left hM2_le2 hN_pos.le
      _ = T ^ (1 + η) + 3 * (N : ℝ) := by field_simp [hN_pos.ne']
      _ ≤ 4 * T ^ (1 + η) := by linarith
  have hB_le_T : B ≤ T := by
    dsimp only [B]
    have hT1η : T ^ (1 + η) = T * T ^ η := by
      rw [Real.rpow_add hT_pos, Real.rpow_one]
    rw [hT1η] at hNM2_le
    have h45 : 4 * (T * T ^ η) ≤ T * (5 * T ^ η) := by
      have : 0 ≤ T * T ^ η := by positivity
      linarith
    exact (div_le_iff₀ (by positivity)).mpr (hNM2_le.trans h45)
  have hgood : GoodAffineFn T s3_K_fn (s3_f B t) := s3_f_good hT_ge2 hB_ge20 hB_le_T hI
  set f : ℝ → ℝ := s3_f B t
  have hf_cont : Continuous f := (s3_f_contDiff hB_pos t).continuous
  have hf_supp : HasCompactSupport f := s3_f_supp t
  have hf_nn : ∀ u, 0 ≤ f u := s3_f_nonneg hB_pos t
  let P : Finset (ℤ × ℤ × ℤ) := D₁ ×ˢ D₂ ×ˢ D₃
  -- Continuity on [1/5, 5] for each summand
  have hterm_cont : ∀ m ∈ P, ContinuousOn (fun v₁ : ℝ =>
      ‖gmR t v₁‖ *
        Real.sqrt (f (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ) * v₁))) *
        Real.sqrt (f (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ)))))
      (Set.Icc (1 / 5 : ℝ) 5) := by
    intro m hm
    simp only [P, D₂, Finset.mem_product, Finset.mem_filter] at hm
    have hm2_ne : (m.2.1 : ℝ) ≠ 0 := by
      have : (M₂ : ℤ) ≤ |m.2.1| := hm.2.1.2.1
      have : m.2.1 ≠ 0 := by intro h0; rw [h0, abs_zero] at this; omega
      exact Int.cast_ne_zero.mpr this
    have hR_cont : ContinuousOn (fun v₁ => ‖gmR t v₁‖) (Set.Icc (1 / 5 : ℝ) 5) := by
      have h1 := continuous_norm.comp (s3_gmR_continuousOn_pos t (by norm_num : (0 : ℝ) < 1 / 10))
      refine h1.continuousOn.congr (fun v₁ hv₁ => ?_)
      dsimp only [Function.comp_def]; rw [max_eq_left (by linarith [hv₁.1])]
    have hc1 : ContinuousOn (fun v₁ : ℝ => ((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ) * v₁))
        (Set.Icc (1 / 5 : ℝ) 5) :=
      ((continuousOn_const.mul continuousOn_id).add continuousOn_const).div
        (continuousOn_const.mul continuousOn_id)
        (fun v₁ hv₁ => mul_ne_zero (neg_ne_zero.mpr hm2_ne) (by linarith [hv₁.1]))
    have hc2 : ContinuousOn (fun v₁ : ℝ => ((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ)))
        (Set.Icc (1 / 5 : ℝ) 5) :=
      ((continuousOn_const.mul continuousOn_id).add continuousOn_const).div_const _
    exact (hR_cont.mul ((Real.continuous_sqrt.comp hf_cont).comp_continuousOn hc1)).mul
      ((Real.continuous_sqrt.comp hf_cont).comp_continuousOn hc2)
  -- Pull sum inside integral over v₁
  let G_v1 : ℝ → ℝ := fun v₁ =>
    Finset.sum P (fun m =>
      Real.sqrt (f (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ) * v₁))) *
      Real.sqrt (f (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ)))))
  have hsum_eq_int :
      Finset.sum P (fun m =>
        ∫ v₁ in Set.Icc (1 / 5 : ℝ) 5,
          ‖gmR t v₁‖ *
            Real.sqrt (f (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ) * v₁))) *
            Real.sqrt (f (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ))))) =
      ∫ v₁ in Set.Icc (1 / 5 : ℝ) 5, ‖gmR t v₁‖ * G_v1 v₁ := by
    rw [← MeasureTheory.integral_finsetSum P (fun m hm => (hterm_cont m hm).integrableOn_Icc)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun v₁ _ => ?_)
    dsimp only [G_v1]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => by ring)
  -- Continuity of G_v1, A_v1, B_v1 on [1/5, 5]
  let A_v1 : ℝ → ℝ := fun v₁ =>
    Finset.sum P (fun m => f (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ) * v₁)))
  let B_v1 : ℝ → ℝ := fun v₁ =>
    Finset.sum P (fun m => f (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ))))
  have hG_cont : ContinuousOn G_v1 (Set.Icc (1 / 5 : ℝ) 5) := by
    refine continuousOn_finsetSum P (fun m hm => ?_)
    simp only [P, D₂, Finset.mem_product, Finset.mem_filter] at hm
    have hm2_ne : (m.2.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by
      intro h0; have := hm.2.1.2.1; rw [h0, abs_zero] at this; omega)
    have hc1 : ContinuousOn (fun v₁ : ℝ => ((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ) * v₁))
        (Set.Icc (1 / 5 : ℝ) 5) :=
      ((continuousOn_const.mul continuousOn_id).add continuousOn_const).div
        (continuousOn_const.mul continuousOn_id)
        (fun v₁ hv₁ => mul_ne_zero (neg_ne_zero.mpr hm2_ne) (by linarith [hv₁.1]))
    have hc2 : ContinuousOn (fun v₁ : ℝ => ((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ)))
        (Set.Icc (1 / 5 : ℝ) 5) :=
      ((continuousOn_const.mul continuousOn_id).add continuousOn_const).div_const _
    exact ((Real.continuous_sqrt.comp hf_cont).comp_continuousOn hc1).mul
      ((Real.continuous_sqrt.comp hf_cont).comp_continuousOn hc2)
  have hA_cont : ContinuousOn A_v1 (Set.Icc (1 / 5 : ℝ) 5) := by
    refine continuousOn_finsetSum P (fun m hm => ?_)
    simp only [P, D₂, Finset.mem_product, Finset.mem_filter] at hm
    have hm2_ne : (m.2.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by
      intro h0; have := hm.2.1.2.1; rw [h0, abs_zero] at this; omega)
    have hc1 : ContinuousOn (fun v₁ : ℝ => ((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ) * v₁))
        (Set.Icc (1 / 5 : ℝ) 5) :=
      ((continuousOn_const.mul continuousOn_id).add continuousOn_const).div
        (continuousOn_const.mul continuousOn_id)
        (fun v₁ hv₁ => mul_ne_zero (neg_ne_zero.mpr hm2_ne) (by linarith [hv₁.1]))
    exact hf_cont.comp_continuousOn hc1
  have hB_cont : ContinuousOn B_v1 (Set.Icc (1 / 5 : ℝ) 5) := by
    refine continuousOn_finsetSum P (fun m _ => ?_)
    have hc2 : ContinuousOn (fun v₁ : ℝ => ((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ)))
        (Set.Icc (1 / 5 : ℝ) 5) :=
      ((continuousOn_const.mul continuousOn_id).add continuousOn_const).div_const _
    exact hf_cont.comp_continuousOn hc2
  have hR_cont : ContinuousOn (fun v₁ => ‖gmR t v₁‖) (Set.Icc (1 / 5 : ℝ) 5) := by
    have h1 := continuous_norm.comp (s3_gmR_continuousOn_pos t (by norm_num : (0 : ℝ) < 1 / 10))
    refine h1.continuousOn.congr (fun v₁ hv₁ => ?_)
    dsimp only [Function.comp_def]; rw [max_eq_left (by linarith [hv₁.1])]
  -- Define S31, S32, S33, S34
  set S31 : ℝ := ∫ v₁ in Set.Icc (1 / 5 : ℝ) 5, ‖gmR t v₁‖ ^ 2
  set S32 : ℝ := ∫ v₁ in Set.Icc (1 / 5 : ℝ) 5, G_v1 v₁ ^ 2
  set S33 : ℝ := ∫ v₁ in Set.Icc (1 / 5 : ℝ) 5, A_v1 v₁ ^ 2
  set S34 : ℝ := ∫ v₁ in Set.Icc (1 / 5 : ℝ) 5, B_v1 v₁ ^ 2
  have hS31_nn : 0 ≤ S31 := MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  have hS32_nn : 0 ≤ S32 := MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  have hS33_nn : 0 ≤ S33 := MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  have hS34_nn : 0 ≤ S34 := MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  -- Step 1: Cauchy-Schwarz in v₁: (∫ ‖R‖ * G)^2 ≤ S31 * S32
  have hcs1 : (∫ v₁ in Set.Icc (1 / 5 : ℝ) 5, ‖gmR t v₁‖ * G_v1 v₁) ^ 2 ≤ S31 * S32 :=
    s3_integral_cauchy_schwarz (μ := volume.restrict (Set.Icc (1 / 5 : ℝ) 5))
      (hR_cont.pow 2).integrableOn_Icc (hG_cont.pow 2).integrableOn_Icc
      (hR_cont.mul hG_cont).integrableOn_Icc
  -- Step 2: Pointwise discrete CS: G_v1 v₁ ^ 2 ≤ A_v1 v₁ * B_v1 v₁, then integral CS: S32^2 ≤ S33 * S34
  have hG_sq_le : ∀ v₁ : ℝ, G_v1 v₁ ^ 2 ≤ A_v1 v₁ * B_v1 v₁ := by
    intro v₁
    have hcs_fin := Finset.sum_mul_sq_le_sq_mul_sq P
      (fun m => Real.sqrt (f (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ) * v₁))))
      (fun m => Real.sqrt (f (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ)))))
    have hsqA : Finset.sum P (fun m =>
        (Real.sqrt (f (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ) * v₁)))) ^ 2) = A_v1 v₁ :=
      Finset.sum_congr rfl (fun m _ => Real.sq_sqrt (hf_nn _))
    have hsqB : Finset.sum P (fun m =>
        (Real.sqrt (f (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ))))) ^ 2) = B_v1 v₁ :=
      Finset.sum_congr rfl (fun m _ => Real.sq_sqrt (hf_nn _))
    rw [hsqA, hsqB] at hcs_fin
    exact hcs_fin
  have hS32_le_AB : S32 ≤ ∫ v₁ in Set.Icc (1 / 5 : ℝ) 5, A_v1 v₁ * B_v1 v₁ :=
    MeasureTheory.setIntegral_mono_on (hG_cont.pow 2).integrableOn_Icc
      (hA_cont.mul hB_cont).integrableOn_Icc measurableSet_Icc (fun v₁ _ => hG_sq_le v₁)
  have hcs2 : (∫ v₁ in Set.Icc (1 / 5 : ℝ) 5, A_v1 v₁ * B_v1 v₁) ^ 2 ≤ S33 * S34 :=
    s3_integral_cauchy_schwarz (μ := volume.restrict (Set.Icc (1 / 5 : ℝ) 5))
      (hA_cont.pow 2).integrableOn_Icc (hB_cont.pow 2).integrableOn_Icc
      (hA_cont.mul hB_cont).integrableOn_Icc
  have hS32_sq : S32 ^ 2 ≤ S33 * S34 := by
    have h1 : S32 ^ 2 ≤ (∫ v₁ in Set.Icc (1 / 5 : ℝ) 5, A_v1 v₁ * B_v1 v₁) ^ 2 :=
      pow_le_pow_left₀ hS32_nn hS32_le_AB 2
    exact h1.trans hcs2
  -- Bound S31 ≤ C_l2 * R
  have hS31_le : S31 ≤ C_l2 * (R : ℝ) := by
    have hsub : Set.Icc (1 / 5 : ℝ) 5 ⊆ Set.Icc (1 / 10 : ℝ) 10 :=
      Set.Icc_subset_Icc (by norm_num) (by norm_num)
    have hR2_int : IntegrableOn (fun v₁ => ‖gmR t v₁‖ ^ 2) (Set.Icc (1 / 10 : ℝ) 10) volume := by
      have h1 := (continuous_norm.comp (s3_gmR_continuousOn_pos t (by norm_num : (0 : ℝ) < 1 / 20))).pow 2
      have h2 : ContinuousOn (fun v₁ => ‖gmR t v₁‖ ^ 2) (Set.Icc (1 / 10 : ℝ) 10) :=
        h1.continuousOn.congr (fun v₁ hv₁ => by
          dsimp only [Function.comp_def, Pi.pow_apply]; rw [max_eq_left (by linarith [hv₁.1])])
      exact h2.integrableOn_Icc
    have hmono : S31 ≤ ∫ v₁ in Set.Icc (1 / 10 : ℝ) 10, ‖gmR t v₁‖ ^ 2 :=
      MeasureTheory.setIntegral_mono_set hR2_int
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (MeasureTheory.ae_of_all _ hsub)
    exact hmono.trans hl2
  -- Common bound X for every gmAffineEnergy M₁' M₂ M₂ f with 1 ≤ M₁' ≤ 10 * M₂
  set X : ℝ := C_aff * T ^ (2 * η) *
    ((10 * (M₂ : ℝ)) ^ 6 * (4 * C_l2 * (R : ℝ)) ^ 2 +
      (10 * (M₂ : ℝ)) ^ 4 * (16 * C_l4 * gmEnergy t))
  have hX_nn : 0 ≤ X := by have := gmEnergy_nonneg t; positivity
  have hE_bound : ∀ M₁' : ℕ, 1 ≤ M₁' → M₁' ≤ 10 * M₂ →
      gmAffineEnergy M₁' M₂ M₂ f ≤ X := by
    intro M₁' h1 hle
    have haff1 := haff T (10 * M₂) M₁' M₂ M₂ f hT_ge2 (by omega) h1 hle hM₂_ge (by omega)
      hM₂_ge (by omega) hgood
    have hL1 : ∫ u : ℝ, f u ≤ 4 * C_l2 * (R : ℝ) := by
      calc ∫ u : ℝ, f u ≤ 4 * ∫ u' in Set.Icc (1 / 10 : ℝ) 10, ‖gmR t u'‖ ^ 2 := s3_f_L1_le hB_pos t
        _ ≤ 4 * (C_l2 * (R : ℝ)) := mul_le_mul_of_nonneg_left hl2 (by norm_num)
        _ = 4 * C_l2 * (R : ℝ) := by ring
    have hL2 : ∫ u : ℝ, f u ^ 2 ≤ 16 * C_l4 * T ^ η * gmEnergy t := by
      calc ∫ u : ℝ, f u ^ 2 ≤ 16 * ∫ u' in Set.Icc (1 / 10 : ℝ) 10, ‖gmR t u'‖ ^ 4 := s3_f_L2_le hB_pos t
        _ ≤ 16 * (C_l4 * T ^ η * gmEnergy t) := mul_le_mul_of_nonneg_left hl4 (by norm_num)
        _ = 16 * C_l4 * T ^ η * gmEnergy t := by ring
    have hL1_nn : 0 ≤ ∫ u : ℝ, f u := MeasureTheory.integral_nonneg hf_nn
    have hL1_sq : (∫ u : ℝ, f u) ^ 2 ≤ (4 * C_l2 * (R : ℝ)) ^ 2 := pow_le_pow_left₀ hL1_nn hL1 2
    have hcastM : ((10 * M₂ : ℕ) : ℝ) = 10 * (M₂ : ℝ) := by push_cast; ring
    have hT2η : T ^ η * T ^ η = T ^ (2 * η) := by
      rw [← Real.rpow_add hT_pos]; congr 1; ring
    have hE_nn : 0 ≤ gmEnergy t := gmEnergy_nonneg t
    calc
      gmAffineEnergy M₁' M₂ M₂ f
          ≤ C_aff * T ^ η * (((10 * M₂ : ℕ) : ℝ) ^ 6 * (∫ u : ℝ, f u) ^ 2 +
              ((10 * M₂ : ℕ) : ℝ) ^ 4 * ∫ u : ℝ, f u ^ 2) := haff1
      _ = C_aff * T ^ η * ((10 * (M₂ : ℝ)) ^ 6 * (∫ u : ℝ, f u) ^ 2 +
            (10 * (M₂ : ℝ)) ^ 4 * ∫ u : ℝ, f u ^ 2) := by rw [hcastM]
      _ ≤ C_aff * T ^ η * ((10 * (M₂ : ℝ)) ^ 6 * (4 * C_l2 * (R : ℝ)) ^ 2 +
            (10 * (M₂ : ℝ)) ^ 4 * (16 * C_l4 * T ^ η * gmEnergy t)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact add_le_add
              (mul_le_mul_of_nonneg_left hL1_sq (by positivity))
              (mul_le_mul_of_nonneg_left hL2 (by positivity))
      _ ≤ C_aff * T ^ η * (T ^ η * ((10 * (M₂ : ℝ)) ^ 6 * (4 * C_l2 * (R : ℝ)) ^ 2 +
            (10 * (M₂ : ℝ)) ^ 4 * (16 * C_l4 * gmEnergy t))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1 : (10 * (M₂ : ℝ)) ^ 6 * (4 * C_l2 * (R : ℝ)) ^ 2 ≤
                T ^ η * ((10 * (M₂ : ℝ)) ^ 6 * (4 * C_l2 * (R : ℝ)) ^ 2) := by
              have hfac : 0 ≤ (10 * (M₂ : ℝ)) ^ 6 * (4 * C_l2 * (R : ℝ)) ^ 2 := by positivity
              nlinarith
            have h2 : (10 * (M₂ : ℝ)) ^ 4 * (16 * C_l4 * T ^ η * gmEnergy t) =
                T ^ η * ((10 * (M₂ : ℝ)) ^ 4 * (16 * C_l4 * gmEnergy t)) := by ring
            linarith
      _ = X := by dsimp only [X]; rw [← hT2η]; ring
  -- Bound S34 ≤ 4 * X
  have hS34_le : S34 ≤ 4 * X := by
    have hB_le : ∀ v₁ : ℝ, B_v1 v₁ ≤ 2 * gmAffineSum M₁ M₂ M₂ f v₁ := by
      intro v₁
      rw [← s3_signed_affine_sum_eq M₁ M₂ M₂ hM₂_ge f v₁]
      dsimp only [B_v1, P]
      simp only [Finset.sum_product]
      refine Finset.sum_le_sum (fun m₁ _ => Finset.sum_le_sum (fun m₂ _ => ?_))
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m₃ hm₃ => (Finset.mem_filter.mp hm₃).1)
        (fun _ _ _ => hf_nn _)
    have hB_sq : ∀ v₁ : ℝ, B_v1 v₁ ^ 2 ≤ 4 * (gmAffineSum M₁ M₂ M₂ f v₁) ^ 2 := by
      intro v₁
      have hnn : 0 ≤ B_v1 v₁ := Finset.sum_nonneg (fun _ _ => hf_nn _)
      have hsq : B_v1 v₁ ^ 2 ≤ (2 * gmAffineSum M₁ M₂ M₂ f v₁) ^ 2 :=
        pow_le_pow_left₀ hnn (hB_le v₁) 2
      linarith
    have hint_aff := s3_gmAffineSum_integrable_sq M₁ M₂ M₂ hM₁_ge hM₂_ge hf_cont hf_supp
    calc
      S34 ≤ ∫ v₁ in Set.Icc (1 / 5 : ℝ) 5, 4 * (gmAffineSum M₁ M₂ M₂ f v₁) ^ 2 :=
            MeasureTheory.setIntegral_mono_on (hB_cont.pow 2).integrableOn_Icc
              (hint_aff.const_mul 4).integrableOn measurableSet_Icc (fun v₁ _ => hB_sq v₁)
      _ ≤ ∫ v₁ : ℝ, 4 * (gmAffineSum M₁ M₂ M₂ f v₁) ^ 2 :=
            MeasureTheory.setIntegral_le_integral (hint_aff.const_mul 4)
              (Filter.Eventually.of_forall fun _ => by positivity)
      _ = 4 * gmAffineEnergy M₁ M₂ M₂ f := by
            unfold gmAffineEnergy; exact MeasureTheory.integral_const_mul 4 _
      _ ≤ 4 * X := mul_le_mul_of_nonneg_left (hE_bound M₁ hM₁_ge (by omega)) (by norm_num)
  -- Bound S33 ≤ 2500 * X via u = 1/v₁ substitution and 5 dyadic pieces for |m₃| ∈ [M₂, 20 M₂]
  have hS33_le : S33 ≤ 2500 * X := by
    let H_u : ℝ → ℝ := fun u =>
      (Finset.sum P (fun m => f (((m.2.2 : ℝ) * u + (m.1 : ℝ)) / (-(m.2.1 : ℝ))))) ^ 2
    have hH_cont : Continuous H_u :=
      (continuous_finsetSum P (fun m _ =>
        hf_cont.comp (((continuous_const.mul continuous_id).add continuous_const).div_const _))).pow 2
    have hA_eq_H : ∀ v₁ ∈ Set.Icc (1 / 5 : ℝ) 5, A_v1 v₁ ^ 2 = H_u (1 / v₁) := by
      intro v₁ hv₁
      have hv₁_ne : v₁ ≠ 0 := by linarith [hv₁.1]
      dsimp only [A_v1, H_u]
      refine congrArg (· ^ 2) ?_
      refine Finset.sum_congr rfl (fun m _ => ?_)
      refine congrArg f ?_
      field_simp [hv₁_ne]
      ring
    have hS33_sub : S33 ≤ 25 * ∫ u in Set.Icc (1 / 5 : ℝ) 5, H_u u := by
      have heq : S33 = ∫ v₁ in Set.Icc (1 / 5 : ℝ) 5, H_u (1 / v₁) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Icc hA_eq_H
      rw [heq]
      exact s3_integral_inv_subst_le hH_cont.continuousOn (fun _ _ => sq_nonneg _)
    -- Cover D₃ = {M₂ ≤ |m₃| ≤ 20 M₂} by 5 dyadic intervals M₁' ∈ {M₂, 2 M₂, 4 M₂, 8 M₂, 10 M₂}
    let S5 : ℝ → ℝ := fun u =>
      gmAffineSum M₂ M₂ M₂ f u + gmAffineSum (2 * M₂) M₂ M₂ f u +
      gmAffineSum (4 * M₂) M₂ M₂ f u + gmAffineSum (8 * M₂) M₂ M₂ f u +
      gmAffineSum (10 * M₂) M₂ M₂ f u
    have hH_le_S5 : ∀ u : ℝ, H_u u ≤ 20 *
        ((gmAffineSum M₂ M₂ M₂ f u) ^ 2 + (gmAffineSum (2 * M₂) M₂ M₂ f u) ^ 2 +
         (gmAffineSum (4 * M₂) M₂ M₂ f u) ^ 2 + (gmAffineSum (8 * M₂) M₂ M₂ f u) ^ 2 +
         (gmAffineSum (10 * M₂) M₂ M₂ f u) ^ 2) := by
      intro u
      let inner_sum : ℝ := Finset.sum P (fun m => f (((m.2.2 : ℝ) * u + (m.1 : ℝ)) / (-(m.2.1 : ℝ))))
      have hinner_nn : 0 ≤ inner_sum := Finset.sum_nonneg (fun _ _ => hf_nn _)
      have hinner_le : inner_sum ≤ 2 * S5 u := by
        have hreord : inner_sum =
            Finset.sum D₃ (fun m₃ => Finset.sum D₂ (fun m₂ => Finset.sum D₁ (fun m₁ =>
              f (((m₃ : ℝ) * u + (m₁ : ℝ)) / (-(m₂ : ℝ)))))) := by
          dsimp only [inner_sum, P]
          simp only [Finset.sum_product]
          rw [Finset.sum_comm]
          have hstep : Finset.sum D₂ (fun m₂ => Finset.sum D₁ (fun m₁ => Finset.sum D₃ (fun m₃ =>
              f (((m₃ : ℝ) * u + (m₁ : ℝ)) / (-(m₂ : ℝ)))))) =
            Finset.sum D₂ (fun m₂ => Finset.sum D₃ (fun m₃ => Finset.sum D₁ (fun m₁ =>
              f (((m₃ : ℝ) * u + (m₁ : ℝ)) / (-(m₂ : ℝ)))))) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          rw [hstep, Finset.sum_comm]
        rw [hreord]
        let J : ℕ → Finset ℤ := fun k =>
          (Finset.Icc (-(2 * k : ℤ)) (2 * k : ℤ)).filter
            (fun m => (k : ℤ) ≤ |m| ∧ |m| ≤ (2 * k : ℤ))
        let inner3 : ℤ → ℝ := fun m₃ =>
          Finset.sum D₂ (fun m₂ => Finset.sum (Finset.Icc (-(20 * M₂ : ℤ)) (20 * M₂ : ℤ)) (fun m₁ =>
            f (((m₃ : ℝ) * u + (m₁ : ℝ)) / (-(m₂ : ℝ)))))
        have hinner3_nn : ∀ m₃ : ℤ, 0 ≤ inner3 m₃ := fun _ =>
          Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hf_nn _))
        have hD1_sub : D₁ ⊆ Finset.Icc (-(20 * M₂ : ℤ)) (20 * M₂ : ℤ) := by
          intro m₁ hm₁
          simp only [D₁, Finset.mem_filter, Finset.mem_Icc] at hm₁ ⊢
          omega
        have hle_inner3 : Finset.sum D₃ (fun m₃ => Finset.sum D₂ (fun m₂ => Finset.sum D₁ (fun m₁ =>
            f (((m₃ : ℝ) * u + (m₁ : ℝ)) / (-(m₂ : ℝ)))))) ≤ Finset.sum D₃ inner3 := by
          refine Finset.sum_le_sum (fun m₃ _ => Finset.sum_le_sum (fun m₂ _ => ?_))
          exact Finset.sum_le_sum_of_subset_of_nonneg hD1_sub (fun _ _ _ => hf_nn _)
        have hcover : ∀ m₃ ∈ D₃, inner3 m₃ ≤
            (if m₃ ∈ J M₂ then inner3 m₃ else 0) +
            (if m₃ ∈ J (2 * M₂) then inner3 m₃ else 0) +
            (if m₃ ∈ J (4 * M₂) then inner3 m₃ else 0) +
            (if m₃ ∈ J (8 * M₂) then inner3 m₃ else 0) +
            (if m₃ ∈ J (10 * M₂) then inner3 m₃ else 0) := by
          intro m₃ hm₃
          simp only [D₃, Finset.mem_filter, Finset.mem_Icc] at hm₃
          have hnn := hinner3_nn m₃
          have hmem : m₃ ∈ J M₂ ∨ m₃ ∈ J (2 * M₂) ∨ m₃ ∈ J (4 * M₂) ∨
              m₃ ∈ J (8 * M₂) ∨ m₃ ∈ J (10 * M₂) := by
            simp only [J, Finset.mem_filter, Finset.mem_Icc]
            have h1 : (M₂ : ℤ) ≤ |m₃| := hm₃.2.1
            have h2 : |m₃| ≤ (20 * M₂ : ℤ) := hm₃.2.2
            have habs_le : ∀ (B : ℤ), |m₃| ≤ B → -B ≤ m₃ ∧ m₃ ≤ B := fun _ h => abs_le.mp h
            by_cases c1 : |m₃| ≤ (2 * M₂ : ℤ)
            · left; exact ⟨habs_le _ (by omega), by omega, by omega⟩
            · by_cases c2 : |m₃| ≤ (4 * M₂ : ℤ)
              · right; left; exact ⟨habs_le _ (by omega), by omega, by omega⟩
              · by_cases c3 : |m₃| ≤ (8 * M₂ : ℤ)
                · right; right; left; exact ⟨habs_le _ (by omega), by omega, by omega⟩
                · by_cases c4 : |m₃| ≤ (16 * M₂ : ℤ)
                  · right; right; right; left; exact ⟨habs_le _ (by omega), by omega, by omega⟩
                  · right; right; right; right; exact ⟨habs_le _ (by omega), by omega, by omega⟩
          rcases hmem with h | h | h | h | h <;>
            simp only [h, ite_true] <;>
            (split_ifs <;> linarith)
        have hpiece_le : ∀ k : ℕ,
            Finset.sum D₃ (fun m₃ => if m₃ ∈ J k then inner3 m₃ else 0) ≤
              2 * gmAffineSum k M₂ M₂ f u := by
          intro k
          rw [← s3_signed_affine_sum_eq k M₂ M₂ hM₂_ge f u]
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun m₃ hm₃ => (Finset.mem_filter.mp hm₃).2)
            (fun m₃ _ _ => hinner3_nn m₃)
        calc
          Finset.sum D₃ (fun m₃ => Finset.sum D₂ (fun m₂ => Finset.sum D₁ (fun m₁ =>
              f (((m₃ : ℝ) * u + (m₁ : ℝ)) / (-(m₂ : ℝ))))))
              ≤ Finset.sum D₃ inner3 := hle_inner3
          _ ≤ Finset.sum D₃ (fun m₃ =>
                (if m₃ ∈ J M₂ then inner3 m₃ else 0) +
                (if m₃ ∈ J (2 * M₂) then inner3 m₃ else 0) +
                (if m₃ ∈ J (4 * M₂) then inner3 m₃ else 0) +
                (if m₃ ∈ J (8 * M₂) then inner3 m₃ else 0) +
                (if m₃ ∈ J (10 * M₂) then inner3 m₃ else 0)) := Finset.sum_le_sum hcover
          _ = Finset.sum D₃ (fun m₃ => if m₃ ∈ J M₂ then inner3 m₃ else 0) +
              Finset.sum D₃ (fun m₃ => if m₃ ∈ J (2 * M₂) then inner3 m₃ else 0) +
              Finset.sum D₃ (fun m₃ => if m₃ ∈ J (4 * M₂) then inner3 m₃ else 0) +
              Finset.sum D₃ (fun m₃ => if m₃ ∈ J (8 * M₂) then inner3 m₃ else 0) +
              Finset.sum D₃ (fun m₃ => if m₃ ∈ J (10 * M₂) then inner3 m₃ else 0) := by
                simp only [Finset.sum_add_distrib]
          _ ≤ 2 * gmAffineSum M₂ M₂ M₂ f u + 2 * gmAffineSum (2 * M₂) M₂ M₂ f u +
              2 * gmAffineSum (4 * M₂) M₂ M₂ f u + 2 * gmAffineSum (8 * M₂) M₂ M₂ f u +
              2 * gmAffineSum (10 * M₂) M₂ M₂ f u := by
                linarith [hpiece_le M₂, hpiece_le (2 * M₂), hpiece_le (4 * M₂),
                  hpiece_le (8 * M₂), hpiece_le (10 * M₂)]
          _ = 2 * S5 u := by dsimp only [S5]; ring
      have hsq1 : H_u u ≤ (2 * S5 u) ^ 2 := by
        change inner_sum ^ 2 ≤ (2 * S5 u) ^ 2
        exact pow_le_pow_left₀ hinner_nn hinner_le 2
      have hsq5 : (2 * S5 u) ^ 2 ≤ 20 *
          ((gmAffineSum M₂ M₂ M₂ f u) ^ 2 + (gmAffineSum (2 * M₂) M₂ M₂ f u) ^ 2 +
           (gmAffineSum (4 * M₂) M₂ M₂ f u) ^ 2 + (gmAffineSum (8 * M₂) M₂ M₂ f u) ^ 2 +
           (gmAffineSum (10 * M₂) M₂ M₂ f u) ^ 2) :=
        s3_five_sq_le _ _ _ _ _
      exact hsq1.trans hsq5
    have hi1 := s3_gmAffineSum_integrable_sq M₂ M₂ M₂ hM₂_ge hM₂_ge hf_cont hf_supp
    have hi2 := s3_gmAffineSum_integrable_sq (2 * M₂) M₂ M₂ (by omega) hM₂_ge hf_cont hf_supp
    have hi3 := s3_gmAffineSum_integrable_sq (4 * M₂) M₂ M₂ (by omega) hM₂_ge hf_cont hf_supp
    have hi4 := s3_gmAffineSum_integrable_sq (8 * M₂) M₂ M₂ (by omega) hM₂_ge hf_cont hf_supp
    have hi5 := s3_gmAffineSum_integrable_sq (10 * M₂) M₂ M₂ (by omega) hM₂_ge hf_cont hf_supp
    have hsum_int : Integrable (fun u : ℝ =>
        20 * ((gmAffineSum M₂ M₂ M₂ f u) ^ 2 + (gmAffineSum (2 * M₂) M₂ M₂ f u) ^ 2 +
              (gmAffineSum (4 * M₂) M₂ M₂ f u) ^ 2 + (gmAffineSum (8 * M₂) M₂ M₂ f u) ^ 2 +
              (gmAffineSum (10 * M₂) M₂ M₂ f u) ^ 2)) volume :=
      ((((hi1.add hi2).add hi3).add hi4).add hi5).const_mul 20
    have hint_Hu : ∫ u in Set.Icc (1 / 5 : ℝ) 5, H_u u ≤ 100 * X := by
      calc
        ∫ u in Set.Icc (1 / 5 : ℝ) 5, H_u u
            ≤ ∫ u in Set.Icc (1 / 5 : ℝ) 5,
                20 * ((gmAffineSum M₂ M₂ M₂ f u) ^ 2 + (gmAffineSum (2 * M₂) M₂ M₂ f u) ^ 2 +
                      (gmAffineSum (4 * M₂) M₂ M₂ f u) ^ 2 + (gmAffineSum (8 * M₂) M₂ M₂ f u) ^ 2 +
                      (gmAffineSum (10 * M₂) M₂ M₂ f u) ^ 2) :=
              MeasureTheory.setIntegral_mono_on hH_cont.integrableOn_Icc hsum_int.integrableOn
                measurableSet_Icc (fun u _ => hH_le_S5 u)
        _ ≤ ∫ u : ℝ,
                20 * ((gmAffineSum M₂ M₂ M₂ f u) ^ 2 + (gmAffineSum (2 * M₂) M₂ M₂ f u) ^ 2 +
                      (gmAffineSum (4 * M₂) M₂ M₂ f u) ^ 2 + (gmAffineSum (8 * M₂) M₂ M₂ f u) ^ 2 +
                      (gmAffineSum (10 * M₂) M₂ M₂ f u) ^ 2) :=
              MeasureTheory.setIntegral_le_integral hsum_int (Filter.Eventually.of_forall fun _ => by positivity)
        _ = 20 * (gmAffineEnergy M₂ M₂ M₂ f + gmAffineEnergy (2 * M₂) M₂ M₂ f +
                  gmAffineEnergy (4 * M₂) M₂ M₂ f + gmAffineEnergy (8 * M₂) M₂ M₂ f +
                  gmAffineEnergy (10 * M₂) M₂ M₂ f) := by
              unfold gmAffineEnergy
              have hi12 : Integrable (fun u : ℝ =>
                  (gmAffineSum M₂ M₂ M₂ f u) ^ 2 + (gmAffineSum (2 * M₂) M₂ M₂ f u) ^ 2) volume :=
                hi1.add hi2
              have hi123 : Integrable (fun u : ℝ =>
                  (gmAffineSum M₂ M₂ M₂ f u) ^ 2 + (gmAffineSum (2 * M₂) M₂ M₂ f u) ^ 2 +
                  (gmAffineSum (4 * M₂) M₂ M₂ f u) ^ 2) volume :=
                hi12.add hi3
              have hi1234 : Integrable (fun u : ℝ =>
                  (gmAffineSum M₂ M₂ M₂ f u) ^ 2 + (gmAffineSum (2 * M₂) M₂ M₂ f u) ^ 2 +
                  (gmAffineSum (4 * M₂) M₂ M₂ f u) ^ 2 + (gmAffineSum (8 * M₂) M₂ M₂ f u) ^ 2) volume :=
                hi123.add hi4
              rw [MeasureTheory.integral_const_mul,
                MeasureTheory.integral_add hi1234 hi5,
                MeasureTheory.integral_add hi123 hi4,
                MeasureTheory.integral_add hi12 hi3,
                MeasureTheory.integral_add hi1 hi2]
        _ ≤ 20 * (X + X + X + X + X) := by
              have h1 := hE_bound M₂ hM₂_ge (by omega)
              have h2 := hE_bound (2 * M₂) (by omega) (by omega)
              have h3 := hE_bound (4 * M₂) (by omega) (by omega)
              have h4 := hE_bound (8 * M₂) (by omega) (by omega)
              have h5 := hE_bound (10 * M₂) (by omega) (by omega)
              linarith
        _ = 100 * X := by ring
    linarith [hS33_sub, hint_Hu]
  -- Combine S32 ≤ 100 * X, S31 ≤ C_l2 * R, and sqrt X bound
  have hS32_le : S32 ≤ 100 * X := by
    have hsq : S32 ^ 2 ≤ (100 * X) ^ 2 := by
      have : (2500 * X) * (4 * X) = (100 * X) ^ 2 := by ring
      rw [← this]
      exact hS32_sq.trans (mul_le_mul hS33_le hS34_le hS34_nn (by positivity))
    exact s3_le_of_sq_le_sq hS32_nn (by positivity) hsq
  have hint_le : ∫ v₁ in Set.Icc (1 / 5 : ℝ) 5, ‖gmR t v₁‖ * G_v1 v₁ ≤
      10 * Real.sqrt C_l2 * Real.sqrt (R : ℝ) * Real.sqrt X := by
    have hnn_lhs : 0 ≤ ∫ v₁ in Set.Icc (1 / 5 : ℝ) 5, ‖gmR t v₁‖ * G_v1 v₁ :=
      MeasureTheory.integral_nonneg (fun v₁ => mul_nonneg (norm_nonneg _)
        (Finset.sum_nonneg (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
    have hrhs_nn : 0 ≤ 10 * Real.sqrt C_l2 * Real.sqrt (R : ℝ) * Real.sqrt X := by positivity
    have hsq : (∫ v₁ in Set.Icc (1 / 5 : ℝ) 5, ‖gmR t v₁‖ * G_v1 v₁) ^ 2 ≤
        (10 * Real.sqrt C_l2 * Real.sqrt (R : ℝ) * Real.sqrt X) ^ 2 := by
      have hrhs_sq : (10 * Real.sqrt C_l2 * Real.sqrt (R : ℝ) * Real.sqrt X) ^ 2 =
          (C_l2 * (R : ℝ)) * (100 * X) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCl2_pos.le,
          Real.sq_sqrt (Nat.cast_nonneg R), Real.sq_sqrt hX_nn]
        ring
      rw [hrhs_sq]
      exact hcs1.trans (mul_le_mul hS31_le hS32_le hS32_nn (by positivity))
    exact s3_le_of_sq_le_sq hnn_lhs hrhs_nn hsq
  have hsqrtX_le : Real.sqrt X ≤
      4000 * Real.sqrt C_aff * T ^ η *
        (C_l2 * (M₂ : ℝ) ^ 3 * (R : ℝ) +
          Real.sqrt C_l4 * (M₂ : ℝ) ^ 2 * Real.sqrt (gmEnergy t)) := by
    have hE_nn : 0 ≤ gmEnergy t := gmEnergy_nonneg t
    have hrhs_nn : 0 ≤ 4000 * Real.sqrt C_aff * T ^ η *
        (C_l2 * (M₂ : ℝ) ^ 3 * (R : ℝ) +
          Real.sqrt C_l4 * (M₂ : ℝ) ^ 2 * Real.sqrt (gmEnergy t)) := by positivity
    have hT2η : (T ^ η) ^ 2 = T ^ (2 * η) := by
      rw [pow_two, ← Real.rpow_add hT_pos]; congr 1; ring
    have hsq : X ≤ (4000 * Real.sqrt C_aff * T ^ η *
        (C_l2 * (M₂ : ℝ) ^ 3 * (R : ℝ) +
          Real.sqrt C_l4 * (M₂ : ℝ) ^ 2 * Real.sqrt (gmEnergy t))) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCaff_pos.le, hT2η]
      dsimp only [X]
      have hcross : 0 ≤ 2 * (C_l2 * (M₂ : ℝ) ^ 3 * (R : ℝ)) *
          (Real.sqrt C_l4 * (M₂ : ℝ) ^ 2 * Real.sqrt (gmEnergy t)) := by positivity
      have hexp : (C_l2 * (M₂ : ℝ) ^ 3 * (R : ℝ) +
          Real.sqrt C_l4 * (M₂ : ℝ) ^ 2 * Real.sqrt (gmEnergy t)) ^ 2 =
          C_l2 ^ 2 * (M₂ : ℝ) ^ 6 * (R : ℝ) ^ 2 +
          C_l4 * (M₂ : ℝ) ^ 4 * gmEnergy t +
          2 * (C_l2 * (M₂ : ℝ) ^ 3 * (R : ℝ)) *
            (Real.sqrt C_l4 * (M₂ : ℝ) ^ 2 * Real.sqrt (gmEnergy t)) := by
        rw [add_sq, mul_pow, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt hCl4_pos.le, Real.sq_sqrt hE_nn]
        ring
      have hsum_ge : (10 * (M₂ : ℝ)) ^ 6 * (4 * C_l2 * (R : ℝ)) ^ 2 +
          (10 * (M₂ : ℝ)) ^ 4 * (16 * C_l4 * gmEnergy t) ≤
          4000 ^ 2 * (C_l2 * (M₂ : ℝ) ^ 3 * (R : ℝ) +
            Real.sqrt C_l4 * (M₂ : ℝ) ^ 2 * Real.sqrt (gmEnergy t)) ^ 2 := by
        have hrew : (10 * (M₂ : ℝ)) ^ 6 * (4 * C_l2 * (R : ℝ)) ^ 2 +
            (10 * (M₂ : ℝ)) ^ 4 * (16 * C_l4 * gmEnergy t) =
            16000000 * (C_l2 ^ 2 * (M₂ : ℝ) ^ 6 * (R : ℝ) ^ 2) +
            160000 * (C_l4 * (M₂ : ℝ) ^ 4 * gmEnergy t) := by ring
        rw [hrew, hexp]
        have ht1 : 0 ≤ C_l2 ^ 2 * (M₂ : ℝ) ^ 6 * (R : ℝ) ^ 2 := by positivity
        have ht2 : 0 ≤ C_l4 * (M₂ : ℝ) ^ 4 * gmEnergy t := by positivity
        linarith only [ht1, ht2, hcross]
      have hfac : 0 ≤ C_aff * T ^ (2 * η) := by positivity
      calc
        C_aff * T ^ (2 * η) * ((10 * (M₂ : ℝ)) ^ 6 * (4 * C_l2 * (R : ℝ)) ^ 2 +
            (10 * (M₂ : ℝ)) ^ 4 * (16 * C_l4 * gmEnergy t))
            ≤ C_aff * T ^ (2 * η) * (4000 ^ 2 * (C_l2 * (M₂ : ℝ) ^ 3 * (R : ℝ) +
                Real.sqrt C_l4 * (M₂ : ℝ) ^ 2 * Real.sqrt (gmEnergy t)) ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_ge hfac
        _ = 4000 ^ 2 * C_aff * T ^ (2 * η) * (C_l2 * (M₂ : ℝ) ^ 3 * (R : ℝ) +
              Real.sqrt C_l4 * (M₂ : ℝ) ^ 2 * Real.sqrt (gmEnergy t)) ^ 2 := by ring
    exact (Real.sqrt_le_iff).mpr ⟨hrhs_nn, hsq⟩
  have hN3B : (N : ℝ) ^ 3 / B = 5 * T ^ η * ((N : ℝ) ^ 2 / (M₂ : ℝ)) := by
    dsimp only [B]
    rw [div_div_eq_mul_div]
    have hnum : (N : ℝ) ^ 3 * (5 * T ^ η) = (N : ℝ) * (5 * T ^ η * (N : ℝ) ^ 2) := by ring
    rw [hnum, mul_div_mul_left _ _ hN_pos.ne']
    ring
  have hR32 : (R : ℝ) * Real.sqrt (R : ℝ) = (R : ℝ) ^ ((3 : ℝ) / 2) := by
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hR_pos.le (by norm_num)]
    congr 1; norm_num
  have hT1η : T ^ (1 + η) = T * T ^ η := by rw [Real.rpow_add hT_pos, Real.rpow_one]
  have hNM2_sq : ((N : ℝ) * (M₂ : ℝ)) ^ 2 ≤ 16 * T ^ 2 * T ^ (2 * η) := by
    have h1 : ((N : ℝ) * (M₂ : ℝ)) ^ 2 ≤ (4 * (T * T ^ η)) ^ 2 := by
      rw [← hT1η]; exact pow_le_pow_left₀ (by positivity) hNM2_le 2
    have hT2η : (T ^ η) ^ 2 = T ^ (2 * η) := by
      rw [pow_two, ← Real.rpow_add hT_pos]; congr 1; ring
    calc ((N : ℝ) * (M₂ : ℝ)) ^ 2 ≤ (4 * (T * T ^ η)) ^ 2 := h1
      _ = 16 * T ^ 2 * (T ^ η) ^ 2 := by ring
      _ = 16 * T ^ 2 * T ^ (2 * η) := by rw [hT2η]
  have hN2M2 : (N : ℝ) ^ 2 * (M₂ : ℝ) ≤ 4 * T * (N : ℝ) * T ^ (2 * η) := by
    have hTη_le : T ^ η ≤ T ^ (2 * η) := Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith)
    calc (N : ℝ) ^ 2 * (M₂ : ℝ) = (N : ℝ) * ((N : ℝ) * (M₂ : ℝ)) := by ring
      _ ≤ (N : ℝ) * (4 * (T * T ^ η)) := by
            rw [← hT1η]; exact mul_le_mul_of_nonneg_left hNM2_le hN_pos.le
      _ = 4 * T * (N : ℝ) * T ^ η := by ring
      _ ≤ 4 * T * (N : ℝ) * T ^ (2 * η) := mul_le_mul_of_nonneg_left hTη_le (by positivity)
  have hT4η : T ^ η * T ^ η * T ^ (2 * η) = T ^ (4 * η) := by
    rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]; congr 1; ring
  have hE_nn : 0 ≤ gmEnergy t := gmEnergy_nonneg t
  rw [hsum_eq_int, hN3B]
  calc
    5 * T ^ η * ((N : ℝ) ^ 2 / (M₂ : ℝ)) * (∫ v₁ in Set.Icc (1 / 5 : ℝ) 5, ‖gmR t v₁‖ * G_v1 v₁)
        ≤ 5 * T ^ η * ((N : ℝ) ^ 2 / (M₂ : ℝ)) *
            (10 * Real.sqrt C_l2 * Real.sqrt (R : ℝ) *
              (4000 * Real.sqrt C_aff * T ^ η *
                (C_l2 * (M₂ : ℝ) ^ 3 * (R : ℝ) +
                  Real.sqrt C_l4 * (M₂ : ℝ) ^ 2 * Real.sqrt (gmEnergy t)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hint_le.trans (mul_le_mul_of_nonneg_left hsqrtX_le (by positivity))
    _ = 200000 * Real.sqrt C_l2 * Real.sqrt C_aff * (T ^ η * T ^ η) *
          (C_l2 * ((N : ℝ) * (M₂ : ℝ)) ^ 2 * ((R : ℝ) * Real.sqrt (R : ℝ)) +
            Real.sqrt C_l4 * ((N : ℝ) ^ 2 * (M₂ : ℝ)) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) := by
          refine mul_right_cancel₀ hM₂_pos.ne' ?_
          have h1 : (N : ℝ) ^ 2 / (M₂ : ℝ) * (M₂ : ℝ) = (N : ℝ) ^ 2 := div_mul_cancel₀ _ hM₂_pos.ne'
          linear_combination
            (5 * T ^ η * (10 * Real.sqrt C_l2 * Real.sqrt (R : ℝ) *
              (4000 * Real.sqrt C_aff * T ^ η *
                (C_l2 * (M₂ : ℝ) ^ 3 * (R : ℝ) +
                  Real.sqrt C_l4 * (M₂ : ℝ) ^ 2 * Real.sqrt (gmEnergy t))))) * h1
    _ ≤ 200000 * Real.sqrt C_l2 * Real.sqrt C_aff * (T ^ η * T ^ η) *
          (C_l2 * (16 * T ^ 2 * T ^ (2 * η)) * (R : ℝ) ^ ((3 : ℝ) / 2) +
            Real.sqrt C_l4 * (4 * T * (N : ℝ) * T ^ (2 * η)) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) := by
          rw [hR32]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNM2_sq hCl2_pos.le) (by positivity))
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN2M2 (Real.sqrt_nonneg _))
                (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    _ ≤ (40000000 : ℝ) * Real.sqrt C_l2 * Real.sqrt C_aff * (4 * C_l2 + 4 * Real.sqrt C_l4) *
          T ^ (4 * η) *
          (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) +
            T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) := by
          have h1 : 200000 * Real.sqrt C_l2 * Real.sqrt C_aff * (T ^ η * T ^ η) *
              (C_l2 * (16 * T ^ 2 * T ^ (2 * η)) * (R : ℝ) ^ ((3 : ℝ) / 2) +
                Real.sqrt C_l4 * (4 * T * (N : ℝ) * T ^ (2 * η)) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) =
              200000 * Real.sqrt C_l2 * Real.sqrt C_aff * T ^ (4 * η) *
                (16 * C_l2 * (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2)) +
                  4 * Real.sqrt C_l4 * (T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t))) := by
            rw [← hT4η]; ring
          rw [h1]
          have hA_nn : 0 ≤ T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) := by positivity
          have hB_nn : 0 ≤ T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t) := by positivity
          have hpref : 0 ≤ Real.sqrt C_l2 * Real.sqrt C_aff * T ^ (4 * η) := by positivity
          have hinner : 200000 * (16 * C_l2 * (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2)) +
              4 * Real.sqrt C_l4 * (T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t))) ≤
              40000000 * (4 * C_l2 + 4 * Real.sqrt C_l4) *
                (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) +
                  T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) := by
            have hdiff : 40000000 * (4 * C_l2 + 4 * Real.sqrt C_l4) *
                (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) +
                  T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) -
                200000 * (16 * C_l2 * (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2)) +
                  4 * Real.sqrt C_l4 * (T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t))) =
                156800000 * C_l2 * (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2)) +
                160000000 * C_l2 * (T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) +
                160000000 * Real.sqrt C_l4 * (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2)) +
                159200000 * Real.sqrt C_l4 * (T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) := by
              ring
            have hdiff_nn : 0 ≤ 156800000 * C_l2 * (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2)) +
                160000000 * C_l2 * (T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) +
                160000000 * Real.sqrt C_l4 * (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2)) +
                159200000 * Real.sqrt C_l4 * (T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) := by
              positivity
            linarith only [hdiff, hdiff_nn]
          calc
            200000 * Real.sqrt C_l2 * Real.sqrt C_aff * T ^ (4 * η) *
                (16 * C_l2 * (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2)) +
                  4 * Real.sqrt C_l4 * (T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)))
                = (Real.sqrt C_l2 * Real.sqrt C_aff * T ^ (4 * η)) *
                    (200000 * (16 * C_l2 * (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2)) +
                      4 * Real.sqrt C_l4 * (T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)))) := by ring
            _ ≤ (Real.sqrt C_l2 * Real.sqrt C_aff * T ^ (4 * η)) *
                  (40000000 * (4 * C_l2 + 4 * Real.sqrt C_l4) *
                    (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) +
                      T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t))) :=
                  mul_le_mul_of_nonneg_left hinner hpref
            _ = (40000000 : ℝ) * Real.sqrt C_l2 * Real.sqrt C_aff * (4 * C_l2 + 4 * Real.sqrt C_l4) *
                  T ^ (4 * η) *
                  (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) +
                    T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) := by ring

lemma s3_log_le_rpow_div {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at h1
  exact (le_div_iff₀ hδ).mpr (by linarith)

set_option maxHeartbeats 600000 in
theorem s3_refined_bound :
    ∀ η : ℝ, 0 < η → η ≤ (1 : ℝ) / 100 → ∃ C : ℝ, 0 < C ∧
      ∀ (N R : ℕ) (t : Fin R → ℝ),
        2 ≤ N →
        let T : ℝ := (N : ℝ) ^ ((6 : ℝ) / 5)
        InIcc T t → IsSep (T ^ η) t →
        let M_max : ℕ := Nat.ceil (T ^ (1 + η) / (N : ℝ)) + 2
        ‖gmS3Trunc N M_max t‖ ≤
          C * T ^ (10 * η) *
            (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) +
              T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) := by
  intro η hη hη_le
  rcases affine_equidist s3_K_fn s3_K_fn_pos η hη with ⟨C_aff, hCaff_pos, haff⟩
  rcases r_l2_bound η hη with ⟨C_l2, hCl2_pos, hl2⟩
  rcases r_l4_bound η hη with ⟨C_l4, hCl4_pos, hl4⟩
  let k : ℕ := Nat.ceil (10 / η)
  rcases s3_K_ibp_bound k with ⟨Ck, hCk_pos, hCk⟩
  let C_dyad : ℝ := (2 / (Real.log 2 * (η / 2)) * (4 : ℝ) ^ (η / 2) + 2) ^ 2
  let C_piece : ℝ := (40000000 : ℝ) * Real.sqrt C_l2 * Real.sqrt C_aff * (4 * C_l2 + 4 * Real.sqrt C_l4)
  let C_main : ℝ := 6 * 13 * Real.sqrt 5 * C_dyad * C_piece
  let C_err : ℝ := 12 * 25 * Ck * (20 : ℝ) ^ 3 * 8
  let C_small : ℝ := (10000000000 : ℝ) ^ 7
  let C : ℝ := C_main + C_err + C_small + 1
  have hC_pos : 0 < C := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : 0 ≤ C_dyad := sq_nonneg _
    have h2 : 0 ≤ C_piece := by positivity
    have h3 : 0 ≤ C_main := by positivity
    have h4 : 0 ≤ C_err := by positivity
    have h5 : 0 ≤ C_small := by positivity
    exact add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg h3 h4) h5) zero_lt_one
  refine ⟨C, hC_pos, ?_⟩
  intro N R t hN T hI hS M_max
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hT_ge2 : (2 : ℝ) ≤ T := by
    calc (2 : ℝ) ≤ (N : ℝ) := hN_ge2
      _ = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (N : ℝ) ^ ((6 : ℝ) / 5) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hT_pos : 0 < T := by linarith
  have hT_ge1 : (1 : ℝ) ≤ T := by linarith
  have hTη_ge1 : (1 : ℝ) ≤ T ^ η := Real.one_le_rpow hT_ge1 hη.le
  have hTη_pos : 0 < T ^ η := by linarith
  have hT10η_ge1 : (1 : ℝ) ≤ T ^ (10 * η) := Real.one_le_rpow hT_ge1 (by linarith)
  have hN_le_T : (N : ℝ) ≤ T := by
    calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (N : ℝ) ^ ((6 : ℝ) / 5) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  -- Case 1: R = 0
  by_cases hR0 : R = 0
  · subst hR0
    have hIm0 : ∀ m₁ m₂ m₃ : ℤ, gmIm N t m₁ m₂ m₃ = 0 := by
      intro m₁ m₂ m₃; unfold gmIm; simp [Finset.univ_eq_empty]
    have hS30 : gmS3Trunc N M_max t = 0 := by
      unfold gmS3Trunc; simp [hIm0]
    rw [hS30, norm_zero]
    have hE_nn := gmEnergy_nonneg t
    positivity
  have hR_ge1 : 1 ≤ R := Nat.pos_of_ne_zero hR0
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_ge1
  have hR_ge1_r : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1
  have hR_le : (R : ℝ) ≤ 2 * T := by
    have h1 := card_le_of_isSep_inIcc hT_pos.le hTη_pos hI hS
    have h2 : T / T ^ η ≤ T := div_le_self hT_pos.le hTη_ge1
    linarith
  have hR32_ge1 : (1 : ℝ) ≤ (R : ℝ) ^ ((3 : ℝ) / 2) := Real.one_le_rpow hR_ge1_r (by norm_num)
  have hRHS_ge1 : T ^ 2 ≤ T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) +
      T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t) := by
    have h1 : T ^ 2 ≤ T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) := by nlinarith
    have h2 : 0 ≤ T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t) := by positivity
    linarith
  have hRHS_ge_one : 1 ≤ T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) +
      T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t) := by nlinarith
  have hMmax_le_4T : (M_max : ℝ) ≤ 4 * T := by
    have hT1η : T ^ (1 + η) / (N : ℝ) ≤ T := by
      have hT101 : T ^ (1 + η) ≤ T * (N : ℝ) := by
        have h1 : T ^ η ≤ (N : ℝ) := by
          have hpow : T ^ η = (N : ℝ) ^ ((6 : ℝ) / 5 * η) := by
            dsimp only [T]; rw [← Real.rpow_mul hN_pos.le]
          rw [hpow]
          calc (N : ℝ) ^ ((6 : ℝ) / 5 * η) ≤ (N : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            _ = (N : ℝ) := Real.rpow_one _
        rw [Real.rpow_add hT_pos, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left h1 hT_pos.le
      exact (div_le_iff₀ hN_pos).mpr hT101
    have hceil : (Nat.ceil (T ^ (1 + η) / (N : ℝ)) : ℝ) ≤ T + 1 := by
      have h1 : (Nat.ceil (T ^ (1 + η) / (N : ℝ)) : ℝ) ≤ T ^ (1 + η) / (N : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      linarith
    dsimp only [M_max]; push_cast; linarith
  -- Case 2: Small N (N < 10000)
  by_cases hN_small : N < 10000
  · have hN_lt : (N : ℝ) ≤ 10000 := by exact_mod_cast hN_small.le
    have hT_le : T ≤ 10000 ^ 2 := by
      calc T = (N : ℝ) ^ ((6 : ℝ) / 5) := rfl
        _ ≤ (N : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = (N : ℝ) ^ 2 := Real.rpow_natCast _ 2
        _ ≤ 10000 ^ 2 := pow_le_pow_left₀ hN_pos.le hN_lt 2
    have hIm_crude : ∀ m₁ m₂ m₃ : ℤ, ‖gmIm N t m₁ m₂ m₃‖ ≤ (N : ℝ) ^ 3 * (R : ℝ) ^ 3 * 8 := by
      intro m₁ m₂ m₃
      unfold gmIm; rw [norm_mul, norm_pow, Complex.norm_natCast]
      have hsum : ‖Finset.sum Finset.univ (fun i : Fin R =>
          Finset.sum Finset.univ (fun j : Fin R =>
            Finset.sum Finset.univ (fun k : Fin R =>
              gmHhat (t i - t j) ((m₁ : ℝ) * (N : ℝ)) *
              gmHhat (t j - t k) ((m₂ : ℝ) * (N : ℝ)) *
              gmHhat (t k - t i) ((m₃ : ℝ) * (N : ℝ)))))‖ ≤ (R : ℝ) ^ 3 * 8 := by
        have hterm : ∀ i j k : Fin R,
            ‖gmHhat (t i - t j) ((m₁ : ℝ) * (N : ℝ)) *
              gmHhat (t j - t k) ((m₂ : ℝ) * (N : ℝ)) *
              gmHhat (t k - t i) ((m₃ : ℝ) * (N : ℝ))‖ ≤ 8 := by
          intro i j k; rw [norm_mul, norm_mul]
          have h1 := s3_norm_gmHhat_le_two (t i - t j) ((m₁ : ℝ) * (N : ℝ))
          have h2 := s3_norm_gmHhat_le_two (t j - t k) ((m₂ : ℝ) * (N : ℝ))
          have h3 := s3_norm_gmHhat_le_two (t k - t i) ((m₃ : ℝ) * (N : ℝ))
          have h12 : ‖gmHhat (t i - t j) ((m₁ : ℝ) * (N : ℝ))‖ *
              ‖gmHhat (t j - t k) ((m₂ : ℝ) * (N : ℝ))‖ ≤ 4 := by
            linarith [mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)]
          calc _ ≤ 4 * 2 := mul_le_mul h12 h3 (norm_nonneg _) (by norm_num)
            _ = 8 := by norm_num
        calc
          _ ≤ Finset.sum Finset.univ (fun _ : Fin R =>
                Finset.sum Finset.univ (fun _ : Fin R =>
                  Finset.sum Finset.univ (fun _ : Fin R => (8 : ℝ)))) :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ =>
                  (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ =>
                    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => hterm i j k))))))
          _ = (R : ℝ) ^ 3 * 8 := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      calc (N : ℝ) ^ 3 * _ ≤ (N : ℝ) ^ 3 * ((R : ℝ) ^ 3 * 8) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (N : ℝ) ^ 3 * (R : ℝ) ^ 3 * 8 := by ring
    have hS3_crude : ‖gmS3Trunc N M_max t‖ ≤ ((2 * (M_max : ℝ) + 1) ^ 3) * ((N : ℝ) ^ 3 * (R : ℝ) ^ 3 * 8) := by
      unfold gmS3Trunc
      have hcardI : ((Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)).card : ℝ) = 2 * (M_max : ℝ) + 1 := by
        rw [Int.card_Icc]
        have h : (M_max : ℤ) + 1 - -(M_max : ℤ) = (2 * M_max + 1 : ℕ) := by push_cast; ring
        rw [h, Int.toNat_natCast]; push_cast; ring
      calc
        ‖Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₁ =>
            Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₂ =>
              Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₃ =>
                if m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ m₃ ≠ 0 then gmIm N t m₁ m₂ m₃ else 0)))‖
            ≤ Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun _ =>
                Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun _ =>
                  Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun _ =>
                    (N : ℝ) ^ 3 * (R : ℝ) ^ 3 * 8))) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m₁ _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m₂ _ =>
                  (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m₃ _ => ?_))))))
              split_ifs
              · exact hIm_crude m₁ m₂ m₃
              · rw [norm_zero]; positivity
        _ = (2 * (M_max : ℝ) + 1) ^ 3 * ((N : ℝ) ^ 3 * (R : ℝ) ^ 3 * 8) := by
              simp only [Finset.sum_const, nsmul_eq_mul, hcardI]; ring
    have hcrude_le : ((2 * (M_max : ℝ) + 1) ^ 3) * ((N : ℝ) ^ 3 * (R : ℝ) ^ 3 * 8) ≤ C_small := by
      have h1 : 2 * (M_max : ℝ) + 1 ≤ 1000000000 := by linarith
      have h2 : (N : ℝ) ≤ 10000 := by linarith
      have h3 : (R : ℝ) ≤ 200000000 := by linarith
      have hp1 : (2 * (M_max : ℝ) + 1) ^ 3 ≤ (1000000000 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      have hp2 : (N : ℝ) ^ 3 ≤ (10000 : ℝ) ^ 3 := pow_le_pow_left₀ hN_pos.le h2 3
      have hp3 : (R : ℝ) ^ 3 ≤ (200000000 : ℝ) ^ 3 := pow_le_pow_left₀ hR_pos.le h3 3
      have hprod : (2 * (M_max : ℝ) + 1) ^ 3 * ((N : ℝ) ^ 3 * (R : ℝ) ^ 3 * 8) ≤
          (1000000000 : ℝ) ^ 3 * ((10000 : ℝ) ^ 3 * (200000000 : ℝ) ^ 3 * 8) :=
        mul_le_mul hp1 (mul_le_mul_of_nonneg_right
          (mul_le_mul hp2 hp3 (by positivity) (by positivity)) (by norm_num))
          (by positivity) (by positivity)
      have hnum : (1000000000 : ℝ) ^ 3 * ((10000 : ℝ) ^ 3 * (200000000 : ℝ) ^ 3 * 8) ≤
          (10000000000 : ℝ) ^ 7 := by
        norm_num
      exact hprod.trans hnum
    have hC_ge : C_small ≤ C := by
      have h1 : 0 ≤ C_dyad := sq_nonneg _
      have h2 : 0 ≤ C_piece := by positivity
      have h3 : 0 ≤ C_main := by positivity
      have h4 : 0 ≤ C_err := by positivity
      exact le_trans (le_add_of_nonneg_left (add_nonneg h3 h4)) (le_add_of_nonneg_right zero_le_one)
    have hRHS_big : C_small ≤ C * T ^ (10 * η) *
        (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) +
          T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) := by
      have h1 : C_small ≤ C * T ^ (10 * η) := by nlinarith
      nlinarith
    exact hS3_crude.trans (hcrude_le.trans hRHS_big)
  -- Case 3: Large N (10000 ≤ N)
  push Not at hN_small
  have hN_10000 : 10000 ≤ N := hN_small
  have hsix := s3_gmS3Trunc_le_six_ordered N M_max t
  let I : Finset ℤ := Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)
  let S_ord : Finset (ℤ × ℤ × ℤ) :=
    (I ×ˢ I ×ˢ I).filter (fun m => m.1 ≠ 0 ∧ m.2.1 ≠ 0 ∧ m.2.2 ≠ 0 ∧ |m.1| ≤ |m.2.1| ∧ |m.2.1| ≤ |m.2.2|)
  let S_far : Finset (ℤ × ℤ × ℤ) := S_ord.filter (fun m => 10 * |m.2.1| < |m.2.2|)
  let S_near : Finset (ℤ × ℤ × ℤ) := S_ord.filter (fun m => ¬ (10 * |m.2.1| < |m.2.2|))
  have hsplit_ord : Finset.sum S_ord (fun m => ‖gmIm N t m.1 m.2.1 m.2.2‖) =
      Finset.sum S_far (fun m => ‖gmIm N t m.1 m.2.1 m.2.2‖) +
      Finset.sum S_near (fun m => ‖gmIm N t m.1 m.2.1 m.2.2‖) :=
    (Finset.sum_filter_add_sum_filter_not S_ord (fun m => 10 * |m.2.1| < |m.2.2|) _).symm
  have hcard_box : ((I ×ˢ I ×ˢ I).card : ℝ) ≤ (20 * T) ^ 3 := by
    have hcardI : (I.card : ℝ) = 2 * (M_max : ℝ) + 1 := by
      dsimp only [I]; rw [Int.card_Icc]
      have h : (M_max : ℤ) + 1 - -(M_max : ℤ) = (2 * M_max + 1 : ℕ) := by push_cast; ring
      rw [h, Int.toNat_natCast]; push_cast; ring
    have h1 : (I.card : ℝ) ≤ 20 * T := by rw [hcardI]; linarith
    simp only [Finset.card_product, Nat.cast_mul]
    have hpow : (I.card : ℝ) * ((I.card : ℝ) * (I.card : ℝ)) = (I.card : ℝ) ^ 3 := by ring
    rw [hpow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3
  have hfar_le : Finset.sum S_far (fun m => ‖gmIm N t m.1 m.2.1 m.2.2‖) ≤
      (20 * T) ^ 3 * (25 * (N : ℝ) ^ 3 * (Ck / T ^ 10) * (R : ℝ) ^ 3) := by
    have hterm : ∀ m ∈ S_far, ‖gmIm N t m.1 m.2.1 m.2.2‖ ≤
        25 * (N : ℝ) ^ 3 * (Ck / T ^ 10) * (R : ℝ) ^ 3 := by
      intro m hm
      simp only [S_far, S_ord, Finset.mem_filter] at hm
      exact s3_norm_gmIm_le_off_locus hN_10000 hη hη_le hm.1.2.2.2.2.1 hm.2
        (fun v₁ v₂ hv₁ hv₂ hω => hCk N m.1 m.2.1 m.2.2 v₁ v₂ hv₁ hv₂ hω) hCk_pos.le
    calc
      Finset.sum S_far (fun m => ‖gmIm N t m.1 m.2.1 m.2.2‖)
          ≤ (S_far.card : ℝ) * (25 * (N : ℝ) ^ 3 * (Ck / T ^ 10) * (R : ℝ) ^ 3) := by
            have := Finset.sum_le_sum hterm
            simpa [Finset.sum_const, nsmul_eq_mul] using this
      _ ≤ (20 * T) ^ 3 * (25 * (N : ℝ) ^ 3 * (Ck / T ^ 10) * (R : ℝ) ^ 3) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hsub : S_far ⊆ I ×ˢ I ×ˢ I := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
            exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hcard_box
  let L : ℕ := Nat.log 2 M_max + 1
  let Bdyad : ℕ → ℝ := fun M₂ => (N : ℝ) * (M₂ : ℝ) / (5 * T ^ η)
  let D1s : ℕ → Finset ℤ := fun M₁ =>
    (Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁ : ℤ)).filter (fun m₁ => (M₁ : ℤ) ≤ |m₁| ∧ |m₁| ≤ (2 * M₁ : ℤ))
  let D2s : ℕ → Finset ℤ := fun M₂ =>
    (Finset.Icc (-(2 * M₂ : ℤ)) (2 * M₂ : ℤ)).filter (fun m₂ => (M₂ : ℤ) ≤ |m₂| ∧ |m₂| ≤ (2 * M₂ : ℤ))
  let D3s : ℕ → Finset ℤ := fun M₂ =>
    (Finset.Icc (-(20 * M₂ : ℤ)) (20 * M₂ : ℤ)).filter (fun m₃ => (M₂ : ℤ) ≤ |m₃| ∧ |m₃| ≤ (20 * M₂ : ℤ))
  let Pdyad : ℕ → ℕ → Finset (ℤ × ℤ × ℤ) := fun a b => D1s (2 ^ a) ×ˢ D2s (2 ^ b) ×ˢ D3s (2 ^ b)
  let dyadPairs : Finset (ℕ × ℕ) :=
    (Finset.range L ×ˢ Finset.range L).filter (fun p => 2 ^ p.1 ≤ 2 * 2 ^ p.2)
  have hnear_cover : ∀ m ∈ S_near, ∃ p ∈ dyadPairs, m ∈ Pdyad p.1 p.2 := by
    intro m hm
    simp only [S_near, S_ord, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨⟨⟨hm1_lo, hm1_hi⟩, ⟨hm2_lo, hm2_hi⟩, _⟩, hm1_0, hm2_0, _, hm12, hm23⟩, hnot_far⟩
    push Not at hnot_far
    let a : ℕ := Nat.log 2 m.1.natAbs
    let b : ℕ := Nat.log 2 m.2.1.natAbs
    have hm1_pos : 1 ≤ m.1.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hm1_0)
    have hm2_pos : 1 ≤ m.2.1.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hm2_0)
    have hm1_le_M : m.1.natAbs ≤ M_max := by omega
    have hm2_le_M : m.2.1.natAbs ≤ M_max := by omega
    have ha_lt : a < L := Nat.lt_succ_of_le (Nat.log_mono_right hm1_le_M)
    have hb_lt : b < L := Nat.lt_succ_of_le (Nat.log_mono_right hm2_le_M)
    have ha_lo : 2 ^ a ≤ m.1.natAbs := Nat.pow_log_le_self 2 (by omega)
    have ha_hi : m.1.natAbs ≤ 2 * 2 ^ a := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m.1.natAbs
      dsimp only [a]; rw [pow_succ'] at this; omega
    have hb_lo : 2 ^ b ≤ m.2.1.natAbs := Nat.pow_log_le_self 2 (by omega)
    have hb_hi : m.2.1.natAbs ≤ 2 * 2 ^ b := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m.2.1.natAbs
      dsimp only [b]; rw [pow_succ'] at this; omega
    have h1abs : (m.1.natAbs : ℤ) = |m.1| := Int.natCast_natAbs m.1
    have h2abs : (m.2.1.natAbs : ℤ) = |m.2.1| := Int.natCast_natAbs m.2.1
    have hab : 2 ^ a ≤ 2 * 2 ^ b := by
      have h12n : m.1.natAbs ≤ m.2.1.natAbs := by omega
      omega
    refine ⟨(a, b), ?_, ?_⟩
    · simp only [dyadPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨ha_lt, hb_lt⟩, hab⟩
    · simp only [Pdyad, D1s, D2s, D3s, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
      have h3lo : ((2 ^ b : ℕ) : ℤ) ≤ |m.2.2| := by omega
      have h3hi : |m.2.2| ≤ (20 * (2 ^ b : ℕ) : ℤ) := by omega
      have h1_Icc : -(2 * (2 ^ a : ℕ) : ℤ) ≤ m.1 ∧ m.1 ≤ (2 * (2 ^ a : ℕ) : ℤ) :=
        abs_le.mp (by omega)
      have h2_Icc : -(2 * (2 ^ b : ℕ) : ℤ) ≤ m.2.1 ∧ m.2.1 ≤ (2 * (2 ^ b : ℕ) : ℤ) :=
        abs_le.mp (by omega)
      have h3_Icc : -(20 * (2 ^ b : ℕ) : ℤ) ≤ m.2.2 ∧ m.2.2 ≤ (20 * (2 ^ b : ℕ) : ℤ) :=
        abs_le.mp h3hi
      exact ⟨⟨h1_Icc, by omega, by omega⟩, ⟨h2_Icc, by omega, by omega⟩, ⟨h3_Icc, h3lo, h3hi⟩⟩
  have hnear_le : Finset.sum S_near (fun m => ‖gmIm N t m.1 m.2.1 m.2.2‖) ≤
      Finset.sum dyadPairs (fun p =>
        13 * Real.sqrt 5 * ((N : ℝ) ^ 3 / Bdyad (2 ^ p.2)) *
          Finset.sum (Pdyad p.1 p.2) (fun m =>
            ∫ v₁ in Set.Icc (1 / 5 : ℝ) 5,
              ‖gmR t v₁‖ *
                Real.sqrt (s3_f (Bdyad (2 ^ p.2)) t (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ) * v₁))) *
                Real.sqrt (s3_f (Bdyad (2 ^ p.2)) t (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ)))))) +
      (20 * T) ^ 3 * (25 * (N : ℝ) ^ 3 * (Ck / T ^ 10) * (R : ℝ) ^ 3) := by
    let main_term : ℕ × ℕ → ℤ × ℤ × ℤ → ℝ := fun p m =>
      13 * Real.sqrt 5 * ((N : ℝ) ^ 3 / Bdyad (2 ^ p.2)) *
        ∫ v₁ in Set.Icc (1 / 5 : ℝ) 5,
          ‖gmR t v₁‖ *
            Real.sqrt (s3_f (Bdyad (2 ^ p.2)) t (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ) * v₁))) *
            Real.sqrt (s3_f (Bdyad (2 ^ p.2)) t (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ))))
    have hmain_nn : ∀ p m, 0 ≤ main_term p m := by
      intro p m; dsimp only [main_term, Bdyad]
      refine mul_nonneg (by positivity) (MeasureTheory.integral_nonneg (fun _ => by positivity))
    have hpt_near : ∀ m ∈ S_near, ‖gmIm N t m.1 m.2.1 m.2.2‖ ≤
        Finset.sum dyadPairs (fun p => if m ∈ Pdyad p.1 p.2 then main_term p m else 0) +
        25 * (N : ℝ) ^ 3 * (Ck / T ^ 10) * (R : ℝ) ^ 3 := by
      intro m hm
      rcases hnear_cover m hm with ⟨p, hp_mem, hm_in⟩
      have hm2_ge : ((2 ^ p.2 : ℕ) : ℤ) ≤ |m.2.1| := by
        simp only [Pdyad, D2s, Finset.mem_product, Finset.mem_filter] at hm_in
        exact hm_in.2.1.2.1
      have hsm := s3_norm_gmIm_le_smoothed (t := t) hN_10000 hη hη_le (Nat.one_le_two_pow) hm2_ge
        (fun v₁ v₂ hv₁ hv₂ hω => hCk N m.1 m.2.1 m.2.2 v₁ v₂ hv₁ hv₂ hω) hCk_pos.le
      change ‖gmIm N t m.1 m.2.1 m.2.2‖ ≤ main_term p m + 25 * (N : ℝ) ^ 3 * (Ck / T ^ 10) * (R : ℝ) ^ 3 at hsm
      have hsingle : main_term p m ≤
          Finset.sum dyadPairs (fun q => if m ∈ Pdyad q.1 q.2 then main_term q m else 0) := by
        have := Finset.single_le_sum (f := fun q => if m ∈ Pdyad q.1 q.2 then main_term q m else 0)
          (fun q _ => by split_ifs; exact hmain_nn q m; exact le_rfl) hp_mem
        simpa [hm_in] using this
      linarith [hsm, hsingle]
    have hswap : Finset.sum S_near (fun m =>
          Finset.sum dyadPairs (fun p => if m ∈ Pdyad p.1 p.2 then main_term p m else 0)) ≤
        Finset.sum dyadPairs (fun p => Finset.sum (Pdyad p.1 p.2) (fun m => main_term p m)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum (fun p _ => ?_)
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => (Finset.mem_filter.mp hm).2)
        (fun m _ _ => hmain_nn p m)
    have hcard_near : (S_near.card : ℝ) ≤ (20 * T) ^ 3 := by
      have hsub : S_near ⊆ I ×ˢ I ×ˢ I := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hcard_box
    calc
      Finset.sum S_near (fun m => ‖gmIm N t m.1 m.2.1 m.2.2‖)
          ≤ Finset.sum S_near (fun m =>
              Finset.sum dyadPairs (fun p => if m ∈ Pdyad p.1 p.2 then main_term p m else 0) +
              25 * (N : ℝ) ^ 3 * (Ck / T ^ 10) * (R : ℝ) ^ 3) := Finset.sum_le_sum hpt_near
      _ = Finset.sum S_near (fun m =>
              Finset.sum dyadPairs (fun p => if m ∈ Pdyad p.1 p.2 then main_term p m else 0)) +
          (S_near.card : ℝ) * (25 * (N : ℝ) ^ 3 * (Ck / T ^ 10) * (R : ℝ) ^ 3) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ Finset.sum dyadPairs (fun p => Finset.sum (Pdyad p.1 p.2) (fun m => main_term p m)) +
          (20 * T) ^ 3 * (25 * (N : ℝ) ^ 3 * (Ck / T ^ 10) * (R : ℝ) ^ 3) := by
            exact add_le_add hswap (mul_le_mul_of_nonneg_right hcard_near (by positivity))
      _ = Finset.sum dyadPairs (fun p =>
            13 * Real.sqrt 5 * ((N : ℝ) ^ 3 / Bdyad (2 ^ p.2)) *
              Finset.sum (Pdyad p.1 p.2) (fun m =>
                ∫ v₁ in Set.Icc (1 / 5 : ℝ) 5,
                  ‖gmR t v₁‖ *
                    Real.sqrt (s3_f (Bdyad (2 ^ p.2)) t (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ) * v₁))) *
                    Real.sqrt (s3_f (Bdyad (2 ^ p.2)) t (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ)))))) +
          (20 * T) ^ 3 * (25 * (N : ℝ) ^ 3 * (Ck / T ^ 10) * (R : ℝ) ^ 3) := by
            congr 1; refine Finset.sum_congr rfl (fun p _ => ?_)
            dsimp only [main_term]; rw [Finset.mul_sum]
  have hS1 : IsSep 1 t := fun i j hij => hTη_ge1.trans (hS i j hij)
  have hl2_app := hl2 R T t hT_ge2 hI hS
  have hl4_app := hl4 R T t hT_ge2 hI hS1
  have hpiece_all : ∀ p ∈ dyadPairs,
      13 * Real.sqrt 5 * ((N : ℝ) ^ 3 / Bdyad (2 ^ p.2)) *
        Finset.sum (Pdyad p.1 p.2) (fun m =>
          ∫ v₁ in Set.Icc (1 / 5 : ℝ) 5,
            ‖gmR t v₁‖ *
              Real.sqrt (s3_f (Bdyad (2 ^ p.2)) t (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ) * v₁))) *
              Real.sqrt (s3_f (Bdyad (2 ^ p.2)) t (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ))))) ≤
      13 * Real.sqrt 5 * C_piece * T ^ (4 * η) *
        (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) +
          T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) := by
    intro p hp
    simp only [dyadPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have hb_le : 2 ^ p.2 ≤ M_max := by
      have hp2 : p.2 ≤ Nat.log 2 M_max := Nat.lt_succ_iff.mp hp.1.2
      exact (Nat.pow_le_pow_right (by norm_num : 0 < 2) hp2).trans
        (Nat.pow_log_le_self 2 (by dsimp only [M_max]; omega))
    have hdp := s3_dyadic_piece_bound (M₁ := 2 ^ p.1) (M₂ := 2 ^ p.2)
      hN_10000 hR_ge1 hη hη_le Nat.one_le_two_pow Nat.one_le_two_pow hp.2 hI hS hb_le
      hCaff_pos hCl2_pos hCl4_pos haff hl2_app hl4_app
    have hmul := mul_le_mul_of_nonneg_left hdp (by positivity : 0 ≤ 13 * Real.sqrt 5)
    dsimp only [C_piece]
    calc
      13 * Real.sqrt 5 * ((N : ℝ) ^ 3 / Bdyad (2 ^ p.2)) * _
          = 13 * Real.sqrt 5 * (((N : ℝ) ^ 3 / Bdyad (2 ^ p.2)) * _) := by ring
      _ ≤ 13 * Real.sqrt 5 * _ := hmul
      _ = _ := by ring
  have hcard_dyad : (dyadPairs.card : ℝ) ≤ C_dyad * T ^ η := by
    have hsub : dyadPairs ⊆ Finset.range L ×ˢ Finset.range L := Finset.filter_subset _ _
    have h1 : (dyadPairs.card : ℝ) ≤ (L : ℝ) ^ 2 := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_product, Finset.card_range] at hc
      have hcast : (dyadPairs.card : ℝ) ≤ ((L * L : ℕ) : ℝ) := Nat.cast_le.mpr hc
      simpa [pow_two] using hcast
    have hL_le : (L : ℝ) ≤ (2 / (Real.log 2 * (η / 2)) * (4 : ℝ) ^ (η / 2) + 2) * T ^ (η / 2) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2pow : (2 : ℝ) ^ (Nat.log 2 M_max) ≤ (M_max : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by dsimp only [M_max]; omega)
      have hlog_nat : (Nat.log 2 M_max : ℝ) * Real.log 2 ≤ Real.log (4 * T) := by
        have h2l : Real.log ((2 : ℝ) ^ (Nat.log 2 M_max)) ≤ Real.log (4 * T) :=
          Real.log_le_log (by positivity) (h2pow.trans hMmax_le_4T)
        rwa [Real.log_pow] at h2l
      have hlog_rpow := s3_log_le_rpow_div (x := 4 * T) (δ := η / 2) (by positivity) (by linarith)
      have h4T : (4 * T) ^ (η / 2) = (4 : ℝ) ^ (η / 2) * T ^ (η / 2) :=
        Real.mul_rpow (by norm_num) hT_pos.le
      have hnat_le : (Nat.log 2 M_max : ℝ) ≤ (1 / (Real.log 2 * (η / 2))) * (4 : ℝ) ^ (η / 2) * T ^ (η / 2) := by
        have hstep : (Nat.log 2 M_max : ℝ) * Real.log 2 ≤ (4 : ℝ) ^ (η / 2) * T ^ (η / 2) / (η / 2) := by
          rw [← h4T]; exact hlog_nat.trans hlog_rpow
        have hdiv := (le_div_iff₀ hlog2).mpr hstep
        calc (Nat.log 2 M_max : ℝ) ≤ ((4 : ℝ) ^ (η / 2) * T ^ (η / 2) / (η / 2)) / Real.log 2 := hdiv
          _ = (1 / (Real.log 2 * (η / 2))) * (4 : ℝ) ^ (η / 2) * T ^ (η / 2) := by
                field_simp [hlog2.ne', (by linarith : η / 2 ≠ 0)]
      have hT_half_ge1 : (1 : ℝ) ≤ T ^ (η / 2) := Real.one_le_rpow hT_ge1 (by linarith)
      have hLcast : (L : ℝ) = (Nat.log 2 M_max : ℝ) + 1 := by dsimp only [L]; push_cast; ring
      rw [hLcast]
      have hfac : 0 ≤ (4 : ℝ) ^ (η / 2) * T ^ (η / 2) / (Real.log 2 * (η / 2)) := by positivity
      have h12 : (1 / (Real.log 2 * (η / 2))) * (4 : ℝ) ^ (η / 2) * T ^ (η / 2) ≤
          (2 / (Real.log 2 * (η / 2)) * (4 : ℝ) ^ (η / 2)) * T ^ (η / 2) := by
        have : (2 / (Real.log 2 * (η / 2)) * (4 : ℝ) ^ (η / 2)) * T ^ (η / 2) -
            (1 / (Real.log 2 * (η / 2))) * (4 : ℝ) ^ (η / 2) * T ^ (η / 2) =
            (4 : ℝ) ^ (η / 2) * T ^ (η / 2) / (Real.log 2 * (η / 2)) := by ring
        linarith
      nlinarith
    have hsq : (L : ℝ) ^ 2 ≤ C_dyad * T ^ η := by
      have hTη_eq : (T ^ (η / 2)) ^ 2 = T ^ η := by
        rw [pow_two, ← Real.rpow_add hT_pos]; congr 1; ring
      calc (L : ℝ) ^ 2 ≤ ((2 / (Real.log 2 * (η / 2)) * (4 : ℝ) ^ (η / 2) + 2) * T ^ (η / 2)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le 2
        _ = C_dyad * (T ^ (η / 2)) ^ 2 := by dsimp only [C_dyad]; ring
        _ = C_dyad * T ^ η := by rw [hTη_eq]
    exact h1.trans hsq
  have hmain_total : 6 * Finset.sum dyadPairs (fun p =>
        13 * Real.sqrt 5 * ((N : ℝ) ^ 3 / Bdyad (2 ^ p.2)) *
          Finset.sum (Pdyad p.1 p.2) (fun m =>
            ∫ v₁ in Set.Icc (1 / 5 : ℝ) 5,
              ‖gmR t v₁‖ *
                Real.sqrt (s3_f (Bdyad (2 ^ p.2)) t (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ) * v₁))) *
                Real.sqrt (s3_f (Bdyad (2 ^ p.2)) t (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ)))))) ≤
      C_main * T ^ (10 * η) *
        (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) +
          T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) := by
    have hsum_dyad : Finset.sum dyadPairs (fun p =>
          13 * Real.sqrt 5 * ((N : ℝ) ^ 3 / Bdyad (2 ^ p.2)) *
            Finset.sum (Pdyad p.1 p.2) (fun m =>
              ∫ v₁ in Set.Icc (1 / 5 : ℝ) 5,
                ‖gmR t v₁‖ *
                  Real.sqrt (s3_f (Bdyad (2 ^ p.2)) t (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ) * v₁))) *
                  Real.sqrt (s3_f (Bdyad (2 ^ p.2)) t (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ)))))) ≤
        (dyadPairs.card : ℝ) * (13 * Real.sqrt 5 * C_piece * T ^ (4 * η) *
          (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) +
            T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t))) := by
      have := Finset.sum_le_sum hpiece_all
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have hT5_10 : T ^ η * T ^ (4 * η) ≤ T ^ (10 * η) := by
      rw [← Real.rpow_add hT_pos]
      exact Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith)
    have hRHS_nn : 0 ≤ T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) +
        T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t) := by positivity
    have hCp_nn : 0 ≤ C_piece := by positivity
    have hCd_nn : 0 ≤ C_dyad := sq_nonneg _
    calc
      6 * _ ≤ 6 * ((C_dyad * T ^ η) * (13 * Real.sqrt 5 * C_piece * T ^ (4 * η) *
          (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) +
            T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)))) := by
            refine mul_le_mul_of_nonneg_left (hsum_dyad.trans ?_) (by norm_num)
            exact mul_le_mul_of_nonneg_right hcard_dyad (by positivity)
      _ = C_main * (T ^ η * T ^ (4 * η)) *
          (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) +
            T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) := by
            dsimp only [C_main]; ring
      _ ≤ C_main * T ^ (10 * η) *
          (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) +
            T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) := by
            refine mul_le_mul_of_nonneg_right ?_ hRHS_nn
            exact mul_le_mul_of_nonneg_left hT5_10 (by positivity)
  have herr_total : 6 * (2 * ((20 * T) ^ 3 * (25 * (N : ℝ) ^ 3 * (Ck / T ^ 10) * (R : ℝ) ^ 3))) ≤
      C_err * T ^ (10 * η) *
        (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) +
          T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) := by
    have hNR_le : (N : ℝ) ^ 3 * (R : ℝ) ^ 3 ≤ 8 * T ^ 6 := by
      have h1 : (N : ℝ) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ hN_pos.le hN_le_T 3
      have h2 : (R : ℝ) ^ 3 ≤ (2 * T) ^ 3 := pow_le_pow_left₀ hR_pos.le hR_le 3
      calc (N : ℝ) ^ 3 * (R : ℝ) ^ 3 ≤ T ^ 3 * (2 * T) ^ 3 :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 8 * T ^ 6 := by ring
    have hT9_le : T ^ 9 / T ^ 10 ≤ T ^ 2 := by
      have : T ^ 9 / T ^ 10 = 1 / T := by field_simp [hT_pos.ne']
      rw [this]
      have h1 : 1 / T ≤ 1 := div_le_one_of_le₀ hT_ge1 hT_pos.le
      nlinarith
    have herr_step : 6 * (2 * ((20 * T) ^ 3 * (25 * (N : ℝ) ^ 3 * (Ck / T ^ 10) * (R : ℝ) ^ 3))) ≤
        C_err * T ^ 2 := by
      calc
        6 * (2 * ((20 * T) ^ 3 * (25 * (N : ℝ) ^ 3 * (Ck / T ^ 10) * (R : ℝ) ^ 3)))
            = 12 * 25 * (20 : ℝ) ^ 3 * Ck * (T ^ 3 * ((N : ℝ) ^ 3 * (R : ℝ) ^ 3) / T ^ 10) := by ring
        _ ≤ 12 * 25 * (20 : ℝ) ^ 3 * Ck * (T ^ 3 * (8 * T ^ 6) / T ^ 10) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hNR_le (by positivity)) (by positivity)
        _ = C_err * (T ^ 9 / T ^ 10) := by dsimp only [C_err]; ring
        _ ≤ C_err * T ^ 2 := mul_le_mul_of_nonneg_left hT9_le (by positivity)
    have hCerr_nn : 0 ≤ C_err := by positivity
    calc
      6 * (2 * ((20 * T) ^ 3 * (25 * (N : ℝ) ^ 3 * (Ck / T ^ 10) * (R : ℝ) ^ 3)))
          ≤ C_err * T ^ 2 := herr_step
      _ ≤ C_err * T ^ (10 * η) *
            (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) +
              T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) := by
            have h1 : C_err * T ^ 2 ≤ C_err * T ^ (10 * η) * T ^ 2 := by
              calc C_err * T ^ 2 = C_err * 1 * T ^ 2 := by ring
                _ ≤ C_err * T ^ (10 * η) * T ^ 2 :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hT10η_ge1 hCerr_nn) (sq_nonneg T)
            have h2 : C_err * T ^ (10 * η) * T ^ 2 ≤
                C_err * T ^ (10 * η) * (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) +
                  T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) :=
              mul_le_mul_of_nonneg_left hRHS_ge1 (by positivity)
            exact h1.trans h2
  have hcombine : ‖gmS3Trunc N M_max t‖ ≤
      (C_main + C_err) * T ^ (10 * η) *
        (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) +
          T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) := by
    have h1 : ‖gmS3Trunc N M_max t‖ ≤
        6 * Finset.sum dyadPairs (fun p =>
          13 * Real.sqrt 5 * ((N : ℝ) ^ 3 / Bdyad (2 ^ p.2)) *
            Finset.sum (Pdyad p.1 p.2) (fun m =>
              ∫ v₁ in Set.Icc (1 / 5 : ℝ) 5,
                ‖gmR t v₁‖ *
                  Real.sqrt (s3_f (Bdyad (2 ^ p.2)) t (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ) * v₁))) *
                  Real.sqrt (s3_f (Bdyad (2 ^ p.2)) t (((m.1 : ℝ) * v₁ + (m.2.2 : ℝ)) / (-(m.2.1 : ℝ)))))) +
        6 * (2 * ((20 * T) ^ 3 * (25 * (N : ℝ) ^ 3 * (Ck / T ^ 10) * (R : ℝ) ^ 3))) := by
      linarith [hsix, hsplit_ord, hfar_le, hnear_le]
    linarith [h1, hmain_total, herr_total]
  have hC_ge : C_main + C_err ≤ C :=
    le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ C_small)) (le_add_of_nonneg_right zero_le_one)
  have hRHS_nn : 0 ≤ T ^ (10 * η) *
      (T ^ 2 * (R : ℝ) ^ ((3 : ℝ) / 2) +
        T * (N : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) := by positivity
  exact hcombine.trans (by
    have := mul_le_mul_of_nonneg_right hC_ge hRHS_nn
    linarith)


end
end GMProof

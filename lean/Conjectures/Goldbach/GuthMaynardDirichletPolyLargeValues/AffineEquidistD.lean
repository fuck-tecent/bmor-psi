import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.AffineEquidistC

namespace GMProof
noncomputable section
open Complex MeasureTheory Finset Filter Topology Metric
open scoped BigOperators FourierTransform Convolution


lemma aff_j_iteration {K : ℕ → ℝ → ℝ}
    (hK : ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → 0 < K j ε)
    {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 100) :
    ∃ C_iter : ℝ, 0 < C_iter ∧
      ∀ (T R : ℝ) (M M₁ M₂ M₃ : ℕ) (f : ℝ → ℝ),
        2 ≤ T → 0 ≤ R → R ≤ 21 → 1 ≤ M → (M : ℝ) ≤ T ^ 5 →
        1 ≤ M₁ → M₁ ≤ M → 1 ≤ M₂ → M₂ ≤ M → 1 ≤ M₃ → M₃ ≤ M →
        aff_Good T R K f →
        aff_energy M₁ M₂ M₃ f ≤
          C_iter * T ^ (4 * η) *
            ((M : ℝ) ^ 6 * (∫ u : ℝ, f u) ^ 2 +
              Real.sqrt ((M : ℝ) ^ 4 * ∫ u : ℝ, f u ^ 2) *
                Real.sqrt (aff_energy M₂ M₂ M₂ (aff_smooth T f))) := by
  obtain ⟨C_III, hCIII_pos, hCIII⟩ := aff_region_III_bound hK
  obtain ⟨C_far, hCfar_pos, hCfar⟩ := aff_near_far_split hη hη_le
  obtain ⟨C_II, hCII_pos, hCII⟩ := aff_region_II_bound hK hη hη_le
  let C_iter : ℝ := C_III + C_far + 800000 * aff_I1 ^ 2 + 2 * C_II + 1
  have hC_iter_pos : 0 < C_iter := by have := aff_I1_pos; positivity
  refine ⟨C_iter, hC_iter_pos, ?_⟩
  intro T R M M₁ M₂ M₃ f hT hR0 hR21 hM hMT5 hM₁ hM₁M hM₂ hM₂M hM₃ hM₃M hf
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hI0 := aff_Good_integral_nonneg hf
  rcases eq_or_lt_of_le hI0 with hIz | hIpos
  · have hf0 := aff_Good_eq_zero_of_integral_zero hf hIz.symm
    have hE0 : aff_energy M₁ M₂ M₃ f = 0 := by
      unfold aff_energy aff_sum
      simp [hf0]
    rw [hE0]
    positivity
  · -- Rescale to unit integral `f₁ := (∫ f)⁻¹ * f`
    set I : ℝ := ∫ u : ℝ, f u
    let f₁ : ℝ → ℝ := fun u => I⁻¹ * f u
    have hf₁ : aff_Good T R K f₁ := aff_Good_scale (inv_pos.mpr hIpos) hf
    have hI₁ : ∫ u : ℝ, f₁ u = 1 := by
      dsimp only [f₁]; rw [integral_const_mul, inv_mul_cancel₀ hIpos.ne']
    -- Prove the unit-integral bound for `f₁`
    have hunit : aff_energy M₁ M₂ M₃ f₁ ≤
        C_iter * T ^ (4 * η) *
          ((M : ℝ) ^ 6 +
            Real.sqrt ((M : ℝ) ^ 4 * ∫ u : ℝ, f₁ u ^ 2) *
              Real.sqrt (aff_energy M₂ M₂ M₂ (aff_smooth T f₁))) := by
      have hpl := aff_g_plancherel hT hK hR0 hM₁ hM₂ hM₂M hM₃ hM₃M hf₁
      have hint_g2 := aff_g_fourier_sq_integrable (M₃ := M₃) hT hK hM₁ hM₂ hf₁
      have hS1 : MeasurableSet (Set.Icc (-(4 * T ^ 7)) (4 * T ^ 7)) := measurableSet_Icc
      have hS2 : MeasurableSet {ξ : ℝ | 4 * T ^ 7 < |ξ|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have hdisj1 : Disjoint (Set.Icc (-(4 * T ^ 7)) (4 * T ^ 7)) {ξ : ℝ | 4 * T ^ 7 < |ξ|} := by
        rw [Set.disjoint_left]; intro ξ h1 h2; have := abs_le.mpr h1; have : 4 * T ^ 7 < |ξ| := h2; linarith
      have hunion1 : Set.Icc (-(4 * T ^ 7)) (4 * T ^ 7) ∪ {ξ : ℝ | 4 * T ^ 7 < |ξ|} = Set.univ := by
        ext ξ; simp only [Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rcases le_or_gt |ξ| (4 * T ^ 7) with h | h
        · exact Or.inl (abs_le.mp h)
        · exact Or.inr h
      have hsplit1 : ∫ ξ : ℝ, ‖gmFourier (fun u => (aff_g M₁ M₂ M₃ f₁ u : ℂ)) ξ‖ ^ 2 =
          (∫ ξ in Set.Icc (-(4 * T ^ 7)) (4 * T ^ 7),
            ‖gmFourier (fun u => (aff_g M₁ M₂ M₃ f₁ u : ℂ)) ξ‖ ^ 2) +
          (∫ ξ in {ξ : ℝ | 4 * T ^ 7 < |ξ|},
            ‖gmFourier (fun u => (aff_g M₁ M₂ M₃ f₁ u : ℂ)) ξ‖ ^ 2) := by
        rw [← setIntegral_univ, ← hunion1,
          setIntegral_union hdisj1 hS2 hint_g2.integrableOn hint_g2.integrableOn]
      have hIII := hCIII T R M M₁ M₂ M₃ f₁ hT hM hMT5 hM₁ hM₁M hM₂ hM₂M hM₃ hM₃M hf₁ hI₁
      have hfar := hCfar T R K M M₁ M₂ M₃ f₁ hK hT hM hM₁ hM₁M hM₂ hM₂M hM₃ hM₃M hf₁ hI₁
      -- Split `[-4 T^7, 4 T^7]` into Region I (`|ξ| ≤ Ξ₀`) and Region II (`Ξ₀ < |ξ| ≤ 4 T^7`)
      let Ξ₀ : ℝ := 3 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ)
      let R1 : Set ℝ := Set.Icc (-(4 * T ^ 7)) (4 * T ^ 7) ∩ Set.Icc (-Ξ₀) Ξ₀
      let R2 : Set ℝ := {ξ : ℝ | Ξ₀ < |ξ| ∧ |ξ| ≤ 4 * T ^ 7}
      have hR2_meas : MeasurableSet R2 :=
        (measurableSet_lt measurable_const continuous_abs.measurable).inter
          (measurableSet_le continuous_abs.measurable measurable_const)
      have hdisj2 : Disjoint R1 R2 := by
        rw [Set.disjoint_left]; intro ξ h1 h2; have := abs_le.mpr h1.2; linarith [h2.1]
      have hunion2 : R1 ∪ R2 = Set.Icc (-(4 * T ^ 7)) (4 * T ^ 7) := by
        ext ξ; simp only [R1, R2, Set.mem_union, Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq]
        constructor
        · rintro (h | h)
          · exact h.1
          · exact abs_le.mp h.2
        · intro h
          rcases le_or_gt |ξ| Ξ₀ with hle | hgt
          · exact Or.inl ⟨h, abs_le.mp hle⟩
          · exact Or.inr ⟨hgt, abs_le.mpr h⟩
      have hint_N := aff_Near_integrableOn (T := T) (η := η) (M₃ := M₃) hM₁ hM₂ hf₁ hI₁ (4 * T ^ 7)
      have hsplit2 : ∫ ξ in Set.Icc (-(4 * T ^ 7)) (4 * T ^ 7), ‖aff_Near M₁ M₂ M₃ T η f₁ ξ‖ ^ 2 =
          (∫ ξ in R1, ‖aff_Near M₁ M₂ M₃ T η f₁ ξ‖ ^ 2) +
          (∫ ξ in R2, ‖aff_Near M₁ M₂ M₃ T η f₁ ξ‖ ^ 2) := by
        rw [← hunion2, setIntegral_union hdisj2 hR2_meas
          (hint_N.mono_set Set.inter_subset_left) (hint_N.mono_set fun _ h => abs_le.mp h.2)]
      have hR1_le : ∫ ξ in R1, ‖aff_Near M₁ M₂ M₃ T η f₁ ξ‖ ^ 2 ≤
          400000 * aff_I1 ^ 2 * T ^ (3 * η) * (M : ℝ) ^ 6 := by
        have hmono : ∫ ξ in R1, ‖aff_Near M₁ M₂ M₃ T η f₁ ξ‖ ^ 2 ≤
            ∫ ξ in Set.Icc (-Ξ₀) Ξ₀, ‖aff_Near M₁ M₂ M₃ T η f₁ ξ‖ ^ 2 :=
          setIntegral_mono_set
            (aff_Near_integrableOn (T := T) (η := η) (M₃ := M₃) hM₁ hM₂ hf₁ hI₁ Ξ₀)
            (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall Set.inter_subset_right)
        exact hmono.trans (aff_region_I_bound hT hη hM₁ hM₁M hM₂ hM₂M hM₃ hM₃M hf₁ hI₁)
      have hR2_le := hCII T R M M₁ M₂ M₃ f₁ hT hR0 hR21 hM hMT5 hM₁ hM₁M hM₂ hM₂M hM₃ hM₃M hf₁ hI₁
      -- Cauchy-Schwarz on `∫ u, f₁ u * aff_sum M₂ M₂ M₂ (aff_smooth T f₁) u`
      have hsmG := aff_smooth_Good hTpos hf₁
      have hcs : ∫ u : ℝ, f₁ u * aff_sum M₂ M₂ M₂ (aff_smooth T f₁) u ≤
          Real.sqrt (∫ u : ℝ, f₁ u ^ 2) * Real.sqrt (aff_energy M₂ M₂ M₂ (aff_smooth T f₁)) := by
        have hint_AB : Integrable (fun u : ℝ => f₁ u * aff_sum M₂ M₂ M₂ (aff_smooth T f₁) u) volume :=
          (hf₁.1.mul (aff_sum_continuous M₂ M₂ M₂ hsmG)).integrable_of_hasCompactSupport
            (aff_Good_hasCompactSupport hf₁).mul_right
        exact aff_integral_cauchy_schwarz hf₁.1 (aff_sum_continuous M₂ M₂ M₂ hsmG)
          hf₁.2.1 (aff_sum_nonneg M₂ M₂ M₂ hsmG)
          (aff_Good_integrable_sq hf₁)
          (aff_sum_integrable_sq (by positivity) hM₂ hM₂ le_rfl le_rfl hsmG)
          hint_AB
      have hM2_sqrt : (M : ℝ) ^ 2 * Real.sqrt (∫ u : ℝ, f₁ u ^ 2) =
          Real.sqrt ((M : ℝ) ^ 4 * ∫ u : ℝ, f₁ u ^ 2) := by
        rw [Real.sqrt_mul (by positivity)]
        congr 1
        rw [show (M : ℝ) ^ 4 = ((M : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      have hT34 : T ^ (3 * η) ≤ T ^ (4 * η) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      have hT04 : 1 ≤ T ^ (4 * η) := Real.one_le_rpow hT1 (by linarith)
      have hcs_M2 : (M : ℝ) ^ 2 * ∫ u : ℝ, f₁ u * aff_sum M₂ M₂ M₂ (aff_smooth T f₁) u ≤
          Real.sqrt ((M : ℝ) ^ 4 * ∫ u : ℝ, f₁ u ^ 2) *
            Real.sqrt (aff_energy M₂ M₂ M₂ (aff_smooth T f₁)) := by
        calc (M : ℝ) ^ 2 * ∫ u : ℝ, f₁ u * aff_sum M₂ M₂ M₂ (aff_smooth T f₁) u
            ≤ (M : ℝ) ^ 2 * (Real.sqrt (∫ u : ℝ, f₁ u ^ 2) *
                Real.sqrt (aff_energy M₂ M₂ M₂ (aff_smooth T f₁))) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = ((M : ℝ) ^ 2 * Real.sqrt (∫ u : ℝ, f₁ u ^ 2)) *
                Real.sqrt (aff_energy M₂ M₂ M₂ (aff_smooth T f₁)) := by ring
          _ = _ := by rw [hM2_sqrt]
      have htot : aff_energy M₁ M₂ M₃ f₁ ≤
          (C_III + C_far) * (M : ℝ) ^ 6 +
          800000 * aff_I1 ^ 2 * T ^ (3 * η) * (M : ℝ) ^ 6 +
          2 * C_II * T ^ (4 * η) * ((M : ℝ) ^ 6 +
            Real.sqrt ((M : ℝ) ^ 4 * ∫ u : ℝ, f₁ u ^ 2) *
              Real.sqrt (aff_energy M₂ M₂ M₂ (aff_smooth T f₁))) := by
        have hR2_le' : ∫ ξ in R2, ‖aff_Near M₁ M₂ M₃ T η f₁ ξ‖ ^ 2 ≤
            C_II * T ^ (4 * η) * ((M : ℝ) ^ 6 +
              Real.sqrt ((M : ℝ) ^ 4 * ∫ u : ℝ, f₁ u ^ 2) *
                Real.sqrt (aff_energy M₂ M₂ M₂ (aff_smooth T f₁))) :=
          hR2_le.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hcs_M2) (by positivity))
        linarith [hpl, hsplit1, hIII, hfar, hsplit2, hR1_le, hR2_le']
      calc aff_energy M₁ M₂ M₃ f₁
          ≤ (C_III + C_far) * T ^ (4 * η) * (M : ℝ) ^ 6 +
            800000 * aff_I1 ^ 2 * T ^ (4 * η) * (M : ℝ) ^ 6 +
            2 * C_II * T ^ (4 * η) * ((M : ℝ) ^ 6 +
              Real.sqrt ((M : ℝ) ^ 4 * ∫ u : ℝ, f₁ u ^ 2) *
                Real.sqrt (aff_energy M₂ M₂ M₂ (aff_smooth T f₁))) := by
            have h1 : (C_III + C_far) * (M : ℝ) ^ 6 ≤ (C_III + C_far) * T ^ (4 * η) * (M : ℝ) ^ 6 := by
              have := mul_le_mul_of_nonneg_left hT04 (by positivity : 0 ≤ C_III + C_far)
              have h2 := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (M : ℝ) ^ 6)
              linarith
            have h2 : 800000 * aff_I1 ^ 2 * T ^ (3 * η) * (M : ℝ) ^ 6 ≤
                800000 * aff_I1 ^ 2 * T ^ (4 * η) * (M : ℝ) ^ 6 := by gcongr
            linarith
        _ ≤ C_iter * T ^ (4 * η) *
              ((M : ℝ) ^ 6 +
                Real.sqrt ((M : ℝ) ^ 4 * ∫ u : ℝ, f₁ u ^ 2) *
                  Real.sqrt (aff_energy M₂ M₂ M₂ (aff_smooth T f₁))) := by
            dsimp only [C_iter]
            have hM6_nonneg : 0 ≤ T ^ (4 * η) * (M : ℝ) ^ 6 := by positivity
            have hsq_nonneg : 0 ≤ T ^ (4 * η) *
                (Real.sqrt ((M : ℝ) ^ 4 * ∫ u : ℝ, f₁ u ^ 2) *
                  Real.sqrt (aff_energy M₂ M₂ M₂ (aff_smooth T f₁))) := by positivity
            have hpos_coef : 0 ≤ C_III + C_far + 800000 * aff_I1 ^ 2 + 1 := by positivity
            nlinarith
    -- Scale back by `I^2`
    have hE_scale : aff_energy M₁ M₂ M₃ f₁ = I⁻¹ ^ 2 * aff_energy M₁ M₂ M₃ f := by
      unfold aff_energy aff_sum
      have hfun : ∀ u : ℝ,
          (∑ m₁ ∈ aff_m1Set M₁, ∑ m₂ ∈ Finset.Icc M₂ (2 * M₂),
            ∑ m₃ ∈ Finset.Icc (-(100 * M₃ : ℤ)) (100 * M₃ : ℤ),
              f₁ (((m₁ : ℝ) * u + (m₃ : ℝ)) / (m₂ : ℝ))) ^ 2 =
          I⁻¹ ^ 2 * (∑ m₁ ∈ aff_m1Set M₁, ∑ m₂ ∈ Finset.Icc M₂ (2 * M₂),
            ∑ m₃ ∈ Finset.Icc (-(100 * M₃ : ℤ)) (100 * M₃ : ℤ),
              f (((m₁ : ℝ) * u + (m₃ : ℝ)) / (m₂ : ℝ))) ^ 2 := by
        intro u
        dsimp only [f₁]
        simp_rw [← Finset.mul_sum]
        ring
      simp_rw [hfun]
      rw [integral_const_mul]
    have hL2_scale : ∫ u : ℝ, f₁ u ^ 2 = I⁻¹ ^ 2 * ∫ u : ℝ, f u ^ 2 := by
      have hfun : (fun u : ℝ => f₁ u ^ 2) = fun u => I⁻¹ ^ 2 * f u ^ 2 := by
        ext u; dsimp only [f₁]; ring
      rw [hfun, integral_const_mul]
    have hsm_scale : aff_smooth T f₁ = fun w => I⁻¹ * aff_smooth T f w := by
      ext w; unfold aff_smooth; dsimp only [f₁]
      have hfun : (fun u' : ℝ => aff_kernel T (w - u') * (I⁻¹ * f u')) =
          fun u' => I⁻¹ * (aff_kernel T (w - u') * f u') := by ext u'; ring
      rw [hfun, integral_const_mul]
    have hEsm_scale : aff_energy M₂ M₂ M₂ (aff_smooth T f₁) =
        I⁻¹ ^ 2 * aff_energy M₂ M₂ M₂ (aff_smooth T f) := by
      rw [hsm_scale]
      unfold aff_energy aff_sum
      have hfun : ∀ u : ℝ,
          (∑ m₁ ∈ aff_m1Set M₂, ∑ m₂ ∈ Finset.Icc M₂ (2 * M₂),
            ∑ m₃ ∈ Finset.Icc (-(100 * M₂ : ℤ)) (100 * M₂ : ℤ),
              I⁻¹ * aff_smooth T f (((m₁ : ℝ) * u + (m₃ : ℝ)) / (m₂ : ℝ))) ^ 2 =
          I⁻¹ ^ 2 * (∑ m₁ ∈ aff_m1Set M₂, ∑ m₂ ∈ Finset.Icc M₂ (2 * M₂),
            ∑ m₃ ∈ Finset.Icc (-(100 * M₂ : ℤ)) (100 * M₂ : ℤ),
              aff_smooth T f (((m₁ : ℝ) * u + (m₃ : ℝ)) / (m₂ : ℝ))) ^ 2 := by
        intro u
        simp_rw [← Finset.mul_sum]
        ring
      simp_rw [hfun]
      rw [integral_const_mul]
    rw [hE_scale, hL2_scale, hEsm_scale] at hunit
    have hsqrt1 : Real.sqrt ((M : ℝ) ^ 4 * (I⁻¹ ^ 2 * ∫ u : ℝ, f u ^ 2)) =
        I⁻¹ * Real.sqrt ((M : ℝ) ^ 4 * ∫ u : ℝ, f u ^ 2) := by
      rw [show (M : ℝ) ^ 4 * (I⁻¹ ^ 2 * ∫ u : ℝ, f u ^ 2) =
        I⁻¹ ^ 2 * ((M : ℝ) ^ 4 * ∫ u : ℝ, f u ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hIpos.le)]
    have hsqrt2 : Real.sqrt (I⁻¹ ^ 2 * aff_energy M₂ M₂ M₂ (aff_smooth T f)) =
        I⁻¹ * Real.sqrt (aff_energy M₂ M₂ M₂ (aff_smooth T f)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hIpos.le)]
    rw [hsqrt1, hsqrt2] at hunit
    have hmul := mul_le_mul_of_nonneg_left hunit (sq_nonneg I)
    have hI2_ne : I ^ 2 ≠ 0 := (pow_pos hIpos 2).ne'
    have hlhs : I ^ 2 * (I⁻¹ ^ 2 * aff_energy M₁ M₂ M₃ f) = aff_energy M₁ M₂ M₃ f := by
      field_simp [hIpos.ne']
    have hrhs : I ^ 2 * (C_iter * T ^ (4 * η) *
        ((M : ℝ) ^ 6 + I⁻¹ * Real.sqrt ((M : ℝ) ^ 4 * ∫ u : ℝ, f u ^ 2) *
          (I⁻¹ * Real.sqrt (aff_energy M₂ M₂ M₂ (aff_smooth T f))))) =
        C_iter * T ^ (4 * η) *
          ((M : ℝ) ^ 6 * I ^ 2 +
            Real.sqrt ((M : ℝ) ^ 4 * ∫ u : ℝ, f u ^ 2) *
              Real.sqrt (aff_energy M₂ M₂ M₂ (aff_smooth T f))) := by
      field_simp [hIpos.ne']
    rw [hlhs, hrhs] at hmul
    exact hmul

-- Layer 5: Downward induction and final `affine_equidist`

lemma aff_inductive_bound {K : ℕ → ℝ → ℝ}
    (hK : ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → 0 < K j ε) :
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (T R : ℝ) (M M₁ M₂ M₃ : ℕ) (f : ℝ → ℝ),
        2 ≤ T → 20 ≤ R → R + (k : ℝ) / T ≤ 21 →
        1 ≤ M → (M : ℝ) ≤ T ^ 5 →
        1 ≤ M₁ → M₁ ≤ M → 1 ≤ M₂ → M₂ ≤ M → 1 ≤ M₃ → M₃ ≤ M →
        aff_Good T R K f →
        aff_energy M₁ M₂ M₃ f ≤
          C * T ^ (10 * (3 / 4 : ℝ) ^ k) *
            ((M : ℝ) ^ 6 * (∫ u : ℝ, f u) ^ 2 + (M : ℝ) ^ 4 * ∫ u : ℝ, f u ^ 2) := by
  intro k
  induction k with
  | zero =>
    refine ⟨5175392, by norm_num, ?_⟩
    intro T R M M₁ M₂ M₃ f hT hR20 _ hM hMT5 hM₁ hM₁M hM₂ hM₂M hM₃ hM₃M hf
    have htriv := aff_energy_trivial_bound (by linarith) hM₁ hM₁M hM₂ hM₂M hM₃ hM₃M hf
    have hM2_le : (M : ℝ) ^ 2 ≤ T ^ 10 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg M) hMT5 2
      linarith [show (T ^ 5) ^ 2 = T ^ 10 by ring]
    have hsq_nonneg : 0 ≤ ∫ u : ℝ, f u ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hexp : T ^ (10 * (3 / 4 : ℝ) ^ 0) = T ^ 10 := by
      rw [pow_zero, mul_one, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hexp]
    calc aff_energy M₁ M₂ M₃ f
        ≤ 5175392 * (M : ℝ) ^ 6 * ∫ u : ℝ, f u ^ 2 := htriv
      _ = 5175392 * (M : ℝ) ^ 2 * ((M : ℝ) ^ 4 * ∫ u : ℝ, f u ^ 2) := by ring
      _ ≤ 5175392 * T ^ 10 * ((M : ℝ) ^ 4 * ∫ u : ℝ, f u ^ 2) := by gcongr
      _ ≤ 5175392 * T ^ 10 * ((M : ℝ) ^ 6 * (∫ u : ℝ, f u) ^ 2 + (M : ℝ) ^ 4 * ∫ u : ℝ, f u ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [show 0 ≤ (M : ℝ) ^ 6 * (∫ u : ℝ, f u) ^ 2 by positivity]
  | succ k ih =>
    obtain ⟨Ck, hCk_pos, hCk⟩ := ih
    let γ : ℝ := 10 * (3 / 4 : ℝ) ^ k
    have hγ_pos : 0 < γ := by positivity
    let η : ℝ := min (γ / 16) (1 / 100)
    have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
    have hη_le : η ≤ 1 / 100 := min_le_right _ _
    have h4η_le : 4 * η ≤ γ / 4 := by
      have : η ≤ γ / 16 := min_le_left _ _
      linarith
    obtain ⟨C_iter, hCiter_pos, hCiter⟩ := aff_j_iteration hK hη_pos hη_le
    refine ⟨C_iter * (1 + Real.sqrt Ck), by positivity, ?_⟩
    intro T R M M₁ M₂ M₃ f hT hR20 hRstep hM hMT5 hM₁ hM₁M hM₂ hM₂M hM₃ hM₃M hf
    have hTpos : 0 < T := by linarith
    have hT1 : 1 ≤ T := by linarith
    have hR21 : R ≤ 21 := by
      have : 0 ≤ ((k + 1 : ℕ) : ℝ) / T := by positivity
      linarith
    have hiter := hCiter T R M M₁ M₂ M₃ f hT (by linarith) hR21 hM hMT5
      hM₁ hM₁M hM₂ hM₂M hM₃ hM₃M hf
    let R' : ℝ := R + 1 / T
    have hR'20 : 20 ≤ R' := by
      dsimp only [R']
      have : 0 < 1 / T := by positivity
      linarith
    have hR'step : R' + (k : ℝ) / T ≤ 21 := by
      dsimp only [R']
      have heq : R + 1 / T + (k : ℝ) / T = R + ((k + 1 : ℕ) : ℝ) / T := by
        push_cast; field_simp [hTpos.ne']; ring
      linarith
    have hsm_G : aff_Good T R' K (aff_smooth T f) := aff_smooth_Good hTpos hf
    have hih_sm := hCk T R' M M₂ M₂ M₂ (aff_smooth T f) hT hR'20 hR'step hM hMT5
      hM₂ hM₂M hM₂ hM₂M hM₂ hM₂M hsm_G
    rw [aff_smooth_integral_eq hTpos hf] at hih_sm
    let A : ℝ := (M : ℝ) ^ 6 * (∫ u : ℝ, f u) ^ 2
    let B : ℝ := (M : ℝ) ^ 4 * ∫ u : ℝ, f u ^ 2
    have hA0 : 0 ≤ A := by positivity
    have hB0 : 0 ≤ B := mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
    have hsm_AB : aff_energy M₂ M₂ M₂ (aff_smooth T f) ≤ Ck * T ^ γ * (A + B) := by
      refine hih_sm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (aff_smooth_l2_le hTpos hf) (show (0 : ℝ) ≤ (M : ℝ) ^ 4 by positivity))
    have hsqrt_sm : Real.sqrt B * Real.sqrt (aff_energy M₂ M₂ M₂ (aff_smooth T f)) ≤
        Real.sqrt Ck * T ^ (γ / 2) * (A + B) := by
      have h1 : Real.sqrt (aff_energy M₂ M₂ M₂ (aff_smooth T f)) ≤
          Real.sqrt (Ck * T ^ γ * (A + B)) := Real.sqrt_le_sqrt hsm_AB
      have h2 : Real.sqrt (Ck * T ^ γ * (A + B)) =
          Real.sqrt Ck * T ^ (γ / 2) * Real.sqrt (A + B) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hCk_pos.le]
        congr 1; congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTpos.le]
        ring_nf
      have h3 : Real.sqrt B * Real.sqrt (A + B) ≤ A + B := by
        have hB_le : Real.sqrt B ≤ Real.sqrt (A + B) := Real.sqrt_le_sqrt (by linarith)
        calc Real.sqrt B * Real.sqrt (A + B)
            ≤ Real.sqrt (A + B) * Real.sqrt (A + B) :=
              mul_le_mul_of_nonneg_right hB_le (Real.sqrt_nonneg _)
          _ = A + B := Real.mul_self_sqrt (by linarith)
      calc Real.sqrt B * Real.sqrt (aff_energy M₂ M₂ M₂ (aff_smooth T f))
          ≤ Real.sqrt B * (Real.sqrt Ck * T ^ (γ / 2) * Real.sqrt (A + B)) := by
            rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ = Real.sqrt Ck * T ^ (γ / 2) * (Real.sqrt B * Real.sqrt (A + B)) := by ring
        _ ≤ Real.sqrt Ck * T ^ (γ / 2) * (A + B) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
    have hexp_next : 10 * (3 / 4 : ℝ) ^ (k + 1) = (3 / 4 : ℝ) * γ := by
      dsimp only [γ]; rw [pow_succ]; ring
    rw [hexp_next]
    have hT_a : T ^ (4 * η) ≤ T ^ ((3 / 4 : ℝ) * γ) :=
      Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    have hT_b : T ^ (4 * η) * T ^ (γ / 2) ≤ T ^ ((3 / 4 : ℝ) * γ) := by
      rw [← Real.rpow_add hTpos]
      exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    calc aff_energy M₁ M₂ M₃ f
        ≤ C_iter * T ^ (4 * η) * (A + Real.sqrt Ck * T ^ (γ / 2) * (A + B)) :=
          hiter.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsqrt_sm) (by positivity))
      _ ≤ C_iter * T ^ (4 * η) * ((A + B) + Real.sqrt Ck * T ^ (γ / 2) * (A + B)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity); linarith
      _ = C_iter * T ^ (4 * η) * (A + B) +
          C_iter * Real.sqrt Ck * (T ^ (4 * η) * T ^ (γ / 2)) * (A + B) := by ring
      _ ≤ C_iter * T ^ ((3 / 4 : ℝ) * γ) * (A + B) +
          C_iter * Real.sqrt Ck * T ^ ((3 / 4 : ℝ) * γ) * (A + B) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_a hCiter_pos.le) (by linarith))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_b (by positivity)) (by linarith))
      _ = C_iter * (1 + Real.sqrt Ck) * T ^ ((3 / 4 : ℝ) * γ) * (A + B) := by ring

theorem affine_equidist :
    ∀ (K : ℕ → ℝ → ℝ), (∀ j : ℕ, ∀ ε : ℝ, 0 < ε → 0 < K j ε) →
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
        ∀ (T : ℝ) (M M₁ M₂ M₃ : ℕ) (f : ℝ → ℝ),
          2 ≤ T → 1 ≤ M → 1 ≤ M₁ → M₁ ≤ M → 1 ≤ M₂ → M₂ ≤ M → 1 ≤ M₃ → M₃ ≤ M →
          GoodAffineFn T K f →
          gmAffineEnergy M₁ M₂ M₃ f ≤
            C * T ^ δ * ((M : ℝ) ^ 6 * (∫ u : ℝ, f u) ^ 2 + (M : ℝ) ^ 4 * ∫ u : ℝ, f u ^ 2) := by
  intro K hK δ hδ
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < δ / 10 by positivity)
    (show (3 / 4 : ℝ) < 1 by norm_num)
  have hk_le : 10 * (3 / 4 : ℝ) ^ k ≤ δ := by linarith
  obtain ⟨C_big, hCbig_pos, hCbig⟩ := aff_energy_large_M_bound hK
  obtain ⟨C_k, hCk_pos, hCk⟩ := aff_inductive_bound hK k
  obtain ⟨C_0, hC0_pos, hC0⟩ := aff_inductive_bound hK 0
  let C : ℝ := max C_big (max C_k (C_0 * (max 2 (k : ℝ)) ^ 10))
  have hC_pos : 0 < C := lt_of_lt_of_le hCbig_pos (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro T M M₁ M₂ M₃ f hT hM hM₁ hM₁M hM₂ hM₂M hM₃ hM₃M hf_orig
  have hf : aff_Good T 20 K f := aff_Good_of_GoodAffineFn hf_orig
  have hge := aff_energy_ge_gmAffineEnergy (by norm_num) hM₁ hM₂ hM₂M hM₃M hf
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hTδ_ge1 : 1 ≤ T ^ δ := Real.one_le_rpow hT1 hδ.le
  let RHS : ℝ := (M : ℝ) ^ 6 * (∫ u : ℝ, f u) ^ 2 + (M : ℝ) ^ 4 * ∫ u : ℝ, f u ^ 2
  have hRHS_nonneg : 0 ≤ RHS := add_nonneg (by positivity)
    (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
  refine hge.trans ?_
  by_cases hMT5 : (M : ℝ) ≤ T ^ 5
  · by_cases hkT : (k : ℝ) ≤ T
    · have hRstep : (20 : ℝ) + (k : ℝ) / T ≤ 21 := by
        have h1 : (k : ℝ) / T ≤ 1 := (div_le_one hTpos).mpr hkT
        linarith
      have h1 := hCk T 20 M M₁ M₂ M₃ f hT le_rfl hRstep hM hMT5 hM₁ hM₁M hM₂ hM₂M hM₃ hM₃M hf
      have hCk_le : C_k ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      have hTpow : T ^ (10 * (3 / 4 : ℝ) ^ k) ≤ T ^ δ :=
        Real.rpow_le_rpow_of_exponent_le hT1 hk_le
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hCk_le hTpow (by positivity) hC_pos.le) hRHS_nonneg)
    · have hT_lt : T ≤ max 2 (k : ℝ) := (not_le.mp hkT).le.trans (le_max_right 2 (k : ℝ))
      have h1 := hC0 T 20 M M₁ M₂ M₃ f hT le_rfl (by norm_num) hM hMT5
        hM₁ hM₁M hM₂ hM₂M hM₃ hM₃M hf
      have hpow0 : T ^ (10 * (3 / 4 : ℝ) ^ 0) ≤ (max 2 (k : ℝ)) ^ 10 := by
        rw [pow_zero, mul_one, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact pow_le_pow_left₀ hTpos.le hT_lt 10
      have hC0_le : C_0 * (max 2 (k : ℝ)) ^ 10 ≤ C :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hcoef : C_0 * T ^ (10 * (3 / 4 : ℝ) ^ 0) ≤ C * T ^ δ := by
        calc C_0 * T ^ (10 * (3 / 4 : ℝ) ^ 0)
            ≤ C_0 * (max 2 (k : ℝ)) ^ 10 := mul_le_mul_of_nonneg_left hpow0 hC0_pos.le
          _ ≤ C * 1 := by linarith
          _ ≤ C * T ^ δ := mul_le_mul_of_nonneg_left hTδ_ge1 hC_pos.le
      exact h1.trans (mul_le_mul_of_nonneg_right hcoef hRHS_nonneg)
  · have h1 := hCbig T 20 M M₁ M₂ M₃ f hT (by norm_num) (by norm_num) hM (not_le.mp hMT5).le
      hM₁ hM₁M hM₂ hM₂M hM₃ hM₃M hf
    have hCbig_le : C_big ≤ C := le_max_left _ _
    have hA_le : (M : ℝ) ^ 6 * (∫ u : ℝ, f u) ^ 2 ≤ RHS := by
      dsimp only [RHS]
      have hB0 : 0 ≤ (M : ℝ) ^ 4 * ∫ u : ℝ, f u ^ 2 :=
        mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
      linarith
    calc aff_energy M₁ M₂ M₃ f
        ≤ C_big * ((M : ℝ) ^ 6 * (∫ u : ℝ, f u) ^ 2) := by linarith
      _ ≤ (C * T ^ δ) * RHS := by
          have hcoef : C_big ≤ C * T ^ δ := by
            calc C_big ≤ C := hCbig_le
              _ = C * 1 := (mul_one C).symm
              _ ≤ C * T ^ δ := mul_le_mul_of_nonneg_left hTδ_ge1 hC_pos.le
          exact mul_le_mul hcoef hA_le (by positivity) (by positivity)


end
end GMProof

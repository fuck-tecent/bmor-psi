import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.S3RefinedA

namespace GMProof
noncomputable section
open Complex MeasureTheory Finset Filter Topology Metric
open scoped BigOperators FourierTransform


lemma s3_f_L1_lower {B T : ℝ} {R : ℕ} {t : Fin R → ℝ}
    (hT : 2 ≤ T) (hB : 20 ≤ B) (hI : InIcc T t) :
    (R : ℝ) ^ 2 / (4 * T) ≤ ∫ u : ℝ, s3_f B t u := by
  have hB_pos : 0 < B := by linarith
  have hT_pos : 0 < T := by linarith
  let K : ℝ → ℝ → ℝ := fun u u' => s3_psi1 u * (B * s3_psi3 (B * (u - u')) * s3_g t u')
  have hK_cont : Continuous (fun p : ℝ × ℝ => K p.1 p.2) := by
    dsimp only [K]; have h1 := s3_psi1_contDiff.continuous
    have h3 := s3_psi3_contDiff.continuous; have hg := s3_g_cont t; fun_prop
  have hK_supp : HasCompactSupport (fun p : ℝ × ℝ => K p.1 p.2) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (1 / 20 : ℝ) 20 ×ˢ Set.Icc (1 / 10 : ℝ) 10)) ?_
    rintro ⟨u, u'⟩ hne; by_contra hnot; apply hne; dsimp only [K]
    by_cases h1 : u ∈ Set.Icc (1 / 20 : ℝ) 20
    · by_cases h2 : u' ∈ Set.Icc (1 / 10 : ℝ) 10
      · exact (hnot ⟨h1, h2⟩).elim
      · unfold s3_g; rw [s3_psi2_eq_zero_of_not_mem_Ioo (fun h => h2 ⟨h.1.le, h.2.le⟩)]; ring
    · rw [s3_psi1_eq_zero_of_not_mem_Icc h1]; ring
  have hK_int : Integrable (fun p : ℝ × ℝ => K p.1 p.2) (volume.prod volume) :=
    hK_cont.integrable_of_hasCompactSupport hK_supp
  have hf_eq : ∫ u : ℝ, s3_f B t u =
      ∫ u' : ℝ, s3_g t u' * (∫ u : ℝ, s3_psi1 u * (B * s3_psi3 (B * (u - u')))) := by
    have h1 : (∫ u : ℝ, s3_f B t u) = ∫ u : ℝ, ∫ u' : ℝ, K u u' := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      unfold s3_f s3_f1; rw [← MeasureTheory.integral_const_mul]
    rw [h1, MeasureTheory.integral_integral_swap hK_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u' => ?_)
    dsimp only
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only [K]; ring
  rw [hf_eq]
  have hint_outer : Integrable (fun u' : ℝ => s3_g t u' *
      (∫ u : ℝ, s3_psi1 u * (B * s3_psi3 (B * (u - u'))))) volume := by
    have heq : (fun u' : ℝ => s3_g t u' * (∫ u : ℝ, s3_psi1 u * (B * s3_psi3 (B * (u - u'))))) =
        fun u' : ℝ => ∫ u : ℝ, K u u' := by
      funext u'; rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only [K]; ring
    rw [heq]; exact hK_int.swap.integral_prod_left
  let a : ℝ := 1 - 1 / (4 * T)
  let b : ℝ := 1 + 1 / (4 * T)
  have hab : a ≤ b := by
    dsimp only [a, b]; linarith [div_pos (by norm_num : (0 : ℝ) < 1) (by positivity : (0 : ℝ) < 4 * T)]
  have hge_Icc : ∫ u' in Set.Icc a b, s3_g t u' * (∫ u : ℝ, s3_psi1 u * (B * s3_psi3 (B * (u - u')))) ≤
      ∫ u' : ℝ, s3_g t u' * (∫ u : ℝ, s3_psi1 u * (B * s3_psi3 (B * (u - u')))) :=
    MeasureTheory.setIntegral_le_integral hint_outer (Filter.Eventually.of_forall fun u' =>
      mul_nonneg (s3_g_nonneg t u') (MeasureTheory.integral_nonneg (fun u =>
        mul_nonneg (s3_psi1_nonneg u) (mul_nonneg hB_pos.le (s3_psi3_nonneg _)))))
  have hpt_lower : ∀ u' ∈ Set.Icc a b,
      (R : ℝ) ^ 2 / 4 * 2 ≤ s3_g t u' * (∫ u : ℝ, s3_psi1 u * (B * s3_psi3 (B * (u - u')))) := by
    intro u' hu'
    have hu'7 : 7 / 8 ≤ u' := by
      have h1 : 1 / (4 * T) ≤ 1 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith [hu'.1]
    have hu'9 : u' ≤ 9 / 8 := by
      have h1 : 1 / (4 * T) ≤ 1 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith [hu'.2]
    have hg_ge : (R : ℝ) ^ 2 / 4 ≤ s3_g t u' := by
      unfold s3_g
      rw [s3_psi2_one_of_mem_Icc ⟨by linarith, by linarith⟩, one_mul]
      have hre : (R : ℝ) / 2 ≤ (gmR t u').re := by
        unfold gmR; rw [Complex.re_sum]
        have hterm : ∀ i : Fin R, (1 / 2 : ℝ) ≤ (Complex.exp ((t i : ℂ) * Complex.I * (Real.log |u'| : ℂ))).re := by
          intro i
          have heq : (t i : ℂ) * Complex.I * (Real.log |u'| : ℂ) =
              ((t i * Real.log u' : ℝ) : ℂ) * Complex.I := by
            rw [abs_of_pos (by linarith : 0 < u')]; push_cast; ring
          rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.add_re, Complex.mul_re,
            Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one,
            sub_zero, add_zero]
          apply s3_cos_ge_half_of_abs_le_half
          rw [abs_mul, abs_of_nonneg (hI i).1]
          have hsub : |u' - 1| ≤ 1 / (4 * T) := abs_le.mpr ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
          have hlog : |Real.log u'| ≤ 1 / (2 * T) := by
            calc |Real.log u'| ≤ 2 * |u' - 1| := s3_abs_log_le_two_mul_sub hu'7 hu'9
              _ ≤ 2 * (1 / (4 * T)) := by linarith
              _ = 1 / (2 * T) := by ring
          calc t i * |Real.log u'| ≤ T * (1 / (2 * T)) :=
                mul_le_mul (hI i).2 hlog (abs_nonneg _) hT_pos.le
            _ = 1 / 2 := by field_simp [hT_pos.ne']
        calc (R : ℝ) / 2 = Finset.sum (Finset.univ : Finset (Fin R)) (fun _ => (1 / 2 : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ _ := Finset.sum_le_sum (fun i _ => hterm i)
      have hre_le : (R : ℝ) / 2 ≤ ‖gmR t u'‖ :=
        le_trans hre (le_trans (le_abs_self _) (Complex.abs_re_le_norm (gmR t u')))
      nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ (R : ℝ)), norm_nonneg (gmR t u')]
    have hinner_ge : 2 ≤ ∫ u : ℝ, s3_psi1 u * (B * s3_psi3 (B * (u - u'))) := by
      have hint_u : Integrable (fun u : ℝ => s3_psi1 u * (B * s3_psi3 (B * (u - u')))) volume := by
        have hc : Continuous (fun u : ℝ => s3_psi1 u * (B * s3_psi3 (B * (u - u')))) :=
          s3_psi1_contDiff.continuous.mul (continuous_const.mul
            (s3_psi3_contDiff.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))))
        exact hc.integrable_of_hasCompactSupport s3_psi1_hasCompactSupport.mul_right
      have hle_u := MeasureTheory.setIntegral_le_integral (s := Set.Icc (u' - 1 / B) (u' + 1 / B))
        hint_u (Filter.Eventually.of_forall fun u =>
          mul_nonneg (s3_psi1_nonneg u) (mul_nonneg hB_pos.le (s3_psi3_nonneg _)))
      have heq_B : ∫ u in Set.Icc (u' - 1 / B) (u' + 1 / B),
          s3_psi1 u * (B * s3_psi3 (B * (u - u'))) =
          ∫ _u in Set.Icc (u' - 1 / B) (u' + 1 / B), B := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun u hu => ?_)
        have h1B : 1 / B ≤ 1 / 20 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hB
        have hu1 : u ∈ Set.Icc (1 / 10 : ℝ) 10 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hu3 : |B * (u - u')| ≤ 1 := by
          rw [abs_mul, abs_of_pos hB_pos]
          have hd : |u - u'| ≤ 1 / B := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
          calc B * |u - u'| ≤ B * (1 / B) := mul_le_mul_of_nonneg_left hd hB_pos.le
            _ = 1 := by field_simp [hB_pos.ne']
        rw [s3_psi1_one_of_mem_Icc hu1, s3_psi3_one_of_abs_le hu3, mul_one, one_mul]
      have hval : ∫ _u in Set.Icc (u' - 1 / B) (u' + 1 / B), B = 2 := by
        rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith [one_div_pos.mpr hB_pos]), smul_eq_mul]
        field_simp [hB_pos.ne']; ring
      linarith [hle_u, heq_B, hval]
    exact mul_le_mul hg_ge hinner_ge (by norm_num) (s3_g_nonneg t u')
  have hconst_int : ∫ _u' in Set.Icc a b, ((R : ℝ) ^ 2 / 4 * 2) = (R : ℝ) ^ 2 / (4 * T) := by
    rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    dsimp only [a, b]; field_simp [hT_pos.ne']; ring
  have hmono : ∫ _u' in Set.Icc a b, ((R : ℝ) ^ 2 / 4 * 2) ≤
      ∫ u' in Set.Icc a b, s3_g t u' * (∫ u : ℝ, s3_psi1 u * (B * s3_psi3 (B * (u - u')))) :=
    MeasureTheory.setIntegral_mono_on continuous_const.integrableOn_Icc
      hint_outer.integrableOn measurableSet_Icc hpt_lower
  linarith [hconst_int, hmono, hge_Icc]

def s3_M1 (j : ℕ) : ℝ :=
  Classical.choose (s3_exists_unif_bound_iteratedDeriv s3_psi1_contDiff s3_psi1_hasCompactSupport j)

lemma s3_M1_spec (j : ℕ) :
    0 ≤ s3_M1 j ∧ ∀ m ≤ j, ∀ x : ℝ, |iteratedDeriv m s3_psi1 x| ≤ s3_M1 j :=
  Classical.choose_spec (s3_exists_unif_bound_iteratedDeriv s3_psi1_contDiff s3_psi1_hasCompactSupport j)

def s3_MA (j : ℕ) : ℝ :=
  Finset.sum (Finset.range (j + 1)) (fun m => ∫ y : ℝ, |iteratedDeriv m s3_psi3 y|)

lemma s3_MA_nonneg (j : ℕ) : 0 ≤ s3_MA j :=
  Finset.sum_nonneg (fun _ _ => MeasureTheory.integral_nonneg (fun _ => abs_nonneg _))

lemma s3_MA_ge {m j : ℕ} (hm : m ≤ j) :
    (∫ y : ℝ, |iteratedDeriv m s3_psi3 y|) ≤ s3_MA j := by
  unfold s3_MA
  exact Finset.single_le_sum (f := fun k => ∫ y : ℝ, |iteratedDeriv k s3_psi3 y|)
    (fun _ _ => MeasureTheory.integral_nonneg (fun _ => abs_nonneg _))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

def s3_K_fn (j : ℕ) (_ε : ℝ) : ℝ :=
  80 * (2 ^ j * s3_M1 j * s3_MA j) / (2 * Real.pi) ^ j + 1

lemma s3_K_fn_pos (j : ℕ) (ε : ℝ) (_hε : 0 < ε) : 0 < s3_K_fn j ε := by
  unfold s3_K_fn
  have h1 := (s3_M1_spec j).1
  have h2 := s3_MA_nonneg j
  have h3 : 0 < (2 * Real.pi) ^ j := by positivity
  have h4 : 0 ≤ 80 * (2 ^ j * s3_M1 j * s3_MA j) / (2 * Real.pi) ^ j := by positivity
  linarith

lemma s3_f_good {B T : ℝ} {R : ℕ} {t : Fin R → ℝ}
    (hT : 2 ≤ T) (hB_lo : 20 ≤ B) (hB_hi : B ≤ T) (hI : InIcc T t) :
    GoodAffineFn T s3_K_fn (s3_f B t) := by
  have hB_pos : 0 < B := by linarith
  have hT_pos : 0 < T := by linarith
  have hT_ge1 : (1 : ℝ) ≤ T := by linarith
  refine ⟨(s3_f_contDiff hB_pos t).continuous, s3_f_nonneg hB_pos t,
    fun u hu => s3_f_zero_out t hu, ?_⟩
  intro j ε hε ξ hξ
  have hibp := s3_gmFourier_ibp_real j (s3_f_contDiff hB_pos t) (s3_f_supp t) hξ
  have hf1_cd : ContDiff ℝ (⊤ : ℕ∞) (s3_f1 B t) :=
    s3_conv_contDiff hB_pos s3_psi3_contDiff s3_psi3_hasCompactSupport (s3_g_cont t) (s3_g_supp t)
  have hf1_bound : ∀ m ≤ j, ∀ u : ℝ,
      |iteratedDeriv m (s3_f1 B t) u| ≤ T ^ j * (R : ℝ) ^ 2 * s3_MA j := by
    intro m hm u
    have hiter := s3_conv_iteratedDeriv hB_pos (s3_g_cont t) (s3_g_supp t) m
      s3_psi3_contDiff s3_psi3_hasCompactSupport u
    change |iteratedDeriv m (fun v => ∫ u' : ℝ, B * s3_psi3 (B * (v - u')) * s3_g t u') u| ≤ _
    rw [hiter]
    have hcont_m : Continuous (fun u' : ℝ => |iteratedDeriv m s3_psi3 (B * (u - u'))|) :=
      continuous_abs.comp ((s3_contDiff_iteratedDeriv m s3_psi3_contDiff).continuous.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))
    have hsupp_m : HasCompactSupport (fun u' : ℝ => |iteratedDeriv m s3_psi3 (B * (u - u'))|) := by
      have hs := (s3_hasCompactSupport_iteratedDeriv m s3_psi3_hasCompactSupport).comp_left abs_zero
      have hcomp := hs.comp_homeomorph
        ((Homeomorph.subLeft u).trans (Homeomorph.mulLeft₀ B hB_pos.ne'))
      convert hcomp using 1
      funext u'; simp [Function.comp_def]
    have hint_m : Integrable (fun u' : ℝ => B ^ (m + 1) * |iteratedDeriv m s3_psi3 (B * (u - u'))| * (R : ℝ) ^ 2) volume :=
      ((continuous_const.mul hcont_m).mul continuous_const).integrable_of_hasCompactSupport
        ((hsupp_m.mul_left).mul_right)
    have hle1 : |∫ u' : ℝ, B ^ (m + 1) * iteratedDeriv m s3_psi3 (B * (u - u')) * s3_g t u'| ≤
        ∫ u' : ℝ, B ^ (m + 1) * |iteratedDeriv m s3_psi3 (B * (u - u'))| * (R : ℝ) ^ 2 := by
      calc
        |∫ u' : ℝ, B ^ (m + 1) * iteratedDeriv m s3_psi3 (B * (u - u')) * s3_g t u'|
            ≤ ∫ u' : ℝ, |B ^ (m + 1) * iteratedDeriv m s3_psi3 (B * (u - u')) * s3_g t u'| := by
              simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
                (fun u' : ℝ => B ^ (m + 1) * iteratedDeriv m s3_psi3 (B * (u - u')) * s3_g t u')
        _ ≤ ∫ u' : ℝ, B ^ (m + 1) * |iteratedDeriv m s3_psi3 (B * (u - u'))| * (R : ℝ) ^ 2 := by
              refine MeasureTheory.integral_mono_of_nonneg
                (Filter.Eventually.of_forall fun _ => abs_nonneg _) hint_m
                (Filter.Eventually.of_forall fun u' => ?_)
              dsimp only
              rw [abs_mul, abs_mul, abs_of_pos (pow_pos hB_pos _), abs_of_nonneg (s3_g_nonneg t u')]
              exact mul_le_mul_of_nonneg_left (s3_g_le_Rsq t u') (by positivity)
    have hsub : (∫ u' : ℝ, |iteratedDeriv m s3_psi3 (B * (u - u'))|) =
        B⁻¹ * ∫ y : ℝ, |iteratedDeriv m s3_psi3 y| := by
      have h1 := MeasureTheory.Measure.integral_comp_mul_left
        (g := fun z : ℝ => |iteratedDeriv m s3_psi3 z|) B
      have h2 := MeasureTheory.integral_sub_left_eq_self
        (fun z : ℝ => |iteratedDeriv m s3_psi3 (B * z)|) volume u
      rw [h2, h1, abs_inv, abs_of_pos hB_pos, smul_eq_mul]
    have hcalc : (∫ u' : ℝ, B ^ (m + 1) * |iteratedDeriv m s3_psi3 (B * (u - u'))| * (R : ℝ) ^ 2) =
        B ^ m * (R : ℝ) ^ 2 * ∫ y : ℝ, |iteratedDeriv m s3_psi3 y| := by
      rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul, hsub, pow_succ]
      field_simp [hB_pos.ne']
    have hBm : B ^ m ≤ T ^ j :=
      (pow_le_pow_left₀ hB_pos.le hB_hi m).trans (pow_le_pow_right₀ hT_ge1 hm)
    calc
      |∫ u' : ℝ, B ^ (m + 1) * iteratedDeriv m s3_psi3 (B * (u - u')) * s3_g t u'|
          ≤ B ^ m * (R : ℝ) ^ 2 * ∫ y : ℝ, |iteratedDeriv m s3_psi3 y| := by rw [← hcalc]; exact hle1
      _ ≤ T ^ j * (R : ℝ) ^ 2 * s3_MA j :=
            mul_le_mul (mul_le_mul_of_nonneg_right hBm (sq_nonneg _))
              (s3_MA_ge hm) (MeasureTheory.integral_nonneg (fun _ => abs_nonneg _)) (by positivity)
  have hf_bound : ∀ u : ℝ, |iteratedDeriv j (s3_f B t) u| ≤
      2 ^ j * s3_M1 j * (T ^ j * (R : ℝ) ^ 2 * s3_MA j) := fun u =>
    s3_iteratedDeriv_mul_unif j s3_psi1_contDiff hf1_cd (s3_M1_spec j).1
      (by have := s3_MA_nonneg j; positivity) (s3_M1_spec j).2 hf1_bound u
  have hzero_out : ∀ u : ℝ, u ∉ Set.Icc (1 / 20 : ℝ) 20 → iteratedDeriv j (s3_f B t) u = 0 := by
    intro u hu; by_contra hne
    have hsub_Icc : tsupport (s3_f B t) ⊆ Set.Icc (1 / 20 : ℝ) 20 := by
      refine closure_minimal ?_ isClosed_Icc
      intro y hy; by_contra hnot; exact hy (s3_f_zero_out t hnot)
    exact hu (hsub_Icc (s3_tsupport_iteratedDeriv_subset (s3_f B t) j (subset_tsupport _ hne)))
  have hint_le : ∫ u : ℝ, |iteratedDeriv j (s3_f B t) u| ≤
      20 * (2 ^ j * s3_M1 j * s3_MA j) * T ^ j * (R : ℝ) ^ 2 := by
    have hcont : Continuous (fun u : ℝ => |iteratedDeriv j (s3_f B t) u|) :=
      continuous_abs.comp (s3_contDiff_iteratedDeriv j (s3_f_contDiff hB_pos t)).continuous
    have heq : ∫ u : ℝ, |iteratedDeriv j (s3_f B t) u| =
        ∫ u in Set.Icc (1 / 20 : ℝ) 20, |iteratedDeriv j (s3_f B t) u| := by
      rw [← MeasureTheory.integral_indicator measurableSet_Icc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      by_cases hu : u ∈ Set.Icc (1 / 20 : ℝ) 20
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu]; dsimp only
        rw [hzero_out u hu, abs_zero]
    rw [heq]
    have hM := (s3_M1_spec j).1
    have hA := s3_MA_nonneg j
    calc
      ∫ u in Set.Icc (1 / 20 : ℝ) 20, |iteratedDeriv j (s3_f B t) u|
          ≤ ∫ _u in Set.Icc (1 / 20 : ℝ) 20,
              (2 ^ j * s3_M1 j * (T ^ j * (R : ℝ) ^ 2 * s3_MA j)) :=
            MeasureTheory.setIntegral_mono_on hcont.integrableOn_Icc
              continuous_const.integrableOn_Icc measurableSet_Icc (fun u _ => hf_bound u)
      _ = (20 - 1 / 20) * (2 ^ j * s3_M1 j * (T ^ j * (R : ℝ) ^ 2 * s3_MA j)) := by
            rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
      _ ≤ 20 * (2 ^ j * s3_M1 j * s3_MA j) * T ^ j * (R : ℝ) ^ 2 := by
            have hfac : 0 ≤ 2 ^ j * s3_M1 j * (T ^ j * (R : ℝ) ^ 2 * s3_MA j) := by positivity
            nlinarith
  have hRsq_le : (R : ℝ) ^ 2 ≤ 4 * T ^ 2 * ∫ u : ℝ, s3_f B t u := by
    have hlo := s3_f_L1_lower hT hB_lo hI
    have h1 : (R : ℝ) ^ 2 ≤ (∫ u : ℝ, s3_f B t u) * (4 * T) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * T)).mp hlo
    have hint_nn : 0 ≤ ∫ u : ℝ, s3_f B t u := MeasureTheory.integral_nonneg (s3_f_nonneg hB_pos t)
    nlinarith
  have hTε : (1 : ℝ) ≤ T ^ ε := Real.one_le_rpow hT_ge1 hε.le
  have hM := (s3_M1_spec j).1
  have hA := s3_MA_nonneg j
  have hpi_pos : 0 < (2 * Real.pi) ^ j := by positivity
  have habs_pos : 0 < |ξ| ^ j := pow_pos (abs_pos.mpr hξ) j
  have hint_nn : 0 ≤ ∫ u : ℝ, s3_f B t u := MeasureTheory.integral_nonneg (s3_f_nonneg hB_pos t)
  calc
    ‖gmFourier (fun u => (s3_f B t u : ℂ)) ξ‖
        ≤ (∫ u : ℝ, |iteratedDeriv j (s3_f B t) u|) / (2 * Real.pi * |ξ|) ^ j := hibp
    _ ≤ (20 * (2 ^ j * s3_M1 j * s3_MA j) * T ^ j * (R : ℝ) ^ 2) / ((2 * Real.pi) ^ j * |ξ| ^ j) := by
          rw [mul_pow]; exact div_le_div_of_nonneg_right hint_le (by positivity)
    _ ≤ (20 * (2 ^ j * s3_M1 j * s3_MA j) * T ^ j * (4 * T ^ 2 * ∫ u : ℝ, s3_f B t u)) /
          ((2 * Real.pi) ^ j * |ξ| ^ j) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hRsq_le (by positivity)
    _ = (80 * (2 ^ j * s3_M1 j * s3_MA j) / (2 * Real.pi) ^ j) *
          (T / |ξ|) ^ j * (T ^ 2 * ∫ u : ℝ, s3_f B t u) := by
          rw [div_pow]; field_simp [hpi_pos.ne', habs_pos.ne']; ring
    _ ≤ s3_K_fn j ε * T ^ ε * (T / |ξ|) ^ j * (T ^ 2 * ∫ u : ℝ, s3_f B t u) := by
          have hK_ge : 80 * (2 ^ j * s3_M1 j * s3_MA j) / (2 * Real.pi) ^ j ≤ s3_K_fn j ε * T ^ ε := by
            have hK1 : 80 * (2 ^ j * s3_M1 j * s3_MA j) / (2 * Real.pi) ^ j ≤ s3_K_fn j ε := by
              unfold s3_K_fn; linarith
            have hKpos : 0 ≤ s3_K_fn j ε := (s3_K_fn_pos j ε hε).le
            nlinarith
          have hfac : 0 ≤ (T / |ξ|) ^ j * (T ^ 2 * ∫ u : ℝ, s3_f B t u) := by positivity
          calc
            (80 * (2 ^ j * s3_M1 j * s3_MA j) / (2 * Real.pi) ^ j) *
                (T / |ξ|) ^ j * (T ^ 2 * ∫ u : ℝ, s3_f B t u)
                = (80 * (2 ^ j * s3_M1 j * s3_MA j) / (2 * Real.pi) ^ j) *
                    ((T / |ξ|) ^ j * (T ^ 2 * ∫ u : ℝ, s3_f B t u)) := by ring
            _ ≤ (s3_K_fn j ε * T ^ ε) * ((T / |ξ|) ^ j * (T ^ 2 * ∫ u : ℝ, s3_f B t u)) :=
                  mul_le_mul_of_nonneg_right hK_ge hfac
            _ = s3_K_fn j ε * T ^ ε * (T / |ξ|) ^ j * (T ^ 2 * ∫ u : ℝ, s3_f B t u) := by ring

lemma s3_f_L1_le {B : ℝ} (hB : 0 < B) {R : ℕ} (t : Fin R → ℝ) :
    ∫ u : ℝ, s3_f B t u ≤ 4 * ∫ u' in Set.Icc (1 / 10 : ℝ) 10, ‖gmR t u'‖ ^ 2 := by
  let K : ℝ → ℝ → ℝ := fun u u' => B * s3_psi3 (B * (u - u')) * s3_g t u'
  have hK_cont : Continuous (fun p : ℝ × ℝ => K p.1 p.2) := by
    dsimp only [K]; have h3 := s3_psi3_contDiff.continuous; have hg := s3_g_cont t; fun_prop
  have hK_supp : HasCompactSupport (fun p : ℝ × ℝ => K p.1 p.2) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Set.Icc (1 / 10 - 2 / B) (10 + 2 / B) ×ˢ Set.Icc (1 / 10 : ℝ) 10)) ?_
    rintro ⟨u, u'⟩ hne; by_contra hnot; apply hne; dsimp only [K]
    by_cases h2 : u' ∈ Set.Icc (1 / 10 : ℝ) 10
    · by_cases h1 : u ∈ Set.Icc (1 / 10 - 2 / B) (10 + 2 / B)
      · exact (hnot ⟨h1, h2⟩).elim
      · have habs : 2 ≤ |B * (u - u')| := by
          rw [abs_mul, abs_of_pos hB]
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at h1
          have hd : 2 / B ≤ |u - u'| := by
            rcases h1 with ha | hb
            · exact le_trans (by linarith [h2.1] : 2 / B ≤ -(u - u')) (neg_le_abs _)
            · exact le_trans (by linarith [h2.2] : 2 / B ≤ u - u') (le_abs_self _)
          calc (2 : ℝ) = B * (2 / B) := by field_simp [hB.ne']
            _ ≤ B * |u - u'| := mul_le_mul_of_nonneg_left hd hB.le
        rw [s3_psi3_eq_zero_of_abs_ge habs]; ring
    · unfold s3_g; rw [s3_psi2_eq_zero_of_not_mem_Ioo (fun h => h2 ⟨h.1.le, h.2.le⟩)]; ring
  have hK_int : Integrable (fun p : ℝ × ℝ => K p.1 p.2) (volume.prod volume) :=
    hK_cont.integrable_of_hasCompactSupport hK_supp
  have hle1 : ∫ u : ℝ, s3_f B t u ≤ ∫ u : ℝ, s3_f1 B t u := by
    refine MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall (s3_f_nonneg hB t))
      hK_int.integral_prod_left
      (Filter.Eventually.of_forall fun u => ?_)
    unfold s3_f; nlinarith [s3_psi1_le_one u, s3_f1_nonneg hB t u]
  have hswap : ∫ u : ℝ, s3_f1 B t u = (∫ y : ℝ, s3_psi3 y) * ∫ u' : ℝ, s3_g t u' := by
    change (∫ u : ℝ, ∫ u' : ℝ, K u u') = _
    rw [MeasureTheory.integral_integral_swap hK_int]
    have hinner : ∀ u' : ℝ, (∫ u : ℝ, K u u') = (∫ y : ℝ, s3_psi3 y) * s3_g t u' := by
      intro u'; dsimp only [K]
      rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]
      have h1 := MeasureTheory.Measure.integral_comp_mul_left (g := s3_psi3) B
      have h2 := MeasureTheory.integral_sub_right_eq_self (μ := volume) (fun z : ℝ => s3_psi3 (B * z)) u'
      rw [h2, h1, abs_inv, abs_of_pos hB, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
    simp_rw [hinner]
    rw [MeasureTheory.integral_const_mul]
  have hg_le : ∫ u' : ℝ, s3_g t u' ≤ ∫ u' in Set.Icc (1 / 10 : ℝ) 10, ‖gmR t u'‖ ^ 2 := by
    have heq : ∫ u' : ℝ, s3_g t u' = ∫ u' in Set.Icc (1 / 10 : ℝ) 10, s3_g t u' := by
      rw [← MeasureTheory.integral_indicator measurableSet_Icc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u' => ?_)
      by_cases hu : u' ∈ Set.Icc (1 / 10 : ℝ) 10
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu]
        unfold s3_g; rw [s3_psi2_eq_zero_of_not_mem_Ioo (fun h => hu ⟨h.1.le, h.2.le⟩), zero_mul]
    rw [heq]
    have hcR : ContinuousOn (fun u' : ℝ => ‖gmR t u'‖ ^ 2) (Set.Icc (1 / 10 : ℝ) 10) := by
      have h1 := (continuous_norm.comp (s3_gmR_continuousOn_pos t (by norm_num : (0 : ℝ) < 1 / 20))).pow 2
      refine h1.continuousOn.congr (fun u' hu' => ?_)
      dsimp only [Function.comp_def, Pi.pow_apply]
      rw [max_eq_left (by linarith [hu'.1])]
    refine MeasureTheory.setIntegral_mono_on (s3_g_cont t).integrableOn_Icc
      hcR.integrableOn_Icc measurableSet_Icc (fun u' _ => ?_)
    unfold s3_g; nlinarith [s3_psi2_le_one u', sq_nonneg (‖gmR t u'‖)]
  have hg_nn : 0 ≤ ∫ u' : ℝ, s3_g t u' := MeasureTheory.integral_nonneg (s3_g_nonneg t)
  calc
    ∫ u : ℝ, s3_f B t u ≤ ∫ u : ℝ, s3_f1 B t u := hle1
    _ = (∫ y : ℝ, s3_psi3 y) * ∫ u' : ℝ, s3_g t u' := hswap
    _ ≤ 4 * ∫ u' in Set.Icc (1 / 10 : ℝ) 10, ‖gmR t u'‖ ^ 2 :=
          mul_le_mul s3_psi3_integral_le_four hg_le hg_nn (by norm_num)

lemma s3_f_L2_le {B : ℝ} (hB : 0 < B) {R : ℕ} (t : Fin R → ℝ) :
    ∫ u : ℝ, (s3_f B t u) ^ 2 ≤ 16 * ∫ u' in Set.Icc (1 / 10 : ℝ) 10, ‖gmR t u'‖ ^ 4 := by
  have hcs_pt : ∀ u : ℝ, (s3_f1 B t u) ^ 2 ≤
      4 * ∫ u' : ℝ, B * s3_psi3 (B * (u - u')) * (s3_g t u') ^ 2 := by
    intro u
    let p : ℝ → ℝ := fun u' => Real.sqrt (B * s3_psi3 (B * (u - u')))
    let q : ℝ → ℝ := fun u' => Real.sqrt (B * s3_psi3 (B * (u - u'))) * s3_g t u'
    have hp_sq : (fun u' => p u' ^ 2) = fun u' => B * s3_psi3 (B * (u - u')) := by
      funext u'; dsimp only [p]; exact Real.sq_sqrt (mul_nonneg hB.le (s3_psi3_nonneg _))
    have hq_sq : (fun u' => q u' ^ 2) = fun u' => B * s3_psi3 (B * (u - u')) * (s3_g t u') ^ 2 := by
      funext u'; dsimp only [q]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hB.le (s3_psi3_nonneg _))]
    have hpq : (fun u' => p u' * q u') = fun u' => B * s3_psi3 (B * (u - u')) * s3_g t u' := by
      funext u'; dsimp only [p, q]
      rw [← mul_assoc, Real.mul_self_sqrt (mul_nonneg hB.le (s3_psi3_nonneg _))]
    have hsupp_ker : HasCompactSupport (fun u' : ℝ => B * s3_psi3 (B * (u - u'))) := by
      have h1 := s3_psi3_hasCompactSupport.comp_homeomorph
        ((Homeomorph.subLeft u).trans (Homeomorph.mulLeft₀ B hB.ne'))
      exact h1.mul_left
    have hcont_ker : Continuous (fun u' : ℝ => B * s3_psi3 (B * (u - u'))) :=
      continuous_const.mul (s3_psi3_contDiff.continuous.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))
    have hp2_int : Integrable (fun u' => p u' ^ 2) volume := by
      rw [hp_sq]; exact hcont_ker.integrable_of_hasCompactSupport hsupp_ker
    have hq2_int : Integrable (fun u' => q u' ^ 2) volume := by
      rw [hq_sq]
      have hgs2 : HasCompactSupport (fun u' : ℝ => (s3_g t u') ^ 2) :=
        (s3_g_supp t).comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)
      exact (hcont_ker.mul ((s3_g_cont t).pow 2)).integrable_of_hasCompactSupport hgs2.mul_left
    have hpq_int : Integrable (fun u' => p u' * q u') volume := by
      rw [hpq]
      exact (hcont_ker.mul (s3_g_cont t)).integrable_of_hasCompactSupport (s3_g_supp t).mul_left
    have hcs := s3_integral_cauchy_schwarz hp2_int hq2_int hpq_int
    rw [hpq, hp_sq, hq_sq] at hcs
    have hker_eq : (∫ u' : ℝ, B * s3_psi3 (B * (u - u'))) = ∫ y : ℝ, s3_psi3 y := by
      rw [MeasureTheory.integral_const_mul]
      have h1 := MeasureTheory.Measure.integral_comp_mul_left (g := s3_psi3) B
      have h2 := MeasureTheory.integral_sub_left_eq_self (fun z : ℝ => s3_psi3 (B * z)) volume u
      rw [h2, h1, abs_inv, abs_of_pos hB, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
    rw [hker_eq] at hcs
    have hint_nn : 0 ≤ ∫ u' : ℝ, B * s3_psi3 (B * (u - u')) * (s3_g t u') ^ 2 :=
      MeasureTheory.integral_nonneg (fun u' => mul_nonneg (mul_nonneg hB.le (s3_psi3_nonneg _)) (sq_nonneg _))
    calc
      (s3_f1 B t u) ^ 2 ≤ (∫ y : ℝ, s3_psi3 y) * ∫ u' : ℝ, B * s3_psi3 (B * (u - u')) * (s3_g t u') ^ 2 := hcs
      _ ≤ 4 * ∫ u' : ℝ, B * s3_psi3 (B * (u - u')) * (s3_g t u') ^ 2 :=
            mul_le_mul_of_nonneg_right s3_psi3_integral_le_four hint_nn
  let K2 : ℝ → ℝ → ℝ := fun u u' => B * s3_psi3 (B * (u - u')) * (s3_g t u') ^ 2
  have hK2_cont : Continuous (fun p : ℝ × ℝ => K2 p.1 p.2) := by
    dsimp only [K2]; have h3 := s3_psi3_contDiff.continuous; have hg := s3_g_cont t; fun_prop
  have hK2_supp : HasCompactSupport (fun p : ℝ × ℝ => K2 p.1 p.2) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Set.Icc (1 / 10 - 2 / B) (10 + 2 / B) ×ˢ Set.Icc (1 / 10 : ℝ) 10)) ?_
    rintro ⟨u, u'⟩ hne; by_contra hnot; apply hne; dsimp only [K2]
    by_cases h2 : u' ∈ Set.Icc (1 / 10 : ℝ) 10
    · by_cases h1 : u ∈ Set.Icc (1 / 10 - 2 / B) (10 + 2 / B)
      · exact (hnot ⟨h1, h2⟩).elim
      · have habs : 2 ≤ |B * (u - u')| := by
          rw [abs_mul, abs_of_pos hB]
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at h1
          have hd : 2 / B ≤ |u - u'| := by
            rcases h1 with ha | hb
            · exact le_trans (by linarith [h2.1] : 2 / B ≤ -(u - u')) (neg_le_abs _)
            · exact le_trans (by linarith [h2.2] : 2 / B ≤ u - u') (le_abs_self _)
          calc (2 : ℝ) = B * (2 / B) := by field_simp [hB.ne']
            _ ≤ B * |u - u'| := mul_le_mul_of_nonneg_left hd hB.le
        rw [s3_psi3_eq_zero_of_abs_ge habs]; ring
    · unfold s3_g; rw [s3_psi2_eq_zero_of_not_mem_Ioo (fun h => h2 ⟨h.1.le, h.2.le⟩)]; ring
  have hK2_int : Integrable (fun p : ℝ × ℝ => K2 p.1 p.2) (volume.prod volume) :=
    hK2_cont.integrable_of_hasCompactSupport hK2_supp
  have hle1 : ∫ u : ℝ, (s3_f B t u) ^ 2 ≤ 4 * ∫ u : ℝ, ∫ u' : ℝ, K2 u u' := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (hK2_int.integral_prod_left.const_mul 4)
      (Filter.Eventually.of_forall fun u => ?_)
    have hsq : (s3_f B t u) ^ 2 ≤ (s3_f1 B t u) ^ 2 := by
      unfold s3_f; rw [mul_pow]
      have h1 : s3_psi1 u ^ 2 ≤ 1 := by nlinarith [s3_psi1_nonneg u, s3_psi1_le_one u]
      nlinarith [sq_nonneg (s3_f1 B t u)]
    exact hsq.trans (hcs_pt u)
  have hswap : ∫ u : ℝ, ∫ u' : ℝ, K2 u u' = (∫ y : ℝ, s3_psi3 y) * ∫ u' : ℝ, (s3_g t u') ^ 2 := by
    rw [MeasureTheory.integral_integral_swap hK2_int]
    have hinner : ∀ u' : ℝ, (∫ u : ℝ, K2 u u') = (∫ y : ℝ, s3_psi3 y) * (s3_g t u') ^ 2 := by
      intro u'; dsimp only [K2]
      rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]
      have h1 := MeasureTheory.Measure.integral_comp_mul_left (g := s3_psi3) B
      have h2 := MeasureTheory.integral_sub_right_eq_self (μ := volume) (fun z : ℝ => s3_psi3 (B * z)) u'
      rw [h2, h1, abs_inv, abs_of_pos hB, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
    simp_rw [hinner]
    rw [MeasureTheory.integral_const_mul]
  have hg2_le : ∫ u' : ℝ, (s3_g t u') ^ 2 ≤ ∫ u' in Set.Icc (1 / 10 : ℝ) 10, ‖gmR t u'‖ ^ 4 := by
    have heq : ∫ u' : ℝ, (s3_g t u') ^ 2 = ∫ u' in Set.Icc (1 / 10 : ℝ) 10, (s3_g t u') ^ 2 := by
      rw [← MeasureTheory.integral_indicator measurableSet_Icc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u' => ?_)
      by_cases hu : u' ∈ Set.Icc (1 / 10 : ℝ) 10
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu]; dsimp only
        unfold s3_g; rw [s3_psi2_eq_zero_of_not_mem_Ioo (fun h => hu ⟨h.1.le, h.2.le⟩)]; ring
    rw [heq]
    have hcR4 : ContinuousOn (fun u' : ℝ => ‖gmR t u'‖ ^ 4) (Set.Icc (1 / 10 : ℝ) 10) := by
      have h1 := (continuous_norm.comp (s3_gmR_continuousOn_pos t (by norm_num : (0 : ℝ) < 1 / 20))).pow 4
      refine h1.continuousOn.congr (fun u' hu' => ?_)
      dsimp only [Function.comp_def, Pi.pow_apply]
      rw [max_eq_left (by linarith [hu'.1])]
    refine MeasureTheory.setIntegral_mono_on ((s3_g_cont t).pow 2).integrableOn_Icc
      hcR4.integrableOn_Icc measurableSet_Icc (fun u' _ => ?_)
    unfold s3_g; rw [mul_pow]
    have h1 : s3_psi2 u' ^ 2 ≤ 1 := by nlinarith [s3_psi2_nonneg u', s3_psi2_le_one u']
    have h4 : (‖gmR t u'‖ ^ 2) ^ 2 = ‖gmR t u'‖ ^ 4 := by ring
    rw [h4]
    nlinarith [pow_nonneg (norm_nonneg (gmR t u')) 4]
  have hg2_nn : 0 ≤ ∫ u' : ℝ, (s3_g t u') ^ 2 := MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  calc
    ∫ u : ℝ, (s3_f B t u) ^ 2 ≤ 4 * ((∫ y : ℝ, s3_psi3 y) * ∫ u' : ℝ, (s3_g t u') ^ 2) := by
          rw [← hswap]; exact hle1
    _ ≤ 4 * (4 * ∫ u' in Set.Icc (1 / 10 : ℝ) 10, ‖gmR t u'‖ ^ 4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul s3_psi3_integral_le_four hg2_le hg2_nn (by norm_num))
            (by norm_num)
    _ = 16 * ∫ u' in Set.Icc (1 / 10 : ℝ) 10, ‖gmR t u'‖ ^ 4 := by ring

-- Section E: On-locus bound for gmIm, affine-sum reduction, and s3_refined_bound

lemma s3_Tη_div_N_le {N : ℕ} {η : ℝ} (hN : 10000 ≤ N) (hη : 0 < η) (hη_le : η ≤ 1 / 100) :
    ((N : ℝ) ^ ((6 : ℝ) / 5)) ^ η / (N : ℝ) ≤ 1 / 100 := by
  have hN_ge : (10000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hpow : ((N : ℝ) ^ ((6 : ℝ) / 5)) ^ η = (N : ℝ) ^ ((6 : ℝ) / 5 * η) := by
    rw [← Real.rpow_mul hN_pos.le]
  have hle_sqrt : (N : ℝ) ^ ((6 : ℝ) / 5 * η) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  have hsqrt_ge : (100 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have : Real.sqrt (100 ^ 2 : ℝ) ≤ Real.sqrt (N : ℝ) :=
      Real.sqrt_le_sqrt (by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := by linarith
  rw [hpow]
  calc
    (N : ℝ) ^ ((6 : ℝ) / 5 * η) / (N : ℝ)
        ≤ Real.sqrt (N : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hle_sqrt hN_pos.le
    _ = 1 / Real.sqrt (N : ℝ) := by
          have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
          field_simp [hsqrt_pos.ne', hN_pos.ne']
          linarith
    _ ≤ 1 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt_ge

lemma s3_norm_gmIm_le_off_locus {N R : ℕ} {η Ck : ℝ} {t : Fin R → ℝ}
    {m₁ m₂ m₃ : ℤ}
    (hN : 10000 ≤ N) (hη : 0 < η) (hη_le : η ≤ 1 / 100)
    (hm12 : |m₁| ≤ |m₂|) (hm3_big : 10 * |m₂| < |m₃|)
    (hCk : ∀ (v₁ v₂ : ℝ), v₁ ∈ Set.Icc (1 / 5 : ℝ) 5 → v₂ ∈ Set.Icc (1 / 5 : ℝ) 5 →
      let ω : ℝ := (N : ℝ) * ((m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂ + (m₃ : ℝ))
      ω ≠ 0 → ‖s3_K N m₁ m₂ m₃ v₁ v₂‖ ≤ Ck / |ω| ^ (Nat.ceil (10 / η)))
    (hCk_nn : 0 ≤ Ck) :
    let T : ℝ := (N : ℝ) ^ ((6 : ℝ) / 5)
    ‖gmIm N t m₁ m₂ m₃‖ ≤ 25 * (N : ℝ) ^ 3 * (Ck / T ^ 10) * (R : ℝ) ^ 3 := by
  intro T
  have hN_ge : (10000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hT_ge2 : (2 : ℝ) ≤ T := by
    calc (2 : ℝ) ≤ (N : ℝ) := by linarith
      _ = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (N : ℝ) ^ ((6 : ℝ) / 5) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hT_pos : 0 < T := by linarith
  have hTη_div_N := s3_Tη_div_N_le hN hη hη_le
  let k : ℕ := Nat.ceil (10 / η)
  have hk_eta : (10 : ℝ) ≤ (k : ℝ) * η := (div_le_iff₀ hη).mp (Nat.le_ceil (10 / η))
  have hT_k_ge : T ^ 10 ≤ (T ^ η) ^ k := by
    calc T ^ 10 = T ^ (10 : ℝ) := (Real.rpow_natCast T 10).symm
      _ ≤ T ^ ((k : ℝ) * η) := Real.rpow_le_rpow_of_exponent_le (by linarith) hk_eta
      _ = (T ^ η) ^ (k : ℝ) := by rw [mul_comm, Real.rpow_mul hT_pos.le]
      _ = (T ^ η) ^ k := Real.rpow_natCast (T ^ η) k
  rw [s3_gmIm_eq_double_integral, norm_mul, norm_pow, Complex.norm_natCast]
  have hinner_le : ∀ v₁ ∈ Set.Icc (1 / 5 : ℝ) 5,
      ‖∫ v₂ in Set.Icc (1 / 5 : ℝ) 5,
        s3_K N m₁ m₂ m₃ v₁ v₂ * gmR t v₁ * gmR t (v₂ / v₁) * gmR t (1 / v₂)‖ ≤
        5 * ((Ck / T ^ 10) * (R : ℝ) ^ 3) := by
    intro v₁ hv₁
    have hpt : ∀ v₂ ∈ Set.Icc (1 / 5 : ℝ) 5,
        ‖s3_K N m₁ m₂ m₃ v₁ v₂ * gmR t v₁ * gmR t (v₂ / v₁) * gmR t (1 / v₂)‖ ≤
          (Ck / T ^ 10) * (R : ℝ) ^ 3 := by
      intro v₂ hv₂
      have hm_le_r : |(m₁ : ℝ)| ≤ |(m₂ : ℝ)| := by exact_mod_cast hm12
      have hm3_r : 10 * |(m₂ : ℝ)| + 1 ≤ |(m₃ : ℝ)| := by exact_mod_cast (by omega : 10 * |m₂| + 1 ≤ |m₃|)
      have hlin_ge : (1 : ℝ) ≤ |(m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂ + (m₃ : ℝ)| := by
        have h12 : |(m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂| ≤ 10 * |(m₂ : ℝ)| := by
          calc |(m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂|
              ≤ |(m₁ : ℝ) * v₁| + |(m₂ : ℝ) * v₂| := abs_add_le _ _
            _ = |(m₁ : ℝ)| * v₁ + |(m₂ : ℝ)| * v₂ := by
                  rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < v₁ by linarith [hv₁.1]),
                    abs_of_pos (show (0 : ℝ) < v₂ by linarith [hv₂.1])]
            _ ≤ |(m₂ : ℝ)| * 5 + |(m₂ : ℝ)| * 5 := by
                  nlinarith [abs_nonneg (m₁ : ℝ), abs_nonneg (m₂ : ℝ), hv₁.2, hv₂.2]
            _ = 10 * |(m₂ : ℝ)| := by ring
        have hrev : |(m₃ : ℝ)| - |(m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂| ≤
            |(m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂ + (m₃ : ℝ)| := by
          have := abs_sub_abs_le_abs_sub (m₃ : ℝ) (-((m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂))
          rw [abs_neg, sub_neg_eq_add, add_comm (m₃ : ℝ)] at this
          exact this
        linarith
      let ω : ℝ := (N : ℝ) * ((m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂ + (m₃ : ℝ))
      have hω_ge : T ^ η ≤ |ω| := by
        have h1 : T ^ η ≤ (N : ℝ) := by
          have := (div_le_iff₀ hN_pos).mp hTη_div_N
          linarith
        dsimp only [ω]
        rw [abs_mul, abs_of_pos hN_pos]
        nlinarith
      have hω_ne : ω ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hω_ge
        linarith [Real.rpow_pos_of_pos hT_pos η]
      have hK_le : ‖s3_K N m₁ m₂ m₃ v₁ v₂‖ ≤ Ck / T ^ 10 := by
        have h1 := hCk v₁ v₂ hv₁ hv₂ hω_ne
        have hpow : T ^ 10 ≤ |ω| ^ k :=
          hT_k_ge.trans (pow_le_pow_left₀ (Real.rpow_nonneg hT_pos.le η) hω_ge k)
        exact h1.trans (div_le_div_of_nonneg_left hCk_nn (by positivity) hpow)
      rw [norm_mul, norm_mul, norm_mul]
      have hR1 := s3_norm_gmR_le t v₁
      have hR2 := s3_norm_gmR_le t (v₂ / v₁)
      have hR3 := s3_norm_gmR_le t (1 / v₂)
      have hR3p : ‖gmR t v₁‖ * ‖gmR t (v₂ / v₁)‖ * ‖gmR t (1 / v₂)‖ ≤ (R : ℝ) ^ 3 := by
        have h12 : ‖gmR t v₁‖ * ‖gmR t (v₂ / v₁)‖ ≤ (R : ℝ) ^ 2 := by
          rw [pow_two]; exact mul_le_mul hR1 hR2 (norm_nonneg _) (Nat.cast_nonneg R)
        calc ‖gmR t v₁‖ * ‖gmR t (v₂ / v₁)‖ * ‖gmR t (1 / v₂)‖
            ≤ (R : ℝ) ^ 2 * (R : ℝ) := mul_le_mul h12 hR3 (norm_nonneg _) (sq_nonneg _)
          _ = (R : ℝ) ^ 3 := by ring
      calc
        ‖s3_K N m₁ m₂ m₃ v₁ v₂‖ * ‖gmR t v₁‖ * ‖gmR t (v₂ / v₁)‖ * ‖gmR t (1 / v₂)‖
            = ‖s3_K N m₁ m₂ m₃ v₁ v₂‖ * (‖gmR t v₁‖ * ‖gmR t (v₂ / v₁)‖ * ‖gmR t (1 / v₂)‖) := by ring
        _ ≤ (Ck / T ^ 10) * (R : ℝ) ^ 3 :=
              mul_le_mul hK_le hR3p (by positivity) (by positivity)
    calc
      ‖∫ v₂ in Set.Icc (1 / 5 : ℝ) 5,
          s3_K N m₁ m₂ m₃ v₁ v₂ * gmR t v₁ * gmR t (v₂ / v₁) * gmR t (1 / v₂)‖
          ≤ ((Ck / T ^ 10) * (R : ℝ) ^ 3) * volume.real (Set.Icc (1 / 5 : ℝ) 5) :=
            MeasureTheory.norm_setIntegral_le_of_norm_le_const
              (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hpt
      _ ≤ 5 * ((Ck / T ^ 10) * (R : ℝ) ^ 3) := by
            rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
            have hfac : 0 ≤ (Ck / T ^ 10) * (R : ℝ) ^ 3 := by positivity
            nlinarith
  have houter := MeasureTheory.norm_setIntegral_le_of_norm_le_const
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hinner_le
  rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)] at houter
  have houter2 : ‖∫ v₁ in Set.Icc (1 / 5 : ℝ) 5,
      ∫ v₂ in Set.Icc (1 / 5 : ℝ) 5,
        s3_K N m₁ m₂ m₃ v₁ v₂ * gmR t v₁ * gmR t (v₂ / v₁) * gmR t (1 / v₂)‖ ≤
      25 * ((Ck / T ^ 10) * (R : ℝ) ^ 3) := by
    have hfac : 0 ≤ (Ck / T ^ 10) * (R : ℝ) ^ 3 := by positivity
    nlinarith
  calc
    (N : ℝ) ^ 3 * ‖∫ v₁ in Set.Icc (1 / 5 : ℝ) 5,
        ∫ v₂ in Set.Icc (1 / 5 : ℝ) 5,
          s3_K N m₁ m₂ m₃ v₁ v₂ * gmR t v₁ * gmR t (v₂ / v₁) * gmR t (1 / v₂)‖
        ≤ (N : ℝ) ^ 3 * (25 * ((Ck / T ^ 10) * (R : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left houter2 (by positivity)
    _ = 25 * (N : ℝ) ^ 3 * (Ck / T ^ 10) * (R : ℝ) ^ 3 := by ring

set_option maxHeartbeats 400000 in
lemma s3_inner_v2_integral_continuousOn (N : ℕ) {R : ℕ} (t : Fin R → ℝ) (m₁ m₂ m₃ : ℤ) :
    ContinuousOn
      (fun v₁ => ‖∫ v₂ in Set.Icc (1 / 5 : ℝ) 5,
        s3_K N m₁ m₂ m₃ v₁ v₂ * gmR t v₁ * gmR t (v₂ / v₁) * gmR t (1 / v₂)‖)
      (Set.Icc (1 / 5 : ℝ) 5) := by
  have hK_cont_prod : Continuous (fun p : ℝ × ℝ => s3_K N m₁ m₂ m₃ p.1 p.2) :=
    s3_K_continuous N m₁ m₂ m₃
  let Gv : ℝ → ℝ → ℂ := fun v₁ v₂ =>
    s3_K N m₁ m₂ m₃ v₁ v₂ * gmR t (max v₁ (1 / 10)) *
      gmR t (max (v₂ / max v₁ (1 / 10)) (1 / 50)) * gmR t (1 / max v₂ (1 / 10))
  have hGv_cont : Continuous (fun p : ℝ × ℝ => Gv p.1 p.2) := by
    dsimp only [Gv]
    have hR10 := s3_gmR_continuousOn_pos t (by norm_num : (0 : ℝ) < 1 / 10)
    have hR50 := s3_gmR_continuousOn_pos t (by norm_num : (0 : ℝ) < 1 / 50)
    have hRinv : Continuous (fun v : ℝ => gmR t (1 / max v (1 / 10))) := by
      have heq : (fun v : ℝ => gmR t (1 / max v (1 / 10))) =
          fun v : ℝ => starRingEnd ℂ (gmR t (max v (1 / 10))) :=
        funext fun v => s3_gmR_inv t (lt_of_lt_of_le (by norm_num) (le_max_right v _))
      rw [heq]; exact Complex.continuous_conj.comp hR10
    have hpos1 : ∀ p : ℝ × ℝ, max p.1 (1 / 10 : ℝ) ≠ 0 :=
      fun p => (lt_of_lt_of_le (by norm_num) (le_max_right p.1 _)).ne'
    have hRdiv : Continuous (fun p : ℝ × ℝ => gmR t (max (p.2 / max p.1 (1 / 10 : ℝ)) (1 / 50))) :=
      hR50.comp (continuous_snd.div (continuous_fst.max continuous_const) hpos1)
    exact ((hK_cont_prod.mul (hR10.comp continuous_fst)).mul hRdiv).mul (hRinv.comp continuous_snd)
  have hint_Gv_cont : Continuous (fun v₁ : ℝ => ∫ v₂ in Set.Icc (1 / 5 : ℝ) 5, Gv v₁ v₂) := by
    refine continuous_of_dominated (bound := fun _ => 13 * (R : ℝ) ^ 3) ?_ ?_ ?_ ?_
    · intro v₁
      exact (hGv_cont.comp (f := fun v₂ : ℝ => (v₁, v₂))
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro v₁; refine Filter.Eventually.of_forall (fun v₂ => ?_)
      dsimp only [Gv]; rw [norm_mul, norm_mul, norm_mul]
      have h12 : ‖gmR t (max v₁ (1 / 10))‖ * ‖gmR t (max (v₂ / max v₁ (1 / 10)) (1 / 50))‖ ≤ (R : ℝ) ^ 2 := by
        rw [pow_two]; exact mul_le_mul (s3_norm_gmR_le t _) (s3_norm_gmR_le t _)
          (norm_nonneg _) (Nat.cast_nonneg R)
      have h123 : ‖gmR t (max v₁ (1 / 10))‖ * ‖gmR t (max (v₂ / max v₁ (1 / 10)) (1 / 50))‖ *
          ‖gmR t (1 / max v₂ (1 / 10))‖ ≤ (R : ℝ) ^ 3 := by
        calc _ ≤ (R : ℝ) ^ 2 * (R : ℝ) :=
              mul_le_mul h12 (s3_norm_gmR_le t _) (norm_nonneg _) (sq_nonneg _)
          _ = (R : ℝ) ^ 3 := by ring
      calc
        ‖s3_K N m₁ m₂ m₃ v₁ v₂‖ * ‖gmR t (max v₁ (1 / 10))‖ *
            ‖gmR t (max (v₂ / max v₁ (1 / 10)) (1 / 50))‖ * ‖gmR t (1 / max v₂ (1 / 10))‖
            = ‖s3_K N m₁ m₂ m₃ v₁ v₂‖ * (‖gmR t (max v₁ (1 / 10))‖ *
                ‖gmR t (max (v₂ / max v₁ (1 / 10)) (1 / 50))‖ * ‖gmR t (1 / max v₂ (1 / 10))‖) := by ring
        _ ≤ 13 * (R : ℝ) ^ 3 := mul_le_mul (s3_norm_K_le N m₁ m₂ m₃ v₁ v₂) h123 (by positivity) (by norm_num)
    · exact continuous_const.integrableOn_Icc
    · refine Filter.Eventually.of_forall (fun v₂ =>
        hGv_cont.comp (f := fun v₁ : ℝ => (v₁, v₂)) (continuous_id.prodMk continuous_const))
  refine (continuous_norm.comp hint_Gv_cont).continuousOn.congr (fun v₁ hv₁ => ?_)
  dsimp only [Function.comp_def]
  refine congrArg norm ?_
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun v₂ hv₂ => ?_)
  dsimp only [Gv]
  have h1 : max v₁ (1 / 10 : ℝ) = v₁ := max_eq_left (by linarith [hv₁.1])
  have h2 : max v₂ (1 / 10 : ℝ) = v₂ := max_eq_left (by linarith [hv₂.1])
  have h3 : max (v₂ / v₁) (1 / 50 : ℝ) = v₂ / v₁ := by
    apply max_eq_left
    rw [le_div_iff₀ (by linarith [hv₁.1])]; linarith [hv₁.2, hv₂.1]
  rw [h1, h2, h3]

set_option maxHeartbeats 600000 in
lemma s3_norm_gmIm_le_smoothed {N R M₂ : ℕ} {η Ck : ℝ} {t : Fin R → ℝ}
    {m₁ m₂ m₃ : ℤ}
    (hN : 10000 ≤ N) (hη : 0 < η) (hη_le : η ≤ 1 / 100)
    (hM₂_ge : 1 ≤ M₂) (hm₂_ge : (M₂ : ℤ) ≤ |m₂|)
    (hCk : ∀ (v₁ v₂ : ℝ), v₁ ∈ Set.Icc (1 / 5 : ℝ) 5 → v₂ ∈ Set.Icc (1 / 5 : ℝ) 5 →
      let ω : ℝ := (N : ℝ) * ((m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂ + (m₃ : ℝ))
      ω ≠ 0 → ‖s3_K N m₁ m₂ m₃ v₁ v₂‖ ≤ Ck / |ω| ^ (Nat.ceil (10 / η)))
    (hCk_nn : 0 ≤ Ck) :
    let T : ℝ := (N : ℝ) ^ ((6 : ℝ) / 5)
    let B : ℝ := (N : ℝ) * (M₂ : ℝ) / (5 * T ^ η)
    ‖gmIm N t m₁ m₂ m₃‖ ≤
      13 * Real.sqrt 5 * ((N : ℝ) ^ 3 / B) *
        (∫ v₁ in Set.Icc (1 / 5 : ℝ) 5,
          ‖gmR t v₁‖ *
            Real.sqrt (s3_f B t (((m₁ : ℝ) * v₁ + (m₃ : ℝ)) / (-(m₂ : ℝ) * v₁))) *
            Real.sqrt (s3_f B t (((m₁ : ℝ) * v₁ + (m₃ : ℝ)) / (-(m₂ : ℝ))))) +
      25 * (N : ℝ) ^ 3 * (Ck / T ^ 10) * (R : ℝ) ^ 3 := by
  intro T B
  have hN_ge : (10000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hT_ge2 : (2 : ℝ) ≤ T := by
    calc (2 : ℝ) ≤ (N : ℝ) := by linarith
      _ = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (N : ℝ) ^ ((6 : ℝ) / 5) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hT_pos : 0 < T := by linarith
  have hTη_pos : 0 < T ^ η := Real.rpow_pos_of_pos hT_pos η
  have hM₂_pos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM₂_ge1 : (1 : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM₂_ge
  have hm₂_abs : (M₂ : ℝ) ≤ |(m₂ : ℝ)| := by exact_mod_cast hm₂_ge
  have hm₂_ne : (m₂ : ℝ) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hm₂_abs; linarith
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hTη_div_N := s3_Tη_div_N_le hN hη hη_le
  have hB_ge20 : 20 ≤ B := by
    dsimp only [B]
    have h1 : 20 * (5 * T ^ η) = 100 * T ^ η := by ring
    have h2 : 100 * T ^ η ≤ (N : ℝ) := by
      have := (div_le_iff₀ hN_pos).mp hTη_div_N
      linarith
    have h3 : 20 * (5 * T ^ η) ≤ (N : ℝ) * (M₂ : ℝ) := by nlinarith
    exact (le_div_iff₀ (by positivity)).mpr h3
  let k : ℕ := Nat.ceil (10 / η)
  have hk_eta : (10 : ℝ) ≤ (k : ℝ) * η := (div_le_iff₀ hη).mp (Nat.le_ceil (10 / η))
  have hT_k_ge : T ^ 10 ≤ (T ^ η) ^ k := by
    calc T ^ 10 = T ^ (10 : ℝ) := (Real.rpow_natCast T 10).symm
      _ ≤ T ^ ((k : ℝ) * η) := Real.rpow_le_rpow_of_exponent_le (by linarith) hk_eta
      _ = (T ^ η) ^ (k : ℝ) := by rw [mul_comm, Real.rpow_mul hT_pos.le]
      _ = (T ^ η) ^ k := Real.rpow_natCast (T ^ η) k
  rw [s3_gmIm_eq_double_integral, norm_mul, norm_pow, Complex.norm_natCast]
  have hinner_v1 : ∀ v₁ ∈ Set.Icc (1 / 5 : ℝ) 5,
      ‖∫ v₂ in Set.Icc (1 / 5 : ℝ) 5,
        s3_K N m₁ m₂ m₃ v₁ v₂ * gmR t v₁ * gmR t (v₂ / v₁) * gmR t (1 / v₂)‖ ≤
      13 * (Real.sqrt 5 / B) * ‖gmR t v₁‖ *
        Real.sqrt (s3_f B t (((m₁ : ℝ) * v₁ + (m₃ : ℝ)) / (-(m₂ : ℝ) * v₁))) *
        Real.sqrt (s3_f B t (((m₁ : ℝ) * v₁ + (m₃ : ℝ)) / (-(m₂ : ℝ)))) +
      5 * ((Ck / T ^ 10) * (R : ℝ) ^ 3) := by
    intro v₁ hv₁
    have hv₁_pos : 0 < v₁ := by linarith [hv₁.1]
    set c₂ : ℝ := ((m₁ : ℝ) * v₁ + (m₃ : ℝ)) / (-(m₂ : ℝ))
    have hc2_div : ((m₁ : ℝ) * v₁ + (m₃ : ℝ)) / (-(m₂ : ℝ) * v₁) = c₂ / v₁ := by
      dsimp only [c₂]; rw [div_mul_eq_div_div]
    rw [hc2_div]
    -- Helper: if v₂ ∈ [1/5, 5], v₂/v₁ ∈ (1/5, 5), and |ω| ≤ T^η, then |c₂ - v₂| ≤ 1/(5 B) ≤ 1/100
    have hon_dist : ∀ v₂ ∈ Set.Icc (1 / 5 : ℝ) 5,
        |(N : ℝ) * ((m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂ + (m₃ : ℝ))| ≤ T ^ η →
        |c₂ - v₂| ≤ 1 / (5 * B) ∧ |c₂ / v₁ - v₂ / v₁| ≤ 1 / B := by
      intro v₂ _ hω_le
      have hdiff : c₂ - v₂ = ((m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂ + (m₃ : ℝ)) / (-(m₂ : ℝ)) := by
        dsimp only [c₂]; field_simp [hm₂_ne]; ring
      have h1 : |c₂ - v₂| ≤ 1 / (5 * B) := by
        rw [hdiff, abs_div, abs_neg]
        have hnum : |(m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂ + (m₃ : ℝ)| ≤ T ^ η / (N : ℝ) := by
          rw [abs_mul, abs_of_pos hN_pos] at hω_le
          exact (le_div_iff₀' hN_pos).mpr hω_le
        have hden : (M₂ : ℝ) ≤ |(m₂ : ℝ)| := hm₂_abs
        calc
          |(m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂ + (m₃ : ℝ)| / |(m₂ : ℝ)|
              ≤ (T ^ η / (N : ℝ)) / (M₂ : ℝ) :=
                div_le_div₀ (by positivity) hnum hM₂_pos hden
          _ = 1 / (5 * B) := by dsimp only [B]; field_simp [hN_pos.ne', hM₂_pos.ne', hTη_pos.ne']
      have h2 : |c₂ / v₁ - v₂ / v₁| ≤ 1 / B := by
        rw [← sub_div, abs_div, abs_of_pos hv₁_pos]
        calc |c₂ - v₂| / v₁ ≤ (1 / (5 * B)) / (1 / 5) :=
              div_le_div₀ (by positivity) h1 (by norm_num) hv₁.1
          _ = 1 / B := by field_simp [hB_pos.ne']
      exact ⟨h1, h2⟩
    by_cases hloc : c₂ ∈ Set.Icc (1 / 10 : ℝ) 10 ∧ c₂ / v₁ ∈ Set.Icc (1 / 10 : ℝ) 10
    · -- Case 1: both centers lie in [1/10, 10], so s3_f = s3_f1 at both centers
      let p : ℝ → ℝ := fun v₂ => Real.sqrt (s3_psi3 (B * (c₂ / v₁ - v₂ / v₁)) * s3_g t (v₂ / v₁))
      let q : ℝ → ℝ := fun v₂ => Real.sqrt (s3_psi3 (B * (c₂ - v₂)) * s3_g t v₂)
      have hpt : ∀ v₂ ∈ Set.Icc (1 / 5 : ℝ) 5,
          ‖s3_K N m₁ m₂ m₃ v₁ v₂ * gmR t v₁ * gmR t (v₂ / v₁) * gmR t (1 / v₂)‖ ≤
            13 * ‖gmR t v₁‖ * (p v₂ * q v₂) + (Ck / T ^ 10) * (R : ℝ) ^ 3 := by
        intro v₂ hv₂
        by_cases hrat : v₂ / v₁ ∈ Set.Ioo (1 / 5 : ℝ) 5
        · let ω : ℝ := (N : ℝ) * ((m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂ + (m₃ : ℝ))
          by_cases hω_le : |ω| ≤ T ^ η
          · have hd := hon_dist v₂ hv₂ hω_le
            have h1B : |B * (c₂ - v₂)| ≤ 1 := by
              rw [abs_mul, abs_of_pos hB_pos]
              have hle : |c₂ - v₂| ≤ 1 / B := le_trans hd.1 (by
                have : 1 / (5 * B) ≤ 1 / B := div_le_div_of_nonneg_left (by norm_num) hB_pos (by linarith)
                exact this)
              calc B * |c₂ - v₂| ≤ B * (1 / B) := mul_le_mul_of_nonneg_left hle hB_pos.le
                _ = 1 := by field_simp [hB_pos.ne']
            have h2B : |B * (c₂ / v₁ - v₂ / v₁)| ≤ 1 := by
              rw [abs_mul, abs_of_pos hB_pos]
              calc B * |c₂ / v₁ - v₂ / v₁| ≤ B * (1 / B) := mul_le_mul_of_nonneg_left hd.2 hB_pos.le
                _ = 1 := by field_simp [hB_pos.ne']
            have hp_eq : p v₂ = ‖gmR t (v₂ / v₁)‖ := by
              dsimp only [p]; unfold s3_g
              rw [s3_psi3_one_of_abs_le h2B, one_mul,
                s3_psi2_one_of_mem_Icc ⟨hrat.1.le, hrat.2.le⟩, one_mul,
                Real.sqrt_sq (norm_nonneg _)]
            have hq_eq : q v₂ = ‖gmR t v₂‖ := by
              dsimp only [q]; unfold s3_g
              rw [s3_psi3_one_of_abs_le h1B, one_mul,
                s3_psi2_one_of_mem_Icc hv₂, one_mul, Real.sqrt_sq (norm_nonneg _)]
            rw [hp_eq, hq_eq, norm_mul, norm_mul, norm_mul,
              s3_gmR_inv t (by linarith [hv₂.1]), Complex.norm_conj]
            have hK13 := s3_norm_K_le N m₁ m₂ m₃ v₁ v₂
            have hR_nn : 0 ≤ ‖gmR t v₁‖ * (‖gmR t (v₂ / v₁)‖ * ‖gmR t v₂‖) := by positivity
            have herr_nn : 0 ≤ (Ck / T ^ 10) * (R : ℝ) ^ 3 := by positivity
            have hmul : ‖s3_K N m₁ m₂ m₃ v₁ v₂‖ * (‖gmR t v₁‖ * (‖gmR t (v₂ / v₁)‖ * ‖gmR t v₂‖)) ≤
                13 * (‖gmR t v₁‖ * (‖gmR t (v₂ / v₁)‖ * ‖gmR t v₂‖)) :=
              mul_le_mul_of_nonneg_right hK13 hR_nn
            linarith
          · push Not at hω_le
            have hω_ne : ω ≠ 0 := by intro h0; rw [h0, abs_zero] at hω_le; linarith
            have hK_le : ‖s3_K N m₁ m₂ m₃ v₁ v₂‖ ≤ Ck / T ^ 10 := by
              have h1 := hCk v₁ v₂ hv₁ hv₂ hω_ne
              have hpow : T ^ 10 ≤ |ω| ^ k :=
                hT_k_ge.trans (pow_le_pow_left₀ hTη_pos.le hω_le.le k)
              exact h1.trans (div_le_div_of_nonneg_left hCk_nn (by positivity) hpow)
            rw [norm_mul, norm_mul, norm_mul]
            have hR3p : ‖gmR t v₁‖ * ‖gmR t (v₂ / v₁)‖ * ‖gmR t (1 / v₂)‖ ≤ (R : ℝ) ^ 3 := by
              have h12 : ‖gmR t v₁‖ * ‖gmR t (v₂ / v₁)‖ ≤ (R : ℝ) ^ 2 := by
                rw [pow_two]; exact mul_le_mul (s3_norm_gmR_le t v₁) (s3_norm_gmR_le t (v₂ / v₁))
                  (norm_nonneg _) (Nat.cast_nonneg R)
              calc ‖gmR t v₁‖ * ‖gmR t (v₂ / v₁)‖ * ‖gmR t (1 / v₂)‖
                  ≤ (R : ℝ) ^ 2 * (R : ℝ) :=
                    mul_le_mul h12 (s3_norm_gmR_le t (1 / v₂)) (norm_nonneg _) (sq_nonneg _)
                _ = (R : ℝ) ^ 3 := by ring
            have hprod : ‖s3_K N m₁ m₂ m₃ v₁ v₂‖ *
                (‖gmR t v₁‖ * ‖gmR t (v₂ / v₁)‖ * ‖gmR t (1 / v₂)‖) ≤ (Ck / T ^ 10) * (R : ℝ) ^ 3 :=
              mul_le_mul hK_le hR3p (by positivity) (by positivity)
            have hpq_nn : 0 ≤ 13 * ‖gmR t v₁‖ * (p v₂ * q v₂) := by
              dsimp only [p, q]; positivity
            linarith
        · rw [s3_K_eq_zero_of_not_ratio N m₁ m₂ m₃ hrat]
          simp only [zero_mul, norm_zero]
          dsimp only [p, q]; positivity
      have hp_cont : Continuous p :=
        Real.continuous_sqrt.comp
          ((s3_psi3_contDiff.continuous.comp
            (continuous_const.mul (continuous_const.sub (continuous_id.div_const v₁)))).mul
            ((s3_g_cont t).comp (continuous_id.div_const v₁)))
      have hq_cont : Continuous q :=
        Real.continuous_sqrt.comp
          ((s3_psi3_contDiff.continuous.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).mul
            (s3_g_cont t))
      have hrhs_int : IntegrableOn
          (fun v₂ => 13 * ‖gmR t v₁‖ * (p v₂ * q v₂) + (Ck / T ^ 10) * (R : ℝ) ^ 3)
          (Set.Icc (1 / 5 : ℝ) 5) volume :=
        ((continuous_const.mul (hp_cont.mul hq_cont)).add continuous_const).integrableOn_Icc
      have hK_int_v2 : IntegrableOn
          (fun v₂ => ‖s3_K N m₁ m₂ m₃ v₁ v₂ * gmR t v₁ * gmR t (v₂ / v₁) * gmR t (1 / v₂)‖)
          (Set.Icc (1 / 5 : ℝ) 5) volume := by
        refine Integrable.mono' hrhs_int ?_ ?_
        · have hK_cont_v2 : ContinuousOn (fun v₂ => s3_K N m₁ m₂ m₃ v₁ v₂) (Set.Icc (1 / 5 : ℝ) 5) :=
            ((s3_K_continuous N m₁ m₂ m₃).comp (continuous_const.prodMk continuous_id)).continuousOn
          have hR_cont_v2 : ContinuousOn (fun v₂ => gmR t (v₂ / v₁)) (Set.Icc (1 / 5 : ℝ) 5) := by
            have h1 := (s3_gmR_continuousOn_pos t (by norm_num : (0 : ℝ) < 1 / 50)).comp
              (continuous_id.div_const v₁)
            refine h1.continuousOn.congr (fun v₂ hv₂ => ?_)
            dsimp only [Function.comp_def, id_eq]
            have hge : (1 / 50 : ℝ) ≤ v₂ / v₁ := by
              rw [le_div_iff₀ hv₁_pos]; linarith [hv₁.2, hv₂.1]
            rw [max_eq_left hge]
          have hRinv_cont_v2 : ContinuousOn (fun v₂ => gmR t (1 / v₂)) (Set.Icc (1 / 5 : ℝ) 5) := by
            have h1 := Complex.continuous_conj.comp (s3_gmR_continuousOn_pos t (by norm_num : (0 : ℝ) < 1 / 10))
            refine h1.continuousOn.congr (fun v₂ hv₂ => ?_)
            dsimp only [Function.comp_def]
            rw [max_eq_left (by linarith [hv₂.1]), ← s3_gmR_inv t (by linarith [hv₂.1])]
          exact ((((hK_cont_v2.mul continuousOn_const).mul hR_cont_v2).mul hRinv_cont_v2).norm).aestronglyMeasurable
            measurableSet_Icc
        · refine (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun v₂ hv₂ => ?_)
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hpt v₂ hv₂
      have hint_mono : ‖∫ v₂ in Set.Icc (1 / 5 : ℝ) 5,
            s3_K N m₁ m₂ m₃ v₁ v₂ * gmR t v₁ * gmR t (v₂ / v₁) * gmR t (1 / v₂)‖ ≤
          13 * ‖gmR t v₁‖ * (∫ v₂ in Set.Icc (1 / 5 : ℝ) 5, p v₂ * q v₂) +
          5 * ((Ck / T ^ 10) * (R : ℝ) ^ 3) := by
        calc
          ‖∫ v₂ in Set.Icc (1 / 5 : ℝ) 5,
              s3_K N m₁ m₂ m₃ v₁ v₂ * gmR t v₁ * gmR t (v₂ / v₁) * gmR t (1 / v₂)‖
              ≤ ∫ v₂ in Set.Icc (1 / 5 : ℝ) 5,
                  ‖s3_K N m₁ m₂ m₃ v₁ v₂ * gmR t v₁ * gmR t (v₂ / v₁) * gmR t (1 / v₂)‖ :=
                MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ v₂ in Set.Icc (1 / 5 : ℝ) 5,
                  (13 * ‖gmR t v₁‖ * (p v₂ * q v₂) + (Ck / T ^ 10) * (R : ℝ) ^ 3) :=
                MeasureTheory.setIntegral_mono_on hK_int_v2 hrhs_int measurableSet_Icc hpt
          _ = 13 * ‖gmR t v₁‖ * (∫ v₂ in Set.Icc (1 / 5 : ℝ) 5, p v₂ * q v₂) +
              volume.real (Set.Icc (1 / 5 : ℝ) 5) * ((Ck / T ^ 10) * (R : ℝ) ^ 3) := by
                have hi1 : IntegrableOn (fun v₂ => 13 * ‖gmR t v₁‖ * (p v₂ * q v₂))
                    (Set.Icc (1 / 5 : ℝ) 5) volume :=
                  (continuous_const.mul (hp_cont.mul hq_cont)).integrableOn_Icc
                have hi2 : IntegrableOn (fun _ : ℝ => (Ck / T ^ 10) * (R : ℝ) ^ 3)
                    (Set.Icc (1 / 5 : ℝ) 5) volume :=
                  continuous_const.integrableOn_Icc
                rw [MeasureTheory.integral_add hi1 hi2,
                  MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_const, smul_eq_mul]
          _ ≤ 13 * ‖gmR t v₁‖ * (∫ v₂ in Set.Icc (1 / 5 : ℝ) 5, p v₂ * q v₂) +
              5 * ((Ck / T ^ 10) * (R : ℝ) ^ 3) := by
                rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
                have hfac : 0 ≤ (Ck / T ^ 10) * (R : ℝ) ^ 3 := by positivity
                nlinarith
      -- Apply Cauchy-Schwarz to ∫_{v₂ ∈ [1/5, 5]} p v₂ * q v₂
      have hcs := s3_integral_cauchy_schwarz (μ := volume.restrict (Set.Icc (1 / 5 : ℝ) 5))
        (hp_cont.pow 2).integrableOn_Icc (hq_cont.pow 2).integrableOn_Icc
        (hp_cont.mul hq_cont).integrableOn_Icc
      have hp2_le : ∫ v₂ in Set.Icc (1 / 5 : ℝ) 5, p v₂ ^ 2 ≤ (5 / B) * s3_f1 B t (c₂ / v₁) := by
        have hsq : ∀ v₂, p v₂ ^ 2 = s3_psi3 (B * (c₂ / v₁ - v₂ / v₁)) * s3_g t (v₂ / v₁) := fun v₂ =>
          Real.sq_sqrt (mul_nonneg (s3_psi3_nonneg _) (s3_g_nonneg t _))
        simp_rw [hsq]
        have hint_full : Integrable (fun v₂ : ℝ => s3_psi3 (B * (c₂ / v₁ - v₂ / v₁)) * s3_g t (v₂ / v₁)) volume := by
          have hc : Continuous (fun v₂ : ℝ => s3_psi3 (B * (c₂ / v₁ - v₂ / v₁)) * s3_g t (v₂ / v₁)) :=
            (s3_psi3_contDiff.continuous.comp
              (continuous_const.mul (continuous_const.sub (continuous_id.div_const v₁)))).mul
              ((s3_g_cont t).comp (continuous_id.div_const v₁))
          have hs : HasCompactSupport (fun v₂ : ℝ => s3_g t (v₂ / v₁)) := by
            have h1 := (s3_g_supp t).comp_homeomorph (Homeomorph.mulRight₀ v₁⁻¹ (inv_ne_zero hv₁_pos.ne'))
            have heq : (fun v₂ : ℝ => s3_g t (v₂ / v₁)) = s3_g t ∘ Homeomorph.mulRight₀ v₁⁻¹ (inv_ne_zero hv₁_pos.ne') := by
              funext x; change s3_g t (x / v₁) = s3_g t (x * v₁⁻¹); rw [div_eq_mul_inv]
            rw [heq]; exact h1
          exact hc.integrable_of_hasCompactSupport hs.mul_left
        have hle_full := MeasureTheory.setIntegral_le_integral (s := Set.Icc (1 / 5 : ℝ) 5)
          hint_full (Filter.Eventually.of_forall fun v₂ => mul_nonneg (s3_psi3_nonneg _) (s3_g_nonneg t _))
        have hsub_v1 : (∫ v₂ : ℝ, s3_psi3 (B * (c₂ / v₁ - v₂ / v₁)) * s3_g t (v₂ / v₁)) =
            (v₁ / B) * s3_f1 B t (c₂ / v₁) := by
          have hcomp := MeasureTheory.Measure.integral_comp_div
            (g := fun u' : ℝ => s3_psi3 (B * (c₂ / v₁ - u')) * s3_g t u') v₁
          rw [hcomp, abs_of_pos hv₁_pos, smul_eq_mul]
          unfold s3_f1
          have hpull : ∫ u' : ℝ, B * s3_psi3 (B * (c₂ / v₁ - u')) * s3_g t u' =
              B * ∫ u' : ℝ, s3_psi3 (B * (c₂ / v₁ - u')) * s3_g t u' := by
            rw [← MeasureTheory.integral_const_mul]
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u' => by ring)
          rw [hpull]
          field_simp [hB_pos.ne']
        calc
          ∫ v₂ in Set.Icc (1 / 5 : ℝ) 5, s3_psi3 (B * (c₂ / v₁ - v₂ / v₁)) * s3_g t (v₂ / v₁)
              ≤ (v₁ / B) * s3_f1 B t (c₂ / v₁) := by rw [← hsub_v1]; exact hle_full
          _ ≤ (5 / B) * s3_f1 B t (c₂ / v₁) :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv₁.2 hB_pos.le)
                  (s3_f1_nonneg hB_pos t _)
      have hq2_le : ∫ v₂ in Set.Icc (1 / 5 : ℝ) 5, q v₂ ^ 2 ≤ (1 / B) * s3_f1 B t c₂ := by
        have hsq : ∀ v₂, q v₂ ^ 2 = s3_psi3 (B * (c₂ - v₂)) * s3_g t v₂ := fun v₂ =>
          Real.sq_sqrt (mul_nonneg (s3_psi3_nonneg _) (s3_g_nonneg t _))
        simp_rw [hsq]
        have hint_full : Integrable (fun v₂ : ℝ => s3_psi3 (B * (c₂ - v₂)) * s3_g t v₂) volume := by
          have hc : Continuous (fun v₂ : ℝ => s3_psi3 (B * (c₂ - v₂)) * s3_g t v₂) :=
            (s3_psi3_contDiff.continuous.comp
              (continuous_const.mul (continuous_const.sub continuous_id))).mul (s3_g_cont t)
          exact hc.integrable_of_hasCompactSupport (s3_g_supp t).mul_left
        have hle_full := MeasureTheory.setIntegral_le_integral (s := Set.Icc (1 / 5 : ℝ) 5)
          hint_full (Filter.Eventually.of_forall fun v₂ => mul_nonneg (s3_psi3_nonneg _) (s3_g_nonneg t _))
        have heq_f1 : (∫ v₂ : ℝ, s3_psi3 (B * (c₂ - v₂)) * s3_g t v₂) = (1 / B) * s3_f1 B t c₂ := by
          unfold s3_f1
          have hpull : ∫ u' : ℝ, B * s3_psi3 (B * (c₂ - u')) * s3_g t u' =
              B * ∫ u' : ℝ, s3_psi3 (B * (c₂ - u')) * s3_g t u' := by
            rw [← MeasureTheory.integral_const_mul]
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u' => by ring)
          rw [hpull]; field_simp [hB_pos.ne']
        rwa [heq_f1] at hle_full
      have hf1_eq1 : s3_f1 B t (c₂ / v₁) = s3_f B t (c₂ / v₁) := by
        unfold s3_f; rw [s3_psi1_one_of_mem_Icc hloc.2, one_mul]
      have hf1_eq2 : s3_f1 B t c₂ = s3_f B t c₂ := by
        unfold s3_f; rw [s3_psi1_one_of_mem_Icc hloc.1, one_mul]
      have hpq_le : ∫ v₂ in Set.Icc (1 / 5 : ℝ) 5, p v₂ * q v₂ ≤
          (Real.sqrt 5 / B) * Real.sqrt (s3_f B t (c₂ / v₁)) * Real.sqrt (s3_f B t c₂) := by
        have hnn_int : 0 ≤ ∫ v₂ in Set.Icc (1 / 5 : ℝ) 5, p v₂ * q v₂ :=
          MeasureTheory.integral_nonneg (fun v₂ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        have hsq_le : (∫ v₂ in Set.Icc (1 / 5 : ℝ) 5, p v₂ * q v₂) ^ 2 ≤
            ((Real.sqrt 5 / B) * Real.sqrt (s3_f B t (c₂ / v₁)) * Real.sqrt (s3_f B t c₂)) ^ 2 := by
          have hrhs_sq : ((Real.sqrt 5 / B) * Real.sqrt (s3_f B t (c₂ / v₁)) * Real.sqrt (s3_f B t c₂)) ^ 2 =
              ((5 / B) * s3_f B t (c₂ / v₁)) * ((1 / B) * s3_f B t c₂) := by
            rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num),
              Real.sq_sqrt (s3_f_nonneg hB_pos t _), Real.sq_sqrt (s3_f_nonneg hB_pos t _)]
            ring
          rw [hrhs_sq, ← hf1_eq1, ← hf1_eq2]
          exact hcs.trans (mul_le_mul hp2_le hq2_le
            (MeasureTheory.integral_nonneg (fun _ => sq_nonneg _))
            (mul_nonneg (by positivity) (s3_f1_nonneg hB_pos t _)))
        have hrhs_nn : 0 ≤ (Real.sqrt 5 / B) * Real.sqrt (s3_f B t (c₂ / v₁)) * Real.sqrt (s3_f B t c₂) := by
          positivity
        nlinarith [sq_nonneg ((∫ v₂ in Set.Icc (1 / 5 : ℝ) 5, p v₂ * q v₂) -
          (Real.sqrt 5 / B) * Real.sqrt (s3_f B t (c₂ / v₁)) * Real.sqrt (s3_f B t c₂))]
      have hmul13 : 13 * ‖gmR t v₁‖ * (∫ v₂ in Set.Icc (1 / 5 : ℝ) 5, p v₂ * q v₂) ≤
          13 * (Real.sqrt 5 / B) * ‖gmR t v₁‖ *
            Real.sqrt (s3_f B t (c₂ / v₁)) * Real.sqrt (s3_f B t c₂) := by
        have h1 := mul_le_mul_of_nonneg_left hpq_le (by positivity : 0 ≤ 13 * ‖gmR t v₁‖)
        linarith
      linarith [hint_mono, hmul13]
    · -- Case 2: at least one center is outside [1/10, 10], so no v₂ in [1/5, 5] is on-locus
      have hpt : ∀ v₂ ∈ Set.Icc (1 / 5 : ℝ) 5,
          ‖s3_K N m₁ m₂ m₃ v₁ v₂ * gmR t v₁ * gmR t (v₂ / v₁) * gmR t (1 / v₂)‖ ≤
            (Ck / T ^ 10) * (R : ℝ) ^ 3 := by
        intro v₂ hv₂
        by_cases hrat : v₂ / v₁ ∈ Set.Ioo (1 / 5 : ℝ) 5
        · let ω : ℝ := (N : ℝ) * ((m₁ : ℝ) * v₁ + (m₂ : ℝ) * v₂ + (m₃ : ℝ))
          have hω_gt : T ^ η < |ω| := by
            by_contra hle
            push Not at hle
            have hd := hon_dist v₂ hv₂ hle
            have h100 : 1 / (5 * B) ≤ 1 / 100 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
            have h20 : 1 / B ≤ 1 / 20 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hB_ge20
            have hc1 : c₂ ∈ Set.Icc (1 / 10 : ℝ) 10 := by
              have hab := abs_le.mp (hd.1.trans h100)
              exact ⟨by linarith [hv₂.1, hab.1], by linarith [hv₂.2, hab.2]⟩
            have hc2 : c₂ / v₁ ∈ Set.Icc (1 / 10 : ℝ) 10 := by
              have hab := abs_le.mp (hd.2.trans h20)
              exact ⟨by linarith [hrat.1, hab.1], by linarith [hrat.2, hab.2]⟩
            exact hloc ⟨hc1, hc2⟩
          have hω_ne : ω ≠ 0 := by intro h0; rw [h0, abs_zero] at hω_gt; linarith
          have hK_le : ‖s3_K N m₁ m₂ m₃ v₁ v₂‖ ≤ Ck / T ^ 10 := by
            have h1 := hCk v₁ v₂ hv₁ hv₂ hω_ne
            have hpow : T ^ 10 ≤ |ω| ^ k :=
              hT_k_ge.trans (pow_le_pow_left₀ hTη_pos.le hω_gt.le k)
            exact h1.trans (div_le_div_of_nonneg_left hCk_nn (by positivity) hpow)
          rw [norm_mul, norm_mul, norm_mul]
          have hR3p : ‖gmR t v₁‖ * ‖gmR t (v₂ / v₁)‖ * ‖gmR t (1 / v₂)‖ ≤ (R : ℝ) ^ 3 := by
            have h12 : ‖gmR t v₁‖ * ‖gmR t (v₂ / v₁)‖ ≤ (R : ℝ) ^ 2 := by
              rw [pow_two]; exact mul_le_mul (s3_norm_gmR_le t v₁) (s3_norm_gmR_le t (v₂ / v₁))
                (norm_nonneg _) (Nat.cast_nonneg R)
            calc ‖gmR t v₁‖ * ‖gmR t (v₂ / v₁)‖ * ‖gmR t (1 / v₂)‖
                ≤ (R : ℝ) ^ 2 * (R : ℝ) :=
                  mul_le_mul h12 (s3_norm_gmR_le t (1 / v₂)) (norm_nonneg _) (sq_nonneg _)
              _ = (R : ℝ) ^ 3 := by ring
          calc
            ‖s3_K N m₁ m₂ m₃ v₁ v₂‖ * ‖gmR t v₁‖ * ‖gmR t (v₂ / v₁)‖ * ‖gmR t (1 / v₂)‖
                = ‖s3_K N m₁ m₂ m₃ v₁ v₂‖ * (‖gmR t v₁‖ * ‖gmR t (v₂ / v₁)‖ * ‖gmR t (1 / v₂)‖) := by ring
            _ ≤ (Ck / T ^ 10) * (R : ℝ) ^ 3 := mul_le_mul hK_le hR3p (by positivity) (by positivity)
        · rw [s3_K_eq_zero_of_not_ratio N m₁ m₂ m₃ hrat]
          simp only [zero_mul, norm_zero]; positivity
      have h5 : ‖∫ v₂ in Set.Icc (1 / 5 : ℝ) 5,
            s3_K N m₁ m₂ m₃ v₁ v₂ * gmR t v₁ * gmR t (v₂ / v₁) * gmR t (1 / v₂)‖ ≤
          5 * ((Ck / T ^ 10) * (R : ℝ) ^ 3) := by
        calc
          _ ≤ ((Ck / T ^ 10) * (R : ℝ) ^ 3) * volume.real (Set.Icc (1 / 5 : ℝ) 5) :=
                MeasureTheory.norm_setIntegral_le_of_norm_le_const
                  (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hpt
          _ ≤ 5 * ((Ck / T ^ 10) * (R : ℝ) ^ 3) := by
                rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
                have hfac : 0 ≤ (Ck / T ^ 10) * (R : ℝ) ^ 3 := by positivity
                nlinarith
      have hfirst_nn : 0 ≤ 13 * (Real.sqrt 5 / B) * ‖gmR t v₁‖ *
          Real.sqrt (s3_f B t (c₂ / v₁)) * Real.sqrt (s3_f B t c₂) := by positivity
      linarith
  -- Now integrate hinner_v1 over v₁ ∈ [1/5, 5]
  let main_v1 : ℝ → ℝ := fun v₁ =>
    ‖gmR t v₁‖ *
      Real.sqrt (s3_f B t (((m₁ : ℝ) * v₁ + (m₃ : ℝ)) / (-(m₂ : ℝ) * v₁))) *
      Real.sqrt (s3_f B t (((m₁ : ℝ) * v₁ + (m₃ : ℝ)) / (-(m₂ : ℝ))))
  have hmain_cont : ContinuousOn main_v1 (Set.Icc (1 / 5 : ℝ) 5) := by
    have hf_cont := (s3_f_contDiff hB_pos t).continuous
    have hR_cont : ContinuousOn (fun v₁ => ‖gmR t v₁‖) (Set.Icc (1 / 5 : ℝ) 5) := by
      have h1 := continuous_norm.comp (s3_gmR_continuousOn_pos t (by norm_num : (0 : ℝ) < 1 / 10))
      refine h1.continuousOn.congr (fun v₁ hv₁ => ?_)
      dsimp only [Function.comp_def]
      rw [max_eq_left (by linarith [hv₁.1])]
    have hc1 : ContinuousOn (fun v₁ : ℝ => ((m₁ : ℝ) * v₁ + (m₃ : ℝ)) / (-(m₂ : ℝ) * v₁))
        (Set.Icc (1 / 5 : ℝ) 5) :=
      ((continuousOn_const.mul continuousOn_id).add continuousOn_const).div
        (continuousOn_const.mul continuousOn_id)
        (fun v₁ hv₁ => mul_ne_zero (neg_ne_zero.mpr hm₂_ne) (by linarith [hv₁.1]))
    have hc2 : ContinuousOn (fun v₁ : ℝ => ((m₁ : ℝ) * v₁ + (m₃ : ℝ)) / (-(m₂ : ℝ)))
        (Set.Icc (1 / 5 : ℝ) 5) :=
      ((continuousOn_const.mul continuousOn_id).add continuousOn_const).div_const _
    exact (hR_cont.mul ((Real.continuous_sqrt.comp hf_cont).comp_continuousOn hc1)).mul
      ((Real.continuous_sqrt.comp hf_cont).comp_continuousOn hc2)
  have hrhs_v1_int : IntegrableOn
      (fun v₁ => 13 * (Real.sqrt 5 / B) * main_v1 v₁ + 5 * ((Ck / T ^ 10) * (R : ℝ) ^ 3))
      (Set.Icc (1 / 5 : ℝ) 5) volume :=
    ((hmain_cont.const_mul _).add continuousOn_const).integrableOn_Icc
  have hlhs_v1_int : IntegrableOn
      (fun v₁ => ‖∫ v₂ in Set.Icc (1 / 5 : ℝ) 5,
        s3_K N m₁ m₂ m₃ v₁ v₂ * gmR t v₁ * gmR t (v₂ / v₁) * gmR t (1 / v₂)‖)
      (Set.Icc (1 / 5 : ℝ) 5) volume := by
    refine Integrable.mono' hrhs_v1_int
      ((s3_inner_v2_integral_continuousOn N t m₁ m₂ m₃).aestronglyMeasurable measurableSet_Icc) ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun v₁ hv₁ => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h := hinner_v1 v₁ hv₁
    dsimp only [main_v1]; linarith
  have houter_le : ‖∫ v₁ in Set.Icc (1 / 5 : ℝ) 5,
        ∫ v₂ in Set.Icc (1 / 5 : ℝ) 5,
          s3_K N m₁ m₂ m₃ v₁ v₂ * gmR t v₁ * gmR t (v₂ / v₁) * gmR t (1 / v₂)‖ ≤
      13 * (Real.sqrt 5 / B) * (∫ v₁ in Set.Icc (1 / 5 : ℝ) 5, main_v1 v₁) +
      25 * ((Ck / T ^ 10) * (R : ℝ) ^ 3) := by
    calc
      ‖∫ v₁ in Set.Icc (1 / 5 : ℝ) 5,
          ∫ v₂ in Set.Icc (1 / 5 : ℝ) 5,
            s3_K N m₁ m₂ m₃ v₁ v₂ * gmR t v₁ * gmR t (v₂ / v₁) * gmR t (1 / v₂)‖
          ≤ ∫ v₁ in Set.Icc (1 / 5 : ℝ) 5,
              ‖∫ v₂ in Set.Icc (1 / 5 : ℝ) 5,
                s3_K N m₁ m₂ m₃ v₁ v₂ * gmR t v₁ * gmR t (v₂ / v₁) * gmR t (1 / v₂)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ v₁ in Set.Icc (1 / 5 : ℝ) 5,
              (13 * (Real.sqrt 5 / B) * main_v1 v₁ + 5 * ((Ck / T ^ 10) * (R : ℝ) ^ 3)) :=
            MeasureTheory.setIntegral_mono_on hlhs_v1_int hrhs_v1_int measurableSet_Icc
              (fun v₁ hv₁ => by dsimp only [main_v1]; linarith [hinner_v1 v₁ hv₁])
      _ = 13 * (Real.sqrt 5 / B) * (∫ v₁ in Set.Icc (1 / 5 : ℝ) 5, main_v1 v₁) +
          volume.real (Set.Icc (1 / 5 : ℝ) 5) * (5 * ((Ck / T ^ 10) * (R : ℝ) ^ 3)) := by
            have hi1 : IntegrableOn (fun v₁ => 13 * (Real.sqrt 5 / B) * main_v1 v₁)
                (Set.Icc (1 / 5 : ℝ) 5) volume :=
              (hmain_cont.const_mul _).integrableOn_Icc
            have hi2 : IntegrableOn (fun _ : ℝ => 5 * ((Ck / T ^ 10) * (R : ℝ) ^ 3))
                (Set.Icc (1 / 5 : ℝ) 5) volume :=
              continuous_const.integrableOn_Icc
            rw [MeasureTheory.integral_add hi1 hi2,
              MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_const, smul_eq_mul]
      _ ≤ 13 * (Real.sqrt 5 / B) * (∫ v₁ in Set.Icc (1 / 5 : ℝ) 5, main_v1 v₁) +
          25 * ((Ck / T ^ 10) * (R : ℝ) ^ 3) := by
            rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
            have hfac : 0 ≤ (Ck / T ^ 10) * (R : ℝ) ^ 3 := by positivity
            nlinarith
  calc
    (N : ℝ) ^ 3 * ‖∫ v₁ in Set.Icc (1 / 5 : ℝ) 5,
        ∫ v₂ in Set.Icc (1 / 5 : ℝ) 5,
          s3_K N m₁ m₂ m₃ v₁ v₂ * gmR t v₁ * gmR t (v₂ / v₁) * gmR t (1 / v₂)‖
        ≤ (N : ℝ) ^ 3 * (13 * (Real.sqrt 5 / B) * (∫ v₁ in Set.Icc (1 / 5 : ℝ) 5, main_v1 v₁) +
            25 * ((Ck / T ^ 10) * (R : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left houter_le (by positivity)
    _ = 13 * Real.sqrt 5 * ((N : ℝ) ^ 3 / B) * (∫ v₁ in Set.Icc (1 / 5 : ℝ) 5, main_v1 v₁) +
        25 * (N : ℝ) ^ 3 * (Ck / T ^ 10) * (R : ℝ) ^ 3 := by ring

lemma s3_signed_affine_sum_eq (M₁ M₂ M₃ : ℕ) (hM₂ : 1 ≤ M₂) (f : ℝ → ℝ) (u : ℝ) :
    Finset.sum ((Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁ : ℤ)).filter
        (fun m₁ => (M₁ : ℤ) ≤ |m₁| ∧ |m₁| ≤ (2 * M₁ : ℤ))) (fun m₁ =>
      Finset.sum ((Finset.Icc (-(2 * M₂ : ℤ)) (2 * M₂ : ℤ)).filter
          (fun m₂ => (M₂ : ℤ) ≤ |m₂| ∧ |m₂| ≤ (2 * M₂ : ℤ))) (fun m₂ =>
        Finset.sum (Finset.Icc (-(20 * M₃ : ℤ)) (20 * M₃ : ℤ)) (fun m₃ =>
          f (((m₁ : ℝ) * u + (m₃ : ℝ)) / (-(m₂ : ℝ)))))) =
      2 * gmAffineSum M₁ M₂ M₃ f u := by
  let D₁ : Finset ℤ := (Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁ : ℤ)).filter
    (fun m₁ => (M₁ : ℤ) ≤ |m₁| ∧ |m₁| ≤ (2 * M₁ : ℤ))
  let D₂ : Finset ℤ := (Finset.Icc (-(2 * M₂ : ℤ)) (2 * M₂ : ℤ)).filter
    (fun m₂ => (M₂ : ℤ) ≤ |m₂| ∧ |m₂| ≤ (2 * M₂ : ℤ))
  let D₃ : Finset ℤ := Finset.Icc (-(20 * M₃ : ℤ)) (20 * M₃ : ℤ)
  let N₂ : Finset ℕ := Finset.Icc M₂ (2 * M₂)
  have hD2_split : D₂ = N₂.image (fun n : ℕ => (n : ℤ)) ∪ N₂.image (fun n : ℕ => -(n : ℤ)) := by
    ext m
    simp only [D₂, N₂, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨_, hlo, hhi⟩
      by_cases hm : 0 ≤ m
      · left
        rw [abs_of_nonneg hm] at hlo hhi
        refine ⟨m.toNat, ⟨?_, ?_⟩, Int.toNat_of_nonneg hm⟩
        · have := Int.toNat_of_nonneg hm; omega
        · have := Int.toNat_of_nonneg hm; omega
      · right
        rw [abs_of_neg (by omega : m < 0)] at hlo hhi
        refine ⟨(-m).toNat, ⟨?_, ?_⟩, ?_⟩
        · have := Int.toNat_of_nonneg (by omega : 0 ≤ -m); omega
        · have := Int.toNat_of_nonneg (by omega : 0 ≤ -m); omega
        · have := Int.toNat_of_nonneg (by omega : 0 ≤ -m); omega
    · rintro (⟨n, ⟨hn1, hn2⟩, rfl⟩ | ⟨n, ⟨hn1, hn2⟩, rfl⟩)
      · refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩ <;> rw [abs_of_nonneg (by omega)] <;> omega
      · refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩ <;> rw [abs_neg, abs_of_nonneg (by omega)] <;> omega
  have hdisj : Disjoint (N₂.image (fun n : ℕ => (n : ℤ))) (N₂.image (fun n : ℕ => -(n : ℤ))) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rcases Finset.mem_image.mp hm1 with ⟨n1, hn1, rfl⟩
    rcases Finset.mem_image.mp hm2 with ⟨n2, hn2, hEq⟩
    simp only [N₂, Finset.mem_Icc] at hn1 hn2
    omega
  have hinner_split : ∀ m₁ ∈ D₁,
      Finset.sum D₂ (fun m₂ => Finset.sum D₃ (fun m₃ =>
        f (((m₁ : ℝ) * u + (m₃ : ℝ)) / (-(m₂ : ℝ))))) =
      Finset.sum N₂ (fun n => Finset.sum D₃ (fun m₃ =>
        f (((m₁ : ℝ) * u + (m₃ : ℝ)) / (-(n : ℝ))))) +
      Finset.sum N₂ (fun n => Finset.sum D₃ (fun m₃ =>
        f (((m₁ : ℝ) * u + (m₃ : ℝ)) / (n : ℝ)))) := by
    intro m₁ _
    rw [hD2_split, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.cast_injective h),
      Finset.sum_image (fun a _ b _ h => Nat.cast_injective (neg_inj.mp h))]
    congr 1
    refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m₃ _ => ?_))
    simp only [Int.cast_neg, Int.cast_natCast, neg_neg]
  rw [Finset.sum_congr rfl hinner_split, Finset.sum_add_distrib]
  have hpos_part : Finset.sum D₁ (fun m₁ =>
      Finset.sum N₂ (fun n => Finset.sum D₃ (fun m₃ =>
        f (((m₁ : ℝ) * u + (m₃ : ℝ)) / (-(n : ℝ)))))) = gmAffineSum M₁ M₂ M₃ f u := by
    unfold gmAffineSum
    refine Finset.sum_bij (fun m₁ _ => -m₁) ?_ ?_ ?_ ?_
    · intro m₁ hm₁; simp only [D₁, Finset.mem_filter, Finset.mem_Icc, abs_neg] at hm₁ ⊢
      exact ⟨⟨by omega, by omega⟩, hm₁.2⟩
    · intro a _ b _ h; exact neg_inj.mp h
    · intro b hb; refine ⟨-b, ?_, neg_neg b⟩
      simp only [D₁, Finset.mem_filter, Finset.mem_Icc, abs_neg] at hb ⊢
      exact ⟨⟨by omega, by omega⟩, hb.2⟩
    · intro m₁ _
      refine Finset.sum_congr rfl (fun n _ => ?_)
      refine Finset.sum_bij (fun m₃ _ => -m₃) ?_ ?_ ?_ ?_
      · intro m₃ hm₃; simp only [D₃, Finset.mem_Icc] at hm₃ ⊢; omega
      · intro a _ b _ h; exact neg_inj.mp h
      · intro b hb; refine ⟨-b, ?_, neg_neg b⟩
        simp only [D₃, Finset.mem_Icc] at hb ⊢; omega
      · intro m₃ _
        congr 1
        push_cast
        ring
  have hneg_part : Finset.sum D₁ (fun m₁ =>
      Finset.sum N₂ (fun n => Finset.sum D₃ (fun m₃ =>
        f (((m₁ : ℝ) * u + (m₃ : ℝ)) / (n : ℝ))))) = gmAffineSum M₁ M₂ M₃ f u := rfl
  rw [hpos_part, hneg_part]; ring

lemma s3_gmAffineSum_integrable_sq (M₁ M₂ M₃ : ℕ) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    Integrable (fun u : ℝ => (gmAffineSum M₁ M₂ M₃ f u) ^ 2) volume := by
  have hterm_cont : ∀ (m₁ : ℤ) (m₂ : ℕ) (m₃ : ℤ),
      Continuous (fun u : ℝ => f (((m₁ : ℝ) * u + (m₃ : ℝ)) / (m₂ : ℝ))) := by
    intro m₁ m₂ m₃
    exact hf_cont.comp (((continuous_const.mul continuous_id).add continuous_const).div_const _)
  have hcont : Continuous (gmAffineSum M₁ M₂ M₃ f) := by
    unfold gmAffineSum
    exact continuous_finsetSum _ (fun m₁ _ => continuous_finsetSum _ (fun m₂ _ =>
      continuous_finsetSum _ (fun m₃ _ => hterm_cont m₁ m₂ m₃)))
  rcases (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hf_supp.isCompact.isBounded with ⟨K, hK⟩
  set K0 : ℝ := max K 0
  have hK0_nn : 0 ≤ K0 := le_max_right K 0
  have hf0 : ∀ x : ℝ, K0 < |x| → f x = 0 := by
    intro x hx; by_contra hne
    have hmem : x ∈ Metric.closedBall (0 : ℝ) K := hK (subset_tsupport f hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    linarith [le_max_left K 0]
  set U : ℝ := 2 * (M₂ : ℝ) * K0 + 20 * (M₃ : ℝ) + 1
  have hsupp2 : HasCompactSupport (fun u : ℝ => (gmAffineSum M₁ M₂ M₃ f u) ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -U) (b := U)) ?_
    intro u hu; by_contra hnot; apply hu
    have hu_big : U < |u| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h | h
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs u)
      · exact lt_of_lt_of_le (by linarith) (le_abs_self u)
    suffices h0 : gmAffineSum M₁ M₂ M₃ f u = 0 by dsimp only; rw [h0]; ring
    unfold gmAffineSum
    refine Finset.sum_eq_zero (fun m₁ hm₁ => Finset.sum_eq_zero (fun m₂ hm₂ =>
      Finset.sum_eq_zero (fun m₃ hm₃ => ?_)))
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂ hm₃
    have hm1_ge : (1 : ℝ) ≤ |(m₁ : ℝ)| := by
      have : (1 : ℤ) ≤ |m₁| := le_trans (by exact_mod_cast hM₁) hm₁.2.1
      exact_mod_cast this
    have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (by omega : 0 < m₂)
    have hm2_le : (m₂ : ℝ) ≤ 2 * (M₂ : ℝ) := by exact_mod_cast hm₂.2
    have hm3_le : |(m₃ : ℝ)| ≤ 20 * (M₃ : ℝ) :=
      abs_le.mpr ⟨by exact_mod_cast hm₃.1, by exact_mod_cast hm₃.2⟩
    apply hf0
    rw [abs_div, abs_of_pos hm2_pos, lt_div_iff₀ hm2_pos]
    have hrev : |(m₁ : ℝ)| * |u| - |(m₃ : ℝ)| ≤ |(m₁ : ℝ) * u + (m₃ : ℝ)| := by
      have := abs_sub_abs_le_abs_sub ((m₁ : ℝ) * u) (-(m₃ : ℝ))
      rw [abs_neg, sub_neg_eq_add, abs_mul] at this
      exact this
    have hprod : |u| ≤ |(m₁ : ℝ)| * |u| := by nlinarith [abs_nonneg u]
    have hK0m : K0 * (m₂ : ℝ) ≤ 2 * (M₂ : ℝ) * K0 := by nlinarith
    linarith
  exact (hcont.pow 2).integrable_of_hasCompactSupport hsupp2

lemma s3_le_of_sq_le_sq {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [sq_nonneg (a - b)]

lemma s3_five_sq_le (a1 a2 a3 a4 a5 : ℝ) :
    (2 * (a1 + a2 + a3 + a4 + a5)) ^ 2 ≤ 20 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2) := by
  have h : 20 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2) - (2 * (a1 + a2 + a3 + a4 + a5)) ^ 2 =
      4 * ((a1 - a2) ^ 2 + (a1 - a3) ^ 2 + (a1 - a4) ^ 2 + (a1 - a5) ^ 2 +
        (a2 - a3) ^ 2 + (a2 - a4) ^ 2 + (a2 - a5) ^ 2 +
        (a3 - a4) ^ 2 + (a3 - a5) ^ 2 + (a4 - a5) ^ 2) := by ring
  have hnn : 0 ≤ 4 * ((a1 - a2) ^ 2 + (a1 - a3) ^ 2 + (a1 - a4) ^ 2 + (a1 - a5) ^ 2 +
      (a2 - a3) ^ 2 + (a2 - a4) ^ 2 + (a2 - a5) ^ 2 +
      (a3 - a4) ^ 2 + (a3 - a5) ^ 2 + (a4 - a5) ^ 2) := by positivity
  linarith


end
end GMProof

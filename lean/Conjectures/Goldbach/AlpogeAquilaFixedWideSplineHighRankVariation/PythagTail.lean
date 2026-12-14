import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.RectProjection
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.RetainedMass
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.NodeDigits
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.NodeArithmetic
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ShiftGram

section

noncomputable section

open Set MeasureTheory AquilaSpline AquilaSpline.KernelCert

namespace WideSpline29

private def tailDensity (z : ℝ) : ℝ := (Ioi (64:ℝ)).indicator unitQ z

private def lowRemDensity (z : ℝ) : ℝ := (Iic (64:ℝ)).indicator (fun x ↦ unitQ x - rectDensity x) z

private theorem tailDensity_nonneg (z : ℝ) : 0 ≤ tailDensity z :=
  Set.indicator_nonneg (fun _ _ ↦ unitQ_nonneg _) z

private theorem lowRemDensity_nonneg (z : ℝ) : 0 ≤ lowRemDensity z :=
  Set.indicator_nonneg (fun x _ ↦ sub_nonneg.mpr (rectDensity_le x)) z

private theorem rectDensity_nonneg (z : ℝ) : 0 ≤ rectDensity z := by
  unfold rectDensity
  apply Finset.sum_nonneg
  intro j _
  exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (by norm_num) (fineMass_nonneg j)) z

private theorem rectDensity_eq_zero_of_gt64 {z : ℝ} (hz : 64 < z) : rectDensity z = 0 := by
  unfold rectDensity
  apply Finset.sum_eq_zero
  intro j hj
  apply Set.indicator_of_notMem
  intro hc
  have hj_lt : j < 4096 := (Finset.mem_Ico.mp hj).2
  have hhi : fineHi j ≤ 64 := by
    unfold fineHi gridPt
    have h1 : (j : ℝ) + 1 ≤ 4096 := by exact_mod_cast hj_lt
    push_cast
    linarith
  linarith [hc.2]

private theorem unitQ_split (z : ℝ) : unitQ z = rectDensity z + lowRemDensity z + tailDensity z := by
  by_cases h : z ≤ 64
  · have hnot : ¬ (64 < z) := not_lt.mpr h
    simp [lowRemDensity, tailDensity, Set.indicator_of_mem (show z ∈ Iic (64:ℝ) from h),
      Set.indicator_of_notMem (show z ∉ Ioi (64:ℝ) from hnot)]
  · have hgt : 64 < z := lt_of_not_ge h
    simp [lowRemDensity, tailDensity, rectDensity_eq_zero_of_gt64 hgt,
      Set.indicator_of_notMem (show z ∉ Iic (64:ℝ) from h),
      Set.indicator_of_mem (show z ∈ Ioi (64:ℝ) from hgt)]

private theorem unitQ_mass : Integrable unitQ ∧ (∫ z, unitQ z) = 1 :=
  qDensity_mass (c := 1) (a := 3/4) zero_lt_one (by norm_num) (by norm_num)

private theorem tailDensity_integrable : Integrable tailDensity :=
  unitQ_mass.1.indicator measurableSet_Ioi

private theorem lowRemDensity_integrable : Integrable lowRemDensity :=
  (unitQ_mass.1.sub rect_integrable).indicator measurableSet_Iic

private theorem tailDensity_integral : (∫ z, tailDensity z) = cumulative (-(3/4)) 64 := by
  unfold tailDensity
  rw [integral_indicator measurableSet_Ioi]
  simpa [unitQ] using qDensity_tail (c := 1) (a := 3/4) (r := 64) zero_lt_one (by norm_num) (by norm_num) (by norm_num)

private theorem finset_sum_integrable_and_integral {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun z ↦ ∑ i ∈ s, f i z) ∧ (∫ z, ∑ i ∈ s, f i z) = ∑ i ∈ s, ∫ z, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) := hf a (Finset.mem_insert_self a s)
    obtain ⟨hfs, hsum⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    refine ⟨?_, ?_⟩
    · convert hfa.add hfs using 1
      funext z
      exact Finset.sum_insert ha
    · simp_rw [Finset.sum_insert ha]
      rw [integral_add hfa hfs, hsum]

private theorem lowRemDensity_integral :
    (∫ z, lowRemDensity z) = 1 - cumulative (-(3/4)) 64 - retained := by
  have h1 : (∫ z, unitQ z) = (∫ z, rectDensity z) + (∫ z, lowRemDensity z) + (∫ z, tailDensity z) := by
    have heq : unitQ = fun z ↦ (rectDensity z + lowRemDensity z) + tailDensity z := funext unitQ_split
    have h12 : Integrable (fun z ↦ rectDensity z + lowRemDensity z) :=
      rect_integrable.add lowRemDensity_integrable
    conv_lhs => rw [heq]
    rw [integral_add h12 tailDensity_integrable, integral_add rect_integrable lowRemDensity_integrable]
  have hrect : (∫ z, rectDensity z) = retained := by
    unfold rectDensity retained
    rw [(finset_sum_integrable_and_integral _ _ (fun j _ ↦ cell_integrable j)).2]
    exact Finset.sum_congr rfl (fun j _ ↦ cell_integral j)
  rw [unitQ_mass.2, hrect, tailDensity_integral] at h1
  linarith

theorem lowRem_mass_le : (∫ z, lowRemDensity z) ≤ 8 / 1000 := by
  rw [lowRemDensity_integral]
  have hc := certifiedG_le 4096 (le_refl 4096)
  have h64 : gridPt 64 4096 = 64 := by norm_num [gridPt]
  unfold negativeSample at hc
  rw [h64] at hc
  have ht : tick 4096 = 80961746 := by decide
  have hcert : certifiedG 4096 = (80961746 : ℝ) / 4294967296 := by
    unfold certifiedG; rw [ht]; push_cast; rfl
  have hret : retained = (4179716478 : ℝ) / 4294967296 := by
    unfold retained fineMass
    rw [← Finset.sum_div, ← Nat.cast_sum, retained_ticks]
    norm_num
  rw [hcert] at hc
  rw [hret]
  linarith

theorem tail_mass_le : (∫ z, tailDensity z) ≤ 26834 / 1000000 := by
  have hnn : 0 ≤ ∫ z, lowRemDensity z := integral_nonneg lowRemDensity_nonneg
  rw [lowRemDensity_integral] at hnn
  rw [tailDensity_integral]
  have hre := retained_error
  linarith

private theorem weighted_integrable_of_le {w : ℝ → ℝ} (hw : Integrable w)
    (s : ℝ) (f : RealL2) : Integrable (fun z ↦ w z • translateL (s * z) f) := by
  refine (hw.norm.mul_const ‖f‖).mono' ?_ (ae_of_all _ fun z ↦ ?_)
  · exact hw.aestronglyMeasurable.smul
      (((translateL_cont f).comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
  · rw [norm_smul, translateL_norm]

private def tailAverage (s : ℝ) (f : RealL2) : RealL2 :=
  ∫ z, tailDensity z • translateL (s * z) f

private def lowRemAverage (s : ℝ) (f : RealL2) : RealL2 :=
  ∫ z, lowRemDensity z • translateL (s * z) f

private theorem rectAverage_eq_integral (s : ℝ) (f : RealL2) :
    rectAverage s f = ∫ z, rectDensity z • translateL (s * z) f := by
  unfold rectAverage cellAverage rectDensity
  simp_rw [Finset.sum_smul]
  rw [(finset_sum_integrable_and_integral _ _ (fun j _ ↦ weighted_integrable_of_le (cell_integrable j) s f)).2]

private theorem kernelAverage_split (s : ℝ) (f : RealL2) :
    kernelAverage s f = rectAverage s f + lowRemAverage s f + tailAverage s f := by
  have hk : kernelAverage s f = ∫ z, unitQ z • translateL (s * z) f := by
    change (∫ z, translateL (s * z) f ∂kernelLaw) = _
    rw [kernelLaw, integral_withDensity_eq_integral_toReal_smul unitQ_measurable.ennreal_ofReal
      (ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    filter_upwards with z
    rw [ENNReal.toReal_ofReal (unitQ_nonneg z)]
  rw [hk, rectAverage_eq_integral, lowRemAverage, tailAverage]
  have i1 := weighted_integrable_of_le rect_integrable s f
  have i2 := weighted_integrable_of_le lowRemDensity_integrable s f
  have i3 := weighted_integrable_of_le tailDensity_integrable s f
  have i12 : Integrable (fun z ↦ rectDensity z • translateL (s * z) f + lowRemDensity z • translateL (s * z) f) :=
    i1.add i2
  have hsplit_int : (∫ z, unitQ z • translateL (s * z) f) =
      ∫ z, ((rectDensity z • translateL (s * z) f + lowRemDensity z • translateL (s * z) f) +
        tailDensity z • translateL (s * z) f) := by
    apply integral_congr_ae
    filter_upwards with z
    rw [unitQ_split z, add_smul, add_smul]
  rw [hsplit_int, integral_add i12 i3, integral_add i1 i2]

private theorem lowRemAverage_norm (s : ℝ) (f : RealL2) :
    ‖lowRemAverage s f‖ ≤ (8 / 1000) * ‖f‖ := by
  have h1 : ‖lowRemAverage s f‖ ≤ ∫ z, ‖lowRemDensity z • translateL (s * z) f‖ :=
    norm_integral_le_integral_norm _
  have h2 : (∫ z, ‖lowRemDensity z • translateL (s * z) f‖) = (∫ z, lowRemDensity z) * ‖f‖ := by
    simp_rw [norm_smul, Real.norm_of_nonneg (lowRemDensity_nonneg _), translateL_norm]
    rw [integral_mul_const]
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right lowRem_mass_le (norm_nonneg f))

private theorem tailAverage_norm (s : ℝ) (f : RealL2) :
    ‖tailAverage s f‖ ≤ (26834 / 1000000) * ‖f‖ := by
  have h1 : ‖tailAverage s f‖ ≤ ∫ z, ‖tailDensity z • translateL (s * z) f‖ :=
    norm_integral_le_integral_norm _
  have h2 : (∫ z, ‖tailDensity z • translateL (s * z) f‖) = (∫ z, tailDensity z) * ‖f‖ := by
    simp_rw [norm_smul, Real.norm_of_nonneg (tailDensity_nonneg _), translateL_norm]
    rw [integral_mul_const]
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right tail_mass_le (norm_nonneg f))

private theorem inner_translate_zero_of_support {f : ℝ → ℝ} (hf : MemLp f 2)
    {A B t : ℝ} (hsupp : Function.support f ⊆ Icc A B) (ht : B - A < t) :
    @inner ℝ _ _ (hf.toLp f) (translateL t (hf.toLp f)) = 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun x ↦ @inner ℝ _ _ ((hf.toLp f : ℝ → ℝ) x) ((translateL t (hf.toLp f) : ℝ → ℝ) x)) =ᵐ[volume]
      (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [hf.coeFn_toLp, translateL_ae hf t] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial]
    by_cases hfx : f x = 0
    · simp [hfx]
    · have h1 := hsupp (Function.mem_support.mpr hfx)
      have h2 : f (x + t) = 0 := by
        by_contra hne
        have hm := hsupp (Function.mem_support.mpr hne)
        linarith [h1.1, hm.2]
      simp [h2]
  rw [integral_congr_ae hae, integral_zero]

private theorem inner_f_tailAverage_zero {f : ℝ → ℝ} (hf : MemLp f 2)
    {A B s : ℝ} (hs : 0 < s) (hsupp : Function.support f ⊆ Icc A B) (hdiam : B - A ≤ 64 * s) :
    @inner ℝ _ _ (hf.toLp f) (tailAverage s (hf.toLp f)) = 0 := by
  unfold tailAverage
  have hi := weighted_integrable_of_le tailDensity_integrable s (hf.toLp f)
  rw [← integral_inner hi]
  have hae : (fun z ↦ @inner ℝ _ _ (hf.toLp f) (tailDensity z • translateL (s * z) (hf.toLp f))) =ᵐ[volume]
      (fun _ ↦ (0 : ℝ)) := by
    filter_upwards with z
    by_cases hz : 64 < z
    · rw [real_inner_smul_right,
        inner_translate_zero_of_support hf hsupp (by nlinarith : B - A < s * z), mul_zero]
    · simp [tailDensity, Set.indicator_of_notMem (show z ∉ Ioi (64:ℝ) from hz)]
  rw [integral_congr_ae hae, integral_zero]

private theorem inner_rect_tail_bound {f : ℝ → ℝ} (hf : MemLp f 2)
    {A B s : ℝ} (hs : 0 < s) (hsupp : Function.support f ⊆ Icc A B)
    {k0 : ℕ} (hk0 : 64 ≤ k0) (hk0' : k0 ≤ 4096) (hgap : B - A ≤ (64 - (k0 : ℝ) / 64) * s) :
    |@inner ℝ _ _ (rectAverage s (hf.toLp f)) (tailAverage s (hf.toLp f))| ≤
      ((∑ j ∈ Finset.Ico k0 4096, fineMass j) * (26834 / 1000000)) * ‖hf.toLp f‖ ^ 2 := by
  let u := hf.toLp f
  have hi1 := weighted_integrable_of_le rect_integrable s u
  have hi2 := weighted_integrable_of_le tailDensity_integrable s u
  change |@inner ℝ _ _ (rectAverage s u) (tailAverage s u)| ≤ _
  rw [rectAverage_eq_integral s u, real_inner_comm, ← integral_inner hi1]
  let w_hi : ℝ → ℝ := fun z1 ↦ ∑ j ∈ Finset.Ico k0 4096, cellDensity j z1
  have hw_int : Integrable w_hi :=
    (finset_sum_integrable_and_integral _ _ (fun j _ ↦ cell_integrable j)).1
  have hpt : ∀ z1 : ℝ, |@inner ℝ _ _ (tailAverage s u) (rectDensity z1 • translateL (s * z1) u)| ≤
      w_hi z1 * ((26834 / 1000000) * ‖u‖ ^ 2) := by
    intro z1
    by_cases hz1 : (k0 : ℝ) / 64 < z1
    · have hrect_eq_hi : rectDensity z1 = w_hi z1 := by
        unfold rectDensity w_hi fineSet
        rw [← Finset.sum_Ico_consecutive (f := fun j ↦ cellDensity j z1) hk0 hk0']
        have hzero : (∑ j ∈ Finset.Ico 64 k0, cellDensity j z1) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          apply Set.indicator_of_notMem
          intro hc
          have hjl : j < k0 := (Finset.mem_Ico.mp hj).2
          have hhi : fineHi j ≤ (k0 : ℝ) / 64 := by
            unfold fineHi gridPt
            have : (j : ℝ) + 1 ≤ k0 := by exact_mod_cast hjl
            push_cast
            linarith
          linarith [hc.2]
        rw [hzero, zero_add]
      rw [hrect_eq_hi, real_inner_smul_right, abs_mul]
      have hw_nn : 0 ≤ w_hi z1 := Finset.sum_nonneg fun j _ ↦
        Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (by norm_num) (fineMass_nonneg j)) z1
      rw [abs_of_nonneg hw_nn]
      apply mul_le_mul_of_nonneg_left _ hw_nn
      calc
        |@inner ℝ _ _ (tailAverage s u) (translateL (s * z1) u)|
            ≤ ‖tailAverage s u‖ * ‖translateL (s * z1) u‖ := abs_real_inner_le_norm _ _
        _ = ‖tailAverage s u‖ * ‖u‖ := by rw [translateL_norm]
        _ ≤ ((26834 / 1000000) * ‖u‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (tailAverage_norm s u) (norm_nonneg u)
        _ = (26834 / 1000000) * ‖u‖ ^ 2 := by ring
    · have hzero : @inner ℝ _ _ (tailAverage s u) (rectDensity z1 • translateL (s * z1) u) = 0 := by
        rw [real_inner_smul_right, real_inner_comm, tailAverage, ← integral_inner hi2]
        have hae : (fun z2 ↦ @inner ℝ _ _ (translateL (s * z1) u) (tailDensity z2 • translateL (s * z2) u)) =ᵐ[volume]
            (fun _ ↦ (0 : ℝ)) := by
          filter_upwards with z2
          by_cases hz2 : 64 < z2
          · rw [real_inner_smul_right]
            have hshift : @inner ℝ _ _ (translateL (s * z1) u) (translateL (s * z2) u) =
                @inner ℝ _ _ u (translateL (s * (z2 - z1)) u) := by
              rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
              have h1 : (fun x ↦ @inner ℝ _ _ ((translateL (s * z1) u : ℝ → ℝ) x) ((translateL (s * z2) u : ℝ → ℝ) x)) =ᵐ[volume]
                  (fun x ↦ f (x + s * z1) * f (x + s * z2)) := by
                filter_upwards [translateL_ae hf (s * z1), translateL_ae hf (s * z2)] with x hx1 hx2
                rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
              have h2 : (fun x ↦ @inner ℝ _ _ ((u : ℝ → ℝ) x) ((translateL (s * (z2 - z1)) u : ℝ → ℝ) x)) =ᵐ[volume]
                  (fun x ↦ f x * f (x + s * (z2 - z1))) := by
                filter_upwards [hf.coeFn_toLp, translateL_ae hf (s * (z2 - z1))] with x hx1 hx2
                rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
              rw [integral_congr_ae h1, integral_congr_ae h2, integral_translate_pair,
                show s * z2 - s * z1 = s * (z2 - z1) by ring]
              rfl
            rw [hshift, inner_translate_zero_of_support hf hsupp (by
              have hz1_le : z1 ≤ (k0 : ℝ) / 64 := le_of_not_gt hz1
              nlinarith : B - A < s * (z2 - z1)), mul_zero]
          · simp [tailDensity, Set.indicator_of_notMem (show z2 ∉ Ioi (64:ℝ) from hz2)]
        rw [integral_congr_ae hae, integral_zero, mul_zero]
      rw [hzero, abs_zero]
      have hw_nn : 0 ≤ w_hi z1 := Finset.sum_nonneg fun j _ ↦
        Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (by norm_num) (fineMass_nonneg j)) z1
      positivity
  calc
    |∫ z1, @inner ℝ _ _ (tailAverage s u) (rectDensity z1 • translateL (s * z1) u)|
        ≤ ∫ z1, |@inner ℝ _ _ (tailAverage s u) (rectDensity z1 • translateL (s * z1) u)| :=
          abs_integral_le_integral_abs
    _ ≤ ∫ z1, w_hi z1 * ((26834 / 1000000) * ‖u‖ ^ 2) := by
          apply integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (hw_int.mul_const _) (ae_of_all _ hpt)
    _ = (∫ z1, w_hi z1) * ((26834 / 1000000) * ‖u‖ ^ 2) := integral_mul_const _ _
    _ = ((∑ j ∈ Finset.Ico k0 4096, fineMass j) * (26834 / 1000000)) * ‖u‖ ^ 2 := by
          have hw_val : (∫ z1, w_hi z1) = ∑ j ∈ Finset.Ico k0 4096, fineMass j := by
            unfold w_hi
            rw [(finset_sum_integrable_and_integral _ _ (fun j _ ↦ cell_integrable j)).2]
            exact Finset.sum_congr rfl (fun j _ ↦ cell_integral j)
          rw [hw_val]
          ring

private theorem rect_tail_grains_3264 : (∑ j ∈ Finset.Ico 3264 4096, grains j) = 15248352 := by
  have h1 := massJoin (by decide) (by decide) massRow3264 massRow3328
  have h2 := massJoin (by decide) (by decide) massRow3392 massRow3456
  have h3 := massJoin (by decide) (by decide) massRow3520 massRow3584
  have h4 := massJoin (by decide) (by decide) massRow3648 massRow3712
  have h5 := massJoin (by decide) (by decide) massRow3776 massRow3840
  have h6 := massJoin (by decide) (by decide) massRow3904 massRow3968
  have h12 := massJoin (by decide) (by decide) h1 h2
  have h34 := massJoin (by decide) (by decide) h3 h4
  have h56 := massJoin (by decide) (by decide) h5 h6
  have h567 := massJoin (by decide) (by decide) h56 massRow4032
  have h14 := massJoin (by decide) (by decide) h12 h34
  have hall := massJoin (by decide) (by decide) h14 h567
  exact hall.trans (by decide)

private theorem rect_tail_grains_2496 : (∑ j ∈ Finset.Ico 2496 4096, grains j) = 37099682 := by
  have h1 := massJoin (by decide) (by decide) massRow2496 massRow2560
  have h2 := massJoin (by decide) (by decide) massRow2624 massRow2688
  have h3 := massJoin (by decide) (by decide) massRow2752 massRow2816
  have h4 := massJoin (by decide) (by decide) massRow2880 massRow2944
  have h5 := massJoin (by decide) (by decide) massRow3008 massRow3072
  have h6 := massJoin (by decide) (by decide) massRow3136 massRow3200
  have h12 := massJoin (by decide) (by decide) h1 h2
  have h34 := massJoin (by decide) (by decide) h3 h4
  have h56 := massJoin (by decide) (by decide) h5 h6
  have h14 := massJoin (by decide) (by decide) h12 h34
  have h16 := massJoin (by decide) (by decide) h14 h56
  have hall := massJoin (by decide) (by decide) h16 rect_tail_grains_3264
  exact hall.trans (by decide)

private theorem rect_tail_grains_896 : (∑ j ∈ Finset.Ico 896 4096, grains j) = 180769703 := by
  have h1 := massJoin (by decide) (by decide) massRow896 massRow960
  have h2 := massJoin (by decide) (by decide) h1 massRow1024
  have h3 := massJoin (by decide) (by decide) h2 massRange1088_2112
  have h4 := massJoin (by decide) (by decide) massRow2112 massRow2176
  have h5 := massJoin (by decide) (by decide) massRow2240 massRow2304
  have h6 := massJoin (by decide) (by decide) massRow2368 massRow2432
  have h45 := massJoin (by decide) (by decide) h4 h5
  have h46 := massJoin (by decide) (by decide) h45 h6
  have h36 := massJoin (by decide) (by decide) h3 h46
  have hall := massJoin (by decide) (by decide) h36 rect_tail_grains_2496
  exact hall.trans (by decide)

private theorem rect_tail_const_3264 :
    2 * ((∑ j ∈ Finset.Ico 3264 4096, fineMass j) * (26834 / 1000000)) + (26834 / 1000000 : ℝ) ^ 2 ≤ 10 / 10000 := by
  unfold fineMass
  rw [← Finset.sum_div, ← Nat.cast_sum, rect_tail_grains_3264]
  norm_num

private theorem rect_tail_const_2496 :
    2 * ((∑ j ∈ Finset.Ico 2496 4096, fineMass j) * (26834 / 1000000)) + (26834 / 1000000 : ℝ) ^ 2 ≤ 13 / 10000 := by
  unfold fineMass
  rw [← Finset.sum_div, ← Nat.cast_sum, rect_tail_grains_2496]
  norm_num

private theorem rect_tail_const_896 :
    2 * ((∑ j ∈ Finset.Ico 896 4096, fineMass j) * (26834 / 1000000)) + (26834 / 1000000 : ℝ) ^ 2 ≤ 31 / 10000 := by
  unfold fineMass
  rw [← Finset.sum_div, ← Nat.cast_sum, rect_tail_grains_896]
  norm_num

theorem pythag_smooth_projection {f : ℝ → ℝ} (hf : MemLp f 2)
    {u u' u'' : RealL2} (hu : u = hf.toLp f) {A B s Etail : ℝ} (hs : 0 < s)
    (h1 : orbitSlope u u') (h2 : orbitSlope u' u'')
    (hsupp : Function.support f ⊆ Icc A B)
    {k0 : ℕ} (hk0 : 64 ≤ k0) (hk0' : k0 ≤ 4096)
    (hgap : B - A ≤ (64 - (k0 : ℝ) / 64) * s)
    (hEtail : 2 * ((∑ j ∈ Finset.Ico k0 4096, fineMass j) * (26834 / 1000000)) + (26834 / 1000000 : ℝ) ^ 2 ≤ Etail) :
    ‖spectralMap s u‖ ≤
      Real.sqrt ((‖projected s u‖ + s ^ 2 / (8 * 16 ^ 2) * ‖u''‖) ^ 2 + Etail * ‖u‖ ^ 2) +
        (8 / 1000) * ‖u‖ := by
  have hdiam : B - A ≤ 64 * s := by
    have hk0_nn : (0 : ℝ) ≤ (k0 : ℝ) / 64 := by positivity
    nlinarith
  have hsplit : spectralMap s u = (u - rectAverage s u - tailAverage s u) - lowRemAverage s u := by
    change u - kernelAverage s u = _
    rw [kernelAverage_split s u]
    abel
  have htri : ‖spectralMap s u‖ ≤ ‖u - rectAverage s u - tailAverage s u‖ + ‖lowRemAverage s u‖ := by
    rw [hsplit]
    exact norm_sub_le _ _
  have hlow := lowRemAverage_norm s u
  have hpyth_sq : ‖u - rectAverage s u - tailAverage s u‖ ^ 2 ≤
      ‖u - rectAverage s u‖ ^ 2 + Etail * ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real]
    have hinner : @inner ℝ _ _ (u - rectAverage s u) (tailAverage s u) =
        -@inner ℝ _ _ (rectAverage s u) (tailAverage s u) := by
      rw [inner_sub_left, hu, inner_f_tailAverage_zero hf hs hsupp hdiam, zero_sub]
    have hrect_bd : |@inner ℝ _ _ (rectAverage s u) (tailAverage s u)| ≤
        ((∑ j ∈ Finset.Ico k0 4096, fineMass j) * (26834 / 1000000)) * ‖u‖ ^ 2 := by
      rw [hu]
      exact inner_rect_tail_bound hf hs hsupp hk0 hk0' hgap
    have htail_bd := tailAverage_norm s u
    have htail_sq : ‖tailAverage s u‖ ^ 2 ≤ (26834 / 1000000 : ℝ) ^ 2 * ‖u‖ ^ 2 := by
      have := (sq_le_sq₀ (norm_nonneg _) (by positivity : (0:ℝ) ≤ (26834 / 1000000) * ‖u‖)).mpr htail_bd
      linarith [show ((26834 / 1000000 : ℝ) * ‖u‖) ^ 2 = (26834 / 1000000 : ℝ) ^ 2 * ‖u‖ ^ 2 by ring]
    have hneg_inner : -2 * @inner ℝ _ _ (u - rectAverage s u) (tailAverage s u) ≤
        2 * (((∑ j ∈ Finset.Ico k0 4096, fineMass j) * (26834 / 1000000)) * ‖u‖ ^ 2) := by
      rw [hinner]
      have habs : @inner ℝ _ _ (rectAverage s u) (tailAverage s u) ≤
          |@inner ℝ _ _ (rectAverage s u) (tailAverage s u)| := le_abs_self _
      linarith
    have hE_mul := mul_le_mul_of_nonneg_right hEtail (sq_nonneg ‖u‖)
    linarith
  have hchord : ‖u - rectAverage s u‖ ≤ ‖projected s u‖ + s ^ 2 / (8 * 16 ^ 2) * ‖u''‖ := by
    let v := ∑ j ∈ fineSet, fineMass j • chordPath j s u (mid j)
    have hE : ∀ j ∈ fineSet, ∀ z ∈ cell j,
        ‖path s u z - chordPath j s u z‖ ≤ s ^ 2 / (8 * 16 ^ 2) * ‖u''‖ := by
      intro j _ z hz
      obtain ⟨hl, hh⟩ := fine_in_coarse j
      have hz' : z ∈ Icc (coarseLo j) (coarseHi j) := ⟨hl.trans hz.1.le, hz.2.trans hh⟩
      have hC := chord_error (orbit_square_error h1 h2) (mul_lt_mul_of_pos_left (coarse_strict j) hs)
        (show s * z ∈ Icc (s * coarseLo j) (s * coarseHi j) from
          ⟨mul_le_mul_of_nonneg_left hz'.1 hs.le, mul_le_mul_of_nonneg_left hz'.2 hs.le⟩)
      rw [chord_scale hs.ne'] at hC
      apply hC.trans
      have hv := sq_nonneg (2 * z - coarseHi j - coarseLo j)
      have hw := coarse_width j
      have hm : (z - coarseLo j) * (coarseHi j - z) ≤ 1 / (4 * 16 ^ 2 : ℝ) := by
        rw [show coarseHi j = coarseLo j + 1 / 16 by linarith] at hv ⊢
        nlinarith only [hv]
      calc
        _ = (s ^ 2 * ‖u''‖ / 2) * ((z - coarseLo j) * (coarseHi j - z)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring)
    have hb : ‖rectAverage s u - v‖ ≤ retained * (s ^ 2 / (8 * 16 ^ 2) * ‖u''‖) := by
      unfold rectAverage v retained
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj ↦ cell_projection j s u (hE j hj)))
    have hret_le : retained * (s ^ 2 / (8 * 16 ^ 2) * ‖u''‖) ≤ s ^ 2 / (8 * 16 ^ 2) * ‖u''‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right retained_le (by positivity)
    have heq : u - rectAverage s u = projected s u - (rectAverage s u - v) := by
      change u - rectAverage s u = (u - v) - (rectAverage s u - v)
      abel
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hb.trans hret_le))
  have hchord_sq : ‖u - rectAverage s u‖ ^ 2 ≤
      (‖projected s u‖ + s ^ 2 / (8 * 16 ^ 2) * ‖u''‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hchord
  have hmain : ‖u - rectAverage s u - tailAverage s u‖ ≤
      Real.sqrt ((‖projected s u‖ + s ^ 2 / (8 * 16 ^ 2) * ‖u''‖) ^ 2 + Etail * ‖u‖ ^ 2) := by
    rw [Real.le_sqrt (norm_nonneg _) (by
      have hEnn : 0 ≤ Etail := le_trans (by
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico k0 4096, fineMass j :=
          Finset.sum_nonneg (fun j _ ↦ fineMass_nonneg j)
        positivity) hEtail
      positivity)]
    linarith
  linarith

theorem pythag_tier_bound {f : ℝ → ℝ} (hf : MemLp f 2)
    {u u' u'' : RealL2} (hu : u = hf.toLp f) {A B s : ℝ} (hs : 0 < s)
    (h1 : orbitSlope u u') (h2 : orbitSlope u' u'')
    (hsupp : Function.support f ⊆ Icc A B) (hdiam : B - A ≤ 37) :
    (3 ≤ s → ‖spectralMap s u‖ ≤
      Real.sqrt ((‖projected s u‖ + s ^ 2 / (8 * 16 ^ 2) * ‖u''‖) ^ 2 + (10 / 10000) * ‖u‖ ^ 2) +
        (8 / 1000) * ‖u‖) ∧
    (3 / 2 ≤ s → ‖spectralMap s u‖ ≤
      Real.sqrt ((‖projected s u‖ + s ^ 2 / (8 * 16 ^ 2) * ‖u''‖) ^ 2 + (13 / 10000) * ‖u‖ ^ 2) +
        (8 / 1000) * ‖u‖) ∧
    (3 / 4 ≤ s → ‖spectralMap s u‖ ≤
      Real.sqrt ((‖projected s u‖ + s ^ 2 / (8 * 16 ^ 2) * ‖u''‖) ^ 2 + (31 / 10000) * ‖u‖ ^ 2) +
        (8 / 1000) * ‖u‖) := by
  refine ⟨fun h3 ↦ ?_, fun h32 ↦ ?_, fun h34 ↦ ?_⟩
  · exact pythag_smooth_projection hf hu hs h1 h2 hsupp (k0 := 3264) (by decide) (by decide)
      (by norm_num; linarith) rect_tail_const_3264
  · exact pythag_smooth_projection hf hu hs h1 h2 hsupp (k0 := 2496) (by decide) (by decide)
      (by norm_num; linarith) rect_tail_const_2496
  · exact pythag_smooth_projection hf hu hs h1 h2 hsupp (k0 := 896) (by decide) (by decide)
      (by norm_num; linarith) rect_tail_const_896

end WideSpline29

end

namespace WideSpline29

open Set MeasureTheory AquilaSpline AquilaSpline.KernelCert AquilaSpline.NodeCert

def pythagE (l : ℤ) : ℕ :=
  if 12582912 ≤ l then 10
  else if 6291456 ≤ l then 13
  else 31

def smoothTick29 (l : ℤ) (raw curvature projected : ℕ) : ℕ :=
  let pc := projected + ceilDiv (l.toNat ^ 2 * curvature) (posUnit ^ 2 * 2048)
  if 3145728 ≤ l then
    sqrtUp (pc ^ 2 * 10000 + pythagE l * raw ^ 2) (10000 * NodeCert.normUnit ^ 2) + ceilDiv (8 * raw) 1000
  else
    pc + ceilDiv (26834 * raw) 1000000

noncomputable section

private theorem tick_sqrt_pythag (pc raw eNum : ℕ) :
    Real.sqrt ((tickValue pc) ^ 2 + ((eNum : ℝ) / 10000) * (tickValue raw) ^ 2) ≤
      tickValue (sqrtUp (pc ^ 2 * 10000 + eNum * raw ^ 2) (10000 * NodeCert.normUnit ^ 2)) := by
  have hb : 0 < 10000 * NodeCert.normUnit ^ 2 := by
    exact mul_pos (by decide) (pow_pos normUnit_pos 2)
  have h := sqrtUp_proves (pc ^ 2 * 10000 + eNum * raw ^ 2) hb
  have hr : ((pc ^ 2 * 10000 + eNum * raw ^ 2 : ℕ) : ℝ) * (NodeCert.normUnit : ℝ) ^ 2 ≤
      ((sqrtUp (pc ^ 2 * 10000 + eNum * raw ^ 2) (10000 * NodeCert.normUnit ^ 2) : ℕ) : ℝ) ^ 2 *
        ((10000 * NodeCert.normUnit ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
  rw [Real.sqrt_le_iff]
  refine ⟨tickValue_nonneg _, ?_⟩
  unfold tickValue
  have hnu : (0 : ℝ) < NodeCert.normUnit := by exact_mod_cast normUnit_pos
  push_cast at hr ⊢
  rw [div_pow, div_pow, div_pow]
  have hden : (0 : ℝ) < 10000 * (NodeCert.normUnit : ℝ) ^ 2 := by positivity
  have h1 : (pc : ℝ) ^ 2 / (NodeCert.normUnit : ℝ) ^ 2 +
      (eNum : ℝ) / 10000 * ((raw : ℝ) ^ 2 / (NodeCert.normUnit : ℝ) ^ 2) =
      ((pc : ℝ) ^ 2 * 10000 + (eNum : ℝ) * (raw : ℝ) ^ 2) / (10000 * (NodeCert.normUnit : ℝ) ^ 2) := by
    field_simp [hnu.ne']
  rw [h1, div_le_div_iff₀ hden (pow_pos hnu 2)]
  nlinarith

theorem smoothTick29_bound {f : ℝ → ℝ} (hf : MemLp f 2) {u u' u'' : RealL2}
    (hu : u = hf.toLp f) {A B : ℝ} {l : ℤ} (hl : 0 < l)
    (h1 : orbitSlope u u') (h2 : orbitSlope u' u'')
    (hsupp : Function.support f ⊆ Icc A B) (hdiam : B - A ≤ 37)
    {raw curv proj : ℕ}
    (hraw : ‖u‖ ≤ tickValue raw)
    (hcurv : ‖u''‖ ≤ tickValue curv)
    (hproj : ‖projected (position l) u‖ ≤ tickValue proj) :
    ‖spectralMap (position l) u‖ ≤ tickValue (smoothTick29 l raw curv proj) := by
  have hs : 0 < position l := position_pos hl
  have hchord_tick : position l ^ 2 / (8 * 16 ^ 2) * ‖u''‖ ≤
      tickValue (ceilDiv (l.toNat ^ 2 * curv) (posUnit ^ 2 * 2048)) := by
    have hle : position l ^ 2 / (8 * 16 ^ 2) * ‖u''‖ ≤ position l ^ 2 / (8 * 16 ^ 2) * tickValue curv :=
      mul_le_mul_of_nonneg_left hcurv (by positivity)
    apply hle.trans
    have hb : 0 < posUnit ^ 2 * 2048 := by decide
    have hceil : ((l.toNat ^ 2 * curv : ℕ) : ℝ) ≤
        (ceilDiv (l.toNat ^ 2 * curv) (posUnit ^ 2 * 2048) : ℝ) * ((posUnit ^ 2 * 2048 : ℕ) : ℝ) := by
      exact_mod_cast ceilDiv_upper (l.toNat ^ 2 * curv) hb
    rw [position_nat hl.le]
    unfold tickValue
    have hpu : (0 : ℝ) < posUnit := by exact_mod_cast posUnit_pos
    have hnu : (0 : ℝ) < NodeCert.normUnit := by exact_mod_cast normUnit_pos
    push_cast at hceil ⊢
    rw [show ((l.toNat : ℝ) / (posUnit : ℝ)) ^ 2 / (8 * 16 ^ 2) * ((curv : ℝ) / (NodeCert.normUnit : ℝ)) =
      ((l.toNat : ℝ) ^ 2 * (curv : ℝ)) / (((posUnit : ℝ) ^ 2 * 2048) * (NodeCert.normUnit : ℝ)) by
      field_simp [hpu.ne', hnu.ne']; ring]
    rw [div_le_div_iff₀ (by positivity) hnu]
    nlinarith only [hceil, hnu]
  let pc := proj + ceilDiv (l.toNat ^ 2 * curv) (posUnit ^ 2 * 2048)
  have hpc : ‖projected (position l) u‖ + position l ^ 2 / (8 * 16 ^ 2) * ‖u''‖ ≤ tickValue pc := by
    dsimp [pc]; rw [tickValue_add]; linarith
  by_cases h34 : 3145728 ≤ l
  · have hpos34 : (3 / 4 : ℝ) ≤ position l := by
      have : (3145728 : ℝ) ≤ (l : ℝ) := by exact_mod_cast h34
      unfold position posUnit; linarith
    have hlow_tick : (8 / 1000 : ℝ) * ‖u‖ ≤ tickValue (ceilDiv (8 * raw) 1000) := by
      have hle : (8 / 1000 : ℝ) * ‖u‖ ≤ (8 / 1000 : ℝ) * tickValue raw :=
        mul_le_mul_of_nonneg_left hraw (by norm_num)
      apply hle.trans
      have hceil : ((8 * raw : ℕ) : ℝ) ≤ (ceilDiv (8 * raw) 1000 : ℝ) * 1000 := by
        exact_mod_cast ceilDiv_upper (8 * raw) (by decide : 0 < 1000)
      unfold tickValue
      have hnu : (0 : ℝ) < NodeCert.normUnit := by exact_mod_cast normUnit_pos
      push_cast at hceil ⊢
      rw [show (8 / 1000 : ℝ) * ((raw : ℝ) / (NodeCert.normUnit : ℝ)) =
        (8 * (raw : ℝ)) / (1000 * (NodeCert.normUnit : ℝ)) by ring]
      rw [div_le_div_iff₀ (by positivity) hnu]
      nlinarith only [hceil, hnu]
    obtain ⟨ht3, ht32, ht34⟩ := pythag_tier_bound hf hu hs h1 h2 hsupp hdiam
    have htier : ‖spectralMap (position l) u‖ ≤
        Real.sqrt ((‖projected (position l) u‖ + position l ^ 2 / (8 * 16 ^ 2) * ‖u''‖) ^ 2 +
          ((pythagE l : ℝ) / 10000) * ‖u‖ ^ 2) + (8 / 1000) * ‖u‖ := by
      unfold pythagE
      split_ifs with h3 h32
      · have hp3 : (3 : ℝ) ≤ position l := by
          have : (12582912 : ℝ) ≤ (l : ℝ) := by exact_mod_cast h3
          unfold position posUnit; linarith
        simpa using ht3 hp3
      · have hp32 : (3 / 2 : ℝ) ≤ position l := by
          have : (6291456 : ℝ) ≤ (l : ℝ) := by exact_mod_cast h32
          unfold position posUnit; linarith
        simpa using ht32 hp32
      · simpa using ht34 hpos34
    have hsq_mono : Real.sqrt ((‖projected (position l) u‖ + position l ^ 2 / (8 * 16 ^ 2) * ‖u''‖) ^ 2 +
          ((pythagE l : ℝ) / 10000) * ‖u‖ ^ 2) ≤
        Real.sqrt ((tickValue pc) ^ 2 + ((pythagE l : ℝ) / 10000) * (tickValue raw) ^ 2) := by
      apply Real.sqrt_le_sqrt
      have hsq1 := (sq_le_sq₀ (by positivity) (tickValue_nonneg pc)).mpr hpc
      have hsq2 := (sq_le_sq₀ (norm_nonneg _) (tickValue_nonneg raw)).mpr hraw
      have he_nn : (0 : ℝ) ≤ (pythagE l : ℝ) / 10000 := by positivity
      nlinarith only [hsq1, hsq2, he_nn]
    have hmain := hsq_mono.trans (tick_sqrt_pythag pc raw (pythagE l))
    unfold smoothTick29
    rw [ite_eq_left h34, tickValue_add]
    dsimp only [pc] at hmain
    linarith
  · have hsp := smooth_projection hs h1 h2
    have hrem : (1 - retained) * ‖u‖ ≤ tickValue (ceilDiv (26834 * raw) 1000000) := by
      have h1' : (1 - retained) * ‖u‖ ≤ (26834 / 1000000 : ℝ) * tickValue raw :=
        mul_le_mul retained_error hraw (norm_nonneg _) (by norm_num)
      apply h1'.trans
      have hceil : ((26834 * raw : ℕ) : ℝ) ≤ (ceilDiv (26834 * raw) 1000000 : ℝ) * 1000000 := by
        exact_mod_cast ceilDiv_upper (26834 * raw) (by decide : 0 < 1000000)
      unfold tickValue
      have hnu : (0 : ℝ) < NodeCert.normUnit := by exact_mod_cast normUnit_pos
      push_cast at hceil ⊢
      rw [show (26834 / 1000000 : ℝ) * ((raw : ℝ) / (NodeCert.normUnit : ℝ)) =
        (26834 * (raw : ℝ)) / (1000000 * (NodeCert.normUnit : ℝ)) by ring]
      rw [div_le_div_iff₀ (by positivity) hnu]
      nlinarith only [hceil, hnu]
    unfold smoothTick29
    rw [ite_eq_right h34, tickValue_add]
    dsimp only [pc] at hpc
    linarith

end

end WideSpline29

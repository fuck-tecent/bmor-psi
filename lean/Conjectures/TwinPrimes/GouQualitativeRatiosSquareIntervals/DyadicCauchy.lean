import Mathlib
import Conjectures.TwinPrimes.GouQualitativeRatiosSquareIntervals.MellinAmplitudes
import Conjectures.TwinPrimes.GouQualitativeRatiosSquareIntervals.RatiosDerivQual

open Complex Filter MeasureTheory Set
open scoped Topology Interval

noncomputable section

namespace GouQualitativeRatiosSquareIntervals

/-- Continuity of the windowed integral `y ↦ ∫ t in (max U y)..(min (2*U) (y+L)), F t`. -/
lemma continuousOn_window_integral {F : ℝ → ℂ} {U L : ℝ} (hL : 0 < L) (hLU : L ≤ U)
    (hF : ContinuousOn F (Set.Icc U (2 * U))) :
    ContinuousOn (fun y : ℝ ↦ ∫ t : ℝ in (max U y)..(min (2 * U) (y + L)), F t)
      (Set.Icc (U - L) (2 * U)) := by
  have hUpos : 0 < U := lt_of_lt_of_le hL hLU
  have hF_int : IntervalIntegrable F volume U (2 * U) :=
    (hF.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  have hP_cont : ContinuousOn (fun x : ℝ ↦ ∫ t : ℝ in U..x, F t) (Set.Icc U (2 * U)) := by
    have h := intervalIntegral.continuousOn_primitive_interval (f := F) (μ := volume) (a := U) (b := 2 * U)
      (by rw [Set.uIcc_of_le (by linarith)]; exact hF.integrableOn_Icc (μ := volume))
    rwa [Set.uIcc_of_le (by linarith)] at h
  have hmax_mem : ∀ y ∈ Set.Icc (U - L) (2 * U), max U y ∈ Set.Icc U (2 * U) := fun y hy ↦
    ⟨le_max_left _ _, max_le (by linarith) hy.2⟩
  have hmin_mem : ∀ y ∈ Set.Icc (U - L) (2 * U), min (2 * U) (y + L) ∈ Set.Icc U (2 * U) := fun y hy ↦
    ⟨le_min (by linarith) (by linarith [hy.1]), min_le_left _ _⟩
  have h1 : ContinuousOn (fun y : ℝ ↦ ∫ t : ℝ in U..(min (2 * U) (y + L)), F t) (Set.Icc (U - L) (2 * U)) :=
    hP_cont.comp (continuous_const.min (continuous_id.add continuous_const)).continuousOn hmin_mem
  have h2 : ContinuousOn (fun y : ℝ ↦ ∫ t : ℝ in U..(max U y), F t) (Set.Icc (U - L) (2 * U)) :=
    hP_cont.comp (continuous_const.max continuous_id).continuousOn hmax_mem
  refine (h1.sub h2).congr fun y hy ↦ ?_
  have hmem1 := hmax_mem y hy
  have hmem2 := hmin_mem y hy
  have hle : max U y ≤ min (2 * U) (y + L) :=
    max_le (le_min (by linarith) (by linarith [hy.1])) (le_min hy.2 (by linarith))
  have hi1 : IntervalIntegrable F volume U (max U y) :=
    (hF.mono (by rw [Set.uIcc_of_le hmem1.1]; exact Set.Icc_subset_Icc le_rfl hmem1.2)).intervalIntegrable
  have hi2 : IntervalIntegrable F volume (max U y) (min (2 * U) (y + L)) :=
    (hF.mono (by rw [Set.uIcc_of_le hle]; exact Set.Icc_subset_Icc hmem1.1 hmem2.2)).intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  dsimp only [Pi.sub_apply]
  rw [← hadd]
  ring

/-- Window-average Cauchy–Schwarz bound on `[U, 2*U]`. -/
theorem norm_integral_sq_le_window_avg {F : ℝ → ℂ} {U L : ℝ}
    (hL : 0 < L) (hLU : L ≤ U) (hF : ContinuousOn F (Set.Icc U (2 * U))) :
    ‖∫ t : ℝ in U..(2 * U), F t‖ ^ 2 ≤
      ((U + L) / L ^ 2) *
        ∫ y : ℝ in (U - L)..(2 * U), ‖∫ t : ℝ in (max U y)..(min (2 * U) (y + L)), F t‖ ^ 2 := by
  have hUpos : 0 < U := lt_of_lt_of_le hL hLU
  have hUL : U - L ≤ 2 * U := by linarith
  have hU2U : U ≤ 2 * U := by linarith
  -- Step 1: Fubini identity L * ∫_U^{2U} F = ∫_{U-L}^{2U} (∫_{max U y}^{min (2U) (y+L)} F) dy
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ p.1 + L}
  have hS_meas : MeasurableSet S :=
    (isClosed_le continuous_fst continuous_snd).measurableSet.inter
      (isClosed_le continuous_snd (continuous_fst.add continuous_const)).measurableSet
  let K : ℝ → ℝ → ℂ := fun y t ↦ Set.indicator S (fun p ↦ F p.2) (y, t)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg (F U)) (hM U ⟨le_rfl, hU2U⟩)
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Set.Ioc (U - L) (2 * U))).prod (volume.restrict (Set.Ioc U (2 * U)))) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry K)
        ((volume.restrict (Set.Ioc (U - L) (2 * U))).prod (volume.restrict (Set.Ioc U (2 * U)))) := by
      rw [Measure.prod_restrict]
      have hFc : ContinuousOn (fun p : ℝ × ℝ ↦ F p.2) (Set.Icc (U - L) (2 * U) ×ˢ Set.Icc U (2 * U)) :=
        hF.comp continuousOn_snd fun _ hp ↦ hp.2
      have hFm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.2)
          ((volume.prod volume).restrict (Set.Ioc (U - L) (2 * U) ×ˢ Set.Ioc U (2 * U))) :=
        (hFc.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      exact hFm.indicator hS_meas
    refine (integrable_const M).mono' hmeas ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    dsimp [Function.uncurry, K]
    by_cases hmem : p ∈ S
    · rw [Set.indicator_of_mem hmem]
      exact hM p.2 (Set.Ioc_subset_Icc_self hp.2)
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      exact hM_nn
  have hswap := MeasureTheory.integral_integral_swap hK_int
  -- Evaluate LHS of hswap (integral over t first)
  have hLHS : (∫ y : ℝ in Set.Ioc (U - L) (2 * U), ∫ t : ℝ in Set.Ioc U (2 * U), K y t) =
      ∫ y : ℝ in (U - L)..(2 * U), ∫ t : ℝ in (max U y)..(min (2 * U) (y + L)), F t := by
    rw [intervalIntegral.integral_of_le hUL]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    have hle : max U y ≤ min (2 * U) (y + L) :=
      max_le (le_min hU2U (by linarith [hy.1])) (le_min hy.2 (by linarith))
    rw [intervalIntegral.integral_of_le hle]
    conv_rhs => rw [← integral_Icc_eq_integral_Ioc]
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Icc]
    have hae : (fun t : ℝ ↦ Set.indicator (Set.Ioc U (2 * U)) (K y) t) =ᵐ[volume]
        Set.indicator (Set.Icc (max U y) (min (2 * U) (y + L))) F := by
      have hneU : ∀ᵐ t : ℝ ∂volume, t ≠ U := by
        rw [ae_iff]; simp
      filter_upwards [hneU] with t htU
      by_cases h1 : t ∈ Set.Icc (max U y) (min (2 * U) (y + L))
      · have ht_gt : U < t := lt_of_le_of_ne (le_trans (le_max_left U y) h1.1) htU.symm
        have ht_le : t ≤ 2 * U := le_trans h1.2 (min_le_left _ _)
        have hS_in : (y, t) ∈ S := ⟨le_trans (le_max_right U y) h1.1, le_trans h1.2 (min_le_right _ _)⟩
        simp [Set.indicator, ht_gt, ht_le, K, hS_in, h1]
      · simp only [Set.indicator_of_notMem h1]
        by_cases h2 : t ∈ Set.Ioc U (2 * U)
        · rw [Set.indicator_of_mem h2]
          have hnotS : (y, t) ∉ S := fun hS_in ↦
            h1 ⟨max_le h2.1.le hS_in.1, le_min h2.2 hS_in.2⟩
          simp [K, hnotS]
        · rw [Set.indicator_of_notMem h2]
    exact integral_congr_ae hae
  -- Evaluate RHS of hswap (integral over y first)
  have hRHS : (∫ t : ℝ in Set.Ioc U (2 * U), ∫ y : ℝ in Set.Ioc (U - L) (2 * U), K y t) =
      (L : ℂ) * ∫ t : ℝ in U..(2 * U), F t := by
    rw [intervalIntegral.integral_of_le hU2U, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hsub : Set.Icc (t - L) t ⊆ Set.Icc (U - L) (2 * U) :=
      Set.Icc_subset_Icc (by linarith [ht.1]) ht.2
    have heq_y : (∫ y : ℝ in Set.Ioc (U - L) (2 * U), K y t) =
        ∫ y : ℝ in Set.Icc (t - L) t, F t := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae ?_
      have hneUL : ∀ᵐ y : ℝ ∂volume, y ≠ U - L := by rw [ae_iff]; simp
      filter_upwards [hneUL] with y hyUL
      by_cases h1 : y ∈ Set.Icc (t - L) t
      · have hy_gt : U - L < y := lt_of_le_of_ne (by linarith [ht.1, h1.1]) hyUL.symm
        have hy_le : y ≤ 2 * U := by linarith [ht.2, h1.2]
        have hS_in : (y, t) ∈ S := ⟨h1.2, by linarith [h1.1]⟩
        simp [Set.indicator, hy_gt, hy_le, K, hS_in, h1]
      · simp only [Set.indicator_of_notMem h1]
        by_cases h2 : y ∈ Set.Ioc (U - L) (2 * U)
        · rw [Set.indicator_of_mem h2]
          have hnotS : (y, t) ∉ S := fun hS_in ↦ h1 ⟨by linarith [hS_in.2], hS_in.1⟩
          simp [K, hnotS]
        · rw [Set.indicator_of_notMem h2]
    rw [heq_y, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : t - L ≤ t),
      intervalIntegral.integral_const, Complex.real_smul]
    have hlen : t - (t - L) = L := by ring
    rw [hlen]
  have hid : (L : ℂ) * ∫ t : ℝ in U..(2 * U), F t =
      ∫ y : ℝ in (U - L)..(2 * U), ∫ t : ℝ in (max U y)..(min (2 * U) (y + L)), F t :=
    hRHS.symm.trans (hswap.symm.trans hLHS)
  -- Step 2: Cauchy–Schwarz on [U - L, 2 * U]
  let g : ℝ → ℝ := fun y ↦ ‖∫ t : ℝ in (max U y)..(min (2 * U) (y + L)), F t‖
  have hg_cont : ContinuousOn g (Set.Icc (U - L) (2 * U)) :=
    (continuousOn_window_integral hL hLU hF).norm
  have hg_int : IntervalIntegrable g volume (U - L) (2 * U) :=
    (hg_cont.mono (by rw [Set.uIcc_of_le hUL])).intervalIntegrable
  have hg2_int : IntervalIntegrable (fun y ↦ g y ^ 2) volume (U - L) (2 * U) :=
    ((hg_cont.pow 2).mono (by rw [Set.uIcc_of_le hUL])).intervalIntegrable
  have hnorm_le : L * ‖∫ t : ℝ in U..(2 * U), F t‖ ≤ ∫ y : ℝ in (U - L)..(2 * U), g y := by
    have h1 : ‖(L : ℂ) * ∫ t : ℝ in U..(2 * U), F t‖ = L * ‖∫ t : ℝ in U..(2 * U), F t‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le]
    rw [← h1, hid]
    exact intervalIntegral.norm_integral_le_integral_norm hUL
  have hCS : (∫ y : ℝ in (U - L)..(2 * U), g y) ^ 2 ≤
      (U + L) * ∫ y : ℝ in (U - L)..(2 * U), g y ^ 2 := by
    set A : ℝ := ∫ y : ℝ in (U - L)..(2 * U), g y
    set B : ℝ := ∫ y : ℝ in (U - L)..(2 * U), g y ^ 2
    set len : ℝ := U + L
    have hlen_pos : 0 < len := by dsimp [len]; linarith
    set c : ℝ := A / len
    have hnonneg : 0 ≤ ∫ y : ℝ in (U - L)..(2 * U), (g y - c) ^ 2 :=
      intervalIntegral.integral_nonneg hUL fun y _ ↦ sq_nonneg _
    have hexpand : (∫ y : ℝ in (U - L)..(2 * U), (g y - c) ^ 2) = B - A ^ 2 / len := by
      have hpt : ∀ y : ℝ, (g y - c) ^ 2 = g y ^ 2 - (2 * c) * g y + c ^ 2 := fun y ↦ by ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_add (hg2_int.sub (hg_int.const_mul (2 * c))) intervalIntegrable_const,
        intervalIntegral.integral_sub hg2_int (hg_int.const_mul (2 * c)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      have hdiff : 2 * U - (U - L) = len := by dsimp [len]; ring
      rw [hdiff]
      dsimp [A, B, c]
      field_simp [hlen_pos.ne']
      ring
    rw [hexpand] at hnonneg
    have hle : A ^ 2 / len ≤ B := by linarith
    exact ((div_le_iff₀ hlen_pos).mp hle).trans_eq (mul_comm _ _)
  have hsq : (L * ‖∫ t : ℝ in U..(2 * U), F t‖) ^ 2 ≤
      (U + L) * ∫ y : ℝ in (U - L)..(2 * U), g y ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hnorm_le 2).trans hCS
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  rw [mul_pow] at hsq
  calc ‖∫ t : ℝ in U..(2 * U), F t‖ ^ 2
      = (L ^ 2 * ‖∫ t : ℝ in U..(2 * U), F t‖ ^ 2) / L ^ 2 := by field_simp [hL2.ne']
    _ ≤ ((U + L) * ∫ y : ℝ in (U - L)..(2 * U), g y ^ 2) / L ^ 2 :=
        div_le_div_of_nonneg_right hsq hL2.le
    _ = ((U + L) / L ^ 2) * ∫ y : ℝ in (U - L)..(2 * U), g y ^ 2 := by ring

/-- Exact Fejér correlation identity for the window average of `‖∫_{max U y}^{min (2U) (y+L)} G‖^2`. -/
theorem window_avg_norm_sq_eq {G : ℝ → ℂ} {U L : ℝ}
    (hL : 0 < L) (hLU : L ≤ U) (hG : ContinuousOn G (Set.Icc U (2 * U))) :
    (∫ y : ℝ in (U - L)..(2 * U),
        ‖∫ t : ℝ in (max U y)..(min (2 * U) (y + L)), G t‖ ^ 2) =
      L * (∫ τ : ℝ in (-L)..L, ((1 - |τ| / L : ℝ) : ℂ) *
        ∫ x : ℝ in (max U (U - τ))..(min (2 * U) (2 * U - τ)),
          G (x + τ) * starRingEnd ℂ (G x)).re := by
  have hUpos : 0 < U := lt_of_lt_of_le hL hLU
  have hUL : U - L ≤ 2 * U := by linarith
  have hU2U : U ≤ 2 * U := by linarith
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg (G U)) (hM U ⟨le_rfl, hU2U⟩)
  -- Step 1: lift real norm-squared integral to .re of complex double integral
  let I : ℝ → ℂ := fun y ↦ ∫ t : ℝ in (max U y)..(min (2 * U) (y + L)), G t
  have hI_cont : ContinuousOn I (Set.Icc (U - L) (2 * U)) :=
    continuousOn_window_integral hL hLU hG
  have hI_mul_int : IntervalIntegrable (fun y ↦ I y * starRingEnd ℂ (I y)) volume (U - L) (2 * U) := by
    have hc : ContinuousOn (fun y ↦ I y * starRingEnd ℂ (I y)) (Set.Icc (U - L) (2 * U)) :=
      hI_cont.mul (Complex.continuous_conj.comp_continuousOn hI_cont)
    exact (hc.mono (by rw [Set.uIcc_of_le hUL])).intervalIntegrable
  have hreal_eq_re : (∫ y : ℝ in (U - L)..(2 * U), ‖I y‖ ^ 2) =
      (∫ y : ℝ in (U - L)..(2 * U), I y * starRingEnd ℂ (I y)).re := by
    have hpt : ∀ y : ℝ, ‖I y‖ ^ 2 = Complex.reCLM (I y * starRingEnd ℂ (I y)) := fun y ↦ by
      rw [Complex.reCLM_apply, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hpt, intervalIntegral.integral_of_le hUL]
    exact Complex.reCLM.integral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hUL).mp hI_mul_int)
  -- Step 2: prove the complex Fubini identity
  have hcomplex_eq :
      (∫ y : ℝ in (U - L)..(2 * U), I y * starRingEnd ℂ (I y)) =
      (L : ℂ) * ∫ τ : ℝ in (-L)..L, ((1 - |τ| / L : ℝ) : ℂ) *
        ∫ x : ℝ in (max U (U - τ))..(min (2 * U) (2 * U - τ)),
          G (x + τ) * starRingEnd ℂ (G x) := by
    let T3 : Set (ℝ × (ℝ × ℝ)) :=
      {q | q.1 ≤ q.2.1 ∧ q.2.1 ≤ q.1 + L ∧ q.1 ≤ q.2.2 ∧ q.2.2 ≤ q.1 + L}
    have hT3_meas : MeasurableSet T3 := by
      have c1 : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.1 ≤ q.2.1} :=
        (isClosed_le continuous_fst (continuous_fst.comp continuous_snd)).measurableSet
      have c2 : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.2.1 ≤ q.1 + L} :=
        (isClosed_le (continuous_fst.comp continuous_snd) (continuous_fst.add continuous_const)).measurableSet
      have c3 : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.1 ≤ q.2.2} :=
        (isClosed_le continuous_fst (continuous_snd.comp continuous_snd)).measurableSet
      have c4 : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.2.2 ≤ q.1 + L} :=
        (isClosed_le (continuous_snd.comp continuous_snd) (continuous_fst.add continuous_const)).measurableSet
      exact c1.inter (c2.inter (c3.inter c4))
    let H3 : ℝ → ℝ × ℝ → ℂ := fun y sx ↦
      Set.indicator T3 (fun q ↦ G q.2.1 * starRingEnd ℂ (G q.2.2)) (y, sx)
    let μy : Measure ℝ := volume.restrict (Set.Ioc (U - L) (2 * U))
    let μx : Measure ℝ := volume.restrict (Set.Ioc U (2 * U))
    have hH3_int : Integrable (Function.uncurry H3) (μy.prod (μx.prod μx)) := by
      have hmeas : AEStronglyMeasurable (Function.uncurry H3) (μy.prod (μx.prod μx)) := by
        dsimp [μy, μx]
        rw [Measure.prod_restrict, Measure.prod_restrict]
        have hc : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ G q.2.1 * starRingEnd ℂ (G q.2.2))
            (Set.Icc (U - L) (2 * U) ×ˢ (Set.Icc U (2 * U) ×ˢ Set.Icc U (2 * U))) :=
          (hG.comp ((continuous_fst.comp continuous_snd).continuousOn :
              ContinuousOn _ (Set.Icc (U - L) (2 * U) ×ˢ (Set.Icc U (2 * U) ×ˢ Set.Icc U (2 * U))))
            fun _ hq ↦ hq.2.1).mul
            (Complex.continuous_conj.comp_continuousOn
              (hG.comp ((continuous_snd.comp continuous_snd).continuousOn :
                  ContinuousOn _ (Set.Icc (U - L) (2 * U) ×ˢ (Set.Icc U (2 * U) ×ˢ Set.Icc U (2 * U))))
                fun _ hq ↦ hq.2.2))
        have hm := (hc.aestronglyMeasurable (μ := volume.prod (volume.prod volume))
          (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self
            (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
        exact hm.indicator hT3_meas
      refine (integrable_const (M * M)).mono' hmeas ?_
      dsimp [μy, μx]
      rw [Measure.prod_restrict, Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))]
        with q hq
      dsimp [Function.uncurry, H3]
      by_cases hmem : q ∈ T3
      · rw [Set.indicator_of_mem hmem, norm_mul, RCLike.norm_conj]
        exact mul_le_mul (hM q.2.1 (Set.Ioc_subset_Icc_self hq.2.1))
          (hM q.2.2 (Set.Ioc_subset_Icc_self hq.2.2)) (norm_nonneg _) hM_nn
      · rw [Set.indicator_of_notMem hmem, norm_zero]
        exact mul_nonneg hM_nn hM_nn
    -- Evaluate ∫ y, ∫ (s, x), H3 y (s, x)
    have hpart1 : (∫ y, (∫ sx, H3 y sx ∂(μx.prod μx)) ∂μy) =
        ∫ y : ℝ in (U - L)..(2 * U), I y * starRingEnd ℂ (I y) := by
      rw [intervalIntegral.integral_of_le hUL]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      have hle : max U y ≤ min (2 * U) (y + L) :=
        max_le (le_min hU2U (by linarith [hy.1])) (le_min hy.2 (by linarith))
      let φ : ℝ → ℂ := fun t ↦ if y ≤ t ∧ t ≤ y + L then G t else 0
      have hfactor : ∀ sx : ℝ × ℝ, H3 y sx = φ sx.1 * starRingEnd ℂ (φ sx.2) := by
        intro ⟨s, x⟩
        dsimp [H3, φ]
        by_cases h1 : y ≤ s ∧ s ≤ y + L
        · by_cases h2 : y ≤ x ∧ x ≤ y + L
          · have hmem : (y, (s, x)) ∈ T3 := ⟨h1.1, h1.2, h2.1, h2.2⟩
            simp [Set.indicator_of_mem hmem, h1, h2]
          · have hnot : (y, (s, x)) ∉ T3 := fun hm ↦ h2 ⟨hm.2.2.1, hm.2.2.2⟩
            simp [Set.indicator_of_notMem hnot, h1, h2]
        · have hnot : (y, (s, x)) ∉ T3 := fun hm ↦ h1 ⟨hm.1, hm.2.1⟩
          simp [Set.indicator_of_notMem hnot, h1]
      simp_rw [hfactor]
      rw [MeasureTheory.integral_prod_mul (f := φ) (g := fun x ↦ starRingEnd ℂ (φ x))]
      have hφ_int : Integrable φ μx := by
        have hI_meas : MeasurableSet (Set.Icc y (y + L)) := measurableSet_Icc
        have hm : AEStronglyMeasurable φ μx := by
          have h1 : AEStronglyMeasurable G μx :=
            (hG.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
          have heq : φ = Set.indicator (Set.Icc y (y + L)) G := by ext t; simp [φ, Set.indicator]
          rw [heq]; exact h1.indicator hI_meas
        refine (integrable_const M).mono' hm ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        dsimp [φ]; split_ifs
        · exact hM t (Set.Ioc_subset_Icc_self ht)
        · simp [hM_nn]
      have hφ_eq : ∫ t, φ t ∂μx = I y := by
        dsimp [I, μx]
        rw [intervalIntegral.integral_of_le hle]
        conv_rhs => rw [← integral_Icc_eq_integral_Ioc]
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae ?_
        have hneU : ∀ᵐ t : ℝ ∂volume, t ≠ U := by rw [ae_iff]; simp
        filter_upwards [hneU] with t htU
        by_cases h1 : t ∈ Set.Icc (max U y) (min (2 * U) (y + L))
        · have ht_gt : U < t := lt_of_le_of_ne (le_trans (le_max_left U y) h1.1) htU.symm
          have ht_le : t ≤ 2 * U := le_trans h1.2 (min_le_left _ _)
          have hS : y ≤ t ∧ t ≤ y + L := ⟨le_trans (le_max_right U y) h1.1, le_trans h1.2 (min_le_right _ _)⟩
          simp [Set.indicator, ht_gt, ht_le, φ, hS, h1]
        · simp only [Set.indicator_of_notMem h1]
          by_cases h2 : t ∈ Set.Ioc U (2 * U)
          · rw [Set.indicator_of_mem h2]
            have hnotS : ¬ (y ≤ t ∧ t ≤ y + L) := fun hS ↦
              h1 ⟨max_le h2.1.le hS.1, le_min h2.2 hS.2⟩
            simp [φ, hnotS]
          · rw [Set.indicator_of_notMem h2]
      have hconj_eq : ∫ x, starRingEnd ℂ (φ x) ∂μx = starRingEnd ℂ (I y) := by
        have h1 : ∫ x, Complex.conjCLE (φ x) ∂μx = Complex.conjCLE (∫ x, φ x ∂μx) :=
          Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hφ_int
        simpa [hφ_eq] using h1
      rw [hφ_eq, hconj_eq]
    -- Evaluate ∫ (s, x), ∫ y, H3 y (s, x)
    have hpart2 : (∫ sx, (∫ y, H3 y sx ∂μy) ∂(μx.prod μx)) =
        ∫ s in Set.Ioc U (2 * U), ∫ x in Set.Ioc U (2 * U),
          ((max (L - |s - x|) 0 : ℝ) : ℂ) * (G s * starRingEnd ℂ (G x)) := by
      have hinner (s x : ℝ) (hs : s ∈ Set.Ioc U (2 * U)) (hx : x ∈ Set.Ioc U (2 * U)) :
          ∫ y, H3 y (s, x) ∂μy = ((max (L - |s - x|) 0 : ℝ) : ℂ) * (G s * starRingEnd ℂ (G x)) := by
        dsimp [μy]
        let lo : ℝ := max s x - L
        let hi : ℝ := min s x
        have hlo_ge : U - L ≤ lo := by
          have : U ≤ max s x := le_max_of_le_left hs.1.le
          dsimp [lo]; linarith
        have hhi_le : hi ≤ 2 * U := by
          dsimp [hi]; exact le_trans (min_le_left _ _) hs.2
        have hdiff_eq : hi - lo = L - |s - x| := by
          dsimp [lo, hi]
          rcases le_total s x with hsx | hxs
          · rw [min_eq_left hsx, max_eq_right hsx, abs_of_nonpos (sub_nonpos.mpr hsx)]; ring
          · rw [min_eq_right hxs, max_eq_left hxs, abs_of_nonneg (sub_nonneg.mpr hxs)]; ring
        by_cases hle : lo ≤ hi
        · have heq : ∫ y in Set.Ioc (U - L) (2 * U), H3 y (s, x) =
              ∫ y in Set.Icc lo hi, G s * starRingEnd ℂ (G x) := by
            rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Icc]
            refine integral_congr_ae ?_
            have hneUL : ∀ᵐ y : ℝ ∂volume, y ≠ U - L := by rw [ae_iff]; simp
            filter_upwards [hneUL] with y hyUL
            by_cases h1 : y ∈ Set.Icc lo hi
            · have hy_gt : U - L < y := lt_of_le_of_ne (hlo_ge.trans h1.1) hyUL.symm
              have hy_le : y ≤ 2 * U := h1.2.trans hhi_le
              have hmem : (y, (s, x)) ∈ T3 := by
                refine ⟨h1.2.trans (min_le_left _ _), ?_, h1.2.trans (min_le_right _ _), ?_⟩
                · have := le_trans (le_max_left s x) (by linarith [h1.1] : max s x ≤ y + L); linarith
                · have := le_trans (le_max_right s x) (by linarith [h1.1] : max s x ≤ y + L); linarith
              simp [Set.indicator, hy_gt, hy_le, H3, hmem, h1]
            · simp only [Set.indicator_of_notMem h1]
              by_cases h2 : y ∈ Set.Ioc (U - L) (2 * U)
              · rw [Set.indicator_of_mem h2]
                have hnot : (y, (s, x)) ∉ T3 := fun hm ↦
                  h1 ⟨by dsimp [lo]; linarith [max_le hm.2.1 hm.2.2.2], le_min hm.1 hm.2.2.1⟩
                simp [H3, hnot]
              · rw [Set.indicator_of_notMem h2]
          rw [heq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
            intervalIntegral.integral_const, Complex.real_smul, hdiff_eq,
            max_eq_left (by linarith : 0 ≤ L - |s - x|)]
        · push Not at hle
          have h0 : ∀ y, H3 y (s, x) = 0 := fun y ↦ by
            have hnot : (y, (s, x)) ∉ T3 := fun hm ↦ by
              have h1 : y ≤ hi := le_min hm.1 hm.2.2.1
              have h2 : lo ≤ y := by dsimp [lo]; linarith [max_le hm.2.1 hm.2.2.2]
              linarith
            simp [H3, hnot]
          simp_rw [h0, integral_zero]
          rw [max_eq_right (by linarith : L - |s - x| ≤ 0), Complex.ofReal_zero, zero_mul]
      have hcongr : (∫ sx, (∫ y, H3 y sx ∂μy) ∂(μx.prod μx)) =
          ∫ sx, ((max (L - |sx.1 - sx.2|) 0 : ℝ) : ℂ) * (G sx.1 * starRingEnd ℂ (G sx.2)) ∂(μx.prod μx) := by
        refine integral_congr_ae ?_
        dsimp [μx]; rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with sx hsx
        exact hinner sx.1 sx.2 hsx.1 hsx.2
      rw [hcongr]
      have hint2 : Integrable (fun sx : ℝ × ℝ ↦
          ((max (L - |sx.1 - sx.2|) 0 : ℝ) : ℂ) * (G sx.1 * starRingEnd ℂ (G sx.2))) (μx.prod μx) := by
        have hcont2 : ContinuousOn (fun sx : ℝ × ℝ ↦
            ((max (L - |sx.1 - sx.2|) 0 : ℝ) : ℂ) * (G sx.1 * starRingEnd ℂ (G sx.2)))
            (Set.Icc U (2 * U) ×ˢ Set.Icc U (2 * U)) := by
          have hc_w : Continuous (fun sx : ℝ × ℝ ↦ ((max (L - |sx.1 - sx.2|) 0 : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp ((continuous_const.sub (continuous_fst.sub continuous_snd).abs).max continuous_const)
          exact hc_w.continuousOn.mul
            ((hG.comp (continuous_fst.continuousOn : ContinuousOn _ (Set.Icc U (2 * U) ×ˢ Set.Icc U (2 * U)))
                fun _ h ↦ h.1).mul
              (Complex.continuous_conj.comp_continuousOn
                (hG.comp (continuous_snd.continuousOn : ContinuousOn _ (Set.Icc U (2 * U) ×ˢ Set.Icc U (2 * U)))
                  fun _ h ↦ h.2)))
        have hmeas2 : AEStronglyMeasurable (fun sx : ℝ × ℝ ↦
            ((max (L - |sx.1 - sx.2|) 0 : ℝ) : ℂ) * (G sx.1 * starRingEnd ℂ (G sx.2))) (μx.prod μx) := by
          dsimp [μx]; rw [Measure.prod_restrict]
          exact (hcont2.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)).mono_set
            (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
        refine (integrable_const (L * (M * M))).mono' hmeas2 ?_
        dsimp [μx]; rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with sx hsx
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _), norm_mul, RCLike.norm_conj]
        have hw : max (L - |sx.1 - sx.2|) 0 ≤ L := max_le (by linarith [abs_nonneg (sx.1 - sx.2)]) hL.le
        exact mul_le_mul hw (mul_le_mul (hM sx.1 (Set.Ioc_subset_Icc_self hsx.1))
          (hM sx.2 (Set.Ioc_subset_Icc_self hsx.2)) (norm_nonneg _) hM_nn)
          (by positivity) hL.le
      exact MeasureTheory.integral_prod _ hint2
    -- Step 3: swap s and x, change variables s = x + τ, then swap x and τ
    have hswap12 : (∫ y : ℝ in (U - L)..(2 * U), I y * starRingEnd ℂ (I y)) =
        ∫ s in Set.Ioc U (2 * U), ∫ x in Set.Ioc U (2 * U),
          ((max (L - |s - x|) 0 : ℝ) : ℂ) * (G s * starRingEnd ℂ (G x)) :=
      hpart1.symm.trans ((MeasureTheory.integral_integral_swap hH3_int).trans hpart2)
    rw [hswap12]
    have hcont_sx : ContinuousOn (fun sx : ℝ × ℝ ↦
        ((max (L - |sx.1 - sx.2|) 0 : ℝ) : ℂ) * (G sx.1 * starRingEnd ℂ (G sx.2)))
        (Set.Icc U (2 * U) ×ˢ Set.Icc U (2 * U)) := by
      have hc_w : Continuous (fun sx : ℝ × ℝ ↦ ((max (L - |sx.1 - sx.2|) 0 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_const.sub (continuous_fst.sub continuous_snd).abs).max continuous_const)
      exact hc_w.continuousOn.mul
        ((hG.comp (continuous_fst.continuousOn : ContinuousOn _ (Set.Icc U (2 * U) ×ˢ Set.Icc U (2 * U)))
            fun _ h ↦ h.1).mul
          (Complex.continuous_conj.comp_continuousOn
            (hG.comp (continuous_snd.continuousOn : ContinuousOn _ (Set.Icc U (2 * U) ×ˢ Set.Icc U (2 * U)))
              fun _ h ↦ h.2)))
    have hint_sx : Integrable (fun sx : ℝ × ℝ ↦
        ((max (L - |sx.1 - sx.2|) 0 : ℝ) : ℂ) * (G sx.1 * starRingEnd ℂ (G sx.2))) (μx.prod μx) := by
      have hm : AEStronglyMeasurable (fun sx : ℝ × ℝ ↦
          ((max (L - |sx.1 - sx.2|) 0 : ℝ) : ℂ) * (G sx.1 * starRingEnd ℂ (G sx.2))) (μx.prod μx) := by
        dsimp [μx]; rw [Measure.prod_restrict]
        exact (hcont_sx.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      refine (integrable_const (L * (M * M))).mono' hm ?_
      dsimp [μx]; rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with sx hsx
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _), norm_mul, RCLike.norm_conj]
      exact mul_le_mul (max_le (by linarith [abs_nonneg (sx.1 - sx.2)]) hL.le)
        (mul_le_mul (hM sx.1 (Set.Ioc_subset_Icc_self hsx.1))
          (hM sx.2 (Set.Ioc_subset_Icc_self hsx.2)) (norm_nonneg _) hM_nn)
        (by positivity) hL.le
    rw [MeasureTheory.integral_integral_swap hint_sx]
    -- Change of variable s = x + τ in inner integral
    let Q2 : Set (ℝ × ℝ) := {q : ℝ × ℝ | U < q.1 + q.2 ∧ q.1 + q.2 ≤ 2 * U}
    have hQ2_meas : MeasurableSet Q2 :=
      (isOpen_lt continuous_const (continuous_fst.add continuous_snd)).measurableSet.inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const).measurableSet
    let J : ℝ → ℝ → ℂ := fun x τ ↦
      Set.indicator Q2 (fun q ↦ (((L - |q.2|) : ℝ) : ℂ) * (G (q.1 + q.2) * starRingEnd ℂ (G q.1))) (x, τ)
    have hchg (x : ℝ) :
        (∫ s in Set.Ioc U (2 * U), ((max (L - |s - x|) 0 : ℝ) : ℂ) * (G s * starRingEnd ℂ (G x))) =
        ∫ τ in Set.Ioc (-L) L, J x τ := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_add_left_eq_self
          (fun s : ℝ ↦ Set.indicator (Set.Ioc U (2 * U))
            (fun s ↦ ((max (L - |s - x|) 0 : ℝ) : ℂ) * (G s * starRingEnd ℂ (G x))) s) x]
      refine integral_congr_ae ?_
      have hneL : ∀ᵐ τ : ℝ ∂volume, τ ≠ -L := by rw [ae_iff]; simp
      filter_upwards [hneL] with τ hτL
      have hsub : x + τ - x = τ := by ring
      by_cases h1 : τ ∈ Set.Ioc (-L) L
      · rw [Set.indicator_of_mem h1]
        have hτabs : |τ| ≤ L := abs_le.mpr ⟨h1.1.le, h1.2⟩
        by_cases h2 : x + τ ∈ Set.Ioc U (2 * U)
        · have hQ : (x, τ) ∈ Q2 := h2
          rw [Set.indicator_of_mem h2, hsub, max_eq_left (by linarith)]
          simp [J, Set.indicator_of_mem hQ]
        · have hnotQ : (x, τ) ∉ Q2 := h2
          rw [Set.indicator_of_notMem h2]
          simp [J, Set.indicator_of_notMem hnotQ]
      · rw [Set.indicator_of_notMem h1]
        have hgt : L ≤ |τ| := by
          rcases le_or_gt τ (-L) with hle | hgt'
          · rw [abs_of_nonpos (by linarith)]; linarith
          · have : L < τ := by
              by_contra hle'; push Not at hle'; exact h1 ⟨hgt', hle'⟩
            rw [abs_of_pos (by linarith)]; linarith
        by_cases h2 : x + τ ∈ Set.Ioc U (2 * U)
        · rw [Set.indicator_of_mem h2, hsub, max_eq_right (by linarith), Complex.ofReal_zero, zero_mul]
        · rw [Set.indicator_of_notMem h2]
    have hcongr_x : (∫ x in Set.Ioc U (2 * U), ∫ s in Set.Ioc U (2 * U),
          ((max (L - |s - x|) 0 : ℝ) : ℂ) * (G s * starRingEnd ℂ (G x))) =
        ∫ x in Set.Ioc U (2 * U), ∫ τ in Set.Ioc (-L) L, J x τ :=
      setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ hchg x
    rw [hcongr_x]
    let μτ : Measure ℝ := volume.restrict (Set.Ioc (-L) L)
    have hJ_int : Integrable (Function.uncurry J) (μx.prod μτ) := by
      have hmeas : AEStronglyMeasurable (Function.uncurry J) (μx.prod μτ) := by
        dsimp [μx, μτ]; rw [Measure.prod_restrict]
        have hcont_sub : ContinuousOn
            (fun q : ℝ × ℝ ↦ (((L - |q.2|) : ℝ) : ℂ) * (G (q.1 + q.2) * starRingEnd ℂ (G q.1)))
            ((Set.Icc U (2 * U) ×ˢ Set.Icc (-L) L) ∩ {q : ℝ × ℝ | q.1 + q.2 ∈ Set.Icc U (2 * U)}) := by
          have hc1 : Continuous (fun q : ℝ × ℝ ↦ (((L - |q.2|) : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd.abs)
          have hc2 : ContinuousOn (fun q : ℝ × ℝ ↦ G (q.1 + q.2))
              ((Set.Icc U (2 * U) ×ˢ Set.Icc (-L) L) ∩ {q : ℝ × ℝ | q.1 + q.2 ∈ Set.Icc U (2 * U)}) :=
            hG.comp (continuous_fst.add continuous_snd).continuousOn fun _ hq ↦ hq.2
          have hc3 : ContinuousOn (fun q : ℝ × ℝ ↦ starRingEnd ℂ (G q.1))
              ((Set.Icc U (2 * U) ×ˢ Set.Icc (-L) L) ∩ {q : ℝ × ℝ | q.1 + q.2 ∈ Set.Icc U (2 * U)}) :=
            Complex.continuous_conj.comp_continuousOn
              (hG.comp (continuous_fst.continuousOn :
                  ContinuousOn _ ((Set.Icc U (2 * U) ×ˢ Set.Icc (-L) L) ∩ {q : ℝ × ℝ | q.1 + q.2 ∈ Set.Icc U (2 * U)}))
                fun _ hq ↦ hq.1.1)
          exact hc1.continuousOn.mul (hc2.mul hc3)
        let Kset : Set (ℝ × ℝ) :=
          (Set.Icc U (2 * U) ×ˢ Set.Icc (-L) L) ∩ {q : ℝ × ℝ | q.1 + q.2 ∈ Set.Icc U (2 * U)}
        have hK_meas : MeasurableSet Kset :=
          (measurableSet_Icc.prod measurableSet_Icc).inter
            ((continuous_fst.add continuous_snd).measurable measurableSet_Icc)
        have hm1 : AEStronglyMeasurable
            (Set.indicator Kset fun q : ℝ × ℝ ↦
              (((L - |q.2|) : ℝ) : ℂ) * (G (q.1 + q.2) * starRingEnd ℂ (G q.1)))
            ((volume.prod volume).restrict (Set.Ioc U (2 * U) ×ˢ Set.Ioc (-L) L)) := by
          exact ((aestronglyMeasurable_indicator_iff hK_meas).mpr
            (hcont_sub.aestronglyMeasurable hK_meas)).mono_measure (Measure.restrict_le_self)
        have hm2 := hm1.indicator hQ2_meas
        refine hm2.congr ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with q hq
        dsimp [Function.uncurry, J]
        by_cases hQ : q ∈ Q2
        · have hK : q ∈ Kset := ⟨⟨Set.Ioc_subset_Icc_self hq.1, Set.Ioc_subset_Icc_self hq.2⟩,
            ⟨hQ.1.le, hQ.2⟩⟩
          simp [Set.indicator_of_mem hQ, Set.indicator_of_mem hK]
        · simp [Set.indicator_of_notMem hQ]
      refine (integrable_const (L * (M * M))).mono' hmeas ?_
      dsimp [μx, μτ]; rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with q hq
      dsimp [Function.uncurry, J]
      by_cases hQ : q ∈ Q2
      · rw [Set.indicator_of_mem hQ, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by have := abs_le.mpr ⟨hq.2.1.le, hq.2.2⟩; linarith),
          norm_mul, RCLike.norm_conj]
        exact mul_le_mul (by linarith [abs_nonneg q.2])
          (mul_le_mul (hM (q.1 + q.2) ⟨hQ.1.le, hQ.2⟩)
            (hM q.1 (Set.Ioc_subset_Icc_self hq.1)) (norm_nonneg _) hM_nn)
          (by positivity) hL.le
      · rw [Set.indicator_of_notMem hQ, norm_zero]
        exact mul_nonneg hL.le (mul_nonneg hM_nn hM_nn)
    rw [MeasureTheory.integral_integral_swap hJ_int]
    rw [intervalIntegral.integral_of_le (by linarith : -L ≤ L), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    have hτabs : |τ| ≤ L := abs_le.mpr ⟨hτ.1.le, hτ.2⟩
    have hle_τ : max U (U - τ) ≤ min (2 * U) (2 * U - τ) :=
      max_le (le_min hU2U (by linarith [hτ.2])) (le_min (by linarith [hτ.1]) (by linarith))
    rw [intervalIntegral.integral_of_le hle_τ, ← integral_const_mul, ← integral_const_mul]
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    congr 1; ext x
    by_cases h1 : x ∈ Set.Ioc (max U (U - τ)) (min (2 * U) (2 * U - τ))
    · have hxU : U < x := lt_of_le_of_lt (le_max_left _ _) h1.1
      have hx2U : x ≤ 2 * U := h1.2.trans (min_le_left _ _)
      have hxtU : U < x + τ := by have := lt_of_le_of_lt (le_max_right U (U - τ)) h1.1; linarith
      have hxt2U : x + τ ≤ 2 * U := by have := h1.2.trans (min_le_right (2 * U) (2 * U - τ)); linarith
      have hQ : (x, τ) ∈ Q2 := ⟨hxtU, hxt2U⟩
      rw [Set.indicator_of_mem (show x ∈ Set.Ioc U (2 * U) from ⟨hxU, hx2U⟩), Set.indicator_of_mem h1]
      dsimp [J]; rw [Set.indicator_of_mem hQ]
      have hLcoeff : (L : ℂ) * ((1 - |τ| / L : ℝ) : ℂ) = ((L - |τ| : ℝ) : ℂ) := by
        push_cast; field_simp [hL.ne']
      calc (((L - |τ|) : ℝ) : ℂ) * (G (x + τ) * starRingEnd ℂ (G x))
          = ((L : ℂ) * ((1 - |τ| / L : ℝ) : ℂ)) * (G (x + τ) * starRingEnd ℂ (G x)) := by rw [hLcoeff]
        _ = (L : ℂ) * (((1 - |τ| / L : ℝ) : ℂ) * (G (x + τ) * starRingEnd ℂ (G x))) := by ring
    · rw [Set.indicator_of_notMem h1]
      by_cases h2 : x ∈ Set.Ioc U (2 * U)
      · rw [Set.indicator_of_mem h2]
        have hnotQ : (x, τ) ∉ Q2 := fun hQ ↦
          h1 ⟨max_lt h2.1 (by linarith [hQ.1]), le_min h2.2 (by linarith [hQ.2])⟩
        simp [J, Set.indicator_of_notMem hnotQ]
      · rw [Set.indicator_of_notMem h2]
  rw [hreal_eq_re, hcomplex_eq]
  simp

/-- Elementary IBP bound for oscillatory integral `∫_a^b (c/k)^(t*I) * Φ t dt`. -/
lemma norm_osc_integral_le {c : ℝ} {k : ℕ} {a b MΦ MΦ' : ℝ} {Φ Φ' : ℝ → ℂ}
    (hc : 0 < c) (hk : 0 < k) (hab : a ≤ b) (_hMΦ : 0 ≤ MΦ) (_hMΦ' : 0 ≤ MΦ')
    (hlog : Real.log (c / k) ≠ 0)
    (hΦd : ∀ t ∈ Set.Icc a b, HasDerivAt Φ (Φ' t) t)
    (hΦ'c : ContinuousOn Φ' (Set.Icc a b))
    (hΦbd : ∀ t ∈ Set.Icc a b, ‖Φ t‖ ≤ MΦ)
    (hΦ'bd : ∀ t ∈ Set.Icc a b, ‖Φ' t‖ ≤ MΦ') :
    ‖∫ t : ℝ in a..b, ((c / k : ℝ) : ℂ) ^ ((t : ℂ) * I) * Φ t‖ ≤
      (2 * MΦ + (b - a) * MΦ') / |Real.log (c / k)| := by
  have hck_pos : 0 < c / (k : ℝ) := div_pos hc (Nat.cast_pos.mpr hk)
  have hck_ne : ((c / (k : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hck_pos.ne'
  set Lr : ℝ := Real.log (c / k)
  have hLc_eq : Complex.log ((c / (k : ℝ) : ℝ) : ℂ) = (Lr : ℂ) :=
    (Complex.ofReal_log hck_pos.le).symm
  have hden_ne : (Lr : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hlog) Complex.I_ne_zero
  let u : ℝ → ℂ := fun t ↦ ((c / (k : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I) / ((Lr : ℂ) * I)
  have hdu : ∀ t ∈ Set.uIcc a b, HasDerivAt u (((c / (k : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * I) I t := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const I
    have h2 := (((hasDerivAt_id ((t : ℂ) * I)).const_cpow (Or.inl hck_ne)).comp t h1).div_const ((Lr : ℂ) * I)
    refine h2.congr_deriv ?_
    simp only [id_eq, mul_one]
    rw [hLc_eq]
    field_simp [Complex.ofReal_ne_zero.mpr hlog, Complex.I_ne_zero]
  have hu'_cont : ContinuousOn (fun t : ℝ ↦ ((c / (k : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I)) (Set.uIcc a b) :=
    (Continuous.const_cpow (Complex.continuous_ofReal.mul continuous_const) (Or.inl hck_ne)).continuousOn
  have hΦd' : ∀ t ∈ Set.uIcc a b, HasDerivAt Φ (Φ' t) t := by
    intro t ht; rw [Set.uIcc_of_le hab] at ht; exact hΦd t ht
  have hΦ'i : IntervalIntegrable Φ' volume a b :=
    (hΦ'c.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hΦd' hdu hΦ'i hu'_cont.intervalIntegrable
  have heq : (∫ t : ℝ in a..b, ((c / (k : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I) * Φ t) =
      Φ b * u b - Φ a * u a - ∫ t : ℝ in a..b, Φ' t * u t := by
    simpa [mul_comm] using hibp
  rw [heq]
  have hu_norm (t : ℝ) : ‖u t‖ = 1 / |Lr| := by
    dsimp [u]
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hck_pos, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs]
    simp [one_div]
  have hb_bd : ‖Φ b * u b‖ ≤ MΦ / |Lr| := by
    rw [norm_mul, hu_norm, one_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hΦbd b ⟨hab, le_rfl⟩) (by positivity)
  have ha_bd : ‖Φ a * u a‖ ≤ MΦ / |Lr| := by
    rw [norm_mul, hu_norm, one_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hΦbd a ⟨le_rfl, hab⟩) (by positivity)
  have hint_bd : ‖∫ t : ℝ in a..b, Φ' t * u t‖ ≤ (b - a) * MΦ' / |Lr| := by
    have hpt : ∀ t ∈ Set.uIoc a b, ‖Φ' t * u t‖ ≤ MΦ' / |Lr| := by
      intro t ht
      rw [Set.uIoc_of_le hab] at ht
      rw [norm_mul, hu_norm, one_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hΦ'bd t ⟨ht.1.le, ht.2⟩) (by positivity)
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hni
    calc ‖∫ t : ℝ in a..b, Φ' t * u t‖ ≤ MΦ' / |Lr| * (b - a) := hni
      _ = (b - a) * MΦ' / |Lr| := by ring
  have htri : ‖Φ b * u b - Φ a * u a - ∫ t : ℝ in a..b, Φ' t * u t‖ ≤
      ‖Φ b * u b‖ + ‖Φ a * u a‖ + ‖∫ t : ℝ in a..b, Φ' t * u t‖ := by
    have h1 := norm_sub_le (Φ b * u b - Φ a * u a) (∫ t : ℝ in a..b, Φ' t * u t)
    have h2 := norm_sub_le (Φ b * u b) (Φ a * u a)
    linarith
  calc ‖Φ b * u b - Φ a * u a - ∫ t : ℝ in a..b, Φ' t * u t‖
      ≤ MΦ / |Lr| + MΦ / |Lr| + (b - a) * MΦ' / |Lr| := by linarith
    _ = (2 * MΦ + (b - a) * MΦ') / |Lr| := by ring

private lemma summable_inv_sq_tail (M₀ : ℕ) :
    Summable (fun m : ℕ ↦ if M₀ ≤ m then ((m : ℝ) ^ 2)⁻¹ else 0) := by
  have hsum : Summable (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) := by
    have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    refine h.congr fun m ↦ ?_
    simp
  exact hsum.of_nonneg_of_le
    (fun m ↦ by split_ifs <;> positivity)
    (fun m ↦ by split_ifs; exact le_rfl; positivity)

/-- Tail bound `∑_{m ≥ M₀} 1 / m^2 ≤ 2 / M₀` for any positive integer `M₀ ≥ 1`. -/
lemma tsum_inv_sq_tail_le {M₀ : ℕ} (hM : 1 ≤ M₀) :
    (∑' m : ℕ, if M₀ ≤ m then ((m : ℝ) ^ 2)⁻¹ else 0) ≤ 2 / (M₀ : ℝ) := by
  have hsum_tail : Summable (fun m : ℕ ↦ if M₀ ≤ m then ((m : ℝ) ^ 2)⁻¹ else 0) :=
    summable_inv_sq_tail M₀
  have hfin : ∀ N : ℕ, (∑ m ∈ Finset.range N, if M₀ ≤ m then ((m : ℝ) ^ 2)⁻¹ else 0) ≤ 2 / (M₀ : ℝ) := by
    intro N
    induction N with
    | zero => simp; positivity
    | succ N ih =>
      -- Prove stronger telescoping bound: ∑_{m = M₀}^{N} 1/m^2 ≤ 1/M₀^2 + (1/M₀ - 1/(max M₀ N))
      by_cases hNM : N < M₀
      · have hnot : ¬ (M₀ ≤ N) := by omega
        rw [Finset.sum_range_succ]; simp only [hnot, ↓reduceIte, add_zero]; exact ih
      · have htele : ∀ K : ℕ,
            (∑ j ∈ Finset.range K, (((M₀ + 1 + j : ℕ) : ℝ) ^ 2)⁻¹) ≤
              1 / (M₀ : ℝ) - 1 / ((M₀ + K : ℕ) : ℝ) := by
          intro K
          induction K with
          | zero => simp
          | succ K ihK =>
            rw [Finset.sum_range_succ]
            have hstep : (((M₀ + 1 + K : ℕ) : ℝ) ^ 2)⁻¹ ≤
                1 / ((M₀ + K : ℕ) : ℝ) - 1 / ((M₀ + (K + 1) : ℕ) : ℝ) := by
              have h1 : (0 : ℝ) < (M₀ + K : ℕ) := Nat.cast_pos.mpr (by omega)
              have h2 : (0 : ℝ) < (M₀ + (K + 1) : ℕ) := Nat.cast_pos.mpr (by omega)
              have h3 : ((M₀ + 1 + K : ℕ) : ℝ) = ((M₀ + (K + 1) : ℕ) : ℝ) := by push_cast; ring
              rw [h3]
              have hsub : 1 / ((M₀ + K : ℕ) : ℝ) - 1 / ((M₀ + (K + 1) : ℕ) : ℝ) =
                  1 / (((M₀ + K : ℕ) : ℝ) * ((M₀ + (K + 1) : ℕ) : ℝ)) := by
                field_simp [h1.ne', h2.ne']
                push_cast; ring
              rw [hsub, ← one_div]
              exact one_div_le_one_div_of_le (mul_pos h1 h2)
                (by rw [sq]; exact mul_le_mul_of_nonneg_right (by push_cast; linarith) h2.le)
            linarith
        have hsplit : (∑ m ∈ Finset.range (N + 1), if M₀ ≤ m then ((m : ℝ) ^ 2)⁻¹ else 0) =
            ((M₀ : ℝ) ^ 2)⁻¹ + ∑ j ∈ Finset.range (N - M₀), (((M₀ + 1 + j : ℕ) : ℝ) ^ 2)⁻¹ := by
          have hIco : (∑ m ∈ Finset.range (N + 1), if M₀ ≤ m then ((m : ℝ) ^ 2)⁻¹ else 0) =
              ∑ m ∈ Finset.Ico M₀ (N + 1), ((m : ℝ) ^ 2)⁻¹ := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
          rw [hIco, Finset.sum_eq_sum_Ico_succ_bot (by omega : M₀ < N + 1)]
          congr 1
          rw [Finset.sum_Ico_eq_sum_range]
          have heq : N + 1 - (M₀ + 1) = N - M₀ := by omega
          rw [heq]
        rw [hsplit]
        have h1 := htele (N - M₀)
        have hM_pos : (0 : ℝ) < M₀ := Nat.cast_pos.mpr (by omega)
        have hM_ge1 : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM
        have hinv_le : ((M₀ : ℝ) ^ 2)⁻¹ ≤ 1 / (M₀ : ℝ) := by
          rw [← one_div]
          exact one_div_le_one_div_of_le hM_pos (by nlinarith)
        have hpos_last : (0 : ℝ) ≤ 1 / ((M₀ + (N - M₀) : ℕ) : ℝ) := by positivity
        have h2 : (1 : ℝ) / (M₀ : ℝ) + 1 / (M₀ : ℝ) = 2 / (M₀ : ℝ) := by ring
        linarith
  exact le_of_tendsto hsum_tail.hasSum.tendsto_sum_nat (Eventually.of_forall hfin)

private def main1W (δ U L c : ℝ) (Φ : ℝ → ℂ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else
    (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)) *
      ∫ y : ℝ in (U - L)..(2 * U),
        ‖∫ t : ℝ in (max U y)..(min (2 * U) (y + L)),
          ((c / (k : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I) * Φ t‖ ^ 2

private lemma main1_fejer_eq {δ U L c MΦ : ℝ} {Φ : ℝ → ℂ}
    (hL : 0 < L) (hLU : L ≤ U) (hc : 0 < c) (hMΦ : 0 ≤ MΦ)
    (hS1_sum : Summable (fun k : ℕ ↦ (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ))))
    (hΦc : ContinuousOn Φ (Set.Icc U (2 * U)))
    (hΦbd : ∀ t ∈ Set.Icc U (2 * U), ‖Φ t‖ ≤ MΦ) :
    Summable (main1W δ U L c Φ) ∧
      ((U + L) / L) *
        (∫ τ : ℝ in (-L)..L, ((1 - |τ| / L : ℝ) : ℂ) * (c : ℂ) ^ ((τ : ℂ) * I) * M1 δ τ *
          ∫ x : ℝ in (max U (U - τ))..(min (2 * U) (2 * U - τ)),
            Φ (x + τ) * starRingEnd ℂ (Φ x)).re =
      ((U + L) / L ^ 2) * ∑' k : ℕ, main1W δ U L c Φ k := by
  have hUpos : 0 < U := lt_of_lt_of_le hL hLU
  set S1 : ℝ := ∑' k : ℕ, (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ))
  let J : ℝ → ℂ := fun τ ↦
    ∫ x : ℝ in (max U (U - τ))..(min (2 * U) (2 * U - τ)), Φ (x + τ) * starRingEnd ℂ (Φ x)
  have hJ_bd : ∀ τ ∈ Set.Icc (-L) L, ‖J τ‖ ≤ U * MΦ ^ 2 := by
    intro τ hτ
    have hle : max U (U - τ) ≤ min (2 * U) (2 * U - τ) :=
      max_le (le_min (by linarith) (by linarith [hτ.2])) (le_min (by linarith [hτ.1]) (by linarith))
    have hpt : ∀ x ∈ Set.uIoc (max U (U - τ)) (min (2 * U) (2 * U - τ)),
        ‖Φ (x + τ) * starRingEnd ℂ (Φ x)‖ ≤ MΦ ^ 2 := by
      intro x hx
      rw [Set.uIoc_of_le hle] at hx
      have hx1 : x ∈ Set.Icc U (2 * U) :=
        ⟨le_trans (le_max_left _ _) hx.1.le, hx.2.trans (min_le_left _ _)⟩
      have hx2 : x + τ ∈ Set.Icc U (2 * U) :=
        ⟨by have := le_trans (le_max_right U (U - τ)) hx.1.le; linarith,
         by have := hx.2.trans (min_le_right (2 * U) (2 * U - τ)); linarith⟩
      rw [norm_mul, RCLike.norm_conj, sq]
      exact mul_le_mul (hΦbd _ hx2) (hΦbd _ hx1) (norm_nonneg _) hMΦ
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hni
    have hlen : min (2 * U) (2 * U - τ) - max U (U - τ) ≤ U := by
      have h1 : min (2 * U) (2 * U - τ) ≤ 2 * U := min_le_left _ _
      have h2 : U ≤ max U (U - τ) := le_max_left _ _
      linarith
    calc ‖J τ‖ ≤ MΦ ^ 2 * (min (2 * U) (2 * U - τ) - max U (U - τ)) := hni
      _ ≤ MΦ ^ 2 * U := mul_le_mul_of_nonneg_left hlen (sq_nonneg _)
      _ = U * MΦ ^ 2 := by ring
  have hJ_cont : ContinuousOn J (Set.Icc (-L) L) := by
    have hpt_eq : ∀ τ ∈ Set.Icc (-L) L, J τ =
        ∫ x : ℝ in Set.Ioc U (2 * U),
          if U - τ ≤ x ∧ x ≤ 2 * U - τ then Φ (x + τ) * starRingEnd ℂ (Φ x) else 0 := by
      intro τ hτ
      have hle : max U (U - τ) ≤ min (2 * U) (2 * U - τ) :=
        max_le (le_min (by linarith) (by linarith [hτ.2])) (le_min (by linarith [hτ.1]) (by linarith))
      dsimp [J]
      rw [intervalIntegral.integral_of_le hle]
      conv_lhs => rw [← integral_Icc_eq_integral_Ioc]
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      have hneU : ∀ᵐ x : ℝ ∂volume, x ≠ U := by rw [ae_iff]; simp
      filter_upwards [hneU] with x hxU
      by_cases h1 : x ∈ Set.Icc (max U (U - τ)) (min (2 * U) (2 * U - τ))
      · have hxgt : U < x := lt_of_le_of_ne (le_trans (le_max_left _ _) h1.1) hxU.symm
        have hxle : x ≤ 2 * U := h1.2.trans (min_le_left _ _)
        have hcond : U - τ ≤ x ∧ x ≤ 2 * U - τ :=
          ⟨le_trans (le_max_right _ _) h1.1, h1.2.trans (min_le_right _ _)⟩
        simp [Set.indicator, hxgt, hxle, h1, hcond]
      · simp only [Set.indicator_of_notMem h1]
        by_cases h2 : x ∈ Set.Ioc U (2 * U)
        · rw [Set.indicator_of_mem h2]
          have hnot : ¬ (U - τ ≤ x ∧ x ≤ 2 * U - τ) := fun hc' ↦
            h1 ⟨max_le h2.1.le hc'.1, le_min h2.2 hc'.2⟩
          simp only [hnot, ↓reduceIte]
        · rw [Set.indicator_of_notMem h2]
    refine ContinuousOn.congr ?_ hpt_eq
    intro τ₀ hτ₀
    refine MeasureTheory.continuousWithinAt_of_dominated (bound := fun _ ↦ MΦ ^ 2) ?_ ?_ ?_ ?_
    · refine Filter.eventually_of_mem self_mem_nhdsWithin fun τ _ ↦ ?_
      have hadd_c : Continuous (fun x : ℝ ↦ x + τ) := continuous_id.add continuous_const
      have hc1 : ContinuousOn (fun x : ℝ ↦ Φ (x + τ) * starRingEnd ℂ (Φ x))
          (Set.Icc (max U (U - τ)) (min (2 * U) (2 * U - τ))) :=
        (hΦc.comp hadd_c.continuousOn fun x hx ↦
          ⟨by have := le_trans (le_max_right U (U - τ)) hx.1; linarith,
           by have := hx.2.trans (min_le_right (2 * U) (2 * U - τ)); linarith⟩).mul
          (Complex.continuous_conj.comp_continuousOn (hΦc.mono
            (Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))))
      have hm2 : AEStronglyMeasurable
          (Set.indicator (Set.Icc (max U (U - τ)) (min (2 * U) (2 * U - τ)))
            (fun x : ℝ ↦ Φ (x + τ) * starRingEnd ℂ (Φ x)))
          (volume.restrict (Set.Ioc U (2 * U))) :=
        ((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
          (hc1.aestronglyMeasurable measurableSet_Icc)).mono_measure Measure.restrict_le_self
      refine hm2.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      by_cases hc' : U - τ ≤ x ∧ x ≤ 2 * U - τ
      · have hmem : x ∈ Set.Icc (max U (U - τ)) (min (2 * U) (2 * U - τ)) :=
          ⟨max_le hx.1.le hc'.1, le_min hx.2 hc'.2⟩
        simp only [Set.indicator_of_mem hmem, hc'.1, hc'.2, and_self, ↓reduceIte]
      · have hnot : x ∉ Set.Icc (max U (U - τ)) (min (2 * U) (2 * U - τ)) := fun hmem ↦
          hc' ⟨le_trans (le_max_right _ _) hmem.1, hmem.2.trans (min_le_right _ _)⟩
        simp only [Set.indicator_of_notMem hnot, hc', ↓reduceIte]
    · refine Filter.eventually_of_mem self_mem_nhdsWithin fun τ _ ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      split_ifs with hc'
      · rw [norm_mul, RCLike.norm_conj, sq]
        exact mul_le_mul (hΦbd (x + τ) ⟨by linarith, by linarith⟩)
          (hΦbd x (Set.Ioc_subset_Icc_self hx)) (norm_nonneg _) hMΦ
      · simp [sq_nonneg]
    · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · have hne1 : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ioc U (2 * U))), x ≠ U - τ₀ := by
        rw [ae_iff]; exact measure_mono_null (fun x hx ↦ hx) (by simp)
      have hne2 : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ioc U (2 * U))), x ≠ 2 * U - τ₀ := by
        rw [ae_iff]; exact measure_mono_null (fun x hx ↦ hx) (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1, hne2] with x _ hx1 hx2
      by_cases hcond : U - τ₀ < x ∧ x < 2 * U - τ₀
      · have hev : ∀ᶠ τ in 𝓝[Set.Icc (-L) L] τ₀, U - τ ≤ x ∧ x ≤ 2 * U - τ := by
          have h1 : ∀ᶠ τ in 𝓝 τ₀, U - τ < x :=
            ((continuous_const (y := U)).sub continuous_id).continuousAt.eventually
              (isOpen_Iio.mem_nhds hcond.1)
          have h2 : ∀ᶠ τ in 𝓝 τ₀, x < 2 * U - τ :=
            ((continuous_const (y := 2 * U)).sub continuous_id).continuousAt.eventually
              (isOpen_Ioi.mem_nhds hcond.2)
          filter_upwards [nhdsWithin_le_nhds (h1.and h2)] with τ hτ
          exact ⟨hτ.1.le, hτ.2.le⟩
        have hc_in : ContinuousAt (fun τ : ℝ ↦ Φ (x + τ) * starRingEnd ℂ (Φ x)) τ₀ := by
          have hmem_open : x + τ₀ ∈ Set.Ioo U (2 * U) := ⟨by linarith [hcond.1], by linarith [hcond.2]⟩
          have hΦat : ContinuousAt Φ (x + τ₀) :=
            hΦc.continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hmem_open) Set.Ioo_subset_Icc_self)
          exact (hΦat.comp (((continuous_const (y := x)).add continuous_id).continuousAt (x := τ₀))).mul
            continuousAt_const
        refine hc_in.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [hcond.1.le, hcond.2.le])
        filter_upwards [hev] with τ hτ
        simp only [hτ.1, hτ.2, and_self, ↓reduceIte]
      · have hor : x < U - τ₀ ∨ 2 * U - τ₀ < x := by
          rcases lt_or_gt_of_ne hx1 with h1 | h1
          · exact Or.inl h1
          · rcases lt_or_gt_of_ne hx2 with h2 | h2
            · exact (hcond ⟨h1, h2⟩).elim
            · exact Or.inr h2
        have hev : ∀ᶠ τ in 𝓝[Set.Icc (-L) L] τ₀, ¬ (U - τ ≤ x ∧ x ≤ 2 * U - τ) := by
          rcases hor with hlt | hgt
          · have h1 : ∀ᶠ τ in 𝓝 τ₀, x < U - τ :=
              ((continuous_const (y := U)).sub continuous_id).continuousAt.eventually
                (isOpen_Ioi.mem_nhds hlt)
            filter_upwards [nhdsWithin_le_nhds h1] with τ hτ h'
            linarith [h'.1]
          · have h2 : ∀ᶠ τ in 𝓝 τ₀, 2 * U - τ < x :=
              ((continuous_const (y := 2 * U)).sub continuous_id).continuousAt.eventually
                (isOpen_Iio.mem_nhds hgt)
            filter_upwards [nhdsWithin_le_nhds h2] with τ hτ h'
            linarith [h'.2]
        have hnot : ¬ (U - τ₀ ≤ x ∧ x ≤ 2 * U - τ₀) := fun h' ↦ by rcases hor with h | h <;> linarith
        refine (continuousWithinAt_const (b := (0 : ℂ))).congr_of_eventuallyEq ?_ (by simp only [hnot, ↓reduceIte])
        filter_upwards [hev] with τ hτ
        simp only [hτ, ↓reduceIte]
  -- Swap ∫ τ in (-L)..L and ∑' k in M1 δ τ
  let term : ℕ → ℝ → ℂ := fun k τ ↦
    ((1 - |τ| / L : ℝ) : ℂ) * (c : ℂ) ^ ((τ : ℂ) * I) *
      (((ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 : ℂ) *
        (k : ℂ) ^ (-((1 + 2 * δ : ℝ) : ℂ) - (τ : ℂ) * I)) * J τ
  have hterm_norm (k : ℕ) (τ : ℝ) (hτ : τ ∈ Set.Icc (-L) L) :
      ‖term k τ‖ ≤ (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)) * (U * MΦ ^ 2) := by
    dsimp [term]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hτabs : |τ| ≤ L := abs_le.mpr hτ
      have hw : ‖((1 - |τ| / L : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by rw [sub_nonneg, div_le_one hL]; exact hτabs)]
        have : 0 ≤ |τ| / L := div_nonneg (abs_nonneg τ) hL.le
        linarith
      have hcn : ‖(c : ℂ) ^ ((τ : ℂ) * I)‖ = 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hc]; simp
      have hkn : ‖(k : ℂ) ^ (-((1 + 2 * δ : ℝ) : ℂ) - (τ : ℂ) * I)‖ = (k : ℝ) ^ (-(1 + 2 * δ)) := by
        rw [Complex.norm_natCast_cpow_of_pos hkpos]; simp
      have hlam_n : ‖((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)‖ = ArithmeticFunction.vonMangoldt k := by
        rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      rw [norm_mul, norm_mul, norm_mul, hcn, mul_one, norm_mul, norm_pow, hlam_n, hkn]
      calc ‖((1 - |τ| / L : ℝ) : ℂ)‖ *
            ((ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ))) * ‖J τ‖
          ≤ 1 * ((ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ))) * (U * MΦ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hw (by positivity)) (hJ_bd τ hτ)
              (norm_nonneg _) (by positivity)
        _ = (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)) * (U * MΦ ^ 2) := by ring
  have hterm_meas (k : ℕ) : AEStronglyMeasurable (term k) (volume.restrict (Set.Ioc (-L) L)) := by
    have hcont : ContinuousOn (term k) (Set.Icc (-L) L) := by
      have hc1 : Continuous (fun τ : ℝ ↦ ((1 - |τ| / L : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_const.sub (continuous_abs.div_const L))
      have hc2 : Continuous (fun τ : ℝ ↦ (c : ℂ) ^ ((τ : ℂ) * I)) :=
        (Complex.continuous_ofReal.mul continuous_const).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hc.ne'))
      have hc3 : Continuous (fun τ : ℝ ↦ (((ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 : ℂ) *
          (k : ℂ) ^ (-((1 + 2 * δ : ℝ) : ℂ) - (τ : ℂ) * I))) := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp [continuous_const]
        · exact continuous_const.mul
            ((continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).const_cpow
              (Or.inl (Nat.cast_ne_zero.mpr hk0)))
      exact ((hc1.continuousOn.mul hc2.continuousOn).mul hc3.continuousOn).mul hJ_cont
    exact (hcont.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
  have htsum_ne_top : (∑' k : ℕ, ∫⁻ τ in Set.Ioc (-L) L, ‖term k τ‖ₑ) ≠ ⊤ := by
    have hle_k (k : ℕ) : (∫⁻ τ in Set.Ioc (-L) L, ‖term k τ‖ₑ) ≤
        ENNReal.ofReal ((2 * L) * (U * MΦ ^ 2) *
          ((ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)))) := by
      calc (∫⁻ τ in Set.Ioc (-L) L, ‖term k τ‖ₑ)
          ≤ ∫⁻ _ in Set.Ioc (-L) L, ENNReal.ofReal
              ((ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)) * (U * MΦ ^ 2)) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hterm_norm k τ (Set.Ioc_subset_Icc_self hτ))
        _ = ENNReal.ofReal
              ((ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)) * (U * MΦ ^ 2)) *
              volume (Set.Ioc (-L) L) := by rw [setLIntegral_const]
        _ = ENNReal.ofReal ((2 * L) * (U * MΦ ^ 2) *
              ((ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)))) := by
            rw [Real.volume_Ioc, show L - -L = 2 * L by ring, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    have hsum_bd : (∑' k : ℕ, ∫⁻ τ in Set.Ioc (-L) L, ‖term k τ‖ₑ) ≤
        ENNReal.ofReal ((2 * L) * (U * MΦ ^ 2) * S1) := by
      calc (∑' k : ℕ, ∫⁻ τ in Set.Ioc (-L) L, ‖term k τ‖ₑ)
          ≤ ∑' k : ℕ, ENNReal.ofReal ((2 * L) * (U * MΦ ^ 2) *
              ((ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)))) :=
            tsum_le_tsum hle_k
        _ = ENNReal.ofReal (∑' k : ℕ, (2 * L) * (U * MΦ ^ 2) *
              ((ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)))) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) (hS1_sum.mul_left _)).symm
        _ = ENNReal.ofReal ((2 * L) * (U * MΦ ^ 2) * S1) := by rw [tsum_mul_left]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum_bd
  have hswap_tsum :
      (∫ τ : ℝ in (-L)..L, ((1 - |τ| / L : ℝ) : ℂ) * (c : ℂ) ^ ((τ : ℂ) * I) * M1 δ τ * J τ) =
      ∑' k : ℕ, ∫ τ : ℝ in (-L)..L, term k τ := by
    simp_rw [intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
    have hpt_sum : ∀ τ : ℝ, ((1 - |τ| / L : ℝ) : ℂ) * (c : ℂ) ^ ((τ : ℂ) * I) * M1 δ τ * J τ =
        ∑' k : ℕ, term k τ := by
      intro τ
      dsimp [M1, term]
      rw [← tsum_mul_left, ← tsum_mul_right]
    simp_rw [hpt_sum]
    exact MeasureTheory.integral_tsum hterm_meas htsum_ne_top
  -- Evaluate each k-term's real part via window_avg_norm_sq_eq in reverse
  have hk_re_eq (k : ℕ) : (∫ τ : ℝ in (-L)..L, term k τ).re = main1W δ U L c Φ k / L := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [term, main1W]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
      have hck_pos : 0 < c / (k : ℝ) := div_pos hc hkR
      have hfactor : ∀ τ : ℝ, term k τ =
          (((ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)) : ℝ) : ℂ) *
          (((1 - |τ| / L : ℝ) : ℂ) *
            ∫ x : ℝ in (max U (U - τ))..(min (2 * U) (2 * U - τ)),
              (((c / (k : ℝ) : ℝ) : ℂ) ^ (((x + τ : ℝ) : ℂ) * I) * Φ (x + τ)) *
              starRingEnd ℂ (((c / (k : ℝ) : ℝ) : ℂ) ^ ((x : ℂ) * I) * Φ x)) := by
        intro τ
        dsimp [term, J]
        have hcp1 : (k : ℂ) ^ (-((1 + 2 * δ : ℝ) : ℂ) - (τ : ℂ) * I) =
            (((k : ℝ) ^ (-(1 + 2 * δ)) : ℝ) : ℂ) * (k : ℂ) ^ (-(τ : ℂ) * I) := by
          rw [sub_eq_add_neg, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hk0)]
          congr 1
          · rw [Complex.ofReal_cpow hkR.le, Complex.ofReal_natCast]
            push_cast; rfl
          · congr 1; ring
        have hck_τ : (c : ℂ) ^ ((τ : ℂ) * I) * (k : ℂ) ^ (-(τ : ℂ) * I) =
            ((c / (k : ℝ) : ℝ) : ℂ) ^ ((τ : ℂ) * I) := by
          have hinv : (k : ℂ) ^ (-(τ : ℂ) * I) = (((k : ℝ)⁻¹ : ℝ) : ℂ) ^ ((τ : ℂ) * I) := by
            rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hk0),
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hkR).ne')]
            have hlog_k : Complex.log (k : ℂ) = ((Real.log (k : ℝ) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_natCast, Complex.ofReal_log hkR.le]
            have hlog_inv : Complex.log (((k : ℝ)⁻¹ : ℝ) : ℂ) = -((Real.log (k : ℝ) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_neg, ← Real.log_inv, Complex.ofReal_log (inv_pos.mpr hkR).le]
            rw [hlog_k, hlog_inv]
            congr 1; ring
          rw [hinv, ← Complex.mul_cpow_ofReal_nonneg hc.le (inv_pos.mpr hkR).le]
          congr 1; rw [div_eq_mul_inv]; push_cast; rfl
        have hinner_eq : ∀ x : ℝ,
            (((c / (k : ℝ) : ℝ) : ℂ) ^ (((x + τ : ℝ) : ℂ) * I) * Φ (x + τ)) *
              starRingEnd ℂ (((c / (k : ℝ) : ℝ) : ℂ) ^ ((x : ℂ) * I) * Φ x) =
            ((c / (k : ℝ) : ℝ) : ℂ) ^ ((τ : ℂ) * I) * (Φ (x + τ) * starRingEnd ℂ (Φ x)) := by
          intro x
          have hconj_p : starRingEnd ℂ (((c / (k : ℝ) : ℝ) : ℂ) ^ ((x : ℂ) * I)) =
              ((c / (k : ℝ) : ℝ) : ℂ) ^ (-(x : ℂ) * I) := by
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hck_pos.ne'),
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hck_pos.ne'),
              ← Complex.exp_conj, map_mul, map_mul, ← Complex.ofReal_log hck_pos.le,
              Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
            congr 1; ring
          have hmul_p : ((c / (k : ℝ) : ℝ) : ℂ) ^ (((x + τ : ℝ) : ℂ) * I) *
              ((c / (k : ℝ) : ℝ) : ℂ) ^ (-(x : ℂ) * I) = ((c / (k : ℝ) : ℝ) : ℂ) ^ ((τ : ℂ) * I) := by
            rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hck_pos.ne')]
            congr 1; push_cast; ring
          rw [map_mul, hconj_p]
          calc ((c / (k : ℝ) : ℝ) : ℂ) ^ (((x + τ : ℝ) : ℂ) * I) * Φ (x + τ) *
                (((c / (k : ℝ) : ℝ) : ℂ) ^ (-(x : ℂ) * I) * starRingEnd ℂ (Φ x))
              = (((c / (k : ℝ) : ℝ) : ℂ) ^ (((x + τ : ℝ) : ℂ) * I) *
                  ((c / (k : ℝ) : ℝ) : ℂ) ^ (-(x : ℂ) * I)) * (Φ (x + τ) * starRingEnd ℂ (Φ x)) := by ring
            _ = ((c / (k : ℝ) : ℝ) : ℂ) ^ ((τ : ℂ) * I) * (Φ (x + τ) * starRingEnd ℂ (Φ x)) := by rw [hmul_p]
        simp_rw [hinner_eq, intervalIntegral.integral_const_mul]
        rw [hcp1]
        have hrearr : ((1 - |τ| / L : ℝ) : ℂ) * (c : ℂ) ^ ((τ : ℂ) * I) *
              (((ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 : ℂ) *
                ((((k : ℝ) ^ (-(1 + 2 * δ)) : ℝ) : ℂ) * (k : ℂ) ^ (-(τ : ℂ) * I))) *
              ∫ x in (max U (U - τ))..(min (2 * U) (2 * U - τ)), Φ (x + τ) * starRingEnd ℂ (Φ x) =
            (((ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)) : ℝ) : ℂ) *
              (((1 - |τ| / L : ℝ) : ℂ) *
                (((c : ℂ) ^ ((τ : ℂ) * I) * (k : ℂ) ^ (-(τ : ℂ) * I)) *
                  ∫ x in (max U (U - τ))..(min (2 * U) (2 * U - τ)), Φ (x + τ) * starRingEnd ℂ (Φ x))) := by
          push_cast; ring
        rw [hrearr, hck_τ]
      simp_rw [hfactor]
      rw [intervalIntegral.integral_const_mul]
      have hG_cont : ContinuousOn (fun t : ℝ ↦ ((c / (k : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I) * Φ t)
          (Set.Icc U (2 * U)) :=
        ((Complex.continuous_ofReal.mul continuous_const).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hck_pos.ne'))).continuousOn.mul hΦc
      have hwin := window_avg_norm_sq_eq hL hLU hG_cont
      dsimp [main1W]
      simp only [hk0, ↓reduceIte]
      rw [Complex.re_ofReal_mul]
      have hwin' : (∫ τ : ℝ in (-L)..L, ((1 - |τ| / L : ℝ) : ℂ) *
            ∫ x : ℝ in (max U (U - τ))..(min (2 * U) (2 * U - τ)),
              (((c / (k : ℝ) : ℝ) : ℂ) ^ (((x + τ : ℝ) : ℂ) * I) * Φ (x + τ)) *
                starRingEnd ℂ (((c / (k : ℝ) : ℝ) : ℂ) ^ ((x : ℂ) * I) * Φ x)).re =
          (∫ y : ℝ in (U - L)..(2 * U),
            ‖∫ t : ℝ in (max U y)..(min (2 * U) (y + L)),
              ((c / (k : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I) * Φ t‖ ^ 2) / L := by
        rw [hwin, mul_div_cancel_left₀ _ hL.ne']
      rw [hwin']; ring
  have hsum_int : Summable (fun k : ℕ ↦ ∫ τ : ℝ in (-L)..L, term k τ) := by
    refine Summable.of_norm ?_
    refine (hS1_sum.mul_left ((2 * L) * (U * MΦ ^ 2))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const (a := -L) (b := L)
      (f := term k) fun τ hτ ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hτ
        exact hterm_norm k τ (Set.Ioc_subset_Icc_self hτ)
    rw [show L - -L = 2 * L by ring, abs_of_pos (by positivity)] at hni
    linarith
  have hW_sum : Summable (main1W δ U L c Φ) := by
    have h1 := (Complex.reCLM.hasSum hsum_int.hasSum).summable
    have h2 : main1W δ U L c Φ = fun k ↦ L * (∫ τ : ℝ in (-L)..L, term k τ).re := by
      ext k; rw [hk_re_eq k]; field_simp [hL.ne']
    rw [h2]; exact h1.mul_left L
  refine ⟨hW_sum, ?_⟩
  rw [hswap_tsum, Complex.re_tsum hsum_int]
  simp_rw [hk_re_eq, div_eq_mul_inv, tsum_mul_right]
  ring


private lemma main1_near_sum_qual_le {δ U L c MΦ MΦ' Csh : ℝ} {W : ℕ → ℝ}
    (hδ0 : 0 < δ) (hL1 : 1 ≤ L) (hLU : L ≤ U) (hc16 : 16 ≤ c)
    (h2Lc4 : 2 * L ≤ c ^ (1 / 4 : ℝ)) (hMΦ : 0 ≤ MΦ) (hMΦ' : 0 ≤ MΦ') (hCsh : 0 < Csh)
    (hsh : ∀ ⦃c0 H : ℝ⦄, 16 ≤ c0 → c0 ^ (3 / 4 : ℝ) ≤ H → H ≤ c0 / 2 →
      (∑ k ∈ Finset.Icc 1 ⌊c0 + H⌋₊, if c0 - H ≤ (k : ℝ) then ArithmeticFunction.vonMangoldt k else 0) ≤ Csh * H)
    (hW_triv : ∀ k : ℕ, 1 ≤ k → W k ≤
      (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)) *
        ((U + L) * (L * MΦ) ^ 2)) :
    (∑' k : ℕ, if (1 ≤ k ∧ |(k : ℝ) - c| ≤ c / (2 * L)) then W k else 0) ≤
      (U + L) * (Csh * L * Real.log (2 * c) * (MΦ + L * MΦ') ^ 2) := by
  have hL : 0 < L := by linarith
  have hUpos : 0 < U := by linarith
  have hc : 0 < c := by linarith
  set H₀ : ℝ := c / (2 * L)
  have hH₀_pos : 0 < H₀ := by dsimp [H₀]; positivity
  have hH₀_ge : c ^ (3 / 4 : ℝ) ≤ H₀ := by
    dsimp [H₀]; rw [le_div_iff₀ (by positivity)]
    calc c ^ (3 / 4 : ℝ) * (2 * L)
        ≤ c ^ (3 / 4 : ℝ) * c ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left h2Lc4 (by positivity)
      _ = c ^ ((3 / 4 : ℝ) + 1 / 4) := (Real.rpow_add hc _ _).symm
      _ = c := by norm_num
  have hH₀_le : H₀ ≤ c / 2 := div_le_div_of_nonneg_left hc.le two_pos (by linarith)
  let P_near : ℕ → Prop := fun k ↦ 1 ≤ k ∧ |(k : ℝ) - c| ≤ H₀
  have hsupp : ∀ k : ℕ, k ∉ Finset.Icc 1 ⌊c + H₀⌋₊ → (if P_near k then W k else 0) = 0 := by
    intro k hk
    split_ifs with hP
    · exfalso; apply hk
      rw [Finset.mem_Icc]
      have habs := abs_le.mp hP.2
      exact ⟨hP.1, Nat.le_floor (by linarith)⟩
    · rfl
  rw [tsum_eq_sum hsupp]
  have hlog2c_nn : 0 ≤ Real.log (2 * c) := Real.log_nonneg (by linarith)
  have hK_nn : 0 ≤ (Real.log (2 * c) * (2 / c)) * ((U + L) * (L * (MΦ + L * MΦ')) ^ 2) := by positivity
  have hterm_le (k : ℕ) (_ : k ∈ Finset.Icc 1 ⌊c + H₀⌋₊) :
      (if P_near k then W k else 0) ≤
        ((Real.log (2 * c) * (2 / c)) * ((U + L) * (L * (MΦ + L * MΦ')) ^ 2)) *
          (if c - H₀ ≤ (k : ℝ) then ArithmeticFunction.vonMangoldt k else 0) := by
    split_ifs with hP hlo
    · have habs := abs_le.mp hP.2
      have hk_ge : c / 2 ≤ (k : ℝ) := by linarith
      have hk_le : (k : ℝ) ≤ 2 * c := by linarith
      have hlam1 : (ArithmeticFunction.vonMangoldt k : ℝ) ≤ Real.log (2 * c) :=
        ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr hP.1) hk_le)
      have hlam2 : (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 ≤
          Real.log (2 * c) * ArithmeticFunction.vonMangoldt k := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hlam1 ArithmeticFunction.vonMangoldt_nonneg
      have hk_pow : (k : ℝ) ^ (-(1 + 2 * δ)) ≤ 2 / c := by
        have h1 : (k : ℝ) ^ (-(1 + 2 * δ)) ≤ (k : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hP.1) (by linarith)
        rw [Real.rpow_neg_one] at h1
        calc (k : ℝ) ^ (-(1 + 2 * δ)) ≤ (k : ℝ)⁻¹ := h1
          _ ≤ (c / 2)⁻¹ := inv_anti₀ (by linarith) hk_ge
          _ = 2 / c := by rw [inv_div, div_eq_mul_inv]
      have hMle : (L * MΦ) ^ 2 ≤ (L * (MΦ + L * MΦ')) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hL.le hMΦ']) hL.le) 2
      calc W k
          ≤ (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)) *
              ((U + L) * (L * MΦ) ^ 2) := hW_triv k hP.1
        _ ≤ ((Real.log (2 * c) * ArithmeticFunction.vonMangoldt k) * (2 / c)) *
              ((U + L) * (L * (MΦ + L * MΦ')) ^ 2) :=
            mul_le_mul (mul_le_mul hlam2 hk_pow (by positivity) (by positivity))
              (mul_le_mul_of_nonneg_left hMle (by linarith)) (by positivity) (by positivity)
        _ = ((Real.log (2 * c) * (2 / c)) * ((U + L) * (L * (MΦ + L * MΦ')) ^ 2)) *
              ArithmeticFunction.vonMangoldt k := by ring
    · exfalso; exact hlo (by linarith [(abs_le.mp hP.2).1])
    · exact mul_nonneg hK_nn ArithmeticFunction.vonMangoldt_nonneg
    · simp
  calc (∑ k ∈ Finset.Icc 1 ⌊c + H₀⌋₊, if P_near k then W k else 0)
      ≤ ∑ k ∈ Finset.Icc 1 ⌊c + H₀⌋₊,
          ((Real.log (2 * c) * (2 / c)) * ((U + L) * (L * (MΦ + L * MΦ')) ^ 2)) *
            (if c - H₀ ≤ (k : ℝ) then ArithmeticFunction.vonMangoldt k else 0) :=
        Finset.sum_le_sum hterm_le
    _ = ((Real.log (2 * c) * (2 / c)) * ((U + L) * (L * (MΦ + L * MΦ')) ^ 2)) *
          (∑ k ∈ Finset.Icc 1 ⌊c + H₀⌋₊, if c - H₀ ≤ (k : ℝ) then ArithmeticFunction.vonMangoldt k else 0) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((Real.log (2 * c) * (2 / c)) * ((U + L) * (L * (MΦ + L * MΦ')) ^ 2)) * (Csh * H₀) :=
        mul_le_mul_of_nonneg_left (hsh hc16 hH₀_ge hH₀_le) hK_nn
    _ = (U + L) * (Csh * L * Real.log (2 * c) * (MΦ + L * MΦ') ^ 2) := by
        dsimp [H₀]; field_simp [hc.ne', hL.ne']

private lemma main1_mid_sum_qual_le {δ U L c MΦ MΦ' Csh : ℝ} {W : ℕ → ℝ}
    (hδ0 : 0 < δ) (hL1 : 1 ≤ L) (hLU : L ≤ U) (hc16 : 16 ≤ c)
    (h2Lc4 : 2 * L ≤ c ^ (1 / 4 : ℝ)) (hMΦ : 0 ≤ MΦ) (hMΦ' : 0 ≤ MΦ') (hCsh : 0 < Csh)
    (hsh : ∀ ⦃c0 H : ℝ⦄, 16 ≤ c0 → c0 ^ (3 / 4 : ℝ) ≤ H → H ≤ c0 / 2 →
      (∑ k ∈ Finset.Icc 1 ⌊c0 + H⌋₊, if c0 - H ≤ (k : ℝ) then ArithmeticFunction.vonMangoldt k else 0) ≤ Csh * H)
    (hW_ibp : ∀ k : ℕ, 1 ≤ k → Real.log (c / k) ≠ 0 → W k ≤
      (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)) *
        ((U + L) * (2 * (MΦ + L * MΦ') / |Real.log (c / k)|) ^ 2)) :
    (∑' k : ℕ, if (1 ≤ k ∧ c / 2 ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * c ∧ c / (2 * L) < |(k : ℝ) - c|)
        then W k else 0) ≤
      (U + L) * (256 * max Csh 36 * L * Real.log (2 * c) * (MΦ + L * MΦ') ^ 2) := by
  have hL : 0 < L := by linarith
  have hUpos : 0 < U := by linarith
  have hc : 0 < c := by linarith
  set H₀ : ℝ := c / (2 * L)
  have hH₀_pos : 0 < H₀ := by dsimp [H₀]; positivity
  have hH₀_ge : c ^ (3 / 4 : ℝ) ≤ H₀ := by
    dsimp [H₀]; rw [le_div_iff₀ (by positivity)]
    calc c ^ (3 / 4 : ℝ) * (2 * L)
        ≤ c ^ (3 / 4 : ℝ) * c ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left h2Lc4 (by positivity)
      _ = c ^ ((3 / 4 : ℝ) + 1 / 4) := (Real.rpow_add hc _ _).symm
      _ = c := by norm_num
  set Cmid : ℝ := max Csh 36
  have hCmid_pos : 0 < Cmid := lt_of_lt_of_le hCsh (le_max_left _ _)
  let P_mid : ℕ → Prop := fun k ↦ 1 ≤ k ∧ c / 2 ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * c ∧ H₀ < |(k : ℝ) - c|
  have hlog_mid (k : ℕ) (hP : P_mid k) : |(k : ℝ) - c| / (2 * c) ≤ |Real.log (c / k)| := by
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hP.1
    rcases le_total c (k : ℝ) with hck | hkc
    · have hge1 : 1 ≤ (k : ℝ) / c := (one_le_div hc).mpr hck
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hkpos hc)
      have heq : 1 - ((k : ℝ) / c)⁻¹ = ((k : ℝ) - c) / (k : ℝ) := by
        rw [inv_div]; field_simp [hkpos.ne']
      rw [heq] at h1
      have hneg : Real.log (c / k) = -Real.log ((k : ℝ) / c) := by rw [← Real.log_inv, inv_div]
      rw [hneg, abs_neg, abs_of_nonneg (Real.log_nonneg hge1), abs_of_nonneg (sub_nonneg.mpr hck)]
      exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hck) hkpos hP.2.2.1).trans h1
    · have hge1 : 1 ≤ c / (k : ℝ) := (one_le_div hkpos).mpr hkc
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hc hkpos)
      have heq : 1 - (c / (k : ℝ))⁻¹ = (c - (k : ℝ)) / c := by
        rw [inv_div]; field_simp [hc.ne']
      rw [heq] at h1
      rw [abs_of_nonneg (Real.log_nonneg hge1), abs_of_nonpos (sub_nonpos.mpr hkc), neg_sub]
      exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hkc) hc (by linarith)).trans h1
  set K_m : ℝ := (U + L) * (32 * c * Real.log (2 * c) * (MΦ + L * MΦ') ^ 2)
  have hlog2c_nn : 0 ≤ Real.log (2 * c) := Real.log_nonneg (by linarith)
  have hKm_nn : 0 ≤ K_m := by dsimp [K_m]; positivity
  have hK_mid_le (k : ℕ) (hP : P_mid k) :
      W k ≤ K_m * (ArithmeticFunction.vonMangoldt k * (((k : ℝ) - c) ^ 2)⁻¹) := by
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hP.1
    have hlog_ge := hlog_mid k hP
    have habs_pos : 0 < |(k : ℝ) - c| := lt_trans hH₀_pos hP.2.2.2
    have hlog_pos : 0 < |Real.log (c / k)| := lt_of_lt_of_le (by positivity) hlog_ge
    have hlog_ne : Real.log (c / k) ≠ 0 := abs_pos.mp hlog_pos
    have hlam : (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 ≤
        Real.log (2 * c) * ArithmeticFunction.vonMangoldt k := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hkpos hP.2.2.1))
        ArithmeticFunction.vonMangoldt_nonneg
    have hk_pow : (k : ℝ) ^ (-(1 + 2 * δ)) ≤ 2 / c := by
      have h1 : (k : ℝ) ^ (-(1 + 2 * δ)) ≤ (k : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hP.1) (by linarith)
      rw [Real.rpow_neg_one] at h1
      calc (k : ℝ) ^ (-(1 + 2 * δ)) ≤ (k : ℝ)⁻¹ := h1
        _ ≤ (c / 2)⁻¹ := inv_anti₀ (by linarith) hP.2.1
        _ = 2 / c := by rw [inv_div, div_eq_mul_inv]
    have hdiv_log : 1 / |Real.log (c / k)| ≤ 2 * c / |(k : ℝ) - c| := by
      rw [div_le_div_iff₀ hlog_pos habs_pos, one_mul]
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * c)).mp hlog_ge
      linarith
    have hsq_log : (2 * (MΦ + L * MΦ') / |Real.log (c / k)|) ^ 2 ≤
        16 * c ^ 2 * (MΦ + L * MΦ') ^ 2 * (((k : ℝ) - c) ^ 2)⁻¹ := by
      have h1 : 2 * (MΦ + L * MΦ') / |Real.log (c / k)| ≤
          2 * (MΦ + L * MΦ') * (2 * c / |(k : ℝ) - c|) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hdiv_log (by positivity)
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      conv_rhs at h2 => rw [mul_pow, div_pow, sq_abs]
      calc (2 * (MΦ + L * MΦ') / |Real.log (c / k)|) ^ 2
          ≤ (2 * (MΦ + L * MΦ')) ^ 2 * ((2 * c) ^ 2 / ((k : ℝ) - c) ^ 2) := h2
        _ = 16 * c ^ 2 * (MΦ + L * MΦ') ^ 2 * (((k : ℝ) - c) ^ 2)⁻¹ := by
            rw [div_eq_mul_inv]; ring
    calc W k ≤ (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)) *
            ((U + L) * (2 * (MΦ + L * MΦ') / |Real.log (c / k)|) ^ 2) := hW_ibp k hP.1 hlog_ne
      _ ≤ ((Real.log (2 * c) * ArithmeticFunction.vonMangoldt k) * (2 / c)) *
            ((U + L) * (16 * c ^ 2 * (MΦ + L * MΦ') ^ 2 * (((k : ℝ) - c) ^ 2)⁻¹)) :=
          mul_le_mul (mul_le_mul hlam hk_pow (by positivity) (by positivity))
            (mul_le_mul_of_nonneg_left hsq_log (by linarith)) (by positivity) (by positivity)
      _ = K_m * (ArithmeticFunction.vonMangoldt k * (((k : ℝ) - c) ^ 2)⁻¹) := by
          dsimp [K_m]; field_simp [hc.ne']; ring
  have hsupp_mid : ∀ k : ℕ, k ∉ Finset.Icc 1 ⌊2 * c⌋₊ → (if P_mid k then W k else 0) = 0 := by
    intro k hk; split_ifs with hP
    · exfalso; exact hk (Finset.mem_Icc.mpr ⟨hP.1, Nat.le_floor hP.2.2.1⟩)
    · rfl
  rw [tsum_eq_sum hsupp_mid]
  have hshort_all (H : ℝ) (hH : H₀ ≤ H) :
      (∑ k ∈ Finset.Icc 1 ⌊2 * c⌋₊, if |(k : ℝ) - c| ≤ H then ArithmeticFunction.vonMangoldt k else 0) ≤
        Cmid * H := by
    by_cases hH2 : H ≤ c / 2
    · have hle_fl : ⌊c + H⌋₊ ≤ ⌊2 * c⌋₊ := Nat.floor_mono (by linarith)
      have h1 : (∑ k ∈ Finset.Icc 1 ⌊2 * c⌋₊, if |(k : ℝ) - c| ≤ H then ArithmeticFunction.vonMangoldt k else 0) ≤
          ∑ k ∈ Finset.Icc 1 ⌊c + H⌋₊, if c - H ≤ (k : ℝ) then ArithmeticFunction.vonMangoldt k else 0 := by
        have hsub : Finset.Icc 1 ⌊c + H⌋₊ ⊆ Finset.Icc 1 ⌊2 * c⌋₊ := Finset.Icc_subset_Icc_right hle_fl
        have h2 : (∑ k ∈ Finset.Icc 1 ⌊2 * c⌋₊, if |(k : ℝ) - c| ≤ H then ArithmeticFunction.vonMangoldt k else 0) =
            ∑ k ∈ Finset.Icc 1 ⌊c + H⌋₊, if |(k : ℝ) - c| ≤ H then ArithmeticFunction.vonMangoldt k else 0 := by
          symm
          refine Finset.sum_subset hsub fun k _ hk_not ↦ ?_
          have hnot : ¬ |(k : ℝ) - c| ≤ H := by
            intro habs; apply hk_not
            rw [Finset.mem_Icc]
            have hk1 : 1 ≤ k := by
              have : (1 : ℝ) ≤ (k : ℝ) := by linarith [(abs_le.mp habs).1]
              exact_mod_cast this
            exact ⟨hk1, Nat.le_floor (by linarith [(abs_le.mp habs).2])⟩
          simp only [hnot, ↓reduceIte]
        rw [h2]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs with h1' h2'
        · exact le_rfl
        · exfalso; exact h2' (by linarith [(abs_le.mp h1').1])
        · exact ArithmeticFunction.vonMangoldt_nonneg
        · exact le_rfl
      have hbd := hsh hc16 (hH₀_ge.trans hH) hH2
      exact h1.trans (hbd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hH₀_pos.le.trans hH)))
    · push Not at hH2
      have hsub : Finset.Icc 1 ⌊2 * c⌋₊ ⊆ Finset.range (⌊2 * c⌋₊ + 1) := by
        intro k hk; rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
      have hlog4 : Real.log 4 + 4 ≤ 6 := by
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        have := Real.log_two_lt_d9
        linarith
      have hfl : ((⌊2 * c⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * c := by
        push_cast; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * c)]
      have hsum_all : (∑ k ∈ Finset.Icc 1 ⌊2 * c⌋₊, if |(k : ℝ) - c| ≤ H then ArithmeticFunction.vonMangoldt k else 0) ≤
          (Real.log 4 + 4) * ((⌊2 * c⌋₊ + 1 : ℕ) : ℝ) := by
        calc _ ≤ ∑ k ∈ Finset.Icc 1 ⌊2 * c⌋₊, ArithmeticFunction.vonMangoldt k :=
              Finset.sum_le_sum fun k _ ↦ by split_ifs; exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg
          _ ≤ ∑ k ∈ Finset.range (⌊2 * c⌋₊ + 1), ArithmeticFunction.vonMangoldt k :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
          _ ≤ (Real.log 4 + 4) * ((⌊2 * c⌋₊ + 1 : ℕ) : ℝ) := Chebyshev.sum_range_vonMangoldt_le _
      have h36 : (36 : ℝ) ≤ Cmid := le_max_right _ _
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  set J : ℕ := ⌈2 * L⌉₊
  have h2J_ge : c ≤ (2 : ℝ) ^ J * H₀ := by
    have hJ1 : 2 * L ≤ (J : ℝ) := Nat.le_ceil _
    have hJ2 : (J : ℝ) ≤ (2 : ℝ) ^ J := by exact_mod_cast Nat.lt_two_pow_self.le
    have h1 : 2 * L ≤ (2 : ℝ) ^ J := hJ1.trans hJ2
    dsimp [H₀]
    calc c = (2 * L) * (c / (2 * L)) := by field_simp [hL.ne']
      _ ≤ (2 : ℝ) ^ J * (c / (2 * L)) := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hsum_lam_inv :
      (∑ k ∈ Finset.Icc 1 ⌊2 * c⌋₊,
        if P_mid k then ArithmeticFunction.vonMangoldt k * (((k : ℝ) - c) ^ 2)⁻¹ else 0) ≤
        8 * Cmid * L / c := by
    have hcov : ∀ k ∈ Finset.Icc 1 ⌊2 * c⌋₊,
        (if P_mid k then ArithmeticFunction.vonMangoldt k * (((k : ℝ) - c) ^ 2)⁻¹ else 0) ≤
        ∑ j ∈ Finset.range J,
          if (2 : ℝ) ^ j * H₀ < |(k : ℝ) - c| ∧ |(k : ℝ) - c| ≤ (2 : ℝ) ^ (j + 1) * H₀
          then ArithmeticFunction.vonMangoldt k * (((k : ℝ) - c) ^ 2)⁻¹ else 0 := by
      intro k _
      by_cases hP : P_mid k
      · simp only [hP, ↓reduceIte]
        have habs_le_c : |(k : ℝ) - c| ≤ c := abs_le.mpr ⟨by linarith [hP.2.1], by linarith [hP.2.2.1]⟩
        have hex : ∃ m : ℕ, |(k : ℝ) - c| ≤ (2 : ℝ) ^ m * H₀ := ⟨J, habs_le_c.trans h2J_ge⟩
        classical
        set m : ℕ := Nat.find hex
        have hm_le : |(k : ℝ) - c| ≤ (2 : ℝ) ^ m * H₀ := Nat.find_spec hex
        have hm_le_J : m ≤ J := Nat.find_min' hex (habs_le_c.trans h2J_ge)
        have hm_pos : 0 < m := by
          by_contra hm0
          have hm_eq : m = 0 := by omega
          rw [hm_eq, pow_zero, one_mul] at hm_le
          linarith [hP.2.2.2]
        have hm_gt : (2 : ℝ) ^ (m - 1) * H₀ < |(k : ℝ) - c| :=
          lt_of_not_ge (Nat.find_min hex (by omega : m - 1 < m))
        have hj_mem : m - 1 ∈ Finset.range J := Finset.mem_range.mpr (by omega)
        have hj_cond : (2 : ℝ) ^ (m - 1) * H₀ < |(k : ℝ) - c| ∧ |(k : ℝ) - c| ≤ (2 : ℝ) ^ ((m - 1) + 1) * H₀ := by
          rw [Nat.sub_add_cancel hm_pos]; exact ⟨hm_gt, hm_le⟩
        have hle_single := Finset.single_le_sum
          (f := fun j : ℕ ↦ if (2 : ℝ) ^ j * H₀ < |(k : ℝ) - c| ∧ |(k : ℝ) - c| ≤ (2 : ℝ) ^ (j + 1) * H₀
            then ArithmeticFunction.vonMangoldt k * (((k : ℝ) - c) ^ 2)⁻¹ else 0)
          (fun j _ ↦ by split_ifs; exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity); exact le_rfl)
          hj_mem
        simpa only [hj_cond, and_self, ↓reduceIte] using hle_single
      · simp only [hP, ↓reduceIte]
        exact Finset.sum_nonneg fun j _ ↦ by
          split_ifs; exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity); exact le_rfl
    have hshell_bd (j : ℕ) :
        (∑ k ∈ Finset.Icc 1 ⌊2 * c⌋₊,
          if (2 : ℝ) ^ j * H₀ < |(k : ℝ) - c| ∧ |(k : ℝ) - c| ≤ (2 : ℝ) ^ (j + 1) * H₀
          then ArithmeticFunction.vonMangoldt k * (((k : ℝ) - c) ^ 2)⁻¹ else 0) ≤
        (2 * Cmid / H₀) * ((1 / 2 : ℝ) ^ j) := by
      have hRj_pos : 0 < (2 : ℝ) ^ j * H₀ := by positivity
      have hterm_j (k : ℕ) (_ : k ∈ Finset.Icc 1 ⌊2 * c⌋₊) :
          (if (2 : ℝ) ^ j * H₀ < |(k : ℝ) - c| ∧ |(k : ℝ) - c| ≤ (2 : ℝ) ^ (j + 1) * H₀
            then ArithmeticFunction.vonMangoldt k * (((k : ℝ) - c) ^ 2)⁻¹ else 0) ≤
          (((2 : ℝ) ^ j * H₀) ^ 2)⁻¹ *
            (if |(k : ℝ) - c| ≤ (2 : ℝ) ^ (j + 1) * H₀ then ArithmeticFunction.vonMangoldt k else 0) := by
        split_ifs with h1 h2
        · rw [mul_comm ((((2 : ℝ) ^ j * H₀) ^ 2)⁻¹)]
          refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
          rw [← sq_abs ((k : ℝ) - c)]
          exact inv_anti₀ (sq_pos_of_pos hRj_pos) (pow_le_pow_left₀ hRj_pos.le h1.1.le 2)
        · exfalso; exact h2 h1.2
        · exact mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg
        · simp
      have hgeH₀ : H₀ ≤ (2 : ℝ) ^ (j + 1) * H₀ := by
        have h21 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        nlinarith
      calc _ ≤ ∑ k ∈ Finset.Icc 1 ⌊2 * c⌋₊,
              (((2 : ℝ) ^ j * H₀) ^ 2)⁻¹ *
                (if |(k : ℝ) - c| ≤ (2 : ℝ) ^ (j + 1) * H₀ then ArithmeticFunction.vonMangoldt k else 0) :=
            Finset.sum_le_sum hterm_j
        _ = (((2 : ℝ) ^ j * H₀) ^ 2)⁻¹ *
              (∑ k ∈ Finset.Icc 1 ⌊2 * c⌋₊,
                if |(k : ℝ) - c| ≤ (2 : ℝ) ^ (j + 1) * H₀ then ArithmeticFunction.vonMangoldt k else 0) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (((2 : ℝ) ^ j * H₀) ^ 2)⁻¹ * (Cmid * ((2 : ℝ) ^ (j + 1) * H₀)) :=
            mul_le_mul_of_nonneg_left (hshort_all _ hgeH₀) (by positivity)
        _ = (2 * Cmid / H₀) * ((1 / 2 : ℝ) ^ j) := by
            rw [one_div, inv_pow, pow_succ]
            have h2ne : ((2 : ℝ) ^ j) ≠ 0 := by positivity
            field_simp [hH₀_pos.ne', h2ne]; ring
    have hgeom : (∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j) ≤ 2 := by
      have h1 : (∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j) = 2 * (1 - (1 / 2 : ℝ) ^ J) := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        ring
      rw [h1]
      have : 0 ≤ (1 / 2 : ℝ) ^ J := by positivity
      linarith
    calc (∑ k ∈ Finset.Icc 1 ⌊2 * c⌋₊,
            if P_mid k then ArithmeticFunction.vonMangoldt k * (((k : ℝ) - c) ^ 2)⁻¹ else 0)
        ≤ ∑ k ∈ Finset.Icc 1 ⌊2 * c⌋₊, ∑ j ∈ Finset.range J,
            if (2 : ℝ) ^ j * H₀ < |(k : ℝ) - c| ∧ |(k : ℝ) - c| ≤ (2 : ℝ) ^ (j + 1) * H₀
            then ArithmeticFunction.vonMangoldt k * (((k : ℝ) - c) ^ 2)⁻¹ else 0 :=
          Finset.sum_le_sum hcov
      _ = ∑ j ∈ Finset.range J, ∑ k ∈ Finset.Icc 1 ⌊2 * c⌋₊,
            if (2 : ℝ) ^ j * H₀ < |(k : ℝ) - c| ∧ |(k : ℝ) - c| ≤ (2 : ℝ) ^ (j + 1) * H₀
            then ArithmeticFunction.vonMangoldt k * (((k : ℝ) - c) ^ 2)⁻¹ else 0 :=
          Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range J, (2 * Cmid / H₀) * ((1 / 2 : ℝ) ^ j) :=
          Finset.sum_le_sum fun j _ ↦ hshell_bd j
      _ = (2 * Cmid / H₀) * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * Cmid / H₀) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 8 * Cmid * L / c := by dsimp [H₀]; field_simp [hc.ne', hL.ne']; ring
  calc (∑ k ∈ Finset.Icc 1 ⌊2 * c⌋₊, if P_mid k then W k else 0)
      ≤ ∑ k ∈ Finset.Icc 1 ⌊2 * c⌋₊,
          K_m * (if P_mid k then ArithmeticFunction.vonMangoldt k * (((k : ℝ) - c) ^ 2)⁻¹ else 0) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs with hP
        · exact hK_mid_le k hP
        · simp
    _ = K_m * ∑ k ∈ Finset.Icc 1 ⌊2 * c⌋₊,
          if P_mid k then ArithmeticFunction.vonMangoldt k * (((k : ℝ) - c) ^ 2)⁻¹ else 0 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ K_m * (8 * Cmid * L / c) := mul_le_mul_of_nonneg_left hsum_lam_inv hKm_nn
    _ = (U + L) * (256 * Cmid * L * Real.log (2 * c) * (MΦ + L * MΦ') ^ 2) := by
        dsimp [K_m]; field_simp [hc.ne']; ring

private lemma main1_far_sum_le {δ U L c MΦ MΦ' : ℝ} {W : ℕ → ℝ}
    (hL : 0 < L) (hLU : L ≤ U) (hc : 0 < c) (hMΦ : 0 ≤ MΦ) (hMΦ' : 0 ≤ MΦ')
    (hW_nn : ∀ k : ℕ, 0 ≤ W k) (hW_sum : Summable W)
    (hS1_sum : Summable (fun k : ℕ ↦ (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ))))
    (hW_ibp : ∀ k : ℕ, 1 ≤ k → Real.log (c / k) ≠ 0 → W k ≤
      (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)) *
        ((U + L) * (2 * (MΦ + L * MΦ') / |Real.log (c / k)|) ^ 2)) :
    (∑' k : ℕ, if (1 ≤ k ∧ ((k : ℝ) < c / 2 ∨ 2 * c < (k : ℝ))) then W k else 0) ≤
      (U + L) * (16 * (∑' k : ℕ, (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ))) *
        (MΦ + L * MΦ') ^ 2) := by
  have hUpos : 0 < U := lt_of_lt_of_le hL hLU
  let P_far : ℕ → Prop := fun k ↦ 1 ≤ k ∧ ((k : ℝ) < c / 2 ∨ 2 * c < (k : ℝ))
  have hlog_far (k : ℕ) (hP : P_far k) : (1 / 2 : ℝ) ≤ |Real.log (c / k)| := by
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hP.1
    rcases hP.2 with hlt | hgt
    · have hge2 : 2 ≤ c / (k : ℝ) := (le_div_iff₀ hkpos).mpr (by linarith)
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hc hkpos)
      have hinv : (c / (k : ℝ))⁻¹ ≤ 1 / 2 := (inv_anti₀ two_pos hge2).trans_eq (by norm_num)
      rw [abs_of_nonneg (Real.log_nonneg (by linarith))]; linarith
    · have hge2 : 2 ≤ (k : ℝ) / c := (le_div_iff₀ hc).mpr (by linarith)
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hkpos hc)
      have hinv : ((k : ℝ) / c)⁻¹ ≤ 1 / 2 := (inv_anti₀ two_pos hge2).trans_eq (by norm_num)
      have hneg : Real.log (c / k) = -Real.log ((k : ℝ) / c) := by rw [← Real.log_inv, inv_div]
      rw [hneg, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith))]; linarith
  have hterm_far (k : ℕ) : (if P_far k then W k else 0) ≤
      ((U + L) * (16 * (MΦ + L * MΦ') ^ 2)) *
        ((ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ))) := by
    split_ifs with hP
    · have hlg := hlog_far k hP
      have hlog_ne : Real.log (c / k) ≠ 0 := abs_pos.mp (by linarith)
      have hsq : (2 * (MΦ + L * MΦ') / |Real.log (c / k)|) ^ 2 ≤ 16 * (MΦ + L * MΦ') ^ 2 := by
        have h1 : 2 * (MΦ + L * MΦ') / |Real.log (c / k)| ≤ 4 * (MΦ + L * MΦ') := by
          rw [div_le_iff₀ (by linarith)]
          have hnn : 0 ≤ MΦ + L * MΦ' := by positivity
          nlinarith
        calc (2 * (MΦ + L * MΦ') / |Real.log (c / k)|) ^ 2
            ≤ (4 * (MΦ + L * MΦ')) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          _ = 16 * (MΦ + L * MΦ') ^ 2 := by ring
      calc W k ≤ (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)) *
              ((U + L) * (2 * (MΦ + L * MΦ') / |Real.log (c / k)|) ^ 2) := hW_ibp k hP.1 hlog_ne
        _ ≤ (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)) *
              ((U + L) * (16 * (MΦ + L * MΦ') ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by linarith)) (by positivity)
        _ = ((U + L) * (16 * (MΦ + L * MΦ') ^ 2)) *
              ((ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ))) := by ring
    · positivity
  have hsf : Summable (fun k : ℕ ↦ if P_far k then W k else 0) :=
    hW_sum.of_nonneg_of_le
      (fun k ↦ by split_ifs; exact hW_nn k; exact le_rfl)
      (fun k ↦ by split_ifs; exact le_rfl; exact hW_nn k)
  calc (∑' k : ℕ, if P_far k then W k else 0)
      ≤ ∑' k : ℕ, ((U + L) * (16 * (MΦ + L * MΦ') ^ 2)) *
          ((ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ))) :=
        hsf.tsum_le_tsum hterm_far (hS1_sum.mul_left _)
    _ = (U + L) * (16 * (∑' k : ℕ, (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ))) *
          (MΦ + L * MΦ') ^ 2) := by rw [tsum_mul_left]; ring

/-- Uniform-in-`δ` bound on the `M1` main-term contribution under RH, saving a full `log(2c)` via short-interval Chebyshev. -/
theorem main1_bound_qual (hRH : RiemannHypothesis) :
    ∃ C1 : ℝ, 0 < C1 ∧
      ∀ ⦃δ U L c MΦ MΦ' : ℝ⦄ {Φ Φ' : ℝ → ℂ},
        0 < δ → δ ≤ 1 / 2 → 1 ≤ L → L ≤ U → 16 ≤ c → 2 * L ≤ c ^ (1 / 4 : ℝ) →
        0 ≤ MΦ → 0 ≤ MΦ' →
        (∀ t ∈ Set.Icc U (2 * U), HasDerivAt Φ (Φ' t) t) →
        ContinuousOn Φ' (Set.Icc U (2 * U)) →
        (∀ t ∈ Set.Icc U (2 * U), ‖Φ t‖ ≤ MΦ) →
        (∀ t ∈ Set.Icc U (2 * U), ‖Φ' t‖ ≤ MΦ') →
        ((U + L) / L) *
          (∫ τ : ℝ in (-L)..L, ((1 - |τ| / L : ℝ) : ℂ) * (c : ℂ) ^ ((τ : ℂ) * I) * M1 δ τ *
            ∫ x : ℝ in (max U (U - τ))..(min (2 * U) (2 * U - τ)),
              Φ (x + τ) * starRingEnd ℂ (Φ x)).re ≤
        C1 * U ^ 2 * (Real.log (2 * c) / L + 1 / (δ ^ 2 * L ^ 2)) * (MΦ + L * MΦ') ^ 2 := by
  obtain ⟨Csh, hCsh, hsh⟩ := vonMangoldt_short_interval_le_of_RH hRH
  obtain ⟨Csq, hCsq, hsq⟩ := tsum_vonMangoldt_sq_le
  set C1 : ℝ := max (4 * (Csh + 256 * max Csh 36)) (64 * Csq)
  have hC1 : 0 < C1 := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C1, hC1, ?_⟩
  intro δ U L c MΦ MΦ' Φ Φ' hδ0 hδ2 hL1 hLU hc16 h2Lc4 hMΦ hMΦ' hΦd hΦ'c hΦbd hΦ'bd
  have hL : 0 < L := by linarith
  have hUpos : 0 < U := by linarith
  have hc : 0 < c := by linarith
  obtain ⟨hS1_sum, hS1_le⟩ := hsq hδ0 hδ2
  have hΦc : ContinuousOn Φ (Set.Icc U (2 * U)) := fun t ht ↦ (hΦd t ht).continuousAt.continuousWithinAt
  obtain ⟨hW_sum, hmain_eq⟩ := main1_fejer_eq hL hLU hc hMΦ hS1_sum hΦc hΦbd
  rw [hmain_eq]
  let W := main1W δ U L c Φ
  have hW_nn (k : ℕ) : 0 ≤ W k := by
    dsimp [W, main1W]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)
  have hW_triv (k : ℕ) (hk : 1 ≤ k) :
      W k ≤ (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)) *
        ((U + L) * (L * MΦ) ^ 2) := by
    have hk0 : k ≠ 0 := by omega
    dsimp [W, main1W]; simp only [hk0, ↓reduceIte]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpt : ∀ y ∈ Set.Icc (U - L) (2 * U),
        ‖∫ t : ℝ in (max U y)..(min (2 * U) (y + L)),
          ((c / (k : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I) * Φ t‖ ^ 2 ≤ (L * MΦ) ^ 2 := by
      intro y hy
      have hle : max U y ≤ min (2 * U) (y + L) :=
        max_le (le_min (by linarith) (by linarith [hy.1])) (le_min hy.2 (by linarith))
      have hlen : min (2 * U) (y + L) - max U y ≤ L := by
        have h1 : min (2 * U) (y + L) ≤ y + L := min_le_right _ _
        have h2 : y ≤ max U y := le_max_right _ _
        linarith
      have hck : 0 < c / (k : ℝ) := div_pos hc (Nat.cast_pos.mpr (by omega))
      have hpt2 : ∀ t ∈ Set.uIoc (max U y) (min (2 * U) (y + L)),
          ‖((c / (k : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I) * Φ t‖ ≤ MΦ := by
        intro t ht
        rw [Set.uIoc_of_le hle] at ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hck]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Real.rpow_zero, one_mul]
        exact hΦbd t ⟨le_trans (le_max_left _ _) ht.1.le, ht.2.trans (min_le_left _ _)⟩
      have hni := intervalIntegral.norm_integral_le_of_norm_le_const hpt2
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hni
      have hleL : ‖∫ t : ℝ in (max U y)..(min (2 * U) (y + L)),
          ((c / (k : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I) * Φ t‖ ≤ L * MΦ := by
        calc _ ≤ MΦ * (min (2 * U) (y + L) - max U y) := hni
          _ ≤ MΦ * L := mul_le_mul_of_nonneg_left hlen hMΦ
          _ = L * MΦ := mul_comm _ _
      exact pow_le_pow_left₀ (norm_nonneg _) hleL 2
    have hcont_w : ContinuousOn (fun y : ℝ ↦
        ‖∫ t : ℝ in (max U y)..(min (2 * U) (y + L)),
          ((c / (k : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I) * Φ t‖ ^ 2) (Set.Icc (U - L) (2 * U)) :=
      ((continuousOn_window_integral hL hLU
        (((Complex.continuous_ofReal.mul continuous_const).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr (div_pos hc (Nat.cast_pos.mpr (by omega))).ne'))).continuousOn.mul
          hΦc)).norm).pow 2
    have hle_int := intervalIntegral.integral_mono_on (by linarith : U - L ≤ 2 * U)
      ((hcont_w.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable)
      (intervalIntegrable_const (μ := volume)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, show 2 * U - (U - L) = U + L by ring] at hle_int
    exact hle_int
  have hW_ibp (k : ℕ) (hk : 1 ≤ k) (hlog : Real.log (c / k) ≠ 0) :
      W k ≤ (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ)) *
        ((U + L) * (2 * (MΦ + L * MΦ') / |Real.log (c / k)|) ^ 2) := by
    have hk0 : k ≠ 0 := by omega
    dsimp [W, main1W]; simp only [hk0, ↓reduceIte]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcont_w : ContinuousOn (fun y : ℝ ↦
        ‖∫ t : ℝ in (max U y)..(min (2 * U) (y + L)),
          ((c / (k : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I) * Φ t‖ ^ 2) (Set.Icc (U - L) (2 * U)) :=
      ((continuousOn_window_integral hL hLU
        (((Complex.continuous_ofReal.mul continuous_const).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr (div_pos hc (Nat.cast_pos.mpr (by omega))).ne'))).continuousOn.mul
          hΦc)).norm).pow 2
    have hle_int := intervalIntegral.integral_mono_on (by linarith : U - L ≤ 2 * U)
      ((hcont_w.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable)
      (intervalIntegrable_const (μ := volume)) fun y hy ↦ by
        have hle : max U y ≤ min (2 * U) (y + L) :=
          max_le (le_min (by linarith) (by linarith [hy.1])) (le_min hy.2 (by linarith))
        have hsub : Set.Icc (max U y) (min (2 * U) (y + L)) ⊆ Set.Icc U (2 * U) :=
          Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
        have hlen : min (2 * U) (y + L) - max U y ≤ L := by
          have h1 : min (2 * U) (y + L) ≤ y + L := min_le_right _ _
          have h2 : y ≤ max U y := le_max_right _ _
          linarith
        have hibp := norm_osc_integral_le hc (by omega) hle hMΦ hMΦ' hlog
          (fun t ht ↦ hΦd t (hsub ht)) (hΦ'c.mono hsub)
          (fun t ht ↦ hΦbd t (hsub ht)) (fun t ht ↦ hΦ'bd t (hsub ht))
        have hbd : (2 * MΦ + (min (2 * U) (y + L) - max U y) * MΦ') / |Real.log (c / k)| ≤
            2 * (MΦ + L * MΦ') / |Real.log (c / k)| := by
          refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
          have h1 := mul_le_mul_of_nonneg_right hlen hMΦ'
          have h2 : 0 ≤ L * MΦ' := mul_nonneg hL.le hMΦ'
          linarith
        exact pow_le_pow_left₀ (norm_nonneg _) (hibp.trans hbd) 2
    rw [intervalIntegral.integral_const, smul_eq_mul, show 2 * U - (U - L) = U + L by ring] at hle_int
    exact hle_int
  let P_near : ℕ → Prop := fun k ↦ 1 ≤ k ∧ |(k : ℝ) - c| ≤ c / (2 * L)
  let P_mid : ℕ → Prop := fun k ↦ 1 ≤ k ∧ c / 2 ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * c ∧ c / (2 * L) < |(k : ℝ) - c|
  let P_far : ℕ → Prop := fun k ↦ 1 ≤ k ∧ ((k : ℝ) < c / 2 ∨ 2 * c < (k : ℝ))
  have hsum_split : (∑' k : ℕ, W k) ≤
      (∑' k : ℕ, if P_near k then W k else 0) +
      (∑' k : ℕ, if P_mid k then W k else 0) +
      (∑' k : ℕ, if P_far k then W k else 0) := by
    have hsn : Summable (fun k : ℕ ↦ if P_near k then W k else 0) :=
      hW_sum.of_nonneg_of_le (fun k ↦ by split_ifs; exact hW_nn k; exact le_rfl)
        (fun k ↦ by split_ifs; exact le_rfl; exact hW_nn k)
    have hsm : Summable (fun k : ℕ ↦ if P_mid k then W k else 0) :=
      hW_sum.of_nonneg_of_le (fun k ↦ by split_ifs; exact hW_nn k; exact le_rfl)
        (fun k ↦ by split_ifs; exact le_rfl; exact hW_nn k)
    have hsf : Summable (fun k : ℕ ↦ if P_far k then W k else 0) :=
      hW_sum.of_nonneg_of_le (fun k ↦ by split_ifs; exact hW_nn k; exact le_rfl)
        (fun k ↦ by split_ifs; exact le_rfl; exact hW_nn k)
    rw [← hsn.tsum_add hsm, ← (hsn.add hsm).tsum_add hsf]
    refine hW_sum.tsum_le_tsum (fun k ↦ ?_) ((hsn.add hsm).add hsf)
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [W, main1W]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      by_cases hn : |(k : ℝ) - c| ≤ c / (2 * L)
      · have h1 : P_near k := ⟨hk1, hn⟩
        have : 0 ≤ (if P_mid k then W k else 0) := by split_ifs; exact hW_nn k; exact le_rfl
        have : 0 ≤ (if P_far k then W k else 0) := by split_ifs; exact hW_nn k; exact le_rfl
        simp only [h1, ↓reduceIte]; linarith
      · push Not at hn
        by_cases hm : c / 2 ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * c
        · have h2 : P_mid k := ⟨hk1, hm.1, hm.2, hn⟩
          have : 0 ≤ (if P_near k then W k else 0) := by split_ifs; exact hW_nn k; exact le_rfl
          have : 0 ≤ (if P_far k then W k else 0) := by split_ifs; exact hW_nn k; exact le_rfl
          simp only [h2, ↓reduceIte]; linarith
        · have h3 : P_far k := by
            refine ⟨hk1, ?_⟩
            by_cases hlt : (k : ℝ) < c / 2
            · exact Or.inl hlt
            · push Not at hlt
              exact Or.inr (lt_of_not_ge fun hle ↦ hm ⟨hlt, hle⟩)
          have : 0 ≤ (if P_near k then W k else 0) := by split_ifs; exact hW_nn k; exact le_rfl
          have : 0 ≤ (if P_mid k then W k else 0) := by split_ifs; exact hW_nn k; exact le_rfl
          simp only [h3, ↓reduceIte]; linarith
  have hnear_bd := main1_near_sum_qual_le hδ0 hL1 hLU hc16 h2Lc4 hMΦ hMΦ' hCsh hsh hW_triv
  have hmid_bd := main1_mid_sum_qual_le hδ0 hL1 hLU hc16 h2Lc4 hMΦ hMΦ' hCsh hsh hW_ibp
  have hfar_bd := main1_far_sum_le hL hLU hc hMΦ hMΦ' hW_nn hW_sum hS1_sum hW_ibp
  have hfar_le : (U + L) * (16 * (∑' k : ℕ, (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ))) *
      (MΦ + L * MΦ') ^ 2) ≤ (U + L) * (16 * (Csq / δ ^ 2) * (MΦ + L * MΦ') ^ 2) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS1_le (by norm_num)) (sq_nonneg _))
      (by linarith)
  have hsum_all : (∑' k : ℕ, W k) ≤
      (U + L) * ((Csh + 256 * max Csh 36) * L * Real.log (2 * c) + 16 * Csq / δ ^ 2) * (MΦ + L * MΦ') ^ 2 := by
    have hstep := le_trans hsum_split (add_le_add (add_le_add hnear_bd hmid_bd) (hfar_bd.trans hfar_le))
    exact hstep.trans_eq (by ring)
  have hUL2 : (U + L) ^ 2 ≤ 4 * U ^ 2 := by nlinarith
  have hlog2c_nn : 0 ≤ Real.log (2 * c) := Real.log_nonneg (by linarith)
  have hA1 : 4 * (Csh + 256 * max Csh 36) ≤ C1 := le_max_left _ _
  have hA2 : 64 * Csq ≤ C1 := le_max_right _ _
  calc ((U + L) / L ^ 2) * ∑' k : ℕ, W k
      ≤ ((U + L) / L ^ 2) *
          ((U + L) * ((Csh + 256 * max Csh 36) * L * Real.log (2 * c) + 16 * Csq / δ ^ 2) * (MΦ + L * MΦ') ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_all (by positivity)
    _ = ((U + L) ^ 2 / L ^ 2) *
          (((Csh + 256 * max Csh 36) * L * Real.log (2 * c) + 16 * Csq / δ ^ 2) * (MΦ + L * MΦ') ^ 2) := by ring
    _ ≤ (4 * U ^ 2 / L ^ 2) *
          (((Csh + 256 * max Csh 36) * L * Real.log (2 * c) + 16 * Csq / δ ^ 2) * (MΦ + L * MΦ') ^ 2) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hUL2 (by positivity)) (by positivity)
    _ = U ^ 2 * ((4 * (Csh + 256 * max Csh 36)) * (Real.log (2 * c) / L) +
          (64 * Csq) * (1 / (δ ^ 2 * L ^ 2))) * (MΦ + L * MΦ') ^ 2 := by
        field_simp [hL.ne', hδ0.ne']; ring
    _ ≤ U ^ 2 * (C1 * (Real.log (2 * c) / L) + C1 * (1 / (δ ^ 2 * L ^ 2))) * (MΦ + L * MΦ') ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right hA1 (by positivity))
              (mul_le_mul_of_nonneg_right hA2 (by positivity)))
            (sq_nonneg _))
          (sq_nonneg _)
    _ = C1 * U ^ 2 * (Real.log (2 * c) / L + 1 / (δ ^ 2 * L ^ 2)) * (MΦ + L * MΦ') ^ 2 := by ring

end GouQualitativeRatiosSquareIntervals

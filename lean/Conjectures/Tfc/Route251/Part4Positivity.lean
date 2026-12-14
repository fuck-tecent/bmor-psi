import Conjectures.Tfc.Route251.Part3Smooth
import Conjectures.Tfc.Route251.Part4Band

namespace TfcRoute251

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

section Positivity

-- Helper: for any f ∈ L^2(X3) and finite-measure E ⊆ X3, ∫_E ∫_{X3} K(x-y) |f y|^(3/2) < ⊤
set_option maxHeartbeats 600000 in
private lemma lintegral_K_mul_L2 {f : X3 → ℝ} (hf : MemLp f 2 volume) {E : Set X3}
    (hEm : MeasurableSet E) (hE_fin : (volume : Measure X3) E < ⊤) :
    ∫⁻ x in E, ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * |f y| ^ ((3 : ℝ) / 2)) ∂volume ∂volume < ⊤ := by
  have hf2_int : Integrable (fun y : X3 => |f y| ^ (2 : ℕ)) volume := by
    have h := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
    exact h.congr (ae_of_all _ fun y => (sq_abs (f y)).symm)
  have hL2_fin : ∫⁻ y : X3, ENNReal.ofReal (|f y| ^ (2 : ℕ)) ∂volume < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf2_int (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  -- Split K(x-y) into B(0, 1) and B(0, 1)^c
  let K1 : X3 → ℝ≥0∞ := fun z => if ‖z‖ < 1 then ENNReal.ofReal (KFun z) else 0
  let K2 : X3 → ℝ≥0∞ := fun z => if 1 ≤ ‖z‖ then ENNReal.ofReal (KFun z) else 0
  have hK1_meas : Measurable K1 :=
    Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
      (ENNReal.measurable_ofReal.comp KFun_measurable) measurable_const
  have hK2_meas : Measurable K2 :=
    Measurable.ite (measurableSet_le measurable_const continuous_norm.measurable)
      (ENNReal.measurable_ofReal.comp KFun_measurable) measurable_const
  have hsplit_pt : ∀ x y : X3, ENNReal.ofReal (KFun (x - y) * |f y| ^ ((3 : ℝ) / 2)) ≤
      K1 (x - y) * ENNReal.ofReal (|f y| ^ ((3 : ℝ) / 2)) +
      K2 (x - y) * ENNReal.ofReal (|f y| ^ ((3 : ℝ) / 2)) := by
    intro x y
    rw [ENNReal.ofReal_mul (KFun_nonneg _)]
    dsimp only [K1, K2]
    by_cases h : ‖x - y‖ < 1
    · have hnot : ¬ (1 ≤ ‖x - y‖) := not_le.mpr h
      simp [h, hnot]
    · have hge : 1 ≤ ‖x - y‖ := not_lt.mp h
      simp [h, hge]
  have hf32_aem : AEMeasurable (fun y : X3 => ENNReal.ofReal (|f y| ^ ((3 : ℝ) / 2))) volume :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).comp_aemeasurable
      hf.aestronglyMeasurable.norm.aemeasurable
  -- Part 1: K1 ∈ L^1(X3), use translation invariance + Tonelli + Hölder on E
  have hK1_int : ∫⁻ z : X3, K1 z ∂volume < ⊤ := by
    have hrew : (fun z : X3 => K1 z) =
        fun z => (fun s : ℝ => if s < 1 then ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * s ^ 2)) else 0) ‖z‖ := by
      funext z; dsimp only [K1]; rw [KFun_eq]
    rw [hrew, lintegral_X3_radial (f := fun s : ℝ => if s < 1 then ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * s ^ 2)) else 0)
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_const.mul (continuous_pow 2).measurable)))
        measurable_const)]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hle : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) *
          (if s < 1 then ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * s ^ 2)) else 0) ∂volume ≤
        ∫⁻ _ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (2 * Real.pi ^ 2)) ∂volume := by
      have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi 0 := fun _ h => h.1
      calc ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) *
              (if s < 1 then ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * s ^ 2)) else 0) ∂volume
          ≤ ∫⁻ s in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) 1).indicator
              (fun _ => ENNReal.ofReal (1 / (2 * Real.pi ^ 2))) s ∂volume := by
            refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun s hs => ?_)
            by_cases hs1 : s < 1
            · rw [if_pos hs1, Set.indicator_of_mem (show s ∈ Set.Ioo (0 : ℝ) 1 from ⟨hs, hs1⟩),
                  ← ENNReal.ofReal_mul (sq_nonneg s)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hs0 : (s : ℝ) ≠ 0 := hs.ne'
              field_simp [hs0, Real.pi_ne_zero]; exact le_rfl
            · rw [if_neg hs1, mul_zero]; exact zero_le
        _ = ∫⁻ _ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (2 * Real.pi ^ 2)) ∂volume := by
            rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
                Set.inter_eq_left.mpr hsub]
    refine lt_of_le_of_lt hle ?_
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  -- Part 2: K2 ∈ L^4(X3)
  have hK2_L4 : ∫⁻ z : X3, K2 z ^ (4 : ℝ) ∂volume < ⊤ := by
    have hrew : (fun z : X3 => K2 z ^ (4 : ℝ)) =
        fun z => (fun s : ℝ => if 1 ≤ s then ENNReal.ofReal ((1 / (2 * Real.pi ^ 2)) ^ 4 * s ^ (-(8 : ℝ))) else 0) ‖z‖ := by
      funext z; dsimp only [K2]; rw [KFun_eq]
      by_cases hz : 1 ≤ ‖z‖
      · rw [if_pos hz, if_pos hz, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
        congr 1
        have hz0 : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            Real.rpow_neg hz0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [hz0.ne', Real.pi_ne_zero]
      · rw [if_neg hz, if_neg hz, ENNReal.zero_rpow_of_pos (by norm_num)]
    rw [hrew, lintegral_X3_radial
      (f := fun s : ℝ => if 1 ≤ s then ENNReal.ofReal ((1 / (2 * Real.pi ^ 2)) ^ 4 * s ^ (-(8 : ℝ))) else 0)
      (Measurable.ite (measurableSet_le measurable_const measurable_id)
        (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).const_mul _)) measurable_const)]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hle' : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) *
          (if 1 ≤ s then ENNReal.ofReal ((1 / (2 * Real.pi ^ 2)) ^ 4 * s ^ (-(8 : ℝ))) else 0) ∂volume ≤
        ENNReal.ofReal ((1 / (2 * Real.pi ^ 2)) ^ 4) *
          ∫⁻ s in Set.Ioi (1 : ℝ), ENNReal.ofReal (s ^ (-(6 : ℝ))) ∂volume := by
      have hsub : Set.Ioi (1 : ℝ) ⊆ Set.Ioi 0 := fun _ (h : 1 < _) => Set.mem_Ioi.mpr (lt_trans zero_lt_one h)
      have hm6 : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ (-(6 : ℝ)))) :=
        ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
      calc ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) *
              (if 1 ≤ s then ENNReal.ofReal ((1 / (2 * Real.pi ^ 2)) ^ 4 * s ^ (-(8 : ℝ))) else 0) ∂volume
          ≤ ∫⁻ s in Set.Ioi (0 : ℝ), (Set.Ioi (1 : ℝ)).indicator
              (fun s => ENNReal.ofReal ((1 / (2 * Real.pi ^ 2)) ^ 4) * ENNReal.ofReal (s ^ (-(6 : ℝ)))) s ∂volume := by
            refine setLIntegral_mono_ae' measurableSet_Ioi ?_
            have hne1 : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by rw [ae_iff]; simp
            filter_upwards [hne1] with s hne hs
            by_cases hs1 : 1 < s
            · rw [if_pos hs1.le, Set.indicator_of_mem (show s ∈ Set.Ioi (1 : ℝ) from hs1),
                  ← ENNReal.ofReal_mul (sq_nonneg s), ← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hsp : s ^ 2 * s ^ (-(8 : ℝ)) = s ^ (-(6 : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_add hs]; congr 1; norm_num
              linear_combination (1 / (2 * Real.pi ^ 2)) ^ 4 * hsp
            · have hlt : ¬ (1 ≤ s) := fun h => hne (le_antisymm (not_lt.mp hs1) h)
              rw [if_neg hlt, mul_zero]; exact zero_le
        _ = ∫⁻ s in Set.Ioi (1 : ℝ),
              ENNReal.ofReal ((1 / (2 * Real.pi ^ 2)) ^ 4) * ENNReal.ofReal (s ^ (-(6 : ℝ))) ∂volume := by
            rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
                Set.inter_eq_left.mpr hsub]
        _ = ENNReal.ofReal ((1 / (2 * Real.pi ^ 2)) ^ 4) *
              ∫⁻ s in Set.Ioi (1 : ℝ), ENNReal.ofReal (s ^ (-(6 : ℝ))) ∂volume :=
            lintegral_const_mul _ hm6
    refine lt_of_le_of_lt hle' (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    -- ∫_1^∞ s^(-6) ds < ⊤ via comparison with 1 on (1, 2) or directly monotone convergence
    have hIoi6 : ∫⁻ s in Set.Ioi (1 : ℝ), ENNReal.ofReal (s ^ (-(6 : ℝ))) ∂volume ≤ ENNReal.ofReal (1 / 5) := by
      have hunion : (⋃ n : ℕ, Set.Ioo (1 : ℝ) ((n : ℝ) + 2)) = Set.Ioi (1 : ℝ) := by
        ext s; simp only [Set.mem_iUnion, Set.mem_Ioo, Set.mem_Ioi]
        exact ⟨fun ⟨_, h1, _⟩ => h1, fun hs => let ⟨N, hN⟩ := exists_nat_gt s; ⟨N, hs, by linarith⟩⟩
      have hmon : Monotone (fun n : ℕ => (Set.Ioo (1 : ℝ) ((n : ℝ) + 2)).indicator
          (fun s => ENNReal.ofReal (s ^ (-(6 : ℝ))))) := fun m n hmn s =>
        Set.indicator_le_indicator_of_subset
          (Set.Ioo_subset_Ioo_right (by have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; linarith)) (fun _ => zero_le) s
      have hsup : (fun s : ℝ => (Set.Ioi (1 : ℝ)).indicator (fun s => ENNReal.ofReal (s ^ (-(6 : ℝ)))) s) =
          fun s => ⨆ n : ℕ, (Set.Ioo (1 : ℝ) ((n : ℝ) + 2)).indicator
            (fun s => ENNReal.ofReal (s ^ (-(6 : ℝ)))) s := by
        funext s
        by_cases hs : s ∈ Set.Ioi (1 : ℝ)
        · rw [Set.indicator_of_mem hs]; rw [← hunion, Set.mem_iUnion] at hs
          obtain ⟨n0, hn0⟩ := hs
          exact le_antisymm (le_iSup_of_le n0 (by rw [Set.indicator_of_mem hn0]))
            (iSup_le fun n => Set.indicator_le_self _ _ s)
        · rw [Set.indicator_of_notMem hs]; symm
          exact le_antisymm (iSup_le fun n => by
            rw [Set.indicator_of_notMem (fun h : s ∈ Set.Ioo 1 ((n : ℝ) + 2) => hs h.1)]) zero_le
      have hm6 : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ (-(6 : ℝ)))) :=
        ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
      rw [← lintegral_indicator measurableSet_Ioi, hsup, lintegral_iSup (fun n => hm6.indicator measurableSet_Ioo) hmon]
      refine iSup_le fun n => ?_
      rw [lintegral_indicator measurableSet_Ioo]
      have h1n : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hcont : ContinuousOn (fun s : ℝ => s ^ (-(6 : ℝ))) (Set.Icc 1 ((n : ℝ) + 2)) :=
        continuousOn_id.rpow_const fun s hs => Or.inl (lt_of_lt_of_le zero_lt_one hs.1).ne'
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo 1 ((n : ℝ) + 2))] fun s : ℝ => s ^ (-(6 : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact Real.rpow_nonneg (lt_trans zero_lt_one hs.1).le _
      rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) hnn,
          setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le h1n]
      refine ENNReal.ofReal_le_ofReal ?_
      have hderiv : ∀ s ∈ Set.uIcc (1 : ℝ) ((n : ℝ) + 2),
          HasDerivAt (fun t : ℝ => -(t ^ (-(5 : ℝ)) / 5)) (s ^ (-(6 : ℝ))) s := by
        intro s hs
        rw [Set.uIcc_of_le h1n] at hs
        have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
        have hd := ((Real.hasDerivAt_rpow_const (p := -(5 : ℝ)) (Or.inl hs0.ne')).div_const 5).neg
        convert hd using 1; norm_num; ring
      have hcont_u : ContinuousOn (fun s : ℝ => s ^ (-(6 : ℝ))) (Set.uIcc 1 ((n : ℝ) + 2)) := by
        rwa [Set.uIcc_of_le h1n]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_u.intervalIntegrable]
      have hnn2 : 0 ≤ ((n : ℝ) + 2) ^ (-(5 : ℝ)) / 5 := by positivity
      simp only [Real.one_rpow]; linarith
    exact lt_of_le_of_lt hIoi6 ENNReal.ofReal_lt_top
  -- Bound the two double integrals
  have hpart1 : ∫⁻ x in E, ∫⁻ y : X3, K1 (x - y) * ENNReal.ofReal (|f y| ^ ((3 : ℝ) / 2)) ∂volume ∂volume < ⊤ := by
    have hshift : ∀ x : X3, ∫⁻ y : X3, K1 (x - y) * ENNReal.ofReal (|f y| ^ ((3 : ℝ) / 2)) ∂volume =
        ∫⁻ z : X3, K1 z * ENNReal.ofReal (|f (x - z)| ^ ((3 : ℝ) / 2)) ∂volume := by
      intro x
      have hmp : MeasurePreserving (fun z : X3 => x - z) volume volume :=
        (Measure.measurePreserving_neg (volume : Measure X3)).comp (Measure.measurePreserving_sub_left volume x) |> fun _ =>
          Measure.measurePreserving_sub_left volume x
      rw [← hmp.lintegral_comp_emb (Homeomorph.subLeft x).toMeasurableEquiv.measurableEmbedding]
      refine lintegral_congr fun z => by simp
    simp_rw [hshift]
    have hpair : AEMeasurable (fun p : X3 × X3 => K1 p.2 * ENNReal.ofReal (|f (p.1 - p.2)| ^ ((3 : ℝ) / 2)))
        ((volume.restrict E).prod volume) := by
      have h1 : AEMeasurable (fun p : X3 × X3 => K1 p.2) ((volume.restrict E).prod volume) :=
        (hK1_meas.comp measurable_snd).aemeasurable
      have h2 : AEMeasurable (fun p : X3 × X3 => ENNReal.ofReal (|f (p.1 - p.2)| ^ ((3 : ℝ) / 2)))
          ((volume.restrict E).prod volume) := by
        have hsub_meas : Measurable (fun p : X3 × X3 => p.1 - p.2) :=
          (continuous_fst.sub continuous_snd).measurable
        have hqmp : QuasiMeasurePreserving (fun p : X3 × X3 => p.1 - p.2)
            ((volume.restrict E).prod volume) volume := by
          refine ⟨hsub_meas.aemeasurable, ?_⟩
          refine Measure.AbsolutelyContinuous.mk fun A hAm hA0 => ?_
          rw [Measure.map_apply hsub_meas hAm]
          have hle : ((volume.restrict E).prod (volume : Measure X3)) ((fun p : X3 × X3 => p.1 - p.2) ⁻¹' A) ≤
              (volume.prod (volume : Measure X3)) ((fun p : X3 × X3 => p.1 - p.2) ⁻¹' A) :=
            Measure.prod_mono Measure.restrict_le_self le_rfl _
          refine le_antisymm (hle.trans ?_) zero_le
          rw [Measure.prod_apply (hsub_meas hAm)]
          have hzero : ∀ x : X3, volume (Prod.mk x ⁻¹' ((fun p : X3 × X3 => p.1 - p.2) ⁻¹' A)) = 0 := by
            intro x
            have hpre : Prod.mk x ⁻¹' ((fun p : X3 × X3 => p.1 - p.2) ⁻¹' A) = (fun z : X3 => x - z) ⁻¹' A := rfl
            rw [hpre, (Measure.measurePreserving_sub_left volume x).measure_preimage hAm.nullMeasurableSet, hA0]
          simp [hzero]
        exact hf32_aem.comp_quasiMeasurePreserving hqmp
      exact h1.mul h2
    rw [lintegral_lintegral_swap hpair]
    have hinner_le : ∀ z : X3, ∫⁻ x in E, K1 z * ENNReal.ofReal (|f (x - z)| ^ ((3 : ℝ) / 2)) ∂volume ≤
        K1 z * ((volume E) ^ ((1 : ℝ) / 4) * (∫⁻ y : X3, ENNReal.ofReal (|f y| ^ (2 : ℕ)) ∂volume) ^ ((3 : ℝ) / 4)) := by
      intro z
      have hmp_sub : MeasurePreserving (fun x : X3 => x - z) volume volume := by
        simpa [sub_eq_add_neg] using measurePreserving_add_right volume (-z)
      have hfz_aem : AEMeasurable (fun x : X3 => ENNReal.ofReal (|f (x - z)| ^ ((3 : ℝ) / 2))) (volume.restrict E) := by
        have hqmp : QuasiMeasurePreserving (fun x : X3 => x - z) (volume.restrict E) volume :=
          hmp_sub.quasiMeasurePreserving.mono_left Measure.restrict_le_self.absolutelyContinuous
        exact hf32_aem.comp_quasiMeasurePreserving hqmp
      rw [lintegral_const_mul'' _ hfz_aem]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hpq : Real.HolderConjugate (4 : ℝ) ((4 : ℝ) / 3) := by constructor <;> norm_num
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict E) hpq
        (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable hfz_aem
      simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ,
        show (1 : ℝ) / ((4 : ℝ) / 3) = (3 : ℝ) / 4 by norm_num] at hhold
      refine hhold.trans (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow ?_ (by norm_num)) zero_le)
      have hrew : ∀ x : X3, (ENNReal.ofReal (|f (x - z)| ^ ((3 : ℝ) / 2))) ^ ((4 : ℝ) / 3) =
          ENNReal.ofReal (|f (x - z)| ^ (2 : ℕ)) := fun x => by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by norm_num),
            ← Real.rpow_mul (abs_nonneg _), show ((3 : ℝ) / 2) * (4 / 3) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
      simp_rw [hrew]
      calc ∫⁻ x in E, ENNReal.ofReal (|f (x - z)| ^ (2 : ℕ)) ∂volume
          ≤ ∫⁻ x : X3, ENNReal.ofReal (|f (x - z)| ^ (2 : ℕ)) ∂volume := setLIntegral_le_lintegral E _
        _ = ∫⁻ y : X3, ENNReal.ofReal (|f y| ^ (2 : ℕ)) ∂volume :=
            hmp_sub.lintegral_comp_emb
              (Homeomorph.subRight z).toMeasurableEquiv.measurableEmbedding (fun y => ENNReal.ofReal (|f y| ^ (2 : ℕ)))
    have hle_tot : ∫⁻ z : X3, ∫⁻ x in E, K1 z * ENNReal.ofReal (|f (x - z)| ^ ((3 : ℝ) / 2)) ∂volume ∂volume ≤
        (∫⁻ z : X3, K1 z ∂volume) *
          ((volume E) ^ ((1 : ℝ) / 4) * (∫⁻ y : X3, ENNReal.ofReal (|f y| ^ (2 : ℕ)) ∂volume) ^ ((3 : ℝ) / 4)) := by
      calc _ ≤ ∫⁻ z : X3, K1 z *
              ((volume E) ^ ((1 : ℝ) / 4) * (∫⁻ y : X3, ENNReal.ofReal (|f y| ^ (2 : ℕ)) ∂volume) ^ ((3 : ℝ) / 4)) ∂volume :=
            lintegral_mono hinner_le
        _ = _ := lintegral_mul_const _ hK1_meas
    refine lt_of_le_of_lt hle_tot (ENNReal.mul_lt_top hK1_int ?_)
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hE_fin.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hL2_fin.ne)
  -- Part 2: K2 ∈ L^4(X3), Hölder pointwise in x
  have hpart2 : ∫⁻ x in E, ∫⁻ y : X3, K2 (x - y) * ENNReal.ofReal (|f y| ^ ((3 : ℝ) / 2)) ∂volume ∂volume < ⊤ := by
    have hpt_le : ∀ x : X3, ∫⁻ y : X3, K2 (x - y) * ENNReal.ofReal (|f y| ^ ((3 : ℝ) / 2)) ∂volume ≤
        (∫⁻ z : X3, K2 z ^ (4 : ℝ) ∂volume) ^ ((1 : ℝ) / 4) *
        (∫⁻ y : X3, ENNReal.ofReal (|f y| ^ (2 : ℕ)) ∂volume) ^ ((3 : ℝ) / 4) := by
      intro x
      have hpq : Real.HolderConjugate (4 : ℝ) ((4 : ℝ) / 3) := by constructor <;> norm_num
      have hmK2 : Measurable (fun y : X3 => K2 (x - y)) := hK2_meas.comp (measurable_const.sub measurable_id)
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hmK2.aemeasurable hf32_aem
      simp only [Pi.mul_apply, show (1 : ℝ) / ((4 : ℝ) / 3) = (3 : ℝ) / 4 by norm_num] at hhold
      have h1 : ∫⁻ y : X3, K2 (x - y) ^ (4 : ℝ) ∂volume = ∫⁻ z : X3, K2 z ^ (4 : ℝ) ∂volume :=
        (Measure.measurePreserving_sub_left volume x).lintegral_comp_emb
          (Homeomorph.subLeft x).toMeasurableEquiv.measurableEmbedding (fun z => K2 z ^ (4 : ℝ))
      have h2 : ∫⁻ y : X3, (ENNReal.ofReal (|f y| ^ ((3 : ℝ) / 2))) ^ ((4 : ℝ) / 3) ∂volume =
          ∫⁻ y : X3, ENNReal.ofReal (|f y| ^ (2 : ℕ)) ∂volume := by
        refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by norm_num),
            ← Real.rpow_mul (abs_nonneg _), show ((3 : ℝ) / 2) * (4 / 3) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
      rw [h1, h2] at hhold
      exact hhold
    calc ∫⁻ x in E, ∫⁻ y : X3, K2 (x - y) * ENNReal.ofReal (|f y| ^ ((3 : ℝ) / 2)) ∂volume ∂volume
        ≤ ∫⁻ _ in E, ((∫⁻ z : X3, K2 z ^ (4 : ℝ) ∂volume) ^ ((1 : ℝ) / 4) *
            (∫⁻ y : X3, ENNReal.ofReal (|f y| ^ (2 : ℕ)) ∂volume) ^ ((3 : ℝ) / 4)) ∂volume :=
          setLIntegral_mono_ae' hEm (ae_of_all _ fun x _ => hpt_le x)
      _ = ((∫⁻ z : X3, K2 z ^ (4 : ℝ) ∂volume) ^ ((1 : ℝ) / 4) *
            (∫⁻ y : X3, ENNReal.ofReal (|f y| ^ (2 : ℕ)) ∂volume) ^ ((3 : ℝ) / 4)) * volume E := by
          rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top
            (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hK2_L4.ne)
            (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hL2_fin.ne)) hE_fin
  calc ∫⁻ x in E, ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * |f y| ^ ((3 : ℝ) / 2)) ∂volume ∂volume
      ≤ ∫⁻ x in E, (∫⁻ y : X3, K1 (x - y) * ENNReal.ofReal (|f y| ^ ((3 : ℝ) / 2)) ∂volume +
          ∫⁻ y : X3, K2 (x - y) * ENNReal.ofReal (|f y| ^ ((3 : ℝ) / 2)) ∂volume) ∂volume := by
        refine setLIntegral_mono_ae' hEm (ae_of_all _ fun x _ => ?_)
        calc ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * |f y| ^ ((3 : ℝ) / 2)) ∂volume
            ≤ ∫⁻ y : X3, (K1 (x - y) * ENNReal.ofReal (|f y| ^ ((3 : ℝ) / 2)) +
                K2 (x - y) * ENNReal.ofReal (|f y| ^ ((3 : ℝ) / 2))) ∂volume :=
              lintegral_mono (hsplit_pt x)
          _ = _ := lintegral_add_left'
                ((hK1_meas.comp (measurable_const.sub measurable_id)).aemeasurable.mul hf32_aem) _
    _ = (∫⁻ x in E, ∫⁻ y : X3, K1 (x - y) * ENNReal.ofReal (|f y| ^ ((3 : ℝ) / 2)) ∂volume ∂volume) +
        (∫⁻ x in E, ∫⁻ y : X3, K2 (x - y) * ENNReal.ofReal (|f y| ^ ((3 : ℝ) / 2)) ∂volume ∂volume) := by
        refine lintegral_add_left' ?_ _
        have hpair1 : AEMeasurable (fun p : X3 × X3 => K1 (p.1 - p.2) * ENNReal.ofReal (|f p.2| ^ ((3 : ℝ) / 2)))
            ((volume.restrict E).prod volume) :=
          ((hK1_meas.comp (continuous_fst.sub continuous_snd).measurable).aemeasurable).mul
            (hf32_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
        exact hpair1.lintegral_prod_right'
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hpart1, hpart2⟩

-- Strict positivity a.e. for ANY ground state u (via bump perturbation + scale_admissible)
set_option maxHeartbeats 800000 in
lemma ground_pos_ae {u : X3 → ℝ} (hu : groundFun u) : ∀ᵐ x ∂volume, 0 < u x := by
  by_contra hnot
  have hzero_pos : 0 < (volume : Measure X3) {x : X3 | u x = 0} := by
    have hsub : {x : X3 | ¬ (0 < u x)} \ {x : X3 | ¬ (0 ≤ u x)} ⊆ {x : X3 | u x = 0} := by
      intro x ⟨h1, h2⟩
      simp only [Set.mem_setOf_eq, not_lt, not_not] at h1 h2
      exact le_antisymm h1 h2
    have hpos1 : 0 < (volume : Measure X3) {x : X3 | ¬ (0 < u x)} := by
      rw [ae_iff] at hnot; exact pos_iff_ne_zero.mpr hnot
    have h0 : (volume : Measure X3) {x : X3 | ¬ (0 ≤ u x)} = 0 := ae_iff.mp hu.2.1
    have hle : (volume : Measure X3) {x : X3 | ¬ (0 < u x)} ≤
        (volume : Measure X3) {x : X3 | u x = 0} + (volume : Measure X3) {x : X3 | ¬ (0 ≤ u x)} := by
      calc (volume : Measure X3) {x : X3 | ¬ (0 < u x)}
          ≤ (volume : Measure X3) ({x : X3 | u x = 0} ∪ {x : X3 | ¬ (0 ≤ u x)}) :=
            measure_mono fun x hx => by
              by_cases hnn : 0 ≤ u x
              · exact Or.inl (hsub ⟨hx, not_not.mpr hnn⟩)
              · exact Or.inr hnn
        _ ≤ _ := measure_union_le _ _
    rw [h0, add_zero] at hle
    exact lt_of_lt_of_le hpos1 hle
  -- Extract a measurable finite-measure subset E ⊆ {u = 0} with 0 < volume E < ⊤
  obtain ⟨u', hu'_sm, hu'_ae⟩ := hu.1.1.aestronglyMeasurable
  have hu'_meas : Measurable u' := hu'_sm.measurable
  have hZ'_pos : 0 < (volume : Measure X3) {x : X3 | u' x = 0} := by
    have hdiff : (volume : Measure X3) ({x : X3 | u x = 0} \ {x : X3 | u' x = 0}) = 0 :=
      measure_mono_null (fun x ⟨h1, h2⟩ => show ¬ (u x = u' x) from fun hEq => h2 (hEq.symm.trans h1)) (ae_iff.mp hu'_ae)
    have hle : (volume : Measure X3) {x : X3 | u x = 0} ≤
        (volume : Measure X3) {x : X3 | u' x = 0} + (volume : Measure X3) ({x : X3 | u x = 0} \ {x : X3 | u' x = 0}) := by
      calc _ ≤ (volume : Measure X3) ({x : X3 | u' x = 0} ∪ ({x : X3 | u x = 0} \ {x : X3 | u' x = 0})) :=
            measure_mono fun x hx => by by_cases h : u' x = 0; exact Or.inl h; exact Or.inr ⟨hx, h⟩
        _ ≤ _ := measure_union_le _ _
    rw [hdiff, add_zero] at hle
    exact lt_of_lt_of_le hzero_pos hle
  have hex_R : ∃ R : ℕ, 0 < (volume : Measure X3) ({x : X3 | u' x = 0} ∩ Metric.ball (0 : X3) (R : ℝ)) := by
    by_contra hall; push Not at hall
    have hunion : {x : X3 | u' x = 0} = ⋃ R : ℕ, ({x : X3 | u' x = 0} ∩ Metric.ball (0 : X3) (R : ℝ)) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right]
      exact ⟨fun hx => let ⟨R, hR⟩ := exists_nat_gt ‖x‖; ⟨R, hx, hR⟩, fun ⟨_, hx, _⟩ => hx⟩
    have h0 : (volume : Measure X3) {x : X3 | u' x = 0} = 0 := by
      rw [hunion]
      exact measure_iUnion_null fun R => le_antisymm (hall R) zero_le
    exact hZ'_pos.ne' h0
  obtain ⟨R, hR_pos⟩ := hex_R
  let E : Set X3 := {x : X3 | u' x = 0} ∩ Metric.ball (0 : X3) (R : ℝ)
  have hEm : MeasurableSet E := (hu'_meas (measurableSet_singleton 0)).inter Metric.isOpen_ball.measurableSet
  have hE_fin : (volume : Measure X3) E < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_ball_lt_top
  have hE_pos : 0 < (volume : Measure X3) E := hR_pos
  have hE_real_pos : 0 < (volume E).toReal := ENNReal.toReal_pos hE_pos.ne' hE_fin.ne
  -- Compute ∫_E potentialFun u x dx > 0 and < ∞
  have hfin_uE := lintegral_K_mul_L2 hu.1.1 hEm hE_fin
  have hV_fin_ae : ∀ᵐ x ∂(volume.restrict E),
      ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) ∂volume < ⊤ := by
    have hpair : AEMeasurable (fun p : X3 × X3 => ENNReal.ofReal (KFun (p.1 - p.2) * |u p.2| ^ ((3 : ℝ) / 2)))
        ((volume.restrict E).prod volume) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((KFun_measurable.comp (continuous_fst.sub continuous_snd).measurable).aemeasurable.mul
          ((hu.1.1.aestronglyMeasurable.norm.aemeasurable.pow_const _).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd))
    exact ae_lt_top' hpair.lintegral_prod_right' hfin_uE.ne
  have hV_int_E : IntegrableOn (potentialFun u) E volume := by
    have hpair : AEMeasurable (fun p : X3 × X3 => ENNReal.ofReal (KFun (p.1 - p.2) * |u p.2| ^ ((3 : ℝ) / 2)))
        ((volume.restrict E).prod volume) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((KFun_measurable.comp (continuous_fst.sub continuous_snd).measurable).aemeasurable.mul
          ((hu.1.1.aestronglyMeasurable.norm.aemeasurable.pow_const _).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd))
    have hV_ae_eq : ∀ᵐ x ∂(volume.restrict E),
        ENNReal.ofReal (potentialFun u x) = ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) ∂volume := by
      filter_upwards [hV_fin_ae] with x hx
      have hm_y : AEStronglyMeasurable (fun y : X3 => KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) volume :=
        (KFun_measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
          (hu.1.1.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable
      have hnn_y : ∀ y : X3, 0 ≤ KFun (x - y) * |u y| ^ ((3 : ℝ) / 2) :=
        fun y => mul_nonneg (KFun_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
      have hint_y : Integrable (fun y : X3 => KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) volume := by
        refine ⟨hm_y, ?_⟩; unfold HasFiniteIntegral
        have heq : (fun y : X3 => ‖KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)‖ₑ) =
            fun y => ENNReal.ofReal (KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) :=
          funext fun y => Real.eNorm_eq_ofReal (hnn_y y)
        rwa [heq]
      exact ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ hnn_y)
    have hV_aem : AEMeasurable (potentialFun u) (volume.restrict E) := by
      have hto : ∀ᵐ x ∂(volume.restrict E),
          potentialFun u x = (∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) ∂volume).toReal := by
        filter_upwards [hV_ae_eq] with x hx
        have hVnn : 0 ≤ potentialFun u x :=
          integral_nonneg fun y => mul_nonneg (KFun_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
        rw [← hx, ENNReal.toReal_ofReal hVnn]
      exact (hpair.lintegral_prod_right'.ennreal_toReal).congr (hto.mono fun _ h => h.symm)
    refine ⟨hV_aem.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have heq : (fun x : X3 => ‖potentialFun u x‖ₑ) =ᵐ[volume.restrict E]
        fun x => ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) ∂volume := by
      filter_upwards [hV_ae_eq] with x hx
      have hVnn : 0 ≤ potentialFun u x :=
        integral_nonneg fun y => mul_nonneg (KFun_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
      rw [Real.eNorm_eq_ofReal hVnn, hx]
    rwa [lintegral_congr_ae heq]
  -- Strictly positive ∫_E V > 0
  let IV : ℝ := ∫ x in E, potentialFun u x
  have hIV_pos : 0 < IV := by
    have hof_IV : ENNReal.ofReal IV =
        ∫⁻ x in E, ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) ∂volume ∂volume := by
      rw [ofReal_integral_eq_lintegral_ofReal hV_int_E
          (ae_of_all _ fun x => integral_nonneg fun y => mul_nonneg (KFun_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
      refine lintegral_congr_ae ?_
      filter_upwards [hV_fin_ae] with x hx
      have hm_y : AEStronglyMeasurable (fun y : X3 => KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) volume :=
        (KFun_measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
          (hu.1.1.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable
      have hnn_y : ∀ y : X3, 0 ≤ KFun (x - y) * |u y| ^ ((3 : ℝ) / 2) :=
        fun y => mul_nonneg (KFun_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
      have hint_y : Integrable (fun y : X3 => KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) volume := by
        refine ⟨hm_y, ?_⟩; unfold HasFiniteIntegral
        have heq : (fun y : X3 => ‖KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)‖ₑ) =
            fun y => ENNReal.ofReal (KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) :=
          funext fun y => Real.eNorm_eq_ofReal (hnn_y y)
        rwa [heq]
      exact ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ hnn_y)
    by_contra hle; push Not at hle
    have h0 : ENNReal.ofReal IV = 0 := ENNReal.ofReal_eq_zero.mpr hle
    rw [h0] at hof_IV
    have hae0 := (lintegral_eq_zero_iff' ?_).mp hof_IV.symm
    · have hex : ∃ x ∈ E, ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) ∂volume = 0 := by
        by_contra hnone; push Not at hnone
        have hsub : E ⊆ {x : X3 | ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) ∂volume ≠ 0} :=
          fun x hx => hnone x hx
        have hE0 : (volume.restrict E) E = 0 := measure_mono_null hsub (ae_iff.mp hae0)
        rw [Measure.restrict_apply_self] at hE0
        exact hE_pos.ne' hE0
      obtain ⟨x0, _, hx0⟩ := hex
      have hae_y : ∀ᵐ y ∂volume, ENNReal.ofReal (KFun (x0 - y) * |u y| ^ ((3 : ℝ) / 2)) = 0 :=
        (lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.comp_aemeasurable
          ((KFun_measurable.comp (measurable_const.sub measurable_id)).aemeasurable.mul
            (hu.1.1.aestronglyMeasurable.norm.aemeasurable.pow_const _)))).mp hx0
      apply hu.1.2.2.1
      have hne_x0 : ∀ᵐ y ∂volume, y ≠ x0 := by rw [ae_iff]; simp
      filter_upwards [hae_y, hne_x0] with y hy hne
      have hprod0 : KFun (x0 - y) * |u y| ^ ((3 : ℝ) / 2) ≤ 0 := ENNReal.ofReal_eq_zero.mp hy
      have hK_pos : 0 < KFun (x0 - y) := by
        rw [KFun_eq]; have : 0 < ‖x0 - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm); positivity
      have hu32_0 : |u y| ^ ((3 : ℝ) / 2) = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hprod0 hK_pos) (Real.rpow_nonneg (abs_nonneg _) _)
      have habs0 : |u y| = 0 := by
        by_contra hne0
        have := Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne0)) ((3 : ℝ) / 2)
        linarith
      exact abs_eq_zero.mp habs0
    · have hpair : AEMeasurable (fun p : X3 × X3 => ENNReal.ofReal (KFun (p.1 - p.2) * |u p.2| ^ ((3 : ℝ) / 2)))
          ((volume.restrict E).prod volume) :=
        ENNReal.measurable_ofReal.comp_aemeasurable
          ((KFun_measurable.comp (continuous_fst.sub continuous_snd).measurable).aemeasurable.mul
            ((hu.1.1.aestronglyMeasurable.norm.aemeasurable.pow_const _).comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd))
      exact hpair.lintegral_prod_right'
  -- Also 1_E ∈ L^2 ∩ L^4 and finite self-energy
  have h1E_L2 : MemLp (E.indicator (fun _ : X3 => (1 : ℝ))) 2 volume := by
    rw [memLp_two_iff_integrable_sq ((aestronglyMeasurable_const).indicator hEm)]
    have hsq : (fun x : X3 => (E.indicator (fun _ : X3 => (1 : ℝ)) x) ^ 2) = E.indicator (fun _ => (1 : ℝ)) := by
      funext x; by_cases hx : x ∈ E <;> simp [Set.indicator, hx]
    rw [hsq]
    exact (integrableOn_const (hs := hE_fin.ne)).integrable_indicator hEm
  have h1E_L4 : MemLp (E.indicator (fun _ : X3 => (1 : ℝ))) (ENNReal.ofReal 4) volume := by
    have h4eq : ENNReal.ofReal 4 = 4 := by norm_num
    rw [h4eq, memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        ((aestronglyMeasurable_const).indicator hEm)]
    simp only [ENNReal.toReal_ofNat]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    have heq : (fun x : X3 => ‖E.indicator (fun _ : X3 => (1 : ℝ)) x‖ₑ ^ (4 : ℝ)) =
        E.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext x; by_cases hx : x ∈ E <;> simp [Set.indicator, hx]
    rw [heq, lintegral_indicator hEm, setLIntegral_one]
    exact hE_fin.ne
  have hfin_EE := lintegral_K_mul_L2 h1E_L2 hEm hE_fin
  -- Bump perturbation u_ε = u + ε * 1_E for small ε ∈ (0, 1]
  obtain ⟨_, _, hDu_eq, hCu_eq, hEu_pos, _⟩ := ground_nehari_bounds hu
  have hCu_pos : 0 < CFun u := by linarith
  have hDu_pos : 0 < DFun u := by linarith
  let a : ℝ := 2 * IV / DFun u
  let b : ℝ := (volume E).toReal / CFun u
  have ha_pos : 0 < a := div_pos (by linarith) hDu_pos
  have hb_pos : 0 < b := div_pos hE_real_pos hCu_pos
  let c0 : ℝ := (1 + b) ^ 4 - 1
  have hc0_pos : 0 < c0 := by
    dsimp only [c0]
    have : 1 < (1 + b) ^ 4 := one_lt_pow₀ (by linarith) (by norm_num)
    linarith
  let ε : ℝ := min 1 ((a / (c0 + 1)) ^ 2)
  have hε_pos : 0 < ε := lt_min zero_lt_one (sq_pos_of_pos (div_pos ha_pos (by linarith)))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  let uε : X3 → ℝ := fun x => u x + ε * E.indicator (fun _ => (1 : ℝ)) x
  have huε_2 : MemLp uε 2 volume := hu.1.1.add (h1E_L2.const_mul ε)
  have huε_4 : MemLp uε (ENNReal.ofReal 4) volume := hu.1.2.1.add (h1E_L4.const_mul ε)
  have huε_ne : ¬ (uε =ᵐ[volume] (fun _ => 0)) := by
    intro h0
    apply hu.1.2.2.1
    filter_upwards [h0, hu.2.1] with x hx hnn
    have h1_nn : 0 ≤ ε * E.indicator (fun _ => (1 : ℝ)) x := by
      by_cases hxE : x ∈ E <;> simp [Set.indicator, hxE, hε_pos.le]
    dsimp only [uε] at hx; linarith
  -- Disjoint support a.e.: u = 0 a.e. on E
  have hu_zero_on_E : ∀ᵐ x ∂volume, x ∈ E → u x = 0 := by
    filter_upwards [hu'_ae] with x hx hxE
    rw [hx]; exact hxE.1
  -- Compute CFun uε ≤ CFun u * (1 + b * ε^2)
  have hCuε_le : CFun uε ≤ CFun u * (1 + b * ε ^ 2) := by
    have hA_ae : (fun x : X3 => |uε x| ^ (2 : ℕ)) =ᵐ[volume]
        fun x => |u x| ^ (2 : ℕ) + ε ^ 2 * E.indicator (fun _ => (1 : ℝ)) x := by
      filter_upwards [hu_zero_on_E] with x hx
      dsimp only [uε]
      by_cases hxE : x ∈ E
      · rw [hx hxE, Set.indicator_of_mem hxE]; simp [abs_of_pos hε_pos]
      · rw [Set.indicator_of_notMem hxE]; simp
    have hB_ae : (fun x : X3 => |uε x| ^ (4 : ℝ)) =ᵐ[volume]
        fun x => |u x| ^ (4 : ℝ) + ε ^ 4 * E.indicator (fun _ => (1 : ℝ)) x := by
      filter_upwards [hu_zero_on_E] with x hx
      dsimp only [uε]
      by_cases hxE : x ∈ E
      · rw [hx hxE, Set.indicator_of_mem hxE, zero_add, mul_one, abs_of_pos hε_pos,
            show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        simp
      · rw [Set.indicator_of_notMem hxE]; simp
    have hA_int : Integrable (fun x : X3 => |u x| ^ (2 : ℕ)) volume :=
      ((memLp_two_iff_integrable_sq hu.1.1.aestronglyMeasurable).mp hu.1.1).congr (ae_of_all _ fun x => (sq_abs _).symm)
    have hB_int : Integrable (fun x : X3 => |u x| ^ (4 : ℝ)) volume := by
      have h4 := hu.1.2.1; rw [show ENNReal.ofReal 4 = 4 by norm_num] at h4
      simpa [Real.norm_eq_abs] using h4.integrable_norm_rpow (by norm_num) (by norm_num)
    have h1_int : Integrable (E.indicator (fun _ : X3 => (1 : ℝ))) volume :=
      (integrableOn_const (hs := hE_fin.ne)).integrable_indicator hEm
    have h1_val : ∫ x : X3, E.indicator (fun _ : X3 => (1 : ℝ)) x = (volume E).toReal := by
      rw [integral_indicator hEm, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have hCuε_eq : CFun uε = CFun u + (ε ^ 2 / 2 + ε ^ 4 / 4) * (volume E).toReal := by
      unfold CFun
      rw [integral_congr_ae hA_ae, integral_congr_ae hB_ae,
          integral_add hA_int (h1_int.const_mul _), integral_add hB_int (h1_int.const_mul _),
          integral_const_mul, integral_const_mul, h1_val]
      ring
    rw [hCuε_eq]
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    have hε4 : ε ^ 4 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
    have hmul : CFun u * (1 + b * ε ^ 2) = CFun u + ε ^ 2 * (volume E).toReal := by
      dsimp only [b]; field_simp [hCu_pos.ne']
    rw [hmul]; nlinarith [hE_real_pos]
  -- Compute DFun uε ≥ DFun u * (1 + a * ε^(3/2))
  have hDuε_ge : DFun u * (1 + a * ε ^ ((3 : ℝ) / 2)) ≤ DFun uε := by
    have huε32_ae : (fun x : X3 => |uε x| ^ ((3 : ℝ) / 2)) =ᵐ[volume]
        fun x => |u x| ^ ((3 : ℝ) / 2) + ε ^ ((3 : ℝ) / 2) * E.indicator (fun _ => (1 : ℝ)) x := by
      filter_upwards [hu_zero_on_E] with x hx
      dsimp only [uε]
      by_cases hxE : x ∈ E
      · rw [hx hxE, Set.indicator_of_mem hxE]; simp [abs_of_pos hε_pos]
      · rw [Set.indicator_of_notMem hxE]; simp
    -- Pointwise potential of uε: potentialFun uε x = potentialFun u x + ε^(3/2) * ∫_E K(x - y) dy
    let VE : X3 → ℝ := fun x => ∫ y : X3, KFun (x - y) * E.indicator (fun _ => (1 : ℝ)) y
    have hVE_nn : ∀ x : X3, 0 ≤ VE x := fun x =>
      integral_nonneg fun y => mul_nonneg (KFun_nonneg _) (by by_cases hy : y ∈ E <;> simp [Set.indicator, hy])
    -- Direct clean proof without VE_fin_ae on all of X3!
    have hDuε_of : ENNReal.ofReal (DFun u + 2 * ε ^ ((3 : ℝ) / 2) * IV) ≤ ENNReal.ofReal (DFun uε) := by
      -- First prove D(uε) integrand is integrable and compute via lintegral!
      have hV_add_ae : ∀ᵐ x ∂volume,
          (∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) ∂volume < ⊤ ∧
           ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * E.indicator (fun _ => (1 : ℝ)) y) ∂volume < ⊤) →
          potentialFun uε x = potentialFun u x + ε ^ ((3 : ℝ) / 2) * VE x := by
        refine ae_of_all _ fun x ⟨h1, h2⟩ => ?_
        unfold potentialFun VE
        have hcongr : (fun y : X3 => KFun (x - y) * |uε y| ^ ((3 : ℝ) / 2)) =ᵐ[volume]
            fun y => KFun (x - y) * |u y| ^ ((3 : ℝ) / 2) +
              ε ^ ((3 : ℝ) / 2) * (KFun (x - y) * E.indicator (fun _ => (1 : ℝ)) y) := by
          filter_upwards [huε32_ae] with y hy; rw [hy]; ring
        have hint1 : Integrable (fun y : X3 => KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) volume := by
          refine ⟨(KFun_measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
            (hu.1.1.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable, ?_⟩
          unfold HasFiniteIntegral
          rwa [show (fun y : X3 => ‖KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)‖ₑ) =
            fun y => ENNReal.ofReal (KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) from
            funext fun y => Real.eNorm_eq_ofReal (mul_nonneg (KFun_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
        have hint2 : Integrable (fun y : X3 => KFun (x - y) * E.indicator (fun _ => (1 : ℝ)) y) volume := by
          refine ⟨(KFun_measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
            (aestronglyMeasurable_const.indicator hEm), ?_⟩
          unfold HasFiniteIntegral
          rwa [show (fun y : X3 => ‖KFun (x - y) * E.indicator (fun _ => (1 : ℝ)) y‖ₑ) =
            fun y => ENNReal.ofReal (KFun (x - y) * E.indicator (fun _ => (1 : ℝ)) y) from
            funext fun y => Real.eNorm_eq_ofReal (mul_nonneg (KFun_nonneg _) (by by_cases hy : y ∈ E <;> simp [Set.indicator, hy]))]
        rw [integral_congr_ae hcongr, integral_add hint1 (hint2.const_mul _), integral_const_mul]
      -- Note: for EVERY x ∈ X3, y ↦ KFun (x - y) * 1_E(y) is integrable (since K ∈ L^1(B(0,1)) and bounded outside)!
      have hVE_fin_all : ∀ x : X3,
          ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * E.indicator (fun _ => (1 : ℝ)) y) ∂volume < ⊤ := by
        intro x
        have hK1_le : ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * E.indicator (fun _ => (1 : ℝ)) y) ∂volume ≤
            ∫⁻ z in Metric.ball (0 : X3) 1, ENNReal.ofReal (KFun z) ∂volume +
            ENNReal.ofReal (1 / (2 * Real.pi ^ 2)) * volume E := by
          have hball_eq : ∫⁻ z in Metric.ball (0 : X3) 1, ENNReal.ofReal (KFun z) ∂volume =
              ∫⁻ y in Metric.ball x 1, ENNReal.ofReal (KFun (x - y)) ∂volume := by
            have hmp := Measure.measurePreserving_sub_left (volume : Measure X3) x
            rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
                ← lintegral_indicator Metric.isOpen_ball.measurableSet,
                ← hmp.lintegral_comp_emb (Homeomorph.subLeft x).toMeasurableEquiv.measurableEmbedding]
            refine lintegral_congr fun y => ?_
            have hmem : x - y ∈ Metric.ball (0 : X3) 1 ↔ y ∈ Metric.ball x 1 := by
              simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
            by_cases hy : y ∈ Metric.ball x 1
            · rw [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy]
            · rw [Set.indicator_of_notMem (fun h => hy (hmem.mp h)), Set.indicator_of_notMem hy]
          have hmB : Measurable (fun y : X3 => (Metric.ball x 1).indicator (fun y => ENNReal.ofReal (KFun (x - y))) y) :=
            (ENNReal.measurable_ofReal.comp (KFun_measurable.comp (measurable_const.sub measurable_id))).indicator
              Metric.isOpen_ball.measurableSet
          rw [hball_eq, ← setLIntegral_const, ← lintegral_indicator Metric.isOpen_ball.measurableSet,
              ← lintegral_indicator hEm, ← lintegral_add_left hmB]
          refine lintegral_mono fun y => ?_
          by_cases hyE : y ∈ E
          · rw [Set.indicator_of_mem hyE, mul_one, Set.indicator_of_mem hyE]
            by_cases hyB : y ∈ Metric.ball x 1
            · rw [Set.indicator_of_mem hyB]; exact le_self_add
            · rw [Set.indicator_of_notMem hyB, zero_add]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [KFun_eq]
              have hge : 1 ≤ ‖x - y‖ := by
                simp only [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hyB; exact hyB
              have hsq : 1 ≤ ‖x - y‖ ^ 2 := by nlinarith
              have h1 : 2 * Real.pi ^ 2 ≤ 2 * Real.pi ^ 2 * ‖x - y‖ ^ 2 := by nlinarith [sq_pos_of_pos Real.pi_pos]
              exact one_div_le_one_div_of_le (by positivity) h1
          · rw [Set.indicator_of_notMem hyE, mul_zero, ENNReal.ofReal_zero]; exact zero_le
        have hball_fin : ∫⁻ z in Metric.ball (0 : X3) 1, ENNReal.ofReal (KFun z) ∂volume < ⊤ := by
          rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
          have hrew : (fun z : X3 => (Metric.ball (0 : X3) 1).indicator (fun z => ENNReal.ofReal (KFun z)) z) =
              fun z => (fun s : ℝ => if s < 1 then ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * s ^ 2)) else 0) ‖z‖ := by
            funext z; dsimp only; by_cases hz : ‖z‖ < 1
            · rw [Set.indicator_of_mem (by simpa [Metric.mem_ball] using hz), if_pos hz, KFun_eq]
            · rw [Set.indicator_of_notMem (by simpa [Metric.mem_ball] using hz), if_neg hz]
          rw [hrew, lintegral_X3_radial
            (f := fun s : ℝ => if s < 1 then ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * s ^ 2)) else 0)
            (Measurable.ite (measurableSet_lt measurable_id measurable_const)
              (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_const.mul (continuous_pow 2).measurable)))
              measurable_const)]
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          have hle : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) *
                (if s < 1 then ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * s ^ 2)) else 0) ∂volume ≤
              ∫⁻ _ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (2 * Real.pi ^ 2)) ∂volume := by
            have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi 0 := fun _ h => h.1
            calc ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) *
                    (if s < 1 then ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * s ^ 2)) else 0) ∂volume
                ≤ ∫⁻ s in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) 1).indicator
                    (fun _ => ENNReal.ofReal (1 / (2 * Real.pi ^ 2))) s ∂volume := by
                  refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun s hs => ?_)
                  by_cases hs1 : s < 1
                  · rw [if_pos hs1, Set.indicator_of_mem (show s ∈ Set.Ioo (0 : ℝ) 1 from ⟨hs, hs1⟩),
                        ← ENNReal.ofReal_mul (sq_nonneg s)]
                    refine ENNReal.ofReal_le_ofReal ?_
                    have hs0 : (s : ℝ) ≠ 0 := hs.ne'
                    field_simp [hs0, Real.pi_ne_zero]; exact le_rfl
                  · rw [if_neg hs1, mul_zero]; exact zero_le
              _ = ∫⁻ _ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (2 * Real.pi ^ 2)) ∂volume := by
                  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
                      Set.inter_eq_left.mpr hsub]
          refine lt_of_le_of_lt hle ?_
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
        exact lt_of_le_of_lt hK1_le (ENNReal.add_lt_top.mpr ⟨hball_fin, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE_fin⟩)
      -- Also for a.e. x with u x > 0, ∫⁻ y, K(x-y) |u y|^(3/2) < ⊤ (since DFun u < ⊤ and EL holds a.e.!)
      have hVu_fin_pos_ae : ∀ᵐ x ∂volume, u x ≠ 0 →
          ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) ∂volume < ⊤ := by
        -- From hu.1.1 (u ∈ L^2), K * |u|^(3/2) is finite a.e. on EVERY ball B(0, N) by lintegral_K_mul_L2!
        have hball_ae : ∀ N : ℕ, ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : X3) (N : ℝ))),
            ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) ∂volume < ⊤ := by
          intro N
          have hfin := lintegral_K_mul_L2 hu.1.1 (E := Metric.ball (0 : X3) (N : ℝ))
            Metric.isOpen_ball.measurableSet measure_ball_lt_top
          have hpair : AEMeasurable (fun p : X3 × X3 => ENNReal.ofReal (KFun (p.1 - p.2) * |u p.2| ^ ((3 : ℝ) / 2)))
              ((volume.restrict (Metric.ball (0 : X3) (N : ℝ))).prod volume) :=
            ENNReal.measurable_ofReal.comp_aemeasurable
              ((KFun_measurable.comp (continuous_fst.sub continuous_snd).measurable).aemeasurable.mul
                ((hu.1.1.aestronglyMeasurable.norm.aemeasurable.pow_const _).comp_quasiMeasurePreserving
                  Measure.quasiMeasurePreserving_snd))
          exact ae_lt_top' hpair.lintegral_prod_right' hfin.ne
        have hall_ae : ∀ᵐ x ∂volume, ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) ∂volume < ⊤ := by
          rw [ae_iff]
          have hunion : {x : X3 | ¬ (∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) ∂volume < ⊤)} =
              ⋃ N : ℕ, ({x : X3 | ¬ (∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) ∂volume < ⊤)} ∩
                Metric.ball (0 : X3) (N : ℝ)) := by
            ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right]
            exact ⟨fun hx => let ⟨N, hN⟩ := exists_nat_gt ‖x‖; ⟨N, hx, hN⟩, fun ⟨_, hx, _⟩ => hx⟩
          rw [hunion]
          refine measure_iUnion_null fun N => ?_
          have hN := ae_iff.mp (hball_ae N)
          rwa [Measure.restrict_apply' Metric.isOpen_ball.measurableSet] at hN
        filter_upwards [hall_ae] with x hx _; exact hx
      -- Now expand potentialFun uε x * |uε x|^(3/2) a.e.!
      have hVu_fin_all_ae : ∀ᵐ x ∂volume,
          ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) ∂volume < ⊤ := by
        have hball_ae : ∀ N : ℕ, ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : X3) (N : ℝ))),
            ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) ∂volume < ⊤ := by
          intro N
          have hfin := lintegral_K_mul_L2 hu.1.1 (E := Metric.ball (0 : X3) (N : ℝ))
            Metric.isOpen_ball.measurableSet measure_ball_lt_top
          have hpair : AEMeasurable (fun p : X3 × X3 => ENNReal.ofReal (KFun (p.1 - p.2) * |u p.2| ^ ((3 : ℝ) / 2)))
              ((volume.restrict (Metric.ball (0 : X3) (N : ℝ))).prod volume) :=
            ENNReal.measurable_ofReal.comp_aemeasurable
              ((KFun_measurable.comp (continuous_fst.sub continuous_snd).measurable).aemeasurable.mul
                ((hu.1.1.aestronglyMeasurable.norm.aemeasurable.pow_const _).comp_quasiMeasurePreserving
                  Measure.quasiMeasurePreserving_snd))
          exact ae_lt_top' hpair.lintegral_prod_right' hfin.ne
        rw [ae_iff]
        have hunion : {x : X3 | ¬ (∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) ∂volume < ⊤)} =
            ⋃ N : ℕ, ({x : X3 | ¬ (∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)) ∂volume < ⊤)} ∩
              Metric.ball (0 : X3) (N : ℝ)) := by
          ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right]
          exact ⟨fun hx => let ⟨N, hN⟩ := exists_nat_gt ‖x‖; ⟨N, hx, hN⟩, fun ⟨_, hx, _⟩ => hx⟩
        rw [hunion]
        refine measure_iUnion_null fun N => ?_
        have hN := ae_iff.mp (hball_ae N)
        rwa [Measure.restrict_apply' Metric.isOpen_ball.measurableSet] at hN
      have hexp_ae : (fun x : X3 => potentialFun uε x * |uε x| ^ ((3 : ℝ) / 2)) =ᵐ[volume]
          fun x => potentialFun u x * |u x| ^ ((3 : ℝ) / 2) +
            ε ^ ((3 : ℝ) / 2) * (potentialFun u x * E.indicator (fun _ => (1 : ℝ)) x) +
            ε ^ ((3 : ℝ) / 2) * (VE x * |u x| ^ ((3 : ℝ) / 2)) +
            ε ^ (3 : ℕ) * (VE x * E.indicator (fun _ => (1 : ℝ)) x) := by
        filter_upwards [hV_add_ae, hVu_fin_all_ae, huε32_ae] with x hadd hfin hu32
        rw [hadd ⟨hfin, hVE_fin_all x⟩, hu32]
        have hε3 : ε ^ ((3 : ℝ) / 2) * ε ^ ((3 : ℝ) / 2) = ε ^ (3 : ℕ) := by
          rw [← Real.rpow_add hε_pos, show (3 : ℝ) / 2 + 3 / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        linear_combination (VE x * E.indicator (fun _ => (1 : ℝ)) x) * hε3
      -- Integrability of all 4 terms
      have hint_T1 : Integrable (fun x : X3 => potentialFun u x * |u x| ^ ((3 : ℝ) / 2)) volume := by
        have hA_int : Integrable (fun x : X3 => |u x| ^ (2 : ℕ)) volume :=
          ((memLp_two_iff_integrable_sq hu.1.1.aestronglyMeasurable).mp hu.1.1).congr (ae_of_all _ fun x => (sq_abs _).symm)
        have hB_int : Integrable (fun x : X3 => |u x| ^ (4 : ℝ)) volume := by
          have h4 := hu.1.2.1; rw [show ENNReal.ofReal 4 = 4 by norm_num] at h4
          simpa [Real.norm_eq_abs] using h4.integrable_norm_rpow (by norm_num) (by norm_num)
        refine (hA_int.add hB_int).congr ?_
        filter_upwards [hu.2.1, hu.2.2.1] with x hnn hel
        dsimp only [Pi.add_apply]
        rw [abs_of_nonneg hnn]
        have h1 := congrArg (fun t => t * u x) hel
        have hl : (u x + u x ^ ((4 : ℝ) - 1)) * u x = u x ^ (2 : ℕ) + u x ^ (4 : ℝ) := by
          rw [add_mul, ← pow_two]; congr 1
          by_cases hx0 : u x = 0
          · simp [hx0, Real.zero_rpow (by norm_num : (4 : ℝ) ≠ 0)]
          · rw [← Real.rpow_add_one (lt_of_le_of_ne hnn (Ne.symm hx0)).ne']; congr 1; norm_num
        have hr : potentialFun u x * u x ^ (((3 : ℝ) / 2) - 1) * u x = potentialFun u x * u x ^ ((3 : ℝ) / 2) := by
          rw [mul_assoc]; congr 1
          by_cases hx0 : u x = 0
          · simp [hx0, Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)]
          · rw [← Real.rpow_add_one (lt_of_le_of_ne hnn (Ne.symm hx0)).ne']; congr 1; norm_num
        rwa [hl, hr] at h1
      have hint_T2 : Integrable (fun x : X3 => potentialFun u x * E.indicator (fun _ => (1 : ℝ)) x) volume := by
        have heq : (fun x : X3 => potentialFun u x * E.indicator (fun _ => (1 : ℝ)) x) =
            E.indicator (potentialFun u) := by
          funext x; by_cases hx : x ∈ E <;> simp [Set.indicator, hx]
        rw [heq]; exact hV_int_E.integrable_indicator hEm
      have hVE_of : ∀ x : X3, ENNReal.ofReal (VE x) =
          ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * E.indicator (fun _ => (1 : ℝ)) y) ∂volume := by
        intro x
        have hint_y : Integrable (fun y : X3 => KFun (x - y) * E.indicator (fun _ => (1 : ℝ)) y) volume := by
          refine ⟨(KFun_measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
            (aestronglyMeasurable_const.indicator hEm), ?_⟩
          unfold HasFiniteIntegral
          have heq : (fun y : X3 => ‖KFun (x - y) * E.indicator (fun _ => (1 : ℝ)) y‖ₑ) =
              fun y => ENNReal.ofReal (KFun (x - y) * E.indicator (fun _ => (1 : ℝ)) y) :=
            funext fun y => Real.eNorm_eq_ofReal (mul_nonneg (KFun_nonneg _) (by by_cases hy : y ∈ E <;> simp [Set.indicator, hy]))
          rw [heq]; exact hVE_fin_all x
        exact ofReal_integral_eq_lintegral_ofReal hint_y
          (ae_of_all _ fun y => mul_nonneg (KFun_nonneg _) (by by_cases hy : y ∈ E <;> simp [Set.indicator, hy]))
      have hVE_meas : Measurable VE := by
        have hrew : VE = fun x => (∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * E.indicator (fun _ => (1 : ℝ)) y) ∂volume).toReal := by
          funext x; rw [← hVE_of x, ENNReal.toReal_ofReal (hVE_nn x)]
        rw [hrew]
        have hm2 : Measurable (fun p : X3 × X3 => ENNReal.ofReal (KFun (p.1 - p.2) * E.indicator (fun _ => (1 : ℝ)) p.2)) :=
          ENNReal.measurable_ofReal.comp
            ((KFun_measurable.comp (continuous_fst.sub continuous_snd).measurable).mul
              ((measurable_const.indicator hEm).comp measurable_snd))
        exact Measurable.ennreal_toReal hm2.lintegral_prod_right'
      have hT3_lint : ∫⁻ x : X3, ENNReal.ofReal (VE x * |u x| ^ ((3 : ℝ) / 2)) ∂volume = ENNReal.ofReal IV := by
        have hrew : ∀ x : X3, ENNReal.ofReal (VE x * |u x| ^ ((3 : ℝ) / 2)) =
            ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * E.indicator (fun _ => (1 : ℝ)) y) *
              ENNReal.ofReal (|u x| ^ ((3 : ℝ) / 2)) ∂volume := by
          intro x
          have hm_y : Measurable (fun y : X3 => ENNReal.ofReal (KFun (x - y) * E.indicator (fun _ => (1 : ℝ)) y)) :=
            ENNReal.measurable_ofReal.comp ((KFun_measurable.comp (measurable_const.sub measurable_id)).mul
              (measurable_const.indicator hEm))
          rw [ENNReal.ofReal_mul (hVE_nn x), hVE_of x, ← lintegral_mul_const _ hm_y]
        simp_rw [hrew]
        have hpair : AEMeasurable (fun p : X3 × X3 =>
            ENNReal.ofReal (KFun (p.1 - p.2) * E.indicator (fun _ => (1 : ℝ)) p.2) *
              ENNReal.ofReal (|u p.1| ^ ((3 : ℝ) / 2))) (volume.prod volume) :=
          (ENNReal.measurable_ofReal.comp ((KFun_measurable.comp (continuous_fst.sub continuous_snd).measurable).mul
            ((measurable_const.indicator hEm).comp measurable_snd))).aemeasurable.mul
            ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).comp_aemeasurable
              (hu.1.1.aestronglyMeasurable.norm.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))
        rw [lintegral_lintegral_swap hpair]
        have hrew2 : ∀ y : X3, ∫⁻ x : X3, ENNReal.ofReal (KFun (x - y) * E.indicator (fun _ => (1 : ℝ)) y) *
              ENNReal.ofReal (|u x| ^ ((3 : ℝ) / 2)) ∂volume =
            E.indicator (fun y => ∫⁻ x : X3, ENNReal.ofReal (KFun (y - x) * |u x| ^ ((3 : ℝ) / 2)) ∂volume) y := by
          intro y
          by_cases hy : y ∈ E
          · conv_rhs => rw [Set.indicator_of_mem hy]
            refine lintegral_congr fun x => ?_
            rw [Set.indicator_of_mem hy, mul_one, ← ENNReal.ofReal_mul (KFun_nonneg _)]
            have hKsym : KFun (x - y) = KFun (y - x) := by rw [KFun_eq, KFun_eq, norm_sub_rev]
            rw [hKsym]
          · conv_rhs => rw [Set.indicator_of_notMem hy]
            simp [Set.indicator_of_notMem hy]
        simp_rw [hrew2]
        rw [lintegral_indicator hEm]
        rw [ofReal_integral_eq_lintegral_ofReal hV_int_E
            (ae_of_all _ fun y => integral_nonneg fun x => mul_nonneg (KFun_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
        refine lintegral_congr_ae ?_
        filter_upwards [hV_fin_ae] with y hy
        have hint_x : Integrable (fun x : X3 => KFun (y - x) * |u x| ^ ((3 : ℝ) / 2)) volume := by
          refine ⟨(KFun_measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
            (hu.1.1.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable, ?_⟩
          unfold HasFiniteIntegral
          rwa [show (fun x : X3 => ‖KFun (y - x) * |u x| ^ ((3 : ℝ) / 2)‖ₑ) =
            fun x => ENNReal.ofReal (KFun (y - x) * |u x| ^ ((3 : ℝ) / 2)) from
            funext fun x => Real.eNorm_eq_ofReal (mul_nonneg (KFun_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
        exact (ofReal_integral_eq_lintegral_ofReal hint_x
          (ae_of_all _ fun x => mul_nonneg (KFun_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))).symm
      have hint_T3 : Integrable (fun x : X3 => VE x * |u x| ^ ((3 : ℝ) / 2)) volume := by
        refine ⟨hVE_meas.aestronglyMeasurable.mul
          (hu.1.1.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable, ?_⟩
        unfold HasFiniteIntegral
        have heq : (fun x : X3 => ‖VE x * |u x| ^ ((3 : ℝ) / 2)‖ₑ) =
            fun x => ENNReal.ofReal (VE x * |u x| ^ ((3 : ℝ) / 2)) :=
          funext fun x => Real.eNorm_eq_ofReal (mul_nonneg (hVE_nn x) (Real.rpow_nonneg (abs_nonneg _) _))
        rw [heq, hT3_lint]; exact ENNReal.ofReal_lt_top
      have hT3_val : ∫ x : X3, VE x * |u x| ^ ((3 : ℝ) / 2) = IV := by
        have h1 := ofReal_integral_eq_lintegral_ofReal hint_T3
          (ae_of_all _ fun x => mul_nonneg (hVE_nn x) (Real.rpow_nonneg (abs_nonneg _) _))
        rw [hT3_lint] at h1
        exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => mul_nonneg (hVE_nn x) (Real.rpow_nonneg (abs_nonneg _) _))
          hIV_pos.le).mp h1
      have hint_T4 : Integrable (fun x : X3 => VE x * E.indicator (fun _ => (1 : ℝ)) x) volume := by
        refine ⟨hVE_meas.aestronglyMeasurable.mul (aestronglyMeasurable_const.indicator hEm), ?_⟩
        unfold HasFiniteIntegral
        have heq : (fun x : X3 => ‖VE x * E.indicator (fun _ => (1 : ℝ)) x‖ₑ) =
            E.indicator (fun x => ENNReal.ofReal (VE x)) := by
          funext x; by_cases hx : x ∈ E
          · simp [Set.indicator, hx, Real.eNorm_eq_ofReal (hVE_nn x)]
          · simp [Set.indicator, hx]
        rw [heq, lintegral_indicator hEm]
        have hcongr : ∀ x ∈ E, ENNReal.ofReal (VE x) =
            ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * |E.indicator (fun _ => (1 : ℝ)) y| ^ ((3 : ℝ) / 2)) ∂volume := by
          intro x _
          rw [hVE_of x]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ E <;> simp [Set.indicator, hy, Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)]
        rw [setLIntegral_congr_fun hEm hcongr]
        exact hfin_EE
      have hT2_val : ∫ x : X3, potentialFun u x * E.indicator (fun _ => (1 : ℝ)) x = IV := by
        have heq : (fun x : X3 => potentialFun u x * E.indicator (fun _ => (1 : ℝ)) x) = E.indicator (potentialFun u) := by
          funext x; by_cases hx : x ∈ E <;> simp [Set.indicator, hx]
        rw [heq, integral_indicator hEm]
      have hT4_nn : 0 ≤ ∫ x : X3, VE x * E.indicator (fun _ => (1 : ℝ)) x :=
        integral_nonneg fun x => mul_nonneg (hVE_nn x) (by by_cases hx : x ∈ E <;> simp [Set.indicator, hx])
      have hDuε_eq : DFun uε = DFun u + 2 * ε ^ ((3 : ℝ) / 2) * IV +
          ε ^ (3 : ℕ) * ∫ x : X3, VE x * E.indicator (fun _ => (1 : ℝ)) x := by
        unfold DFun
        rw [integral_congr_ae hexp_ae]
        have h12 : Integrable (fun x : X3 => potentialFun u x * |u x| ^ ((3 : ℝ) / 2) +
            ε ^ ((3 : ℝ) / 2) * (potentialFun u x * E.indicator (fun _ => (1 : ℝ)) x)) volume :=
          hint_T1.add (hint_T2.const_mul _)
        have h123 : Integrable (fun x : X3 => potentialFun u x * |u x| ^ ((3 : ℝ) / 2) +
            ε ^ ((3 : ℝ) / 2) * (potentialFun u x * E.indicator (fun _ => (1 : ℝ)) x) +
            ε ^ ((3 : ℝ) / 2) * (VE x * |u x| ^ ((3 : ℝ) / 2))) volume :=
          h12.add (hint_T3.const_mul _)
        rw [integral_add h123 (hint_T4.const_mul _), integral_add h12 (hint_T3.const_mul _),
            integral_add hint_T1 (hint_T2.const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul, hT2_val, hT3_val]
        ring
      exact ENNReal.ofReal_le_ofReal (by rw [hDuε_eq]; nlinarith [pow_nonneg hε_pos.le 3])
    have hDuε_ge_real : DFun u + 2 * ε ^ ((3 : ℝ) / 2) * IV ≤ DFun uε :=
      (ENNReal.ofReal_le_ofReal_iff (by
        have h1 : 0 ≤ DFun u + 2 * ε ^ ((3 : ℝ) / 2) * IV := by positivity
        by_contra hneg; push Not at hneg
        rw [ENNReal.ofReal_eq_zero.mpr hneg.le] at hDuε_of
        have := ENNReal.ofReal_eq_zero.mp (le_antisymm hDuε_of zero_le)
        have hpos : 0 < DFun u + 2 * ε ^ ((3 : ℝ) / 2) * IV := by positivity
        linarith)).mp hDuε_of
    have hmul : DFun u * (1 + a * ε ^ ((3 : ℝ) / 2)) = DFun u + 2 * ε ^ ((3 : ℝ) / 2) * IV := by
      dsimp only [a]; field_simp [hDu_pos.ne']
    linarith
  -- Apply scale_admissible to uε and derive contradiction!
  have hCuε_pos : 0 < CFun uε := by
    unfold CFun
    have hA_ae : (fun x : X3 => |uε x| ^ (2 : ℕ)) =ᵐ[volume]
        fun x => |u x| ^ (2 : ℕ) + ε ^ 2 * E.indicator (fun _ => (1 : ℝ)) x := by
      filter_upwards [hu_zero_on_E] with x hx
      dsimp only [uε]
      by_cases hxE : x ∈ E
      · rw [hx hxE, Set.indicator_of_mem hxE]; simp [abs_of_pos hε_pos]
      · rw [Set.indicator_of_notMem hxE]; simp
    have hA_int : Integrable (fun x : X3 => |u x| ^ (2 : ℕ)) volume :=
      ((memLp_two_iff_integrable_sq hu.1.1.aestronglyMeasurable).mp hu.1.1).congr (ae_of_all _ fun x => (sq_abs _).symm)
    have h1_int : Integrable (E.indicator (fun _ : X3 => (1 : ℝ))) volume :=
      (integrableOn_const (hs := hE_fin.ne)).integrable_indicator hEm
    have h1_val : ∫ x : X3, E.indicator (fun _ : X3 => (1 : ℝ)) x = (volume E).toReal := by
      rw [integral_indicator hEm, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have hA_pos : 0 < ∫ x : X3, |uε x| ^ (2 : ℕ) := by
      rw [integral_congr_ae hA_ae, integral_add hA_int (h1_int.const_mul _), integral_const_mul, h1_val]
      have h1 : 0 ≤ ∫ x : X3, |u x| ^ (2 : ℕ) := integral_nonneg fun _ => sq_nonneg _
      nlinarith [sq_pos_of_pos hε_pos]
    have hB_nn : 0 ≤ ∫ x : X3, |uε x| ^ (4 : ℝ) := integral_nonneg fun _ => by positivity
    linarith
  have hDuε_pos : 0 < DFun uε := lt_of_lt_of_le (by positivity) hDuε_ge
  obtain ⟨hw_adm, hw_E⟩ := scale_admissible huε_2 huε_4 huε_ne hCuε_pos hDuε_pos
  have hEu_le : EFun u ≤ (729 / 256 : ℝ) * (CFun uε) ^ 4 / (DFun uε) ^ 3 := by
    rw [← hw_E]; exact hu.2.2.2 _ hw_adm
  have hEu_eq : EFun u = (729 / 256 : ℝ) * (CFun u) ^ 4 / (DFun u) ^ 3 := by
    rw [hCu_eq, hDu_eq]; field_simp [hEu_pos.ne']; ring
  rw [hEu_eq] at hEu_le
  have hratio : (CFun u) ^ 4 * (DFun uε) ^ 3 ≤ (CFun uε) ^ 4 * (DFun u) ^ 3 := by
    have h1 : (CFun u) ^ 4 / (DFun u) ^ 3 ≤ (CFun uε) ^ 4 / (DFun uε) ^ 3 := by
      rw [mul_div_assoc, mul_div_assoc] at hEu_le
      exact le_of_mul_le_mul_left hEu_le (by norm_num)
    exact (div_le_div_iff₀ (pow_pos hDu_pos 3) (pow_pos hDuε_pos 3)).mp h1
  have hCD : (1 + a * ε ^ ((3 : ℝ) / 2)) ^ 3 ≤ (1 + b * ε ^ 2) ^ 4 := by
    have h1 : (CFun u) ^ 4 * (DFun u) ^ 3 * (1 + a * ε ^ ((3 : ℝ) / 2)) ^ 3 ≤
        (CFun u) ^ 4 * (DFun uε) ^ 3 := by
      have : (DFun u) ^ 3 * (1 + a * ε ^ ((3 : ℝ) / 2)) ^ 3 ≤ (DFun uε) ^ 3 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hDuε_ge 3
      nlinarith [pow_pos hCu_pos 4]
    have h2 : (CFun uε) ^ 4 * (DFun u) ^ 3 ≤
        (CFun u) ^ 4 * (DFun u) ^ 3 * (1 + b * ε ^ 2) ^ 4 := by
      have : (CFun uε) ^ 4 ≤ (CFun u) ^ 4 * (1 + b * ε ^ 2) ^ 4 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hCuε_pos.le hCuε_le 4
      nlinarith [pow_pos hDu_pos 3]
    have hpos : 0 < (CFun u) ^ 4 * (DFun u) ^ 3 := by positivity
    nlinarith
  -- LHS ≥ 1 + 3 a ε^(3/2), RHS ≤ 1 + c0 ε^2
  have hlhs : 1 + 3 * a * ε ^ ((3 : ℝ) / 2) ≤ (1 + a * ε ^ ((3 : ℝ) / 2)) ^ 3 := by
    have hnn : 0 ≤ a * ε ^ ((3 : ℝ) / 2) := by positivity
    nlinarith [sq_nonneg (a * ε ^ ((3 : ℝ) / 2)), pow_nonneg hnn 3]
  have hrhs : (1 + b * ε ^ 2) ^ 4 ≤ 1 + c0 * ε ^ 2 := by
    dsimp only [c0]
    have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
    have hε2_1 : ε ^ 2 ≤ 1 := by nlinarith
    have hexp1 : (1 + b * ε ^ 2) ^ 4 - 1 =
        (4 * b + 6 * b ^ 2 * ε ^ 2 + 4 * b ^ 3 * ε ^ 4 + b ^ 4 * ε ^ 6) * ε ^ 2 := by ring
    have hexp2 : (1 + b) ^ 4 - 1 = 4 * b + 6 * b ^ 2 + 4 * b ^ 3 + b ^ 4 := by ring
    have hle : 4 * b + 6 * b ^ 2 * ε ^ 2 + 4 * b ^ 3 * ε ^ 4 + b ^ 4 * ε ^ 6 ≤
        4 * b + 6 * b ^ 2 + 4 * b ^ 3 + b ^ 4 := by
      have h4 : ε ^ 4 ≤ 1 := by nlinarith
      have h6 : ε ^ 6 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg b, pow_nonneg hb_pos.le 3, pow_nonneg hb_pos.le 4]
    have := mul_le_mul_of_nonneg_right hle hε2
    linarith
  have hcontra : 3 * a * ε ^ ((3 : ℝ) / 2) ≤ c0 * ε ^ 2 := by linarith
  have hε_eq : ε ^ (2 : ℕ) = ε ^ ((3 : ℝ) / 2) * Real.sqrt ε := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hε_pos, show (3 : ℝ) / 2 + 1 / 2 = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
  rw [hε_eq] at hcontra
  have h3a : 3 * a ≤ c0 * Real.sqrt ε := by
    have hpos : 0 < ε ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hε_pos _
    nlinarith
  have hrt_le : Real.sqrt ε ≤ a / (c0 + 1) := by
    have h1 : ε ≤ (a / (c0 + 1)) ^ 2 := min_le_right _ _
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hprod : c0 * Real.sqrt ε ≤ c0 * (a / (c0 + 1)) := mul_le_mul_of_nonneg_left hrt_le hc0_pos.le
  have hlt_a : c0 * (a / (c0 + 1)) < a := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  linarith

-- Conjunct 6: uniqueness of ground state with the same embedded field
theorem conjunct6 :
    ∀ u j : X3 → ℝ, groundFun u → groundFun j →
      (∃ c : Fin 5 → ℝ, embedFun u (field 5 c) ∧ embedFun j (field 5 c)) →
      u =ᵐ[volume] j := by
  intro u j hu hj ⟨c, heu, hej⟩
  filter_upwards [ground_pos_ae hu, ground_pos_ae hj, hu.2.2.1, hj.2.2.1, heu, hej] with x hup hjp hELu hELj hVu hVj
  have hVeq : potentialFun u x = potentialFun j x := hVu.trans hVj.symm
  have hphi_u : phi ((u x) ^ ((1 : ℝ) / 2)) = potentialFun u x := by
    unfold phi
    have hrt : 0 < (u x) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hup _
    have h1 : ((u x) ^ ((1 : ℝ) / 2)) ^ 5 = (u x) ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hup.le]; congr 1; norm_num
    rw [h1]
    have h2 : ((u x) ^ ((1 : ℝ) / 2) + (u x) ^ ((5 : ℝ) / 2)) * (u x) ^ ((1 : ℝ) / 2) =
        u x + (u x) ^ ((4 : ℝ) - 1) := by
      rw [add_mul, ← Real.rpow_add hup, ← Real.rpow_add hup]
      congr 1
      · rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
      · congr 1; norm_num
    have h3 : potentialFun u x * (u x) ^ (((3 : ℝ) / 2) - 1) = potentialFun u x * (u x) ^ ((1 : ℝ) / 2) := by
      congr 2; norm_num
    rw [h3] at hELu
    exact mul_right_cancel₀ hrt.ne' (h2.trans hELu)
  have hphi_j : phi ((j x) ^ ((1 : ℝ) / 2)) = potentialFun j x := by
    unfold phi
    have hrt : 0 < (j x) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hjp _
    have h1 : ((j x) ^ ((1 : ℝ) / 2)) ^ 5 = (j x) ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hjp.le]; congr 1; norm_num
    rw [h1]
    have h2 : ((j x) ^ ((1 : ℝ) / 2) + (j x) ^ ((5 : ℝ) / 2)) * (j x) ^ ((1 : ℝ) / 2) =
        j x + (j x) ^ ((4 : ℝ) - 1) := by
      rw [add_mul, ← Real.rpow_add hjp, ← Real.rpow_add hjp]
      congr 1
      · rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
      · congr 1; norm_num
    have h3 : potentialFun j x * (j x) ^ (((3 : ℝ) / 2) - 1) = potentialFun j x * (j x) ^ ((1 : ℝ) / 2) := by
      congr 2; norm_num
    rw [h3] at hELj
    exact mul_right_cancel₀ hrt.ne' (h2.trans hELj)
  have hrt_eq : (u x) ^ ((1 : ℝ) / 2) = (j x) ^ ((1 : ℝ) / 2) :=
    phi_strictMono.injective (by rw [hphi_u, hphi_j, hVeq])
  have hsq := congrArg (fun t : ℝ => t ^ (2 : ℕ)) hrt_eq
  rw [← Real.rpow_natCast, ← Real.rpow_mul hup.le, ← Real.rpow_natCast, ← Real.rpow_mul hjp.le] at hsq
  simpa [show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by norm_num] using hsq

end Positivity

end

end TfcRoute251

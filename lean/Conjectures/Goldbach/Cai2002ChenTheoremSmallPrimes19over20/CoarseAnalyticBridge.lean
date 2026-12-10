import Mathlib
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.Core
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.BjsBridge
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.CoarseMeshCheck
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.CoarseSwitch89
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.CoarseAnalyticAux
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.CoarseAnalyticB

namespace CaiCoarseAnalyticBridge

open MeasureTheory intervalIntegral Set Filter CaiCoarseAnalyticB
open scoped Topology

/-! ### 5. Direct integral lower bound -/

/-- Scaled real direct iterated integral `directIterIntegral q low v ((3 / 1000) * y)`. -/
noncomputable def scaledDirectIter (q : ℕ) (low : Bool) (v : List ℕ) (y : ℝ) : ℝ :=
  CaiBjsBridge.directIterIntegral q low v ((3 / 1000 : ℝ) * y)

/-- Scaled spline direct iterated integral at `y`. -/
noncomputable def splineDirectIter (q : ℕ) (low : Bool) (v : List ℕ) (y : ℝ) : ℝ :=
  evalSplineK (v.length + 1)
    ((v.map (fun i => CaiChenCoarse.recip 3 i low) ++ [CaiChenCoarse.kernel q low]).foldl
      (fun z f => CaiChenCoarse.convList z f 2333 15) CaiChenCoarse.initPoly) y /
    (CaiChenCoarse.precision : ℝ) ^ (v.length + 1)

private def sumCutU3 (v : List ℕ) : ℝ :=
  (v.map (fun i => ((CaiChenCoarse.cutAt (i + 1) / 3 : ℕ) : ℝ))).sum

private lemma cutAt_div3_exact {i : ℕ} (hi : i < 8) :
    3 * (CaiChenCoarse.cutAt i / 3) = CaiChenCoarse.cutAt i ∧
    3 * (CaiChenCoarse.cutAt (i + 1) / 3) = CaiChenCoarse.cutAt (i + 1) ∧
    0 < CaiChenCoarse.cutAt i / 3 ∧
    CaiChenCoarse.cutAt i / 3 < CaiChenCoarse.cutAt (i + 1) / 3 ∧
    CaiChenCoarse.cutAt (i + 1) / 3 - CaiChenCoarse.cutAt i / 3 ≤ CaiChenCoarse.cutAt i / 3 := by
  interval_cases i <;> decide

private lemma cutsNat_getD_eq_cutAt (i : ℕ) :
    CaiChenCore.cutsNat.getD i 1000 = CaiChenCoarse.cutAt i := rfl

private lemma cutR_eq_div3 {i : ℕ} (h3 : 3 * (CaiChenCoarse.cutAt i / 3) = CaiChenCoarse.cutAt i) :
    CaiChenCore.cutR i = (3 / 1000 : ℝ) * ((CaiChenCoarse.cutAt i / 3 : ℕ) : ℝ) := by
  unfold CaiChenCore.cutR CaiChenCore.cutRat
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, cutsNat_getD_eq_cutAt]
  have hR : (CaiChenCoarse.cutAt i : ℝ) = 3 * ((CaiChenCoarse.cutAt i / 3 : ℕ) : ℝ) := by
    exact_mod_cast h3.symm
  rw [hR]
  ring

private lemma integral_inv_bin_le_one {i : ℕ} (hi : i < 8) :
    ∫ u in ((CaiChenCoarse.cutAt i / 3 : ℕ) : ℝ)..((CaiChenCoarse.cutAt (i + 1) / 3 : ℕ) : ℝ),
      (1 / u) ≤ 1 := by
  have hc := cutAt_div3_exact hi
  set L : ℕ := CaiChenCoarse.cutAt i / 3
  set U : ℕ := CaiChenCoarse.cutAt (i + 1) / 3
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hc.2.2.1
  have hLU : (L : ℝ) ≤ (U : ℝ) := by exact_mod_cast hc.2.2.2.1.le
  have hhi : IntervalIntegrable (fun u : ℝ => 1 / u) volume (L : ℝ) (U : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hLU]
    exact continuousOn_const.div continuousOn_id fun u hu => by linarith [hu.1]
  have hle : ∫ u in (L : ℝ)..(U : ℝ), (1 / u) ≤ ∫ _ in (L : ℝ)..(U : ℝ), (1 / (L : ℝ)) := by
    refine intervalIntegral.integral_mono_on hLU hhi intervalIntegrable_const fun u hu => ?_
    exact one_div_le_one_div_of_le hL_pos hu.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hdiff : (U : ℝ) - (L : ℝ) ≤ (L : ℝ) := by
    have hnat : U ≤ L + L := by omega
    have hR : (U : ℝ) ≤ (L : ℝ) + (L : ℝ) := by exact_mod_cast hnat
    linarith
  have h1 : ((U : ℝ) - (L : ℝ)) * (1 / (L : ℝ)) ≤ 1 := by
    rw [mul_one_div, div_le_one hL_pos]
    exact hdiff
  exact hle.trans h1

private lemma scaledDirectIter_cons {q : ℕ} {low : Bool} {i : ℕ} (hi : i < 8)
    (rest : List ℕ) (y : ℝ) :
    scaledDirectIter q low (i :: rest) y =
      ∫ u in ((CaiChenCoarse.cutAt i / 3 : ℕ) : ℝ)..((CaiChenCoarse.cutAt (i + 1) / 3 : ℕ) : ℝ),
        (1 / u) * scaledDirectIter q low rest (y - u) := by
  have hc := cutAt_div3_exact hi
  conv_lhs => unfold scaledDirectIter CaiBjsBridge.directIterIntegral
  rw [cutR_eq_div3 hc.1, cutR_eq_div3 hc.2.1]
  have hc0 : (3 / 1000 : ℝ) ≠ 0 := by norm_num
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ => (1 / x) * CaiBjsBridge.directIterIntegral q low rest ((3 / 1000 : ℝ) * y - x))
    (a := ((CaiChenCoarse.cutAt i / 3 : ℕ) : ℝ))
    (b := ((CaiChenCoarse.cutAt (i + 1) / 3 : ℕ) : ℝ))
    (c := (3 / 1000 : ℝ)) hc0
  have hsmul : (3 / 1000 : ℝ) •
      ∫ u in ((CaiChenCoarse.cutAt i / 3 : ℕ) : ℝ)..((CaiChenCoarse.cutAt (i + 1) / 3 : ℕ) : ℝ),
        (1 / ((3 / 1000 : ℝ) * u)) *
        CaiBjsBridge.directIterIntegral q low rest ((3 / 1000 : ℝ) * y - (3 / 1000 : ℝ) * u) =
      ∫ u in ((CaiChenCoarse.cutAt i / 3 : ℕ) : ℝ)..((CaiChenCoarse.cutAt (i + 1) / 3 : ℕ) : ℝ),
        (1 / u) * scaledDirectIter q low rest (y - u) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    unfold scaledDirectIter
    have hsub : (3 / 1000 : ℝ) * y - (3 / 1000 : ℝ) * u = (3 / 1000 : ℝ) * (y - u) := by ring
    rw [hsub]
    field_simp [hc0]
  rw [← hsmul, hcomp, smul_eq_mul, smul_eq_mul, mul_inv_cancel_left₀ hc0]

private lemma measurable_u_f : Measurable CaiBjsBridge.u_f := by
  have hcont : Continuous CaiBjsBridge.u_f := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases lt_or_ge 0 x with hx | hx
    · exact CaiBjsBridge.u_f_continuousOn.continuousAt (Ioi_mem_nhds hx)
    · have hconst : ContinuousAt (fun _ : ℝ => (0 : ℝ)) x := continuousAt_const
      refine hconst.congr ?_
      filter_upwards [Iio_mem_nhds (by linarith : x < 2)] with t ht
      exact (CaiBjsBridge.u_f_le_two (Set.mem_Iio.mp ht).le).symm
  exact hcont.measurable

private lemma measurable_u_F : Measurable CaiBjsBridge.u_F := by
  refine measurable_of_isOpen fun U hU => ?_
  have hsplit : CaiBjsBridge.u_F ⁻¹' U =
      (Set.Ioi (0 : ℝ) ∩ CaiBjsBridge.u_F ⁻¹' U) ∪ (Set.Iic (0 : ℝ) ∩ CaiBjsBridge.u_F ⁻¹' U) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iic]
    by_cases hx : 0 < x
    · simp [hx, not_le.mpr hx]
    · simp [hx, not_lt.mp hx]
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · have hopen : IsOpen (Set.Ioi (0 : ℝ) ∩ CaiBjsBridge.u_F ⁻¹' U) := by
      rw [isOpen_iff_mem_nhds]
      rintro x ⟨hx, hxu⟩
      have hcontAt : ContinuousAt CaiBjsBridge.u_F x :=
        CaiBjsBridge.u_F_continuousOn.continuousAt (Ioi_mem_nhds hx)
      exact Filter.inter_mem (Ioi_mem_nhds hx) (hcontAt.preimage_mem_nhds (hU.mem_nhds hxu))
    exact hopen.measurableSet
  · have hzero : ∀ x ∈ Set.Iic (0 : ℝ), CaiBjsBridge.u_F x = 0 := by
      intro x hx
      unfold CaiBjsBridge.u_F
      rw [CaiBuchstabSwitching.buchstabF_le_zero 2 hx]; ring
    by_cases h0 : (0 : ℝ) ∈ U
    · have heq : Set.Iic (0 : ℝ) ∩ CaiBjsBridge.u_F ⁻¹' U = Set.Iic (0 : ℝ) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun h => h.1, fun hx => ⟨hx, by rw [hzero x hx]; exact h0⟩⟩
      rw [heq]; exact measurableSet_Iic
    · have heq : Set.Iic (0 : ℝ) ∩ CaiBjsBridge.u_F ⁻¹' U = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx, hmem⟩
        rw [hzero x hx] at hmem
        exact h0 hmem
      rw [heq]; exact MeasurableSet.empty

private lemma measurable_directKernel (q : ℕ) (low : Bool) :
    Measurable (CaiBjsBridge.directKernel q low) := by
  unfold CaiBjsBridge.directKernel
  cases low
  · simp only [Bool.false_eq_true, ite_false]
    exact (measurable_const.mul (measurable_u_F.comp (measurable_id.div_const _))).div measurable_id
  · simp only [ite_true]
    exact (measurable_const.mul (measurable_u_f.comp (measurable_id.div_const _))).div measurable_id

private lemma scaledDirectIter_reg (q : ℕ) (low : Bool) (v : List ℕ) (hv : ∀ i ∈ v, i < 8) :
    Measurable (scaledDirectIter q low v) ∧
    (∀ y, sumCutU3 v < y → 0 ≤ scaledDirectIter q low v y) ∧
    (∀ R₁ R₂, sumCutU3 v < R₁ → R₁ ≤ R₂ → ∃ C : ℝ, ∀ y ∈ Set.Icc R₁ R₂, |scaledDirectIter q low v y| ≤ C) := by
  induction v with
  | nil =>
    refine ⟨(measurable_directKernel q low).comp (measurable_const.mul measurable_id), ?_, ?_⟩
    · intro y hy
      simp only [sumCutU3, List.map_nil, List.sum_nil] at hy
      unfold scaledDirectIter CaiBjsBridge.directIterIntegral CaiBjsBridge.directKernel
      have ht : 0 < CaiChenCore.cutR q := CaiChenCore.cutR_pos q
      have hrem : 0 < (3 / 1000 : ℝ) * y := by positivity
      cases low
      · simp only [Bool.false_eq_true, ite_false]
        exact div_nonneg (mul_nonneg (by norm_num) (CaiBjsBridge.u_F_nonneg (div_pos hrem ht))) hrem.le
      · simp only [ite_true]
        exact div_nonneg (mul_nonneg (by norm_num) (CaiBjsBridge.u_f_nonneg _)) hrem.le
    · intro R₁ R₂ hR₁ _h12
      simp only [sumCutU3, List.map_nil, List.sum_nil] at hR₁
      have hcont : ContinuousOn (scaledDirectIter q low []) (Set.Icc R₁ R₂) := by
        unfold scaledDirectIter CaiBjsBridge.directIterIntegral CaiBjsBridge.directKernel
        have ht : 0 < CaiChenCore.cutR q := CaiChenCore.cutR_pos q
        have hscale : ContinuousOn (fun y : ℝ => (3 / 1000 : ℝ) * y / CaiChenCore.cutR q) (Set.Icc R₁ R₂) :=
          (continuousOn_const.mul continuousOn_id).div_const _
        have hy_pos : ∀ y ∈ Set.Icc R₁ R₂, (0 : ℝ) < (3 / 1000 : ℝ) * y := fun y hy =>
          mul_pos (by norm_num) (lt_of_lt_of_le hR₁ hy.1)
        cases low
        · simp only [Bool.false_eq_true, ite_false]
          refine (continuousOn_const.mul (CaiBjsBridge.u_F_continuousOn.comp hscale fun y hy =>
            div_pos (hy_pos y hy) ht)).div
            (continuousOn_const.mul continuousOn_id) fun y hy => (hy_pos y hy).ne'
        · simp only [ite_true]
          refine (continuousOn_const.mul (CaiBjsBridge.u_f_continuousOn.comp hscale fun y hy =>
            div_pos (hy_pos y hy) ht)).div
            (continuousOn_const.mul continuousOn_id) fun y hy => (hy_pos y hy).ne'
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
      exact ⟨C, fun y hy => by simpa [Real.norm_eq_abs] using hC y hy⟩
  | cons i rest ih =>
    have hi : i < 8 := hv i (by simp)
    have hrest := ih (fun j hj => hv j (by simp [hj]))
    have hc := cutAt_div3_exact hi
    set L : ℕ := CaiChenCoarse.cutAt i / 3
    set U : ℕ := CaiChenCoarse.cutAt (i + 1) / 3
    have hLU : (L : ℝ) ≤ (U : ℝ) := by exact_mod_cast hc.2.2.2.1.le
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hc.2.2.1
    have hmeas : Measurable (scaledDirectIter q low (i :: rest)) := by
      have heq : scaledDirectIter q low (i :: rest) =
          fun y => ∫ u in Set.Ioc (L : ℝ) (U : ℝ), (1 / u) * scaledDirectIter q low rest (y - u) := by
        funext y
        rw [scaledDirectIter_cons hi rest y, intervalIntegral.integral_of_le hLU]
      rw [heq]
      have hsm : StronglyMeasurable (fun p : ℝ × ℝ => (1 / p.2) * scaledDirectIter q low rest (p.1 - p.2)) :=
        ((measurable_const.div measurable_snd).mul
          (hrest.1.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
      exact (hsm.integral_prod_right (ν := volume.restrict (Set.Ioc (L : ℝ) (U : ℝ)))).measurable
    refine ⟨hmeas, ?_, ?_⟩
    · intro y hy
      rw [scaledDirectIter_cons hi rest y]
      refine intervalIntegral.integral_nonneg hLU fun u hu => ?_
      have hsum : sumCutU3 (i :: rest) = (U : ℝ) + sumCutU3 rest := by
        simp [sumCutU3, U]
      rw [hsum] at hy
      have hu_pos : 0 < u := lt_of_lt_of_le hL_pos hu.1
      exact mul_nonneg (by positivity) (hrest.2.1 (y - u) (by linarith [hu.2]))
    · intro R₁ R₂ hR₁ h12
      have hsum : sumCutU3 (i :: rest) = (U : ℝ) + sumCutU3 rest := by simp [sumCutU3, U]
      rw [hsum] at hR₁
      obtain ⟨C, hC⟩ := hrest.2.2 (R₁ - (U : ℝ)) (R₂ - (L : ℝ)) (by linarith) (by linarith)
      refine ⟨((U : ℝ) - (L : ℝ)) * ((1 / (L : ℝ)) * max C 0), fun y hy => ?_⟩
      rw [scaledDirectIter_cons hi rest y]
      have habs : |∫ u in (L : ℝ)..(U : ℝ), (1 / u) * scaledDirectIter q low rest (y - u)| ≤
          ∫ u in (L : ℝ)..(U : ℝ), |(1 / u) * scaledDirectIter q low rest (y - u)| :=
        intervalIntegral.abs_integral_le_integral_abs hLU
      have hi_abs : IntervalIntegrable (fun u => |(1 / u) * scaledDirectIter q low rest (y - u)|)
          volume (L : ℝ) (U : ℝ) := by
        refine intervalIntegrable_of_measurable_bdd ?_ ?_
        · exact ((measurable_const.div measurable_id).mul
            (hrest.1.comp (measurable_const.sub measurable_id))).abs
        · refine ⟨(1 / (L : ℝ)) * max C 0, fun u hu => ?_⟩
          rw [Set.uIcc_of_le hLU] at hu
          have hu_pos : 0 < u := lt_of_lt_of_le hL_pos hu.1
          rw [abs_abs, abs_mul, abs_of_pos (one_div_pos.mpr hu_pos)]
          have hyu : y - u ∈ Set.Icc (R₁ - (U : ℝ)) (R₂ - (L : ℝ)) :=
            ⟨by linarith [hy.1, hu.2], by linarith [hy.2, hu.1]⟩
          exact mul_le_mul (one_div_le_one_div_of_le hL_pos hu.1)
            ((hC (y - u) hyu).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
      have hmono : ∫ u in (L : ℝ)..(U : ℝ), |(1 / u) * scaledDirectIter q low rest (y - u)| ≤
          ∫ _ in (L : ℝ)..(U : ℝ), ((1 / (L : ℝ)) * max C 0) := by
        refine intervalIntegral.integral_mono_on hLU hi_abs intervalIntegrable_const fun u hu => ?_
        have hu_pos : 0 < u := lt_of_lt_of_le hL_pos hu.1
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hu_pos)]
        have hyu : y - u ∈ Set.Icc (R₁ - (U : ℝ)) (R₂ - (L : ℝ)) :=
          ⟨by linarith [hy.1, hu.2], by linarith [hy.2, hu.1]⟩
        exact mul_le_mul (one_div_le_one_div_of_le hL_pos hu.1)
          ((hC (y - u) hyu).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      exact habs.trans hmono

private lemma splineDirectIter_cons {q : ℕ} {low : Bool} {i : ℕ} (hi : i < 8)
    (rest : List ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hyY : y ≤ 2333 / 15) :
    splineDirectIter q low (i :: rest) y =
      ∫ u in ((CaiChenCoarse.cutAt i / 3 : ℕ) : ℝ)..((CaiChenCoarse.cutAt (i + 1) / 3 : ℕ) : ℝ),
        (evalSplineK 1 (CaiChenCoarse.recip 3 i low) u / (CaiChenCoarse.precision : ℝ)) *
        splineDirectIter q low rest (y - u) := by
  have hc := cutAt_div3_exact hi
  unfold splineDirectIter
  simp only [List.map_cons, List.cons_append, List.length_cons]
  have hcons := evalSplineR_foldl_convList_cons
    (fun deg j => truncPow (rest.length + 1 + 1 + deg - 1) j y)
    (CaiChenCoarse.recip 3 i low)
    (rest.map (fun j => CaiChenCoarse.recip 3 j low) ++ [CaiChenCoarse.kernel q low]) 2333 15
  change evalSplineR _ _ / _ = _
  rw [hcons]
  have hconv := evalSplineK_convList_recip (k := rest.length + 1) (A := 2333) (B := 15)
    (by omega) (by norm_num) hc.2.2.2.1 low
    ((rest.map (fun j => CaiChenCoarse.recip 3 j low) ++ [CaiChenCoarse.kernel q low]).foldl
      (fun z f => CaiChenCoarse.convList z f 2333 15) CaiChenCoarse.initPoly)
    hy0 (by push_cast; linarith)
  unfold evalSplineK at hconv
  change _ / (CaiChenCoarse.precision : ℝ) ^ (rest.length + 1 + 1) = _
  rw [hconv, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun u _ => ?_
  unfold evalSplineK
  rw [pow_succ']
  ring

private lemma splineDirectIter_lower_le {q : ℕ} (hq : q = 0 ∨ q = 1) (v : List ℕ)
    (hv : ∀ i ∈ v, i < 8) {y : ℝ} (hy1 : 21 + sumCutU3 v ≤ y) (hy2 : y ≤ 2333 / 15) :
    splineDirectIter q true v y ≤ scaledDirectIter q true v y + directErrUnit := by
  induction v generalizing y with
  | nil =>
    simp only [sumCutU3, List.map_nil, List.sum_nil, add_zero] at hy1
    unfold splineDirectIter scaledDirectIter CaiBjsBridge.directIterIntegral
    simp only [List.map_nil, List.nil_append, List.length_nil, zero_add, List.foldl_cons,
      List.foldl_nil, pow_one]
    rw [evalSplineK_convList_initPoly (A := 2333) (B := 15) (by norm_num) _ (by push_cast; linarith)]
    have hL21 : ((max 1 (CaiChenCoarse.cutAt q / 3 / 2) : ℕ) : ℝ) < 21 := by
      rcases hq with rfl | rfl <;> (unfold CaiChenCoarse.cutAt CaiChenCoarse.cuts; norm_num)
    exact kernel_lower_le hq (lt_of_lt_of_le hL21 hy1) (by linarith)
  | cons i rest ih =>
    have hi : i < 8 := hv i (by simp)
    have hrest_v : ∀ j ∈ rest, j < 8 := fun j hj => hv j (by simp [hj])
    have hc := cutAt_div3_exact hi
    set L : ℕ := CaiChenCoarse.cutAt i / 3
    set U : ℕ := CaiChenCoarse.cutAt (i + 1) / 3
    have hLU : (L : ℝ) ≤ (U : ℝ) := by exact_mod_cast hc.2.2.2.1.le
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hc.2.2.1
    have hsum_nn : 0 ≤ sumCutU3 (i :: rest) := by
      unfold sumCutU3
      exact List.sum_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; positivity
    have hy0 : 0 ≤ y := by linarith
    rw [splineDirectIter_cons hi rest hy0 hy2, scaledDirectIter_cons hi rest y]
    have hreg := scaledDirectIter_reg q true rest hrest_v
    have hsum_cons : sumCutU3 (i :: rest) = (U : ℝ) + sumCutU3 rest := by simp [sumCutU3, U]
    rw [hsum_cons] at hy1
    have hi_lhs : IntervalIntegrable (fun u =>
        (evalSplineK 1 (CaiChenCoarse.recip 3 i true) u / (CaiChenCoarse.precision : ℝ)) *
        splineDirectIter q true rest (y - u)) volume (L : ℝ) (U : ℝ) := by
      unfold splineDirectIter
      have hm := intervalIntegrable_evalSplineK_mul 1 (rest.length + 1) (CaiChenCoarse.recip 3 i true)
        ((rest.map (fun j => CaiChenCoarse.recip 3 j true) ++ [CaiChenCoarse.kernel q true]).foldl
          (fun z f => CaiChenCoarse.convList z f 2333 15) CaiChenCoarse.initPoly) y (L : ℝ) (U : ℝ)
      exact intervalIntegrable_eq
        (hm.div_const ((CaiChenCoarse.precision : ℝ) * (CaiChenCoarse.precision : ℝ) ^ (rest.length + 1)))
        (fun u => by ring)
    have hi_rhs1 : IntervalIntegrable (fun u => (1 / u) * scaledDirectIter q true rest (y - u))
        volume (L : ℝ) (U : ℝ) := by
      refine intervalIntegrable_of_measurable_bdd ?_ ?_
      · exact (measurable_const.div measurable_id).mul (hreg.1.comp (measurable_const.sub measurable_id))
      · obtain ⟨C, hC⟩ := hreg.2.2 (y - (U : ℝ)) (y - (L : ℝ)) (by linarith) (by linarith)
        refine ⟨(1 / (L : ℝ)) * max C 0, fun u hu => ?_⟩
        rw [Set.uIcc_of_le hLU] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hL_pos hu.1
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hu_pos)]
        have hyu : y - u ∈ Set.Icc (y - (U : ℝ)) (y - (L : ℝ)) :=
          ⟨by linarith [hu.2], by linarith [hu.1]⟩
        exact mul_le_mul (one_div_le_one_div_of_le hL_pos hu.1)
          ((hC (y - u) hyu).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
    have hi_rhs2 : IntervalIntegrable (fun u : ℝ => (1 / u) * directErrUnit) volume (L : ℝ) (U : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hLU]
      refine ContinuousOn.mul ?_ continuousOn_const
      exact continuousOn_const.div continuousOn_id fun u hu => (lt_of_lt_of_le hL_pos hu.1).ne'
    have hpt : (fun u =>
        (evalSplineK 1 (CaiChenCoarse.recip 3 i true) u / (CaiChenCoarse.precision : ℝ)) *
          splineDirectIter q true rest (y - u))
        ≤ᵐ[volume.restrict (Set.Icc (L : ℝ) (U : ℝ))]
        (fun u => (1 / u) * scaledDirectIter q true rest (y - u) + (1 / u) * directErrUnit) := by
      show ∀ᵐ u ∂volume.restrict (Set.Icc (L : ℝ) (U : ℝ)), _
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      have hneL : ∀ᵐ u ∂volume, u ≠ (L : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hneL] with u hne hu
      have hu1 : (L : ℝ) < u := lt_of_le_of_ne hu.1 hne.symm
      have hrec_nn := recip_nonneg 3 i true u
      have hrec_le := recip_lower_le hc.2.2.1 hu1 hu.2
      have hih := ih hrest_v (y := y - u) (by linarith [hu.2]) (by linarith [hu.1])
      have hsc_nn := hreg.2.1 (y - u) (by linarith [hu.2])
      have herr_nn : 0 ≤ directErrUnit := by unfold directErrUnit; positivity
      calc (evalSplineK 1 (CaiChenCoarse.recip 3 i true) u / (CaiChenCoarse.precision : ℝ)) *
              splineDirectIter q true rest (y - u)
          ≤ (evalSplineK 1 (CaiChenCoarse.recip 3 i true) u / (CaiChenCoarse.precision : ℝ)) *
              (scaledDirectIter q true rest (y - u) + directErrUnit) :=
            mul_le_mul_of_nonneg_left hih hrec_nn
        _ ≤ (1 / u) * (scaledDirectIter q true rest (y - u) + directErrUnit) :=
            mul_le_mul_of_nonneg_right hrec_le (by linarith)
        _ = (1 / u) * scaledDirectIter q true rest (y - u) + (1 / u) * directErrUnit := by ring
    have hmono := intervalIntegral.integral_mono_ae_restrict hLU hi_lhs (hi_rhs1.add hi_rhs2) hpt
    rw [intervalIntegral.integral_add hi_rhs1 hi_rhs2, intervalIntegral.integral_mul_const] at hmono
    have hbin := integral_inv_bin_le_one hi
    have herr_nn : 0 ≤ directErrUnit := by unfold directErrUnit; positivity
    have hmul : (∫ u in (L : ℝ)..(U : ℝ), 1 / u) * directErrUnit ≤ 1 * directErrUnit :=
      mul_le_mul_of_nonneg_right hbin herr_nn
    linarith

private lemma splineDirectIter_upper_ge {q : ℕ} (hq : q = 0 ∨ q = 1) (v : List ℕ)
    (hv : ∀ i ∈ v, i < 8) {y : ℝ} (hy1 : 21 + sumCutU3 v ≤ y) (hy2 : y ≤ 2333 / 15) :
    0 ≤ splineDirectIter q false v y ∧
    scaledDirectIter q false v y ≤ splineDirectIter q false v y + directErrUnit := by
  induction v generalizing y with
  | nil =>
    simp only [sumCutU3, List.map_nil, List.sum_nil, add_zero] at hy1
    unfold splineDirectIter scaledDirectIter CaiBjsBridge.directIterIntegral
    simp only [List.map_nil, List.nil_append, List.length_nil, zero_add, List.foldl_cons,
      List.foldl_nil, pow_one]
    rw [evalSplineK_convList_initPoly (A := 2333) (B := 15) (by norm_num) _ (by push_cast; linarith)]
    have hL21 : ((max 1 (CaiChenCoarse.cutAt q / 3 / 2) : ℕ) : ℝ) < 21 := by
      rcases hq with rfl | rfl <;> (unfold CaiChenCoarse.cutAt CaiChenCoarse.cuts; norm_num)
    exact ⟨kernel_upper_nonneg hq y, kernel_upper_ge hq (lt_of_lt_of_le hL21 hy1) (by linarith)⟩
  | cons i rest ih =>
    have hi : i < 8 := hv i (by simp)
    have hrest_v : ∀ j ∈ rest, j < 8 := fun j hj => hv j (by simp [hj])
    have hc := cutAt_div3_exact hi
    set L : ℕ := CaiChenCoarse.cutAt i / 3
    set U : ℕ := CaiChenCoarse.cutAt (i + 1) / 3
    have hLU : (L : ℝ) ≤ (U : ℝ) := by exact_mod_cast hc.2.2.2.1.le
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hc.2.2.1
    have hsum_nn : 0 ≤ sumCutU3 (i :: rest) := by
      unfold sumCutU3
      exact List.sum_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; positivity
    have hy0 : 0 ≤ y := by linarith
    rw [splineDirectIter_cons hi rest hy0 hy2, scaledDirectIter_cons hi rest y]
    have hreg := scaledDirectIter_reg q false rest hrest_v
    have hsum_cons : sumCutU3 (i :: rest) = (U : ℝ) + sumCutU3 rest := by simp [sumCutU3, U]
    rw [hsum_cons] at hy1
    have hnn : 0 ≤ ∫ u in (L : ℝ)..(U : ℝ),
        (evalSplineK 1 (CaiChenCoarse.recip 3 i false) u / (CaiChenCoarse.precision : ℝ)) *
        splineDirectIter q false rest (y - u) := by
      refine intervalIntegral.integral_nonneg hLU fun u hu => ?_
      exact mul_nonneg (recip_nonneg 3 i false u)
        (ih hrest_v (y := y - u) (by linarith [hu.2]) (by linarith [hu.1])).1
    refine ⟨hnn, ?_⟩
    have hi_lhs : IntervalIntegrable (fun u => (1 / u) * scaledDirectIter q false rest (y - u))
        volume (L : ℝ) (U : ℝ) := by
      refine intervalIntegrable_of_measurable_bdd ?_ ?_
      · exact (measurable_const.div measurable_id).mul (hreg.1.comp (measurable_const.sub measurable_id))
      · obtain ⟨C, hC⟩ := hreg.2.2 (y - (U : ℝ)) (y - (L : ℝ)) (by linarith) (by linarith)
        refine ⟨(1 / (L : ℝ)) * max C 0, fun u hu => ?_⟩
        rw [Set.uIcc_of_le hLU] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hL_pos hu.1
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hu_pos)]
        have hyu : y - u ∈ Set.Icc (y - (U : ℝ)) (y - (L : ℝ)) :=
          ⟨by linarith [hu.2], by linarith [hu.1]⟩
        exact mul_le_mul (one_div_le_one_div_of_le hL_pos hu.1)
          ((hC (y - u) hyu).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
    have hi_rhs1 : IntervalIntegrable (fun u =>
        (evalSplineK 1 (CaiChenCoarse.recip 3 i false) u / (CaiChenCoarse.precision : ℝ)) *
        splineDirectIter q false rest (y - u)) volume (L : ℝ) (U : ℝ) := by
      unfold splineDirectIter
      have hm := intervalIntegrable_evalSplineK_mul 1 (rest.length + 1) (CaiChenCoarse.recip 3 i false)
        ((rest.map (fun j => CaiChenCoarse.recip 3 j false) ++ [CaiChenCoarse.kernel q false]).foldl
          (fun z f => CaiChenCoarse.convList z f 2333 15) CaiChenCoarse.initPoly) y (L : ℝ) (U : ℝ)
      exact intervalIntegrable_eq
        (hm.div_const ((CaiChenCoarse.precision : ℝ) * (CaiChenCoarse.precision : ℝ) ^ (rest.length + 1)))
        (fun u => by ring)
    have hi_rhs2 : IntervalIntegrable (fun u : ℝ => (1 / u) * directErrUnit) volume (L : ℝ) (U : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hLU]
      refine ContinuousOn.mul ?_ continuousOn_const
      exact continuousOn_const.div continuousOn_id fun u hu => (lt_of_lt_of_le hL_pos hu.1).ne'
    have hpt : (fun u => (1 / u) * scaledDirectIter q false rest (y - u))
        ≤ᵐ[volume.restrict (Set.Icc (L : ℝ) (U : ℝ))]
        (fun u =>
          (evalSplineK 1 (CaiChenCoarse.recip 3 i false) u / (CaiChenCoarse.precision : ℝ)) *
            splineDirectIter q false rest (y - u) + (1 / u) * directErrUnit) := by
      show ∀ᵐ u ∂volume.restrict (Set.Icc (L : ℝ) (U : ℝ)), _
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      have hneL : ∀ᵐ u ∂volume, u ≠ (L : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hneL] with u hne hu
      have hu1 : (L : ℝ) < u := lt_of_le_of_ne hu.1 hne.symm
      have hrec_ge := recip_upper_ge hc.2.2.1 hu1 hu.2
      have hih := ih hrest_v (y := y - u) (by linarith [hu.2]) (by linarith [hu.1])
      have hu_pos : 0 < u := lt_trans hL_pos hu1
      have hmul1 : (1 / u) * scaledDirectIter q false rest (y - u) ≤
          (1 / u) * (splineDirectIter q false rest (y - u) + directErrUnit) :=
        mul_le_mul_of_nonneg_left hih.2 (by positivity)
      have hmul2 : (1 / u) * splineDirectIter q false rest (y - u) ≤
          (evalSplineK 1 (CaiChenCoarse.recip 3 i false) u / (CaiChenCoarse.precision : ℝ)) *
            splineDirectIter q false rest (y - u) :=
        mul_le_mul_of_nonneg_right hrec_ge hih.1
      linarith
    have hmono := intervalIntegral.integral_mono_ae_restrict hLU hi_lhs (hi_rhs1.add hi_rhs2) hpt
    rw [intervalIntegral.integral_add hi_rhs1 hi_rhs2, intervalIntegral.integral_mul_const] at hmono
    have hbin := integral_inv_bin_le_one hi
    have herr_nn : 0 ≤ directErrUnit := by unfold directErrUnit; positivity
    have hmul : (∫ u in (L : ℝ)..(U : ℝ), 1 / u) * directErrUnit ≤ 1 * directErrUnit :=
      mul_le_mul_of_nonneg_right hbin herr_nn
    linarith

private lemma mf_eq_occFact (v : List ℕ) : CaiChenCoarse.mf v = CaiChenCore.occFact v := by
  unfold CaiChenCoarse.mf CaiChenCore.occFact
  congr 1
  funext p i
  rw [CaiChenCoarse.fact_eq_factorial]

private def tableRowAdmissible (r : CaiChenCoarse.Row) : Bool :=
  (r.2.1 == 0 || r.2.1 == 1) &&
  r.1.all (fun i => decide (i < 8)) &&
  decide (315 + 15 * (r.1.map (fun i => CaiChenCoarse.cutAt (i + 1) / 3)).sum ≤ 2333) &&
  decide (Int.natAbs r.2.2 ≤ 1000)

private theorem all_table_admissible :
    CaiChenCoarse.table.all tableRowAdmissible = true := by
  decide +kernel

private theorem table_length : CaiChenCoarse.table.length = 35 := by decide

theorem directCert_sub_loss_le_realDirectIntegral :
    (CaiChenCoarse.directCert : ℝ) - 1 / 63504 ≤ CaiBjsBridge.realDirectIntegral := by
  have htable : CaiChenCore.weightTable = CaiChenCoarse.table := rfl
  unfold CaiChenCoarse.directCert CaiBjsBridge.realDirectIntegral
  rw [htable]
  have hrow : ∀ r ∈ CaiChenCoarse.table,
      (CaiChenCoarse.directRowCert r : ℝ) - directErrUnit ≤ CaiBjsBridge.directRowIntegral r := by
    intro r hr
    have hadm := List.all_eq_true.mp all_table_admissible r hr
    unfold tableRowAdmissible at hadm
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq] at hadm
    rcases hadm with ⟨⟨⟨hq, hbins⟩, hrem⟩, habs⟩
    rcases r with ⟨v, q, w⟩
    dsimp only at hq hbins hrem habs ⊢
    unfold CaiChenCoarse.directRowCert CaiBjsBridge.directRowIntegral
    dsimp only
    rw [Rat.cast_mul, Rat.mkRat_eq_div, mf_eq_occFact]
    push_cast
    set facs := v.map (fun i => CaiChenCoarse.recip 3 i (decide (0 < w))) ++
      [CaiChenCoarse.kernel q (decide (0 < w))]
    have hfacs_ne : facs ≠ [] := by simp [facs]
    have hfacs_deg : ∀ f ∈ facs, SplineDegLe 1 f := by
      intro f hf
      simp only [facs, List.mem_append, List.mem_map, List.mem_singleton] at hf
      rcases hf with ⟨i, _, rfl⟩ | rfl
      · exact splineDegLe_recip 3 i _
      · exact splineDegLe_kernel q _
    have hcalc := calcAtList_eq_evalSplineK (A := 2333) (B := 15) hfacs_ne (by norm_num) hfacs_deg
    have hlen : facs.length = v.length + 1 := by simp [facs]
    rw [hlen] at hcalc
    have hcalc' : (CaiChenCoarse.calcAtList facs 2333 15 : ℝ) =
        splineDirectIter q (decide (0 < w)) v (2333 / 15) := by
      unfold splineDirectIter
      simpa [facs] using hcalc
    rw [hcalc']
    have hθ_eq : CaiChenCore.θ = (3 / 1000 : ℝ) * (2333 / 15) := by
      unfold CaiChenCore.θ; norm_num
    have hreal_eq : CaiBjsBridge.directIterIntegral q (decide (0 < w)) v CaiChenCore.θ =
        scaledDirectIter q (decide (0 < w)) v (2333 / 15) := by
      unfold scaledDirectIter; rw [hθ_eq]
    rw [hreal_eq]
    have hremR : 21 + sumCutU3 v ≤ 2333 / 15 := by
      have hR : (315 : ℝ) + 15 * ((v.map (fun i => CaiChenCoarse.cutAt (i + 1) / 3)).sum : ℝ) ≤ 2333 := by
        exact_mod_cast hrem
      have hsum_cast : ((v.map (fun i => CaiChenCoarse.cutAt (i + 1) / 3)).sum : ℝ) = sumCutU3 v := by
        unfold sumCutU3
        rw [Nat.cast_list_sum, List.map_map]
        rfl
      rw [hsum_cast] at hR
      linarith
    have hocc_ge1 : (1 : ℝ) ≤ (CaiChenCore.occFact v : ℝ) := by
      exact_mod_cast CaiChenCore.occFact_pos v
    have hocc_pos : (0 : ℝ) < (CaiChenCore.occFact v : ℝ) := by linarith
    have hcoeff_abs : |(w : ℝ) / (1000 * (CaiChenCore.occFact v : ℝ))| ≤ 1 := by
      have hden_pos : (0 : ℝ) < 1000 * (CaiChenCore.occFact v : ℝ) := mul_pos (by norm_num) hocc_pos
      rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
      have hw_le : |(w : ℝ)| ≤ 1000 := by
        have hwZ : -1000 ≤ w ∧ w ≤ 1000 := by omega
        exact abs_le.mpr ⟨by exact_mod_cast hwZ.1, by exact_mod_cast hwZ.2⟩
      nlinarith
    have herr_nn : 0 ≤ directErrUnit := by unfold directErrUnit; positivity
    by_cases hw : 0 < w
    · have hlow : decide (0 < w) = true := decide_eq_true hw
      rw [hlow]
      have hbound := splineDirectIter_lower_le hq v hbins hremR le_rfl
      have hc_nn : 0 ≤ (w : ℝ) / (1000 * (CaiChenCore.occFact v : ℝ)) := by
        have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
        positivity
      have hc_le1 : (w : ℝ) / (1000 * (CaiChenCore.occFact v : ℝ)) ≤ 1 :=
        (le_abs_self _).trans hcoeff_abs
      have h1 := mul_le_mul_of_nonneg_left hbound hc_nn
      nlinarith
    · have hlow : decide (0 < w) = false := decide_eq_false hw
      rw [hlow]
      have hbound := (splineDirectIter_upper_ge hq v hbins hremR le_rfl).2
      have hc_np : (w : ℝ) / (1000 * (CaiChenCore.occFact v : ℝ)) ≤ 0 := by
        have hwR : (w : ℝ) ≤ 0 := by exact_mod_cast (not_lt.mp hw)
        exact div_nonpos_of_nonpos_of_nonneg hwR (by positivity)
      have hc_ge : -1 ≤ (w : ℝ) / (1000 * (CaiChenCore.occFact v : ℝ)) := (abs_le.mp hcoeff_abs).1
      have h1 := mul_le_mul_of_nonpos_left hbound hc_np
      nlinarith
  have hsum_le : ∀ (ls : List CaiChenCoarse.Row),
      (∀ r ∈ ls, (CaiChenCoarse.directRowCert r : ℝ) - directErrUnit ≤ CaiBjsBridge.directRowIntegral r) →
      ((ls.map CaiChenCoarse.directRowCert).sum : ℝ) - (ls.length : ℝ) * directErrUnit ≤
      (ls.map CaiBjsBridge.directRowIntegral).sum := by
    intro ls
    induction ls with
    | nil => intro _; simp
    | cons r rs ih =>
      intro hr
      simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.cast_add, Nat.cast_add, Nat.cast_one]
      have h1 := hr r (by simp)
      have h2 := ih (fun x hx => hr x (by simp [hx]))
      linarith
  have htot := hsum_le CaiChenCoarse.table hrow
  rw [table_length] at htot
  have hloss : ((35 : ℕ) : ℝ) * directErrUnit = 1 / 63504 := by
    push_cast; exact thirtyfive_mul_directErrUnit
  rw [hloss] at htot
  exact htot

/-! ### 6. Switching integral upper bound -/

private lemma bin2_eq_choose (a : ℕ) : CaiChenCoarse.bin2 a = Nat.choose a 2 := by
  unfold CaiChenCoarse.bin2
  exact (Nat.choose_two_right a).symm

private lemma bin3_eq_choose (a : ℕ) : CaiChenCoarse.bin3 a = Nat.choose a 3 := by
  unfold CaiChenCoarse.bin3
  have h := Nat.descFactorial_eq_factorial_mul_choose a 3
  have h6 : 6 * Nat.choose a 3 = a * (a - 1) * (a - 2) := by
    simpa [Nat.descFactorial_succ, Nat.factorial, mul_assoc, mul_comm, mul_left_comm] using h.symm
  omega

private lemma cost_eq_weightMilli (v : List ℕ) :
    CaiChenCoarse.cost v = CaiChenCore.weightMilli v := by
  unfold CaiChenCoarse.cost CaiChenCore.weightMilli
  simp only [CaiChenCoarse.table, CaiChenCore.weightTable, List.foldl_cons, List.foldl_nil,
    CaiChenCoarse.markWays, CaiChenCore.markWaysList, List.range_succ, List.range_zero,
    bin2_eq_choose, bin3_eq_choose]
  cases v.contains 0 <;> simp

private lemma prod_factorial_dvd_factorial_sum (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).foldl (fun acc i => acc * Nat.factorial (f i)) 1) ∣
      Nat.factorial ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.map_append, List.sum_append]
    simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    exact dvd_trans (Nat.mul_dvd_mul_right ih (Nat.factorial (f n)))
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private lemma sum_count_eq_length (v : List ℕ) (hv : ∀ x ∈ v, x < 9) :
    ((List.range 9).map (fun i => v.count i)).sum = v.length := by
  induction v with
  | nil => decide
  | cons a t ih =>
    have ha : a < 9 := hv a (by simp)
    have ht := ih (fun x hx => hv x (by simp [hx]))
    have hsplit : ∀ (ls : List ℕ),
        (ls.map (fun i => (a :: t).count i)).sum =
          (ls.map (fun i => t.count i)).sum + (ls.map (fun i => if a == i then 1 else 0)).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons x xs ihx =>
        simp only [List.map_cons, List.sum_cons]
        rw [ihx, List.count_cons]
        omega
    rw [hsplit, ht, List.length_cons]
    have h1 : ((List.range 9).map (fun i => if a == i then 1 else 0)).sum = 1 := by
      interval_cases a <;> decide
    omega

private lemma mf_dvd_fact (v : List ℕ) (hv : ∀ x ∈ v, x < 9) :
    CaiChenCoarse.mf v ∣ CaiChenCoarse.fact v.length := by
  rw [mf_eq_occFact, CaiChenCoarse.fact_eq_factorial, ← sum_count_eq_length v hv]
  exact prod_factorial_dvd_factorial_sum (fun i => v.count i) 9

private lemma validBoxes_eq_switchOccsOfRank (k : ℕ) :
    CaiChenCoarse.validBoxes k = CaiChenCore.switchOccsOfRank k := by
  have haux : ∀ m j lo hi acc,
      CaiChenCoarse.validBoxesAux m j lo hi acc = CaiChenCore.genOccsAux m j lo hi acc := by
    intro m
    induction m with
    | zero => intros; rfl
    | succ m ih =>
      intro j lo hi acc
      unfold CaiChenCoarse.validBoxesAux CaiChenCore.genOccsAux
      congr 1; funext t
      have hcuts : CaiChenCoarse.cuts = CaiChenCore.cutsNat := rfl
      simp only [hcuts]
      split_ifs
      · exact ih _ _ _ _
      · rfl
  exact haux k 0 0 0 []

private lemma validBoxes_mem_lt_nine (k : ℕ) :
    ∀ v ∈ CaiChenCoarse.validBoxes k, ∀ x ∈ v, x < 9 := by
  have haux : ∀ m j lo hi acc v,
      (∀ x ∈ acc, x < 9) → v ∈ CaiChenCoarse.validBoxesAux m j lo hi acc → ∀ x ∈ v, x < 9 := by
    intro m
    induction m with
    | zero =>
      intro j lo hi acc v hacc hv
      unfold CaiChenCoarse.validBoxesAux at hv
      split_ifs at hv
      · simp only [List.mem_singleton] at hv
        subst hv
        intro x hx
        exact hacc x (List.mem_reverse.mp hx)
      · simp at hv
    | succ m ih =>
      intro j lo hi acc v hacc hv
      unfold CaiChenCoarse.validBoxesAux at hv
      rw [List.mem_flatMap] at hv
      rcases hv with ⟨t, ht, hmem⟩
      dsimp only at hmem
      split_ifs at hmem
      · have ht_lt : t < 9 - j := List.mem_range.mp ht
        refine ih (j + t) _ _ ((j + t) :: acc) v (fun x hx => ?_) hmem
        rcases List.mem_cons.mp hx with rfl | hxm
        · omega
        · exact hacc x hxm
      · simp at hmem
  intro v hv
  exact haux k 0 0 0 [] v (fun _ h => by simp at h) hv

/-- Truncated cut endpoint `(cutAt i / 9) * 9 / 1000` (truncates only bin 8 top `1 ↦ 999 / 1000`). -/
noncomputable def truncCutR (i : ℕ) : ℝ :=
  ((CaiChenCoarse.cutAt i / 9 : ℕ) : ℝ) * (9 / 1000 : ℝ)

private lemma cutAt_div9_props {i : ℕ} (hi : i < 9) :
    9 * (CaiChenCoarse.cutAt i / 9) = CaiChenCoarse.cutAt i ∧
    0 < CaiChenCoarse.cutAt i / 9 ∧
    CaiChenCoarse.cutAt i / 9 < CaiChenCoarse.cutAt (i + 1) / 9 ∧
    (i < 8 → 9 * (CaiChenCoarse.cutAt (i + 1) / 9) = CaiChenCoarse.cutAt (i + 1)) := by
  interval_cases i <;> decide

private lemma truncCutR_eq_cutR {i : ℕ} (hi : i < 9) : truncCutR i = CaiChenCore.cutR i := by
  have hp := cutAt_div9_props hi
  unfold truncCutR CaiChenCore.cutR CaiChenCore.cutRat
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, cutsNat_getD_eq_cutAt]
  have hR : (CaiChenCoarse.cutAt i : ℝ) = ((CaiChenCoarse.cutAt i / 9 : ℕ) : ℝ) * 9 := by
    have : CaiChenCoarse.cutAt i = (CaiChenCoarse.cutAt i / 9) * 9 := by omega
    exact_mod_cast this
  rw [hR]; ring

private lemma truncCutR_succ_le_cutR {i : ℕ} (hi : i < 9) :
    truncCutR (i + 1) ≤ CaiChenCore.cutR (i + 1) ∧
    (i = 8 → truncCutR (i + 1) = 999 / 1000) ∧
    (i < 8 → truncCutR (i + 1) = CaiChenCore.cutR (i + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold truncCutR CaiChenCore.cutR CaiChenCore.cutRat
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, cutsNat_getD_eq_cutAt]
    have hnat : CaiChenCoarse.cutAt (i + 1) / 9 * 9 ≤ CaiChenCoarse.cutAt (i + 1) := Nat.div_mul_le_self _ _
    have hR : ((CaiChenCoarse.cutAt (i + 1) / 9 : ℕ) : ℝ) * 9 ≤ (CaiChenCoarse.cutAt (i + 1) : ℝ) := by
      exact_mod_cast hnat
    linarith
  · intro h8; subst h8; unfold truncCutR CaiChenCoarse.cutAt CaiChenCoarse.cuts; norm_num
  · intro hlt; exact truncCutR_eq_cutR (by omega)

/-- Truncated switching slice integral (cuts bin 8 at `999 / 1000`). -/
noncomputable def switchSliceTrunc : List ℕ → ℝ → ℝ
  | [], _ => 0
  | [i], rem =>
      if truncCutR i ≤ rem ∧ rem ≤ truncCutR (i + 1) then 1 / rem else 0
  | i :: rest, rem =>
      ∫ x in truncCutR i..truncCutR (i + 1), (1 / x) * switchSliceTrunc rest (rem - x)

private lemma switchSliceIntegral_eq_zero_of_lt (v : List ℕ) {rem : ℝ}
    (h : rem < (v.length : ℝ) * (63 / 1000 : ℝ)) :
    CaiBjsBridge.switchSliceIntegral v rem = 0 := by
  induction v generalizing rem with
  | nil => rfl
  | cons i rest ih =>
    cases rest with
    | nil =>
      simp only [CaiBjsBridge.switchSliceIntegral, List.length_singleton, Nat.cast_one, one_mul] at h ⊢
      have hge := CaiChenCore.cutR_ge_t0 i
      unfold CaiChenCore.t0 at hge
      have hnot : ¬ (CaiChenCore.cutR i ≤ rem ∧ rem ≤ CaiChenCore.cutR (i + 1)) := by
        intro h1; linarith [h1.1]
      simp [hnot]
    | cons j rest2 =>
      unfold CaiBjsBridge.switchSliceIntegral
      have hz : ∫ x in CaiChenCore.cutR i..CaiChenCore.cutR (i + 1),
            (1 / x) * CaiBjsBridge.switchSliceIntegral (j :: rest2) (rem - x) =
          ∫ _ in CaiChenCore.cutR i..CaiChenCore.cutR (i + 1), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        have hlt : CaiChenCore.cutR i ≤ CaiChenCore.cutR (i + 1) := by
          rcases lt_or_ge i 9 with hi9 | hi9
          · exact (CaiChenCore.cutR_lt_succ hi9).le
          · unfold CaiChenCore.cutR CaiChenCore.cutRat CaiChenCore.cutsNat
            have h1 : [63, 81, 117, 153, 189, 225, 261, 297, 333, 1000].getD i 1000 = 1000 := by
              cases i with
              | zero => omega
              | succ n =>
                match n with
                | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega
                | 8 => rfl
                | m + 9 => simp [List.getD]
            have h2 : [63, 81, 117, 153, 189, 225, 261, 297, 333, 1000].getD (i + 1) 1000 = 1000 := by
              have hlen : [63, 81, 117, 153, 189, 225, 261, 297, 333, 1000].length ≤ i + 1 := by
                simp; omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]; rfl
            rw [h1, h2]
        rw [Set.uIcc_of_le hlt] at hx
        have hge := CaiChenCore.cutR_ge_t0 i
        unfold CaiChenCore.t0 at hge
        have hlen : ((i :: j :: rest2).length : ℝ) = ((j :: rest2).length : ℝ) + 1 := by
          simp
        rw [hlen] at h
        rw [ih (by linarith [hx.1]), mul_zero]
      rw [hz, intervalIntegral.integral_zero]

private lemma switchSliceIntegral_eq_trunc (v : List ℕ) (hne : v ≠ [])
    (hv : ∀ x ∈ v, x < 9) {rem : ℝ}
    (hrem : rem ≤ 999 / 1000 + ((v.length - 1 : ℕ) : ℝ) * (63 / 1000 : ℝ)) :
    CaiBjsBridge.switchSliceIntegral v rem = switchSliceTrunc v rem := by
  induction v generalizing rem with
  | nil => exact absurd rfl hne
  | cons i rest ih =>
    have hi : i < 9 := hv i (by simp)
    have ht1 := truncCutR_eq_cutR hi
    have ht2 := truncCutR_succ_le_cutR hi
    cases rest with
    | nil =>
      simp only [List.length_singleton, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] at hrem
      unfold CaiBjsBridge.switchSliceIntegral switchSliceTrunc
      rw [ht1]
      by_cases hi8 : i < 8
      · rw [ht2.2.2 hi8]
      · have heq8 : i = 8 := by omega
        rw [ht2.2.1 heq8]
        have hc9 : CaiChenCore.cutR (i + 1) = 1 := by rw [heq8]; exact CaiChenCore.cutR_nine
        rw [hc9]
        have h1 : rem ≤ 1 := by linarith
        simp [hrem, h1]
    | cons j rest2 =>
      unfold CaiBjsBridge.switchSliceIntegral switchSliceTrunc
      rw [ht1]
      have hrest_v : ∀ x ∈ j :: rest2, x < 9 := fun x hx => hv x (by simp [hx])
      have hcongr : ∀ x ∈ Set.uIcc (CaiChenCore.cutR i) (truncCutR (i + 1)),
          CaiBjsBridge.switchSliceIntegral (j :: rest2) (rem - x) =
            switchSliceTrunc (j :: rest2) (rem - x) := by
        intro x hx
        have hle : CaiChenCore.cutR i ≤ truncCutR (i + 1) := by
          rw [← ht1]
          have hp := cutAt_div9_props hi
          unfold truncCutR
          have hR : ((CaiChenCoarse.cutAt i / 9 : ℕ) : ℝ) ≤ ((CaiChenCoarse.cutAt (i + 1) / 9 : ℕ) : ℝ) := by
            exact_mod_cast hp.2.2.1.le
          linarith
        rw [Set.uIcc_of_le hle] at hx
        have hx63 : 63 / 1000 ≤ x := by
          have := CaiChenCore.cutR_ge_t0 i
          unfold CaiChenCore.t0 at this
          linarith [hx.1]
        have hsub_len : (((i :: j :: rest2).length - 1 : ℕ) : ℝ) =
            (((j :: rest2).length - 1 : ℕ) : ℝ) + 1 := by
          simp
        rw [hsub_len] at hrem
        exact ih (List.cons_ne_nil j rest2) hrest_v (by linarith)
      by_cases hi8 : i < 8
      · rw [ht2.2.2 hi8]
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [hcongr x (by rwa [ht2.2.2 hi8])]
      · have heq8 : i = 8 := by omega
        have ht8 := ht2.2.1 heq8
        have hc9 : CaiChenCore.cutR (i + 1) = 1 := by rw [heq8]; exact CaiChenCore.cutR_nine
        have htail_zero : ∀ x ∈ Set.Ioc (truncCutR (i + 1)) (CaiChenCore.cutR (i + 1)),
            (1 / x) * CaiBjsBridge.switchSliceIntegral (j :: rest2) (rem - x) = 0 := by
          intro x hx
          have hsub_len : (((i :: j :: rest2).length - 1 : ℕ) : ℝ) = ((j :: rest2).length : ℝ) := by
            simp
          rw [hsub_len] at hrem
          rw [ht8] at hx
          rw [switchSliceIntegral_eq_zero_of_lt (j :: rest2) (by linarith [hx.1]), mul_zero]
        have hsplit : ∫ x in CaiChenCore.cutR i..CaiChenCore.cutR (i + 1),
              (1 / x) * CaiBjsBridge.switchSliceIntegral (j :: rest2) (rem - x) =
            ∫ x in CaiChenCore.cutR i..truncCutR (i + 1),
              (1 / x) * CaiBjsBridge.switchSliceIntegral (j :: rest2) (rem - x) := by
          have hle1 : CaiChenCore.cutR i ≤ truncCutR (i + 1) := by
            rw [ht8, heq8]; unfold CaiChenCore.cutR CaiChenCore.cutRat CaiChenCore.cutsNat; norm_num
          have hle2 : truncCutR (i + 1) ≤ CaiChenCore.cutR (i + 1) := ht2.1
          rw [intervalIntegral.integral_of_le (hle1.trans hle2), intervalIntegral.integral_of_le hle1]
          have hunion : Set.Ioc (CaiChenCore.cutR i) (CaiChenCore.cutR (i + 1)) =
              Set.Ioc (CaiChenCore.cutR i) (truncCutR (i + 1)) ∪
              Set.Ioc (truncCutR (i + 1)) (CaiChenCore.cutR (i + 1)) :=
            (Set.Ioc_union_Ioc_eq_Ioc hle1 hle2).symm
          rw [hunion]
          have hdisj : Disjoint (Set.Ioc (CaiChenCore.cutR i) (truncCutR (i + 1)))
              (Set.Ioc (truncCutR (i + 1)) (CaiChenCore.cutR (i + 1))) :=
            Set.Ioc_disjoint_Ioc_of_le le_rfl
          have hzero_on : Set.EqOn
              (fun x => (1 / x) * CaiBjsBridge.switchSliceIntegral (j :: rest2) (rem - x))
              (fun _ => 0) (Set.Ioc (truncCutR (i + 1)) (CaiChenCore.cutR (i + 1))) :=
            fun x hx => htail_zero x hx
          have hzero_int : ∫ x in Set.Ioc (truncCutR (i + 1)) (CaiChenCore.cutR (i + 1)),
              (1 / x) * CaiBjsBridge.switchSliceIntegral (j :: rest2) (rem - x) = 0 := by
            rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hzero_on,
              MeasureTheory.integral_zero]
          have hint2 : IntegrableOn
              (fun x => (1 / x) * CaiBjsBridge.switchSliceIntegral (j :: rest2) (rem - x))
              (Set.Ioc (truncCutR (i + 1)) (CaiChenCore.cutR (i + 1))) volume :=
            (integrableOn_zero).congr_fun hzero_on.symm measurableSet_Ioc
          by_cases hint1 : IntegrableOn
              (fun x => (1 / x) * CaiBjsBridge.switchSliceIntegral (j :: rest2) (rem - x))
              (Set.Ioc (CaiChenCore.cutR i) (truncCutR (i + 1))) volume
          · rw [MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hint1 hint2, hzero_int, add_zero]
          · have hnot : ¬ IntegrableOn
                (fun x => (1 / x) * CaiBjsBridge.switchSliceIntegral (j :: rest2) (rem - x))
                (Set.Ioc (CaiChenCore.cutR i) (truncCutR (i + 1)) ∪
                 Set.Ioc (truncCutR (i + 1)) (CaiChenCore.cutR (i + 1))) volume := fun h =>
              hint1 (h.mono_set Set.subset_union_left)
            rw [MeasureTheory.integral_undef hnot, MeasureTheory.integral_undef hint1]
        rw [hsplit]
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [hcongr x hx]

/-- Scaled truncated switching slice integral `(9 / 1000) * switchSliceTrunc v ((9 / 1000) * y)`. -/
noncomputable def scaledSwitchTrunc (v : List ℕ) (y : ℝ) : ℝ :=
  (9 / 1000 : ℝ) * switchSliceTrunc v ((9 / 1000 : ℝ) * y)

private lemma scaledSwitchTrunc_singleton (i : ℕ) (y : ℝ) :
    scaledSwitchTrunc [i] y =
      if ((CaiChenCoarse.cutAt i / 9 : ℕ) : ℝ) ≤ y ∧ y ≤ ((CaiChenCoarse.cutAt (i + 1) / 9 : ℕ) : ℝ)
      then 1 / y else 0 := by
  unfold scaledSwitchTrunc switchSliceTrunc truncCutR
  have h9 : (0 : ℝ) < 9 / 1000 := by norm_num
  have hiff : ((CaiChenCoarse.cutAt i / 9 : ℕ) : ℝ) * (9 / 1000 : ℝ) ≤ (9 / 1000 : ℝ) * y ∧
      (9 / 1000 : ℝ) * y ≤ ((CaiChenCoarse.cutAt (i + 1) / 9 : ℕ) : ℝ) * (9 / 1000 : ℝ) ↔
      ((CaiChenCoarse.cutAt i / 9 : ℕ) : ℝ) ≤ y ∧ y ≤ ((CaiChenCoarse.cutAt (i + 1) / 9 : ℕ) : ℝ) := by
    constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩)
  simp only [hiff]
  split_ifs
  · field_simp [h9.ne']
  · ring

private lemma scaledSwitchTrunc_cons (i : ℕ) {rest : List ℕ} (hne : rest ≠ []) (y : ℝ) :
    scaledSwitchTrunc (i :: rest) y =
      ∫ u in ((CaiChenCoarse.cutAt i / 9 : ℕ) : ℝ)..((CaiChenCoarse.cutAt (i + 1) / 9 : ℕ) : ℝ),
        (1 / u) * scaledSwitchTrunc rest (y - u) := by
  cases rest with
  | nil => exact absurd rfl hne
  | cons j rest2 =>
    conv_lhs => unfold scaledSwitchTrunc switchSliceTrunc
    unfold truncCutR
    have hc0 : (9 / 1000 : ℝ) ≠ 0 := by norm_num
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun x : ℝ => (1 / x) * switchSliceTrunc (j :: rest2) ((9 / 1000 : ℝ) * y - x))
      (a := ((CaiChenCoarse.cutAt i / 9 : ℕ) : ℝ))
      (b := ((CaiChenCoarse.cutAt (i + 1) / 9 : ℕ) : ℝ))
      (c := (9 / 1000 : ℝ)) hc0
    have hcomm1 : ((CaiChenCoarse.cutAt i / 9 : ℕ) : ℝ) * (9 / 1000 : ℝ) =
        (9 / 1000 : ℝ) * ((CaiChenCoarse.cutAt i / 9 : ℕ) : ℝ) := mul_comm _ _
    have hcomm2 : ((CaiChenCoarse.cutAt (i + 1) / 9 : ℕ) : ℝ) * (9 / 1000 : ℝ) =
        (9 / 1000 : ℝ) * ((CaiChenCoarse.cutAt (i + 1) / 9 : ℕ) : ℝ) := mul_comm _ _
    rw [hcomm1, hcomm2]
    have hsmul : (9 / 1000 : ℝ) * ((9 / 1000 : ℝ) *
        ∫ u in ((CaiChenCoarse.cutAt i / 9 : ℕ) : ℝ)..((CaiChenCoarse.cutAt (i + 1) / 9 : ℕ) : ℝ),
          (1 / ((9 / 1000 : ℝ) * u)) *
          switchSliceTrunc (j :: rest2) ((9 / 1000 : ℝ) * y - (9 / 1000 : ℝ) * u)) =
        ∫ u in ((CaiChenCoarse.cutAt i / 9 : ℕ) : ℝ)..((CaiChenCoarse.cutAt (i + 1) / 9 : ℕ) : ℝ),
          (1 / u) * scaledSwitchTrunc (j :: rest2) (y - u) := by
      rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      unfold scaledSwitchTrunc
      have hsub : (9 / 1000 : ℝ) * y - (9 / 1000 : ℝ) * u = (9 / 1000 : ℝ) * (y - u) := by ring
      rw [hsub]
      field_simp [hc0]
    rw [← hsmul, hcomp, smul_eq_mul, mul_inv_cancel_left₀ hc0]

private lemma scaledSwitchTrunc_reg (v : List ℕ) (hne : v ≠ []) (hv : ∀ x ∈ v, x < 9) :
    Measurable (scaledSwitchTrunc v) ∧
    (∀ y, 0 ≤ scaledSwitchTrunc v y) ∧
    ∃ M : ℝ, ∀ y, scaledSwitchTrunc v y ≤ M := by
  induction v with
  | nil => exact absurd rfl hne
  | cons i rest ih =>
    have hi : i < 9 := hv i (by simp)
    have hp := cutAt_div9_props hi
    set L : ℕ := CaiChenCoarse.cutAt i / 9
    set U : ℕ := CaiChenCoarse.cutAt (i + 1) / 9
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hp.2.1
    have hLU : (L : ℝ) ≤ (U : ℝ) := by exact_mod_cast hp.2.2.1.le
    cases rest with
    | nil =>
      have heq : scaledSwitchTrunc [i] = fun y => if (L : ℝ) ≤ y ∧ y ≤ (U : ℝ) then 1 / y else 0 := by
        funext y; exact scaledSwitchTrunc_singleton i y
      rw [heq]
      refine ⟨?_, ?_, ⟨1 / (L : ℝ), ?_⟩⟩
      · refine Measurable.ite ?_ (measurable_const.div measurable_id) measurable_const
        exact measurableSet_Icc
      · intro y
        dsimp only
        split_ifs with h
        · have hy : 0 < y := lt_of_lt_of_le hL_pos h.1
          positivity
        · exact le_rfl
      · intro y
        dsimp only
        split_ifs with h
        · exact one_div_le_one_div_of_le hL_pos h.1
        · positivity
    | cons j rest2 =>
      have hrest := ih (List.cons_ne_nil j rest2) (fun x hx => hv x (by simp [hx]))
      rcases hrest with ⟨hrm, hrnn, ⟨M, hrM⟩⟩
      have hM_nn : 0 ≤ M := le_trans (hrnn 0) (hrM 0)
      have hmeas : Measurable (scaledSwitchTrunc (i :: j :: rest2)) := by
        have heq : scaledSwitchTrunc (i :: j :: rest2) =
            fun y => ∫ u in Set.Ioc (L : ℝ) (U : ℝ),
              (1 / u) * scaledSwitchTrunc (j :: rest2) (y - u) := by
          funext y
          rw [scaledSwitchTrunc_cons i (List.cons_ne_nil j rest2) y,
              intervalIntegral.integral_of_le hLU]
        rw [heq]
        have hsm : StronglyMeasurable (fun p : ℝ × ℝ =>
            (1 / p.2) * scaledSwitchTrunc (j :: rest2) (p.1 - p.2)) :=
          ((measurable_const.div measurable_snd).mul
            (hrm.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
        exact (hsm.integral_prod_right (ν := volume.restrict (Set.Ioc (L : ℝ) (U : ℝ)))).measurable
      refine ⟨hmeas, ?_, ⟨((U : ℝ) - (L : ℝ)) * ((1 / (L : ℝ)) * M), ?_⟩⟩
      · intro y
        rw [scaledSwitchTrunc_cons i (List.cons_ne_nil j rest2) y]
        refine intervalIntegral.integral_nonneg hLU fun u hu => ?_
        have hu_pos : 0 < u := lt_of_lt_of_le hL_pos hu.1
        exact mul_nonneg (by positivity) (hrnn _)
      · intro y
        rw [scaledSwitchTrunc_cons i (List.cons_ne_nil j rest2) y]
        have hi_lhs : IntervalIntegrable
            (fun u => (1 / u) * scaledSwitchTrunc (j :: rest2) (y - u)) volume (L : ℝ) (U : ℝ) := by
          refine intervalIntegrable_of_measurable_bdd ?_ ?_
          · exact (measurable_const.div measurable_id).mul (hrm.comp (measurable_const.sub measurable_id))
          · refine ⟨(1 / (L : ℝ)) * M, fun u hu => ?_⟩
            rw [Set.uIcc_of_le hLU] at hu
            have hu_pos : 0 < u := lt_of_lt_of_le hL_pos hu.1
            rw [abs_mul, abs_of_pos (one_div_pos.mpr hu_pos), abs_of_nonneg (hrnn _)]
            exact mul_le_mul (one_div_le_one_div_of_le hL_pos hu.1) (hrM _) (hrnn _) (by positivity)
        have hmono : ∫ u in (L : ℝ)..(U : ℝ), (1 / u) * scaledSwitchTrunc (j :: rest2) (y - u) ≤
            ∫ _ in (L : ℝ)..(U : ℝ), ((1 / (L : ℝ)) * M) := by
          refine intervalIntegral.integral_mono_on hLU hi_lhs intervalIntegrable_const fun u hu =>
            mul_le_mul (one_div_le_one_div_of_le hL_pos hu.1) (hrM _) (hrnn _) (by positivity)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        exact hmono

private lemma splineSwitch_cons {i : ℕ} (hi : i < 9) {rest : List ℕ} (hne : rest ≠ [])
    {y : ℝ} (hy0 : 0 ≤ y) (hyY : y ≤ 1000 / 9) :
    evalSplineK ((i :: rest).length) (CaiChenCoarse.boxPoly (i :: rest)) y /
        (CaiChenCoarse.precision : ℝ) ^ (i :: rest).length =
      ∫ u in ((CaiChenCoarse.cutAt i / 9 : ℕ) : ℝ)..((CaiChenCoarse.cutAt (i + 1) / 9 : ℕ) : ℝ),
        (evalSplineK 1 (CaiChenCoarse.recip 9 i false) u / (CaiChenCoarse.precision : ℝ)) *
        (evalSplineK rest.length (CaiChenCoarse.boxPoly rest) (y - u) /
          (CaiChenCoarse.precision : ℝ) ^ rest.length) := by
  have hp := cutAt_div9_props hi
  unfold CaiChenCoarse.boxPoly
  have hmap : ∀ (vs : List ℕ),
      vs.foldl (fun p j => CaiChenCoarse.convList p (CaiChenCoarse.recip 9 j false) 1000 9) CaiChenCoarse.initPoly =
      (vs.map (fun j => CaiChenCoarse.recip 9 j false)).foldl
        (fun p f => CaiChenCoarse.convList p f 1000 9) CaiChenCoarse.initPoly := by
    intro vs
    rw [List.foldl_map]
  rw [hmap (i :: rest), List.map_cons]
  have hcons := evalSplineR_foldl_convList_cons
    (fun deg j => truncPow ((i :: rest).length + deg - 1) j y)
    (CaiChenCoarse.recip 9 i false)
    (rest.map (fun j => CaiChenCoarse.recip 9 j false)) 1000 9
  unfold evalSplineK
  rw [hcons, ← hmap rest]
  have hrpos : 1 ≤ rest.length := List.length_pos_iff.mpr hne
  have hconv := evalSplineK_convList_recip (k := rest.length) (A := 1000) (B := 9)
    hrpos (by norm_num) hp.2.2.1 false
    (rest.foldl (fun p j => CaiChenCoarse.convList p (CaiChenCoarse.recip 9 j false) 1000 9) CaiChenCoarse.initPoly)
    hy0 (by push_cast; linarith)
  unfold evalSplineK at hconv
  simp only [List.length_cons]
  rw [hconv, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [pow_succ']
  ring

private lemma scaledSwitchTrunc_le_spline (v : List ℕ) (hlen : 2 ≤ v.length)
    (hv : ∀ x ∈ v, x < 9) {y : ℝ} (hy0 : 0 ≤ y) (hyY : y ≤ 1000 / 9) :
    scaledSwitchTrunc v y ≤
      evalSplineK v.length (CaiChenCoarse.boxPoly v) y / (CaiChenCoarse.precision : ℝ) ^ v.length := by
  induction v generalizing y with
  | nil => simp at hlen
  | cons i rest ih =>
    have hi : i < 9 := hv i (by simp)
    have hrest_v : ∀ x ∈ rest, x < 9 := fun x hx => hv x (by simp [hx])
    have hp := cutAt_div9_props hi
    set L : ℕ := CaiChenCoarse.cutAt i / 9
    set U : ℕ := CaiChenCoarse.cutAt (i + 1) / 9
    have hLU : (L : ℝ) ≤ (U : ℝ) := by exact_mod_cast hp.2.2.1.le
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hp.2.1
    cases rest with
    | nil => simp at hlen
    | cons j rest2 =>
      rw [scaledSwitchTrunc_cons i (List.cons_ne_nil j rest2) y,
          splineSwitch_cons hi (List.cons_ne_nil j rest2) hy0 hyY]
      have hreg := scaledSwitchTrunc_reg (j :: rest2) (List.cons_ne_nil j rest2) hrest_v
      rcases hreg with ⟨hrm, hrnn, ⟨M, hrM⟩⟩
      have hi_lhs : IntervalIntegrable
          (fun u => (1 / u) * scaledSwitchTrunc (j :: rest2) (y - u)) volume (L : ℝ) (U : ℝ) := by
        refine intervalIntegrable_of_measurable_bdd ?_ ?_
        · exact (measurable_const.div measurable_id).mul (hrm.comp (measurable_const.sub measurable_id))
        · refine ⟨(1 / (L : ℝ)) * max M 0, fun u hu => ?_⟩
          rw [Set.uIcc_of_le hLU] at hu
          have hu_pos : 0 < u := lt_of_lt_of_le hL_pos hu.1
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hu_pos), abs_of_nonneg (hrnn _)]
          exact mul_le_mul (one_div_le_one_div_of_le hL_pos hu.1)
            ((hrM _).trans (le_max_left _ _)) (hrnn _) (by positivity)
      have hi_rhs : IntervalIntegrable (fun u =>
          (evalSplineK 1 (CaiChenCoarse.recip 9 i false) u / (CaiChenCoarse.precision : ℝ)) *
          (evalSplineK (j :: rest2).length (CaiChenCoarse.boxPoly (j :: rest2)) (y - u) /
            (CaiChenCoarse.precision : ℝ) ^ (j :: rest2).length)) volume (L : ℝ) (U : ℝ) := by
        have hm := intervalIntegrable_evalSplineK_mul 1 (j :: rest2).length
          (CaiChenCoarse.recip 9 i false) (CaiChenCoarse.boxPoly (j :: rest2)) y (L : ℝ) (U : ℝ)
        exact intervalIntegrable_eq
          (hm.div_const ((CaiChenCoarse.precision : ℝ) *
            (CaiChenCoarse.precision : ℝ) ^ (j :: rest2).length))
          (fun u => by ring)
      cases rest2 with
      | nil =>
        have hj : j < 9 := hrest_v j (by simp)
        have hpj := cutAt_div9_props hj
        set Lj : ℕ := CaiChenCoarse.cutAt j / 9
        set Uj : ℕ := CaiChenCoarse.cutAt (j + 1) / 9
        have hpt : (fun u => (1 / u) * scaledSwitchTrunc [j] (y - u))
            ≤ᵐ[volume.restrict (Set.Icc (L : ℝ) (U : ℝ))]
            (fun u =>
              (evalSplineK 1 (CaiChenCoarse.recip 9 i false) u / (CaiChenCoarse.precision : ℝ)) *
              (evalSplineK ([j]).length (CaiChenCoarse.boxPoly [j]) (y - u) /
                (CaiChenCoarse.precision : ℝ) ^ ([j]).length)) := by
          show ∀ᵐ u ∂volume.restrict (Set.Icc (L : ℝ) (U : ℝ)), _
          rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
          have hneL : ∀ᵐ u ∂volume, u ≠ (L : ℝ) := by rw [ae_iff]; simp
          have hne_ae : ∀ᵐ u ∂volume, u ≠ y - (Lj : ℝ) := by
            rw [ae_iff]; simp
          filter_upwards [hneL, hne_ae] with u hneL1 hne hu
          have hu1 : (L : ℝ) < u := lt_of_le_of_ne hu.1 hneL1.symm
          have hrec_i := recip_upper_ge hp.2.1 hu1 hu.2
          have hbox1 : evalSplineK 1 (CaiChenCoarse.boxPoly [j]) (y - u) =
              evalSplineK 1 (CaiChenCoarse.recip 9 j false) (y - u) := by
            unfold CaiChenCoarse.boxPoly
            simp only [List.foldl_cons, List.foldl_nil]
            exact evalSplineK_convList_initPoly (A := 1000) (B := 9) (by norm_num) _
              (by push_cast; linarith [hu.1])
          simp only [List.length_singleton]
          rw [hbox1, pow_one, scaledSwitchTrunc_singleton]
          split_ifs with hmem
          · have hlt_j : (Lj : ℝ) < y - u := by
              refine lt_of_le_of_ne hmem.1 ?_
              intro heq; exact hne (by linarith)
            have hrec_j := recip_upper_ge hpj.2.1 hlt_j hmem.2
            have hyu_pos : 0 < y - u := lt_trans (by exact_mod_cast hpj.2.1) hlt_j
            exact mul_le_mul hrec_i hrec_j (by positivity) (recip_nonneg 9 i false u)
          · rw [mul_zero]
            exact mul_nonneg (recip_nonneg 9 i false u) (recip_nonneg 9 j false (y - u))
        exact intervalIntegral.integral_mono_ae_restrict hLU hi_lhs hi_rhs hpt
      | cons k rest3 =>
        have hpt : (fun u => (1 / u) * scaledSwitchTrunc (j :: k :: rest3) (y - u))
            ≤ᵐ[volume.restrict (Set.Icc (L : ℝ) (U : ℝ))]
            (fun u =>
              (evalSplineK 1 (CaiChenCoarse.recip 9 i false) u / (CaiChenCoarse.precision : ℝ)) *
              (evalSplineK (j :: k :: rest3).length (CaiChenCoarse.boxPoly (j :: k :: rest3)) (y - u) /
                (CaiChenCoarse.precision : ℝ) ^ (j :: k :: rest3).length)) := by
          show ∀ᵐ u ∂volume.restrict (Set.Icc (L : ℝ) (U : ℝ)), _
          rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
          have hneL : ∀ᵐ u ∂volume, u ≠ (L : ℝ) := by rw [ae_iff]; simp
          filter_upwards [hneL] with u hneL1 hu
          have hu1 : (L : ℝ) < u := lt_of_le_of_ne hu.1 hneL1.symm
          have hrec_i := recip_upper_ge hp.2.1 hu1 hu.2
          by_cases hyu0 : 0 ≤ y - u
          · have hih := ih (by simp) hrest_v hyu0 (by linarith [hu.1])
            exact mul_le_mul hrec_i hih (hrnn _) (recip_nonneg 9 i false u)
          · have hlt0 : y - u < 0 := lt_of_not_ge hyu0
            have hzero_sc : scaledSwitchTrunc (j :: k :: rest3) (y - u) = 0 := by
              unfold scaledSwitchTrunc
              have hsc0 : switchSliceTrunc (j :: k :: rest3) ((9 / 1000 : ℝ) * (y - u)) = 0 := by
                have hlt_rem : (9 / 1000 : ℝ) * (y - u) <
                    ((j :: k :: rest3).length : ℝ) * (63 / 1000 : ℝ) := by
                  have hlen_pos : (0 : ℝ) ≤ ((j :: k :: rest3).length : ℝ) := Nat.cast_nonneg _
                  nlinarith
                have htr := switchSliceIntegral_eq_trunc (j :: k :: rest3) (List.cons_ne_nil j _)
                  hrest_v (rem := (9 / 1000 : ℝ) * (y - u)) (by
                    have : (0 : ℝ) ≤ (((j :: k :: rest3).length - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
                    linarith)
                rw [← htr]
                exact switchSliceIntegral_eq_zero_of_lt _ hlt_rem
              rw [hsc0, mul_zero]
            have hzero_sp : evalSplineK (j :: k :: rest3).length
                (CaiChenCoarse.boxPoly (j :: k :: rest3)) (y - u) = 0 :=
              evalSplineK_eq_zero_of_nonpos _ _ hlt0.le
            rw [hzero_sc, hzero_sp, zero_div, mul_zero, mul_zero]
        exact intervalIntegral.integral_mono_ae_restrict hLU hi_lhs hi_rhs hpt

theorem realSwitchIntegral_le_switchCert :
    CaiBjsBridge.realSwitchIntegral ≤ (CaiChenCoarse.switchCert : ℝ) := by
  unfold CaiBjsBridge.realSwitchIntegral CaiChenCoarse.switchCert CaiChenCore.allSwitchOccs
  have hθ_eq : (CaiChenCoarse.theta : ℝ) = CaiChenCore.θ := by
    unfold CaiChenCoarse.theta CaiChenCore.θ; rw [Rat.mkRat_eq_div]; norm_num
  have h4θ_pos : 0 < 4 / CaiChenCore.θ := by unfold CaiChenCore.θ; norm_num
  have hbox_le : ∀ (k : ℕ), 3 ≤ k → ∀ v ∈ CaiChenCoarse.validBoxes k,
      (4 / CaiChenCore.θ) * (max (CaiChenCore.weightW v) 0 * CaiBjsBridge.switchOccJ v) ≤
        (CaiChenCoarse.switchBoxCert v : ℝ) := by
    intro k hk3 v hv
    have hv_len : v.length = k := CaiChenCoarse.validBoxes_length k v hv
    have hv_lt9 : ∀ x ∈ v, x < 9 := validBoxes_mem_lt_nine k v hv
    unfold CaiChenCoarse.switchBoxCert CaiChenCoarse.switchBoxInt
    rw [hv_len, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, hθ_eq]
    by_cases hw : 0 < CaiChenCoarse.cost v
    · simp only [hw, ite_true]
      have hW_pos : 0 < CaiChenCore.weightW v := by
        unfold CaiChenCore.weightW
        rw [← cost_eq_weightMilli v]
        have hwR : (0 : ℝ) < (CaiChenCoarse.cost v : ℝ) := by exact_mod_cast hw
        positivity
      rw [max_eq_left hW_pos.le]
      have htr : CaiBjsBridge.switchSliceIntegral v 1 = switchSliceTrunc v 1 := by
        refine switchSliceIntegral_eq_trunc v (List.ne_nil_of_length_pos (by omega)) hv_lt9 ?_
        rw [hv_len]
        have hk3R : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k - 1)
        linarith
      have hsc_eq : CaiBjsBridge.switchSliceIntegral v 1 =
          (1000 / 9 : ℝ) * scaledSwitchTrunc v (1000 / 9) := by
        unfold scaledSwitchTrunc
        have h1 : (9 / 1000 : ℝ) * (1000 / 9 : ℝ) = 1 := by norm_num
        rw [h1, htr]
        ring
      have hsp := scaledSwitchTrunc_le_spline v (by omega) hv_lt9 (by norm_num) le_rfl
      rw [hv_len] at hsp
      have hdeg : SplineDegLe k (CaiChenCoarse.boxPoly v) := by
        unfold CaiChenCoarse.boxPoly
        have hmap : v.foldl (fun p i => CaiChenCoarse.convList p (CaiChenCoarse.recip 9 i false) 1000 9)
              CaiChenCoarse.initPoly =
            (v.map (fun i => CaiChenCoarse.recip 9 i false)).foldl
              (fun p f => CaiChenCoarse.convList p f 1000 9) CaiChenCoarse.initPoly := by
          rw [List.foldl_map]
        rw [hmap]
        have hlen_map : (v.map (fun i => CaiChenCoarse.recip 9 i false)).length = k := by
          rw [List.length_map, hv_len]
        rw [← hlen_map]
        exact splineDegLe_foldl_convList _ (fun f hf => by
          rcases List.mem_map.mp hf with ⟨i, _, rfl⟩; exact splineDegLe_recip 9 i false) 1000 9
      have hdot := dotList_div_eq_evalSplineK (A := 1000) (B := 9) (by omega) (by norm_num) hdeg
      push_cast at hdot
      rw [← hdot] at hsp
      have hdvd : CaiChenCoarse.mf v ∣ CaiChenCoarse.fact k := by
        rw [← hv_len]; exact mf_dvd_fact v hv_lt9
      have hmf_pos : (0 : ℝ) < (CaiChenCoarse.mf v : ℝ) := by
        rw [mf_eq_occFact]; exact_mod_cast CaiChenCore.occFact_pos v
      have hfk_pos : (0 : ℝ) < (CaiChenCoarse.fact k : ℝ) := by
        rw [CaiChenCoarse.fact_eq_factorial]; positivity
      have hdiv_mf : ((CaiChenCoarse.fact k / CaiChenCoarse.mf v : ℕ) : ℝ) / (CaiChenCoarse.fact k : ℝ) =
          1 / (CaiChenCoarse.mf v : ℝ) := by
        rw [Nat.cast_div hdvd hmf_pos.ne']
        field_simp [hmf_pos.ne', hfk_pos.ne']
      have hP_pos : (0 : ℝ) < (CaiChenCoarse.precision : ℝ) := by unfold CaiChenCoarse.precision; norm_num
      have hf2k_pos : (0 : ℝ) < (CaiChenCoarse.fact (2 * k - 1) : ℝ) := by
        rw [CaiChenCoarse.fact_eq_factorial]; positivity
      have hpow9 : (9 : ℝ) ^ (2 * k) = 9 * (9 : ℝ) ^ (2 * k - 1) := by
        have : 2 * k = (2 * k - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      have hrhs_eq :
          ((mkRat (CaiChenCoarse.cost v * Int.ofNat (CaiChenCoarse.fact k / CaiChenCoarse.mf v) *
              CaiChenCoarse.dotList (CaiChenCoarse.boxPoly v) 1000 9 k)
            (CaiChenCoarse.precision ^ k * 9 ^ (2 * k) * CaiChenCoarse.fact (2 * k - 1) *
              CaiChenCoarse.fact k) : ℚ) : ℝ) =
          CaiChenCore.weightW v *
            ((1000 / 9 : ℝ) *
              ((CaiChenCoarse.dotList (CaiChenCoarse.boxPoly v) 1000 9 k : ℝ) /
                ((9 : ℝ) ^ (2 * k - 1) * (CaiChenCoarse.fact (2 * k - 1) : ℝ)) /
                (CaiChenCoarse.precision : ℝ) ^ k) / (CaiChenCore.occFact v : ℝ)) := by
        rw [Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
        unfold CaiChenCore.weightW
        rw [← cost_eq_weightMilli v, ← mf_eq_occFact v]
        simp only [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_ofNat]
        rw [hpow9]
        have h9ne : (9 : ℝ) ^ (2 * k - 1) ≠ 0 := by positivity
        have hPne : (CaiChenCoarse.precision : ℝ) ^ k ≠ 0 := by positivity
        have hmf_eq : ((CaiChenCoarse.fact k / CaiChenCoarse.mf v : ℕ) : ℝ) * (CaiChenCoarse.mf v : ℝ) =
            (CaiChenCoarse.fact k : ℝ) := by
          have := Nat.div_mul_cancel hdvd
          exact_mod_cast this
        field_simp [hmf_pos.ne', hfk_pos.ne', hf2k_pos.ne', h9ne, hPne]
        rw [← hmf_eq]
        ring
      rw [hrhs_eq]
      unfold CaiBjsBridge.switchOccJ
      rw [hsc_eq]
      refine mul_le_mul_of_nonneg_left ?_ h4θ_pos.le
      refine mul_le_mul_of_nonneg_left ?_ hW_pos.le
      refine div_le_div_of_nonneg_right ?_ (by exact_mod_cast (CaiChenCore.occFact_pos v).le)
      exact mul_le_mul_of_nonneg_left hsp (by norm_num)
    · simp only [hw, ite_false]
      have hW_np : CaiChenCore.weightW v ≤ 0 := by
        unfold CaiChenCore.weightW
        rw [← cost_eq_weightMilli v]
        have hwR : (CaiChenCoarse.cost v : ℝ) ≤ 0 := by exact_mod_cast (not_lt.mp hw)
        exact div_nonpos_of_nonpos_of_nonneg hwR (by norm_num)
      rw [max_eq_right hW_np, zero_mul, mul_zero]
      simp [mkRat]
  have hrank_le : ∀ (k : ℕ), 3 ≤ k →
      (4 / CaiChenCore.θ) *
        ((CaiChenCore.switchOccsOfRank k).map
          (fun v => max (CaiChenCore.weightW v) 0 * CaiBjsBridge.switchOccJ v)).sum ≤
      (CaiChenCoarse.switchRankCert k : ℝ) := by
    intro k hk3
    rw [← validBoxes_eq_switchOccsOfRank k, CaiChenCoarse.switchRankCert_eq_sum_boxCert k]
    have haux : ∀ (ls : List (List ℕ)),
        (∀ v ∈ ls, (4 / CaiChenCore.θ) * (max (CaiChenCore.weightW v) 0 * CaiBjsBridge.switchOccJ v) ≤
          (CaiChenCoarse.switchBoxCert v : ℝ)) →
        (4 / CaiChenCore.θ) * (ls.map (fun v => max (CaiChenCore.weightW v) 0 * CaiBjsBridge.switchOccJ v)).sum ≤
          ((ls.map CaiChenCoarse.switchBoxCert).sum : ℝ) := by
      intro ls
      induction ls with
      | nil => intro _; simp
      | cons v vs ih =>
        intro hls
        simp only [List.map_cons, List.sum_cons, Rat.cast_add]
        rw [mul_add]
        exact (add_le_add (hls v (by simp)) (ih fun u hu => hls u (by simp [hu])))
    exact haux (CaiChenCoarse.validBoxes k) (hbox_le k hk3)
  have hflat : ∀ (ns : List ℕ),
      (4 / CaiChenCore.θ) *
        (((ns.flatMap (fun i => CaiChenCore.switchOccsOfRank (3 + i))).map
          (fun v => max (CaiChenCore.weightW v) 0 * CaiBjsBridge.switchOccJ v)).sum) ≤
      ((ns.map (fun i => CaiChenCoarse.switchRankCert (3 + i))).sum : ℝ) := by
    intro ns
    induction ns with
    | nil => simp
    | cons i is ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, Rat.cast_add]
      rw [mul_add]
      exact (add_le_add (hrank_le (3 + i) (by omega)) ih)
  exact hflat (List.range 13)

/-! ### 7. Final positive real margin theorem -/

private lemma margin_ge_combine {d s rD rS : ℝ}
    (hd : d - 1 / 63504 ≤ rD) (hs : rS ≤ s)
    (hm : (41 / 1000 : ℝ) ≤ d - s - 1 / 63504) :
    (41 / 1000 : ℝ) ≤ rD - rS := by
  linarith

/-- Exact real direct-minus-switched margin is at least `41 / 1000` (`> 1 / 25`). -/
theorem real_margin_ge :
    (41 / 1000 : ℝ) ≤ CaiBjsBridge.realDirectIntegral - CaiBjsBridge.realSwitchIntegral := by
  have hd_num : ((3925211964 : ℚ) / 1000000000 : ℝ) ≤ (CaiChenCoarse.directCert : ℝ) := by
    exact_mod_cast CaiChenCoarse.directCert_ge
  have hs_num : (CaiChenCoarse.switchCert : ℝ) ≤ ((3883557368 : ℚ) / 1000000000 : ℝ) := by
    exact_mod_cast CaiChenCoarse.switchCert_le
  have h1 : (3925211964 : ℝ) / 1000000000 ≤ (CaiChenCoarse.directCert : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hd_num
  have h2 : (CaiChenCoarse.switchCert : ℝ) ≤ (3883557368 : ℝ) / 1000000000 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hs_num
  have hD : (3925211964 : ℝ) / 1000000000 - 1 / 63504 ≤ CaiBjsBridge.realDirectIntegral :=
    le_trans (sub_le_sub_right h1 _) directCert_sub_loss_le_realDirectIntegral
  have hS : CaiBjsBridge.realSwitchIntegral ≤ (3883557368 : ℝ) / 1000000000 :=
    le_trans realSwitchIntegral_le_switchCert h2
  exact margin_ge_combine hD hS (by norm_num)

/-- Exact real direct-minus-switched margin is not `≤ 1 / 25` (`¬ (A - B ≤ 1 / 25)`). -/
theorem real_margin_not_le_one_twentyfifth :
    ¬ (CaiBjsBridge.realDirectIntegral - CaiBjsBridge.realSwitchIntegral ≤ (1 / 25 : ℝ)) := by
  intro hle
  have h1 : (41 / 1000 : ℝ) ≤ (1 / 25 : ℝ) := le_trans real_margin_ge hle
  norm_num at h1

/-- Strict real margin `(1 / 25 : ℝ) < x` for any `x = CaiBjsBridge.realDirectIntegral - CaiBjsBridge.realSwitchIntegral`. -/
theorem real_margin_gt_one_twentyfifth_of_eq {x : ℝ}
    (hx : x = CaiBjsBridge.realDirectIntegral - CaiBjsBridge.realSwitchIntegral) :
    (1 / 25 : ℝ) < x := by
  have hge := real_margin_ge
  rw [← hx] at hge
  exact lt_of_lt_of_le (by norm_num : (1 / 25 : ℝ) < 41 / 1000) hge

end CaiCoarseAnalyticBridge

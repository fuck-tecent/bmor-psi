import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.FiniteSingularProductLower
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.KcDeviationAdditiveStructure.P0
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B1
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B2
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B4
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B3d
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B5

namespace KCDevAdd

open Complex Real Finset MeasureTheory Set Filter
open scoped BigOperators Topology Interval Classical

private lemma b6_integrable_finset_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self _ _)).fun_add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma b6_integral_finset_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self _ _)
    have hfs : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      b6_integrable_finset_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1, integral_add hfa hfs, Finset.sum_insert ha,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma b6_intervalIntegrable_sum {ι : Type*} {a b : ℝ} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact intervalIntegrable_const
  | @insert i t hi ih =>
    have h1 : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i t)
    have h2 : IntervalIntegrable (fun x => ∑ j ∈ t, f j x) volume a b :=
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun x => ∑ j ∈ insert i t, f j x) = fun x => f i x + ∑ j ∈ t, f j x := by
      funext x; exact Finset.sum_insert hi
    rw [heq]; exact h1.add h2

private lemma b6_intervalIntegral_finset_sum {ι : Type*} {a b : ℝ} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have h1 : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i t)
    have h2 : IntervalIntegrable (fun x => ∑ j ∈ t, f j x) volume a b :=
      b6_intervalIntegrable_sum t f fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun x => ∑ j ∈ insert i t, f j x) = fun x => f i x + ∑ j ∈ t, f j x := by
      funext x; exact Finset.sum_insert hi
    rw [heq, intervalIntegral.integral_add h1 h2, Finset.sum_insert hi,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma b6_intervalIntegral_eq_haar (a : ℝ) (f : AddCircle (1 : ℝ) → ℝ) :
    (∫ t in a..(a + 1), f (t : AddCircle (1 : ℝ))) =
      ∫ x : AddCircle (1 : ℝ), f x ∂AddCircle.haarAddCircle := by
  have h := fourierCoeff_eq_intervalIntegral (T := (1 : ℝ)) (fun x => (f x : ℂ)) 0 a
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, div_one] at h
  rw [integral_complex_ofReal, intervalIntegral.integral_ofReal] at h
  exact_mod_cast h.symm

private lemma b6_lift_intervalIntegrable (G : AddCircle (1 : ℝ) → ℝ)
    (hG_nn : ∀ x, 0 ≤ G x) (hG_meas : Measurable G) (hG_bdd : ∃ M : ℝ, ∀ x, G x ≤ M)
    (a b : ℝ) : IntervalIntegrable (fun y : ℝ => G (y : AddCircle (1 : ℝ))) volume a b := by
  obtain ⟨M, hM⟩ := hG_bdd
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hmeas : AEStronglyMeasurable (fun y : ℝ => G (y : AddCircle (1 : ℝ)))
      (volume.restrict (Set.uIoc a b)) :=
    (hG_meas.comp (AddCircle.continuous_mk' (1 : ℝ)).measurable).aestronglyMeasurable
  exact intervalIntegrable_iff.mpr
    ((MeasureTheory.MemLp.of_bound hmeas M (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn _)]; exact hM _)).integrable le_rfl)

private lemma b6_multiplicity_bound {β h : ℝ} {k : ℕ} (hk : 1 ≤ k) (hkh : (k : ℝ) ≤ h)
    (G : AddCircle (1 : ℝ) → ℝ) (hG_nn : ∀ x, 0 ≤ G x)
    (hG_meas : Measurable G) (hG_bdd : ∃ M : ℝ, ∀ x, G x ≤ M) :
    (∑ j ∈ Finset.range k,
      ∫ t : ℝ in (-1 / h)..(1 / h), G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))) ≤
      9 * ∫ x : AddCircle (1 : ℝ), G x ∂AddCircle.haarAddCircle := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hh_pos : 0 < h := lt_of_lt_of_le hk_pos hkh
  have h1h_le1 : 1 / h ≤ 1 := by
    have h1 : (1 : ℝ) ≤ h := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    exact div_le_one_of_le₀ h1 hh_pos.le
  have hG_lift_int : ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ => G (y : AddCircle (1 : ℝ))) volume a b :=
    b6_lift_intervalIntegrable G hG_nn hG_meas hG_bdd
  let Ij (j : ℕ) : Set ℝ := Set.Ioc (β + (j : ℝ) / (k : ℝ) - 1 / h) (β + (j : ℝ) / (k : ℝ) + 1 / h)
  have hIj_sub : ∀ j ∈ Finset.range k, Ij j ⊆ Set.Ioc (β - 1) (β + 2) := by
    intro j hj y hy
    have hj_lt : (j : ℝ) < (k : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
    have hjk_nn : 0 ≤ (j : ℝ) / (k : ℝ) := by positivity
    have hjk_le1 : (j : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hj_lt.le
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hterm_eq : ∀ j ∈ Finset.range k,
      (∫ t : ℝ in (-1 / h)..(1 / h), G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))) =
        ∫ y in Set.Ioc (β - 1) (β + 2), (Ij j).indicator (fun y => G (y : AddCircle (1 : ℝ))) y := by
    intro j hj
    have hcomp := intervalIntegral.integral_comp_add_left
      (f := fun y : ℝ => G (y : AddCircle (1 : ℝ))) (β + (j : ℝ) / (k : ℝ))
      (a := -1 / h) (b := 1 / h)
    have ha : β + (j : ℝ) / (k : ℝ) + -1 / h = β + (j : ℝ) / (k : ℝ) - 1 / h := by ring
    rw [ha] at hcomp
    rw [hcomp, intervalIntegral.integral_of_le (by linarith [div_pos zero_lt_one hh_pos])]
    symm
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr (hIj_sub j hj)]
  have hcard_le3 : ∀ y : ℝ, ((Finset.range k).filter (fun j => y ∈ Ij j)).card ≤ 3 := by
    intro y
    let S := (Finset.range k).filter (fun j => y ∈ Ij j)
    by_cases hS : S.Nonempty
    · let j0 := S.min' hS
      have hj0_mem : j0 ∈ S := Finset.min'_mem S hS
      have hj0_I := (Finset.mem_filter.mp hj0_mem).2
      have hsub3 : S ⊆ Finset.Icc j0 (j0 + 2) := by
        intro j hj
        have hj_ge : j0 ≤ j := Finset.min'_le S j hj
        have hj_I := (Finset.mem_filter.mp hj).2
        have hdiff : ((j : ℝ) - (j0 : ℝ)) / (k : ℝ) ≤ 2 / h := by
          have h1 := hj_I.1
          have h2 := hj0_I.2
          have h2h : 1 / h + 1 / h = 2 / h := by ring
          have : (j : ℝ) / (k : ℝ) - (j0 : ℝ) / (k : ℝ) ≤ 2 / h := by linarith
          rwa [← sub_div] at this
        have hdiff2 : (j : ℝ) - (j0 : ℝ) ≤ 2 := by
          have h1 := (div_le_iff₀ hk_pos).mp hdiff
          have h2 : 2 / h * (k : ℝ) = 2 * ((k : ℝ) / h) := by ring
          have hkh1 : (k : ℝ) / h ≤ 1 := (div_le_one hh_pos).mpr hkh
          linarith
        have hj_le : j ≤ j0 + 2 := by
          have : (j : ℝ) ≤ ((j0 + 2 : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        exact Finset.mem_Icc.mpr ⟨hj_ge, hj_le⟩
      exact (Finset.card_le_card hsub3).trans (by simp; omega)
    · change S.card ≤ 3; rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp
  have hsum_pt : ∀ y : ℝ,
      (∑ j ∈ Finset.range k, (Ij j).indicator (fun y => G (y : AddCircle (1 : ℝ))) y) ≤
        3 * G (y : AddCircle (1 : ℝ)) := by
    intro y
    have h1 : (∑ j ∈ Finset.range k, (Ij j).indicator (fun y => G (y : AddCircle (1 : ℝ))) y) =
        (((Finset.range k).filter (fun j => y ∈ Ij j)).card : ℝ) * G (y : AddCircle (1 : ℝ)) := by
      have hite : ∀ j, (Ij j).indicator (fun y => G (y : AddCircle (1 : ℝ))) y =
          if y ∈ Ij j then G (y : AddCircle (1 : ℝ)) else 0 := fun j => by
        by_cases h : y ∈ Ij j <;> simp [h]
      simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le3 y) (hG_nn _)
  have hInt_Ioc : IntegrableOn (fun y : ℝ => G (y : AddCircle (1 : ℝ))) (Set.Ioc (β - 1) (β + 2)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp (hG_lift_int (β - 1) (β + 2))
  have hInt_ind : ∀ j ∈ Finset.range k,
      IntegrableOn ((Ij j).indicator (fun y => G (y : AddCircle (1 : ℝ)))) (Set.Ioc (β - 1) (β + 2)) volume := by
    intro j _
    exact hInt_Ioc.indicator measurableSet_Ioc
  rw [Finset.sum_congr rfl hterm_eq, ← b6_integral_finset_sum _ _ hInt_ind]
  have hmono :
      (∫ y in Set.Ioc (β - 1) (β + 2),
        ∑ j ∈ Finset.range k, (Ij j).indicator (fun y => G (y : AddCircle (1 : ℝ))) y) ≤
      ∫ y in Set.Ioc (β - 1) (β + 2), 3 * G (y : AddCircle (1 : ℝ)) :=
    setIntegral_mono_on (b6_integrable_finset_sum _ _ hInt_ind) (hInt_Ioc.const_mul 3)
      measurableSet_Ioc (fun y _ => hsum_pt y)
  refine hmono.trans ?_
  rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith : β - 1 ≤ β + 2)]
  have hper1 : (∫ y in (β - 1)..β, G (y : AddCircle (1 : ℝ))) =
      ∫ x : AddCircle (1 : ℝ), G x ∂AddCircle.haarAddCircle := by
    have h := b6_intervalIntegral_eq_haar (β - 1) G
    simpa [show β - 1 + 1 = β by ring] using h
  have hper2 : (∫ y in β..(β + 1), G (y : AddCircle (1 : ℝ))) =
      ∫ x : AddCircle (1 : ℝ), G x ∂AddCircle.haarAddCircle :=
    b6_intervalIntegral_eq_haar β G
  have hper3 : (∫ y in (β + 1)..(β + 2), G (y : AddCircle (1 : ℝ))) =
      ∫ x : AddCircle (1 : ℝ), G x ∂AddCircle.haarAddCircle := by
    have h := b6_intervalIntegral_eq_haar (β + 1) G
    simpa [show β + 1 + 1 = β + 2 by ring] using h
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hG_lift_int (β - 1) β) (hG_lift_int β (β + 1))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hG_lift_int (β - 1) (β + 1)) (hG_lift_int (β + 1) (β + 2))
  linarith

private lemma b6_wLap_lower {N u : ℝ} (_hN : 0 < N) :
    N⁻¹ ≤ ‖wLap N u‖ ∧ 2 * Real.pi * |u| ≤ ‖wLap N u‖ := by
  constructor
  · have h := Complex.re_le_norm (wLap N u)
    simpa [wLap, Complex.mul_re, Complex.mul_im] using h
  · have h := Complex.abs_im_le_norm (wLap N u)
    have him : |(wLap N u).im| = 2 * Real.pi * |u| := by
      simp [wLap, Complex.mul_re, Complex.mul_im, abs_mul, abs_of_pos Real.pi_pos]
    linarith

set_option maxHeartbeats 2000000 in
theorem lemma7_translated_grid :
    ∃ C7 : ℝ, 0 < C7 ∧ ∀ (N h β : ℝ) (k : ℕ),
      9 ≤ N → 1 ≤ k → (k : ℝ) ≤ h → h ≤ N →
      (∑ j ∈ Finset.range k,
        ∫ t : ℝ in (-1 / h)..(1 / h),
          ‖DDiff N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) ≤
        C7 * N * Real.sqrt ((k : ℝ) / h) * (LVal N) ^ 2 := by
  obtain ⟨C5, hC5, hVar⟩ := lemma5_rational_grid_variance
  obtain ⟨C1, hC1, hTot⟩ := totient_ratio_loglog
  let C1' : ℝ := 27 * C1 ^ 2
  have hC1'_ge3 : 3 ≤ C1' := by dsimp [C1']; nlinarith
  let C7 : ℝ := 2 * C1' * C5 + 2 * C1' + 6 + 9 * C5 * C1 ^ 2
  refine ⟨C7, by dsimp [C7]; positivity, ?_⟩
  intro N h β k hN hk hkh hhN
  have hN0 : 0 < N := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hh_pos : 0 < h := lt_of_lt_of_le hk_pos hkh
  have hL_ge2 : (2 : ℝ) ≤ LVal N := by
    unfold LVal
    have he2 : Real.exp 2 < 27 := by
      have h := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    rw [← Real.log_exp 2]
    exact (Real.log_lt_log (Real.exp_pos 2) (by linarith)).le
  have hH_ge1 : 1 ≤ HVal N := by unfold HVal; linarith [Real.log_nonneg (show 1 ≤ LVal N by linarith)]
  have hH_le_L : HVal N ≤ LVal N := by
    unfold HVal; linarith [Real.log_le_sub_one_of_pos (show 0 < LVal N by linarith)]
  have hP0 : 0 ≤ PArc N := (PArc_pos hN).le
  have hsmall := two_PArc_QArc_lt hN
  -- Step 1: Dirichlet approximation
  let T : ℕ := Nat.floor (Real.sqrt (h / (k : ℝ)))
  have hT_pos : 0 < T := by
    apply Nat.lt_of_lt_of_le zero_lt_one
    apply Nat.le_floor
    have h1 : (1 : ℝ) ≤ h / (k : ℝ) := (one_le_div hk_pos).mpr hkh
    simpa using Real.sqrt_le_sqrt h1
  obtain ⟨rat, hrat_err, hrat_den⟩ := Real.exists_rat_abs_sub_le_and_den_le ((k : ℝ) * β) hT_pos
  let r : ℕ := rat.den
  let a0 : ℤ := rat.num
  have hr_pos : 0 < r := rat.pos
  have hr_le_T : r ≤ T := hrat_den
  have hT1_gt : Real.sqrt (h / (k : ℝ)) < (T : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr_le_sq : (r : ℝ) ≤ Real.sqrt (h / (k : ℝ)) :=
    (Nat.cast_le.mpr hr_le_T).trans (Nat.floor_le (Real.sqrt_nonneg _))
  let q : ℕ := r * k
  have hq_pos : 0 < q := Nat.mul_pos hr_pos (by omega)
  have hq_ge1 : 1 ≤ q := hq_pos
  have hq_le_sqhk : (q : ℝ) ≤ Real.sqrt (h * (k : ℝ)) := by
    have h1 : (q : ℝ) = (r : ℝ) * (k : ℝ) := by dsimp [q]; push_cast; ring
    rw [h1]
    have h2 : Real.sqrt (h / (k : ℝ)) * (k : ℝ) = Real.sqrt (h * (k : ℝ)) := by
      rw [Real.sqrt_div hh_pos.le, Real.sqrt_mul hh_pos.le]
      have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
      have hsq_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
      field_simp [hsq_ne]; linarith
    calc
      (r : ℝ) * (k : ℝ) ≤ Real.sqrt (h / (k : ℝ)) * (k : ℝ) := mul_le_mul_of_nonneg_right hr_le_sq hk_pos.le
      _ = Real.sqrt (h * (k : ℝ)) := h2
  have hq_le_h : (q : ℝ) ≤ h := by
    refine hq_le_sqhk.trans ?_
    rw [Real.sqrt_le_left hh_pos.le]
    nlinarith
  have hq_le_N : (q : ℝ) ≤ N := hq_le_h.trans hhN
  let θ : ℝ := β - (a0 : ℝ) / (q : ℝ)
  have hq_theta : (q : ℝ) * |θ| ≤ Real.sqrt ((k : ℝ) / h) := by
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast hr_pos.ne'
    have hrat_eq : (rat : ℝ) = (a0 : ℝ) / (r : ℝ) := Rat.cast_def rat
    have hmul : (q : ℝ) * |θ| = (r : ℝ) * |(k : ℝ) * β - (rat : ℝ)| := by
      rw [← abs_of_pos (by exact_mod_cast hq_pos : (0 : ℝ) < (q : ℝ)),
        ← abs_of_pos (by exact_mod_cast hr_pos : (0 : ℝ) < (r : ℝ)), ← abs_mul, ← abs_mul]
      congr 1
      dsimp [θ, q]; rw [hrat_eq]; push_cast; field_simp [hr_ne, hk_pos.ne']
    rw [hmul]
    have h1 := mul_le_mul_of_nonneg_left hrat_err (show (0 : ℝ) ≤ (r : ℝ) by positivity)
    have h2 : (r : ℝ) * (1 / (((T : ℝ) + 1) * (r : ℝ))) = 1 / ((T : ℝ) + 1) := by field_simp [hr_ne]
    rw [h2] at h1
    refine h1.trans ?_
    have hinv : 1 / Real.sqrt (h / (k : ℝ)) = Real.sqrt ((k : ℝ) / h) := by
      rw [Real.sqrt_div hh_pos.le, Real.sqrt_div hk_pos.le]; field_simp
    rw [← hinv]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (div_pos hh_pos hk_pos)) hT1_gt.le
  let ξ : ℝ := |θ| + 1 / h
  have hξ_pos : 0 < ξ := by dsimp [ξ]; positivity
  have hq_ξ : (q : ℝ) * ξ ≤ 2 * Real.sqrt ((k : ℝ) / h) := by
    have hqh : (q : ℝ) / h ≤ Real.sqrt ((k : ℝ) / h) := by
      have h1 : (q : ℝ) / h ≤ Real.sqrt (h * (k : ℝ)) / h := div_le_div_of_nonneg_right hq_le_sqhk hh_pos.le
      have h2 : Real.sqrt (h * (k : ℝ)) / h = Real.sqrt ((k : ℝ) / h) := by
        rw [Real.sqrt_mul hh_pos.le, Real.sqrt_div hk_pos.le]
        have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh_pos.le
        have hsq_ne : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh_pos).ne'
        field_simp [hsq_ne]; linarith
      linarith
    dsimp [ξ]; rw [mul_add, mul_one_div]; linarith
  have hkh_le1 : Real.sqrt ((k : ℝ) / h) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact (div_le_one hh_pos).mpr hkh
  have hξ_le2 : ξ ≤ 2 := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge1
    nlinarith [hq_ξ, hkh_le1]
  -- Residue classes aj mod q
  let aj (j : ℕ) : ℕ := ((a0 + (j : ℤ) * (r : ℤ)) % (q : ℤ)).toNat
  have haj_lt : ∀ j : ℕ, aj j < q := by
    intro j
    have hmod_nn : 0 ≤ (a0 + (j : ℤ) * (r : ℤ)) % (q : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast hq_pos.ne')
    have hmod_lt : (a0 + (j : ℤ) * (r : ℤ)) % (q : ℤ) < (q : ℤ) :=
      Int.emod_lt_of_pos _ (by exact_mod_cast hq_pos)
    dsimp [aj]; omega
  have haj_inj : Set.InjOn aj (Finset.range k : Set ℕ) := by
    intro j1 hj1 j2 hj2 heq
    have h1 := Finset.mem_range.mp hj1
    have h2 := Finset.mem_range.mp hj2
    have hm1 : 0 ≤ (a0 + (j1 : ℤ) * (r : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq_pos.ne')
    have hm2 : 0 ≤ (a0 + (j2 : ℤ) * (r : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq_pos.ne')
    have hmod_eq : (a0 + (j1 : ℤ) * (r : ℤ)) % (q : ℤ) = (a0 + (j2 : ℤ) * (r : ℤ)) % (q : ℤ) := by
      dsimp [aj] at heq; omega
    have hdvd : (q : ℤ) ∣ (a0 + (j1 : ℤ) * (r : ℤ)) - (a0 + (j2 : ℤ) * (r : ℤ)) := by
      refine ⟨(a0 + (j1 : ℤ) * (r : ℤ)) / (q : ℤ) - (a0 + (j2 : ℤ) * (r : ℤ)) / (q : ℤ), ?_⟩
      have ha1 := Int.mul_ediv_add_emod (a0 + (j1 : ℤ) * (r : ℤ)) (q : ℤ)
      have ha2 := Int.mul_ediv_add_emod (a0 + (j2 : ℤ) * (r : ℤ)) (q : ℤ)
      linarith
    have hsub : (a0 + (j1 : ℤ) * (r : ℤ)) - (a0 + (j2 : ℤ) * (r : ℤ)) = ((j1 : ℤ) - (j2 : ℤ)) * (r : ℤ) := by ring
    rw [hsub] at hdvd
    have hqZ : (q : ℤ) = (k : ℤ) * (r : ℤ) := by dsimp [q]; ring
    rw [hqZ] at hdvd
    have hkdvd : (k : ℤ) ∣ (j1 : ℤ) - (j2 : ℤ) :=
      (mul_dvd_mul_iff_right (by exact_mod_cast hr_pos.ne' : (r : ℤ) ≠ 0)).mp hdvd
    rcases hkdvd with ⟨c, hc⟩
    have hlt : |(j1 : ℤ) - (j2 : ℤ)| < (k : ℤ) := by rw [abs_lt]; constructor <;> omega
    have hc0 : c = 0 := by
      by_contra hne
      have hc1 : 1 ≤ |c| := Int.one_le_abs hne
      have habs : |(j1 : ℤ) - (j2 : ℤ)| = (k : ℤ) * |c| := by
        rw [hc, abs_mul, abs_of_pos (by exact_mod_cast (show 0 < k by omega))]
      nlinarith
    subst hc0; rw [mul_zero] at hc; omega
  have hx_eq_aj : ∀ (j : ℕ) (t : ℝ),
      ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) =
        (((aj j : ℝ) / (q : ℝ) + (θ + t) : ℝ) : AddCircle (1 : ℝ)) := by
    intro j t
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    have hm_nn : 0 ≤ (a0 + (j : ℤ) * (r : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq_pos.ne')
    have hdiv := Int.mul_ediv_add_emod (a0 + (j : ℤ) * (r : ℤ)) (q : ℤ)
    let m : ℤ := (a0 + (j : ℤ) * (r : ℤ)) / (q : ℤ)
    have hajZ : (aj j : ℤ) = (a0 + (j : ℤ) * (r : ℤ)) % (q : ℤ) := Int.toNat_of_nonneg hm_nn
    have hdiff : (β + (j : ℝ) / (k : ℝ) + t) - ((aj j : ℝ) / (q : ℝ) + (θ + t)) = (m : ℝ) := by
      have hcast : (q : ℝ) * (m : ℝ) + (aj j : ℝ) = (a0 : ℝ) + (j : ℝ) * (r : ℝ) := by
        have h1 : (q : ℤ) * m + (aj j : ℤ) = a0 + (j : ℤ) * (r : ℤ) := by rw [hajZ]; exact hdiv
        exact_mod_cast h1
      have hqR : (q : ℝ) = (r : ℝ) * (k : ℝ) := by dsimp [q]; push_cast; ring
      dsimp [θ]
      field_simp [hq_ne, hk_pos.ne']
      nlinarith [hcast, hqR]
    have hm_zero : ((m : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      have h1 : (m : ℝ) = m • (1 : ℝ) := by simp
      rw [h1, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, smul_zero]
    rw [show β + (j : ℝ) / (k : ℝ) + t = ((aj j : ℝ) / (q : ℝ) + (θ + t)) + (m : ℝ) by linarith,
      AddCircle.coe_add, hm_zero, add_zero]
  -- Step 2: Apply Lemma 5 to bound ∫_Ω ‖F - s'‖²
  have hFs_cont : ∀ b : ℕ, Continuous (fun u : ℝ =>
      ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N q b u‖ ^ 2) := by
    intro b
    have hF_c : Continuous (FSum N) :=
      GoldbachDensityCircle.series_continuous (GoldbachDensityCircle.mangoldtWeight_summable (by linarith))
    have h1 : Continuous (fun u : ℝ => FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ))) :=
      hF_c.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.add continuous_id))
    have hw_c : Continuous (fun u : ℝ => wLap N u) := by
      unfold wLap
      exact continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    have h2 : Continuous (fun u : ℝ => sApprox N q b u) := by
      have hrew : (fun u : ℝ => sApprox N q b u) =
          fun u => (ramanujanSum q b / (q.totient : ℂ)) * (wLap N u)⁻¹ := by
        funext u; unfold sApprox; rw [div_mul_eq_div_div, div_eq_mul_inv]
      rw [hrew]
      exact continuous_const.mul (hw_c.inv₀ fun u => GoldbachDensity.phase_den_ne hN0 u)
    exact (h1.sub h2).norm.pow 2
  have hFs_bound :
      (∑ j ∈ Finset.range k,
        ∫ t : ℝ in (-1 / h)..(1 / h),
          ‖FSum N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) -
            sApprox N q (aj j) (θ + t)‖ ^ 2) ≤
        2 * C5 * N * Real.sqrt ((k : ℝ) / h) * (LVal N) ^ 2 := by
    have hshift : ∀ j ∈ Finset.range k,
        (∫ t : ℝ in (-1 / h)..(1 / h),
          ‖FSum N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) -
            sApprox N q (aj j) (θ + t)‖ ^ 2) ≤
        ∫ u : ℝ in (-ξ)..ξ,
          ‖FSum N (((aj j : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N q (aj j) u‖ ^ 2 := by
      intro j _
      simp_rw [hx_eq_aj j]
      have hcomp := intervalIntegral.integral_comp_add_left
        (f := fun u : ℝ => ‖FSum N (((aj j : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N q (aj j) u‖ ^ 2)
        θ (a := -1 / h) (b := 1 / h)
      rw [hcomp]
      have hneg1h : (-1 : ℝ) / h = -(1 / h) := neg_div h 1
      have hlo : -ξ ≤ θ + -1 / h := by rw [hneg1h]; dsimp [ξ]; linarith [neg_abs_le θ]
      have hhi : θ + 1 / h ≤ ξ := by dsimp [ξ]; linarith [le_abs_self θ]
      have hle : θ + -1 / h ≤ θ + 1 / h := by rw [hneg1h]; linarith [div_pos zero_lt_one hh_pos]
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set (hFs_cont (aj j)).integrableOn_Ioc
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun u hu => ⟨lt_of_le_of_lt hlo hu.1, hu.2.trans hhi⟩)
    calc
      (∑ j ∈ Finset.range k,
          ∫ t : ℝ in (-1 / h)..(1 / h),
            ‖FSum N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) -
              sApprox N q (aj j) (θ + t)‖ ^ 2)
          ≤ ∑ j ∈ Finset.range k, ∫ u : ℝ in (-ξ)..ξ,
              ‖FSum N (((aj j : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N q (aj j) u‖ ^ 2 :=
            Finset.sum_le_sum hshift
      _ = ∑ b ∈ (Finset.range k).image aj, ∫ u : ℝ in (-ξ)..ξ,
            ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N q b u‖ ^ 2 :=
            (Finset.sum_image (f := fun b : ℕ => ∫ u : ℝ in (-ξ)..ξ,
              ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N q b u‖ ^ 2)
              (fun a ha b hb h => haj_inj ha hb h)).symm
      _ ≤ ∑ b ∈ Finset.range q, ∫ u : ℝ in (-ξ)..ξ,
            ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N q b u‖ ^ 2 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro b hb; rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩; exact Finset.mem_range.mpr (haj_lt j)
            · intro b _ _; exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
      _ = ∫ u : ℝ in (-ξ)..ξ, ∑ b ∈ Finset.range q,
            ‖FSum N (((b : ℝ) / (q : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N q b u‖ ^ 2 :=
            (b6_intervalIntegral_finset_sum _ _ fun b _ => (hFs_cont b).intervalIntegrable (-ξ) ξ (μ := volume)).symm
      _ ≤ C5 * (q : ℝ) * N * ξ * (LVal N) ^ 2 := hVar N ξ q hN hq_ge1 hq_le_N hξ_pos hξ_le2
      _ ≤ 2 * C5 * N * Real.sqrt ((k : ℝ) / h) * (LVal N) ^ 2 := by
            have : C5 * (q : ℝ) * N * ξ * (LVal N) ^ 2 = ((q : ℝ) * ξ) * (C5 * N * (LVal N) ^ 2) := by ring
            rw [this]
            have := mul_le_mul_of_nonneg_right hq_ξ (show 0 ≤ C5 * N * (LVal N) ^ 2 by positivity)
            linarith
  -- Step 3: Pointwise comparison of s' and JModel with threshold V
  let V : ℝ := Real.sqrt (N * HVal N * LVal N * Real.sqrt (h / (k : ℝ)))
  have hV_pos : 0 < V := Real.sqrt_pos.mpr (by positivity)
  have hV_sq : V ^ 2 = N * HVal N * LVal N * Real.sqrt (h / (k : ℝ)) :=
    Real.sq_sqrt (by positivity)
  have hpt_bound : ∀ (j : ℕ), j ∈ Finset.range k → ∀ t : ℝ,
      let x : AddCircle (1 : ℝ) := ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))
      ‖DDiff N x‖ ^ 2 ≤
        C1' * ‖FSum N x - sApprox N q (aj j) (θ + t)‖ ^ 2 +
          C1' * N * (HVal N) ^ 2 + 3 * V ^ 2 +
          (if V < ‖JModel N x‖ then ‖DDiff N x‖ ^ 2 else 0) := by
    intro j _ t x
    by_cases hJbig : V < ‖JModel N x‖
    · simp only [hJbig, ite_true]
      have h1 : 0 ≤ C1' * ‖FSum N x - sApprox N q (aj j) (θ + t)‖ ^ 2 +
          C1' * N * (HVal N) ^ 2 + 3 * V ^ 2 := by positivity
      linarith
    · simp only [hJbig, ite_false, add_zero]
      push Not at hJbig
      let g := Nat.gcd (aj j) q
      let v := q / g
      let a' := aj j / g
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hq_pos
      have hv_mul : v * g = q := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
      have ha_mul : a' * g = aj j := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have hv_pos : 0 < v := Nat.pos_of_ne_zero fun hv0 => by rw [hv0, zero_mul] at hv_mul; omega
      have ha'_lt : a' < v := by
        have := haj_lt j
        have : a' * g < v * g := by rw [ha_mul, hv_mul]; exact this
        exact Nat.lt_of_mul_lt_mul_right this
      have hcop : a'.Coprime v := Nat.coprime_div_gcd_div_gcd hg_pos
      have hs_eq : sApprox N q (aj j) (θ + t) = GoldbachDensity.majorProfile N v (θ + t) := by
        unfold sApprox GoldbachDensity.majorProfile
        rw [div_mul_eq_div_div, ramanujan_reduce_lowest q (aj j) hq_pos]
        rfl
      by_cases hcase1 : v ≤ QArc N ∧ |θ + t| ≤ GoldbachDensityCircle.arcWidth N (PArc N) v
      · have hi : (v, a') ∈ GoldbachDensityCircle.majorArcIndices (QArc N) :=
          GoldbachDensityCircle.mem_majorArcIndices.mpr ⟨hv_pos, hcase1.1, ha'_lt, hcop⟩
        have hcenter : GoldbachDensityCircle.arcCenter (v, a') = (aj j : ℝ) / (q : ℝ) := by
          unfold GoldbachDensityCircle.arcCenter
          have hqR : (q : ℝ) = (v : ℝ) * (g : ℝ) := by exact_mod_cast hv_mul.symm
          have haR : (aj j : ℝ) = (a' : ℝ) * (g : ℝ) := by exact_mod_cast ha_mul.symm
          have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
          have hv_ne : (v : ℝ) ≠ 0 := by exact_mod_cast hv_pos.ne'
          rw [hqR, haR]; field_simp [hg_ne, hv_ne]
        have hx_lift : x = (((θ + t) + GoldbachDensityCircle.arcCenter (v, a') : ℝ) : AddCircle (1 : ℝ)) := by
          change ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) = _
          rw [hx_eq_aj j t, hcenter, add_comm]
        have hlt_half : |θ + t| < 1 / 2 :=
          hcase1.2.trans_lt (GoldbachDensityCircle.arcWidth_lt_half hN0 hP0 hsmall hv_pos hcase1.1)
        have hcoord : GoldbachDensityCircle.arcCoordinate (v, a') x = θ + t :=
          GoldbachDensityCircle.arcCoordinate_of_lift hlt_half hx_lift
        have hJ_eq : JModel N x = GoldbachDensity.majorProfile N v (θ + t) := by
          unfold JModel
          rw [GoldbachDensityCircle.arcModel_eq_of_mem _ hN0 hP0 hsmall x hi (hcoord ▸ hcase1.2), hcoord]
        have hD_eq : DDiff N x = FSum N x - sApprox N q (aj j) (θ + t) := by
          rw [DDiff, hJ_eq, hs_eq]
        rw [hD_eq]
        have h1 : ‖FSum N x - sApprox N q (aj j) (θ + t)‖ ^ 2 ≤
            C1' * ‖FSum N x - sApprox N q (aj j) (θ + t)‖ ^ 2 := by
          nlinarith [hC1'_ge3, sq_nonneg ‖FSum N x - sApprox N q (aj j) (θ + t)‖]
        have h2 : 0 ≤ C1' * N * (HVal N) ^ 2 + 3 * V ^ 2 := by positivity
        linarith
      · have hv_le_N : (v : ℝ) ≤ N := by
          have : v ≤ q := Nat.div_le_self q g
          exact (Nat.cast_le.mpr this).trans hq_le_N
        have htot_v : (v : ℝ) / (v.totient : ℝ) ≤ C1 * HVal N := hTot N v hN hv_pos hv_le_N
        have hφv_pos : 0 < (v.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hv_pos
        have hw_lo := b6_wLap_lower hN0 (u := θ + t)
        have hs_norm_le : ‖sApprox N q (aj j) (θ + t)‖ ≤ 3 * C1 * Real.sqrt N * HVal N := by
          rw [hs_eq]
          unfold GoldbachDensity.majorProfile
          rw [norm_div, norm_div, Complex.norm_natCast]
          have hμ : ‖((ArithmeticFunction.moebius v : ℤ) : ℂ)‖ ≤ 1 := GoldbachDensity.norm_moebius_le v
          have h1 : ‖((ArithmeticFunction.moebius v : ℤ) : ℂ)‖ / (v.totient : ℝ) / ‖wLap N (θ + t)‖ ≤
              1 / (v.totient : ℝ) / ‖wLap N (θ + t)‖ := by gcongr
          refine h1.trans ?_
          rw [not_and_or, not_le, not_le] at hcase1
          rcases hcase1 with hv_gt | hu_gt
          · have hv_gt_sq : Real.sqrt N / 3 < (v : ℝ) := by
              have hfl : (QArc N : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast hv_gt
              have hlt := Nat.lt_floor_add_one (Real.sqrt N / 3)
              dsimp [QArc] at hfl; linarith
            have hstep : 1 / (v.totient : ℝ) / ‖wLap N (θ + t)‖ ≤ N / (v.totient : ℝ) := by
              rw [div_div, one_div_le (mul_pos hφv_pos (lt_of_lt_of_le (inv_pos.mpr hN0) hw_lo.1))
                (div_pos hN0 hφv_pos)]
              rw [one_div_div]
              have h := mul_le_mul_of_nonneg_left hw_lo.1 hφv_pos.le
              have hdiv_eq : (v.totient : ℝ) / N = (v.totient : ℝ) * N⁻¹ := div_eq_mul_inv _ _
              linarith
            refine hstep.trans ?_
            have hN_sq : N / (v : ℝ) ≤ 3 * Real.sqrt N := by
              rw [div_le_iff₀ (by exact_mod_cast hv_pos)]
              have hsq2 : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
              nlinarith [hv_gt_sq, Real.sqrt_nonneg N]
            have hfac : N / (v.totient : ℝ) = (N / (v : ℝ)) * ((v : ℝ) / (v.totient : ℝ)) := by
              have hv_ne : (v : ℝ) ≠ 0 := by exact_mod_cast hv_pos.ne'
              field_simp [hv_ne]
            rw [hfac]
            calc
              (N / (v : ℝ)) * ((v : ℝ) / (v.totient : ℝ))
                  ≤ (3 * Real.sqrt N) * (C1 * HVal N) :=
                    mul_le_mul hN_sq htot_v (by positivity) (by positivity)
              _ = 3 * C1 * Real.sqrt N * HVal N := by ring
          · have hw_gt : 2 * Real.pi / ((v : ℝ) * Real.sqrt N) ≤ ‖wLap N (θ + t)‖ := by
              unfold GoldbachDensityCircle.arcWidth PArc at hu_gt
              have hsq : Real.sqrt N / ((v : ℝ) * N) = 1 / ((v : ℝ) * Real.sqrt N) := by
                have hsq2 : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
                have hsq_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN0).ne'
                have hv_ne : (v : ℝ) ≠ 0 := by exact_mod_cast hv_pos.ne'
                field_simp [hsq_ne, hv_ne]; nlinarith
              rw [hsq] at hu_gt
              have := mul_le_mul_of_nonneg_left hu_gt.le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
              linarith [hw_lo.2, show 2 * Real.pi * (1 / ((v : ℝ) * Real.sqrt N)) =
                2 * Real.pi / ((v : ℝ) * Real.sqrt N) by ring]
            have hstep : 1 / (v.totient : ℝ) / ‖wLap N (θ + t)‖ ≤
                ((v : ℝ) * Real.sqrt N) / (2 * Real.pi * (v.totient : ℝ)) := by
              rw [div_div]
              have hden_pos : 0 < (v.totient : ℝ) * (2 * Real.pi / ((v : ℝ) * Real.sqrt N)) := by positivity
              have h1 := one_div_le_one_div_of_le hden_pos (mul_le_mul_of_nonneg_left hw_gt hφv_pos.le)
              exact h1.trans_eq (by
                have hv_ne : (v : ℝ) ≠ 0 := by exact_mod_cast hv_pos.ne'
                have hsq_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN0).ne'
                field_simp [hv_ne, hsq_ne, Real.pi_ne_zero, hφv_pos.ne'])
            refine hstep.trans ?_
            have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
            have hfac : ((v : ℝ) * Real.sqrt N) / (2 * Real.pi * (v.totient : ℝ)) =
                (Real.sqrt N / (2 * Real.pi)) * ((v : ℝ) / (v.totient : ℝ)) := by ring
            rw [hfac]
            have hsq_le : Real.sqrt N / (2 * Real.pi) ≤ 3 * Real.sqrt N := by
              rw [div_le_iff₀ (by positivity)]; nlinarith [Real.sqrt_nonneg N, Real.pi_gt_three]
            calc
              (Real.sqrt N / (2 * Real.pi)) * ((v : ℝ) / (v.totient : ℝ))
                  ≤ (3 * Real.sqrt N) * (C1 * HVal N) :=
                    mul_le_mul hsq_le htot_v (by positivity) (by positivity)
              _ = 3 * C1 * Real.sqrt N * HVal N := by ring
        have htri : ‖DDiff N x‖ ≤ ‖FSum N x - sApprox N q (aj j) (θ + t)‖ +
            ‖sApprox N q (aj j) (θ + t)‖ + ‖JModel N x‖ := by
          have heq : DDiff N x = (FSum N x - sApprox N q (aj j) (θ + t)) +
              (sApprox N q (aj j) (θ + t) - JModel N x) := by unfold DDiff; ring
          rw [heq]
          have h1 := norm_add_le (FSum N x - sApprox N q (aj j) (θ + t))
            (sApprox N q (aj j) (θ + t) - JModel N x)
          have h2 := norm_sub_le (sApprox N q (aj j) (θ + t)) (JModel N x)
          linarith
        have hsq3 : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
          intro a b c _ _ _
          nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
        have hDsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
          (hsq3 _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _))
        have hs_sq : 3 * ‖sApprox N q (aj j) (θ + t)‖ ^ 2 ≤ C1' * N * (HVal N) ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) hs_norm_le 2
          have h2 : (3 * C1 * Real.sqrt N * HVal N) ^ 2 = 9 * C1 ^ 2 * N * (HVal N) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hN0.le]; ring
          dsimp [C1']; linarith
        have hJ_sq : 3 * ‖JModel N x‖ ^ 2 ≤ 3 * V ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hJbig 2; linarith
        have hFs_le : 3 * ‖FSum N x - sApprox N q (aj j) (θ + t)‖ ^ 2 ≤
            C1' * ‖FSum N x - sApprox N q (aj j) (θ + t)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hC1'_ge3 (sq_nonneg _)
        linarith
  -- Step 4: Bound ∫_{|J| > V} ‖D‖² on AddCircle 1
  have hF_mem : MeasureTheory.MemLp (FSum N) 2 AddCircle.haarAddCircle :=
    (GoldbachDensityCircle.series_continuous (GoldbachDensityCircle.mangoldtWeight_summable (by linarith))).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hD2_int : Integrable (fun x : AddCircle (1 : ℝ) => ‖DDiff N x‖ ^ 2) AddCircle.haarAddCircle :=
    (hF_mem.sub (JModel_memLp hN)).norm.integrable_sq
  have hJ_meas : Measurable (JModel N) := by
    unfold JModel GoldbachDensityCircle.arcModel
    apply Finset.measurable_sum
    intro i _
    unfold GoldbachDensityCircle.arcTerm
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le (GoldbachDensityCircle.measurable_arcCoordinate i).abs measurable_const
    · exact (GoldbachDensity.majorProfile_continuous hN0 i.1).measurable.comp
        (GoldbachDensityCircle.measurable_arcCoordinate i)
  have hD2_meas : Measurable (fun x : AddCircle (1 : ℝ) => ‖DDiff N x‖ ^ 2) := by
    have hFc : Continuous (FSum N) :=
      GoldbachDensityCircle.series_continuous (GoldbachDensityCircle.mangoldtWeight_summable (by linarith))
    exact (hFc.measurable.sub hJ_meas).norm.pow_const 2
  have hD2_bdd : ∃ M : ℝ, ∀ x : AddCircle (1 : ℝ), ‖DDiff N x‖ ^ 2 ≤ M := by
    have hFc : Continuous (FSum N) :=
      GoldbachDensityCircle.series_continuous (GoldbachDensityCircle.mangoldtWeight_summable (by linarith))
    obtain ⟨MF, hMF⟩ := (isCompact_univ (X := AddCircle (1 : ℝ))).exists_bound_of_continuousOn hFc.continuousOn
    let MJ : ℝ := ((GoldbachDensityCircle.majorArcIndices (QArc N)).card : ℝ) * N
    refine ⟨(max MF 0 + MJ) ^ 2, fun x => ?_⟩
    have hJx : ‖JModel N x‖ ≤ MJ := by
      unfold JModel GoldbachDensityCircle.arcModel
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ i ∈ GoldbachDensityCircle.majorArcIndices (QArc N), ‖GoldbachDensityCircle.arcTerm N (PArc N) (GoldbachDensity.majorProfile N) i x‖
            ≤ ∑ _i ∈ GoldbachDensityCircle.majorArcIndices (QArc N), N := by
              apply Finset.sum_le_sum
              intro i hi
              unfold GoldbachDensityCircle.arcTerm
              split_ifs
              · have hv_pos : 0 < i.1 := (GoldbachDensityCircle.mem_majorArcIndices.mp hi).1
                have hφ1 : (1 : ℝ) ≤ (i.1.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hv_pos
                have hw := (b6_wLap_lower hN0 (u := GoldbachDensityCircle.arcCoordinate i x)).1
                unfold GoldbachDensity.majorProfile
                rw [norm_div, norm_div, Complex.norm_natCast]
                have h1 : ‖((ArithmeticFunction.moebius i.1 : ℤ) : ℂ)‖ / (i.1.totient : ℝ) ≤ 1 := by
                  rw [div_le_one (by linarith)]
                  exact (GoldbachDensity.norm_moebius_le i.1).trans hφ1
                have h2 : (1 : ℝ) / ‖wLap N (GoldbachDensityCircle.arcCoordinate i x)‖ ≤ N := by
                  rw [div_le_iff₀ (lt_of_lt_of_le (inv_pos.mpr hN0) hw)]
                  have := mul_le_mul_of_nonneg_left hw hN0.le
                  rwa [mul_inv_cancel₀ hN0.ne'] at this
                calc
                  ‖((ArithmeticFunction.moebius i.1 : ℤ) : ℂ)‖ / (i.1.totient : ℝ) / ‖wLap N (GoldbachDensityCircle.arcCoordinate i x)‖
                      ≤ 1 / ‖wLap N (GoldbachDensityCircle.arcCoordinate i x)‖ := by gcongr
                  _ ≤ N := h2
              · rw [norm_zero]; linarith
        _ = MJ := by rw [Finset.sum_const, nsmul_eq_mul]
    have htri : ‖DDiff N x‖ ≤ max MF 0 + MJ := by
      unfold DDiff
      exact (norm_sub_le _ _).trans (add_le_add ((hMF x (Set.mem_univ _)).trans (le_max_left _ _)) hJx)
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  let bigSet : Set (AddCircle (1 : ℝ)) := {x | V < ‖JModel N x‖}
  have hbig_meas : MeasurableSet bigSet :=
    measurableSet_lt measurable_const hJ_meas.norm
  have hbig_int : Integrable (fun x => if V < ‖JModel N x‖ then ‖DDiff N x‖ ^ 2 else 0) AddCircle.haarAddCircle := by
    have heq : (fun x => if V < ‖JModel N x‖ then ‖DDiff N x‖ ^ 2 else 0) =
        bigSet.indicator (fun x => ‖DDiff N x‖ ^ 2) := by
      funext x; by_cases h : V < ‖JModel N x‖ <;> simp [bigSet, h]
    rw [heq]; exact hD2_int.indicator hbig_meas
  have hbig_meas_fun : Measurable (fun x : AddCircle (1 : ℝ) => if V < ‖JModel N x‖ then ‖DDiff N x‖ ^ 2 else 0) :=
    Measurable.ite hbig_meas hD2_meas measurable_const
  have hbig_bdd : ∃ M : ℝ, ∀ x : AddCircle (1 : ℝ), (if V < ‖JModel N x‖ then ‖DDiff N x‖ ^ 2 else 0) ≤ M := by
    obtain ⟨M, hM⟩ := hD2_bdd
    refine ⟨max M 0, fun x => ?_⟩
    by_cases h : V < ‖JModel N x‖
    · simp only [h, ite_true]; exact (hM x).trans (le_max_left _ _)
    · simp only [h, ite_false]; exact le_max_right _ _
  have hbig_bound :
      (∫ x : AddCircle (1 : ℝ), (if V < ‖JModel N x‖ then ‖DDiff N x‖ ^ 2 else 0) ∂AddCircle.haarAddCircle) ≤
        C5 * C1 ^ 2 * N * Real.sqrt ((k : ℝ) / h) * (LVal N) ^ 2 := by
    let Vmax : ℕ := min (QArc N) (Nat.floor (C1 * N * HVal N / V))
    let ξv (v : ℕ) : ℝ := min 1 (C1 * HVal N / ((v : ℝ) * V))
    let arcSet (i : ℕ × ℕ) : Set (AddCircle (1 : ℝ)) :=
      {x | |GoldbachDensityCircle.arcCoordinate i x| ≤ min (GoldbachDensityCircle.arcWidth N (PArc N) i.1) (ξv i.1)}
    have harc_meas : ∀ i : ℕ × ℕ, MeasurableSet (arcSet i) := fun i =>
      measurableSet_le (GoldbachDensityCircle.measurable_arcCoordinate i).abs measurable_const
    have hcover : ∀ x : AddCircle (1 : ℝ),
        (if V < ‖JModel N x‖ then ‖DDiff N x‖ ^ 2 else 0) ≤
          ∑ i ∈ GoldbachDensityCircle.majorArcIndices Vmax,
            (arcSet i).indicator (fun y => ‖DDiff N y‖ ^ 2) x := by
      intro x
      by_cases hJ : V < ‖JModel N x‖
      · simp only [hJ, ite_true]
        have hex : ∃ i ∈ GoldbachDensityCircle.majorArcIndices (QArc N),
            |GoldbachDensityCircle.arcCoordinate i x| ≤ GoldbachDensityCircle.arcWidth N (PArc N) i.1 := by
          by_contra hnone
          push Not at hnone
          have h0 : JModel N x = 0 := GoldbachDensityCircle.arcModel_eq_zero_of_not_mem _ x hnone
          rw [h0, norm_zero] at hJ
          linarith
        obtain ⟨i, hiQ, hwi⟩ := hex
        obtain ⟨hv_pos, hv_Q, ha_lt, hcop⟩ := GoldbachDensityCircle.mem_majorArcIndices.mp hiQ
        have hJx : JModel N x = GoldbachDensity.majorProfile N i.1 (GoldbachDensityCircle.arcCoordinate i x) :=
          GoldbachDensityCircle.arcModel_eq_of_mem _ hN0 hP0 hsmall x hiQ hwi
        rw [hJx] at hJ
        let u := GoldbachDensityCircle.arcCoordinate i x
        have hv_le_N : (i.1 : ℝ) ≤ N := by
          have h1 : (i.1 : ℝ) ≤ (QArc N : ℝ) := by exact_mod_cast hv_Q
          have h2 : (QArc N : ℝ) ≤ Real.sqrt N / 3 := Nat.floor_le (by positivity)
          have h3 : Real.sqrt N ≤ N := by
            have := Real.mul_self_sqrt hN0.le; nlinarith [Real.sqrt_nonneg N]
          linarith
        have htot_i := hTot N i.1 hN hv_pos hv_le_N
        have hφ_pos : 0 < (i.1.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hv_pos
        have hw_lo := b6_wLap_lower hN0 (u := u)
        have hmp_le : ‖GoldbachDensity.majorProfile N i.1 u‖ ≤ 1 / ((i.1.totient : ℝ) * ‖wLap N u‖) := by
          unfold GoldbachDensity.majorProfile
          rw [norm_div, norm_div, Complex.norm_natCast, div_div]
          exact div_le_div_of_nonneg_right (GoldbachDensity.norm_moebius_le i.1) (by positivity)
        have hV_lt : V < 1 / ((i.1.totient : ℝ) * ‖wLap N u‖) := lt_of_lt_of_le hJ hmp_le
        have hφ_lt : (i.1.totient : ℝ) < N / V := by
          have h1 := (lt_div_iff₀ (mul_pos hφ_pos (lt_of_lt_of_le (inv_pos.mpr hN0) hw_lo.1))).mp hV_lt
          have h2 : V * ((i.1.totient : ℝ) * N⁻¹) ≤ V * ((i.1.totient : ℝ) * ‖wLap N u‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_lo.1 hφ_pos.le) hV_pos.le
          rw [lt_div_iff₀ hV_pos]
          have h3 : V * (i.1.totient : ℝ) * N⁻¹ < 1 := by linarith
          have h4 := mul_lt_mul_of_pos_right h3 hN0
          rw [mul_assoc, inv_mul_cancel₀ hN0.ne', mul_one, one_mul] at h4
          linarith
        have hv_le_V : (i.1 : ℝ) ≤ C1 * N * HVal N / V := by
          have h1 : (i.1 : ℝ) = (i.1.totient : ℝ) * ((i.1 : ℝ) / (i.1.totient : ℝ)) := by field_simp [hφ_pos.ne']
          rw [h1]
          calc
            (i.1.totient : ℝ) * ((i.1 : ℝ) / (i.1.totient : ℝ))
                ≤ (N / V) * (C1 * HVal N) :=
                  mul_le_mul hφ_lt.le htot_i (by positivity) (by positivity)
            _ = C1 * N * HVal N / V := by ring
        have hiV : i ∈ GoldbachDensityCircle.majorArcIndices Vmax :=
          GoldbachDensityCircle.mem_majorArcIndices.mpr
            ⟨hv_pos, le_min hv_Q (Nat.le_floor hv_le_V), ha_lt, hcop⟩
        have hu_le_ξ : |u| ≤ ξv i.1 := by
          apply le_min
          · exact hwi.trans (by
              have := GoldbachDensityCircle.arcWidth_lt_half hN0 hP0 hsmall hv_pos hv_Q
              linarith)
          · have h1 := (lt_div_iff₀ (mul_pos hφ_pos (lt_of_lt_of_le (inv_pos.mpr hN0) hw_lo.1))).mp hV_lt
            have h2 : V * ((i.1.totient : ℝ) * (2 * Real.pi * |u|)) ≤ V * ((i.1.totient : ℝ) * ‖wLap N u‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_lo.2 hφ_pos.le) hV_pos.le
            have hpi1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
            have h3 : V * (i.1.totient : ℝ) * |u| ≤ 1 := by
              have h4 : V * (i.1.totient : ℝ) * |u| ≤ V * ((i.1.totient : ℝ) * (2 * Real.pi * |u|)) := by
                have : 0 ≤ V * (i.1.totient : ℝ) * |u| := by positivity
                nlinarith
              linarith
            rw [le_div_iff₀ (by positivity)]
            have hv_eq : (i.1 : ℝ) = (i.1.totient : ℝ) * ((i.1 : ℝ) / (i.1.totient : ℝ)) := by field_simp [hφ_pos.ne']
            calc
              |u| * ((i.1 : ℝ) * V) = (V * (i.1.totient : ℝ) * |u|) * ((i.1 : ℝ) / (i.1.totient : ℝ)) := by
                conv_lhs => rw [hv_eq]
                ring
              _ ≤ 1 * (C1 * HVal N) :=
                mul_le_mul h3 htot_i (by positivity) zero_le_one
              _ = C1 * HVal N := one_mul _
        have hx_in : x ∈ arcSet i := le_min hwi hu_le_ξ
        calc
          ‖DDiff N x‖ ^ 2 = (arcSet i).indicator (fun y => ‖DDiff N y‖ ^ 2) x := by
            rw [Set.indicator_of_mem hx_in]
          _ ≤ ∑ j ∈ GoldbachDensityCircle.majorArcIndices Vmax,
                (arcSet j).indicator (fun y => ‖DDiff N y‖ ^ 2) x :=
            Finset.single_le_sum (fun j _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _) hiV
      · simp only [hJ, ite_false]
        exact Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    have hmono :
        (∫ x : AddCircle (1 : ℝ), (if V < ‖JModel N x‖ then ‖DDiff N x‖ ^ 2 else 0) ∂AddCircle.haarAddCircle) ≤
          ∑ i ∈ GoldbachDensityCircle.majorArcIndices Vmax,
            ∫ x : AddCircle (1 : ℝ), (arcSet i).indicator (fun y => ‖DDiff N y‖ ^ 2) x ∂AddCircle.haarAddCircle := by
      have h1 := integral_mono hbig_int
        (b6_integrable_finset_sum _ _ fun i _ => hD2_int.indicator (harc_meas i)) hcover
      rwa [b6_integral_finset_sum _ _ fun i _ => hD2_int.indicator (harc_meas i)] at h1
    have harc_eval : ∀ i ∈ GoldbachDensityCircle.majorArcIndices Vmax,
        (∫ x : AddCircle (1 : ℝ), (arcSet i).indicator (fun y => ‖DDiff N y‖ ^ 2) x ∂AddCircle.haarAddCircle) ≤
          ∫ u : ℝ in (-(ξv i.1))..(ξv i.1),
            ‖FSum N (((i.2 : ℝ) / (i.1 : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N i.1 i.2 u‖ ^ 2 := by
      intro i hi
      obtain ⟨hv_pos, hv_V, ha_lt, hcop⟩ := GoldbachDensityCircle.mem_majorArcIndices.mp hi
      have hv_Q : i.1 ≤ QArc N := hv_V.trans (min_le_left _ _)
      have hiQ : i ∈ GoldbachDensityCircle.majorArcIndices (QArc N) :=
        GoldbachDensityCircle.mem_majorArcIndices.mpr ⟨hv_pos, hv_Q, ha_lt, hcop⟩
      let w : ℝ := min (GoldbachDensityCircle.arcWidth N (PArc N) i.1) (ξv i.1)
      have hw_nn : 0 ≤ w := le_min (by unfold GoldbachDensityCircle.arcWidth; positivity)
        (le_min zero_le_one (by positivity))
      have hw_lt : w < 1 / 2 := (min_le_left _ _).trans_lt
        (GoldbachDensityCircle.arcWidth_lt_half hN0 hP0 hsmall hv_pos hv_Q)
      have hw_le_ξ : w ≤ ξv i.1 := min_le_right _ _
      have hI_eq :
          (∫ x : AddCircle (1 : ℝ), (arcSet i).indicator (fun y => ‖DDiff N y‖ ^ 2) x ∂AddCircle.haarAddCircle) =
            ∫ u : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
              (arcSet i).indicator (fun y => ‖DDiff N y‖ ^ 2)
                ((u + GoldbachDensityCircle.arcCenter i : ℝ) : AddCircle (1 : ℝ)) := by
        rw [← b6_intervalIntegral_eq_haar (GoldbachDensityCircle.arcCenter i - 1 / 2)]
        have hcomp := intervalIntegral.integral_comp_add_right
          (f := fun y : ℝ => (arcSet i).indicator (fun z => ‖DDiff N z‖ ^ 2) (y : AddCircle (1 : ℝ)))
          (GoldbachDensityCircle.arcCenter i) (a := -1 / 2) (b := 1 / 2)
        have ha1 : (-1 / 2 : ℝ) + GoldbachDensityCircle.arcCenter i = GoldbachDensityCircle.arcCenter i - 1 / 2 := by ring
        have hb1 : (1 / 2 : ℝ) + GoldbachDensityCircle.arcCenter i = GoldbachDensityCircle.arcCenter i - 1 / 2 + 1 := by ring
        rw [ha1, hb1] at hcomp
        exact hcomp.symm
      rw [hI_eq]
      have hfun_eq :
          ∀ u ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ),
            (arcSet i).indicator (fun y => ‖DDiff N y‖ ^ 2)
              ((u + GoldbachDensityCircle.arcCenter i : ℝ) : AddCircle (1 : ℝ)) =
            (Set.Icc (-w) w).indicator (fun u =>
              ‖FSum N (((i.2 : ℝ) / (i.1 : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N i.1 i.2 u‖ ^ 2) u := by
        intro u hu
        have hcoord : GoldbachDensityCircle.arcCoordinate i
            ((u + GoldbachDensityCircle.arcCenter i : ℝ) : AddCircle (1 : ℝ)) = u := by
          unfold GoldbachDensityCircle.arcCoordinate
          rw [AddCircle.coe_add, add_sub_cancel_right]
          exact AddCircle.equivIoc_coe_of_mem (by simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using hu)
        by_cases huw : |u| ≤ w
        · have huIcc : u ∈ Set.Icc (-w) w := abs_le.mp huw
          have hx_in : ((u + GoldbachDensityCircle.arcCenter i : ℝ) : AddCircle (1 : ℝ)) ∈ arcSet i := by
            change |GoldbachDensityCircle.arcCoordinate i _| ≤ w; rw [hcoord]; exact huw
          rw [Set.indicator_of_mem hx_in, Set.indicator_of_mem huIcc]
          have hJ_eq : JModel N ((u + GoldbachDensityCircle.arcCenter i : ℝ) : AddCircle (1 : ℝ)) =
              sApprox N i.1 i.2 u := by
            unfold JModel
            rw [GoldbachDensityCircle.arcModel_eq_of_mem _ hN0 hP0 hsmall _ hiQ
              (by rw [hcoord]; exact huw.trans (min_le_left _ _)), hcoord]
            unfold sApprox GoldbachDensity.majorProfile
            rw [div_mul_eq_div_div, ramanujan_reduce_lowest i.1 i.2 hv_pos]
            have hgcd : Nat.gcd i.2 i.1 = 1 := hcop
            simp [hgcd, wLap]
          rw [DDiff, hJ_eq, GoldbachDensityCircle.arcCenter, add_comm u]
        · have huNot : u ∉ Set.Icc (-w) w := fun h => huw (abs_le.mpr h)
          have hx_not : ((u + GoldbachDensityCircle.arcCenter i : ℝ) : AddCircle (1 : ℝ)) ∉ arcSet i := by
            change ¬ |GoldbachDensityCircle.arcCoordinate i _| ≤ w; rw [hcoord]; exact huw
          rw [Set.indicator_of_notMem hx_not, Set.indicator_of_notMem huNot]
      have hIcc_sub : Set.Icc (-w) w ⊆ Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
        fun u hu => ⟨by linarith [hu.1, hw_lt], by linarith [hu.2, hw_lt]⟩
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
        setIntegral_congr_fun measurableSet_Ioc hfun_eq,
        integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        Set.inter_eq_left.mpr hIcc_sub,
        setIntegral_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le (by linarith : -w ≤ w)]
      have hcont_i : Continuous (fun u : ℝ =>
          ‖FSum N (((i.2 : ℝ) / (i.1 : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N i.1 i.2 u‖ ^ 2) := by
        have hF_c : Continuous (FSum N) :=
          GoldbachDensityCircle.series_continuous (GoldbachDensityCircle.mangoldtWeight_summable (by linarith))
        have h1 : Continuous (fun u : ℝ => FSum N (((i.2 : ℝ) / (i.1 : ℝ) + u : ℝ) : AddCircle (1 : ℝ))) :=
          hF_c.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.add continuous_id))
        have hw_c : Continuous (fun u : ℝ => wLap N u) := by
          unfold wLap
          exact continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
        have h2 : Continuous (fun u : ℝ => sApprox N i.1 i.2 u) := by
          have hrew : (fun u : ℝ => sApprox N i.1 i.2 u) =
              fun u => (ramanujanSum i.1 i.2 / (i.1.totient : ℂ)) * (wLap N u)⁻¹ := by
            funext u; unfold sApprox; rw [div_mul_eq_div_div, div_eq_mul_inv]
          rw [hrew]
          exact continuous_const.mul (hw_c.inv₀ fun u => GoldbachDensity.phase_den_ne hN0 u)
        exact (h1.sub h2).norm.pow 2
      rw [intervalIntegral.integral_of_le (by linarith : -w ≤ w),
        intervalIntegral.integral_of_le (by linarith [hw_nn.trans hw_le_ξ])]
      exact setIntegral_mono_set hcont_i.integrableOn_Ioc
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    refine hmono.trans ?_
    refine (Finset.sum_le_sum harc_eval).trans ?_
    rw [GoldbachDensityCircle.sum_arcIndices]
    have hv_bound : ∀ v ∈ Finset.Icc 1 Vmax,
        (∑ a ∈ (Finset.range v).filter (fun a => a.Coprime v),
          ∫ u : ℝ in (-(ξv v))..(ξv v),
            ‖FSum N (((a : ℝ) / (v : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N v a u‖ ^ 2) ≤
          C5 * C1 * N * HVal N * (LVal N) ^ 2 / V := by
      intro v hv
      obtain ⟨hv1, hvM⟩ := Finset.mem_Icc.mp hv
      have hv_pos : 0 < v := hv1
      have hv_le_N : (v : ℝ) ≤ N := by
        have h1 : v ≤ QArc N := hvM.trans (min_le_left _ _)
        have h2 : (QArc N : ℝ) ≤ Real.sqrt N / 3 := Nat.floor_le (by positivity)
        have h3 : Real.sqrt N ≤ N := by have := Real.mul_self_sqrt hN0.le; nlinarith [Real.sqrt_nonneg N]
        have h4 : (v : ℝ) ≤ (QArc N : ℝ) := by exact_mod_cast h1
        linarith
      have hξv_pos : 0 < ξv v := lt_min zero_lt_one (by positivity)
      have hξv_le2 : ξv v ≤ 2 := (min_le_left _ _).trans (by norm_num)
      have hcont_v : ∀ b : ℕ, Continuous (fun u : ℝ =>
          ‖FSum N (((b : ℝ) / (v : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N v b u‖ ^ 2) := by
        intro b
        have hF_c : Continuous (FSum N) :=
          GoldbachDensityCircle.series_continuous (GoldbachDensityCircle.mangoldtWeight_summable (by linarith))
        have h1 : Continuous (fun u : ℝ => FSum N (((b : ℝ) / (v : ℝ) + u : ℝ) : AddCircle (1 : ℝ))) :=
          hF_c.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.add continuous_id))
        have hw_c : Continuous (fun u : ℝ => wLap N u) := by
          unfold wLap
          exact continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
        have h2 : Continuous (fun u : ℝ => sApprox N v b u) := by
          have hrew : (fun u : ℝ => sApprox N v b u) =
              fun u => (ramanujanSum v b / (v.totient : ℂ)) * (wLap N u)⁻¹ := by
            funext u; unfold sApprox; rw [div_mul_eq_div_div, div_eq_mul_inv]
          rw [hrew]
          exact continuous_const.mul (hw_c.inv₀ fun u => GoldbachDensity.phase_den_ne hN0 u)
        exact (h1.sub h2).norm.pow 2
      calc
        (∑ a ∈ (Finset.range v).filter (fun a => a.Coprime v),
            ∫ u : ℝ in (-(ξv v))..(ξv v),
              ‖FSum N (((a : ℝ) / (v : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N v a u‖ ^ 2)
            ≤ ∑ b ∈ Finset.range v, ∫ u : ℝ in (-(ξv v))..(ξv v),
                ‖FSum N (((b : ℝ) / (v : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N v b u‖ ^ 2 := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              intro b _ _; exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
        _ = ∫ u : ℝ in (-(ξv v))..(ξv v), ∑ b ∈ Finset.range v,
              ‖FSum N (((b : ℝ) / (v : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N v b u‖ ^ 2 :=
              (b6_intervalIntegral_finset_sum _ _ fun b _ => (hcont_v b).intervalIntegrable (-(ξv v)) (ξv v) (μ := volume)).symm
        _ ≤ C5 * (v : ℝ) * N * ξv v * (LVal N) ^ 2 := hVar N (ξv v) v hN hv1 hv_le_N hξv_pos hξv_le2
        _ ≤ C5 * (v : ℝ) * N * (C1 * HVal N / ((v : ℝ) * V)) * (LVal N) ^ 2 := by
              have : ξv v ≤ C1 * HVal N / ((v : ℝ) * V) := min_le_right _ _
              gcongr
        _ = C5 * C1 * N * HVal N * (LVal N) ^ 2 / V := by
              have hv_ne : (v : ℝ) ≠ 0 := by exact_mod_cast hv_pos.ne'
              field_simp [hv_ne, hV_pos.ne']
    calc
      (∑ v ∈ Finset.Icc 1 Vmax, ∑ a ∈ (Finset.range v).filter (fun a => a.Coprime v),
          ∫ u : ℝ in (-(ξv v))..(ξv v),
            ‖FSum N (((a : ℝ) / (v : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) - sApprox N v a u‖ ^ 2)
          ≤ ∑ _v ∈ Finset.Icc 1 Vmax, (C5 * C1 * N * HVal N * (LVal N) ^ 2 / V) :=
            Finset.sum_le_sum hv_bound
      _ = (Vmax : ℝ) * (C5 * C1 * N * HVal N * (LVal N) ^ 2 / V) := by
            rw [Finset.sum_const, nsmul_eq_mul]; simp
      _ ≤ (C1 * N * HVal N / V) * (C5 * C1 * N * HVal N * (LVal N) ^ 2 / V) := by
            have hVmax_le : (Vmax : ℝ) ≤ C1 * N * HVal N / V :=
              (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
            exact mul_le_mul_of_nonneg_right hVmax_le (by positivity)
      _ = C5 * C1 ^ 2 * N ^ 2 * (HVal N) ^ 2 * (LVal N) ^ 2 / V ^ 2 := by ring
      _ = C5 * C1 ^ 2 * N * HVal N * LVal N * Real.sqrt ((k : ℝ) / h) := by
            rw [hV_sq]
            have hinv : Real.sqrt (h / (k : ℝ)) * Real.sqrt ((k : ℝ) / h) = 1 := by
              rw [← Real.sqrt_mul (by positivity)]
              have : h / (k : ℝ) * ((k : ℝ) / h) = 1 := by field_simp [hh_pos.ne', hk_pos.ne']
              rw [this, Real.sqrt_one]
            have hsq_ne : Real.sqrt (h / (k : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hh_pos hk_pos)).ne'
            have hH_ne : HVal N ≠ 0 := by linarith
            have hL_ne : LVal N ≠ 0 := by linarith
            field_simp [hN0.ne', hH_ne, hL_ne, hsq_ne]
            exact hinv.symm
      _ ≤ C5 * C1 ^ 2 * N * Real.sqrt ((k : ℝ) / h) * (LVal N) ^ 2 := by
            have hHL : HVal N * LVal N ≤ (LVal N) ^ 2 := by nlinarith [hH_le_L, hL_ge2]
            have h1 := mul_le_mul_of_nonneg_left hHL (show 0 ≤ C5 * C1 ^ 2 * N * Real.sqrt ((k : ℝ) / h) by positivity)
            linarith
  -- Step 5: Integrate pointwise bound over Ω and combine all 4 terms
  have hD2_lift_int : ∀ (j : ℕ), IntervalIntegrable
      (fun t : ℝ => ‖DDiff N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) volume (-1 / h) (1 / h) := by
    intro j
    obtain ⟨M, hM⟩ := hD2_bdd
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (-1 / h) (1 / h))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => ‖DDiff N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2)
        (volume.restrict (Set.uIoc (-1 / h) (1 / h))) :=
      (hD2_meas.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.add continuous_id)).measurable).aestronglyMeasurable
    exact intervalIntegrable_iff.mpr
      ((MeasureTheory.MemLp.of_bound hmeas M (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hM _)).integrable le_rfl)
  have hbig_lift_int : ∀ (j : ℕ), IntervalIntegrable
      (fun t : ℝ => if V < ‖JModel N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖
        then ‖DDiff N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 else 0) volume (-1 / h) (1 / h) := by
    intro j
    obtain ⟨M, hM⟩ := hbig_bdd
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (-1 / h) (1 / h))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => if V < ‖JModel N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖
          then ‖DDiff N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 else 0)
        (volume.restrict (Set.uIoc (-1 / h) (1 / h))) :=
      (hbig_meas_fun.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.add continuous_id)).measurable).aestronglyMeasurable
    exact intervalIntegrable_iff.mpr
      ((MeasureTheory.MemLp.of_bound hmeas M (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]; exact hM _)).integrable le_rfl)
  have hFs_int_j : ∀ j : ℕ, IntervalIntegrable
      (fun t : ℝ => ‖FSum N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) -
        sApprox N q (aj j) (θ + t)‖ ^ 2) volume (-1 / h) (1 / h) := by
    intro j
    have heq : (fun t : ℝ => ‖FSum N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) -
        sApprox N q (aj j) (θ + t)‖ ^ 2) =
        fun t => ‖FSum N (((aj j : ℝ) / (q : ℝ) + (θ + t) : ℝ) : AddCircle (1 : ℝ)) -
          sApprox N q (aj j) (θ + t)‖ ^ 2 := funext (fun t => by rw [hx_eq_aj j t])
    rw [heq]
    exact ((hFs_cont (aj j)).comp (continuous_const.add continuous_id)).intervalIntegrable (-1 / h) (1 / h) (μ := volume)
  have hsum_step :
      (∑ j ∈ Finset.range k,
        ∫ t : ℝ in (-1 / h)..(1 / h),
          ‖DDiff N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) ≤
      C1' * (∑ j ∈ Finset.range k,
        ∫ t : ℝ in (-1 / h)..(1 / h),
          ‖FSum N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) -
            sApprox N q (aj j) (θ + t)‖ ^ 2) +
        (C1' * N * (HVal N) ^ 2 + 3 * V ^ 2) * (2 * (k : ℝ) / h) +
      ∑ j ∈ Finset.range k,
        ∫ t : ℝ in (-1 / h)..(1 / h),
          (if V < ‖JModel N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖
            then ‖DDiff N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 else 0) := by
    have hj_step : ∀ j ∈ Finset.range k,
        (∫ t : ℝ in (-1 / h)..(1 / h),
          ‖DDiff N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) ≤
        C1' * (∫ t : ℝ in (-1 / h)..(1 / h),
          ‖FSum N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) -
            sApprox N q (aj j) (θ + t)‖ ^ 2) +
          (C1' * N * (HVal N) ^ 2 + 3 * V ^ 2) * (2 / h) +
        (∫ t : ℝ in (-1 / h)..(1 / h),
          if V < ‖JModel N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖
            then ‖DDiff N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 else 0) := by
      intro j hj
      have hconst_int : IntervalIntegrable (fun _ : ℝ => C1' * N * (HVal N) ^ 2 + 3 * V ^ 2) volume (-1 / h) (1 / h) :=
        intervalIntegrable_const
      have hneg1h : (-1 : ℝ) / h ≤ 1 / h := by rw [neg_div]; linarith [div_pos zero_lt_one hh_pos]
      have hmono_j := intervalIntegral.integral_mono_on hneg1h
        (hD2_lift_int j)
        ((((hFs_int_j j).const_mul C1').add hconst_int).add (hbig_lift_int j))
        (fun t _ => by
          have := hpt_bound j hj t
          dsimp only at this ⊢
          linarith)
      rw [intervalIntegral.integral_add (((hFs_int_j j).const_mul C1').add hconst_int) (hbig_lift_int j),
        intervalIntegral.integral_add ((hFs_int_j j).const_mul C1') hconst_int,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono_j
      have hlen : (1 / h) - (-1 / h) = 2 / h := by ring
      rw [hlen, mul_comm (2 / h)] at hmono_j
      exact hmono_j
    refine (Finset.sum_le_sum hj_step).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have : (k : ℝ) * ((C1' * N * (HVal N) ^ 2 + 3 * V ^ 2) * (2 / h)) =
        (C1' * N * (HVal N) ^ 2 + 3 * V ^ 2) * (2 * (k : ℝ) / h) := by ring
    linarith
  have hmult := b6_multiplicity_bound (β := β) hk hkh
    (fun x => if V < ‖JModel N x‖ then ‖DDiff N x‖ ^ 2 else 0)
    (fun x => by split_ifs <;> positivity) hbig_meas_fun hbig_bdd
  have hterm2 : (C1' * N * (HVal N) ^ 2) * (2 * (k : ℝ) / h) ≤
      2 * C1' * N * Real.sqrt ((k : ℝ) / h) * (LVal N) ^ 2 := by
    have hkh_le_sq : (k : ℝ) / h ≤ Real.sqrt ((k : ℝ) / h) := by
      have h1 : (k : ℝ) / h = Real.sqrt ((k : ℝ) / h) * Real.sqrt ((k : ℝ) / h) :=
        (Real.mul_self_sqrt (by positivity)).symm
      conv_lhs => rw [h1]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hkh_le1
    have hH2 : (HVal N) ^ 2 ≤ (LVal N) ^ 2 := pow_le_pow_left₀ (by linarith) hH_le_L 2
    calc
      (C1' * N * (HVal N) ^ 2) * (2 * (k : ℝ) / h)
          = 2 * C1' * N * ((k : ℝ) / h) * (HVal N) ^ 2 := by ring
      _ ≤ 2 * C1' * N * Real.sqrt ((k : ℝ) / h) * (LVal N) ^ 2 := by gcongr
  have hterm3 : (3 * V ^ 2) * (2 * (k : ℝ) / h) ≤ 6 * N * Real.sqrt ((k : ℝ) / h) * (LVal N) ^ 2 := by
    rw [hV_sq]
    have hsq_prod : Real.sqrt (h / (k : ℝ)) * ((k : ℝ) / h) = Real.sqrt ((k : ℝ) / h) := by
      have h1 : (Real.sqrt (h / (k : ℝ)) * ((k : ℝ) / h)) ^ 2 = (k : ℝ) / h := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hh_pos.le hk_pos.le)]
        field_simp [hh_pos.ne', hk_pos.ne']
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (h / (k : ℝ)) * ((k : ℝ) / h)), h1]
    have hHL : HVal N * LVal N ≤ (LVal N) ^ 2 := by nlinarith [hH_le_L, hL_ge2]
    have heq : 3 * (N * HVal N * LVal N * Real.sqrt (h / (k : ℝ))) * (2 * (k : ℝ) / h) =
        6 * N * (Real.sqrt (h / (k : ℝ)) * ((k : ℝ) / h)) * (HVal N * LVal N) := by ring
    rw [heq, hsq_prod]
    exact mul_le_mul_of_nonneg_left hHL (by positivity)
  have hterm1 : C1' * (∑ j ∈ Finset.range k,
        ∫ t : ℝ in (-1 / h)..(1 / h),
          ‖FSum N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) -
            sApprox N q (aj j) (θ + t)‖ ^ 2) ≤
      2 * C1' * C5 * N * Real.sqrt ((k : ℝ) / h) * (LVal N) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hFs_bound (by positivity : 0 ≤ C1')
    linarith
  have hterm4 :
      (∑ j ∈ Finset.range k,
        ∫ t : ℝ in (-1 / h)..(1 / h),
          if V < ‖JModel N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖
            then ‖DDiff N ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 else 0) ≤
      9 * C5 * C1 ^ 2 * N * Real.sqrt ((k : ℝ) / h) * (LVal N) ^ 2 := by
    have := hmult.trans (mul_le_mul_of_nonneg_left hbig_bound (by norm_num : (0 : ℝ) ≤ 9))
    linarith
  have hdist : (C1' * N * (HVal N) ^ 2 + 3 * V ^ 2) * (2 * (k : ℝ) / h) =
      (C1' * N * (HVal N) ^ 2) * (2 * (k : ℝ) / h) + (3 * V ^ 2) * (2 * (k : ℝ) / h) := by ring
  rw [hdist] at hsum_step
  have hC7eq : C7 * N * Real.sqrt ((k : ℝ) / h) * (LVal N) ^ 2 =
      2 * C1' * C5 * N * Real.sqrt ((k : ℝ) / h) * (LVal N) ^ 2 +
        2 * C1' * N * Real.sqrt ((k : ℝ) / h) * (LVal N) ^ 2 +
        6 * N * Real.sqrt ((k : ℝ) / h) * (LVal N) ^ 2 +
        9 * C5 * C1 ^ 2 * N * Real.sqrt ((k : ℝ) / h) * (LVal N) ^ 2 := by dsimp [C7]; ring
  linarith [hsum_step, hterm1, hterm2, hterm3, hterm4, hC7eq]

end KCDevAdd

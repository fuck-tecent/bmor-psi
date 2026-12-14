import Conjectures.Goldbach.Ogp12SmallPrimes.Axis

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Gaussian

open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open MeasureTheory Set Filter
noncomputable section

def primeIntegral (y : ℝ) : ℝ :=
  (∫ u in Set.Ici (2 : ℝ), ∫ v : ℝ,
    let w := ((1 : ℕ) : ℝ) * u ^ 2 + ((1 : ℕ) : ℝ) * v ^ 2
    if 3 ≤ w ∧ w ≤ y then 1 / (Real.log u * Real.log w) else 0) / 2

def unweightedIntegral (y : ℝ) : ℝ :=
  ∫ u in Set.Ici (2 : ℝ), ∫ v : ℝ,
    if u ^ 2 + v ^ 2 ≤ y then 1 / Real.log u else 0

lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

lemma one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

lemma one_le_log_four : (1 : ℝ) ≤ Real.log 4 := by
  exact one_le_log_three.trans (Real.log_le_log (by norm_num) (by norm_num))

lemma inv_log_two_le_two : 1 / Real.log 2 ≤ 2 := by
  rw [div_le_iff₀ (by linarith [half_le_log_two])]
  linarith [half_le_log_two]

lemma hasDerivAt_neg_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x => -(1 / Real.log x)) (1 / (t * Real.log t ^ 2)) t := by
  have ht0 : t ≠ 0 := by linarith
  have hl0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have h2 := ((Real.hasDerivAt_log ht0).inv hl0).neg
  convert h2 using 1
  · ext x; simp [one_div]
  · field_simp

lemma inv_log_eq_integral {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    1 / Real.log a = 1 / Real.log b + ∫ t in a..b, 1 / (t * Real.log t ^ 2) := by
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x => -(1 / Real.log x)) (1 / (t * Real.log t ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hasDerivAt_neg_inv_log (ha.trans_le ht.1)
  have hc : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t ^ 2)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht1 : 1 < t := ha.trans_le ht.1
    have ht0 : t ≠ 0 := by linarith
    have hl0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    exact (continuousAt_const.div
      (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2))
      (mul_ne_zero ht0 (pow_ne_zero 2 hl0))).continuousWithinAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)
  linarith

lemma integral_inv_t_log_sq_le {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / (t * Real.log t ^ 2) ≤ 1 / Real.log a := by
  have ha1 : 1 < a := by linarith
  have hb1 : 1 < b := ha1.trans_le hab
  have h := inv_log_eq_integral ha1 hab
  have hbpos : 0 ≤ 1 / Real.log b := by positivity [Real.log_pos hb1]
  linarith

lemma indicator_inv_log_integral {c a b : ℝ} (hc : 1 < c) (hca : c ≤ a) (hab : a ≤ b) :
    ∫ t in c..b, (if a ≤ t then 1 / (t * Real.log t ^ 2) else 0) =
      1 / Real.log a - 1 / Real.log b := by
  have hcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t ^ 2)) (Set.Icc c b) := by
    intro t ht
    have ht1 : 1 < t := hc.trans_le ht.1
    have ht0 : t ≠ 0 := by linarith
    have hl0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    exact (continuousAt_const.div
      (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2))
      (mul_ne_zero ht0 (pow_ne_zero 2 hl0))).continuousWithinAt
  have hi1 : IntervalIntegrable (fun t : ℝ => if a ≤ t then 1 / (t * Real.log t ^ 2) else 0)
      volume c a := by
    have h0 : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume c a := intervalIntegrable_const
    refine h0.congr_ae ?_
    have hne : ∀ᵐ t ∂volume, t ≠ a := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with t hmem ht
    rw [Set.uIoc_of_le hca] at hmem
    have hlt : t < a := lt_of_le_of_ne hmem.2 ht
    simp [not_le.mpr hlt]
  have hi2 : IntervalIntegrable (fun t : ℝ => if a ≤ t then 1 / (t * Real.log t ^ 2) else 0)
      volume a b := by
    have hg : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t ^ 2)) volume a b :=
      (hcont.mono (by rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_left hca)).intervalIntegrable
    refine hg.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t hmem
    rw [Set.uIoc_of_le hab] at hmem
    simp [hmem.1.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hz : ∫ t in c..a, (if a ≤ t then 1 / (t * Real.log t ^ 2) else 0) = 0 := by
    rw [intervalIntegral.integral_of_le hca]
    refine integral_eq_zero_of_ae ?_
    have hne : ∀ᵐ t ∂volume, t ≠ a := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t hmem ht
    simp [not_le.mpr (lt_of_le_of_ne hmem.2 ht)]
  have h2 : ∫ t in a..b, (if a ≤ t then 1 / (t * Real.log t ^ 2) else 0) =
      ∫ t in a..b, 1 / (t * Real.log t ^ 2) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    simp [ht.1.le]
  rw [hz, zero_add, h2]
  linarith [inv_log_eq_integral (hc.trans_le hca) hab]

def primeIntegrand (y : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 3 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ y then
    1 / (Real.log p.1 * Real.log (p.1 ^ 2 + p.2 ^ 2)) else 0

def unweightedIntegrand (y : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ^ 2 + p.2 ^ 2 ≤ y then 1 / Real.log p.1 else 0

lemma primeIntegral_eq_prod_iterated (y : ℝ) :
    primeIntegral y = (∫ u in Set.Ici (2 : ℝ), ∫ v : ℝ, primeIntegrand y (u, v)) / 2 := by
  unfold primeIntegral primeIntegrand
  congr 1
  refine setIntegral_congr_fun measurableSet_Ici fun u _ => ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [Nat.cast_one, one_mul]

lemma primeIntegrand_nonneg {y : ℝ} {p : ℝ × ℝ} (hp : 2 ≤ p.1) : 0 ≤ primeIntegrand y p := by
  unfold primeIntegrand
  split
  next h =>
    have h1 : 0 < Real.log p.1 := Real.log_pos (by linarith)
    have h2 : 0 < Real.log (p.1 ^ 2 + p.2 ^ 2) := Real.log_pos (by linarith [h.1])
    positivity
  next => exact le_rfl

lemma primeIntegrand_le_two {y : ℝ} {p : ℝ × ℝ} (hp : 2 ≤ p.1) : primeIntegrand y p ≤ 2 := by
  unfold primeIntegrand
  split
  next h =>
    have h1 : (1 / 2 : ℝ) ≤ Real.log p.1 :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) hp)
    have h2 : (1 : ℝ) ≤ Real.log (p.1 ^ 2 + p.2 ^ 2) :=
      one_le_log_three.trans (Real.log_le_log (by norm_num) h.1)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  next => norm_num

lemma unweightedIntegrand_nonneg {y : ℝ} {p : ℝ × ℝ} (hp : 2 ≤ p.1) :
    0 ≤ unweightedIntegrand y p := by
  unfold unweightedIntegrand
  split
  next =>
    have h1 : 0 < Real.log p.1 := Real.log_pos (by linarith)
    positivity
  next => exact le_rfl

lemma unweightedIntegrand_le_two {y : ℝ} {p : ℝ × ℝ} (hp : 2 ≤ p.1) :
    unweightedIntegrand y p ≤ 2 := by
  unfold unweightedIntegrand
  split
  next =>
    have h1 : (1 / 2 : ℝ) ≤ Real.log p.1 :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) hp)
    rw [div_le_iff₀ (by linarith)]
    linarith
  next => norm_num

lemma measurable_primeIntegrand (y : ℝ) : Measurable (primeIntegrand y) := by
  unfold primeIntegrand
  have hsum : Measurable (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) :=
    (measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_le measurable_const hsum).inter (measurableSet_le hsum measurable_const)
  · exact measurable_const.div
      ((Real.measurable_log.comp measurable_fst).mul (Real.measurable_log.comp hsum))

lemma measurable_unweightedIntegrand (y : ℝ) : Measurable (unweightedIntegrand y) := by
  unfold unweightedIntegrand
  have hsum : Measurable (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) :=
    (measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_le hsum measurable_const
  · exact measurable_const.div (Real.measurable_log.comp measurable_fst)

lemma ae_fst_ge_two :
    ∀ᵐ p ∂((volume.restrict (Set.Ici (2 : ℝ))).prod (volume : Measure ℝ)), 2 ≤ p.1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ici)

lemma integrable_box_bound {f : ℝ × ℝ → ℝ} {y C : ℝ} (hC : 0 ≤ C)
    (hm : Measurable f)
    (hb : ∀ p : ℝ × ℝ, 2 ≤ p.1 → ‖f p‖ ≤ C)
    (hsupp : ∀ p : ℝ × ℝ, 2 ≤ p.1 → f p ≠ 0 → p.1 ^ 2 + p.2 ^ 2 ≤ y) :
    Integrable f ((volume.restrict (Set.Ici (2 : ℝ))).prod volume) := by
  let R := Real.sqrt (max y 0) + 2
  let B : Set (ℝ × ℝ) := Set.Icc (2 : ℝ) R ×ˢ Set.Icc (-R) R
  have hBmeas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hBfin : ((volume.restrict (Set.Ici (2 : ℝ))).prod volume) B < ⊤ := by
    rw [Measure.prod_prod]
    have h1 : volume.restrict (Set.Ici (2 : ℝ)) (Set.Icc (2 : ℝ) R) < ⊤ :=
      (Measure.restrict_apply_le _ _).trans_lt measure_Icc_lt_top
    have h2 : volume (Set.Icc (-R) R) < ⊤ := measure_Icc_lt_top
    exact ENNReal.mul_lt_top h1 h2
  have hdom : Integrable (B.indicator (fun _ => C)) ((volume.restrict (Set.Ici (2 : ℝ))).prod volume) :=
    (integrableOn_const (hs := hBfin.ne)).integrable_indicator hBmeas
  refine hdom.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_fst_ge_two] with p hp
  by_cases hf : f p = 0
  · rw [hf, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => hC) p
  · have hle : p.1 ^ 2 + p.2 ^ 2 ≤ max y 0 := (hsupp p hp hf).trans (le_max_left _ _)
    have hp1 : p.1 ≤ R := by
      have : p.1 ≤ Real.sqrt (max y 0) :=
        (Real.le_sqrt (by linarith) (le_max_right _ _)).mpr (by nlinarith)
      linarith
    have hp2 : |p.2| ≤ R := by
      have : |p.2| ≤ Real.sqrt (max y 0) :=
        (Real.le_sqrt (abs_nonneg _) (le_max_right _ _)).mpr (by rw [sq_abs]; nlinarith)
      linarith
    have hpB : p ∈ B := ⟨⟨hp, hp1⟩, abs_le.mp hp2⟩
    rw [Set.indicator_of_mem hpB]
    exact hb p hp

lemma integrable_primeIntegrand (y : ℝ) :
    Integrable (primeIntegrand y) ((volume.restrict (Set.Ici (2 : ℝ))).prod volume) := by
  refine integrable_box_bound (y := y) (C := 2) (by norm_num) (measurable_primeIntegrand y) ?_ ?_
  · intro p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (primeIntegrand_nonneg hp)]
    exact primeIntegrand_le_two hp
  · intro p _ hne
    by_contra h
    exact hne (by simp [primeIntegrand, h])

lemma integrable_unweightedIntegrand (y : ℝ) :
    Integrable (unweightedIntegrand y) ((volume.restrict (Set.Ici (2 : ℝ))).prod volume) := by
  refine integrable_box_bound (y := y) (C := 2) (by norm_num) (measurable_unweightedIntegrand y) ?_ ?_
  · intro p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (unweightedIntegrand_nonneg hp)]
    exact unweightedIntegrand_le_two hp
  · intro p _ hne
    by_contra h
    exact hne (by simp [unweightedIntegrand, h])

lemma primeIntegral_nonneg (y : ℝ) : 0 ≤ primeIntegral y := by
  rw [primeIntegral_eq_prod_iterated]
  refine div_nonneg (setIntegral_nonneg measurableSet_Ici fun u hu => ?_) (by norm_num)
  exact integral_nonneg fun v => primeIntegrand_nonneg hu

lemma primeIntegral_zero : primeIntegral 0 = 0 := by
  rw [primeIntegral_eq_prod_iterated]
  have h0 : ∀ u ∈ Set.Ici (2 : ℝ), ∀ v : ℝ, primeIntegrand 0 (u, v) = 0 := by
    intro u hu v
    have hgt : ¬ (u ^ 2 + v ^ 2 ≤ (0 : ℝ)) := by nlinarith [Set.mem_Ici.mp hu]
    simp [primeIntegrand, hgt]
  rw [setIntegral_eq_zero_of_forall_eq_zero fun u hu => by
    simp only [h0 u hu, integral_zero], zero_div]

lemma unweightedIntegral_nonneg (y : ℝ) : 0 ≤ unweightedIntegral y := by
  refine setIntegral_nonneg measurableSet_Ici fun u hu => ?_
  exact integral_nonneg fun v => unweightedIntegrand_nonneg (p := (u, v)) hu

lemma unweightedIntegral_eq_intervalIntegral {y : ℝ} (hy : 4 ≤ y) :
    unweightedIntegral y = 2 * ∫ u in (2 : ℝ)..Real.sqrt y, arcHeight y u / Real.log u := by
  have hy0 : 0 ≤ y := by linarith
  have h2R : 2 ≤ Real.sqrt y := (Real.le_sqrt (by norm_num) hy0).mpr (by linarith)
  have hinner (u : ℝ) (hu : 2 ≤ u) :
      (∫ v : ℝ, if u ^ 2 + v ^ 2 ≤ y then 1 / Real.log u else 0) =
        if u ≤ Real.sqrt y then 2 * (arcHeight y u / Real.log u) else 0 := by
    split
    next hle =>
      have hu2 : u ^ 2 ≤ y := (Real.le_sqrt (by linarith) hy0).mp hle
      have hset : ∀ v : ℝ, (if u ^ 2 + v ^ 2 ≤ y then 1 / Real.log u else 0) =
          (Set.Icc (-arcHeight y u) (arcHeight y u)).indicator (fun _ => 1 / Real.log u) v := by
        intro v
        have hiff : u ^ 2 + v ^ 2 ≤ y ↔ v ∈ Set.Icc (-arcHeight y u) (arcHeight y u) := by
          rw [Set.mem_Icc, ← abs_le, arcHeight, Real.le_sqrt (abs_nonneg v) (sub_nonneg.mpr hu2),
            sq_abs]
          constructor <;> intro h <;> linarith
        by_cases hv : u ^ 2 + v ^ 2 ≤ y
        · rw [ite_eq_left hv, Set.indicator_of_mem (hiff.mp hv)]
        · rw [ite_eq_right hv, Set.indicator_of_notMem (mt hiff.mpr hv)]
      simp_rw [hset]
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Measure.real_def, Real.volume_Icc]
      have hnn : 0 ≤ arcHeight y u := Real.sqrt_nonneg _
      rw [show arcHeight y u - -arcHeight y u = 2 * arcHeight y u by ring,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    next hgt =>
      have hu2 : y < u ^ 2 := by
        by_contra h
        exact hgt ((Real.le_sqrt (by linarith) hy0).mpr (not_lt.mp h))
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun v => ?_)
      have : ¬ (u ^ 2 + v ^ 2 ≤ y) := by nlinarith [sq_nonneg v]
      simp [this]
  rw [unweightedIntegral, setIntegral_congr_fun measurableSet_Ici hinner]
  have hrew : ∀ u ∈ Set.Ici (2 : ℝ),
      (if u ≤ Real.sqrt y then 2 * (arcHeight y u / Real.log u) else 0) =
      (Set.Icc (2 : ℝ) (Real.sqrt y)).indicator (fun u => 2 * (arcHeight y u / Real.log u)) u := by
    intro u hu
    by_cases h : u ≤ Real.sqrt y
    · rw [ite_eq_left h, Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hu, h⟩)]
    · rw [ite_eq_right h, Set.indicator_of_notMem (fun hm => h (Set.mem_Icc.mp hm).2)]
  rw [setIntegral_congr_fun measurableSet_Ici hrew, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_self_of_subset_right Set.Icc_subset_Ici_self,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2R,
    intervalIntegral.integral_const_mul]

theorem unweightedIntegral_mono : Monotone unweightedIntegral := by
  intro s t hst
  have hs := integrable_unweightedIntegrand s
  have ht := integrable_unweightedIntegrand t
  change ∫ u in Set.Ici (2 : ℝ), ∫ v : ℝ, unweightedIntegrand s (u, v) ≤
    ∫ u in Set.Ici (2 : ℝ), ∫ v : ℝ, unweightedIntegrand t (u, v)
  rw [← MeasureTheory.integral_prod _ hs, ← MeasureTheory.integral_prod _ ht]
  refine integral_mono_ae hs ht ?_
  filter_upwards [ae_fst_ge_two] with p hp
  unfold unweightedIntegrand
  by_cases h : p.1 ^ 2 + p.2 ^ 2 ≤ s
  · rw [ite_eq_left h, ite_eq_left (h.trans hst)]
  · rw [ite_eq_right h]
    exact unweightedIntegrand_nonneg hp

theorem two_mul_primeIntegral_eq {X : ℝ} (hX : 4 ≤ X) :
    2 * primeIntegral X =
      unweightedIntegral X / Real.log X +
        ∫ t in (3 : ℝ)..X, unweightedIntegral t / (t * Real.log t ^ 2) := by
  have h3X : (3 : ℝ) ≤ X := by linarith
  have hX0 : 0 ≤ X := by linarith
  let μ := (volume.restrict (Set.Ici (2 : ℝ))).prod (volume : Measure ℝ)
  let ν := volume.restrict (Set.Ioc (3 : ℝ) X)
  let K : (ℝ × ℝ) → ℝ → ℝ := fun p t =>
    if p.1 ^ 2 + p.2 ^ 2 ≤ t then 1 / (Real.log p.1 * (t * Real.log t ^ 2)) else 0
  have hKmeas : Measurable (Function.uncurry K) := by
    unfold Function.uncurry K
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le
        (((measurable_fst.comp measurable_fst).pow_const 2).add
          ((measurable_snd.comp measurable_fst).pow_const 2))
        measurable_snd
    · exact measurable_const.div
        ((Real.measurable_log.comp (measurable_fst.comp measurable_fst)).mul
          (measurable_snd.mul ((Real.measurable_log.comp measurable_snd).pow_const 2)))
  have hKint : Integrable (Function.uncurry K) (μ.prod ν) := by
    let R := Real.sqrt X + 2
    let B : Set (ℝ × ℝ) := Set.Icc (2 : ℝ) R ×ˢ Set.Icc (-R) R
    let Cset : Set ((ℝ × ℝ) × ℝ) := B ×ˢ Set.Ioc (3 : ℝ) X
    have hBmeas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
    have hCmeas : MeasurableSet Cset := hBmeas.prod measurableSet_Ioc
    have hBfin : μ B < ⊤ := by
      dsimp only [μ, B]
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top
        ((Measure.restrict_apply_le _ _).trans_lt measure_Icc_lt_top) measure_Icc_lt_top
    have hNfin : ν (Set.Ioc (3 : ℝ) X) < ⊤ := by
      dsimp only [ν]
      exact (Measure.restrict_apply_le _ _).trans_lt measure_Ioc_lt_top
    have hCfin : (μ.prod ν) Cset < ⊤ := by
      dsimp only [Cset]
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top hBfin hNfin
    have hdom : Integrable (Cset.indicator (fun _ => (2 : ℝ))) (μ.prod ν) :=
      (integrableOn_const (hs := hCfin.ne)).integrable_indicator hCmeas
    refine hdom.mono' hKmeas.aestronglyMeasurable ?_
    have hae1 : ∀ᵐ q ∂(μ.prod ν), 2 ≤ q.1.1 := Measure.quasiMeasurePreserving_fst.ae ae_fst_ge_two
    have hae2 : ∀ᵐ q ∂(μ.prod ν), q.2 ∈ Set.Ioc (3 : ℝ) X :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae1, hae2] with q hq1 hq2
    change ‖K q.1 q.2‖ ≤ Cset.indicator (fun _ => (2 : ℝ)) q
    unfold K
    by_cases hle : q.1.1 ^ 2 + q.1.2 ^ 2 ≤ q.2
    · rw [ite_eq_left hle]
      have hleX : q.1.1 ^ 2 + q.1.2 ^ 2 ≤ X := hle.trans hq2.2
      have h1 : q.1.1 ≤ R := by
        have : q.1.1 ≤ Real.sqrt X := (Real.le_sqrt (by linarith) hX0).mpr (by nlinarith)
        linarith
      have h2 : |q.1.2| ≤ R := by
        have : |q.1.2| ≤ Real.sqrt X := (Real.le_sqrt (abs_nonneg _) hX0).mpr (by rw [sq_abs]; nlinarith)
        linarith
      have hmem : q ∈ Cset := ⟨⟨⟨hq1, h1⟩, abs_le.mp h2⟩, hq2⟩
      rw [Set.indicator_of_mem hmem]
      have hl1 : (1 / 2 : ℝ) ≤ Real.log q.1.1 :=
        half_le_log_two.trans (Real.log_le_log (by norm_num) hq1)
      have hl2 : (1 : ℝ) ≤ Real.log q.2 :=
        one_le_log_three.trans (Real.log_le_log (by norm_num) hq2.1.le)
      have ht3 : (3 : ℝ) ≤ q.2 := hq2.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      have h2' : (3 : ℝ) ≤ q.2 * Real.log q.2 ^ 2 := by nlinarith [one_le_pow₀ hl2 (n := 2)]
      nlinarith
    · rw [ite_eq_right hle, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by norm_num) q
  have hswap := MeasureTheory.integral_integral_swap hKint
  have hlhs : (∫ p, (∫ t, K p t ∂ν) ∂μ) =
      2 * primeIntegral X - unweightedIntegral X / Real.log X := by
    have hcongr : ∀ᵐ p ∂μ, (∫ t, K p t ∂ν) =
        primeIntegrand X p - unweightedIntegrand X p / Real.log X := by
      filter_upwards [ae_fst_ge_two] with p hp
      have hrew : (∫ t, K p t ∂ν) =
          (1 / Real.log p.1) * ∫ t in (3 : ℝ)..X,
            (if p.1 ^ 2 + p.2 ^ 2 ≤ t then 1 / (t * Real.log t ^ 2) else 0) := by
        rw [intervalIntegral.integral_of_le h3X, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        unfold K
        split
        · ring
        · ring
      rw [hrew]
      have h3p : 3 ≤ p.1 ^ 2 + p.2 ^ 2 := by nlinarith [sq_nonneg p.2]
      by_cases hleX : p.1 ^ 2 + p.2 ^ 2 ≤ X
      · rw [indicator_inv_log_integral (by norm_num : (1 : ℝ) < 3) h3p hleX]
        simp only [primeIntegrand, unweightedIntegrand, h3p, hleX, and_self, ite_true]
        ring
      · have hzero : ∫ t in (3 : ℝ)..X,
            (if p.1 ^ 2 + p.2 ^ 2 ≤ t then 1 / (t * Real.log t ^ 2) else 0) = 0 := by
          rw [intervalIntegral.integral_of_le h3X]
          refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
          have hgt : ¬ (p.1 ^ 2 + p.2 ^ 2 ≤ t) := by linarith [ht.2]
          simp [hgt]
        rw [hzero, mul_zero]
        simp [primeIntegrand, unweightedIntegrand, hleX]
    rw [integral_congr_ae hcongr,
      integral_sub (integrable_primeIntegrand X) ((integrable_unweightedIntegrand X).div_const _),
      integral_div, MeasureTheory.integral_prod _ (integrable_primeIntegrand X),
      MeasureTheory.integral_prod _ (integrable_unweightedIntegrand X),
      primeIntegral_eq_prod_iterated]
    change _ - unweightedIntegral X / Real.log X = _
    ring
  have hrhs : (∫ t, (∫ p, K p t ∂μ) ∂ν) =
      ∫ t in (3 : ℝ)..X, unweightedIntegral t / (t * Real.log t ^ 2) := by
    rw [intervalIntegral.integral_of_le h3X]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    have heq : (fun p : ℝ × ℝ => K p t) = fun p => unweightedIntegrand t p / (t * Real.log t ^ 2) := by
      funext p
      unfold K unweightedIntegrand
      split
      · ring
      · ring
    rw [heq, integral_div, MeasureTheory.integral_prod _ (integrable_unweightedIntegrand t)]
    rfl
  linarith [hswap, hlhs, hrhs]

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Gaussian

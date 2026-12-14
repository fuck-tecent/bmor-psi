import Main
import Conjectures.Goldbach.Ogp12DiagonalPrimes.Core
import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIAxisIntegral

namespace Conjectures.Goldbach.Ogp12DiagonalPrimes_aux

open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open MeasureTheory Set Filter
noncomputable section

lemma hasDerivAt_neg_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x => -(1 / Real.log x)) (1 / (t * Real.log t ^ 2)) t := by
  have ht0 : t ≠ 0 := by linarith
  have hl0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have h2 := ((Real.hasDerivAt_log ht0).inv hl0).neg
  convert h2 using 1
  · ext x; simp [one_div]
  · field_simp

lemma inv_log_eq_integral {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    1 / Real.log x = 1 / Real.log y + ∫ t in x..y, 1 / (t * Real.log t ^ 2) := by
  have hd : ∀ t ∈ Set.uIcc x y,
      HasDerivAt (fun s => -(1 / Real.log s)) (1 / (t * Real.log t ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hxy] at ht
    exact hasDerivAt_neg_inv_log (hx.trans_le ht.1)
  have hc : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t ^ 2)) (Set.uIcc x y) := by
    rw [Set.uIcc_of_le hxy]
    intro t ht
    have ht1 : 1 < t := hx.trans_le ht.1
    have ht0 : t ≠ 0 := by linarith
    have hl0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    exact (continuousAt_const.div
      (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2))
      (mul_ne_zero ht0 (pow_ne_zero 2 hl0))).continuousWithinAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)
  linarith

lemma integral_inv_t_log_sq_le {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    ∫ t in x..y, 1 / (t * Real.log t ^ 2) ≤ 1 / Real.log x := by
  have hx1 : 1 < x := by linarith
  have hy1 : 1 < y := hx1.trans_le hxy
  have h := inv_log_eq_integral hx1 hxy
  have hypos : 0 ≤ 1 / Real.log y := by positivity [Real.log_pos hy1]
  linarith

lemma indicator_inv_log_integral {c x y : ℝ} (hc : 1 < c) (hcx : c ≤ x) (hxy : x ≤ y) :
    ∫ t in c..y, (if x ≤ t then 1 / (t * Real.log t ^ 2) else 0) =
      1 / Real.log x - 1 / Real.log y := by
  have hcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t ^ 2)) (Set.Icc c y) := by
    intro t ht
    have ht1 : 1 < t := hc.trans_le ht.1
    have ht0 : t ≠ 0 := by linarith
    have hl0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    exact (continuousAt_const.div
      (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2))
      (mul_ne_zero ht0 (pow_ne_zero 2 hl0))).continuousWithinAt
  have hi1 : IntervalIntegrable (fun t : ℝ => if x ≤ t then 1 / (t * Real.log t ^ 2) else 0)
      volume c x := by
    have h0 : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume c x := intervalIntegrable_const
    refine h0.congr_ae ?_
    have hne : ∀ᵐ t ∂volume, t ≠ x := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with t hmem ht
    rw [Set.uIoc_of_le hcx] at hmem
    have hlt : t < x := lt_of_le_of_ne hmem.2 ht
    simp [not_le.mpr hlt]
  have hi2 : IntervalIntegrable (fun t : ℝ => if x ≤ t then 1 / (t * Real.log t ^ 2) else 0)
      volume x y := by
    have hg : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t ^ 2)) volume x y :=
      (hcont.mono (by rw [Set.uIcc_of_le hxy]; exact Set.Icc_subset_Icc_left hcx)).intervalIntegrable
    refine hg.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t hmem
    rw [Set.uIoc_of_le hxy] at hmem
    simp [hmem.1.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hz : ∫ t in c..x, (if x ≤ t then 1 / (t * Real.log t ^ 2) else 0) = 0 := by
    rw [intervalIntegral.integral_of_le hcx]
    refine integral_eq_zero_of_ae ?_
    have hne : ∀ᵐ t ∂volume, t ≠ x := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t hmem ht
    simp [not_le.mpr (lt_of_le_of_ne hmem.2 ht)]
  have h2 : ∫ t in x..y, (if x ≤ t then 1 / (t * Real.log t ^ 2) else 0) =
      ∫ t in x..y, 1 / (t * Real.log t ^ 2) := by
    rw [intervalIntegral.integral_of_le hxy, intervalIntegral.integral_of_le hxy]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    simp [ht.1.le]
  rw [hz, zero_add, h2]
  linarith [inv_log_eq_integral (hc.trans_le hcx) hxy]

def primeIntegrand (a b : ℕ) (y : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 3 ≤ (a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2 ∧ (a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2 ≤ y then
    1 / (Real.log p.1 * Real.log ((a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2)) else 0

def unweightedIntegrand (a b : ℕ) (y : ℝ) (p : ℝ × ℝ) : ℝ :=
  if (a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2 ≤ y then 1 / Real.log p.1 else 0

lemma primeIntegral_eq_prod_iterated (a b : ℕ) (y : ℝ) :
    primeIntegral a b y = (∫ u in Set.Ici (2 : ℝ), ∫ v : ℝ, primeIntegrand a b y (u, v)) / 2 := rfl

lemma primeIntegrand_nonneg {a b : ℕ} {y : ℝ} {p : ℝ × ℝ} (hp : 2 ≤ p.1) :
    0 ≤ primeIntegrand a b y p := by
  unfold primeIntegrand
  split
  next h =>
    have h1 : 0 < Real.log p.1 := Real.log_pos (by linarith)
    have h2 : 0 < Real.log ((a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2) := Real.log_pos (by linarith [h.1])
    positivity
  next => exact le_rfl

lemma primeIntegrand_le_two {a b : ℕ} {y : ℝ} {p : ℝ × ℝ} (hp : 2 ≤ p.1) :
    primeIntegrand a b y p ≤ 2 := by
  unfold primeIntegrand
  split
  next h =>
    have h1 : (1 / 2 : ℝ) ≤ Real.log p.1 :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) hp)
    have h2 : (1 : ℝ) ≤ Real.log ((a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2) :=
      one_le_log_three.trans (Real.log_le_log (by norm_num) h.1)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  next => norm_num

lemma unweightedIntegrand_nonneg {a b : ℕ} {y : ℝ} {p : ℝ × ℝ} (hp : 2 ≤ p.1) :
    0 ≤ unweightedIntegrand a b y p := by
  unfold unweightedIntegrand
  split
  next =>
    have h1 : 0 < Real.log p.1 := Real.log_pos (by linarith)
    positivity
  next => exact le_rfl

lemma unweightedIntegrand_le_two {a b : ℕ} {y : ℝ} {p : ℝ × ℝ} (hp : 2 ≤ p.1) :
    unweightedIntegrand a b y p ≤ 2 := by
  unfold unweightedIntegrand
  split
  next =>
    have h1 : (1 / 2 : ℝ) ≤ Real.log p.1 :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) hp)
    rw [div_le_iff₀ (by linarith)]
    linarith
  next => norm_num

lemma measurable_primeIntegrand (a b : ℕ) (y : ℝ) : Measurable (primeIntegrand a b y) := by
  unfold primeIntegrand
  have hsum : Measurable (fun p : ℝ × ℝ => (a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2) :=
    (measurable_const.mul (measurable_fst.pow_const 2)).add
      (measurable_const.mul (measurable_snd.pow_const 2))
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_le measurable_const hsum).inter (measurableSet_le hsum measurable_const)
  · exact measurable_const.div
      ((Real.measurable_log.comp measurable_fst).mul (Real.measurable_log.comp hsum))

lemma measurable_unweightedIntegrand (a b : ℕ) (y : ℝ) : Measurable (unweightedIntegrand a b y) := by
  unfold unweightedIntegrand
  have hsum : Measurable (fun p : ℝ × ℝ => (a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2) :=
    (measurable_const.mul (measurable_fst.pow_const 2)).add
      (measurable_const.mul (measurable_snd.pow_const 2))
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_le hsum measurable_const
  · exact measurable_const.div (Real.measurable_log.comp measurable_fst)

lemma ae_fst_ge_two :
    ∀ᵐ p ∂((volume.restrict (Set.Ici (2 : ℝ))).prod (volume : Measure ℝ)), 2 ≤ p.1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ici)

lemma integrable_box_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {f : ℝ × ℝ → ℝ} {y C : ℝ}
    (hC : 0 ≤ C) (hm : Measurable f)
    (hbnd : ∀ p : ℝ × ℝ, 2 ≤ p.1 → ‖f p‖ ≤ C)
    (hsupp : ∀ p : ℝ × ℝ, 2 ≤ p.1 → f p ≠ 0 → (a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2 ≤ y) :
    Integrable f ((volume.restrict (Set.Ici (2 : ℝ))).prod volume) := by
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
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
  · have hle : (a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2 ≤ max y 0 := (hsupp p hp hf).trans (le_max_left _ _)
    have hp1 : p.1 ≤ R := by
      have : p.1 ≤ Real.sqrt (max y 0) :=
        (Real.le_sqrt (by linarith) (le_max_right _ _)).mpr (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
      linarith
    have hp2 : |p.2| ≤ R := by
      have : |p.2| ≤ Real.sqrt (max y 0) :=
        (Real.le_sqrt (abs_nonneg _) (le_max_right _ _)).mpr
          (by rw [sq_abs]; nlinarith [sq_nonneg p.1, sq_nonneg p.2])
      linarith
    have hpB : p ∈ B := ⟨⟨hp, hp1⟩, abs_le.mp hp2⟩
    rw [Set.indicator_of_mem hpB]
    exact hbnd p hp

lemma integrable_primeIntegrand {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    Integrable (primeIntegrand a b y) ((volume.restrict (Set.Ici (2 : ℝ))).prod volume) := by
  refine integrable_box_bound ha hb (y := y) (C := 2) (by norm_num) (measurable_primeIntegrand a b y) ?_ ?_
  · intro p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (primeIntegrand_nonneg hp)]
    exact primeIntegrand_le_two hp
  · intro p _ hne
    by_contra h
    exact hne (by simp [primeIntegrand, h])

lemma integrable_unweightedIntegrand {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    Integrable (unweightedIntegrand a b y) ((volume.restrict (Set.Ici (2 : ℝ))).prod volume) := by
  refine integrable_box_bound ha hb (y := y) (C := 2) (by norm_num) (measurable_unweightedIntegrand a b y) ?_ ?_
  · intro p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (unweightedIntegrand_nonneg hp)]
    exact unweightedIntegrand_le_two hp
  · intro p _ hne
    by_contra h
    exact hne (by simp [unweightedIntegrand, h])

lemma primeIntegral_nonneg (a b : ℕ) (y : ℝ) : 0 ≤ primeIntegral a b y := by
  rw [primeIntegral_eq_prod_iterated]
  refine div_nonneg (setIntegral_nonneg measurableSet_Ici fun u hu => ?_) (by norm_num)
  exact integral_nonneg fun v => primeIntegrand_nonneg hu

lemma primeIntegral_zero {a b : ℕ} (ha : 0 < a) : primeIntegral a b 0 = 0 := by
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  rw [primeIntegral_eq_prod_iterated]
  have h0 : ∀ u ∈ Set.Ici (2 : ℝ), ∀ v : ℝ, primeIntegrand a b 0 (u, v) = 0 := by
    intro u hu v
    have hgt : ¬ ((a : ℝ) * u ^ 2 + (b : ℝ) * v ^ 2 ≤ (0 : ℝ)) := by
      nlinarith [Set.mem_Ici.mp hu, sq_nonneg v]
    simp [primeIntegrand, hgt]
  rw [setIntegral_eq_zero_of_forall_eq_zero fun u hu => by
    simp only [h0 u hu, integral_zero], zero_div]

lemma unweightedIntegral_nonneg (a b : ℕ) (y : ℝ) : 0 ≤ unweightedIntegral a b y := by
  refine setIntegral_nonneg measurableSet_Ici fun u hu => ?_
  exact integral_nonneg fun v => unweightedIntegrand_nonneg (p := (u, v)) hu

lemma unweightedIntegral_eq_intervalIntegral {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {y : ℝ} (hy : 4 * (a : ℝ) ≤ y) :
    unweightedIntegral a b y =
      2 * ∫ u in (2 : ℝ)..Real.sqrt (y / (a : ℝ)), arcHeight a b y u / Real.log u := by
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hy0 : 0 ≤ y := by linarith
  have h2R : 2 ≤ Real.sqrt (y / (a : ℝ)) :=
    (Real.le_sqrt (by norm_num) (div_nonneg hy0 ha'.le)).mpr ((le_div_iff₀ ha').mpr (by linarith))
  have hinner (u : ℝ) (hu : 2 ≤ u) :
      (∫ v : ℝ, if (a : ℝ) * u ^ 2 + (b : ℝ) * v ^ 2 ≤ y then 1 / Real.log u else 0) =
        if u ≤ Real.sqrt (y / (a : ℝ)) then 2 * (arcHeight a b y u / Real.log u) else 0 := by
    split
    next hle =>
      have hu2 : (a : ℝ) * u ^ 2 ≤ y := by
        have := (le_div_iff₀ ha').mp ((Real.le_sqrt (by linarith) (div_nonneg hy0 ha'.le)).mp hle)
        linarith
      have hset : ∀ v : ℝ, (if (a : ℝ) * u ^ 2 + (b : ℝ) * v ^ 2 ≤ y then 1 / Real.log u else 0) =
          (Set.Icc (-arcHeight a b y u) (arcHeight a b y u)).indicator (fun _ => 1 / Real.log u) v := by
        intro v
        have hiff : (a : ℝ) * u ^ 2 + (b : ℝ) * v ^ 2 ≤ y ↔
            v ∈ Set.Icc (-arcHeight a b y u) (arcHeight a b y u) := by
          rw [Set.mem_Icc, ← abs_le, arcHeight,
            Real.le_sqrt (abs_nonneg v) (div_nonneg (sub_nonneg.mpr hu2) hb'.le),
            sq_abs, le_div_iff₀ hb']
          constructor <;> intro h <;> linarith
        by_cases hv : (a : ℝ) * u ^ 2 + (b : ℝ) * v ^ 2 ≤ y
        · rw [ite_eq_left hv, Set.indicator_of_mem (hiff.mp hv)]
        · rw [ite_eq_right hv, Set.indicator_of_notMem (mt hiff.mpr hv)]
      simp_rw [hset]
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Measure.real_def, Real.volume_Icc]
      have hnn : 0 ≤ arcHeight a b y u := Real.sqrt_nonneg _
      rw [show arcHeight a b y u - -arcHeight a b y u = 2 * arcHeight a b y u by ring,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    next hgt =>
      have hu2 : y < (a : ℝ) * u ^ 2 := by
        by_contra h
        exact hgt ((Real.le_sqrt (by linarith) (div_nonneg hy0 ha'.le)).mpr
          ((le_div_iff₀ ha').mpr (by linarith [not_lt.mp h])))
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun v => ?_)
      have : ¬ ((a : ℝ) * u ^ 2 + (b : ℝ) * v ^ 2 ≤ y) := by nlinarith [sq_nonneg v]
      simp [this]
  rw [unweightedIntegral, setIntegral_congr_fun measurableSet_Ici hinner]
  have hrew : ∀ u ∈ Set.Ici (2 : ℝ),
      (if u ≤ Real.sqrt (y / (a : ℝ)) then 2 * (arcHeight a b y u / Real.log u) else 0) =
      (Set.Icc (2 : ℝ) (Real.sqrt (y / (a : ℝ)))).indicator
        (fun u => 2 * (arcHeight a b y u / Real.log u)) u := by
    intro u hu
    by_cases h : u ≤ Real.sqrt (y / (a : ℝ))
    · rw [ite_eq_left h, Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hu, h⟩)]
    · rw [ite_eq_right h, Set.indicator_of_notMem (fun hm => h (Set.mem_Icc.mp hm).2)]
  rw [setIntegral_congr_fun measurableSet_Ici hrew, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_self_of_subset_right Set.Icc_subset_Ici_self,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2R,
    intervalIntegral.integral_const_mul]

lemma unweightedIntegral_le_two_area {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {y : ℝ} (hy : 0 ≤ y) :
    unweightedIntegral a b y ≤ 2 * area a b y := by
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  by_cases h4 : 4 * (a : ℝ) ≤ y
  · rw [unweightedIntegral_eq_intervalIntegral ha hb h4, area]
    have h2R : 2 ≤ Real.sqrt (y / (a : ℝ)) :=
      (Real.le_sqrt (by norm_num) (div_nonneg hy ha'.le)).mpr ((le_div_iff₀ ha').mpr (by linarith))
    have hcont1 : ContinuousOn (fun u : ℝ => arcHeight a b y u / Real.log u)
        (Set.Icc 2 (Real.sqrt (y / (a : ℝ)))) := by
      intro u hu
      have hu1 : 1 < u := by linarith [hu.1]
      exact ((Continuous.continuousAt (by unfold arcHeight; fun_prop)).div
        (Real.continuousAt_log (by linarith)) (Real.log_pos hu1).ne').continuousWithinAt
    have hcont2 : Continuous (arcHeight a b y) := by unfold arcHeight; fun_prop
    have hle1 : ∫ u in (2 : ℝ)..Real.sqrt (y / (a : ℝ)), arcHeight a b y u / Real.log u ≤
        ∫ u in (2 : ℝ)..Real.sqrt (y / (a : ℝ)), 2 * arcHeight a b y u := by
      refine intervalIntegral.integral_mono_on h2R
        ((hcont1.mono (by rw [Set.uIcc_of_le h2R])).intervalIntegrable)
        ((hcont2.const_mul 2).intervalIntegrable 2 (Real.sqrt (y / (a : ℝ)))) fun u hu => ?_
      have hlog : (1 / 2 : ℝ) ≤ Real.log u :=
        half_le_log_two.trans (Real.log_le_log (by norm_num) hu.1)
      rw [div_le_iff₀ (by linarith)]
      nlinarith [(arcHeight_bounds (a := a) hb y u).1]
    have hle2 : ∫ u in (2 : ℝ)..Real.sqrt (y / (a : ℝ)), arcHeight a b y u ≤
        ∫ u in (0 : ℝ)..Real.sqrt (y / (a : ℝ)), arcHeight a b y u := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont2.intervalIntegrable 0 2) (hcont2.intervalIntegrable 2 (Real.sqrt (y / (a : ℝ))))]
      exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg (by norm_num)
        fun u _ => Real.sqrt_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hle1
    have hi := arcHeight_integral ha hb hy
    have hring : 4 * (Real.pi / 4 * y / Real.sqrt ((a : ℝ) * b)) =
        2 * (Real.pi * y / (2 * Real.sqrt ((a : ℝ) * b))) := by ring
    linarith
  · have hzero : unweightedIntegral a b y = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun v => ?_)
      have hu4 : 4 ≤ u ^ 2 := by nlinarith [Set.mem_Ici.mp hu]
      have hgt : ¬ ((a : ℝ) * u ^ 2 + (b : ℝ) * v ^ 2 ≤ y) := by
        nlinarith [sq_nonneg v]
      simp [hgt]
    rw [hzero, area]
    positivity

lemma disk_slice_integral {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {y : ℝ} (hy : 0 ≤ y) :
    ∫ u in Set.Ici (0 : ℝ),
      (if u ≤ Real.sqrt (y / (a : ℝ)) then 2 * arcHeight a b y u else 0) = area a b y := by
  have hR : 0 ≤ Real.sqrt (y / (a : ℝ)) := Real.sqrt_nonneg _
  have hrew : ∀ u ∈ Set.Ici (0 : ℝ),
      (if u ≤ Real.sqrt (y / (a : ℝ)) then 2 * arcHeight a b y u else 0) =
      (Set.Icc (0 : ℝ) (Real.sqrt (y / (a : ℝ)))).indicator (fun u => 2 * arcHeight a b y u) u := by
    intro u hu
    by_cases h : u ≤ Real.sqrt (y / (a : ℝ))
    · rw [ite_eq_left h, Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hu, h⟩)]
    · rw [ite_eq_right h, Set.indicator_of_notMem (fun hm => h (Set.mem_Icc.mp hm).2)]
  rw [setIntegral_congr_fun measurableSet_Ici hrew, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_self_of_subset_right Set.Icc_subset_Ici_self,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_const_mul, arcHeight_integral ha hb hy, area]
  ring

lemma disk_slice_integrable (a b : ℕ) {y : ℝ} (_hy : 0 ≤ y) :
    IntegrableOn (fun u : ℝ => if u ≤ Real.sqrt (y / (a : ℝ)) then 2 * arcHeight a b y u else 0)
      (Set.Ici (0 : ℝ)) := by
  have hcont : Continuous (fun u : ℝ => 2 * arcHeight a b y u) := by unfold arcHeight; fun_prop
  have hi : IntegrableOn (fun u : ℝ => 2 * arcHeight a b y u)
      (Set.Icc (0 : ℝ) (Real.sqrt (y / (a : ℝ)))) :=
    hcont.continuousOn.integrableOn_Icc
  have hind : Integrable ((Set.Icc (0 : ℝ) (Real.sqrt (y / (a : ℝ)))).indicator
      (fun u => 2 * arcHeight a b y u)) :=
    hi.integrable_indicator measurableSet_Icc
  refine hind.integrableOn.congr_fun (fun u hu => ?_) measurableSet_Ici
  by_cases h : u ≤ Real.sqrt (y / (a : ℝ))
  · rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hu, h⟩), ite_eq_left h]
  · rw [Set.indicator_of_notMem (fun hm => h (Set.mem_Icc.mp hm).2), ite_eq_right h]

theorem primeIntegral_mono {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Monotone (primeIntegral a b) := by
  intro s t hst
  rw [primeIntegral_eq_prod_iterated, primeIntegral_eq_prod_iterated]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [← MeasureTheory.integral_prod _ (integrable_primeIntegrand ha hb s),
    ← MeasureTheory.integral_prod _ (integrable_primeIntegrand ha hb t)]
  refine integral_mono_ae (integrable_primeIntegrand ha hb s) (integrable_primeIntegrand ha hb t) ?_
  filter_upwards [ae_fst_ge_two] with p hp
  unfold primeIntegrand
  by_cases hs : 3 ≤ (a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2 ∧
      (a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2 ≤ s
  · rw [ite_eq_left hs, ite_eq_left ⟨hs.1, hs.2.trans hst⟩]
  · rw [ite_eq_right hs]
    exact primeIntegrand_nonneg hp

theorem unweightedIntegral_mono {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Monotone (unweightedIntegral a b) := by
  intro s t hst
  have hs := integrable_unweightedIntegrand ha hb s
  have ht := integrable_unweightedIntegrand ha hb t
  change ∫ u in Set.Ici (2 : ℝ), ∫ v : ℝ, unweightedIntegrand a b s (u, v) ≤
    ∫ u in Set.Ici (2 : ℝ), ∫ v : ℝ, unweightedIntegrand a b t (u, v)
  rw [← MeasureTheory.integral_prod _ hs, ← MeasureTheory.integral_prod _ ht]
  refine integral_mono_ae hs ht ?_
  filter_upwards [ae_fst_ge_two] with p hp
  unfold unweightedIntegrand
  by_cases h : (a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2 ≤ s
  · rw [ite_eq_left h, ite_eq_left (h.trans hst)]
  · rw [ite_eq_right h]
    exact unweightedIntegrand_nonneg hp

def diskInd (a b : ℕ) (y : ℝ) (p : ℝ × ℝ) : ℝ :=
  if (a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2 ≤ y then 1 else 0

lemma integrable_diskInd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    Integrable (diskInd a b y) ((volume.restrict (Set.Ici (2 : ℝ))).prod volume) := by
  refine integrable_box_bound ha hb (y := y) (C := 1) (by norm_num) ?_ ?_ ?_
  · unfold diskInd
    exact Measurable.ite
      (measurableSet_le ((measurable_const.mul (measurable_fst.pow_const 2)).add
        (measurable_const.mul (measurable_snd.pow_const 2))) measurable_const)
      measurable_const measurable_const
  · intro p _
    unfold diskInd
    split <;> norm_num
  · intro p _ hne
    by_contra h
    exact hne (by simp [diskInd, h])

lemma diskInd_inner {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {y u : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) :
    (∫ v : ℝ, diskInd a b y (u, v)) =
      if u ≤ Real.sqrt (y / (a : ℝ)) then 2 * arcHeight a b y u else 0 := by
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  unfold diskInd
  split
  next hle =>
    have hu2 : (a : ℝ) * u ^ 2 ≤ y := by
      have := (le_div_iff₀ ha').mp ((Real.le_sqrt hu (div_nonneg hy ha'.le)).mp hle)
      linarith
    have hset : ∀ v : ℝ, (if (a : ℝ) * u ^ 2 + (b : ℝ) * v ^ 2 ≤ y then (1 : ℝ) else 0) =
        (Set.Icc (-arcHeight a b y u) (arcHeight a b y u)).indicator (fun _ => (1 : ℝ)) v := by
      intro v
      have hiff : (a : ℝ) * u ^ 2 + (b : ℝ) * v ^ 2 ≤ y ↔
          v ∈ Set.Icc (-arcHeight a b y u) (arcHeight a b y u) := by
        rw [Set.mem_Icc, ← abs_le, arcHeight,
          Real.le_sqrt (abs_nonneg v) (div_nonneg (sub_nonneg.mpr hu2) hb'.le),
          sq_abs, le_div_iff₀ hb']
        constructor <;> intro h <;> linarith
      by_cases hv : (a : ℝ) * u ^ 2 + (b : ℝ) * v ^ 2 ≤ y
      · rw [ite_eq_left hv, Set.indicator_of_mem (hiff.mp hv)]
      · rw [ite_eq_right hv, Set.indicator_of_notMem (mt hiff.mpr hv)]
    simp_rw [hset]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_Icc]
    have hnn : 0 ≤ arcHeight a b y u := Real.sqrt_nonneg _
    rw [show arcHeight a b y u - -arcHeight a b y u = 2 * arcHeight a b y u by ring,
      ENNReal.toReal_ofReal (by linarith)]
  next hgt =>
    have hu2 : y < (a : ℝ) * u ^ 2 := by
      by_contra h
      exact hgt ((Real.le_sqrt hu (div_nonneg hy ha'.le)).mpr
        ((le_div_iff₀ ha').mpr (by linarith [not_lt.mp h])))
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun v => ?_)
    have : ¬ ((a : ℝ) * u ^ 2 + (b : ℝ) * v ^ 2 ≤ y) := by nlinarith [sq_nonneg v]
    simp [this]

theorem primeIntegral_sub_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    primeIntegral a b t - primeIntegral a b s ≤ area a b t - area a b s := by
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have ht : 0 ≤ t := hs.trans hst
  let μ := (volume.restrict (Set.Ici (2 : ℝ))).prod (volume : Measure ℝ)
  have hpi_s := integrable_primeIntegrand ha hb s
  have hpi_t := integrable_primeIntegrand ha hb t
  have hdi_s := integrable_diskInd ha hb s
  have hdi_t := integrable_diskInd ha hb t
  rw [primeIntegral_eq_prod_iterated, primeIntegral_eq_prod_iterated, ← sub_div,
    ← MeasureTheory.integral_prod _ hpi_t, ← MeasureTheory.integral_prod _ hpi_s,
    ← integral_sub hpi_t hpi_s]
  have hpt : ∫ p, (primeIntegrand a b t p - primeIntegrand a b s p) ∂μ ≤
      ∫ p, 2 * (diskInd a b t p - diskInd a b s p) ∂μ := by
    refine integral_mono_ae (hpi_t.sub hpi_s) ((hdi_t.sub hdi_s).const_mul 2) ?_
    filter_upwards [ae_fst_ge_two] with p hp
    have h3 : 3 ≤ (a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2 := by nlinarith [sq_nonneg p.2]
    by_cases hps : (a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2 ≤ s
    · have hpt' : (a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2 ≤ t := hps.trans hst
      simp [primeIntegrand, diskInd, h3, hps, hpt']
    · by_cases hpt' : (a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2 ≤ t
      · have hle := primeIntegrand_le_two (a := a) (b := b) (y := t) hp
        simp only [primeIntegrand, diskInd, h3, hps, hpt', and_true, and_false, ite_true, ite_false,
          sub_zero, mul_one] at hle ⊢
        exact hle
      · simp [primeIntegrand, diskInd, hps, hpt']
  have h2 : ∫ p, 2 * (diskInd a b t p - diskInd a b s p) ∂μ =
      2 * ((∫ p, diskInd a b t p ∂μ) - (∫ p, diskInd a b s p ∂μ)) := by
    rw [integral_const_mul, integral_sub hdi_t hdi_s]
  have hdiff : (∫ p, diskInd a b t p ∂μ) - (∫ p, diskInd a b s p ∂μ) ≤ area a b t - area a b s := by
    rw [MeasureTheory.integral_prod _ hdi_t, MeasureTheory.integral_prod _ hdi_s]
    have hcongr_t : (∫ u in Set.Ici (2 : ℝ), ∫ v : ℝ, diskInd a b t (u, v)) =
        ∫ u in Set.Ici (2 : ℝ), (if u ≤ Real.sqrt (t / (a : ℝ)) then 2 * arcHeight a b t u else 0) :=
      setIntegral_congr_fun measurableSet_Ici fun u hu =>
        diskInd_inner ha hb ht (by linarith [Set.mem_Ici.mp hu])
    have hcongr_s : (∫ u in Set.Ici (2 : ℝ), ∫ v : ℝ, diskInd a b s (u, v)) =
        ∫ u in Set.Ici (2 : ℝ), (if u ≤ Real.sqrt (s / (a : ℝ)) then 2 * arcHeight a b s u else 0) :=
      setIntegral_congr_fun measurableSet_Ici fun u hu =>
        diskInd_inner ha hb hs (by linarith [Set.mem_Ici.mp hu])
    rw [hcongr_t, hcongr_s]
    have hit := (disk_slice_integrable a b ht).mono_set (Set.Ici_subset_Ici.mpr (by norm_num : (0 : ℝ) ≤ 2))
    have his := (disk_slice_integrable a b hs).mono_set (Set.Ici_subset_Ici.mpr (by norm_num : (0 : ℝ) ≤ 2))
    rw [← integral_sub hit his, ← disk_slice_integral ha hb ht, ← disk_slice_integral ha hb hs,
      ← integral_sub (disk_slice_integrable a b ht) (disk_slice_integrable a b hs)]
    refine setIntegral_mono_set ((disk_slice_integrable a b ht).sub (disk_slice_integrable a b hs)) ?_
      (Eventually.of_forall (Set.Ici_subset_Ici.mpr (by norm_num : (0 : ℝ) ≤ 2)))
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u _
    change (0 : ℝ) ≤ (if u ≤ Real.sqrt (t / (a : ℝ)) then 2 * arcHeight a b t u else 0) -
      (if u ≤ Real.sqrt (s / (a : ℝ)) then 2 * arcHeight a b s u else 0)
    by_cases hsu : u ≤ Real.sqrt (s / (a : ℝ))
    · have htu : u ≤ Real.sqrt (t / (a : ℝ)) :=
        hsu.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hst (Nat.cast_nonneg a)))
      rw [ite_eq_left htu, ite_eq_left hsu, sub_nonneg]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg b)))
        (by norm_num)
    · rw [ite_eq_right hsu, sub_zero]
      split
      · exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
      · exact le_rfl
  linarith

theorem primeIntegral_le_area {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {y : ℝ} (hy : 0 ≤ y) :
    primeIntegral a b y ≤ area a b y := by
  have h := primeIntegral_sub_le ha hb le_rfl hy
  rw [primeIntegral_zero ha, area, area] at h
  rw [area]
  have h0 : Real.pi * 0 / (2 * Real.sqrt ((a : ℝ) * b)) = 0 := by simp
  rw [h0] at h
  linarith

theorem two_mul_primeIntegral_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X : ℝ} (hX : 4 ≤ X) :
    2 * primeIntegral a b X =
      unweightedIntegral a b X / Real.log X +
        ∫ t in (3 : ℝ)..X, unweightedIntegral a b t / (t * Real.log t ^ 2) := by
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
  have h3X : (3 : ℝ) ≤ X := by linarith
  have hX0 : 0 ≤ X := by linarith
  let μ := (volume.restrict (Set.Ici (2 : ℝ))).prod (volume : Measure ℝ)
  let ν := volume.restrict (Set.Ioc (3 : ℝ) X)
  let K : (ℝ × ℝ) → ℝ → ℝ := fun p t =>
    if (a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2 ≤ t then
      1 / (Real.log p.1 * (t * Real.log t ^ 2)) else 0
  have hKmeas : Measurable (Function.uncurry K) := by
    unfold Function.uncurry K
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le
        ((measurable_const.mul ((measurable_fst.comp measurable_fst).pow_const 2)).add
          (measurable_const.mul ((measurable_snd.comp measurable_fst).pow_const 2)))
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
    by_cases hle : (a : ℝ) * q.1.1 ^ 2 + (b : ℝ) * q.1.2 ^ 2 ≤ q.2
    · rw [ite_eq_left hle]
      have hleX : (a : ℝ) * q.1.1 ^ 2 + (b : ℝ) * q.1.2 ^ 2 ≤ X := hle.trans hq2.2
      have h1 : q.1.1 ≤ R := by
        have : q.1.1 ≤ Real.sqrt X :=
          (Real.le_sqrt (by linarith) hX0).mpr (by nlinarith [sq_nonneg q.1.1, sq_nonneg q.1.2])
        linarith
      have h2 : |q.1.2| ≤ R := by
        have : |q.1.2| ≤ Real.sqrt X :=
          (Real.le_sqrt (abs_nonneg _) hX0).mpr
            (by rw [sq_abs]; nlinarith [sq_nonneg q.1.1, sq_nonneg q.1.2])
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
      2 * primeIntegral a b X - unweightedIntegral a b X / Real.log X := by
    have hcongr : ∀ᵐ p ∂μ, (∫ t, K p t ∂ν) =
        primeIntegrand a b X p - unweightedIntegrand a b X p / Real.log X := by
      filter_upwards [ae_fst_ge_two] with p hp
      have hrew : (∫ t, K p t ∂ν) =
          (1 / Real.log p.1) * ∫ t in (3 : ℝ)..X,
            (if (a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2 ≤ t then 1 / (t * Real.log t ^ 2) else 0) := by
        rw [intervalIntegral.integral_of_le h3X, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        unfold K
        split
        · ring
        · ring
      rw [hrew]
      have h3p : 3 ≤ (a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2 := by nlinarith [sq_nonneg p.2]
      by_cases hleX : (a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2 ≤ X
      · rw [indicator_inv_log_integral (by norm_num : (1 : ℝ) < 3) h3p hleX]
        simp only [primeIntegrand, unweightedIntegrand, h3p, hleX, and_self, ite_true]
        ring
      · have hzero : ∫ t in (3 : ℝ)..X,
            (if (a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2 ≤ t then 1 / (t * Real.log t ^ 2) else 0) = 0 := by
          rw [intervalIntegral.integral_of_le h3X]
          refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
          have hgt : ¬ ((a : ℝ) * p.1 ^ 2 + (b : ℝ) * p.2 ^ 2 ≤ t) := by linarith [ht.2]
          simp [hgt]
        rw [hzero, mul_zero]
        simp [primeIntegrand, unweightedIntegrand, hleX]
    rw [integral_congr_ae hcongr,
      integral_sub (integrable_primeIntegrand ha hb X) ((integrable_unweightedIntegrand ha hb X).div_const _),
      integral_div, MeasureTheory.integral_prod _ (integrable_primeIntegrand ha hb X),
      MeasureTheory.integral_prod _ (integrable_unweightedIntegrand ha hb X),
      primeIntegral_eq_prod_iterated]
    change _ - unweightedIntegral a b X / Real.log X = _
    ring
  have hrhs : (∫ t, (∫ p, K p t ∂μ) ∂ν) =
      ∫ t in (3 : ℝ)..X, unweightedIntegral a b t / (t * Real.log t ^ 2) := by
    rw [intervalIntegral.integral_of_le h3X]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    have heq : (fun p : ℝ × ℝ => K p t) =
        fun p => unweightedIntegrand a b t p / (t * Real.log t ^ 2) := by
      funext p
      unfold K unweightedIntegrand
      split
      · ring
      · ring
    rw [heq, integral_div, MeasureTheory.integral_prod _ (integrable_unweightedIntegrand ha hb t)]
    rfl
  linarith [hswap, hlhs, hrhs]

end
end Conjectures.Goldbach.Ogp12DiagonalPrimes_aux

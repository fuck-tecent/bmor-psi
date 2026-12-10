import Mathlib

-- From accepted 250abae225d9f1eff65307b67f775a187bf60264 (danbaofan666); trimmed to the used range.
-- Copyright 2026, contributors to the AnalyticNumberTheory project of lixiang90.
-- SPDX-License-Identifier: Apache-2.0
-- This copy relocates sibling modules from the MertensGuinandWeilAndLittlewoodS adaptation.
-- Ported from AnalyticNumberTheory.AnalyticTools.Summation.EulerMaclaurin in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.

section


noncomputable section

open Finset MeasureTheory Set Filter Asymptotics
open scoped Topology Nat

namespace AnalyticNumberTheory.AnalyticTools.Summation

section SawtoothAndBernoulli

def sawtooth (x : ℝ) : ℝ :=
  Int.fract x - 1 / 2

def periodicBernoulli (k : ℕ) (x : ℝ) : ℝ :=
  bernoulliFun k (Int.fract x)

def bernoulliKernel (k : ℕ) (x : ℝ) : ℝ :=
  periodicBernoulli k x / (k ! : ℝ)

theorem sawtooth_periodic : Function.Periodic sawtooth 1 := by
  intro x
  have hfract : Int.fract (x + 1) = Int.fract x := by simp
  rw [sawtooth, hfract, sawtooth]

theorem sawtooth_abs_le (x : ℝ) : |sawtooth x| ≤ 1 / 2 := by
  rw [sawtooth, abs_le]
  constructor
  · linarith [Int.fract_nonneg x]
  · linarith [Int.fract_lt_one x]

@[simp]
theorem sawtooth_intCast (n : ℤ) : sawtooth (n : ℝ) = -1 / 2 := by
  simp only [sawtooth, Int.fract_intCast]
  ring

@[simp]
theorem sawtooth_natCast (n : ℕ) : sawtooth (n : ℝ) = -1 / 2 := by
  simpa only [Int.cast_natCast] using sawtooth_intCast (n : ℤ)

theorem sawtooth_eq_on_Ico {n : ℤ} {x : ℝ} (hx : x ∈ Set.Ico (n : ℝ) (n + 1)) :
    sawtooth x = x - n - 1 / 2 := by
  have hfl : ⌊x⌋ = n := Int.floor_eq_iff.mpr hx
  rw [sawtooth, Int.fract, hfl]

theorem periodicBernoulli_periodic (k : ℕ) : Function.Periodic (periodicBernoulli k) 1 := by
  intro x
  have h1 : (1 : ℝ) = ((1 : ℤ) : ℝ) := Int.cast_one.symm
  rw [periodicBernoulli, h1, Int.fract_add_intCast, periodicBernoulli]

theorem bernoulliKernel_periodic (k : ℕ) : Function.Periodic (bernoulliKernel k) 1 := by
  intro x
  simp only [bernoulliKernel, periodicBernoulli_periodic k x]

@[simp]
theorem periodicBernoulli_zero (x : ℝ) : periodicBernoulli 0 x = 1 := by
  simp [periodicBernoulli, bernoulliFun_zero]

@[simp]
theorem bernoulliKernel_zero (x : ℝ) : bernoulliKernel 0 x = 1 := by
  simp [bernoulliKernel]

@[simp]
theorem periodicBernoulli_one (x : ℝ) : periodicBernoulli 1 x = sawtooth x := by
  simp [periodicBernoulli, bernoulliFun_one, sawtooth]

@[simp]
theorem bernoulliKernel_one (x : ℝ) : bernoulliKernel 1 x = sawtooth x := by
  simp [bernoulliKernel]

theorem periodicBernoulli_two (x : ℝ) :
    periodicBernoulli 2 x = (Int.fract x) ^ 2 - Int.fract x + 1 / 6 := by
  simp only [periodicBernoulli, bernoulliFun_two, one_div]

theorem bernoulliKernel_two (x : ℝ) :
    bernoulliKernel 2 x = ((Int.fract x) ^ 2 - Int.fract x + 1 / 6) / 2 := by
  rw [bernoulliKernel, periodicBernoulli_two]
  norm_num [Nat.factorial]

theorem bernoulliKernel_two_abs_le (x : ℝ) : |bernoulliKernel 2 x| ≤ 1 / 12 := by
  rw [bernoulliKernel_two]
  have h0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have h1 : Int.fract x < 1 := Int.fract_lt_one x
  have hquad : (Int.fract x - 1 / 2) ^ 2 = (Int.fract x) ^ 2 - Int.fract x + 1 / 4 := by ring
  have hsq_nonneg : 0 ≤ (Int.fract x - 1 / 2) ^ 2 := sq_nonneg _
  have hsq_le : (Int.fract x - 1 / 2) ^ 2 ≤ 1 / 4 := by
    nlinarith
  have hlo : -(1 / 12 : ℝ) ≤ ((Int.fract x) ^ 2 - Int.fract x + 1 / 6) / 2 := by linarith
  have hhi : ((Int.fract x) ^ 2 - Int.fract x + 1 / 6) / 2 ≤ 1 / 12 := by linarith
  rw [abs_le]
  exact ⟨hlo, hhi⟩

@[simp]
theorem periodicBernoulli_intCast (k : ℕ) (n : ℤ) :
    periodicBernoulli k (n : ℝ) = (bernoulli k : ℝ) := by
  rw [periodicBernoulli, Int.fract_intCast, bernoulliFun_eval_zero]

@[simp]
theorem bernoulliKernel_intCast (k : ℕ) (n : ℤ) :
    bernoulliKernel k (n : ℝ) = (bernoulli k : ℝ) / (k ! : ℝ) := by
  rw [bernoulliKernel, periodicBernoulli_intCast]

@[simp]
theorem bernoulliKernel_two_intCast (n : ℤ) : bernoulliKernel 2 (n : ℝ) = 1 / 12 := by
  rw [bernoulliKernel_two, Int.fract_intCast]
  norm_num

@[simp]
theorem bernoulliKernel_two_natCast (n : ℕ) : bernoulliKernel 2 (n : ℝ) = 1 / 12 := by
  simpa only [Int.cast_natCast] using bernoulliKernel_two_intCast (n : ℤ)

theorem periodicBernoulli_eq_periodizedBernoulli (k : ℕ) (x : ℝ) :
    periodicBernoulli k x = periodizedBernoulli k (x : UnitAddCircle) := by
  have hfrac : Int.fract x ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    rw [zero_add]
    exact ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hcoe : (x : UnitAddCircle) = ((Int.fract x : ℝ) : UnitAddCircle) := by
    have hper : Function.Periodic (fun y : ℝ => (y : UnitAddCircle)) 1 :=
      fun y => AddCircle.coe_add_period 1 y
    have hsplit : x = Int.fract x + (⌊x⌋ : ℤ) * 1 := by
      have h := Int.floor_add_fract x
      linarith
    nth_rw 1 [hsplit]
    exact hper.int_mul ⌊x⌋ (Int.fract x)
  rw [hcoe, periodizedBernoulli, AddCircle.liftIco_coe_apply hfrac, periodicBernoulli]

theorem continuous_periodicBernoulli {k : ℕ} (hk : k ≠ 1) :
    Continuous (periodicBernoulli k) := by
  have hfun : periodicBernoulli k = fun x : ℝ => periodizedBernoulli k (x : UnitAddCircle) :=
    funext (periodicBernoulli_eq_periodizedBernoulli k)
  rw [hfun]
  exact (periodizedBernoulli.continuous hk).comp (AddCircle.continuous_mk' 1)

theorem continuous_bernoulliKernel {k : ℕ} (hk : k ≠ 1) :
    Continuous (bernoulliKernel k) :=
  (continuous_periodicBernoulli hk).div_const _

theorem bernoulliKernel_eq_on_Icc {k : ℕ} (hk : 1 ≤ k) (n : ℤ) {t : ℝ}
    (ht : t ∈ Set.Icc (n : ℝ) (n + 1)) :
    bernoulliKernel (k + 1) t = bernoulliFun (k + 1) (t - n) / ((k + 1)! : ℝ) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hne1 : k + 1 ≠ 1 := by omega
    rw [bernoulliKernel, periodicBernoulli,
      show (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) by push_cast; rfl,
      Int.fract_intCast, Int.cast_add, Int.cast_one, add_sub_cancel_left,
      bernoulliFun_endpoints_eq_of_ne_one hne1]
  · have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ⟨ht.1, hlt⟩
    rw [bernoulliKernel, periodicBernoulli, Int.fract, hfl]

theorem bernoulliKernel_eq_on_Ico (k : ℕ) (n : ℤ) {t : ℝ} (ht : t ∈ Set.Ico (n : ℝ) (n + 1)) :
    bernoulliKernel k t = bernoulliFun k (t - n) / (k ! : ℝ) := by
  have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ht
  rw [bernoulliKernel, periodicBernoulli, Int.fract, hfl]

theorem bernoulliKernel_bounded (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |bernoulliKernel k x| ≤ M := by
  have hcompact : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hcont : ContinuousOn (fun y : ℝ => |bernoulliFun k y| / (k ! : ℝ)) (Set.Icc 0 1) :=
    ((continuous_bernoulliFun k).abs.div_const _).continuousOn
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image hcont
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  have hx : Int.fract x ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hval : |bernoulliKernel k x| = |bernoulliFun k (Int.fract x)| / (k ! : ℝ) := by
    rw [bernoulliKernel, periodicBernoulli, abs_div]
    nth_rw 2 [abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))]
  rw [hval]
  exact (hM (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)

theorem intervalIntegrable_bernoulliKernel_mul (k : ℕ) {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (fun t => bernoulliKernel k t * g t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  obtain ⟨M, _, hM⟩ := bernoulliKernel_bounded k
  have hbound : IntegrableOn (fun t => M * ‖g t‖) (Set.Icc a b) :=
    (hg.norm.integrableOn_Icc).const_mul M
  have hmeas_b : AEStronglyMeasurable (bernoulliKernel k) (volume.restrict (Set.Icc a b)) := by
    refine ((continuous_bernoulliFun k).div_const _).aestronglyMeasurable.comp_aemeasurable
      measurable_fract.aemeasurable
  refine Integrable.mono' hbound
    (hmeas_b.mul (hg.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM t) (abs_nonneg _)

theorem integral_sawtooth_unit (n : ℤ) : ∫ t in (n : ℝ)..(n + 1), sawtooth t = 0 := by
  have hcongr : ∫ t in (n : ℝ)..(n + 1), sawtooth t =
      ∫ t in (n : ℝ)..(n + 1), (t - n - 1 / 2) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t ∂volume, t ≠ (n : ℝ) + 1 := ae_iff.mpr (by simp)
    filter_upwards [hne] with t ht_ne ht_mem
    rw [Set.uIoc_of_le (by linarith)] at ht_mem
    exact sawtooth_eq_on_Ico ⟨ht_mem.1.le, lt_of_le_of_ne ht_mem.2 ht_ne⟩
  rw [hcongr]
  have hd : ∀ t ∈ Set.uIcc (n : ℝ) (n + 1),
      HasDerivAt (fun u : ℝ => (u - n - 1 / 2) ^ 2 / 2) (t - n - 1 / 2) t := by
    intro t _
    convert ((((hasDerivAt_id' t).sub_const (n : ℝ)).sub_const (1 / 2 : ℝ)).pow 2).div_const 2
      using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

end SawtoothAndBernoulli

section FirstOrderEulerMaclaurin

private lemma euler_maclaurin_first_order_subinterval {n : ℤ} {t₁ t₂ : ℝ}
    (ht₁ : (n : ℝ) ≤ t₁) (h12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ n + 1)
    {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc t₁ t₂)) :
    (if t₂ = n + 1 ∧ t₁ < t₂ then f (n + 1) else 0) =
      (∫ t in t₁..t₂, f t) + (∫ t in t₁..t₂, sawtooth t * f' t) -
        (sawtooth t₂ * f t₂ - sawtooth t₁ * f t₁) := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · simp [sub_self]
  have ht₁_lt : t₁ < (n : ℝ) + 1 := lt_of_lt_of_le hlt ht₂
  have hsaw1 : sawtooth t₁ = t₁ - n - 1 / 2 := sawtooth_eq_on_Ico ⟨ht₁, ht₁_lt⟩
  let u : ℝ → ℝ := fun t => t - n - 1 / 2
  have hu_deriv : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt u 1 t := fun t _ => by
    have hd := ((hasDerivAt_id' t).sub_const (n : ℝ)).sub_const (1 / 2 : ℝ)
    simpa only [sub_zero] using hd
  have hf_uIcc : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt f (f' t) t := by
    rw [Set.uIcc_of_le h12]
    exact hf
  have hf_cont : ContinuousOn f (Set.Icc t₁ t₂) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hf_int : IntervalIntegrable f volume t₁ t₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h12).mpr hf_cont.integrableOn_Icc
  have hf'_int : IntervalIntegrable f' volume t₁ t₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h12).mpr hf'.integrableOn_Icc
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hf_uIcc
    (Continuous.intervalIntegrable continuous_const _ _) hf'_int
  have hcongr_u : ∫ t in t₁..t₂, u t * f' t = ∫ t in t₁..t₂, sawtooth t * f' t := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t ∂volume, t ≠ (n : ℝ) + 1 := ae_iff.mpr (by simp)
    filter_upwards [hne] with t ht_ne ht_mem
    rw [Set.uIoc_of_le h12] at ht_mem
    have hmem : t ∈ Set.Ico (n : ℝ) (n + 1) :=
      ⟨ht₁.trans ht_mem.1.le, lt_of_le_of_ne (ht_mem.2.trans ht₂) ht_ne⟩
    rw [sawtooth_eq_on_Ico hmem]
  have hcongr_f : ∫ t in t₁..t₂, 1 * f t = ∫ t in t₁..t₂, f t := by
    simp only [one_mul]
  rw [hcongr_u, hcongr_f] at hibp
  rcases eq_or_lt_of_le ht₂ with rfl | ht₂_lt
  · have hsaw2 : sawtooth ((n : ℝ) + 1) = -1 / 2 := by
      have hcast : (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) := by push_cast; rfl
      rw [hcast, sawtooth_intCast]
    have hu2 : u ((n : ℝ) + 1) = 1 / 2 := by norm_num [u]
    have hu1 : u t₁ = sawtooth t₁ := hsaw1.symm
    rw [hu2, hu1] at hibp
    split_ifs with h
    · rw [hsaw2]
      linarith
    · exfalso
      exact h ⟨rfl, hlt⟩
  · have hsaw2 : sawtooth t₂ = u t₂ := sawtooth_eq_on_Ico ⟨ht₁.trans hlt.le, ht₂_lt⟩
    have hu1 : u t₁ = sawtooth t₁ := hsaw1.symm
    rw [← hsaw2, hu1] at hibp
    split_ifs with h
    · exfalso
      exact ht₂_lt.ne h.1
    · linarith

private lemma euler_maclaurin_first_order_natSteps :
    ∀ (m : ℕ) (a b : ℝ) (_hab : a ≤ b) (_hm : ⌊a⌋ + m = ⌊b⌋)
      (f f' : ℝ → ℝ)
      (_hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
      (_hf' : ContinuousOn f' (Set.Icc a b)),
      ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f (n : ℝ) =
        (∫ t in a..b, f t) + (∫ t in a..b, sawtooth t * f' t) -
          (sawtooth b * f b - sawtooth a * f a) := by
  intro m
  induction m with
  | zero =>
    intro a b hab hm f f' hf hf'
    have hfl : ⌊a⌋ = ⌊b⌋ := by omega
    rw [← hfl, Finset.Ioc_self, Finset.sum_empty]
    have ha_ge : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
    have hb_le : b ≤ (⌊a⌋ : ℝ) + 1 := by
      rw [hfl]
      exact (Int.lt_floor_add_one b).le
    have hsub := euler_maclaurin_first_order_subinterval ha_ge hab hb_le hf hf'
    have hnot : ¬ (b = (⌊a⌋ : ℝ) + 1 ∧ a < b) := by
      intro ⟨hb_eq, _⟩
      have hlt := Int.lt_floor_add_one b
      rw [← hfl] at hlt
      linarith
    simp only [hnot, ite_false] at hsub
    exact hsub
  | succ m ih =>
    intro a b hab hm f f' hf hf'
    let c : ℝ := ((⌊a⌋ + 1 : ℤ) : ℝ)
    have hac : a ≤ c := by
      simp only [c, Int.cast_add, Int.cast_one]
      exact (Int.lt_floor_add_one a).le
    have hcb : c ≤ b := by
      have h1 : ⌊a⌋ + 1 ≤ ⌊b⌋ := by omega
      have h2 : ((⌊a⌋ + 1 : ℤ) : ℝ) ≤ (⌊b⌋ : ℝ) := Int.cast_le.mpr h1
      exact h2.trans (Int.floor_le b)
    have hfl_c : ⌊c⌋ = ⌊a⌋ + 1 := Int.floor_intCast _
    have hm' : ⌊c⌋ + m = ⌊b⌋ := by omega
    have hac_lt : a < c := by
      simp only [c, Int.cast_add, Int.cast_one]
      exact Int.lt_floor_add_one a
    have hc_eq : c = (⌊a⌋ : ℝ) + 1 := by simp [c]
    have h1 : f c = (∫ t in a..c, f t) + (∫ t in a..c, sawtooth t * f' t) -
        (sawtooth c * f c - sawtooth a * f a) := by
      have hsub := euler_maclaurin_first_order_subinterval (Int.floor_le a) hac hc_eq.le
        (fun t ht => hf t ⟨ht.1, ht.2.trans hcb⟩)
        (hf'.mono (Set.Icc_subset_Icc_right hcb))
      rw [← hc_eq] at hsub
      have hcond : c = c ∧ a < c := ⟨rfl, hac_lt⟩
      simp only [hcond] at hsub
      exact hsub
    have h2 := ih c b hcb hm' f f'
      (fun t ht => hf t ⟨hac.trans ht.1, ht.2⟩)
      (hf'.mono (Set.Icc_subset_Icc_left hac))
    have hsplit_sum : ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f (n : ℝ) =
        f c + ∑ n ∈ Finset.Ioc ⌊c⌋ ⌊b⌋, f (n : ℝ) := by
      have hle : ⌊a⌋ + 1 ≤ ⌊b⌋ := by omega
      have hcons : Finset.Ioc ⌊a⌋ ⌊b⌋ = insert (⌊a⌋ + 1) (Finset.Ioc (⌊a⌋ + 1) ⌊b⌋) := by
        ext n
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        omega
      rw [hfl_c, hcons, Finset.sum_insert (by simp)]
    have hf_cont : ContinuousOn f (Set.Icc a b) :=
      fun t ht => (hf t ht).continuousAt.continuousWithinAt
    have hf_ac : IntervalIntegrable f volume a c :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hac).mpr
        (hf_cont.mono (Set.Icc_subset_Icc_right hcb)).integrableOn_Icc
    have hf_cb : IntervalIntegrable f volume c b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hcb).mpr
        (hf_cont.mono (Set.Icc_subset_Icc_left hac)).integrableOn_Icc
    have hs_ac : IntervalIntegrable (fun t => sawtooth t * f' t) volume a c := by
      simpa only [bernoulliKernel_one] using
        intervalIntegrable_bernoulliKernel_mul 1 hac (hf'.mono (Set.Icc_subset_Icc_right hcb))
    have hs_cb : IntervalIntegrable (fun t => sawtooth t * f' t) volume c b := by
      simpa only [bernoulliKernel_one] using
        intervalIntegrable_bernoulliKernel_mul 1 hcb (hf'.mono (Set.Icc_subset_Icc_left hac))
    simp only [c, Int.cast_add, Int.cast_one] at h1 h2 hsplit_sum hf_ac hf_cb hs_ac hs_cb ⊢
    rw [hsplit_sum, h1, h2, ← intervalIntegral.integral_add_adjacent_intervals hf_ac hf_cb,
      ← intervalIntegral.integral_add_adjacent_intervals hs_ac hs_cb]
    ring

theorem euler_maclaurin_first_order_Ioc_int {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc a b)) :
    ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f (n : ℝ) =
      (∫ t in a..b, f t) + (∫ t in a..b, sawtooth t * f' t) -
        (sawtooth b * f b - sawtooth a * f a) := by
  have hfl : ⌊a⌋ ≤ ⌊b⌋ := Int.floor_le_floor hab
  let m := Int.toNat (⌊b⌋ - ⌊a⌋)
  have hm : ⌊a⌋ + m = ⌊b⌋ := by
    dsimp only [m]
    omega
  exact euler_maclaurin_first_order_natSteps m a b hab hm f f' hf hf'

theorem euler_maclaurin_first_order_Ioc_nat {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc a b)) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f (n : ℝ) =
      (∫ t in a..b, f t) + (∫ t in a..b, sawtooth t * f' t) -
        (sawtooth b * f b - sawtooth a * f a) := by
  have hb : 0 ≤ b := ha.trans hab
  have hsum : ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f (n : ℝ) =
      ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f (n : ℝ) := by
    have ha' : (⌊a⌋₊ : ℤ) = ⌊a⌋ := Int.natCast_floor_eq_floor ha
    have hb' : (⌊b⌋₊ : ℤ) = ⌊b⌋ := Int.natCast_floor_eq_floor hb
    rw [← ha', ← hb']
    refine Finset.sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Ioc] at hn ⊢
      exact ⟨Int.ofNat_lt.mpr hn.1, Int.ofNat_le.mpr hn.2⟩
    · intro n₁ _ n₂ _ h
      exact Int.ofNat.inj h
    · intro z hz
      simp only [Finset.mem_Ioc] at hz
      have hz0 : 0 ≤ z := le_trans (Int.natCast_nonneg ⌊a⌋₊) hz.1.le
      refine ⟨Int.toNat z, ?_, Int.toNat_of_nonneg hz0⟩
      simp only [Finset.mem_Ioc]
      omega
    · intro n _
      simp
  rw [hsum]
  exact euler_maclaurin_first_order_Ioc_int hab hf hf'

theorem euler_maclaurin_first_order_Ioc {M N : ℕ} (hMN : M ≤ N) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (M : ℝ) N, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc (M : ℝ) N)) :
    ∑ n ∈ Finset.Ioc M N, f (n : ℝ) =
      (∫ t in (M : ℝ)..N, f t) + (f N - f M) / 2 + ∫ t in (M : ℝ)..N, sawtooth t * f' t := by
  have h := euler_maclaurin_first_order_Ioc_nat (Nat.cast_nonneg M) (Nat.cast_le.mpr hMN) hf hf'
  rw [Nat.floor_natCast, Nat.floor_natCast, sawtooth_natCast, sawtooth_natCast] at h
  rw [h]
  ring

theorem euler_maclaurin_first_order_Icc {M N : ℕ} (hMN : M ≤ N) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (M : ℝ) N, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc (M : ℝ) N)) :
    ∑ n ∈ Finset.Icc M N, f (n : ℝ) =
      (∫ t in (M : ℝ)..N, f t) + (f M + f N) / 2 + ∫ t in (M : ℝ)..N, sawtooth t * f' t := by
  rw [Finset.Icc_eq_cons_Ioc hMN, Finset.sum_cons,
    euler_maclaurin_first_order_Ioc hMN hf hf']
  ring

end FirstOrderEulerMaclaurin

section HigherOrderEulerMaclaurin

private lemma integral_bernoulliKernel_mul_eq_sub_subinterval {j : ℕ} (hj : 1 ≤ j)
    {n : ℤ} {t₁ t₂ : ℝ} (ht₁ : (n : ℝ) ≤ t₁) (h12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ n + 1)
    {g g' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Set.Icc t₁ t₂)) :
    ∫ t in t₁..t₂, bernoulliKernel j t * g t =
      (bernoulliKernel (j + 1) t₂ * g t₂ - bernoulliKernel (j + 1) t₁ * g t₁) -
        ∫ t in t₁..t₂, bernoulliKernel (j + 1) t * g' t := by
  let u : ℝ → ℝ := fun t => bernoulliFun (j + 1) (t - n) / ((j + 1)! : ℝ)
  let u' : ℝ → ℝ := fun t => bernoulliFun j (t - n) / (j ! : ℝ)
  have hu_deriv : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt u (u' t) t := by
    intro t _
    have hcomp : HasDerivAt (fun y : ℝ => bernoulliFun (j + 1) (y - n))
        (((j + 1 : ℕ) : ℝ) * bernoulliFun j (t - n)) t := by
      have h1 := hasDerivAt_bernoulliFun (j + 1) (t - n)
      have h2 : HasDerivAt (fun y : ℝ => y - (n : ℝ)) 1 t := (hasDerivAt_id' t).sub_const _
      have hc := h1.comp t h2
      simpa only [Function.comp_def, Nat.add_sub_cancel, mul_one] using hc
    convert hcomp.div_const ((j + 1)! : ℝ) using 1
    simp only [u', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hj1]
  have hu'_cont : IntervalIntegrable u' volume t₁ t₂ :=
    (((continuous_bernoulliFun j).comp (continuous_id.sub continuous_const)).div_const _).intervalIntegrable _ _
  have hg_uIcc : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt g (g' t) t := by
    rw [Set.uIcc_of_le h12]
    exact hg
  have hg'_int : IntervalIntegrable g' volume t₁ t₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h12).mpr hg'.integrableOn_Icc
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hg_uIcc hu'_cont hg'_int
  have hcongr_left : ∫ t in t₁..t₂, u t * g' t = ∫ t in t₁..t₂, bernoulliKernel (j + 1) t * g' t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le h12] at ht
    have ht_icc : t ∈ Set.Icc (n : ℝ) (n + 1) := ⟨ht₁.trans ht.1, ht.2.trans ht₂⟩
    rw [bernoulliKernel_eq_on_Icc hj n ht_icc]
  have hcongr_right : ∫ t in t₁..t₂, u' t * g t = ∫ t in t₁..t₂, bernoulliKernel j t * g t := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t ∂volume, t ≠ (n : ℝ) + 1 := ae_iff.mpr (by simp)
    filter_upwards [hne] with t ht_ne ht_mem
    rw [Set.uIoc_of_le h12] at ht_mem
    have ht_ico : t ∈ Set.Ico (n : ℝ) (n + 1) :=
      ⟨ht₁.trans ht_mem.1.le, lt_of_le_of_ne (ht_mem.2.trans ht₂) ht_ne⟩
    rw [bernoulliKernel_eq_on_Ico j n ht_ico]
  have hu1 : u t₁ = bernoulliKernel (j + 1) t₁ :=
    (bernoulliKernel_eq_on_Icc hj n ⟨ht₁, h12.trans ht₂⟩).symm
  have hu2 : u t₂ = bernoulliKernel (j + 1) t₂ :=
    (bernoulliKernel_eq_on_Icc hj n ⟨ht₁.trans h12, ht₂⟩).symm
  rw [hcongr_left, hcongr_right, hu1, hu2] at hibp
  linarith

private lemma integral_bernoulliKernel_mul_eq_sub_natSteps {j : ℕ} (hj : 1 ≤ j) :
    ∀ (m : ℕ) (a b : ℝ) (_hab : a ≤ b) (_hm : ⌊a⌋ + m = ⌊b⌋)
      (g g' : ℝ → ℝ)
      (_hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
      (_hg' : ContinuousOn g' (Set.Icc a b)),
      ∫ t in a..b, bernoulliKernel j t * g t =
        (bernoulliKernel (j + 1) b * g b - bernoulliKernel (j + 1) a * g a) -
          ∫ t in a..b, bernoulliKernel (j + 1) t * g' t := by
  intro m
  induction m with
  | zero =>
    intro a b hab hm g g' hg hg'
    have hfl : ⌊a⌋ = ⌊b⌋ := by omega
    have hb_le : b ≤ (⌊a⌋ : ℝ) + 1 := by
      rw [hfl]
      exact (Int.lt_floor_add_one b).le
    exact integral_bernoulliKernel_mul_eq_sub_subinterval hj (Int.floor_le a) hab hb_le hg hg'
  | succ m ih =>
    intro a b hab hm g g' hg hg'
    let c : ℝ := ((⌊a⌋ + 1 : ℤ) : ℝ)
    have hac : a ≤ c := by
      simp only [c, Int.cast_add, Int.cast_one]
      exact (Int.lt_floor_add_one a).le
    have hcb : c ≤ b := by
      have h1 : ⌊a⌋ + 1 ≤ ⌊b⌋ := by omega
      exact (Int.cast_le.mpr h1).trans (Int.floor_le b)
    have hc_eq : c = (⌊a⌋ : ℝ) + 1 := by simp [c]
    have hfl_c : ⌊c⌋ = ⌊a⌋ + 1 := Int.floor_intCast _
    have hm' : ⌊c⌋ + m = ⌊b⌋ := by omega
    have hg_cont : ContinuousOn g (Set.Icc a b) :=
      fun t ht => (hg t ht).continuousAt.continuousWithinAt
    have h1 := integral_bernoulliKernel_mul_eq_sub_subinterval hj (Int.floor_le a) hac hc_eq.le
      (fun t ht => hg t ⟨ht.1, ht.2.trans hcb⟩) (hg'.mono (Set.Icc_subset_Icc_right hcb))
    have h2 := ih c b hcb hm' g g'
      (fun t ht => hg t ⟨hac.trans ht.1, ht.2⟩) (hg'.mono (Set.Icc_subset_Icc_left hac))
    have hJ_ac : IntervalIntegrable (fun t => bernoulliKernel j t * g t) volume a c :=
      intervalIntegrable_bernoulliKernel_mul j hac (hg_cont.mono (Set.Icc_subset_Icc_right hcb))
    have hJ_cb : IntervalIntegrable (fun t => bernoulliKernel j t * g t) volume c b :=
      intervalIntegrable_bernoulliKernel_mul j hcb (hg_cont.mono (Set.Icc_subset_Icc_left hac))
    have hJ1_ac : IntervalIntegrable (fun t => bernoulliKernel (j + 1) t * g' t) volume a c :=
      intervalIntegrable_bernoulliKernel_mul (j + 1) hac (hg'.mono (Set.Icc_subset_Icc_right hcb))
    have hJ1_cb : IntervalIntegrable (fun t => bernoulliKernel (j + 1) t * g' t) volume c b :=
      intervalIntegrable_bernoulliKernel_mul (j + 1) hcb (hg'.mono (Set.Icc_subset_Icc_left hac))
    rw [← intervalIntegral.integral_add_adjacent_intervals hJ_ac hJ_cb,
      ← intervalIntegral.integral_add_adjacent_intervals hJ1_ac hJ1_cb, h1, h2]
    ring

theorem integral_bernoulliKernel_mul_eq_sub {j : ℕ} (hj : 1 ≤ j) {a b : ℝ} (hab : a ≤ b)
    {g g' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Set.Icc a b)) :
    ∫ t in a..b, bernoulliKernel j t * g t =
      (bernoulliKernel (j + 1) b * g b - bernoulliKernel (j + 1) a * g a) -
        ∫ t in a..b, bernoulliKernel (j + 1) t * g' t := by
  have hfl : ⌊a⌋ ≤ ⌊b⌋ := Int.floor_le_floor hab
  let m := Int.toNat (⌊b⌋ - ⌊a⌋)
  have hm : ⌊a⌋ + m = ⌊b⌋ := by
    dsimp only [m]
    omega
  exact integral_bernoulliKernel_mul_eq_sub_natSteps hj m a b hab hm g g' hg hg'


end HigherOrderEulerMaclaurin
end AnalyticNumberTheory.AnalyticTools.Summation
end
end

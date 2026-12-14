import Conjectures.Goldbach.Ogp12FiPrimes.TypeIAxis
import Conjectures.Goldbach.Ogp12FiPrimes.TypeII
import Conjectures.Goldbach.Ogp12FiPrimes.Deduplication
import Conjectures.Goldbach.Ogp12FiWeighted.Weights

namespace Conjectures.Goldbach.Ogp12FiPrimes_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter ArithmeticFunction MeasureTheory Topology
noncomputable section

def Endpoint1 (θ : ℝ) : Prop := ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℕ,
  ∑ q ∈ moduli X θ, unweightedErr X q (c q) ≤ X / Real.log X ^ j

def PrimeEndpoint (θ : ℝ) : Prop := ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℕ,
  ∑ q ∈ moduli X θ, primeErr X q (c q) ≤ X / Real.log X ^ j

def PrimeVarying (θ : ℝ) : Prop := ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (c : ℕ → ℕ) (y : ℕ → ℝ),
  (∀ q ∈ moduli X θ, 0 ≤ y q ∧ y q ≤ X) →
  ∑ q ∈ moduli X θ, primeErr (y q) q (c q) ≤ X / Real.log X ^ j

def PrimeWeighted (θ J C : ℝ) : Prop := ∃ K X₀ : ℝ, 0 < K ∧ ∀ X : ℝ, X₀ ≤ X →
  ∀ (c : ℕ → ℕ) (y : ℕ → ℝ), (∀ q ∈ moduli X θ, 0 ≤ y q ∧ y q ≤ X) →
    ∑ q ∈ moduli X θ, tau q ^ C * primeErr (y q) q (c q) ≤ K * X / Real.log X ^ J

lemma trim_error1 {X : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) (q c : ℕ) :
    |unweightedMass X q c - ∑ z ∈ retained X q c, unweightedWeight z| ≤
      18 * Real.log X ^ 3 * X ^ (7 / 8 : ℝ) := by
  have hs := retained_subset X q c
  rw [unweightedMass, ← sum_sdiff_eq_sub hs,
    abs_of_nonneg (sum_nonneg fun z _ => unweightedWeight_nonneg z)]
  have h1 : ∑ z ∈ pairs X q c \ retained X q c, unweightedWeight z ≤
      2 * ∑ z ∈ pairs X q c \ retained X q c, weight z := by
    rw [mul_sum]
    exact sum_le_sum fun z _ => unweightedWeight_le_two_weight z
  have h2 := trim_error hx hl q c
  rw [mass, trimmed, ← sum_sdiff_eq_sub hs,
    abs_of_nonneg (sum_nonneg fun z _ => weight_nonneg z)] at h2
  linarith

lemma primitive_error1 {X : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) (q c : ℕ) :
    |(∑ z ∈ retained X q c, unweightedWeight z) -
      ∑ z ∈ primitivePairs X q c, unweightedWeight z| ≤
      32 * Real.log X ^ 3 * Real.sqrt X := by
  have hs : primitivePairs X q c ⊆ retained X q c := filter_subset _ _
  rw [← sum_sdiff_eq_sub hs, abs_of_nonneg (sum_nonneg fun z _ => unweightedWeight_nonneg z)]
  have h1 : ∑ z ∈ retained X q c \ primitivePairs X q c, unweightedWeight z ≤
      2 * ∑ z ∈ retained X q c \ primitivePairs X q c, weight z := by
    rw [mul_sum]
    exact sum_le_sum fun z _ => unweightedWeight_le_two_weight z
  have h2 := primitive_error hx hl q c
  rw [trimmed, ← sum_sdiff_eq_sub hs,
    abs_of_nonneg (sum_nonneg fun z _ => weight_nonneg z)] at h2
  linarith

lemma primitive_split1 {X θ : ℝ} (hx : 1 ≤ X) (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (q c : ℕ) :
    ∑ z ∈ primitivePairs X q c, unweightedWeight z = firstSum1 X θ q c + secondSum1 X θ q c := by
  have hu : 1 ≤ smallCut X θ := Nat.le_floor (by simpa using Real.one_le_rpow hx (sub_nonneg.mpr hθ'.le))
  have hv : 1 ≤ largeCut X := Nat.le_floor (by simpa using Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 5 / 8))
  rw [firstSum1, secondSum1, ← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  have hr := (mem_filter.mp hz).1
  rw [unweightedWeight, ite_eq_left (mem_filter.mp hr).2.1,
    vaughan hu hv (retained_size hx hθ hr)]

lemma split_error1 {X θ : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) (hθ : 0 ≤ θ)
    (hθ' : θ < 1 / 8) (q c : ℕ) :
    |unweightedMass X q c - (firstSum1 X θ q c + secondSum1 X θ q c)| ≤ 2 * cost X := by
  have hx1 : 1 ≤ X := by linarith
  have hl0 : 0 ≤ Real.log X := by linarith
  rw [← primitive_split1 hx1 hθ hθ' q c]
  refine (abs_sub_le _ (∑ z ∈ retained X q c, unweightedWeight z) _).trans
    ((add_le_add (trim_error1 hx hl q c) (primitive_error1 hx hl q c)).trans ?_)
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left (sqrt_cost hx1)
    (by positivity : 0 ≤ 32 * Real.log X ^ 3)]

lemma nonunit_error1 {X θ : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) (hθ : θ < 1 / 8)
    {q c : ℕ} (hq : q ∈ moduli X θ) (hc : ¬ c.Coprime q) : unweightedErr X q c ≤ 2 * cost X := by
  have hx1 : 1 ≤ X := by linarith
  have hq' := (mem_moduli hx1).mp hq
  have hqx : (q : ℝ) ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    exact hq'.2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  rw [unweightedErr, unweightedMain, density, ite_eq_right hc, zero_mul, sub_zero,
    abs_of_nonneg (unweightedMass_nonneg _ _ _)]
  refine (unweightedMass_le_two_mass X q c).trans ?_
  have hnm := nonunit_mass hx hl hq'.1 hqx hc
  have hsq := sqrt_cost hx1
  unfold cost
  have hpos : 0 ≤ Real.log X ^ 3 := by positivity
  nlinarith

theorem endpoint1 {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) : Endpoint1 θ := by
  intro j
  filter_upwards [eventually_ge_atTop 4, log_large 4, cost_negligible hθ' (j + 1),
    typeI_estimate1 hθ hθ' (j + 1), second_estimate1 hθ hθ' (j + 1)] with X hx hl he hi hii
  intro c
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  have hbudget : ∑ q ∈ moduli X θ, unweightedErr X q (c q) ≤
      2 * (∑ _q ∈ moduli X θ, cost X) +
      ((∑ q ∈ unitModuli X θ c, |firstSum1 X θ q (c q) - unweightedMain X q (c q)|) +
      ∑ q ∈ unitModuli X θ c, |secondSum1 X θ q (c q)|) := by
    rw [mul_sum, ← sum_add_distrib, unitModuli, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    split
    next =>
      have hse := split_error1 hx (by linarith) hθ hθ' q (c q)
      refine (abs_sub_le _ (firstSum1 X θ q (c q) + secondSum1 X θ q (c q)) _).trans
        (add_le_add hse ?_)
      rw [add_sub_right_comm]
      exact abs_add_le _ _
    next hc =>
      rw [add_zero]
      exact nonunit_error1 hx (by linarith) hθ' hq hc
  refine hbudget.trans ((add_le_add (mul_le_mul_of_nonneg_left he (by norm_num))
    (add_le_add (hi c) (hii c))).trans ?_)
  rw [pow_succ]
  field_simp
  linarith

lemma pairs_filter_le {X t : ℝ} (ht : 0 ≤ t) (htX : t ≤ X) (q c : ℕ) :
    (pairs X q c).filter (fun z => (normSq z : ℝ) ≤ t) = pairs t q c := by
  ext z
  rw [mem_filter, mem_pairs, mem_pairs, Nat.le_floor_iff ht, Nat.le_floor_iff (ht.trans htX)]
  exact ⟨fun h => ⟨h.1.1, h.2, h.1.2.2⟩, fun h => ⟨⟨h.1, h.2.1.trans htX, h.2.2⟩, h.2.1⟩⟩

lemma deweightedMass_eq_abel {X : ℝ} (hX : 4 ≤ X) (q c : ℕ) :
    deweightedMass X q c = unweightedMass X q c / Real.log X +
      ∫ t in (3 : ℝ)..X, unweightedMass t q c / (t * Real.log t ^ 2) := by
  have h3X : (3 : ℝ) ≤ X := by linarith
  have hX0 : 0 ≤ X := by linarith
  let S := pairs X q c
  have hterm (z : ℕ × ℤ) (hz : z ∈ S) :
      deweightedWeight z = unweightedWeight z / Real.log X +
        ∫ t in (3 : ℝ)..X, (if (normSq z : ℝ) ≤ t then
          unweightedWeight z / (t * Real.log t ^ 2) else 0) := by
    by_cases hp : z.1.Prime
    · have hge3 : (3 : ℝ) ≤ (normSq z : ℝ) := by
        have : 4 ≤ normSq z := by rw [normSq_eq]; nlinarith [hp.two_le]
        exact_mod_cast (by omega : 3 ≤ normSq z)
      have hleX : (normSq z : ℝ) ≤ X := (Nat.le_floor_iff hX0).mp (mem_pairs.mp hz).2.1
      have hind := indicator_inv_log_integral (by norm_num : (1 : ℝ) < 3) hge3 hleX
      have hmul : ∫ t in (3 : ℝ)..X, (if (normSq z : ℝ) ≤ t then
            unweightedWeight z / (t * Real.log t ^ 2) else 0) =
          unweightedWeight z * ∫ t in (3 : ℝ)..X, (if (normSq z : ℝ) ≤ t then
            1 / (t * Real.log t ^ 2) else 0) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        split
        · ring
        · ring
      rw [hmul, hind, deweightedWeight, unweightedWeight, ite_eq_left hp, ite_eq_left hp]
      ring
    · simp [deweightedWeight, unweightedWeight, hp]
  have hi (z : ℕ × ℤ) (hz : z ∈ S) :
      IntervalIntegrable (fun t : ℝ => if (normSq z : ℝ) ≤ t then
        unweightedWeight z / (t * Real.log t ^ 2) else 0) volume 3 X := by
    by_cases hp : z.1.Prime
    · have hge3 : (3 : ℝ) ≤ (normSq z : ℝ) := by
        have : 4 ≤ normSq z := by rw [normSq_eq]; nlinarith [hp.two_le]
        exact_mod_cast (by omega : 3 ≤ normSq z)
      have hleX : (normSq z : ℝ) ≤ X := (Nat.le_floor_iff hX0).mp (mem_pairs.mp hz).2.1
      have hcont : ContinuousOn (fun t : ℝ => unweightedWeight z / (t * Real.log t ^ 2)) (Set.Icc 3 X) := by
        intro t ht
        have ht1 : 1 < t := by linarith [ht.1]
        exact (continuousAt_const.div
          (continuousAt_id.mul ((Real.continuousAt_log (by linarith)).pow 2))
          (mul_ne_zero (by linarith) (pow_ne_zero 2 (Real.log_pos ht1).ne'))).continuousWithinAt
      have h1 : IntervalIntegrable (fun t : ℝ => if (normSq z : ℝ) ≤ t then
          unweightedWeight z / (t * Real.log t ^ 2) else 0) volume 3 (normSq z : ℝ) := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
        have hne : ∀ᵐ t ∂volume, t ≠ (normSq z : ℝ) := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with t hmem ht
        rw [Set.uIoc_of_le hge3] at hmem
        simp [not_le.mpr (lt_of_le_of_ne hmem.2 ht)]
      have h2 : IntervalIntegrable (fun t : ℝ => if (normSq z : ℝ) ≤ t then
          unweightedWeight z / (t * Real.log t ^ 2) else 0) volume (normSq z : ℝ) X := by
        have hg : IntervalIntegrable (fun t : ℝ => unweightedWeight z / (t * Real.log t ^ 2))
            volume (normSq z : ℝ) X :=
          (hcont.mono (by rw [Set.uIcc_of_le hleX]; exact Set.Icc_subset_Icc_left hge3)).intervalIntegrable
        refine hg.congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with t hmem
        rw [Set.uIoc_of_le hleX] at hmem
        simp [hmem.1.le]
      exact h1.trans h2
    · simp only [unweightedWeight, ite_eq_right hp, zero_div, ite_self]
      exact intervalIntegrable_const
  rw [deweightedMass, sum_congr rfl hterm, sum_add_distrib, ← sum_div,
    ← intervalIntegral.integral_finsetSum hi]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le h3X] at ht
  have ht0 : 0 ≤ t := by linarith [ht.1]
  rw [← sum_filter, ← sum_div, pairs_filter_le ht0 ht.2 q c]
  rfl

lemma intervalIntegrable_unweightedErr {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) {q : ℕ} (hq : 1 ≤ q)
    (c : ℕ) :
    IntervalIntegrable (fun t : ℝ => unweightedErr t q c / (t * Real.log t ^ 2)) volume a b := by
  have hm1 : Measurable (fun t : ℝ => unweightedMass t q c) := (unweightedMass_mono q c).measurable
  have hm2 : Measurable (fun t : ℝ => unweightedMain t q c) := by
    have hmono : Monotone (fun t : ℝ => unweightedMain t q c) := fun s t hst =>
      mul_le_mul_of_nonneg_left (unweightedIntegral_mono hst) (density_nonneg hq c)
    exact hmono.measurable
  have hm : Measurable (fun t : ℝ => unweightedErr t q c / (t * Real.log t ^ 2)) :=
    ((hm1.sub hm2).abs).div (measurable_id.mul (Real.measurable_log.pow_const 2))
  have hb0 : 0 ≤ b := by linarith
  let M := 2 * total b q c
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (total_nonneg hb0 hq c)
  have hint : IntegrableOn (fun t : ℝ => unweightedErr t q c / (t * Real.log t ^ 2)) (Set.uIoc a b) := by
    have hdom : IntegrableOn (fun _ : ℝ => M) (Set.uIoc a b) := integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hab] at ht
    have ht3 : 3 ≤ t := ha.trans ht.1.le
    have hlog : 1 ≤ Real.log t := one_le_log_three.trans (Real.log_le_log (by norm_num) ht3)
    have hden : 1 ≤ t * Real.log t ^ 2 := by nlinarith [one_le_pow₀ hlog (n := 2)]
    have hnn : 0 ≤ unweightedErr t q c := abs_nonneg _
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hnn, abs_of_pos (by linarith)]
    refine (div_le_self (abs_nonneg _) hden).trans ?_
    have herr : unweightedErr t q c ≤ M := by
      unfold unweightedErr M total
      refine (abs_sub _ _).trans ?_
      have hmn : 0 ≤ unweightedMain t q c := mul_nonneg (density_nonneg hq c) (unweightedIntegral_nonneg t)
      rw [abs_of_nonneg (unweightedMass_nonneg _ _ _), abs_of_nonneg hmn]
      have h1 : unweightedMass t q c ≤ 2 * mass b q c :=
        (unweightedMass_mono q c ht.2).trans (unweightedMass_le_two_mass b q c)
      have h2 : unweightedMain t q c ≤ 2 * mainTerm b q c := by
        unfold unweightedMain mainTerm
        have hli := (unweightedIntegral_mono ht.2).trans (unweightedIntegral_le_two_area hb0)
        linarith [mul_le_mul_of_nonneg_left hli (density_nonneg hq c)]
      linarith
    exact herr
  exact (intervalIntegrable_iff.mpr hint)

lemma intervalIntegrable_unweightedMass_div {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) (q c : ℕ) :
    IntervalIntegrable (fun t : ℝ => unweightedMass t q c / (t * Real.log t ^ 2)) volume a b := by
  have hm : Measurable (fun t : ℝ => unweightedMass t q c / (t * Real.log t ^ 2)) :=
    (unweightedMass_mono q c).measurable.div (measurable_id.mul (Real.measurable_log.pow_const 2))
  let M := unweightedMass b q c
  have hint : IntegrableOn (fun t : ℝ => unweightedMass t q c / (t * Real.log t ^ 2)) (Set.uIoc a b) := by
    have hdom : IntegrableOn (fun _ : ℝ => M) (Set.uIoc a b) := integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hab] at ht
    have ht3 : 3 ≤ t := ha.trans ht.1.le
    have hlog : 1 ≤ Real.log t := one_le_log_three.trans (Real.log_le_log (by norm_num) ht3)
    have hden : 1 ≤ t * Real.log t ^ 2 := by nlinarith [one_le_pow₀ hlog (n := 2)]
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (unweightedMass_nonneg _ _ _), abs_of_pos (by linarith)]
    exact (div_le_self (unweightedMass_nonneg _ _ _) hden).trans (unweightedMass_mono q c ht.2)
  exact (intervalIntegrable_iff.mpr hint)

lemma intervalIntegrable_unweightedMain_div {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) {q : ℕ}
    (hq : 1 ≤ q) (c : ℕ) :
    IntervalIntegrable (fun t : ℝ => unweightedMain t q c / (t * Real.log t ^ 2)) volume a b := by
  have hmono : Monotone (fun t : ℝ => unweightedMain t q c) := fun s t hst =>
    mul_le_mul_of_nonneg_left (unweightedIntegral_mono hst) (density_nonneg hq c)
  have hm : Measurable (fun t : ℝ => unweightedMain t q c / (t * Real.log t ^ 2)) :=
    hmono.measurable.div (measurable_id.mul (Real.measurable_log.pow_const 2))
  let M := unweightedMain b q c
  have hint : IntegrableOn (fun t : ℝ => unweightedMain t q c / (t * Real.log t ^ 2)) (Set.uIoc a b) := by
    have hdom : IntegrableOn (fun _ : ℝ => M) (Set.uIoc a b) := integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hab] at ht
    have ht3 : 3 ≤ t := ha.trans ht.1.le
    have hlog : 1 ≤ Real.log t := one_le_log_three.trans (Real.log_le_log (by norm_num) ht3)
    have hden : 1 ≤ t * Real.log t ^ 2 := by nlinarith [one_le_pow₀ hlog (n := 2)]
    have hnn : 0 ≤ unweightedMain t q c := mul_nonneg (density_nonneg hq c) (unweightedIntegral_nonneg t)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hnn, abs_of_pos (by linarith)]
    exact (div_le_self hnn hden).trans (hmono ht.2)
  exact (intervalIntegrable_iff.mpr hint)

lemma deweighted_sub_two_primeMain_le {X : ℝ} (hX : 4 ≤ X) {q : ℕ} (hq : 1 ≤ q) (c : ℕ) :
    |deweightedMass X q c - 2 * primeMain X q c| ≤
      unweightedErr X q c / Real.log X +
        ∫ t in (3 : ℝ)..X, unweightedErr t q c / (t * Real.log t ^ 2) := by
  have h3X : (3 : ℝ) ≤ X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hmain : 2 * primeMain X q c = unweightedMain X q c / Real.log X +
      ∫ t in (3 : ℝ)..X, unweightedMain t q c / (t * Real.log t ^ 2) := by
    rw [primeMain, show 2 * (density q c * primeIntegral X) = density q c * (2 * primeIntegral X) by ring,
      two_mul_primeIntegral_eq hX, mul_add, ← mul_div_assoc, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold unweightedMain; ring
  rw [deweightedMass_eq_abel hX, hmain, show unweightedMass X q c / Real.log X +
      (∫ t in (3 : ℝ)..X, unweightedMass t q c / (t * Real.log t ^ 2)) -
      (unweightedMain X q c / Real.log X +
      ∫ t in (3 : ℝ)..X, unweightedMain t q c / (t * Real.log t ^ 2)) =
      (unweightedMass X q c - unweightedMain X q c) / Real.log X +
      ((∫ t in (3 : ℝ)..X, unweightedMass t q c / (t * Real.log t ^ 2)) -
      ∫ t in (3 : ℝ)..X, unweightedMain t q c / (t * Real.log t ^ 2)) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hlogX]; rfl
  · rw [← intervalIntegral.integral_sub (intervalIntegrable_unweightedMass_div le_rfl h3X q c)
        (intervalIntegrable_unweightedMain_div le_rfl h3X hq c)]
    have hrew : (fun t : ℝ => unweightedMass t q c / (t * Real.log t ^ 2) -
        unweightedMain t q c / (t * Real.log t ^ 2)) =
        fun t => (unweightedMass t q c - unweightedMain t q c) / (t * Real.log t ^ 2) := by
      funext t; ring
    rw [hrew, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le h3X ?_
      (intervalIntegrable_unweightedErr le_rfl h3X hq c)
    filter_upwards with t ht
    have ht3 : 3 ≤ t := ht.1.le
    have hlog : 1 ≤ Real.log t := one_le_log_three.trans (Real.log_le_log (by norm_num) ht3)
    have hden : 0 < t * Real.log t ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden]; rfl

lemma mass_le_general {t : ℝ} (ht : 1 ≤ t) {q : ℕ} (hq : 1 ≤ q) (c : ℕ) :
    mass t q c ≤ 8 * Real.log t ^ 2 * (t / q + 1) := by
  let T := (Icc 1 ⌊t⌋₊).filter fun n => n % q = c % q
  have hT : T.card ≤ ⌊t⌋₊ / q + 1 := by
    rw [← card_range (⌊t⌋₊ / q + 1)]
    refine card_le_card_of_injOn (fun n => n / q) ?_ ?_
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))
    · intro n hn m hm he
      have hr := (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
      change n / q = m / q at he
      have h := Nat.div_add_mod n q
      rw [he, hr, Nat.div_add_mod] at h
      exact h.symm
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hT' : (T.card : ℝ) ≤ t / q + 1 := by
    refine (Nat.cast_le.mpr hT).trans ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.cast_div_le.trans (div_le_div_of_nonneg_right
      (Nat.floor_le (by linarith)) hq'.le)) le_rfl
  have hnorm : ∀ z ∈ pairs t q c, normSq z ∈ T :=
    fun _ hz => mem_filter.mpr ⟨norm_mem hz, (mem_pairs.mp hz).2.2⟩
  refine (mass_on_norms ht (filter_subset _ _) hnorm).trans ?_
  refine (mul_le_mul_of_nonneg_right hT' (by positivity : 0 ≤ 8 * Real.log t ^ 2)).trans_eq ?_
  ring

def trivialConst : ℝ := 32 + psi 1 * Real.pi * 2 ^ 16

lemma trivialConst_pos : 0 < trivialConst := by
  have := psi_one.1
  have := Real.pi_pos
  unfold trivialConst
  positivity

lemma unweightedErr_trivial {X θ t : ℝ} (hX : 4 ≤ X) (hL : 1 ≤ Real.log X)
    (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (ht : 3 ≤ t) (htX : t ≤ X) (c : ℕ → ℕ) :
    ∑ q ∈ moduli X θ, unweightedErr t q (c q) ≤
      trivialConst * t * Real.log X ^ 16 + 16 * X ^ θ * Real.log X ^ 2 := by
  have hx1 : 1 ≤ X := by linarith
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hlt : Real.log t ≤ Real.log X := Real.log_le_log (by linarith) htX
  have hlt0 : 0 ≤ Real.log t := Real.log_nonneg ht1
  obtain ⟨hN, hNX⟩ := modulus_range hx1 hθ (by linarith)
  have hNlog : Real.log (⌊X ^ θ⌋₊ : ℝ) ≤ Real.log X :=
    Real.log_le_log (Nat.cast_pos.mpr hN) hNX
  have hN0 : 0 ≤ Real.log (⌊X ^ θ⌋₊ : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  have hterm (q : ℕ) (hq : q ∈ moduli X θ) :
      unweightedErr t q (c q) ≤
        16 * Real.log X ^ 2 * t * (1 / (q : ℝ)) + 16 * Real.log X ^ 2 +
          psi 1 * Real.pi * t * (tau q ^ 4 / q) := by
    have hq1 := (mem_Icc.mp hq).1
    unfold unweightedErr
    refine (abs_sub _ _).trans ?_
    have hmn : 0 ≤ unweightedMain t q (c q) := mul_nonneg (density_nonneg hq1 _) (unweightedIntegral_nonneg t)
    rw [abs_of_nonneg (unweightedMass_nonneg _ _ _), abs_of_nonneg hmn]
    have h1 : unweightedMass t q (c q) ≤ 16 * Real.log X ^ 2 * t * (1 / (q : ℝ)) + 16 * Real.log X ^ 2 := by
      have hm := (unweightedMass_le_two_mass t q (c q)).trans
        (mul_le_mul_of_nonneg_left (mass_le_general ht1 hq1 (c q)) (by norm_num))
      have hsq : Real.log t ^ 2 ≤ Real.log X ^ 2 := pow_le_pow_left₀ hlt0 hlt 2
      have hnon : 0 ≤ t / (q : ℝ) + 1 := by positivity
      calc
        _ ≤ 2 * (8 * Real.log X ^ 2 * (t / q + 1)) := by
          refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hnon
        _ = _ := by ring
    have h2 : unweightedMain t q (c q) ≤ psi 1 * Real.pi * t * (tau q ^ 4 / q) := by
      unfold unweightedMain
      have hd := density_le hq1 (c q)
      have hi := unweightedIntegral_le_two_area ht0
      rw [area_eq] at hi
      refine (mul_le_mul hd hi (unweightedIntegral_nonneg t) (by have := psi_one.1; unfold tau; positivity)).trans_eq ?_
      ring
    linarith
  calc
    _ ≤ ∑ q ∈ moduli X θ, (16 * Real.log X ^ 2 * t * (1 / (q : ℝ)) + 16 * Real.log X ^ 2 +
          psi 1 * Real.pi * t * (tau q ^ 4 / q)) := sum_le_sum hterm
    _ = 16 * Real.log X ^ 2 * t * (∑ q ∈ moduli X θ, 1 / (q : ℝ)) +
          16 * Real.log X ^ 2 * ((moduli X θ).card : ℝ) +
          psi 1 * Real.pi * t * (∑ q ∈ moduli X θ, tau q ^ 4 / q) := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← mul_sum]
      ring
    _ ≤ 16 * Real.log X ^ 2 * t * (2 * Real.log X) +
          16 * Real.log X ^ 2 * X ^ θ +
          psi 1 * Real.pi * t * (2 * Real.log X) ^ 16 := by
      have hh0 : ∑ q ∈ moduli X θ, 1 / (q : ℝ) ≤ 2 * Real.log X := by
        have h := harmonic_majorant hN 0
        simp only [pow_zero, pow_one] at h
        exact h.trans (by linarith)
      have hcard : ((moduli X θ).card : ℝ) ≤ X ^ θ := by
        rw [moduli, Nat.card_Icc, Nat.add_sub_cancel]
        exact Nat.floor_le (by positivity)
      have hh4 : ∑ q ∈ moduli X θ, tau q ^ 4 / q ≤ (2 * Real.log X) ^ 16 := by
        have h := harmonic_majorant hN 4
        exact h.trans (pow_le_pow_left₀ (by linarith) (by linarith) 16)
      have hψ := psi_one.1
      have hπ := Real.pi_pos
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hh0 (by positivity))
        (mul_le_mul_of_nonneg_left hcard (by positivity)))
        (mul_le_mul_of_nonneg_left hh4 (by positivity))
    _ ≤ _ := by
      have hpow : Real.log X ^ 3 ≤ Real.log X ^ 16 := pow_le_pow_right₀ hL (by decide)
      unfold trivialConst
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ 32 * t by positivity)]

theorem endpoint1_transfer {θ η ξ : ℝ} (hη : 0 < η) (hξ : 0 ≤ ξ) (hθ : θ ≤ η * ξ)
    (h : Endpoint1 ξ) (j : ℕ) : ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, X ^ η ≤ Y → Y ≤ X →
      ∀ c : ℕ → ℕ, ∑ q ∈ moduli X θ, unweightedErr Y q (c q) ≤ X / Real.log X ^ j := by
  obtain ⟨T, ht⟩ := eventually_atTop.mp (h (j + 1))
  filter_upwards [eventually_gt_atTop 1, log_large 1, log_large ((η ^ (j + 1))⁻¹),
    (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop T)] with X hx hl hl' hT
  intro Y hy hyX c
  have hx' : 0 < X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  have hxy : X ^ θ ≤ Y ^ ξ := by
    refine (Real.rpow_le_rpow_of_exponent_le hx.le hθ).trans ?_
    rw [Real.rpow_mul hx'.le]
    exact Real.rpow_le_rpow (by positivity) hy hξ
  have hs : moduli X θ ⊆ moduli Y ξ := Icc_subset_Icc le_rfl (Nat.floor_mono hxy)
  have hlog : η * Real.log X ≤ Real.log Y := by
    rw [← Real.log_rpow hx']
    exact Real.log_le_log (by positivity) hy
  have hpow : Real.log X ^ j ≤ Real.log Y ^ (j + 1) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hlog (j + 1))
    rw [mul_pow, pow_succ (Real.log X), mul_left_comm]
    exact le_mul_of_one_le_right (by positivity) ((inv_le_iff_one_le_mul₀' (by positivity)).mp hl')
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans ?_
  refine (ht Y (hT.trans hy) c).trans ?_
  exact (div_le_div_of_nonneg_right hyX ((pow_pos hl0 j).le.trans hpow)).trans
    (div_le_div_of_nonneg_left hx'.le (pow_pos hl0 _) hpow)

set_option maxHeartbeats 800000 in
theorem prime_endpoint {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) : PrimeEndpoint θ := by
  let ξ := (θ + 1 / 8) / 2
  have hξ : 0 < ξ := by unfold ξ; linarith
  have hξ' : ξ < 1 / 8 := by unfold ξ; linarith
  let η := 8 * ξ
  have hη : 0 < η := by unfold η; positivity
  have hη' : η < 1 := by unfold η; linarith
  have hle : θ ≤ η * ξ := by unfold η ξ; nlinarith [sq_nonneg (8 * θ - 1)]
  intro j
  let m := j + 18
  filter_upwards [eventually_ge_atTop 4, log_large (trivialConst + 10),
    (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop 3),
    power_saving hη' 1 m 0,
    power_saving (by linarith : θ < 1) 16 2 (j + 2),
    power_saving (by linarith : 1 / 2 + θ < 1) 68 3 (j + 2),
    endpoint1_transfer hη hξ.le hle (endpoint1 hξ.le hξ') (j + 2)]
    with X hx hl hη3 hpow hth1 hth2 htr
  intro c
  have hx0 : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have htc := trivialConst_pos
  have hl1 : 1 ≤ Real.log X := by linarith
  have hlog0 : 0 < Real.log X := by linarith
  let Y := X / Real.log X ^ m
  have hY_ge_eta : X ^ η ≤ Y := by
    rw [one_mul, pow_zero, div_one] at hpow
    exact (le_div_iff₀ (by positivity)).mpr (by linarith [hpow])
  have h3Y : 3 ≤ Y := hη3.trans hY_ge_eta
  have hYX : Y ≤ X := div_le_self hx0.le (one_le_pow₀ hl1)
  have h3X : 3 ≤ X := h3Y.trans hYX
  have hstep1 : ∑ q ∈ moduli X θ, |deweightedMass X q (c q) - 2 * primeMain X q (c q)| ≤
      (∑ q ∈ moduli X θ, unweightedErr X q (c q)) / Real.log X +
        ∫ t in (3 : ℝ)..X, (∑ q ∈ moduli X θ, unweightedErr t q (c q)) / (t * Real.log t ^ 2) := by
    have hhi : ∀ q ∈ moduli X θ, IntervalIntegrable
        (fun t : ℝ => unweightedErr t q (c q) / (t * Real.log t ^ 2)) volume 3 X :=
      fun q hq => intervalIntegrable_unweightedErr le_rfl h3X (mem_Icc.mp hq).1 (c q)
    calc
      _ ≤ ∑ q ∈ moduli X θ, (unweightedErr X q (c q) / Real.log X +
            ∫ t in (3 : ℝ)..X, unweightedErr t q (c q) / (t * Real.log t ^ 2)) :=
        sum_le_sum fun q hq => deweighted_sub_two_primeMain_le hx (mem_Icc.mp hq).1 (c q)
      _ = (∑ q ∈ moduli X θ, unweightedErr X q (c q)) / Real.log X +
            ∫ t in (3 : ℝ)..X, ∑ q ∈ moduli X θ, unweightedErr t q (c q) / (t * Real.log t ^ 2) := by
        rw [sum_add_distrib, ← sum_div, intervalIntegral.integral_finsetSum hhi]
      _ = _ := by
        congr 1
        refine intervalIntegral.integral_congr fun t _ => (sum_div _ _ _).symm
  have hint_all : ∀ a b : ℝ, 3 ≤ a → a ≤ b → b ≤ X →
      IntervalIntegrable (fun t : ℝ => (∑ q ∈ moduli X θ, unweightedErr t q (c q)) / (t * Real.log t ^ 2))
        volume a b := by
    intro a b ha hab _
    have hsum : IntervalIntegrable
        (fun t : ℝ => ∑ q ∈ moduli X θ, unweightedErr t q (c q) / (t * Real.log t ^ 2)) volume a b := by
      have hfun : (∑ q ∈ moduli X θ, fun t : ℝ => unweightedErr t q (c q) / (t * Real.log t ^ 2)) =
          (fun t : ℝ => ∑ q ∈ moduli X θ, unweightedErr t q (c q) / (t * Real.log t ^ 2)) := by
        funext t; exact Finset.sum_apply t _ _
      rw [← hfun]
      exact IntervalIntegrable.sum (moduli X θ)
        fun q hq => intervalIntegrable_unweightedErr ha hab (mem_Icc.mp hq).1 (c q)
    exact hsum.congr fun t _ => (sum_div _ _ _).symm
  have hsplit_int :
      (∫ t in (3 : ℝ)..X, (∑ q ∈ moduli X θ, unweightedErr t q (c q)) / (t * Real.log t ^ 2)) =
      (∫ t in (3 : ℝ)..Y, (∑ q ∈ moduli X θ, unweightedErr t q (c q)) / (t * Real.log t ^ 2)) +
      (∫ t in Y..X, (∑ q ∈ moduli X θ, unweightedErr t q (c q)) / (t * Real.log t ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_all 3 Y le_rfl h3Y hYX) (hint_all Y X h3Y hYX le_rfl)).symm
  have hlow_int :
      (∫ t in (3 : ℝ)..Y, (∑ q ∈ moduli X θ, unweightedErr t q (c q)) / (t * Real.log t ^ 2)) ≤
      trivialConst * Y * Real.log X ^ 16 + 16 * X ^ θ * Real.log X ^ 2 := by
    have hg1 : IntervalIntegrable (fun _ : ℝ => trivialConst * Real.log X ^ 16) volume 3 Y :=
      intervalIntegrable_const
    have hg2 : IntervalIntegrable (fun t : ℝ => (16 * X ^ θ * Real.log X ^ 2) * (1 / (t * Real.log t ^ 2)))
        volume 3 Y := by
      have hcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t ^ 2)) (Set.uIcc 3 Y) := by
        rw [Set.uIcc_of_le h3Y]
        intro t ht
        have ht1 : 1 < t := by linarith [ht.1]
        exact (continuousAt_const.div
          (continuousAt_id.mul ((Real.continuousAt_log (by linarith)).pow 2))
          (mul_ne_zero (by linarith) (pow_ne_zero 2 (Real.log_pos ht1).ne'))).continuousWithinAt
      exact hcont.intervalIntegrable.const_mul _
    have hmono := intervalIntegral.integral_mono_on h3Y (hint_all 3 Y le_rfl h3Y hYX) (hg1.add hg2)
      (fun t ht => by
        have ht3 : 3 ≤ t := ht.1
        have htX : t ≤ X := ht.2.trans hYX
        have hlt : 1 ≤ Real.log t := one_le_log_three.trans (Real.log_le_log (by norm_num) ht3)
        have hden : 0 < t * Real.log t ^ 2 := by positivity
        have htriv := unweightedErr_trivial hx hl1 hθ hθ' ht3 htX c
        refine (div_le_div_of_nonneg_right htriv hden.le).trans ?_
        rw [add_div]
        refine add_le_add ?_ (le_of_eq (by ring))
        rw [div_le_iff₀ hden]
        nlinarith [one_le_pow₀ hlt (n := 2), show 0 ≤ trivialConst * t * Real.log X ^ 16 by positivity])
    rw [intervalIntegral.integral_add hg1 hg2, intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul] at hmono
    have hinv : ∫ t in (3 : ℝ)..Y, 1 / (t * Real.log t ^ 2) ≤ 1 := by
      refine (integral_inv_t_log_sq_le (by norm_num : (2 : ℝ) ≤ 3) h3Y).trans ?_
      rw [div_le_one (by linarith [one_le_log_three])]
      exact one_le_log_three
    have hYsub : Y - 3 ≤ Y := by linarith
    refine hmono.trans (add_le_add ?_ ?_)
    · nlinarith [mul_le_mul_of_nonneg_right hYsub (show 0 ≤ trivialConst * Real.log X ^ 16 by positivity)]
    · exact mul_le_of_le_one_right (by positivity) hinv
  have hhigh_int :
      (∫ t in Y..X, (∑ q ∈ moduli X θ, unweightedErr t q (c q)) / (t * Real.log t ^ 2)) ≤
      X / Real.log X ^ (j + 2) := by
    have hg : IntervalIntegrable (fun t : ℝ => (X / Real.log X ^ (j + 2)) * (1 / (t * Real.log t ^ 2)))
        volume Y X := by
      have hcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t ^ 2)) (Set.uIcc Y X) := by
        rw [Set.uIcc_of_le hYX]
        intro t ht
        have ht1 : 1 < t := by linarith [ht.1]
        exact (continuousAt_const.div
          (continuousAt_id.mul ((Real.continuousAt_log (by linarith)).pow 2))
          (mul_ne_zero (by linarith) (pow_ne_zero 2 (Real.log_pos ht1).ne'))).continuousWithinAt
      exact hcont.intervalIntegrable.const_mul _
    have hmono := intervalIntegral.integral_mono_on hYX (hint_all Y X h3Y hYX le_rfl) hg
      (fun t ht => by
        have ht3 : 3 ≤ t := h3Y.trans ht.1
        have hlt : 1 ≤ Real.log t := one_le_log_three.trans (Real.log_le_log (by norm_num) ht3)
        have hden : 0 < t * Real.log t ^ 2 := by positivity
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (htr t (hY_ge_eta.trans ht.1) ht.2 c) hden.le)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hinv : ∫ t in Y..X, 1 / (t * Real.log t ^ 2) ≤ 1 := by
      refine (integral_inv_t_log_sq_le (by linarith : (2 : ℝ) ≤ Y) hYX).trans ?_
      have hlY : 1 ≤ Real.log Y := one_le_log_three.trans (Real.log_le_log (by norm_num) h3Y)
      rw [div_le_one (by linarith)]
      exact hlY
    exact hmono.trans (mul_le_of_le_one_right (by positivity) hinv)
  have hend : (∑ q ∈ moduli X θ, unweightedErr X q (c q)) / Real.log X ≤ X / Real.log X ^ (j + 2) := by
    exact (div_le_self (sum_nonneg fun _ _ => abs_nonneg _) hl1).trans
      (htr X (hY_ge_eta.trans hYX) le_rfl c)
  have hYterm : trivialConst * Y * Real.log X ^ 16 ≤ trivialConst * (X / Real.log X ^ (j + 2)) := by
    unfold Y m
    rw [show j + 18 = (j + 2) + 16 by omega, pow_add]
    field_simp; rfl
  have hdedup : ∑ q ∈ moduli X θ, |primeMass X q (c q) - deweightedMass X q (c q) / 2| ≤
      68 * Real.log X ^ 3 * X ^ (1 / 2 + θ) := by
    have hcard : ((moduli X θ).card : ℝ) ≤ X ^ θ := by
      rw [moduli, Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.floor_le (by positivity)
    have hsqrt1 : 1 ≤ Real.sqrt X := (Real.le_sqrt (by norm_num) hx0.le).mpr (by linarith)
    have hper (q : ℕ) : |primeMass X q (c q) - deweightedMass X q (c q) / 2| ≤
        68 * Real.log X ^ 3 * Real.sqrt X := by
      have h1 := primeMass_sub_half_pairCount hx0.le q (c q)
      have h2 := deweightedMass_sub_pairCount_le hx hl1 q (c q)
      have htri := abs_sub_le (primeMass X q (c q)) (pairCount X q (c q) / 2)
        (deweightedMass X q (c q) / 2)
      have hdiv2 : |pairCount X q (c q) / 2 - deweightedMass X q (c q) / 2| =
          |deweightedMass X q (c q) - pairCount X q (c q)| / 2 := by
        rw [← sub_div, abs_div, abs_sub_comm, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hdiv2] at htri
      have hlog3 : 1 ≤ Real.log X ^ 3 := one_le_pow₀ hl1
      nlinarith [htri, h1, h2, hsqrt1, hlog3]
    calc
      _ ≤ ∑ _q ∈ moduli X θ, 68 * Real.log X ^ 3 * Real.sqrt X := sum_le_sum fun q _ => hper q
      _ = ((moduli X θ).card : ℝ) * (68 * Real.log X ^ 3 * Real.sqrt X) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ X ^ θ * (68 * Real.log X ^ 3 * Real.sqrt X) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by rw [Real.sqrt_eq_rpow, Real.rpow_add hx0]; ring
  have hcombine : ∑ q ∈ moduli X θ, primeErr X q (c q) ≤
      (∑ q ∈ moduli X θ, |primeMass X q (c q) - deweightedMass X q (c q) / 2|) +
        (∑ q ∈ moduli X θ, |deweightedMass X q (c q) - 2 * primeMain X q (c q)|) / 2 := by
    rw [sum_div, ← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    unfold primeErr
    refine (abs_sub_le _ (deweightedMass X q (c q) / 2) _).trans (add_le_add le_rfl ?_)
    have heq : deweightedMass X q (c q) / 2 - primeMain X q (c q) =
        (deweightedMass X q (c q) - 2 * primeMain X q (c q)) / 2 := by ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmain_sum : ∑ q ∈ moduli X θ, |deweightedMass X q (c q) - 2 * primeMain X q (c q)| ≤
      (trivialConst + 3) * (X / Real.log X ^ (j + 2)) := by
    rw [hsplit_int] at hstep1
    have h16 : 16 * X ^ θ * Real.log X ^ 2 ≤ X / Real.log X ^ (j + 2) := by
      have : 16 * Real.log X ^ 2 * X ^ θ ≤ X / Real.log X ^ (j + 2) := hth1
      linarith
    linarith [hstep1, hend, hlow_int, hhigh_int, hYterm, h16]
  have htot : ∑ q ∈ moduli X θ, primeErr X q (c q) ≤
      (trivialConst + 10) * (X / Real.log X ^ (j + 2)) := by
    have hcoeff : ((trivialConst + 3) / 2 + 1) * (X / Real.log X ^ (j + 2)) ≤
        (trivialConst + 10) * (X / Real.log X ^ (j + 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [hcombine, hdedup, hth2, hmain_sum, hcoeff]
  calc
    _ ≤ (trivialConst + 10) * (X / Real.log X ^ (j + 2)) := htot
    _ ≤ Real.log X * (X / Real.log X ^ (j + 2)) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ Real.log X ^ 2 * (X / Real.log X ^ (j + 2)) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hl1 (by decide : 2 ≠ 0)) (by positivity)
    _ = X / Real.log X ^ j := by rw [pow_add]; field_simp

lemma primeErr_zero (q c : ℕ) : primeErr 0 q c = 0 := by
  simp [primeErr, primeMass_zero, primeMain, primeIntegral_zero]

lemma primeMain_nonneg {y : ℝ} {q : ℕ} (hq : 1 ≤ q) (c : ℕ) : 0 ≤ primeMain y q c :=
  mul_nonneg (density_nonneg hq c) (primeIntegral_nonneg y)

lemma primeMain_mono {q : ℕ} (hq : 1 ≤ q) (c : ℕ) : Monotone (fun y => primeMain y q c) :=
  fun _ _ hst => mul_le_mul_of_nonneg_left (primeIntegral_mono hst) (density_nonneg hq c)

lemma primeErr_le_two_total {X y : ℝ} {q : ℕ} (hq : 1 ≤ q) (c : ℕ) (hy : 0 ≤ y) (hyX : y ≤ X) :
    primeErr y q c ≤ 2 * total X q c := by
  have hx0 : 0 ≤ X := hy.trans hyX
  rw [primeErr, total]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (primeMass_nonneg _ _ _), abs_of_nonneg (primeMain_nonneg hq c)]
  have h1 : primeMass y q c ≤ 2 * mass X q c :=
    (primeMass_mono q c hyX).trans (primeMass_le_two_mass X q c)
  have h2 : primeMain y q c ≤ mainTerm X q c := by
    unfold primeMain mainTerm
    exact mul_le_mul_of_nonneg_left ((primeIntegral_mono hyX).trans (primeIntegral_le_area hx0))
      (density_nonneg hq c)
  have h3 : 0 ≤ mainTerm X q c := main_nonneg hx0 hq c
  linarith

lemma prime_mesh_single {X y : ℝ} (hx : 0 < X) (hy : 0 ≤ y) (hyX : y ≤ X) {N q : ℕ}
    (hn : 1 ≤ N) (hq : 1 ≤ q) (c : ℕ) : primeErr y q c ≤
    2 * (∑ i ∈ range (N + 1), primeErr (node X N i) q c) + total X q c / N := by
  obtain ⟨i, hi, j, hj, hl, hu, hd⟩ := node_cover hx hy hyX hn
  have h (k : ℕ) (hk : k ∈ range (N + 1)) :
      primeErr (node X N k) q c ≤ ∑ r ∈ range (N + 1), primeErr (node X N r) q c :=
    single_le_sum (f := fun r => primeErr (node X N r) q c) (fun _ _ => abs_nonneg _) hk
  have hni : 0 ≤ node X N i := by unfold node; positivity
  have hij : node X N i ≤ node X N j := hl.trans hu
  have hdiff : primeMain (node X N j) q c - primeMain (node X N i) q c ≤ total X q c / N := by
    unfold primeMain
    rw [← mul_sub]
    have hsub : primeIntegral (node X N j) - primeIntegral (node X N i) ≤
        Real.pi / 2 * (node X N j - node X N i) := by
      refine (primeIntegral_sub_le hni hij).trans_eq ?_
      rw [area_eq, area_eq]; ring
    have hsub' : primeIntegral (node X N j) - primeIntegral (node X N i) ≤
        Real.pi / 2 * (X / N) :=
      hsub.trans (mul_le_mul_of_nonneg_left hd (by positivity))
    refine (mul_le_mul_of_nonneg_left hsub' (density_nonneg hq c)).trans ?_
    rw [total, mainTerm_eq]
    have h1 : density q c * (Real.pi / 2 * (X / N)) = density q c * (Real.pi / 2) * X / N := by ring
    rw [h1]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (mass_nonneg _ _ _)) (by positivity)
  have hsum : 0 ≤ ∑ r ∈ range (N + 1), primeErr (node X N r) q c := sum_nonneg fun _ _ => abs_nonneg _
  have hlow := (abs_le.mp (h i hi)).1
  have hhigh := (abs_le.mp (h j hj)).2
  rw [primeErr, abs_le]
  constructor
  · linarith only [hlow, hdiff, hsum, primeMass_mono q c hl, primeMain_mono hq c hu]
  · linarith only [hhigh, hdiff, hsum, primeMass_mono q c hu, primeMain_mono hq c hl]

lemma prime_mesh_sum {X θ : ℝ} (hx : 0 < X) {N : ℕ} (hn : 1 ≤ N)
    (c : ℕ → ℕ) (y : ℕ → ℝ) (hy : ∀ q ∈ moduli X θ, 0 ≤ y q ∧ y q ≤ X) :
    ∑ q ∈ moduli X θ, primeErr (y q) q (c q) ≤
      2 * (∑ i ∈ range (N + 1), ∑ q ∈ moduli X θ, primeErr (node X N i) q (c q)) +
      (∑ q ∈ moduli X θ, total X q (c q)) / N := by
  rw [sum_comm (s := range (N + 1)), mul_sum, sum_div, ← sum_add_distrib]
  exact sum_le_sum fun q hq => prime_mesh_single hx (hy q hq).1 (hy q hq).2 hn (mem_Icc.mp hq).1 (c q)

theorem prime_endpoint_transfer {θ η ξ : ℝ} (hη : 0 < η) (hξ : 0 ≤ ξ) (hθ : θ ≤ η * ξ)
    (h : PrimeEndpoint ξ) (j : ℕ) : ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, X ^ η ≤ Y → Y ≤ X →
      ∀ c : ℕ → ℕ, ∑ q ∈ moduli X θ, primeErr Y q (c q) ≤ X / Real.log X ^ j := by
  obtain ⟨T, ht⟩ := eventually_atTop.mp (h (j + 1))
  filter_upwards [eventually_gt_atTop 1, log_large 1, log_large ((η ^ (j + 1))⁻¹),
    (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop T)] with X hx hl hl' hT
  intro Y hy hyX c
  have hx' : 0 < X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  have hxy : X ^ θ ≤ Y ^ ξ := by
    refine (Real.rpow_le_rpow_of_exponent_le hx.le hθ).trans ?_
    rw [Real.rpow_mul hx'.le]
    exact Real.rpow_le_rpow (by positivity) hy hξ
  have hs : moduli X θ ⊆ moduli Y ξ := Icc_subset_Icc le_rfl (Nat.floor_mono hxy)
  have hlog : η * Real.log X ≤ Real.log Y := by
    rw [← Real.log_rpow hx']
    exact Real.log_le_log (by positivity) hy
  have hpow : Real.log X ^ j ≤ Real.log Y ^ (j + 1) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hlog (j + 1))
    rw [mul_pow, pow_succ (Real.log X), mul_left_comm]
    exact le_mul_of_one_le_right (by positivity) ((inv_le_iff_one_le_mul₀' (by positivity)).mp hl')
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans ?_
  refine (ht Y (hT.trans hy) c).trans ?_
  exact (div_le_div_of_nonneg_right hyX ((pow_pos hl0 j).le.trans hpow)).trans
    (div_le_div_of_nonneg_left hx'.le (pow_pos hl0 _) hpow)

theorem prime_varying_of_endpoint {θ η ξ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hη : 0 < η)
    (hη' : η < 1) (hξ : 0 ≤ ξ) (hle : θ ≤ η * ξ) (h : PrimeEndpoint ξ) : PrimeVarying θ := by
  obtain ⟨k, hk⟩ := total_moment
  intro j
  let m := k + j + 1
  filter_upwards [eventually_gt_atTop 1, log_large 7, hk, power_saving hη' 3 m 0,
    prime_endpoint_transfer hη hξ hle h (m + j + 1)] with X hx hl htot hpow he
  intro c y hy
  let N := ⌊Real.log X ^ m⌋₊ + 1
  have hx' : 0 < X := by linarith
  have hl' : 0 < Real.log X := by linarith
  have hn : 1 ≤ N := Nat.succ_pos _
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : Real.log X ^ m ≤ (N : ℝ) := by
    unfold N; push_cast; exact (Nat.lt_floor_add_one _).le
  have hn2 : (N : ℝ) + 1 ≤ 3 * Real.log X ^ m := by
    unfold N; push_cast
    linarith [Nat.floor_le (pow_pos hl' m).le, one_le_pow₀ (show 1 ≤ Real.log X by linarith) (n := m)]
  have hr : X ^ η ≤ X / N := by
    rw [pow_zero, div_one] at hpow
    rw [le_div_iff₀ hn', mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith : (N : ℝ) ≤ 3 * Real.log X ^ m)
      (by positivity)) hpow
  obtain ⟨hq, hqx⟩ := modulus_range hx.le hθ hθ'
  have ht := htot _ hq hqx c
  refine (prime_mesh_sum hx' hn c y hy).trans (le_trans ?_ (mesh_algebra hx' hl k j m rfl hn1 hn2))
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (div_le_div_of_nonneg_right ht hn'.le)
  refine le_trans (b := ∑ _i ∈ range (N + 1), X / Real.log X ^ (m + j + 1)) ?_
    (le_of_eq (by rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]))
  refine sum_le_sum fun i hi => ?_
  rcases node_range hx' hn hi with hz | ⟨hlow, hupp⟩
  · simp only [hz, primeErr_zero, sum_const_zero]; positivity
  · exact he _ (hr.trans hlow) hupp c

theorem prime_weighted_of_varying {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (h : PrimeVarying θ)
    (J C : ℝ) : PrimeWeighted θ J C := by
  let j := ⌈J⌉₊
  obtain ⟨k, hk⟩ := moments (C + C)
  let m := k + j
  have hev : ∀ᶠ X : ℝ in atTop, ∀ (c : ℕ → ℕ) (y : ℕ → ℝ),
      (∀ q ∈ moduli X θ, 0 ≤ y q ∧ y q ≤ X) →
      ∑ q ∈ moduli X θ, tau q ^ C * primeErr (y q) q (c q) ≤ 3 * X / Real.log X ^ J := by
    filter_upwards [eventually_gt_atTop 1, log_large 1, hk, h (m + j)] with X hx hl ht he
    intro c y hy
    obtain ⟨hq, hqX⟩ := modulus_range hx.le hθ hθ'
    have htotal := ht _ hq hqX c
    have hlog : 0 < Real.log X := by linarith
    have hx' : 0 < X := by linarith
    calc
      _ ≤ Real.log X ^ m * (∑ q ∈ moduli X θ, primeErr (y q) q (c q)) +
          (2 * ∑ q ∈ moduli X θ, tau q ^ (C + C) * total X q (c q)) / Real.log X ^ m := by
        rw [mul_sum, mul_sum, sum_div, ← sum_add_distrib]
        refine sum_le_sum fun q hq => ?_
        have hq' := (mem_Icc.mp hq).1
        have hτ := lt_of_lt_of_le zero_lt_one (one_le_tau hq')
        rw [Real.rpow_add hτ, ← sq]
        have hsw := split_weight (by positivity : 0 ≤ tau q ^ C) (abs_nonneg _)
          (primeErr_le_two_total hq' (c q) (hy q hq).1 (hy q hq).2) (by positivity : 0 < Real.log X ^ m)
        unfold primeErr
        exact hsw.trans_eq (by ring)
      _ ≤ Real.log X ^ m * (X / Real.log X ^ (m + j)) + 2 * (X * Real.log X ^ k) / Real.log X ^ m := by
        exact add_le_add (mul_le_mul_of_nonneg_left (he c y hy) (by positivity))
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htotal (by norm_num)) (by positivity))
      _ = 3 * X / Real.log X ^ j := by
        rw [pow_add (Real.log X) m j, pow_add (Real.log X) k j]
        field_simp
        ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil J)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  exact ⟨3, X₀, by norm_num, hX₀⟩

theorem prime_weighted {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (J C : ℝ) :
    PrimeWeighted θ J C := by
  let ξ := (θ + 1 / 8) / 2
  have hξ : 0 < ξ := by unfold ξ; linarith
  have hξ' : ξ < 1 / 8 := by unfold ξ; linarith
  have hη : 0 < 8 * ξ := by positivity
  have hle : θ ≤ 8 * ξ * ξ := by unfold ξ; nlinarith [sq_nonneg (8 * θ - 1)]
  exact prime_weighted_of_varying hθ (by linarith)
    (prime_varying_of_endpoint hθ (by linarith) hη (by linarith) hξ.le hle
      (prime_endpoint hξ.le hξ')) J C

end
end Conjectures.Goldbach.Ogp12FiPrimes_aux

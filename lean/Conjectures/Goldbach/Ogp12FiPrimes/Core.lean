import Conjectures.Goldbach.Ogp12FiWeighted.Core
import Conjectures.Goldbach.Ogp12FiWeighted.Moments
import Conjectures.Goldbach.Ogp12FiWeighted.Boundary
import Conjectures.Goldbach.Ogp12FiWeighted.Endpoint

namespace Conjectures.Goldbach.Ogp12FiPrimes_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter ArithmeticFunction MeasureTheory
noncomputable section

def primeMass (y : ℝ) (q c : ℕ) : ℝ :=
  ((((pairs y q c).filter (fun z => Nat.Prime z.1 ∧ Nat.Prime (form z.1 z.2.natAbs))).image
    (fun z => form z.1 z.2.natAbs)).card : ℝ)

def primeIntegral (y : ℝ) : ℝ :=
  (∫ u in Set.Ici (2 : ℝ), ∫ v : ℝ,
    let w := ((1 : ℕ) : ℝ) * u ^ 2 + ((1 : ℕ) : ℝ) * v ^ 2
    if 3 ≤ w ∧ w ≤ y then 1 / (Real.log u * Real.log w) else 0) / 2

def primeMain (y : ℝ) (q c : ℕ) : ℝ := density q c * primeIntegral y

def primeErr (y : ℝ) (q c : ℕ) : ℝ := |primeMass y q c - primeMain y q c|

def pairCount (y : ℝ) (q c : ℕ) : ℝ :=
  (((pairs y q c).filter (fun z => z.1.Prime ∧ (normSq z).Prime)).card : ℝ)

def unweightedWeight (z : ℕ × ℤ) : ℝ :=
  if z.1.Prime then vonMangoldt (normSq z) else 0

def unweightedMass (y : ℝ) (q c : ℕ) : ℝ := ∑ z ∈ pairs y q c, unweightedWeight z

def deweightedWeight (z : ℕ × ℤ) : ℝ :=
  if z.1.Prime then vonMangoldt (normSq z) / Real.log (normSq z) else 0

def deweightedMass (y : ℝ) (q c : ℕ) : ℝ := ∑ z ∈ pairs y q c, deweightedWeight z

def unweightedIntegral (y : ℝ) : ℝ :=
  ∫ u in Set.Ici (2 : ℝ), ∫ v : ℝ,
    if u ^ 2 + v ^ 2 ≤ y then 1 / Real.log u else 0

def unweightedMain (y : ℝ) (q c : ℕ) : ℝ := density q c * unweightedIntegral y

def unweightedErr (y : ℝ) (q c : ℕ) : ℝ := |unweightedMass y q c - unweightedMain y q c|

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

lemma primeMass_nonneg (y : ℝ) (q c : ℕ) : 0 ≤ primeMass y q c := Nat.cast_nonneg _

lemma pairs_mono {s t : ℝ} (hst : s ≤ t) (q c : ℕ) : pairs s q c ⊆ pairs t q c := by
  intro z hz
  obtain ⟨hu, hn, hc⟩ := mem_pairs.mp hz
  exact mem_pairs.mpr ⟨hu, hn.trans (Nat.floor_mono hst), hc⟩

theorem primeMass_mono (q c : ℕ) : Monotone (fun y => primeMass y q c) := by
  intro s t hst
  unfold primeMass
  exact Nat.cast_le.mpr (card_le_card (image_subset_image (filter_subset_filter _ (pairs_mono hst q c))))

lemma primeMass_zero (q c : ℕ) : primeMass 0 q c = 0 := by
  have h : pairs 0 q c = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    simpa using norm_mem hz
  simp [primeMass, h]

lemma primeMass_le_pairCount (y : ℝ) (q c : ℕ) : primeMass y q c ≤ pairCount y q c := by
  unfold primeMass pairCount
  exact Nat.cast_le.mpr card_image_le

lemma unweightedWeight_nonneg (z : ℕ × ℤ) : 0 ≤ unweightedWeight z := by
  unfold unweightedWeight
  split
  · exact vonMangoldt_nonneg
  · exact le_rfl

lemma unweightedWeight_le_two_weight (z : ℕ × ℤ) : unweightedWeight z ≤ 2 * weight z := by
  unfold unweightedWeight weight
  split
  next hp =>
    rw [vonMangoldt_apply_prime hp]
    have hl : (1 / 2 : ℝ) ≤ Real.log z.1 :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) (Nat.cast_le.mpr hp.two_le))
    nlinarith [vonMangoldt_nonneg (n := normSq z)]
  next => exact mul_nonneg (by norm_num) (weight_nonneg z)

lemma unweightedMass_nonneg (y : ℝ) (q c : ℕ) : 0 ≤ unweightedMass y q c :=
  sum_nonneg fun z _ => unweightedWeight_nonneg z

lemma unweightedMass_mono (q c : ℕ) : Monotone (fun y => unweightedMass y q c) := by
  intro s t hst
  exact sum_le_sum_of_subset_of_nonneg (pairs_mono hst q c) (fun z _ _ => unweightedWeight_nonneg z)

lemma unweightedMass_le_two_mass (y : ℝ) (q c : ℕ) : unweightedMass y q c ≤ 2 * mass y q c := by
  rw [unweightedMass, mass, mul_sum]
  exact sum_le_sum fun z _ => unweightedWeight_le_two_weight z

lemma pairCount_le_two_mass (y : ℝ) (q c : ℕ) : pairCount y q c ≤ 2 * mass y q c := by
  rw [pairCount, show (((pairs y q c).filter (fun z => z.1.Prime ∧ (normSq z).Prime)).card : ℝ) =
      ∑ _z ∈ (pairs y q c).filter (fun z => z.1.Prime ∧ (normSq z).Prime), (1 : ℝ) by simp,
    mass, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun z => z.1.Prime ∧ (normSq z).Prime) (pairs y q c))
    (fun z _ _ => mul_nonneg (by norm_num) (weight_nonneg z)))
  refine sum_le_sum fun z hz => ?_
  obtain ⟨_, hp1, hp2⟩ := mem_filter.mp hz
  rw [weight, vonMangoldt_apply_prime hp1, vonMangoldt_apply_prime hp2]
  have hl1 : (1 / 2 : ℝ) ≤ Real.log z.1 :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (Nat.cast_le.mpr hp1.two_le))
  have hge4 : 4 ≤ normSq z := by
    rw [normSq_eq]; nlinarith [hp1.two_le]
  have hl2 : (1 : ℝ) ≤ Real.log (normSq z) :=
    one_le_log_four.trans (Real.log_le_log (by norm_num) (Nat.cast_le.mpr hge4))
  nlinarith

lemma primeMass_le_two_mass (y : ℝ) (q c : ℕ) : primeMass y q c ≤ 2 * mass y q c :=
  (primeMass_le_pairCount y q c).trans (pairCount_le_two_mass y q c)

lemma deweightedWeight_nonneg (z : ℕ × ℤ) : 0 ≤ deweightedWeight z := by
  unfold deweightedWeight
  split
  next hp =>
    have hge4 : 4 ≤ normSq z := by rw [normSq_eq]; nlinarith [hp.two_le]
    have hl : 0 ≤ Real.log (normSq z) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
    exact div_nonneg vonMangoldt_nonneg hl
  next => exact le_rfl

lemma deweightedWeight_eq_one_of_prime {z : ℕ × ℤ} (h1 : z.1.Prime) (h2 : (normSq z).Prime) :
    deweightedWeight z = 1 := by
  rw [deweightedWeight, ite_eq_left h1, vonMangoldt_apply_prime h2]
  have hge4 : 4 ≤ normSq z := by rw [normSq_eq]; nlinarith [h1.two_le]
  have hl : (1 : ℝ) ≤ Real.log (normSq z) :=
    one_le_log_four.trans (Real.log_le_log (by norm_num) (Nat.cast_le.mpr hge4))
  exact div_self (by linarith)

lemma deweightedWeight_le_four_weight (z : ℕ × ℤ) : deweightedWeight z ≤ 4 * weight z := by
  unfold deweightedWeight weight
  split
  next hp =>
    rw [vonMangoldt_apply_prime hp]
    have hge4 : 4 ≤ normSq z := by rw [normSq_eq]; nlinarith [hp.two_le]
    have hl1 : (1 / 2 : ℝ) ≤ Real.log z.1 :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) (Nat.cast_le.mpr hp.two_le))
    have hl2 : (1 : ℝ) ≤ Real.log (normSq z) :=
      one_le_log_four.trans (Real.log_le_log (by norm_num) (Nat.cast_le.mpr hge4))
    have hdiv : vonMangoldt (normSq z) / Real.log (normSq z) ≤ vonMangoldt (normSq z) :=
      div_le_self vonMangoldt_nonneg hl2
    nlinarith [vonMangoldt_nonneg (n := normSq z)]
  next => exact mul_nonneg (by norm_num) (weight_nonneg z)

theorem deweightedMass_sub_pairCount_le {X : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) (q c : ℕ) :
    |deweightedMass X q c - pairCount X q c| ≤ 64 * Real.log X ^ 3 * Real.sqrt X := by
  let S := (pairs X q c).filter (fun z => z.1.Prime ∧ (normSq z).Prime)
  have hs : S ⊆ pairs X q c := filter_subset _ _
  have hpair : pairCount X q c = ∑ z ∈ S, deweightedWeight z := by
    rw [pairCount, show (S.card : ℝ) = ∑ _z ∈ S, (1 : ℝ) by simp]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨_, h1, h2⟩ := mem_filter.mp hz
    exact (deweightedWeight_eq_one_of_prime h1 h2).symm
  rw [deweightedMass, hpair, ← sum_sdiff_eq_sub hs,
    abs_of_nonneg (sum_nonneg fun z _ => deweightedWeight_nonneg z)]
  let R := (pairs X q c \ S).filter (fun z => deweightedWeight z ≠ 0)
  have hsupp : ∑ z ∈ pairs X q c \ S, deweightedWeight z = ∑ z ∈ R, deweightedWeight z := by
    symm
    exact sum_subset (filter_subset _ _) fun z hz hne => by simpa [R, hz] using hne
  have hm : ∀ z ∈ R, normSq z ∈ powers ⌊X⌋₊ := by
    intro z hz
    obtain ⟨hz, hdw⟩ := mem_filter.mp hz
    obtain ⟨hp, hnot⟩ := mem_sdiff.mp hz
    have h1 : z.1.Prime := by
      by_contra h
      exact hdw (by simp [deweightedWeight, h])
    have hv : vonMangoldt (normSq z) ≠ 0 := by
      intro h
      exact hdw (by simp [deweightedWeight, h1, h])
    have h2 : ¬ (normSq z).Prime := fun h => hnot (mem_filter.mpr ⟨hp, h1, h⟩)
    exact mem_filter.mpr ⟨norm_mem hp, vonMangoldt_ne_zero_iff.mp hv, h2⟩
  rw [hsupp]
  calc
    _ ≤ ∑ z ∈ R, 4 * weight z := sum_le_sum fun z _ => deweightedWeight_le_four_weight z
    _ = 4 * ∑ z ∈ R, weight z := (mul_sum _ _ _).symm
    _ ≤ 4 * (((powers ⌊X⌋₊).card : ℝ) * (8 * Real.log X ^ 2)) :=
      mul_le_mul_of_nonneg_left (mass_on_norms (by linarith) (filter_subset _ _) hm) (by norm_num)
    _ ≤ 4 * ((Real.sqrt X * (2 * Real.log X)) * (8 * Real.log X ^ 2)) := by
      have hp := powers_le (N := ⌊X⌋₊) (Nat.le_floor (by push_cast; linarith))
        (Nat.floor_le (by linarith : 0 ≤ X)) le_rfl
      gcongr
    _ = _ := by ring

end
end Conjectures.Goldbach.Ogp12FiPrimes_aux

import Conjectures.Erdos.Oai14Neighbors

/-
SPDX-License-Identifier: Apache-2.0
Parameters, local weights, defect bounds, height split, and regularity
for coprime progressions N > D > 0 at bStar = 1 + sqrt(5/8).
Reuses the verified constants and spectral band qBandStar from Oai14Neighbors.
-/

namespace Oai14Gap
open Real BealWork.Triples Oai14Neighbors
open scoped BigOperators
noncomputable section

def rValQ (p N D : ℕ) : ℕ := (N ^ 2 - D ^ 2).factorization p
def dVal (p D : ℕ) : ℕ := D.factorization p

def primesForQ (N D : ℕ) : Finset ℕ :=
  N.primeFactors ∪ (N ^ 2 - D ^ 2).primeFactors ∪ D.primeFactors ∪ {2, 3}

lemma primesForQ_prime {N D p : ℕ} (hp : p ∈ primesForQ N D) : Nat.Prime p := by
  simp only [primesForQ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with (((h | h) | h) | rfl | rfl)
  · exact Nat.prime_of_mem_primeFactors h
  · exact Nat.prime_of_mem_primeFactors h
  · exact Nat.prime_of_mem_primeFactors h
  · exact Nat.prime_two
  · exact Nat.prime_three

lemma primesForQ_N {N D p : ℕ} (hp : p ∈ N.primeFactors) : p ∈ primesForQ N D := by
  simp [primesForQ, hp]

lemma primesForQ_diff {N D p : ℕ} (hp : p ∈ (N ^ 2 - D ^ 2).primeFactors) : p ∈ primesForQ N D := by
  simp [primesForQ, hp]

lemma primesForQ_D {N D p : ℕ} (hp : p ∈ D.primeFactors) : p ∈ primesForQ N D := by
  simp [primesForQ, hp]

lemma primesForQ_two (N D : ℕ) : 2 ∈ primesForQ N D := by simp [primesForQ]
lemma primesForQ_three (N D : ℕ) : 3 ∈ primesForQ N D := by simp [primesForQ]

lemma primesFor_subset_primesForQ (N D : ℕ) :
    N.primeFactors ⊆ primesForQ N D := fun _ h => primesForQ_N h

lemma slope_irrel {p m r1 r2 : ℕ} (hm : 2 ≤ m) :
    BealWork.Triples.slope p m r1 = BealWork.Triples.slope p m r2 := by
  simp only [BealWork.Triples.slope, ite_eq_left hm]

lemma mass_irrel (p m r1 r2 : ℕ) : mass p m r1 = mass p m r2 := by
  unfold mass
  by_cases hm : 2 ≤ m
  · rw [ite_eq_left hm, ite_eq_left hm, slope_irrel hm]
  · rw [ite_eq_right hm, ite_eq_right hm]

def defectQ (p m r δ : ℕ) : ℝ :=
  if δ = 0 then defectStar p m r
  else if p = 2 then (if δ = 1 then 1 else max (1 - ((δ : ℝ) - 1) / 6) 0)
  else if p = 3 then max (3 / 2 - (δ : ℝ) / 6) 0
  else max (1 - (δ : ℝ) / 6) 0

lemma defectQ_nonneg (p m r δ : ℕ) : 0 ≤ defectQ p m r δ := by
  unfold defectQ
  split_ifs
  · exact defectStar_nonneg p m r
  · norm_num
  · exact le_max_right _ _
  · exact le_max_right _ _
  · exact le_max_right _ _

lemma defectQ_zero_right (p m r : ℕ) : defectQ p m r 0 = defectStar p m r := by
  simp [defectQ]

def slopeQ (p m r δ : ℕ) : ℝ :=
  if 2 ≤ m then BealWork.Triples.slope p m r else -defectQ p m r δ

lemma slopeQ_eq_slope {p m r δ : ℕ} (hm : 2 ≤ m) :
    slopeQ p m r δ = BealWork.Triples.slope p m r := by
  simp [slopeQ, hm]

lemma slopeQ_inactive {p m r δ : ℕ} (hm : ¬ 2 ≤ m) :
    slopeQ p m r δ = -defectQ p m r δ := by
  simp [slopeQ, hm]

lemma slopeQ_upper (p m r δ : ℕ) : slopeQ p m r δ ≤ proximity p m := by
  unfold slopeQ
  split_ifs with hm
  · exact slope_upper p m r
  · rw [proximity, ite_eq_right hm]
    linarith [defectQ_nonneg p m r δ]

def creditQ (p m r δ : ℕ) : ℝ :=
  if 2 ≤ m then activeStar p m else -RStar * defectQ p m r δ

def localValueQ (p m r δ : ℕ) : ℝ :=
  envelopeStar (proximity p m * log p) (slopeQ p m r δ * log p) (mass p m r * log p) -
    mass p m r * log p * log 2

lemma localValueQ_lower (p m r δ : ℕ) (hp : Nat.Prime p) :
    creditQ p m r δ * log p ≤ localValueQ p m r δ := by
  have hl : 0 ≤ log p := log_natCast_nonneg p
  by_cases hm : 2 ≤ m
  · have h1 : creditQ p m r δ = creditStar p m r := by simp [creditQ, creditStar, hm]
    have h2 : localValueQ p m r δ = localValueStar p m r := by
      simp only [localValueQ, localValueStar, slopeQ_eq_slope hm, slopeStar_eq_slope hm]
    rw [h1, h2]
    exact localValueStar_lower p m r hp
  · unfold localValueQ creditQ
    rw [ite_eq_right hm, slopeQ_inactive hm, proximity, ite_eq_right hm, mass, ite_eq_right hm]
    simp only [zero_mul, sub_zero]
    rw [envelopeStar_inactive (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (defectQ_nonneg p m r δ)) hl)]
    linarith

def localTotalQ (N D : ℕ) : ℝ :=
  ∑ p ∈ primesForQ N D, localValueQ p (N.factorization p) (rValQ p N D) (dVal p D)

def totalQ (N D : ℕ) : ℝ :=
  ∑ p ∈ primesForQ N D, creditQ p (N.factorization p) (rValQ p N D) (dVal p D) * log p

theorem totalQ_le (N D : ℕ) : totalQ N D ≤ localTotalQ N D :=
  Finset.sum_le_sum fun p hp => localValueQ_lower p _ _ _ (primesForQ_prime hp)

def allowanceQ (p m r δ : ℕ) : ℝ :=
  (if m = 1 then YStar else 0) +
  (if r = 1 then RStar / 2 else 0) +
  (5 * RStar / 6) * (δ : ℝ) +
  (if p = 3 then RStar / 2 else 0) +
  (if p = 2 then (if δ = 0 then lamTwoStar m else RStar / 6) else 0)

lemma active_lower_Q {p m r δ : ℕ} (hm : 2 ≤ m) (hd0 : δ = 0) :
    (m : ℝ) * YStar - allowanceQ p m r δ ≤ creditQ p m r δ := by
  have h1 := active_lower_star (p := p) (r := r) hm
  unfold allowanceQ creditQ
  rw [ite_eq_left hm, hd0, Nat.cast_zero, mul_zero, add_zero, ite_eq_left rfl]
  unfold allowanceStar creditStar at h1
  rw [ite_eq_left hm] at h1
  linarith only [h1]

lemma inactive_lower_Q {p m r δ : ℕ} (hm : m < 2)
    (hcop : δ = 0 ∨ m = 0)
    (h3 : p = 3 → m = 0 → δ = 0 → 1 ≤ r) :
    (m : ℝ) * YStar - allowanceQ p m r δ ≤ creditQ p m r δ := by
  by_cases hd0 : δ = 0
  · have h1 := inactive_lower_star (p := p) (m := m) (r := r) hm (fun hp3 hm0 => h3 hp3 hm0 hd0)
    unfold allowanceQ creditQ
    rw [hd0, ite_eq_right (by omega : ¬ 2 ≤ m), defectQ_zero_right, Nat.cast_zero,
      mul_zero, add_zero, ite_eq_left rfl]
    unfold allowanceStar creditStar at h1
    rw [ite_eq_right (by omega : ¬ 2 ≤ m)] at h1
    linarith only [h1]
  · have hm0 : m = 0 := hcop.resolve_left hd0
    subst hm0
    have hd1 : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast (show 1 ≤ δ by omega)
    have hR := RStar_pos
    unfold allowanceQ creditQ defectQ
    rw [ite_eq_right (by decide : ¬ 2 ≤ 0), ite_eq_right hd0, ite_eq_right hd0, Nat.cast_zero,
      zero_mul, ite_eq_right (by decide : (0 : ℕ) ≠ 1), zero_add]
    have hr_nn : (0 : ℝ) ≤ if r = 1 then RStar / 2 else 0 := by split_ifs <;> linarith
    by_cases hp2 : p = 2
    · rw [ite_eq_left hp2, ite_eq_left hp2, ite_eq_right (by omega : p ≠ 3)]
      by_cases hd_eq1 : δ = 1
      · rw [ite_eq_left hd_eq1, hd_eq1, Nat.cast_one]
        linarith
      · rw [ite_eq_right hd_eq1]
        have hd2 : (2 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast (show 2 ≤ δ by omega)
        have hmax : max (1 - ((δ : ℝ) - 1) / 6) 0 ≤ 5 * (δ : ℝ) / 6 + 1 / 6 := by
          apply max_le <;> linarith
        nlinarith
    · rw [ite_eq_right hp2, ite_eq_right hp2]
      by_cases hp3 : p = 3
      · rw [ite_eq_left hp3, ite_eq_left hp3]
        have hmax : max (3 / 2 - (δ : ℝ) / 6) 0 ≤ 5 * (δ : ℝ) / 6 + 1 / 2 := by
          apply max_le <;> linarith
        nlinarith
      · rw [ite_eq_right hp3, ite_eq_right hp3]
        have hmax : max (1 - (δ : ℝ) / 6) 0 ≤ 5 * (δ : ℝ) / 6 := by
          apply max_le <;> linarith
        nlinarith

private lemma log_nat_eq_sum_factors {k : ℕ} (hk : 0 < k) {S : Finset ℕ}
    (hS : k.primeFactors ⊆ S) :
    log (k : ℝ) = ∑ p ∈ S, (k.factorization p : ℝ) * log (p : ℝ) :=
  (sum_log hk hS).symm

private lemma log_simplePart_eq_sum {k : ℕ} {S : Finset ℕ}
    (hS : k.primeFactors ⊆ S) :
    log (simplePart k : ℝ) =
      ∑ p ∈ S, (if k.factorization p = 1 then (1 : ℝ) else 0) * log (p : ℝ) := by
  simpa using (sum_simple 1 hS).symm

lemma sum_allowanceQ {N D : ℕ} (hD : 0 < D) (hlt : D < N) :
    ∑ p ∈ primesForQ N D, allowanceQ p (N.factorization p) (rValQ p N D) (dVal p D) * log p =
      YStar * log (simplePart N) + RStar / 2 * log (simplePart (N ^ 2 - D ^ 2)) +
      (5 * RStar / 6) * log D + RStar / 2 * log 3 +
      (if 2 ∣ D then RStar / 6 else lamTwoStar (N.factorization 2)) * log 2 := by
  have hN0 : N ≠ 0 := by omega
  have hD0 : D ≠ 0 := by omega
  have hdiff0 : N ^ 2 - D ^ 2 ≠ 0 := by
    have : D ^ 2 < N ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
    omega
  have h1 : ∑ p ∈ primesForQ N D,
      (if N.factorization p = 1 then YStar else 0) * log p = YStar * log (simplePart N) := by
    rw [log_simplePart_eq_sum (fun _ h => primesForQ_N h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> ring
  have h2 : ∑ p ∈ primesForQ N D,
      (if rValQ p N D = 1 then RStar / 2 else 0) * log p =
      RStar / 2 * log (simplePart (N ^ 2 - D ^ 2)) := by
    rw [log_simplePart_eq_sum (fun _ h => primesForQ_diff h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold rValQ
    split_ifs <;> ring
  have h3 : ∑ p ∈ primesForQ N D,
      (5 * RStar / 6) * (dVal p D : ℝ) * log p = (5 * RStar / 6) * log D := by
    rw [log_nat_eq_sum_factors hD (fun _ h => primesForQ_D h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold dVal; ring
  have h4 : ∑ p ∈ primesForQ N D, (if p = 3 then RStar / 2 else 0) * log p = RStar / 2 * log 3 := by
    have : ∑ p ∈ primesForQ N D, (if p = 3 then RStar / 2 * log p else 0) = RStar / 2 * log 3 := by
      rw [Finset.sum_ite_eq' (primesForQ N D) 3 (fun p => RStar / 2 * log p),
        ite_eq_left (primesForQ_three N D)]
      norm_num
    rw [← this]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> ring
  have h5 : ∑ p ∈ primesForQ N D,
      (if p = 2 then (if dVal p D = 0 then lamTwoStar (N.factorization p) else RStar / 6) else 0) * log p =
      (if 2 ∣ D then RStar / 6 else lamTwoStar (N.factorization 2)) * log 2 := by
    have h2eq : (if dVal 2 D = 0 then lamTwoStar (N.factorization 2) else RStar / 6) =
        (if 2 ∣ D then RStar / 6 else lamTwoStar (N.factorization 2)) := by
      by_cases hd2 : 2 ∣ D
      · have hpos : 0 < dVal 2 D := Nat.prime_two.factorization_pos_of_dvd hD0 hd2
        rw [ite_eq_right (by omega : dVal 2 D ≠ 0), ite_eq_left hd2]
      · have h0 : dVal 2 D = 0 := Nat.factorization_eq_zero_of_not_dvd hd2
        rw [ite_eq_left h0, ite_eq_right hd2]
    have : ∑ p ∈ primesForQ N D,
        (if p = 2 then (if dVal p D = 0 then lamTwoStar (N.factorization p) else RStar / 6) * log p else 0) =
        (if dVal 2 D = 0 then lamTwoStar (N.factorization 2) else RStar / 6) * log 2 := by
      rw [Finset.sum_ite_eq' (primesForQ N D) 2, ite_eq_left (primesForQ_two N D)]
      norm_num
    rw [← h2eq, ← this]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> ring
  have hsplit : ∀ p ∈ primesForQ N D,
      allowanceQ p (N.factorization p) (rValQ p N D) (dVal p D) * log p =
      (if N.factorization p = 1 then YStar else 0) * log p +
      (if rValQ p N D = 1 then RStar / 2 else 0) * log p +
      (5 * RStar / 6) * (dVal p D : ℝ) * log p +
      (if p = 3 then RStar / 2 else 0) * log p +
      (if p = 2 then (if dVal p D = 0 then lamTwoStar (N.factorization p) else RStar / 6) else 0) * log p := by
    intro p _; unfold allowanceQ; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2, h3, h4, h5]

private lemma three_dvd_sq_sub_sq {N D : ℕ} (hN : ¬ 3 ∣ N) (hD : ¬ 3 ∣ D) (hlt : D < N) :
    3 ∣ N ^ 2 - D ^ 2 := by
  have h1 : N ^ 2 - D ^ 2 = (N - D) * (N + D) := by
    have : (N - D) * (N + D) + D ^ 2 = N ^ 2 := by
      zify [hlt.le]; ring
    omega
  rw [h1]
  have hNmod : N = 3 * (N / 3) + 1 ∨ N = 3 * (N / 3) + 2 := by omega
  have hDmod : D = 3 * (D / 3) + 1 ∨ D = 3 * (D / 3) + 2 := by omega
  rcases hNmod with h1 | h1 <;> rcases hDmod with h2 | h2
  · exact dvd_mul_of_dvd_left ⟨N / 3 - D / 3, by omega⟩ _
  · exact dvd_mul_of_dvd_right ⟨N / 3 + D / 3 + 1, by omega⟩ _
  · exact dvd_mul_of_dvd_right ⟨N / 3 + D / 3 + 1, by omega⟩ _
  · exact dvd_mul_of_dvd_left ⟨N / 3 - D / 3, by omega⟩ _

theorem totalQ_lower {N D : ℕ} (hD : 0 < D) (hlt : D < N) (hcop : Nat.Coprime N D) :
    YStar * log N - (YStar * log (simplePart N) + RStar / 2 * log (simplePart (N ^ 2 - D ^ 2)) +
      (5 * RStar / 6) * log D + RStar / 2 * log 3 +
      (if 2 ∣ D then RStar / 6 else lamTwoStar (N.factorization 2)) * log 2) ≤ totalQ N D := by
  have hN0 : N ≠ 0 := by omega
  have hD0 : D ≠ 0 := by omega
  have hdiff0 : N ^ 2 - D ^ 2 ≠ 0 := by
    have : D ^ 2 < N ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
    omega
  have hlogN : YStar * log N = ∑ p ∈ primesForQ N D, (N.factorization p : ℝ) * YStar * log p := by
    rw [log_nat_eq_sum_factors (show 0 < N by omega) (fun _ h => primesForQ_N h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hlogN, ← sum_allowanceQ hD hlt, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpr := primesForQ_prime hp
  have hlp : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hcop_p : dVal p D = 0 ∨ N.factorization p = 0 := by
    by_cases hd : p ∣ D
    · right
      have hnd : ¬ p ∣ N := fun hn => hpr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hn hd)
      exact Nat.factorization_eq_zero_of_not_dvd hnd
    · left
      exact Nat.factorization_eq_zero_of_not_dvd hd
  have hpt : (N.factorization p : ℝ) * YStar -
      allowanceQ p (N.factorization p) (rValQ p N D) (dVal p D) ≤
      creditQ p (N.factorization p) (rValQ p N D) (dVal p D) := by
    by_cases hm : 2 ≤ N.factorization p
    · have hd0 : dVal p D = 0 := hcop_p.resolve_right (by omega)
      exact active_lower_Q hm hd0
    · apply inactive_lower_Q (by omega) hcop_p
      intro hp3 hm0 hd0
      subst hp3
      have hndN : ¬ 3 ∣ N := by
        intro h; have := Nat.prime_three.factorization_pos_of_dvd hN0 h; omega
      have hndD : ¬ 3 ∣ D := by
        intro h; have := Nat.prime_three.factorization_pos_of_dvd hD0 h
        unfold dVal at hd0; omega
      exact Nat.prime_three.factorization_pos_of_dvd hdiff0 (three_dvd_sq_sub_sq hndN hndD hlt)
  have hmul := mul_le_mul_of_nonneg_right hpt hlp
  linarith

def splitHeightQ (N D : ℕ) : ℝ :=
  splitHeight ((N : ℝ) / (D : ℝ)) + log ((D / Nat.gcd 2 D : ℕ) : ℝ) / 12

def marginQ (N D : ℕ) : ℝ :=
  weightTotal N / 2 - sStar * (splitHeightQ N D + log 2 / 2)

def constQ (N D : ℕ) : ℝ :=
  if 2 ∣ D then 13.02 else if 2 ∣ N then 13.42 else 15.95

def DesiredQ (N D : ℕ) : Prop :=
  AStar * log N < constQ N D + YStar * log (simplePart N) +
    RStar / 2 * log (simplePart (N ^ 2 - D ^ 2)) + (5 * RStar / 6) * log D

def RegularQ (N D : ℕ) : Prop :=
  60 ≤ log ((N : ℝ) / (D : ℝ)) ∧ log (simplePart N) ≤ 0.25 * log N ∧ log D ≤ 0.1 * log N

theorem regularQ_of_failure {N D : ℕ} (hD : 0 < D) (hlt : D < N) (h : ¬ DesiredQ N D) :
    RegularQ N D := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hc : (13.02 : ℝ) ≤ constQ N D := by unfold constQ; split_ifs <;> norm_num
  have hge : 13.02 + YStar * log (simplePart N) + (5 * RStar / 6) * log D ≤ AStar * log N := by
    unfold DesiredQ at h
    have hp := mul_nonneg (half_pos RStar_pos).le (log_natCast_nonneg (simplePart (N ^ 2 - D ^ 2)))
    linarith only [h, hp, hc]
  have hln := log_natCast_nonneg N
  have hls := log_natCast_nonneg (simplePart N)
  have hld := log_natCast_nonneg D
  have hu : 13.02 + 0.88303 * log (simplePart N) + 3.5136 * log D ≤ 0.18031 * log N := by
    nlinarith [hge, AStar_bounds.2, YStar_bounds.1, RStar_bounds.1]
  have hlogN : 72 ≤ log N := by linarith
  have hlogD : log D ≤ 0.1 * log N := by linarith
  have hlogP : log (simplePart N) ≤ 0.25 * log N := by linarith
  have hdiv : log ((N : ℝ) / (D : ℝ)) = log N - log D := Real.log_div hNpos.ne' hDpos.ne'
  refine ⟨?_, hlogP, hlogD⟩
  rw [hdiv]
  linarith

lemma splitHeightQ_bound {N D : ℕ} (hD : 0 < D) (hlt : D < N)
    (hx : 60 ≤ log ((N : ℝ) / (D : ℝ))) :
    2 * splitHeightQ N D ≤ (log N + log 2 - log (Nat.gcd 2 D : ℝ)) / 6 + 0.00009 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hgpos : (0 : ℝ) < Nat.gcd 2 D := by exact_mod_cast Nat.gcd_pos_of_pos_left D (by decide)
  have hsh := split_height_bound (div_pos hNpos hDpos) (by linarith : 27.4 ≤ log ((N : ℝ) / (D : ℝ)))
  have hdiv : log ((N : ℝ) / (D : ℝ)) = log N - log D := Real.log_div hNpos.ne' hDpos.ne'
  have hgdvd : Nat.gcd 2 D ∣ D := Nat.gcd_dvd_right 2 D
  have hq : ((D / Nat.gcd 2 D : ℕ) : ℝ) = (D : ℝ) / (Nat.gcd 2 D : ℝ) := by
    rw [Nat.cast_div hgdvd hgpos.ne']
  have hlogq : log ((D / Nat.gcd 2 D : ℕ) : ℝ) = log D - log (Nat.gcd 2 D : ℝ) := by
    rw [hq, Real.log_div hDpos.ne' hgpos.ne']
  unfold splitHeightQ
  rw [hlogq]
  rw [hdiv] at hsh
  linarith

lemma constant_rounding_Q {N D : ℕ} (hD : 0 < D) (hlt : D < N) :
    RStar * ((log 2 - log (Nat.gcd 2 D : ℝ)) / 6 + 0.00009 + log 72 + log qStar + 4 * (-1.001)) +
      RStar / 2 * log 3 +
      (if 2 ∣ D then RStar / 6 else lamTwoStar (N.factorization 2)) * log 2 <
      constQ N D := by
  unfold constQ
  by_cases hd2 : 2 ∣ D
  · rw [ite_eq_left hd2, ite_eq_left hd2]
    have hg : Nat.gcd 2 D = 2 := Nat.gcd_eq_left hd2
    rw [hg, Nat.cast_ofNat]
    have hbc := bandConstantStar_lt
    linarith
  · rw [ite_eq_right hd2, ite_eq_right hd2]
    have hcop : Nat.Coprime 2 D := Nat.prime_two.coprime_iff_not_dvd.mpr hd2
    have hg : Nat.gcd 2 D = 1 := hcop.gcd_eq_one
    rw [hg, Nat.cast_one, Real.log_one, sub_zero]
    exact constant_rounding_star (show N ≠ 0 by omega)

lemma marginQ_gt {N D : ℕ} (hD : 0 < D) (hlt : D < N) (hr : RegularQ N D) :
    RStar / 2 < marginQ N D := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hlogN : 60 ≤ log N := by
    have := Real.log_div hNpos.ne' hDpos.ne'
    have := log_natCast_nonneg D
    linarith [hr.1]
  have hregN : Regular N := ⟨by linarith, by linarith [hr.2.1, log_natCast_nonneg N]⟩
  have hsh := splitHeightQ_bound hD hlt hr.1
  have hgcd_ge : (1 : ℝ) ≤ (Nat.gcd 2 D : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_left D (by decide)
  have hgcd_nn : 0 ≤ log (Nat.gcd 2 D : ℝ) := Real.log_nonneg hgcd_ge
  have hsp : splitHeightQ N D ≤ (log N + log 2) / 12 + 0.000045 := by linarith
  have hw : proximityTotal N ≤ weightTotal N := proximityTotal_le N
  have hprox : log N - log (simplePart N) - log 6 ≤ proximityTotal N :=
    proximityTotal_lower (show 0 < N by omega)
  have hs_le : sStar < 1.155 := by
    have : sStar ^ 2 = 4 / 3 := by
      unfold sStar
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hs_pos : 0 < sStar := sStar_pos
    nlinarith
  have hlog6_lt : log 6 < 1.8 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9, log_three_lt_d9]
  unfold marginQ
  have hwt_lo : 0.75 * log N - 1.8 ≤ weightTotal N := by linarith [hr.2.1]
  have hs_pos : 0 < sStar := sStar_pos
  have hsp_nn : 0 ≤ splitHeightQ N D + log 2 / 2 := by
    unfold splitHeightQ
    have hx1 : (1 : ℝ) < (N : ℝ) / (D : ℝ) := (one_lt_div hDpos).mpr (by exact_mod_cast hlt)
    have hq_ge : (1 : ℝ) ≤ ((D / Nat.gcd 2 D : ℕ) : ℝ) := by
      have : 0 < D / Nat.gcd 2 D :=
        Nat.div_pos (Nat.le_of_dvd hD (Nat.gcd_dvd_right 2 D)) (Nat.gcd_pos_of_pos_left D (by decide))
      exact_mod_cast this
    have hlogq_nn : 0 ≤ log ((D / Nat.gcd 2 D : ℕ) : ℝ) := Real.log_nonneg hq_ge
    have hsh_nn : 0 ≤ splitHeight ((N : ℝ) / (D : ℝ)) := by
      unfold splitHeight rawHeight
      have hmaj : 1 ≤ major ((N : ℝ) / (D : ℝ)) := by
        unfold major; linarith [Real.sqrt_nonneg (((N : ℝ) / (D : ℝ)) ^ 2 - 1)]
      have h1 := Real.log_nonneg hmaj
      have h2 : 0 ≤ log (1 + exp (-4 * (log (major ((N : ℝ) / (D : ℝ))) / 12))) :=
        Real.log_nonneg (by linarith [Real.exp_pos (-4 * (log (major ((N : ℝ) / (D : ℝ))) / 12))])
      linarith
    linarith [log_two_gt_d9]
  nlinarith [RStar_bounds.2, log_two_lt_d9]

lemma off_diagonal_Q {N D : ℕ} (hD : 0 < D) (hlt : D < N) (hr : RegularQ N D)
    {ε : ℝ} (he : ε = 2 / modulus ((N : ℝ) / (D : ℝ))) :
    2 * ε * weightTotal N ≤ 1.58 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hN_pos : 0 < N := by omega
  have hwt_le : weightTotal N ≤ sStar * log N := weightTotal_le hN_pos
  have hwt_nn : 0 ≤ weightTotal N := weightTotal_nonneg N
  let t : ℝ := log ((N : ℝ) / (D : ℝ)) / 6
  have ht : 10 ≤ t := by unfold t; linarith [hr.1]
  have hdiv : log ((N : ℝ) / (D : ℝ)) = log N - log D := Real.log_div hNpos.ne' hDpos.ne'
  have hlogN_le : log N ≤ (20 / 3 : ℝ) * t := by
    unfold t; linarith [hr.2.2, hdiv]
  have hmod_ge : exp t ≤ modulus ((N : ℝ) / (D : ℝ)) := by
    unfold modulus rawHeight
    apply Real.exp_le_exp.mpr
    have hx : (N : ℝ) / (D : ℝ) ≤ major ((N : ℝ) / (D : ℝ)) := by
      unfold major; linarith [Real.sqrt_nonneg (((N : ℝ) / (D : ℝ)) ^ 2 - 1)]
    have hlog := Real.log_le_log (div_pos hNpos hDpos) hx
    unfold t
    linarith
  have hexp_ge : t ^ 4 / 24 ≤ exp t := by
    have h4 := Real.sum_le_exp_of_nonneg (show 0 ≤ t by linarith) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h4
    norm_num at h4
    have ht2 : 0 ≤ t ^ 2 := by positivity
    have ht3 : 0 ≤ t ^ 3 := by positivity
    nlinarith
  have hmod_pos : 0 < modulus ((N : ℝ) / (D : ℝ)) := Real.exp_pos _
  have hε_le : ε ≤ 48 / t ^ 4 := by
    rw [he, div_le_div_iff₀ hmod_pos (by positivity)]
    nlinarith
  have hs_le : sStar < 1.155 := by
    have : sStar ^ 2 = 4 / 3 := by
      unfold sStar; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have := sStar_pos
    nlinarith
  have h1 : 2 * ε * weightTotal N ≤ 2 * (48 / t ^ 4) * (1.155 * ((20 / 3 : ℝ) * t)) := by
    have h2 : weightTotal N ≤ 1.155 * ((20 / 3 : ℝ) * t) := by
      have := log_natCast_nonneg N
      nlinarith
    have h3 : 2 * ε * weightTotal N ≤ 2 * (48 / t ^ 4) * weightTotal N := by nlinarith
    have h4 : 2 * (48 / t ^ 4) * weightTotal N ≤ 2 * (48 / t ^ 4) * (1.155 * ((20 / 3 : ℝ) * t)) := by
      have : 0 ≤ 2 * (48 / t ^ 4) := by positivity
      nlinarith
    linarith
  have h2 : 2 * (48 / t ^ 4) * (1.155 * ((20 / 3 : ℝ) * t)) = 739.2 / t ^ 3 := by
    have ht0 : t ≠ 0 := by linarith
    field_simp
    norm_num
  rw [h2] at h1
  have h3 : 739.2 / t ^ 3 ≤ 1.58 := by
    rw [div_le_iff₀ (by positivity)]
    have ht3 : (1000 : ℝ) ≤ t ^ 3 := by
      calc (1000 : ℝ) = 10 ^ 3 := by norm_num
        _ ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht 3
    linarith
  linarith

end
end Oai14Gap

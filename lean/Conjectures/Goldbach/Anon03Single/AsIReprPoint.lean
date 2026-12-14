import Conjectures.Goldbach.Anon03Single.AsIExpandDefs

/-!
SPDX-License-Identifier: Apache-2.0

Single-pool divisor weights and extraction. The disjoint-pool argument follows
Goldbach-Proofs contributors, ChowlaTypicalLiouvilleCancellation.lean,
and the corresponding argument in Anon03Single/AsPool.lean.
-/

open Finset ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace ASingle.TI

lemma divwt_bound (P : Finset ℕ) (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1) :
    ∀ n, ‖divwt P G n‖ ≤ 1 := by
  intro n
  unfold divwt
  rw [norm_div, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
  rw [div_le_iff₀ (by positivity), one_mul]
  exact (hG n).trans (le_add_of_nonneg_right (by positivity))

private def hitPrimes (P : Finset ℕ) (v : ℕ) : Finset ℕ := P.filter (fun p => p ∣ v)

private lemma repr_sum {P : Finset ℕ} {σ G : ℕ → ℂ} {v : ℕ} (hv : 1 ≤ v) :
    repr P σ G v = ∑ p ∈ hitPrimes P v,
      σ p * G (v / p) / ((1 + (hitPrimes P (v / p)).card : ℕ) : ℂ) := by
  simp only [repr, hitPrimes, sum_filter, hv, and_true, mul_div_assoc]

private lemma remaining {P : Finset ℕ} (hpr : ∀ p ∈ P, p.Prime)
    {v p : ℕ} (hp : p ∈ hitPrimes P v) :
    (hitPrimes P v).erase p ⊆ hitPrimes P (v / p) := by
  obtain ⟨hpP, hpv⟩ := mem_filter.mp hp
  intro q hq
  obtain ⟨hne, hq⟩ := mem_erase.mp hq
  obtain ⟨hqP, hqv⟩ := mem_filter.mp hq
  refine mem_filter.mpr ⟨hqP, ?_⟩
  rw [← Nat.mul_div_cancel' hpv] at hqv
  exact ((hpr q hqP).dvd_mul.mp hqv).resolve_left fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq (hpr q hqP) (hpr p hpP)).mp h)

lemma repr_bound {P : Finset ℕ} (hpr : ∀ p ∈ P, p.Prime) {F σ G : ℕ → ℂ}
    (hF : HitOne P F σ G) (v : ℕ) : ‖repr P σ G v‖ ≤ 1 := by
  by_cases hv : 1 ≤ v
  · rw [repr_sum hv]
    by_cases h : (hitPrimes P v).Nonempty
    · have hpos : (0 : ℝ) < (hitPrimes P v).card := by exact_mod_cast card_pos.mpr h
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _p ∈ hitPrimes P v, 1 / ((hitPrimes P v).card : ℝ) := by
          refine sum_le_sum fun p hp => ?_
          rw [norm_div, norm_mul, Complex.norm_natCast]
          have hcard : (hitPrimes P v).card ≤ 1 + (hitPrimes P (v / p)).card := by
            rw [← card_erase_add_one hp, Nat.add_comm]
            exact Nat.add_le_add_left (card_le_card (remaining hpr hp)) _
          refine div_le_div₀ zero_le_one ?_ hpos ?_
          · exact (mul_le_mul (hF.2.2.1 p) (hF.2.2.2.1 (v / p)) (norm_nonneg _)
              zero_le_one).trans_eq (one_mul 1)
          · exact_mod_cast hcard
        _ = 1 := by rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hpos.ne']
    · simp [not_nonempty_iff_eq_empty.mp h]
  · simp [repr, hv]

lemma repr_exact {P : Finset ℕ} (hpr : ∀ p ∈ P, p.Prime) {F σ G : ℕ → ℂ}
    (hF : HitOne P F σ G) (v : ℕ) (hv : 1 ≤ v → ∀ p ∈ P, ¬ p ^ 2 ∣ v) :
    F v = repr P σ G v := by
  by_cases hv0 : 1 ≤ v
  · rw [repr_sum hv0]
    by_cases h : (hitPrimes P v).Nonempty
    · have hpos : ((hitPrimes P v).card : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (card_pos.mpr h).ne'
      symm
      calc
        _ = ∑ _p ∈ hitPrimes P v, F v / ((hitPrimes P v).card : ℂ) := by
          refine sum_congr rfl fun p hp => ?_
          obtain ⟨hpP, hpv⟩ := mem_filter.mp hp
          have hnot : ¬p ∣ v / p := by
            intro hdiv
            apply hv hv0 p hpP
            rw [sq, ← Nat.mul_div_cancel' hpv]
            exact Nat.mul_dvd_mul_left p hdiv
          have herase : hitPrimes P (v / p) = (hitPrimes P v).erase p := by
            refine Subset.antisymm ?_ (remaining hpr hp)
            intro q hq
            obtain ⟨hqP, hqd⟩ := mem_filter.mp hq
            refine mem_erase.mpr ⟨fun he => hnot (he ▸ hqd), mem_filter.mpr ⟨hqP, ?_⟩⟩
            exact dvd_trans hqd (Nat.div_dvd_of_dvd hpv)
          have hmul := hF.2.2.2.2.2 p hpP (v / p)
            (Nat.div_pos (Nat.le_of_dvd hv0 hpv) (hpr p hpP).pos)
            ((hpr p hpP).coprime_iff_not_dvd.mpr hnot)
          rw [Nat.mul_div_cancel' hpv] at hmul
          rw [← hmul, herase, Nat.add_comm, card_erase_add_one hp]
        _ = F v := by rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hpos]
    · have hzero : F v = 0 := by
        by_contra hne
        obtain ⟨p, hp, hpv⟩ := hF.2.2.2.2.1 v hne
        exact h ⟨p, mem_filter.mpr ⟨hp, hpv⟩⟩
      simp [not_nonempty_iff_eq_empty.mp h, hzero]
  · have hvz : v = 0 := by omega
    simp [hvz, repr, hF.1]

lemma repr_point {P : Finset ℕ} (hpr : ∀ p ∈ P, p.Prime) {F σ G : ℕ → ℂ}
    (hF : HitOne P F σ G) (v : ℕ) :
    ‖F v - repr P σ G v‖ ≤ if 1 ≤ v ∧ ∃ p ∈ P, p ^ 2 ∣ v then (2 : ℝ) else 0 := by
  split_ifs with hs
  · exact (norm_sub_le _ _).trans (by linarith [hF.2.1 v, repr_bound hpr hF v])
  · have h := repr_exact hpr hF v (fun hv p hp hd => hs ⟨hv, p, hp, hd⟩)
    rw [h, sub_self, norm_zero]

lemma masked_hit {ε : ℝ} {H : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1) (hH : 16 ≤ H)
    {F σ : ℕ → ℂ} (hF : Good ε H F σ) {J Avoid : Finset ℕ}
    (hJ : J ⊆ range (poolB ε H)) (hA : Avoid ⊆ range (poolB ε H)) (hd : Disjoint J Avoid)
    {j : ℕ} (hj : j ∈ J) :
    HitOne (poolH ε H j) (masked ε H F J Avoid) σ (masked ε H F (J.erase j) Avoid) := by
  have hbd : ∀ I n, ‖masked ε H F I Avoid n‖ ≤ 1 := by
    intro I n
    unfold masked
    split
    · exact hF.bd n
    · simp
  refine ⟨by simp [masked, hF.zero], hbd J, hF.weight, hbd _, ?_, ?_⟩
  · intro v hv
    have hc : (∀ i ∈ J, hitH ε H i v) ∧ (∀ i ∈ Avoid, ¬hitH ε H i v) := by
      by_contra hn
      exact hv (ite_eq_right hn)
    exact (hitH_iff_exists_poolH ε H j v).mp (hc.1 j hj)
  · intro p hp t _ hcop
    have hjB := mem_range.mp (hJ hj)
    have hpr := (poolH_mem_bounds hε0 hε1 hH hjB hp).1
    have hoff : ∀ i ∈ range (poolB ε H), i ≠ j →
        (hitH ε H i (p * t) ↔ hitH ε H i t) := by
      intro i hi hne
      rw [hitH_iff_exists_poolH, hitH_iff_exists_poolH]
      constructor
      · rintro ⟨q, hq, hqt⟩
        have hqr := (poolH_mem_bounds hε0 hε1 hH (mem_range.mp hi) hq).1
        refine ⟨q, hq, (hqr.dvd_mul.mp hqt).resolve_left ?_⟩
        intro hdv
        have heq := (Nat.prime_dvd_prime_iff_eq hqr hpr).mp hdv
        exact disjoint_left.mp (poolH_disjoint (by omega) hne) hq (heq.symm ▸ hp)
      · rintro ⟨q, hq, hqt⟩
        exact ⟨q, hq, dvd_mul_of_dvd_right hqt _⟩
    have hiff : ((∀ i ∈ J, hitH ε H i (p * t)) ∧ (∀ i ∈ Avoid, ¬ hitH ε H i (p * t))) ↔
        ((∀ i ∈ J.erase j, hitH ε H i t) ∧ (∀ i ∈ Avoid, ¬ hitH ε H i t)) := by
      apply and_congr
      · constructor
        · intro h i hi
          obtain ⟨hne,hiJ⟩ := mem_erase.mp hi
          exact (hoff i (hJ hiJ) hne).mp (h i hiJ)
        · intro h i hi
          by_cases heq : i = j
          · subst i
            exact (hitH_iff_exists_poolH ε H j _).mpr ⟨p, hp, dvd_mul_right p t⟩
          exact (hoff i (hJ hi) heq).mpr (h i (mem_erase.mpr ⟨heq, hi⟩))
      · refine forall_congr' fun i => forall_congr' fun hi => ?_
        exact not_congr (hoff i (hA hi) fun heq => disjoint_left.mp hd (heq.symm ▸ hj) hi)
    unfold masked
    rw [if_congr hiff rfl rfl, hF.mul j hjB p hp t hcop, mul_ite, mul_zero]

end ASingle.TI
end

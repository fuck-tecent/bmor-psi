import Mathlib
import Conjectures.Goldbach.KcOmegaMertensSmooth.MertensB

/-!
# Turan (1934) Variance Inequality and Hardy-Ramanujan (1917) Normal Order of omega(n)

Reuses Mertens' second estimate `Erdos12Proof.prime_reciprocal_error_bound`
from the verified module `Conjectures.Goldbach.KcOmegaMertensSmooth.MertensB`.
-/

open Finset Filter
open scoped BigOperators Topology

namespace Turan1934Aux
noncomputable section

private def primesLe (N : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 N).filter Nat.Prime

private lemma primeReciprocalSum_nat (N : ℕ) :
    Erdos12Proof.primeReciprocalSum (N : ℝ) = ∑ p ∈ primesLe N, (1 / (p : ℝ)) := by
  unfold Erdos12Proof.primeReciprocalSum primesLe
  rw [Nat.floor_natCast]

private lemma card_multiples_Icc (N d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card = N / d := by
  have hbij : ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card = (Finset.Icc 1 (N / d)).card := by
    refine Finset.card_bij (fun n _ => n / d) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      obtain ⟨⟨hn1, hnN⟩, hdvd⟩ := hn
      refine ⟨?_, Nat.div_le_div_right hnN⟩
      obtain ⟨k, rfl⟩ := hdvd
      have hk : 1 ≤ k := by
        rcases k with _ | k
        · simp at hn1
        · omega
      rwa [Nat.mul_div_cancel_left k hd]
    · intro a ha b hb hab
      simp only [Finset.mem_filter] at ha hb
      have ha' := Nat.mul_div_cancel' ha.2
      have hb' := Nat.mul_div_cancel' hb.2
      rw [← ha', ← hb', hab]
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨d * k, ?_, Nat.mul_div_cancel_left k hd⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
      · nlinarith
      · calc d * k ≤ d * (N / d) := Nat.mul_le_mul_left d hk.2
          _ ≤ N := Nat.mul_div_le N d
  rw [hbij, Nat.card_Icc]
  exact Nat.add_sub_cancel _ 1

private lemma primeFactors_eq_filter {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    n.primeFactors = (primesLe N).filter (fun p => p ∣ n) := by
  ext p
  simp only [Nat.mem_primeFactors, primesLe, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    have hpN : p ≤ N := (Nat.le_of_dvd (by omega) hdvd).trans hnN
    exact ⟨⟨⟨hp.pos, hpN⟩, hp⟩, hdvd⟩
  · rintro ⟨⟨_, hp⟩, hdvd⟩
    exact ⟨hp, hdvd, by omega⟩

private lemma omega_eq_sum_ind {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    (n.primeFactors.card : ℝ) = ∑ p ∈ primesLe N, if p ∣ n then (1 : ℝ) else 0 := by
  rw [primeFactors_eq_filter hn1 hnN]
  simp only [Finset.sum_boole]

private lemma sum_omega_eq (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ)) =
      ∑ p ∈ primesLe N, ((N / p : ℕ) : ℝ) := by
  calc
    (∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ)) =
        ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ primesLe N, if p ∣ n then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have h := Finset.mem_Icc.mp hn
      exact omega_eq_sum_ind h.1 h.2
    _ = ∑ p ∈ primesLe N, ∑ n ∈ Finset.Icc 1 N, if p ∣ n then (1 : ℝ) else 0 :=
      Finset.sum_comm
    _ = ∑ p ∈ primesLe N, ((N / p : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_pos : 0 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      rw [Finset.sum_boole, card_multiples_Icc N p hp_pos]

private lemma sum_omega_lower (N : ℕ) :
    (N : ℝ) * (∑ p ∈ primesLe N, (1 / (p : ℝ))) - (N : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) := by
  rw [sum_omega_eq]
  have h1 : (∑ p ∈ primesLe N, ((N : ℝ) / (p : ℝ) - 1)) ≤
      ∑ p ∈ primesLe N, ((N / p : ℕ) : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    have hp_pos : 0 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp_pos
    have hlt : N < p * (N / p + 1) := Nat.lt_mul_div_succ N hp_pos
    have hltR : (N : ℝ) < (p : ℝ) * (((N / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hpR]
    linarith
  have hsplit : (∑ p ∈ primesLe N, ((N : ℝ) / (p : ℝ) - 1)) =
      (N : ℝ) * (∑ p ∈ primesLe N, (1 / (p : ℝ))) - ((primesLe N).card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hcard : ((primesLe N).card : ℝ) ≤ (N : ℝ) := by
    have hsub : primesLe N ⊆ Finset.Ioc 0 N := Finset.filter_subset _ _
    have hc : (primesLe N).card ≤ N := by
      calc (primesLe N).card ≤ (Finset.Ioc 0 N).card := Finset.card_le_card hsub
        _ = N := by simp
    exact_mod_cast hc
  linarith

private lemma sum_omega_sq_upper (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) ^ 2) ≤
      (N : ℝ) * (∑ p ∈ primesLe N, (1 / (p : ℝ))) ^ 2 +
        (N : ℝ) * (∑ p ∈ primesLe N, (1 / (p : ℝ))) := by
  have hexpand :
      (∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) ^ 2) =
      ∑ p ∈ primesLe N, ∑ q ∈ primesLe N,
        ∑ n ∈ Finset.Icc 1 N, if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0 := by
    calc
      (∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) ^ 2) =
          ∑ n ∈ Finset.Icc 1 N,
            (∑ p ∈ primesLe N, if p ∣ n then (1 : ℝ) else 0) *
            (∑ q ∈ primesLe N, if q ∣ n then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have h := Finset.mem_Icc.mp hn
        rw [sq, omega_eq_sum_ind h.1 h.2]
      _ = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ primesLe N, ∑ q ∈ primesLe N,
            if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs <;> simp_all
      _ = ∑ p ∈ primesLe N, ∑ n ∈ Finset.Icc 1 N, ∑ q ∈ primesLe N,
            if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0 := Finset.sum_comm
      _ = ∑ p ∈ primesLe N, ∑ q ∈ primesLe N, ∑ n ∈ Finset.Icc 1 N,
            if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
  rw [hexpand]
  have hpair : ∀ p ∈ primesLe N, ∀ q ∈ primesLe N,
      (∑ n ∈ Finset.Icc 1 N, if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) ≤
        (if p = q then (N : ℝ) / (p : ℝ) else (N : ℝ) / ((p : ℝ) * (q : ℝ))) := by
    intro p hp q hq
    have hpP : p.Prime := (Finset.mem_filter.mp hp).2
    have hqP : q.Prime := (Finset.mem_filter.mp hq).2
    by_cases hpq : p = q
    · subst hpq
      simp only [and_self, ↓reduceIte]
      rw [Finset.sum_boole, card_multiples_Icc N p hpP.pos]
      have hpR : (0 : ℝ) < p := by exact_mod_cast hpP.pos
      rw [le_div_iff₀ hpR]
      have hmul : (N / p) * p ≤ N := Nat.div_mul_le_self N p
      exact_mod_cast hmul
    · simp only [ite_eq_right hpq]
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hpP hqP).mpr hpq
      have heq : (∑ n ∈ Finset.Icc 1 N, if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) =
          ((N / (p * q) : ℕ) : ℝ) := by
        have hiff : ∀ n, (p ∣ n ∧ q ∣ n) ↔ p * q ∣ n := fun n =>
          ⟨fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2,
           fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩⟩
        simp_rw [hiff]
        rw [Finset.sum_boole, card_multiples_Icc N (p * q) (Nat.mul_pos hpP.pos hqP.pos)]
      rw [heq]
      have hpqR : (0 : ℝ) < (p : ℝ) * (q : ℝ) := by
        have hpR : (0 : ℝ) < p := by exact_mod_cast hpP.pos
        have hqR : (0 : ℝ) < q := by exact_mod_cast hqP.pos
        positivity
      rw [le_div_iff₀ hpqR]
      have hmul : (N / (p * q)) * (p * q) ≤ N := Nat.div_mul_le_self N (p * q)
      have hmulR : ((N / (p * q) : ℕ) : ℝ) * ((p * q : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmul
      simpa [Nat.cast_mul] using hmulR
  have hbound :
      (∑ p ∈ primesLe N, ∑ q ∈ primesLe N,
        ∑ n ∈ Finset.Icc 1 N, if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) ≤
      ∑ p ∈ primesLe N, ∑ q ∈ primesLe N,
        ((N : ℝ) / ((p : ℝ) * (q : ℝ)) + if p = q then (N : ℝ) / (p : ℝ) else 0) := by
    apply Finset.sum_le_sum; intro p hp
    apply Finset.sum_le_sum; intro q hq
    refine (hpair p hp q hq).trans ?_
    split_ifs
    · have : (0 : ℝ) ≤ (N : ℝ) / ((p : ℝ) * (q : ℝ)) := by positivity
      linarith
    · linarith
  refine hbound.trans_eq ?_
  have h1 :
      (∑ p ∈ primesLe N, ∑ q ∈ primesLe N,
        ((N : ℝ) / ((p : ℝ) * (q : ℝ)) + if p = q then (N : ℝ) / (p : ℝ) else 0)) =
      (∑ p ∈ primesLe N, ∑ q ∈ primesLe N, (N : ℝ) / ((p : ℝ) * (q : ℝ))) +
      (∑ p ∈ primesLe N, ∑ q ∈ primesLe N, if p = q then (N : ℝ) / (p : ℝ) else 0) := by
    simp_rw [Finset.sum_add_distrib]
  rw [h1]
  congr 1
  · rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_ite_eq (primesLe N) p (fun _ => (N : ℝ) / (p : ℝ)), ite_eq_left hp]
    ring

private lemma variance_around_S (N : ℕ) :
    let S := ∑ p ∈ primesLe N, (1 / (p : ℝ))
    (∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - S) ^ 2) ≤ 3 * (N : ℝ) * S := by
  intro S
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun p _ => by positivity)
  have hexp :
      (∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - S) ^ 2) =
      (∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) ^ 2) -
      2 * S * (∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ)) +
      (N : ℝ) * S ^ 2 := by
    have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by
      rw [Nat.card_Icc]; simp
    calc
      (∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - S) ^ 2) =
          ∑ n ∈ Finset.Icc 1 N,
            ((n.primeFactors.card : ℝ) ^ 2 - 2 * S * (n.primeFactors.card : ℝ) + S ^ 2) := by
        refine Finset.sum_congr rfl fun n _ => ?_; ring
      _ = (∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) ^ 2) -
          (∑ n ∈ Finset.Icc 1 N, 2 * S * (n.primeFactors.card : ℝ)) +
          (∑ _n ∈ Finset.Icc 1 N, S ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hexp]
  have h1 := sum_omega_lower N
  have h2 := sum_omega_sq_upper N
  have h3 : 2 * S * ((N : ℝ) * S - (N : ℝ)) ≤
      2 * S * (∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

private lemma one_lt_log_log {N : ℕ} (hN : 16 ≤ N) :
    1 < Real.log (Real.log (N : ℝ)) := by
  have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hlogN : Real.exp 1 < Real.log (N : ℝ) := by
    have hle : Real.log (16 : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN16
    linarith
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) hlogN

private lemma part1 :
    ∃ C_tur : ℝ, 0 < C_tur ∧
      ∀ N : ℕ, 16 ≤ N →
        (∑ n ∈ Finset.Icc 1 N,
          (((n.primeFactors.card : ℝ) - Real.log (Real.log (N : ℝ))) ^ 2)) ≤
          C_tur * (N : ℝ) * Real.log (Real.log (N : ℝ)) := by
  obtain ⟨M, hMpos, hM⟩ := Erdos12Proof.prime_reciprocal_error_bound
  refine ⟨6 + 6 * M + 2 * M ^ 2, by positivity, ?_⟩
  intro N hN
  set S := ∑ p ∈ primesLe N, (1 / (p : ℝ))
  set L := Real.log (Real.log (N : ℝ))
  have hL1 : 1 < L := one_lt_log_log hN
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hdiff : |S - L| ≤ M := by
    simpa [S, L, primeReciprocalSum_nat N] using hM (N : ℝ) hN2
  have hS_le : S ≤ (1 + M) * L := by
    have h1 : S - L ≤ M := (abs_le.mp hdiff).2
    nlinarith
  have hdiff_sq : (S - L) ^ 2 ≤ M ^ 2 := by
    have h1 : |S - L| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    simpa [sq_abs] using h1
  have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by
    rw [Nat.card_Icc]; simp
  have hshift :
      (∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - L) ^ 2) ≤
      2 * (∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - S) ^ 2) +
        2 * (N : ℝ) * M ^ 2 := by
    have hpt : ∀ n ∈ Finset.Icc 1 N,
        ((n.primeFactors.card : ℝ) - L) ^ 2 ≤
          2 * ((n.primeFactors.card : ℝ) - S) ^ 2 + 2 * M ^ 2 := by
      intro n _
      nlinarith [sq_nonneg (((n.primeFactors.card : ℝ) - S) - (S - L)), hdiff_sq]
    calc
      (∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - L) ^ 2) ≤
          ∑ n ∈ Finset.Icc 1 N, (2 * ((n.primeFactors.card : ℝ) - S) ^ 2 + 2 * M ^ 2) :=
        Finset.sum_le_sum hpt
      _ = 2 * (∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - S) ^ 2) +
          (∑ _n ∈ Finset.Icc 1 N, (2 * M ^ 2)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * (∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - S) ^ 2) +
          2 * (N : ℝ) * M ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        ring
  have hvar := variance_around_S N
  dsimp only at hvar
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hM2 : M ^ 2 * (N : ℝ) ≤ M ^ 2 * (N : ℝ) * L := by
    have : 0 ≤ M ^ 2 * (N : ℝ) := by positivity
    nlinarith
  have hNS : (N : ℝ) * S ≤ (N : ℝ) * ((1 + M) * L) :=
    mul_le_mul_of_nonneg_left hS_le hN0
  linarith

private lemma log_log_close_above_sqrt {N n : ℕ} (hN : 16 ≤ N) (hnN : n ≤ N)
    (hgt : Nat.sqrt N < n) :
    Real.log (Real.log (N : ℝ)) - 1 ≤ Real.log (Real.log (n : ℝ)) ∧
      Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (N : ℝ)) := by
  have hlt : N < (Nat.sqrt N + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt N
  have hnsq : N < n ^ 2 := lt_of_lt_of_le hlt (Nat.pow_le_pow_left (by omega) 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hnsqR : (N : ℝ) < (n : ℝ) ^ 2 := by exact_mod_cast hnsq
  have hlog_lt : Real.log (N : ℝ) < 2 * Real.log (n : ℝ) := by
    have h1 := Real.log_lt_log hN_pos hnsqR
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogn_gt : Real.log (N : ℝ) / 2 < Real.log (n : ℝ) := by linarith
  have hlog2_lt_one : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_lt_d9, Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
  have hlow : Real.log (Real.log (N : ℝ)) - 1 ≤ Real.log (Real.log (n : ℝ)) := by
    have h1 : Real.log (Real.log (N : ℝ) / 2) < Real.log (Real.log (n : ℝ)) :=
      Real.log_lt_log (by positivity) hlogn_gt
    rw [Real.log_div hlogN_pos.ne' (by norm_num)] at h1
    linarith
  have hhigh : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (N : ℝ)) := by
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
    have hle : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hn_pos (by exact_mod_cast hnN)
    exact Real.log_le_log hlogn_pos hle
  exact ⟨hlow, hhigh⟩

private lemma tendsto_log_log_nat :
    Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
  (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop

private lemma part2 :
    ∀ (ε δ : ℝ), 0 < ε → 0 < δ →
      ∃ N₀ : ℕ, 16 ≤ N₀ ∧
        ∀ N : ℕ, N₀ ≤ N →
          ((((Finset.Icc 16 N).filter
              (fun n : ℕ =>
                ((Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 2 + ε)) <
                  |(n.primeFactors.card : ℝ) - Real.log (Real.log (n : ℝ))|)).card : ℝ)) ≤
            δ * (N : ℝ) := by
  classical
  obtain ⟨C, hCpos, hVar⟩ := part1
  intro ε δ hε hδ
  set c : ℝ := (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ((1 : ℝ) / 2 + ε)
  have hcpos : 0 < c := by dsimp only [c]; positivity
  have htend_L : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    tendsto_log_log_nat
  have htend_half :
      Tendsto (fun N : ℕ => (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 2 + ε)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < (1 : ℝ) / 2 + ε)).comp htend_L
  have htend_2eps :
      Tendsto (fun N : ℕ => (Real.log (Real.log (N : ℝ))) ^ (2 * ε)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 2 * ε)).comp htend_L
  have htend_sqrt : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in atTop,
      16 ≤ N ∧
      2 ≤ Real.log (Real.log (N : ℝ)) ∧
      1 / c ≤ (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 2 + ε) ∧
      2 * C / (δ * c ^ 2) ≤ (Real.log (Real.log (N : ℝ))) ^ (2 * ε) ∧
      2 / δ ≤ Real.sqrt (N : ℝ) := by
    filter_upwards
      [eventually_ge_atTop (16 : ℕ),
       htend_L.eventually (eventually_ge_atTop (2 : ℝ)),
       htend_half.eventually (eventually_ge_atTop (1 / c)),
       htend_2eps.eventually (eventually_ge_atTop (2 * C / (δ * c ^ 2))),
       htend_sqrt.eventually (eventually_ge_atTop (2 / δ))]
      with N h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max 16 N₀, le_max_left _ _, ?_⟩
  intro N hN
  obtain ⟨hN16, hL2, hcL, h2eps, hsqrt⟩ := hN₀ N ((le_max_right 16 N₀).trans hN)
  set L := Real.log (Real.log (N : ℝ))
  have hLpos : 0 < L := by linarith
  set E := (Finset.Icc 16 N).filter (fun n : ℕ =>
    ((Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 2 + ε)) <
      |(n.primeFactors.card : ℝ) - Real.log (Real.log (n : ℝ))|)
  set E₁ := E.filter (fun n => n ≤ Nat.sqrt N)
  set E₂ := E.filter (fun n => ¬ n ≤ Nat.sqrt N)
  have hE_card : (E.card : ℝ) = (E₁.card : ℝ) + (E₂.card : ℝ) := by
    have hdisj : Disjoint E₁ E₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
    have hunion : E₁ ∪ E₂ = E := by
      ext x
      simp only [E₁, E₂, Finset.mem_union, Finset.mem_filter]
      tauto
    have hnat : E.card = E₁.card + E₂.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    exact_mod_cast hnat
  have hE1_bd : (E₁.card : ℝ) ≤ (δ / 2) * (N : ℝ) := by
    have hsub : E₁ ⊆ Finset.Icc 1 (Nat.sqrt N) := by
      intro n hn
      have hn1 := Finset.mem_filter.mp hn
      have hn2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hn1.1).1
      exact Finset.mem_Icc.mpr ⟨by omega, hn1.2⟩
    have hc1 : (E₁.card : ℝ) ≤ (Nat.sqrt N : ℝ) := by
      have : E₁.card ≤ Nat.sqrt N := by
        calc E₁.card ≤ (Finset.Icc 1 (Nat.sqrt N)).card := Finset.card_le_card hsub
          _ = Nat.sqrt N := by rw [Nat.card_Icc]; omega
      exact_mod_cast this
    have hc2 : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity), sq]
      exact_mod_cast Nat.sqrt_le N
    have hNsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hsqrt_le : Real.sqrt (N : ℝ) ≤ (δ / 2) * (N : ℝ) := by
      have h1 : (2 / δ) * Real.sqrt (N : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
        mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
      rw [hNsq] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ δ / 2)
      have hcancel : (δ / 2) * ((2 / δ) * Real.sqrt (N : ℝ)) = Real.sqrt (N : ℝ) := by
        field_simp [hδ.ne']
      linarith
    linarith
  have hE2_bd : (E₂.card : ℝ) ≤ (δ / 2) * (N : ℝ) := by
    have hpt : ∀ n ∈ E₂, c ^ 2 * L ^ (1 + 2 * ε) ≤ ((n.primeFactors.card : ℝ) - L) ^ 2 := by
      intro n hn
      have hn1 := Finset.mem_filter.mp hn
      have hnE := Finset.mem_filter.mp hn1.1
      have hnI := Finset.mem_Icc.mp hnE.1
      have hgt : Nat.sqrt N < n := Nat.lt_of_not_ge hn1.2
      obtain ⟨hlow, hhigh⟩ := log_log_close_above_sqrt hN16 hnI.2 hgt
      have hLn_ge : (1 / 2 : ℝ) * L ≤ Real.log (Real.log (n : ℝ)) := by linarith
      have hrpow_ge : ((1 / 2 : ℝ) * L) ^ ((1 : ℝ) / 2 + ε) ≤
          (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 2 + ε) :=
        Real.rpow_le_rpow (by positivity) hLn_ge (by positivity)
      have hmul_rpow : ((1 / 2 : ℝ) * L) ^ ((1 : ℝ) / 2 + ε) =
          2 * c * L ^ ((1 : ℝ) / 2 + ε) := by
        rw [Real.mul_rpow (by norm_num) hLpos.le]
        dsimp only [c]
        ring
      have h1_le : 1 ≤ c * L ^ ((1 : ℝ) / 2 + ε) := by
        rw [← div_le_iff₀' hcpos]
        exact hcL
      have habs_diff : |Real.log (Real.log (n : ℝ)) - L| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      have htri : |(n.primeFactors.card : ℝ) - Real.log (Real.log (n : ℝ))| -
          |Real.log (Real.log (n : ℝ)) - L| ≤ |(n.primeFactors.card : ℝ) - L| := by
        have := abs_sub_abs_le_abs_sub
          ((n.primeFactors.card : ℝ) - Real.log (Real.log (n : ℝ)))
          (L - Real.log (Real.log (n : ℝ)))
        have hEq1 : ((n.primeFactors.card : ℝ) - Real.log (Real.log (n : ℝ))) -
            (L - Real.log (Real.log (n : ℝ))) = (n.primeFactors.card : ℝ) - L := by ring
        rw [hEq1, abs_sub_comm L (Real.log (Real.log (n : ℝ)))] at this
        exact this
      have hge : c * L ^ ((1 : ℝ) / 2 + ε) ≤ |(n.primeFactors.card : ℝ) - L| := by
        linarith [hnE.2]
      have hsq : (c * L ^ ((1 : ℝ) / 2 + ε)) ^ 2 ≤ ((n.primeFactors.card : ℝ) - L) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hge 2
        simpa [sq_abs] using this
      refine (le_of_eq ?_).trans hsq
      symm
      rw [mul_pow, ← Real.rpow_natCast (L ^ ((1 : ℝ) / 2 + ε)) 2,
        ← Real.rpow_mul hLpos.le]
      congr 2
      push_cast
      ring
    have hsub : E₂ ⊆ Finset.Icc 1 N := by
      intro n hn
      have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      exact Finset.mem_Icc.mpr ⟨by omega, hnI.2⟩
    have hsum_le :
        (E₂.card : ℝ) * (c ^ 2 * L ^ (1 + 2 * ε)) ≤ C * (N : ℝ) * L := by
      calc
        (E₂.card : ℝ) * (c ^ 2 * L ^ (1 + 2 * ε)) =
            ∑ _n ∈ E₂, (c ^ 2 * L ^ (1 + 2 * ε)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ E₂, ((n.primeFactors.card : ℝ) - L) ^ 2 := Finset.sum_le_sum hpt
        _ ≤ ∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - L) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
        _ ≤ C * (N : ℝ) * L := hVar N hN16
    have hLsplit : L ^ (1 + 2 * ε) = L * L ^ (2 * ε) := by
      rw [Real.rpow_add hLpos, Real.rpow_one]
    rw [hLsplit] at hsum_le
    have hden_pos : 0 < c ^ 2 * L ^ (2 * ε) := by positivity
    have hcancel_L : (E₂.card : ℝ) * (c ^ 2 * L ^ (2 * ε)) ≤ C * (N : ℝ) := by
      have : ((E₂.card : ℝ) * (c ^ 2 * L ^ (2 * ε))) * L ≤ (C * (N : ℝ)) * L := by linarith
      exact le_of_mul_le_mul_right this hLpos
    have hC_le : C ≤ (δ / 2) * (c ^ 2 * L ^ (2 * ε)) := by
      have h1 := mul_le_mul_of_nonneg_left h2eps (by positivity : 0 ≤ (δ / 2) * c ^ 2)
      have h2 : (δ / 2) * c ^ 2 * (2 * C / (δ * c ^ 2)) = C := by
        field_simp [hδ.ne', hcpos.ne']
      linarith
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
    have hfin : (E₂.card : ℝ) * (c ^ 2 * L ^ (2 * ε)) ≤
        ((δ / 2) * (N : ℝ)) * (c ^ 2 * L ^ (2 * ε)) := by
      calc (E₂.card : ℝ) * (c ^ 2 * L ^ (2 * ε)) ≤ C * (N : ℝ) := hcancel_L
        _ ≤ ((δ / 2) * (c ^ 2 * L ^ (2 * ε))) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hC_le hN0
        _ = ((δ / 2) * (N : ℝ)) * (c ^ 2 * L ^ (2 * ε)) := by ring
    exact le_of_mul_le_mul_right hfin hden_pos
  linarith

end
end Turan1934Aux

theorem Conjectures.Goldbach.Turan1934HardyRamanujanNormalOrderOmega : (letI := Classical.propDecidable;
(∃ C_tur : ℝ, 0 < C_tur ∧
  ∀ N : ℕ, 16 ≤ N →
    (∑ n ∈ Finset.Icc 1 N,
      (((n.primeFactors.card : ℝ) - Real.log (Real.log (N : ℝ))) ^ 2)) ≤
      C_tur * (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
(∀ (ε δ : ℝ), 0 < ε → 0 < δ →
  ∃ N₀ : ℕ, 16 ≤ N₀ ∧
    ∀ N : ℕ, N₀ ≤ N →
      ((((Finset.Icc 16 N).filter
          (fun n : ℕ =>
            ((Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 2 + ε)) <
              |(n.primeFactors.card : ℝ) - Real.log (Real.log (n : ℝ))|)).card : ℝ)) ≤
        δ * (N : ℝ))) := by
  refine ⟨Turan1934Aux.part1, ?_⟩
  intro ε δ hε hδ
  obtain ⟨N₀, hN₀, hbd⟩ := Turan1934Aux.part2 ε δ hε hδ
  refine ⟨N₀, hN₀, fun N hN => ?_⟩
  convert hbd N hN using 2
